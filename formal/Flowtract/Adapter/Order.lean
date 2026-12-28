import Flowtract.Adapter.Logs

/-!
# Flowtract.Adapter.Order — what a read can see, by the declared order

A node may read a table that it does not declare as a dependency. Dataform and dbt promise an order only along declared dependencies, so what the read sees is decided by them and by nothing else;
the place of a node in a list of the closure is one possible order and proves nothing. Four cases are told apart (`Sight`):

* every write of the table is before the read: what this run makes;
* every write is after the read: what earlier runs left, or no table at all;
* neither: either of the two, or a state between two statements of the maker;
* no node makes the table and it is a declared source: an external input.

In the first and in the last case the missing declaration changes nothing of what the read sees. There the table is added to the dependencies of the node while the artifact is read
(`impliedNodes`): the dependency closure, the input tables with their schemas, the premises and every check then treat it as a declared one. No order is added that the project did not have
(`implied_sound`), and the run therefore keeps every order it had.

**What is found here in the text is never relied on alone.** The words of the SQL say which tables are candidates. Which tables a statement reads is answered by the analyzer, and a table that is
read and is not among the dependencies is refused (`Dependency.checkClosure`). A name overlooked here leads to a refusal.
-/

namespace Flowtract.Adapter

/-! ## The declared order -/

/-- 意味: `es` の辺（待つものの名前と、その依存先）をたどって、`b` が `a` の終わるのを待つこと。

例: `c` が `b` に、`b` が `a` に依存するとき、`Earlier es "a" "c"`。 -/
inductive Earlier (es : List (String × String)) (a : String) : String → Prop
  | dep {b} : (b, a) ∈ es → Earlier es a b
  | step {b c} : (b, c) ∈ es → Earlier es a c → Earlier es a b

theorem Earlier.trans {es : List (String × String)} {a b c : String} (h : Earlier es a b) (h' : Earlier es b c) : Earlier es a c := by
  induction h' with
  | dep h1 => exact .step h1 h
  | step h1 _ ih => exact .step h1 ih

/-- An action that makes no table counts only if some node is known to wait for it: a disabled assertion is among the nodes, and whether it keeps the order of its own dependencies was not confirmed.

意味: 宣言された順序の辺。ノードの名前と、それが終わるのを待つ相手の組。順序だけの依存（`RawNode.ordering`）を含む。テーブルを作らないアクション（アサーション）を通る順序は、どれかのノードの
順序だけの依存にあるもの（無効にされていないもの）だけを数える。 -/
def orderEdges (nodes : List RawNode) : List (String × String) :=
  let on := Std.HashSet.ofList (nodes.flatMap (·.ordering))
  (nodes.filter fun n => supportedNodeKind n.kind || on.contains n.name).flatMap fun n => (n.declaredDeps ++ n.ordering).map (n.name, ·)

theorem edges_sound {es : List (String × String)} {x y : String} (h : y ∈ (edges es).getD x []) : (x, y) ∈ es := by
  have key : ∀ (es : List (String × String)) (m : Std.HashMap String (List String)),
      y ∈ (es.foldl (fun m e => m.insert e.1 (e.2 :: m.getD e.1 [])) m).getD x [] → (x, y) ∈ es ∨ y ∈ m.getD x [] := by
    intro es
    induction es with
    | nil => intro m h; exact .inr h
    | cons e es ih =>
      intro m h
      rcases ih _ h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rw [Std.HashMap.getD_insert] at h
        split at h
        · rename_i he
          have he := eq_of_beq he
          rcases List.mem_cons.1 h with rfl | h
          · exact .inl (he ▸ List.mem_cons_self)
          · exact .inr (he ▸ h)
        · exact .inr h
  rcases key es {} h with h | h
  · exact h
  · simp at h

theorem reached_sound {es : List (String × String)} {x : String} : ∀ (fuel : Nat) (front : List String) (seen : Std.HashSet String),
    (∀ a ∈ front, a = x ∨ Earlier es a x) → (∀ a, seen.contains a = true → Earlier es a x) →
      ∀ a, (reached (edges es) fuel front seen).contains a = true → Earlier es a x := by
  intro fuel
  induction fuel with
  | zero => intro front seen _ h2 a h; exact h2 a h
  | succ fuel ih =>
    intro front seen h1 h2 a h
    have inner : ∀ (b : String) (ys : List String) (acc : List String × Std.HashSet String), (∀ y ∈ ys, Earlier es y x) →
        (∀ a ∈ acc.1, Earlier es a x) → (∀ a, acc.2.contains a = true → Earlier es a x) →
        let r := ys.foldl (fun acc y => if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc
        (∀ a ∈ r.1, Earlier es a x) ∧ ∀ a, r.2.contains a = true → Earlier es a x := by
      intro b ys
      induction ys with
      | nil => intro acc _ h3 h4; exact ⟨h3, h4⟩
      | cons y ys ih =>
        intro acc h0 h3 h4
        rw [List.foldl_cons]
        refine ih _ (fun z hz => h0 z (List.mem_cons_of_mem _ hz)) ?_ ?_ <;> split
        · exact h3
        · intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact h0 _ List.mem_cons_self
          · exact h3 a ha
        · exact h4
        · intro a ha
          rw [Std.HashSet.contains_insert, Bool.or_eq_true] at ha
          rcases ha with ha | ha
          · exact eq_of_beq ha ▸ h0 y List.mem_cons_self
          · exact h4 a ha
    have outer : ∀ (fs : List String) (acc : List String × Std.HashSet String), (∀ a ∈ fs, a = x ∨ Earlier es a x) →
        (∀ a ∈ acc.1, Earlier es a x) → (∀ a, acc.2.contains a = true → Earlier es a x) →
        let r := fs.foldl (fun acc z => ((edges es).getD z []).foldl (fun acc y => if acc.2.contains y then acc else (y :: acc.1, acc.2.insert y)) acc) acc
        (∀ a ∈ r.1, Earlier es a x) ∧ ∀ a, r.2.contains a = true → Earlier es a x := by
      intro fs
      induction fs with
      | nil => intro acc _ h3 h4; exact ⟨h3, h4⟩
      | cons f fs ih =>
        intro acc h0 h3 h4
        rw [List.foldl_cons]
        have := inner f ((edges es).getD f []) acc (fun y hy => by
          have he := edges_sound hy
          rcases h0 f List.mem_cons_self with rfl | hf
          · exact .dep he
          · exact Earlier.trans (.dep he) hf) h3 h4
        exact ih _ (fun z hz => h0 z (List.mem_cons_of_mem _ hz)) this.1 this.2
    have hn := outer front ([], seen) h1 (by simp) h2
    unfold reached at h
    dsimp only at h
    split at h
    · exact h2 a h
    · exact ih _ _ (fun a ha => .inr (hn.1 a ha)) hn.2 a h

/-- The order of a project, made once.

意味: プロジェクトの宣言された順序。`waits` は、名前から、それが待つ相手への辺。`names` は、アサーションでない、ノードの名前、`sources` は、宣言されたソースの名前、`size` は、ノードの数、`tables` は、テーブルを作って残すノードの名前。 -/
structure Order where
  waits : Std.HashMap String (List String)
  names : Std.HashSet String
  sources : Std.HashSet String
  size : Nat
  tables : Std.HashSet String

/-- 意味: ノードが、自分の名前のテーブルを作って残すこと。操作では、出力を宣言していること。残すことは、変換が確かめる（`Translate.leftFault?`）。 -/
def RawNode.leavesTable (n : RawNode) : Bool :=
  match n.kind with
  | .table | .incremental => true
  | .operation => n.relation != ""
  | _ => false

/-- 意味: ノードと、宣言されたソースの名前から作る、プロジェクトの順序。 -/
def Order.of (nodes : List RawNode) (sources : List String) : Order :=
  ⟨edges (orderEdges nodes), Std.HashSet.ofList ((nodes.filter fun n => n.kind != .other "assertion").map (·.name)), Std.HashSet.ofList sources, nodes.length, Std.HashSet.ofList ((nodes.filter (·.leavesTable)).map (·.name))⟩

/-- 意味: `x` が始まる前に、必ず終わっているもの。 -/
def Order.before (o : Order) (x : String) : Std.HashSet String := reached o.waits (o.size + 1) [x] {}

theorem Order.before_sound {nodes : List RawNode} {sources : List String} {a x : String} (h : ((Order.of nodes sources).before x).contains a = true) :
    Earlier (orderEdges nodes) a x :=
  reached_sound _ _ _ (fun a ha => .inl (List.mem_singleton.1 ha)) (by simp) a h

/-! ## What a read can see -/

/-- What one node can see of a table that it reads.

意味: ノードがテーブルを読むとき、どの内容が見えうるか。 -/
inductive Sight where
  /-- 意味: テーブルを作るノードが、必ず先に終わっている。この実行の結果を読む。 -/
  | thisRun
  /-- 意味: 宣言されたソース。外部の入力を読む。 -/
  | input
  /-- 意味: テーブルを作るノードが、必ず後に始まる。前までの実行が残した内容を読む。初回の実行では、テーブルが無い。 -/
  | before
  /-- 意味: 順序が決まっていない。前までの内容か、この実行の結果を読む。`partway` なら、作るノードが複数の文を送るので、途中の状態を読むこともありうる。 -/
  | either (partway : Bool)
  /-- 意味: 自分のテーブル。 -/
  | own
  deriving DecidableEq, Repr

/-- 意味: ノードが、1 つより多くの文を送りうること。更新は、数えられる文が 1 つでも、途中のテーブルや、削除と挿入を伴いうるので、真とする。 -/
def RawNode.partway (n : RawNode) : Bool := n.kind == .operation || n.incremental.isSome || !n.runs.onlyMain

/-- `none` stands for a name that is neither a node nor a declared source.

意味: ノード `x` がテーブル `t` を読むとき、どの内容が見えうるか。`maker` は、`t` を作るノード。`t` がノードでもソースでもなければ「なし」。 -/
def Order.sight (o : Order) (x t : String) (maker : Option RawNode) : Option Sight :=
  if t = x then some .own else
  if o.names.contains t then
    some (if (o.before x).contains t then .thisRun else if (o.before t).contains x then .before else .either (maker.any (·.partway)))
  else if o.sources.contains t then some .input else none

/-- 題名: 「この実行の結果を読む」と分けたテーブルを作るノードは、読むノードより必ず先に終わり、「前までの内容を読む」と分けたテーブルを作るノードは、読むノードが終わってから始まる

変数:
* `nodes` — プロジェクトのノード
* `sources` — 宣言されたソース
* `x` — 読むノードの名前
* `t` — 読むテーブルの名前
* `maker` — `t` を作るノード -/
theorem sight_ordered {nodes : List RawNode} {sources : List String} {x t : String} {maker : Option RawNode} :
    ((Order.of nodes sources).sight x t maker = some .thisRun → Earlier (orderEdges nodes) t x) ∧
      ((Order.of nodes sources).sight x t maker = some .before → Earlier (orderEdges nodes) x t) := by
  unfold Order.sight
  constructor <;> intro h <;> (repeat' split at h) <;> first | (cases h; done) | (cases h; exact Order.before_sound ‹_›)

/-! ## The tables a text names -/

/-- 意味: SQL の文字列にある、`.` でつないだ名前のうち、`known` にあるもの。 -/
def namedIn (known : String → Bool) (s : String) : List String :=
  (suffixes (wordsOf s)).filterMap fun ws => (pathAt ws).bind fun p => if known p.1 then some p.1 else none

/-- **Dependencies that the artifact does not declare and that change nothing.** A source that the statements of the node may write is left out: the node is then its writer.

意味: ノードの SQL に名前があり、依存先に宣言されていないテーブルのうち、それを作るノードが必ず先に終わっているものと、宣言されたソース。ソースのうち、ノードの文が書くかもしれないものは除く。 -/
def RawNode.impliedBy (o : Order) (n : RawNode) : List String :=
  let known (t : String) := t.toList.contains '.' && t != n.name && !n.declaredDeps.contains t && !n.helpers.contains t && (o.names.contains t || o.sources.contains t)
  let found := (n.callers.flatMap (namedIn known)).eraseDups
  if found.isEmpty then [] else
  let mine := o.before n.name
  let self : Writer := { name := n.name, texts := n.ownTexts }
  found.filter fun t => mine.contains t || (!o.names.contains t && ((n.runs.onlyMain && n.kind != .operation) || !(self.writes t || self.fills t)))

/-- 意味: ノードの依存先に、`RawNode.impliedBy` のものを加えたもの。加えたものは `implied` に残す。 -/
def RawNode.completed (o : Order) (n : RawNode) : RawNode :=
  let deps := n.declaredDeps ++ n.impliedBy o
  { n with declaredDeps := deps, implied := n.impliedBy o, standing := deps.filter o.tables.contains }

/-- 意味: どのノードの依存先にも、宣言されていなくても順序の決まっているものを加えたもの。 -/
def impliedNodes (sources : List String) (nodes : List RawNode) : List RawNode :=
  let o := Order.of nodes sources
  nodes.map (·.completed o)

/-- **No order is added that the project did not have.**

題名: 依存先に加えるのは、宣言された依存をたどって必ず先に終わるノードか、宣言されたソースだけである

変数:
* `sources` — 宣言されたソース
* `nodes` — 成果物から読み取ったノード
* `n` — 依存先を加えた後のノード
* `t` — 加えたテーブル -/
theorem implied_sound {sources : List String} {nodes : List RawNode} {n : RawNode} (hn : n ∈ impliedNodes sources nodes) {t : String} (ht : t ∈ n.implied) :
    Earlier (orderEdges nodes) t n.name ∨ t ∈ sources := by
  obtain ⟨n0, -, rfl⟩ := List.mem_map.1 hn
  change t ∈ n0.impliedBy _ at ht
  change Earlier (orderEdges nodes) t n0.name ∨ _
  unfold RawNode.impliedBy at ht
  dsimp only at ht
  split at ht
  · cases ht
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
    obtain ⟨s, -, h3⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 h1)
    obtain ⟨ws, -, h4⟩ := List.mem_filterMap.1 h3
    obtain ⟨p, -, h5⟩ := Option.bind_eq_some_iff.1 h4
    split at h5
    · rename_i hk
      cases h5
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h2 hk
      rcases h2 with h2 | h2
      · exact .inl (Order.before_sound h2)
      · refine .inr ?_
        have := hk.2.resolve_left (by rw [h2.1]; decide)
        simpa [Order.of] using this
    · cases h5

/-- 題名: 依存先を加えても、順序は変わらない。加えた後に待つ相手は、加える前から待つ相手か、宣言されたソースである

変数:
* `sources` — 宣言されたソース
* `nodes` — 成果物から読み取ったノード
* `a` — 待たれるもの
* `b` — 待つもの -/
theorem implied_order {sources : List String} {nodes : List RawNode} {a b : String} (h : Earlier (orderEdges (impliedNodes sources nodes)) a b) :
    Earlier (orderEdges nodes) a b ∨ ∃ s ∈ sources, a = s ∨ Earlier (orderEdges nodes) a s := by
  have edge : ∀ {x y}, (x, y) ∈ orderEdges (impliedNodes sources nodes) → Earlier (orderEdges nodes) y x ∨ y ∈ sources := by
    intro x y h
    obtain ⟨n, hn, hy⟩ := List.mem_flatMap.1 h
    obtain ⟨hn, hk⟩ := List.mem_filter.1 hn
    have him := @implied_sound sources nodes n hn
    obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
    obtain ⟨y', hy, he⟩ := List.mem_map.1 hy
    cases he
    have hon : (impliedNodes sources nodes).flatMap (·.ordering) = nodes.flatMap (·.ordering) := by
      simp only [impliedNodes, List.flatMap_map]; rfl
    rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_append.1 hy with hy | hy
      · exact .inl (.dep (List.mem_flatMap.2 ⟨n0, List.mem_filter.2 ⟨h0, by rw [hon] at hk; exact hk⟩, List.mem_map.2 ⟨y, List.mem_append_left _ hy, rfl⟩⟩))
      · exact him hy
    · exact .inl (.dep (List.mem_flatMap.2 ⟨n0, List.mem_filter.2 ⟨h0, by rw [hon] at hk; exact hk⟩, List.mem_map.2 ⟨y, List.mem_append_right _ hy, rfl⟩⟩))
  induction h with
  | dep h => exact (edge h).imp id fun hs => ⟨_, hs, .inl rfl⟩
  | step h _ ih =>
    rcases ih with ih | ih
    · rcases edge h with h | h
      · exact .inl (ih.trans h)
      · exact .inr ⟨_, h, .inr ih⟩
    · exact .inr ih

theorem implied_from {sources : List String} {nodes : List RawNode} {n : RawNode} (hn : n ∈ impliedNodes sources nodes) :
    ∃ n0 ∈ nodes, ∃ deps more left, n = { n0 with declaredDeps := deps, implied := more, standing := left } := by
  obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
  exact ⟨n0, h0, _, _, _, rfl⟩

/-- 題名: ノードが始まるときに必ず在るとするテーブルは、宣言された依存をたどって必ず先に終わる、テーブルを作って残すノードのものである

**CREATE TABLE IF NOT EXISTS is passed over only for a table that is there.** A view, and a table whose maker has no order with the node, are never among them.

述べていないこと: 先に終わったノードの後で、ほかの誰かがテーブルを消さないこと（外部で確認する前提に挙げる）。

変数:
* `sources` — 宣言されたソース
* `nodes` — 成果物から読み取ったノード
* `n` — 依存先を加えた後のノード
* `t` — 必ず在るとするテーブル
* `m` — それを作るノード -/
theorem standing_sound {sources : List String} {nodes : List RawNode} {n : RawNode} (hn : n ∈ impliedNodes sources nodes) (hk : supportedNodeKind n.kind = true) {t : String}
    (ht : t ∈ n.standing) : ∃ m ∈ nodes, m.name = t ∧ m.leavesTable = true ∧ (Earlier (orderEdges nodes) t n.name ∨ t ∈ sources) := by
  have him := @implied_sound sources nodes n hn
  obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hn
  obtain ⟨h1, h2⟩ := List.mem_filter.1 ht
  simp only [Order.of, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map, List.mem_filter] at h2
  obtain ⟨m, ⟨hm, hl⟩, rfl⟩ := h2
  refine ⟨m, hm, rfl, hl, ?_⟩
  rcases List.mem_append.1 h1 with h1 | h1
  · exact .inl (.dep (List.mem_flatMap.2 ⟨n0, List.mem_filter.2 ⟨h0, by rw [show supportedNodeKind n0.kind = true from hk]; rfl⟩, List.mem_map.2 ⟨_, List.mem_append_left _ h1, rfl⟩⟩))
  · exact him h1

end Flowtract.Adapter

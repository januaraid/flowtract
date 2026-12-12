/-!
# Flowtract.Dependency — dependency closure of a final table

The dependency graph is taken from the official CLI compiled artifact (Dataform
compilation result / dbt manifest); its faithfulness is an external obligation. This
module specifies what the product must check on that artifact. `checkClosure g root S`
takes the claimed closure `S` **in topological order** (dependencies first) as a
certificate and checks:

* node names are unique, `S` has no duplicates, declared sources are not node names
  (duplicate ids);
* every reference in compiled SQL resolves to **exactly one** node or source
  (ambiguous / unresolved references);
* a reference of a node to itself is accepted only for `incremental` nodes and is a
  *state reference* (previous contents of the target), never a DAG dependency; a node
  never declares itself as a dependency (legitimate self-reference vs cycle);
* every declared dependency is referenced in SQL, and every non-self reference is
  declared (no hidden / phantom dependency);
* every declared dependency is a source or occurs **earlier** in `S` (cycles);
* every member of `S` other than the root is a declared dependency of a member of `S`
  (nothing added: a node the target does not depend on is not part of its closure).

Proved: reachable nodes are in `S` or are sources (`checkClosure_closed`), every member of
`S` is reachable from the root (`checkClosure_reachable`) — so `S` is exactly the reachable
nodes — the dependency relation restricted to reachable nodes is acyclic
(`checkClosure_acyclic`), and references resolve uniquely with self-references only as
incremental state (`checkClosure_refs`).

A kind of node the adapter does not know is carried as `NodeKind.other` with the name the
artifact gives it; it is never one of the supported kinds.
-/

namespace Flowtract.Dependency

inductive NodeKind where
  | table
  | view
  /-- 意味: ノードの種別の一つ「増分更新」。前回までの自分自身の内容を読んで更新するテーブル。

  例: 毎日、前日分だけを追記していく `mart.sales`。 -/
  | incremental
  | operation
  /-- A kind that is none of the above, with the name the compiled artifact gives it. An
  adapter never maps such a node to one of the other kinds.

  意味: ノードの種別の一つ「その他」。テーブル、ビュー、増分更新、操作のどれでもない種別で、
  コンパイル結果に書かれている種別の名前をそのまま持つ。対応する種類として扱われることはない。

  例: dbt の `snapshot` や `seed`、Dataform の `assertion`。 -/
  | other (name : String)
  deriving DecidableEq, Repr

/-- 意味: パイプラインのノード一つ（テーブル、ビュー、増分更新テーブル、操作）。名前、種別、
別名、宣言された依存先、コンパイル済み SQL の中の参照、コンパイル済み SQL の識別値からなる。

例: 名前 `mart.sales`、種別はテーブル、依存先 `stg.orders`、SQL の中の参照 `stg.orders` の
ノード。 -/
structure Node where
  /-- 意味: ノードの名前。例: `mart.sales`。 -/
  name : String
  /-- 意味: ノードの種別（テーブル、ビュー、増分更新、操作）。 -/
  kind : NodeKind
  /-- Other names under which SQL may refer to this node (e.g. unqualified names). -/
  aliases : List String
  /-- 意味: このノードが依存すると宣言されている相手（ノードまたはソース）の名前の一覧。
  例: `stg.orders`。 -/
  declaredDeps : List String
  /-- 意味: このノードのコンパイル済み SQL の中に現れる、他のテーブルなどへの参照の一覧。
  例: `stg.orders`。 -/
  sqlRefs : List String
  /-- Digest of the node's compiled SQL (bound into `ImplIdentity.closure`). -/
  sqlDigest : String
  deriving DecidableEq, Repr

/-- 意味: 公式のコンパイル結果から得た依存グラフ。パイプラインのノードの一覧と、外部から
与えられるソース（入力テーブル）の名前の一覧からなる。

例: ノード `mart.sales` と `stg.orders`、ソース `raw.orders` からなるグラフ。 -/
structure Graph where
  /-- 意味: グラフに含まれるノードの一覧。 -/
  nodes : List Node
  /-- 意味: 宣言されたソース（パイプラインの外から与えられる入力テーブル）の名前の一覧。
  例: `raw.orders`。 -/
  sources : List String
  deriving DecidableEq, Repr

/-- 意味: グラフの中から、その名前を持つノードを探す。なければ「なし」。

例: 上のグラフで `mart.sales` を探すと、そのノードが見つかる。 -/
def Graph.find? (g : Graph) (n : String) : Option Node := g.nodes.find? (·.name == n)

/-- The implementation-identity view of a checked closure: every node with its compiled
SQL digest, in certificate order. `none` if a name is not a compiled node.

意味: 依存先の一覧 `S` の各ノードに、そのコンパイル済み SQL の識別値を添えた一覧。実装の版を
特定するために使う。一覧の中にグラフのノードでない名前があれば「なし」。

例: `S` が `stg.orders`、`mart.sales` のとき、（`stg.orders`, `h0`）、（`mart.sales`, `h1`）。 -/
def closureIdentity (g : Graph) (S : List String) : Option (List (String × String)) :=
  S.mapM fun n => (g.find? n).map fun nd => (n, nd.sqlDigest)

/-- Everything a reference string may denote.

意味: 一つの参照の文字列が指しうるものすべて。名前または別名がその文字列に一致するノードと、
名前が一致するソース。

例: `orders` を別名に持つノードが `stg.orders` だけなら、`orders` の候補は `stg.orders` 一つ。 -/
def Graph.candidates (g : Graph) (ref : String) : List String :=
  (g.nodes.filter fun nd => nd.name == ref || nd.aliases.contains ref).map (·.name) ++
    g.sources.filter (· == ref)

/-- Unique resolution; `none` if unresolved or ambiguous.

意味: 参照の文字列が指す相手を一つに決める。候補がちょうど一つのときだけその名前を返し、
候補がないか複数あるときは「なし」。

例: `raw.orders` がソースとして一つだけあるとき、参照 `raw.orders` は `raw.orders` に決まる。 -/
def Graph.resolve (g : Graph) (ref : String) : Option String :=
  match g.candidates ref with
  | [x] => some x
  | _ => none

/-- DAG dependency edge (state self-references are not edges). -/
def Edge (g : Graph) (a b : String) : Prop :=
  ∃ node, g.find? a = some node ∧ b ∈ node.declaredDeps

/-- 意味: あるノードから別の名前へ、宣言された依存を一つ以上たどって行けること。

例: `mart.sales` が `stg.orders` に依存し、`stg.orders` が `raw.orders` に依存するとき、
`mart.sales` から `raw.orders` へ行ける。 -/
inductive Path (g : Graph) : String → String → Prop
  | single {a b : String} : Edge g a b → Path g a b
  | tail {a b c : String} : Path g a b → Edge g b c → Path g a c

/-- 意味: 起点 `root` から、宣言された依存を 0 回以上たどって届く名前であること。起点自身も
含む。最終テーブルが直接・間接に依存するものすべてを表す。

例: 起点 `mart.sales` から届くのは `mart.sales`、`stg.orders`、`raw.orders`。 -/
inductive Reach (g : Graph) (root : String) : String → Prop
  | refl : Reach g root root
  | step {m d : String} : Reach g root m → Edge g m d → Reach g root d

def nodeOk (g : Graph) (S : List String) (n : String) : Bool :=
  match g.find? n with
  | none => false
  | some node =>
    node.sqlRefs.all (fun r =>
      match g.resolve r with
      | some x => if x == n then node.kind == .incremental else node.declaredDeps.contains x
      | none => false) &&
    node.declaredDeps.all (fun d =>
      (g.sources.contains d || (S.contains d && decide (S.idxOf d < S.idxOf n))) &&
      node.sqlRefs.any (fun r => g.resolve r == some d))

/-- 意味: 名前 `n` が、起点 `root` 自身であるか、一覧 `S` の中のどれかのノードが依存先として
宣言している名前であること。最終テーブルが依存していないノードを一覧に混ぜていないかを
確かめるために使う。

例: 起点 `mart.sales`、`S` が `stg.orders`、`mart.sales` のとき、`stg.orders` は `mart.sales` の
依存先なので成り立つ。どのノードの依存先でもない `junk` については成り立たない。 -/
def neededIn (g : Graph) (root : String) (S : List String) (n : String) : Bool :=
  n == root || S.any fun m =>
    match g.find? m with
    | some node => node.declaredDeps.contains n
    | none => false

/-- 意味: 最終テーブル `root` の依存先の一覧として出された `S`（依存先が先に来る順）を、
グラフに照らして確かめる検査。ノード名と `S` に重複がないこと、`S` が `root` を含むこと、
ソースの名前がノード名と重ならないこと、`S` の各ノードについて SQL の中の参照がすべて一つに
決まり、宣言された依存と過不足なく対応し、依存先がソースか `S` の中でより前にあること
（自分自身への参照は増分更新のノードだけ）、`S` の各ノードが `root` 自身か `S` の中のノードの
依存先であること（`root` が依存していないノードを含まない）を確かめる。

例: 起点 `mart.sales`、`S` が `stg.orders`、`mart.sales` の順なら合格。順序が逆の場合、
`stg.orders` が抜けている場合、`mart.sales` が依存していないノードが混ざっている場合は不合格。 -/
def checkClosure (g : Graph) (root : String) (S : List String) : Bool :=
  decide (g.nodes.map (·.name)).Nodup && decide S.Nodup && S.contains root &&
    g.sources.all (fun s => g.nodes.all (fun nd => nd.name != s)) && S.all (nodeOk g S) &&
    S.all (neededIn g root S)

theorem find?_name {g : Graph} {n : String} {node : Node} (h : g.find? n = some node) :
    node.name = n ∧ node ∈ g.nodes := by
  unfold Graph.find? at h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

structure Facts (g : Graph) (root : String) (S : List String) : Prop where
  needed : ∀ n ∈ S, n = root ∨ ∃ m ∈ S, Edge g m n
  root : root ∈ S
  disjoint : ∀ s ∈ g.sources, ∀ nd ∈ g.nodes, nd.name ≠ s
  inS : ∀ n ∈ S, ∃ node, g.find? n = some node ∧
    (∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧
      (x = n → node.kind = .incremental) ∧ (x ≠ n → x ∈ node.declaredDeps)) ∧
    (∀ d ∈ node.declaredDeps, (d ∈ g.sources ∨ (d ∈ S ∧ S.idxOf d < S.idxOf n)) ∧
      ∃ r ∈ node.sqlRefs, g.resolve r = some d)
  namesNodup : (g.nodes.map (·.name)).Nodup
  closureNodup : S.Nodup

theorem checkClosure_facts (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : Facts g root S := by
  simp only [checkClosure, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hnd, hsnd⟩, hroot⟩, hdisj⟩, hall⟩, hneed⟩ := h
  refine ⟨fun n hn => ?_, hroot, fun s hs nd hnd' => hdisj s hs nd hnd', fun n hn => ?_, hnd,
    hsnd⟩
  · have hc := hneed n hn
    simp only [neededIn, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hc
    rcases hc with hc | ⟨m, hm, hc⟩
    · exact Or.inl hc
    · cases hf : g.find? m with
      | none => simp [hf] at hc
      | some node =>
        simp only [hf, List.contains_iff_mem] at hc
        exact Or.inr ⟨m, hm, node, hf, hc⟩
  have hc := hall n hn
  cases hf : g.find? n with
  | none => simp [nodeOk, hf] at hc
  | some node =>
    simp only [nodeOk, hf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hrefs, hdeps⟩ := hc
    refine ⟨node, rfl, fun r hr => ?_, fun d hd => hdeps d hd⟩
    have := hrefs r hr
    cases hres : g.resolve r with
    | none => simp [hres] at this
    | some x =>
      rw [hres] at this
      refine ⟨x, rfl, fun hx => ?_, fun hx => ?_⟩
      · simpa [hx] using this
      · simpa [hx] using this

theorem edge_from_S {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ S) (he : Edge g a b) :
    b ∈ g.sources ∨ (b ∈ S ∧ S.idxOf b < S.idxOf a) := by
  obtain ⟨node, hf, hb⟩ := he
  obtain ⟨node', hf', _, hdeps⟩ := F.inS a ha
  rw [hf] at hf'
  cases hf'
  exact (hdeps b hb).1

theorem no_edge_from_source {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ g.sources) (he : Edge g a b) : False := by
  obtain ⟨node, hf, _⟩ := he
  obtain ⟨hname, hmem⟩ := find?_name hf
  exact F.disjoint a ha node hmem hname

/-- Transitive dependency closure is contained in `S` ∪ sources.

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧（依存先が先に来る順）。例: `stg.orders`、`mart.sales`
* `n` — `root` から依存をたどって届く任意の名前。例: `raw.orders` -/
theorem checkClosure_closed (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n, Reach g root n → n ∈ S ∨ n ∈ g.sources := by
  have F := checkClosure_facts g root S h
  intro n hr
  induction hr with
  | refl => exact Or.inl F.root
  | step _ he ih =>
    rcases ih with hm | hm
    · rcases edge_from_S F hm he with hs | ⟨hS, _⟩
      · exact Or.inr hs
      · exact Or.inl hS
    · exact (no_edge_from_source F hm he).elim

/-- Nothing is added to the closure: every member of a checked closure is reachable from
the root. With `checkClosure_closed`, the checked closure is exactly the set of nodes
reachable from the root.

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧（依存先が先に来る順）。例: `stg.orders`、`mart.sales`
* `n` — `S` に含まれる任意のノードの名前。例: `stg.orders` -/
theorem checkClosure_reachable (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n ∈ S, Reach g root n := by
  have F := checkClosure_facts g root S h
  have key : ∀ k n, n ∈ S → S.length - S.idxOf n ≤ k → Reach g root n := by
    intro k
    induction k with
    | zero =>
      intro n hn hk
      have := List.idxOf_lt_length_of_mem hn
      omega
    | succ k ih =>
      intro n hn hk
      rcases F.needed n hn with hr | ⟨m, hm, he⟩
      · exact hr ▸ .refl
      · rcases edge_from_S F hm he with hs | ⟨_, hlt⟩
        · obtain ⟨node, hf, _⟩ := F.inS n hn
          obtain ⟨hname, hmem⟩ := find?_name hf
          exact (F.disjoint n hs node hmem hname).elim
        · have := List.idxOf_lt_length_of_mem hm
          exact .step (ih m hm (by omega)) he
  exact fun n hn => key _ n hn (Nat.le_refl _)

theorem path_decreases {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ S) (hp : Path g a b) :
    b ∈ g.sources ∨ (b ∈ S ∧ S.idxOf b < S.idxOf a) := by
  induction hp with
  | single he => exact edge_from_S F ha he
  | tail _ he ih =>
    rcases ih with hs | ⟨hS, hlt⟩
    · exact (no_edge_from_source F hs he).elim
    · rcases edge_from_S F hS he with hs' | ⟨hS', hlt'⟩
      · exact Or.inl hs'
      · exact Or.inr ⟨hS', Nat.lt_trans hlt' hlt⟩

/-- No node of the closure lies on a dependency cycle.

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧（依存先が先に来る順）。例: `stg.orders`、`mart.sales`
* `n` — `root` から依存をたどって届く任意の名前（依存をたどって自分に戻ることはない）。例: `stg.orders` -/
theorem checkClosure_acyclic (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n, Reach g root n → ¬ Path g n n := by
  have F := checkClosure_facts g root S h
  intro n hr hp
  rcases checkClosure_closed g root S h n hr with hS | hs
  · rcases path_decreases F hS hp with hs | ⟨_, hlt⟩
    · obtain ⟨node, hf, _⟩ := F.inS n hS
      obtain ⟨hname, hmem⟩ := find?_name hf
      exact F.disjoint n hs node hmem hname
    · exact Nat.lt_irrefl _ hlt
  · cases hp with
    | single he => exact no_edge_from_source F hs he
    | tail _ _ =>
      rename_i b hpb heb
      exact (path_first_source F hs hpb)
where
  path_first_source {g : Graph} {root : String} {S : List String} (F : Facts g root S)
      {a b : String} (ha : a ∈ g.sources) (hp : Path g a b) : False := by
    induction hp with
    | single he => exact no_edge_from_source F ha he
    | tail _ _ ih => exact ih

/-- Every SQL reference resolves to exactly one object; a self-reference is
allowed only as incremental state and is not a dependency.

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧（依存先が先に来る順）。例: `stg.orders`、`mart.sales`
* `n` — `S` に含まれる任意のノードの名前。例: `mart.sales`
* `node` — グラフの中でその名前を持つノード。例: 名前 `mart.sales` の増分更新のノード
* `r` — そのノードの SQL の中に現れる任意の参照。例: `stg.orders`
* `x` — その参照が指すと一つに決まった相手の名前。例: `stg.orders` -/
theorem checkClosure_refs (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n ∈ S, ∃ node, g.find? n = some node ∧
      n ∉ node.declaredDeps ∧
      ∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧
        (x = n → node.kind = .incremental) ∧ (x ≠ n → x ∈ node.declaredDeps) := by
  have F := checkClosure_facts g root S h
  intro n hn
  obtain ⟨node, hf, hrefs, hdeps⟩ := F.inS n hn
  refine ⟨node, hf, fun hself => ?_, hrefs⟩
  rcases (hdeps n hself).1 with hs | ⟨_, hlt⟩
  · obtain ⟨hname, hmem⟩ := find?_name hf
    exact F.disjoint n hs node hmem hname
  · exact Nat.lt_irrefl _ hlt

/-- 変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧（依存先が先に来る順）。例: `stg.orders`、`mart.sales` -/
theorem checkClosure_unique_names (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : (g.nodes.map (·.name)).Nodup :=
  (checkClosure_facts g root S h).namesNodup

/-! ### Examples -/

def salesNode : Node :=
  { name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"],
    sqlRefs := ["stg.orders"], sqlDigest := "h1" }

def ordersNode : Node :=
  { name := "stg.orders", kind := .view, aliases := ["orders"], declaredDeps := ["raw.orders"],
    sqlRefs := ["raw.orders"], sqlDigest := "h0" }

def exGraph : Graph := { nodes := [salesNode, ordersNode], sources := ["raw.orders"] }

/-- Positive: complete closure in topological order. -/
example : checkClosure exGraph "mart.sales" ["stg.orders", "mart.sales"] = true := by decide

/-- Negative: order violates dependencies (certificate is not topological). -/
example : checkClosure exGraph "mart.sales" ["mart.sales", "stg.orders"] = false := by decide

/-- Negative: missing transitive dependency. -/
example : checkClosure exGraph "mart.sales" ["mart.sales"] = false := by decide

/-- Negative: a node the target does not depend on is added to the closure. -/
def unrelatedNode : Node :=
  { name := "tmp.other", kind := .table, aliases := [], declaredDeps := ["raw.orders"],
    sqlRefs := ["raw.orders"], sqlDigest := "h2" }

example : checkClosure { exGraph with nodes := [salesNode, ordersNode, unrelatedNode] }
    "mart.sales" ["tmp.other", "stg.orders", "mart.sales"] = false := by decide

example : checkClosure { exGraph with nodes := [salesNode, ordersNode, unrelatedNode] }
    "mart.sales" ["stg.orders", "mart.sales"] = true := by decide

/-- Positive: an incremental model that reads its own previous state. -/
def incSales : Node :=
  { salesNode with kind := .incremental, sqlRefs := ["stg.orders", "mart.sales"] }

example : checkClosure { exGraph with nodes := [incSales, ordersNode] } "mart.sales"
    ["stg.orders", "mart.sales"] = true := by decide

/-- Negative: the same self-reference in a non-incremental table. -/
def selfTable : Node := { salesNode with sqlRefs := ["stg.orders", "mart.sales"] }

example : checkClosure { exGraph with nodes := [selfTable, ordersNode] } "mart.sales"
    ["stg.orders", "mart.sales"] = false := by decide

end Flowtract.Dependency

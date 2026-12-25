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
* a reference of a node to itself is accepted only in the **incremental query** of an
  `incremental` node. It is a reference to the *state of the node's table before the
  run* — an input of the run — and never a DAG dependency. A node never declares itself
  as a dependency, the query that creates a table never refers to that table, and a node
  that is not incremental has no incremental query (legitimate reference to the state
  before the run vs cycle);
* every non-self reference is declared (no hidden dependency). A declared dependency
  that no SQL reads is accepted: it orders the execution (`unread_dependency_accepted`);
* every declared dependency, read or not, is a source or occurs **earlier** in `S` (cycles);
* every member of `S` other than the root is a declared dependency of a member of `S`
  (nothing added: a node the target does not depend on is not part of its closure).

Proved: reachable nodes are in `S` or are sources (`checkClosure_closed`), every member of
`S` is reachable from the root (`checkClosure_reachable`) — so `S` is exactly the reachable
nodes — the dependency relation restricted to reachable nodes is acyclic
(`checkClosure_acyclic`, `dependency_cycle_rejected`), and references resolve uniquely
with self-references only as the state before the run, in the incremental query of an
incremental node (`checkClosure_refs`, `self_reference_only_incremental`,
`self_reference_nonincremental_rejected`, `creation_self_reference_rejected`).

A kind of node the adapter does not know is carried as `NodeKind.other` with the name the
artifact gives it; it is never one of the supported kinds.
-/

namespace Flowtract.Dependency

inductive NodeKind where
  | table
  | view
  /-- 意味: ノードの種別の一つ「増分更新」。テーブルが既にあるとき、作り直さずに、増分クエリの
  結果を既にある内容に適用して更新するテーブル。増分クエリは、自分のテーブルの更新前の状態を
  読んでよい。

  例: 毎日、前日分だけを追記していく `mart.sales`。 -/
  | incremental
  /-- 意味: ノードの種別の一つ「マテリアライズドビュー」。問い合わせの結果を BigQuery が持ち、もとのテーブルが変わると更新するビュー。
  Dataform の `materialized: true` を書いたビューと、dbt の `materialized_view`。

  例: 売上の日ごとの合計を持つ `mart.daily_revenue_mv`。 -/
  | materializedView
  | operation
  /-- A kind that is none of the above, with the name the compiled artifact gives it. An
  adapter never maps such a node to one of the other kinds.

  意味: ノードの種別の一つ「その他」。テーブル、ビュー、増分更新、操作のどれでもない種別で、
  コンパイル結果に書かれている種別の名前をそのまま持つ。対応する種類として扱われることはない。

  例: dbt の、宣言を読めない `snapshot`、Dataform の `assertion`。 -/
  | other (name : String)
  deriving DecidableEq, Repr

/-- 意味: 自分の行を書き込まれることが無く、読む文に、定義の問い合わせの結果として見える種別（論理ビューとマテリアライズドビュー）かどうか。 -/
def NodeKind.computed : NodeKind → Bool
  | .view | .materializedView => true
  | _ => false

/-- 意味: パイプラインのノード一つ（テーブル、ビュー、増分更新テーブル、操作）。名前、種別、
別名、宣言された依存先、コンパイル済み SQL の中の参照、コンパイル済みの定義の識別値、増分
クエリの中の参照からなる。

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
  /-- 意味: このノードのテーブルを作るクエリ（table・view の唯一のクエリ。増分更新のノードでは
  初回の作成と全件更新のクエリ）の中に現れる、他のテーブルなどへの参照の一覧。
  例: `stg.orders`。 -/
  sqlRefs : List String
  /-- Digest of the node's compiled definition (bound into `ImplIdentity.closure`): for a
  full-refresh node its compiled SQL; for an incremental node both compiled queries, the
  update method with its keys and the full-refresh setting.

  意味: このノードのコンパイル済みの定義の識別値。全件置換のノードではコンパイル済み SQL、増分
  更新のノードでは 2 つのクエリ・更新方式とキー・全件更新の指定をまとめたものから計算した値。 -/
  sqlDigest : String
  /-- References found in the compiled incremental query; `none` if the node has no
  incremental query. A reference to the node itself in this list is the reference to the
  state of the node's table before the run; it is not a dependency edge.

  意味: 増分クエリの中に現れる参照の一覧。増分クエリが無いノードでは「なし」。この一覧の中の
  自分自身への参照は、自分のテーブルの更新前の状態（入力の一部）への参照であり、依存の辺では
  ない。例: `stg.orders` と、自分自身 `mart.sales`。 -/
  incrementalRefs : Option (List String) := none
  /-- Features the artifact declares for this node that have no formal meaning: name and
  what is declared, as written in the artifact. Carried so that the node is rejected as
  unsupported, with the feature named — never dropped (`Flowtract.supportedKind`).

  意味: 成果物がこのノードについて宣言している機能のうち、形式的な意味を定めていないものの一覧
  （機能の名前と、宣言されている内容。成果物に書かれたまま）。読み飛ばさずに運び、このノードを
  「対応範囲外」として退けるために持つ。
  例: （`max_staleness`、`INTERVAL 1 HOUR`）、（`disabled`、`true`）。 -/
  declaredUnsupported : List (String × String) := []
  /-- 意味: 成果物がこのノードの依存先として挙げるもののうち、操作が自分の名前のほかに残すテーブルと、それを残す操作の名前の組。`declaredDeps` には、
  テーブルの代わりに操作が入る。
  例: 操作 `ops.audit` が作る `mart.audit` を依存先に挙げるノードなら、（`mart.audit`、`ops.audit`）。 -/
  leftDeps : List (String × String) := []
  /-- 意味: `declaredDeps` のうち、成果物がこのノードの依存先として、その名前では挙げていない操作。操作が残す別のテーブルを挙げているために、入っている。
  例: `mart.audit` だけを依存先に挙げ、それを作る操作 `ops.audit` を挙げないノードなら、`ops.audit`。 -/
  standIns : List String := []
  deriving DecidableEq, Repr

/-- 意味: ノードの SQL の中の参照すべて。作成のクエリの中の参照と、あれば増分クエリの中の参照。

例: `stg.orders`（作成のクエリ）と、`stg.orders`・`mart.sales`（増分クエリ）。 -/
def Node.allRefs (nd : Node) : List String := nd.sqlRefs ++ nd.incrementalRefs.getD []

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

/-- 意味: 一覧 `S` の中のノード `n` についての検査。作成のクエリの中の参照は、どれも一つに
決まり、自分自身ではなく、宣言された依存先であること。増分クエリがあるのは種別が増分更新の
ときで、かつそのときに限ること。増分クエリの中の参照は、どれも一つに決まり、自分自身（更新前の
状態への参照）か、宣言された依存先であること。宣言された依存先は、SQL が読むかどうかによらず、
どれもソースか `S` の中でより前にあること。

例: 種別が table のノードの SQL が自分自身を参照していれば不合格。種別が増分更新のノードの
増分クエリが自分自身を参照するのは合格。 -/
def nodeOk (g : Graph) (S : List String) (n : String) : Bool :=
  match g.find? n with
  | none => false
  | some node =>
    node.sqlRefs.all (fun r =>
      match g.resolve r with
      | some x => x != n && node.declaredDeps.contains x
      | none => false) &&
    (match node.incrementalRefs with
     | none => node.kind != .incremental
     | some refs => node.kind == .incremental && refs.all (fun r =>
        match g.resolve r with
        | some x => x == n || node.declaredDeps.contains x
        | none => false)) &&
    node.declaredDeps.all (fun d => g.sources.contains d || (S.contains d && decide (S.idxOf d < S.idxOf n)))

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
決まり、宣言された依存先であること、宣言された依存先が、読まれないものも含めて、ソースか `S` の中でより前にあること
（自分自身への参照は、増分更新のノードの増分クエリの中だけ。それは更新前の状態への参照で
あり、依存ではない）、`S` の各ノードが `root` 自身か `S` の中のノードの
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
    (∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧ x ≠ n ∧ x ∈ node.declaredDeps) ∧
    (node.incrementalRefs = none → node.kind ≠ .incremental) ∧
    (∀ refs, node.incrementalRefs = some refs → node.kind = .incremental ∧
      ∀ r ∈ refs, ∃ x, g.resolve r = some x ∧ (x ≠ n → x ∈ node.declaredDeps)) ∧
    (∀ d ∈ node.declaredDeps, d ∈ g.sources ∨ (d ∈ S ∧ S.idxOf d < S.idxOf n))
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
    simp only [nodeOk, hf, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
    obtain ⟨⟨hrefs, hinc⟩, hdeps⟩ := hc
    refine ⟨node, rfl, fun r hr => ?_, fun hnone => ?_, fun refs hsome => ?_,
      fun d hd => hdeps d hd⟩
    · have := hrefs r hr
      cases hres : g.resolve r with
      | none => simp [hres] at this
      | some x =>
        rw [hres] at this
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at this
        exact ⟨x, rfl, this.1, this.2⟩
    · rw [hnone] at hinc
      simpa using hinc
    · rw [hsome] at hinc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hinc
      refine ⟨hinc.1, fun r hr => ?_⟩
      have := hinc.2 r hr
      cases hres : g.resolve r with
      | none => simp [hres] at this
      | some x =>
        rw [hres] at this
        simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
        exact ⟨x, rfl, fun hx => this.resolve_left hx⟩

/-- 題名: 依存閉包の検査に通ったなら、ソースの名前と同じ名前のノードは無い

**検査に通ったなら、どのノードの名前も、ソースの名前ではない。** 閉包に入れるべきノードが、同じ名前の
ソースとして扱われて抜けることは無い。

変数:
* `g` — 依存グラフ。例: ノード `mart.sales`、`stg.orders`、ソース `raw.orders`
* `root` — 最終テーブルの名前。例: `mart.sales`
* `S` — 検査に通った依存閉包。例: `stg.orders`、`mart.sales`
* `s` — ソースの名前。例: `raw.orders`
* `nd` — グラフのノード。例: `stg.orders` -/
theorem checkClosure_disjoint (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ s ∈ g.sources, ∀ nd ∈ g.nodes, nd.name ≠ s :=
  (checkClosure_facts g root S h).disjoint

theorem edge_from_S {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ S) (he : Edge g a b) :
    b ∈ g.sources ∨ (b ∈ S ∧ S.idxOf b < S.idxOf a) := by
  obtain ⟨node, hf, hb⟩ := he
  obtain ⟨node', hf', _, _, _, hdeps⟩ := F.inS a ha
  rw [hf] at hf'
  cases hf'
  exact hdeps b hb

theorem no_edge_from_source {g : Graph} {root : String} {S : List String} (F : Facts g root S)
    {a b : String} (ha : a ∈ g.sources) (he : Edge g a b) : False := by
  obtain ⟨node, hf, _⟩ := he
  obtain ⟨hname, hmem⟩ := find?_name hf
  exact F.disjoint a ha node hmem hname

/-- 題名: 依存閉包の検査に通ったなら、対象から依存をたどって届く名前はどれも、閉包の中にあるかソースである

Transitive dependency closure is contained in `S` ∪ sources.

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

/-- 題名: 依存閉包の検査に通ったなら、閉包のどのノードも、対象から依存をたどって届く

Nothing is added to the closure: every member of a checked closure is reachable from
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

/-- 題名: 依存閉包の検査に通ったなら、対象から届くどの名前も、宣言された依存をたどって自分に戻らない

No node of the closure lies on a dependency cycle.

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

/-- 題名: 依存閉包の検査に通ったなら、どのノードも自分を依存先に宣言せず、作成のクエリの参照は自分以外の依存先に、増分クエリの参照は自分か依存先に一意に解決する

Every SQL reference resolves to exactly one object. A reference in the query that
creates the table never resolves to the node itself and is a declared dependency. A node
has an incremental query only if it is incremental, and a reference in the incremental
query is either a declared dependency or the node itself — the state of its table before
the run, which is not a dependency: no node declares itself as a dependency.

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧（依存先が先に来る順）。例: `stg.orders`、`mart.sales`
* `n` — `S` に含まれる任意のノードの名前。例: `mart.sales`
* `node` — グラフの中でその名前を持つノード。例: 名前 `mart.sales` の増分更新のノード
* `r` — そのノードの作成のクエリの中に現れる任意の参照。例: `stg.orders`
* `x` — その参照が指すと一つに決まった相手の名前。例: `stg.orders`
* `refs` — そのノードの増分クエリの中の参照の一覧（増分クエリがあるとき）。例: `stg.orders` と `mart.sales`
* `r#2` — 増分クエリの中に現れる任意の参照。例: `mart.sales`（自分のテーブルの更新前の状態）
* `x#2` — その参照が指すと一つに決まった相手の名前。例: `mart.sales` -/
theorem checkClosure_refs (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : ∀ n ∈ S, ∃ node, g.find? n = some node ∧
      n ∉ node.declaredDeps ∧
      (∀ r ∈ node.sqlRefs, ∃ x, g.resolve r = some x ∧ x ≠ n ∧ x ∈ node.declaredDeps) ∧
      ∀ refs, node.incrementalRefs = some refs → node.kind = .incremental ∧
        ∀ r ∈ refs, ∃ x, g.resolve r = some x ∧ (x ≠ n → x ∈ node.declaredDeps) := by
  have F := checkClosure_facts g root S h
  intro n hn
  obtain ⟨node, hf, hrefs, _, hinc, hdeps⟩ := F.inS n hn
  refine ⟨node, hf, fun hself => ?_, hrefs, hinc⟩
  rcases hdeps n hself with hs | ⟨_, hlt⟩
  · obtain ⟨hname, hmem⟩ := find?_name hf
    exact F.disjoint n hs node hmem hname
  · exact Nat.lt_irrefl _ hlt

/-- 題名: 依存閉包の検査に通ったなら、閉包のノードの SQL の参照のうち自分自身に解決するものは、増分更新のノードの増分クエリの中にだけある

**依存閉包の検査に通ったなら、ノードが自分自身を参照するのは、増分更新のノードの増分
クエリの中だけである。** 閉包のノードの SQL の参照（作成のクエリまたは増分クエリの中）が
そのノード自身に解決されるなら、そのノードの種別は増分更新であり、その参照は作成のクエリの
中には無く、増分クエリの中にある。この参照は、自分のテーブルの更新前の状態への参照である。

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: 増分更新のノード `mart.sales` と `stg.orders`、ソース `raw.orders` のグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧（依存先が先に来る順）。例: `stg.orders`、`mart.sales`
* `n` — `S` に含まれるノードの名前。例: `mart.sales`
* `node` — グラフの中でその名前を持つノード。例: 増分更新のノード `mart.sales`
* `r` — そのノードの SQL の中の参照で、そのノード自身に解決されるもの。例: `mart.sales`
* `refs` — そのノードの増分クエリの中の参照の一覧。例: `stg.orders` と `mart.sales` -/
theorem self_reference_only_incremental (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) (n : String) (hn : n ∈ S) (node : Node)
    (hf : g.find? n = some node) (r : String) (hr : r ∈ node.allRefs)
    (hself : g.resolve r = some n) :
    node.kind = .incremental ∧ r ∉ node.sqlRefs ∧
      ∃ refs, node.incrementalRefs = some refs ∧ r ∈ refs := by
  obtain ⟨node', hf', _, hrefs, hinc⟩ := checkClosure_refs g root S h n hn
  rw [hf] at hf'
  cases hf'
  have hnot : r ∉ node.sqlRefs := by
    intro hm
    obtain ⟨x, hx, hne, _⟩ := hrefs r hm
    rw [hself] at hx
    exact hne (Option.some.inj hx).symm
  cases hir : node.incrementalRefs with
  | none =>
    simp only [Node.allRefs, hir, Option.getD_none, List.append_nil] at hr
    exact absurd hr hnot
  | some refs =>
    simp only [Node.allRefs, hir, Option.getD_some, List.mem_append] at hr
    exact ⟨(hinc refs hir).1, hnot, refs, rfl, hr.resolve_left hnot⟩

/-- 題名: 依存閉包の一覧にある、増分更新でないノードの SQL が自分自身を参照していれば、依存閉包の検査に通らない

**依存閉包の一覧にある、増分更新でないノードが自分自身を参照していれば、依存閉包の検査に通らない。**

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: 自分自身を読む table のノード `mart.sales` を含むグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 依存先の一覧として出された並び。例: `stg.orders`、`mart.sales`
* `n` — `S` に含まれるノードの名前。例: `mart.sales`
* `node` — グラフの中でその名前を持つ、増分更新でないノード。例: 種別が table の `mart.sales`
* `r` — そのノードの SQL の中の参照で、そのノード自身に解決されるもの。例: `mart.sales` -/
theorem self_reference_nonincremental_rejected (g : Graph) (root : String) (S : List String)
    (n : String) (hn : n ∈ S) (node : Node) (hf : g.find? n = some node)
    (hk : node.kind ≠ .incremental) (r : String) (hr : r ∈ node.allRefs)
    (hself : g.resolve r = some n) : checkClosure g root S = false := by
  cases h : checkClosure g root S with
  | false => rfl
  | true => exact absurd (self_reference_only_incremental g root S h n hn node hf r hr hself).1 hk

/-- 題名: 依存閉包の一覧にあるノードの、テーブルを作るクエリが自分自身を参照していれば、ノードの種別によらず、依存閉包の検査に通らない

**依存閉包の一覧にあるノードの、テーブルを作るクエリが自分自身を参照していれば、ノードの種別が何であっても、
依存閉包の検査に通らない。** 作成のクエリが評価されるとき、参照できる更新前の状態は無い。増分更新の
ノードであっても同じである。

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: 作成のクエリが自分自身を読む増分更新のノード `mart.sales` を含むグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 依存先の一覧として出された並び。例: `stg.orders`、`mart.sales`
* `n` — `S` に含まれるノードの名前。例: `mart.sales`
* `node` — グラフの中でその名前を持つノード。例: 増分更新のノード `mart.sales`
* `r` — そのノードの作成のクエリの中の参照で、そのノード自身に解決されるもの。例: `mart.sales` -/
theorem creation_self_reference_rejected (g : Graph) (root : String) (S : List String)
    (n : String) (hn : n ∈ S) (node : Node) (hf : g.find? n = some node) (r : String)
    (hr : r ∈ node.sqlRefs) (hself : g.resolve r = some n) : checkClosure g root S = false := by
  cases h : checkClosure g root S with
  | false => rfl
  | true =>
    exact absurd hr (self_reference_only_incremental g root S h n hn node hf r
      (List.mem_append_left _ hr) hself).2.1

/-- 題名: 依存閉包の検査に通ったなら、閉包のノードが増分更新であることと、増分クエリを持つことは同値である

**依存閉包の検査に通ったなら、増分クエリを持つのは増分更新のノードで、かつ増分更新の
ノードは必ず増分クエリを持つ。**

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: 増分更新のノード `mart.sales` を含むグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧。例: `stg.orders`、`mart.sales`
* `n` — `S` に含まれるノードの名前。例: `mart.sales`
* `node` — グラフの中でその名前を持つノード。例: 増分更新のノード `mart.sales` -/
theorem checkClosure_incremental_declared (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) (n : String) (hn : n ∈ S) (node : Node)
    (hf : g.find? n = some node) :
    node.kind = .incremental ↔ node.incrementalRefs ≠ none := by
  obtain ⟨node', hf', _, hnone, hsome, _⟩ := (checkClosure_facts g root S h).inS n hn
  rw [hf] at hf'
  cases hf'
  constructor
  · exact fun hk hn' => hnone hn' hk
  · intro hne
    cases hir : node.incrementalRefs with
    | none => exact absurd hir hne
    | some refs => exact (hsome refs hir).1

/-- 題名: 宣言された依存をたどって自分に戻るノードが一覧にあれば、依存閉包の検査に通らない

**宣言された依存をたどって自分に戻るノード（循環）が一覧にあれば、依存閉包の検査に
通らない。** 2 つ以上のノードをまたぐ循環も、自分自身を依存先として宣言することも含む。
増分更新のノードどうしが互いを読む場合も、循環として退ける: 更新前の状態への参照として
認められるのは、自分自身のテーブルへの参照だけである。

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: `a` が `b` に、`b` が `a` に依存するグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `a`
* `S` — 依存先の一覧として出された並び。例: `b`、`a`
* `n` — `S` に含まれ、宣言された依存をたどって自分に戻るノードの名前。例: `a` -/
theorem dependency_cycle_rejected (g : Graph) (root : String) (S : List String) (n : String)
    (hn : n ∈ S) (hp : Path g n n) : checkClosure g root S = false := by
  cases h : checkClosure g root S with
  | false => rfl
  | true =>
    exact absurd hp (checkClosure_acyclic g root S h n (checkClosure_reachable g root S h n hn))

/-- 題名: 依存閉包の検査に通ったなら、依存グラフのノードの名前に重複は無い

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: ノード `mart.sales`、`stg.orders` とソース `raw.orders` のグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧（依存先が先に来る順）。例: `stg.orders`、`mart.sales` -/
theorem checkClosure_unique_names (g : Graph) (root : String) (S : List String)
    (h : checkClosure g root S = true) : (g.nodes.map (·.name)).Nodup :=
  (checkClosure_facts g root S h).namesNodup

theorem facts_checkClosure (g : Graph) (root : String) (S : List String) (F : Facts g root S) :
    checkClosure g root S = true := by
  simp only [checkClosure, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨F.namesNodup, F.closureNodup⟩, F.root⟩, F.disjoint⟩, fun n hn => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨node, hf, hrefs, hnone, hsome, hdeps⟩ := F.inS n hn
    simp only [nodeOk, hf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq]
    refine ⟨⟨fun r hr => ?_, ?_⟩, hdeps⟩
    · obtain ⟨x, hx, hne, hd⟩ := hrefs r hr
      simp [hx, hne, hd]
    · cases hi : node.incrementalRefs with
      | none => simpa using hnone hi
      | some refs =>
        obtain ⟨hk, hr⟩ := hsome refs hi
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
        refine ⟨hk, fun r h => ?_⟩
        obtain ⟨x, hx, hd⟩ := hr r h
        by_cases he : x = n <;> simp_all
  · simp only [neededIn, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    rcases F.needed n hn with h | ⟨m, hm, node, hf, hd⟩
    · exact .inl h
    · exact .inr ⟨m, hm, by simp [hf, hd]⟩

/-- 意味: 依存グラフ `g` で、ノード `n` の依存先の宣言に `d` を加えたもの。SQL の中の参照は変えない。

例: `mart.sales` に、SQL が読まない `ops.audit` への依存を書き足したグラフ。 -/
def Graph.declare (g : Graph) (n d : String) : Graph :=
  { g with nodes := g.nodes.map fun x => if x.name = n then { x with declaredDeps := d :: x.declaredDeps } else x }

/-- 題名: 依存閉包の検査に通るなら、SQL が読まない依存先を宣言に加えても、それがソースか、閉包の中でそのノードより前にある限り、検査に通る

**宣言だけして読まない依存先は、断る理由にならない。** 実行の順序のためだけに宣言した依存先を加えても、SQL の中の参照は
変わらない。検査が宣言された依存先に求めるのは、ソースであるか、並びでそのノードより前にあることだけである。

述べていないこと: 加えた依存先が閉包に無いとき。閉包は宣言された依存先のすべてを含むので、そのときは閉包のほうが変わる。

変数:
* `g` — 公式のコンパイル結果から得た依存グラフ。例: ノード `mart.sales`、`ops.audit` とソース `raw.orders` のグラフ
* `root` — 検証の対象である最終テーブルの名前。例: `mart.sales`
* `S` — 検査に合格した依存先の一覧（依存先が先に来る順）。例: `ops.audit`、`mart.sales`
* `n` — 依存先の宣言を加えるノードの名前。例: `mart.sales`
* `d` — 加える依存先の名前。例: `ops.audit` -/
theorem unread_dependency_accepted (g : Graph) (root : String) (S : List String) (h : checkClosure g root S = true)
    (n d : String) (hd : d ∈ g.sources ∨ (d ∈ S ∧ S.idxOf d < S.idxOf n)) :
    checkClosure (g.declare n d) root S = true := by
  have F := checkClosure_facts g root S h
  let up (x : Node) : Node := if x.name = n then { x with declaredDeps := d :: x.declaredDeps } else x
  have name (x : Node) : (up x).name = x.name := by simp only [up]; split <;> rfl
  have grow (x : Node) : ∀ t ∈ x.declaredDeps, t ∈ (up x).declaredDeps := by
    intro t ht; simp only [up]; split
    · exact List.mem_cons_of_mem _ ht
    · exact ht
  have names : (g.declare n d).nodes.map (·.name) = g.nodes.map (·.name) := by
    show (g.nodes.map up).map _ = _
    rw [List.map_map]; exact List.map_congr_left fun x _ => name x
  have find (m : String) : (g.declare n d).find? m = (g.find? m).map up := by
    show (g.nodes.map up).find? _ = _
    rw [List.find?_map]
    simp only [Function.comp_def, name]; rfl
  have resolve (r : String) : (g.declare n d).resolve r = g.resolve r := by
    have : (g.declare n d).candidates r = g.candidates r := by
      show ((g.nodes.map up).filter _).map _ ++ _ = _
      rw [List.filter_map, List.map_map]
      have e : ((fun nd : Node => nd.name == r || nd.aliases.contains r) ∘ up) = fun nd => nd.name == r || nd.aliases.contains r := by
        funext x; simp only [Function.comp_apply, up]; split <;> rfl
      rw [e]; exact congrArg (· ++ _) (List.map_congr_left fun x _ => name x)
    unfold Graph.resolve; rw [this]
  refine facts_checkClosure _ _ _ ⟨fun m hm => ?_, F.root, ?_, fun m hm => ?_, names ▸ F.namesNodup, F.closureNodup⟩
  · rcases F.needed m hm with h | ⟨k, hk, node, hf, hx⟩
    · exact .inl h
    · exact .inr ⟨k, hk, up node, by rw [find, hf]; rfl, grow node _ hx⟩
  · intro s hs nd hnd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hnd
    exact fun e => F.disjoint s hs x hx ((name x).symm.trans e)
  · obtain ⟨node, hf, hrefs, hnone, hsome, hdeps⟩ := F.inS m hm
    have hs : (up node).sqlRefs = node.sqlRefs ∧ (up node).incrementalRefs = node.incrementalRefs ∧ (up node).kind = node.kind := by
      simp only [up]; split <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨up node, by rw [find, hf]; rfl, ?_, ?_, ?_, ?_⟩
    · rw [hs.1]; intro r hr
      obtain ⟨x, h1, h2, h3⟩ := hrefs r hr
      exact ⟨x, by rw [resolve, h1], h2, grow node x h3⟩
    · rw [hs.2.1, hs.2.2]; exact hnone
    · rw [hs.2.1, hs.2.2]; intro refs hr
      refine ⟨(hsome refs hr).1, fun r h => ?_⟩
      obtain ⟨x, h1, h2⟩ := (hsome refs hr).2 r h
      exact ⟨x, by rw [resolve, h1], fun hx => grow node x (h2 hx)⟩
    · intro t ht
      simp only [up] at ht
      split at ht
      · rename_i hn
        rcases List.mem_cons.1 ht with rfl | ht
        · rwa [← hn, (find?_name hf).1] at hd
        · exact hdeps t ht
      · exact hdeps t ht

/-! ### Examples

Three accepted closures. They show that the check accepts something, so that the theorems
above of the form "a closure that passes the check has the property" do not hold vacuously,
and that the two things the check must not refuse are not refused: a node outside the
closure, and the reference of an incremental query to the state of its own table before the
run. What the check refuses is stated by the general theorems and has no examples here: a
dependency that is missing or comes later (`checkClosure_closed`, `edge_from_S`), a node the
target does not depend on (`checkClosure_reachable`), a reference to the node's own table
outside an incremental query (`self_reference_nonincremental_rejected`,
`creation_self_reference_rejected`), an incremental query without the kind or the kind
without the query (`checkClosure_incremental_declared`), a cycle
(`dependency_cycle_rejected`).

Two refused closures are kept at the end as fidelity examples (a missing transitive
dependency, a cycle of two nodes). They are instances of those theorems, and they are not
kept to confirm the theorems again: they evaluate `checkClosure` directly, without going
through the relations `Edge`, `Reach` and `Path` in which the theorems are stated. If one
of those relations were defined too small, the theorems would say less than their words
and would still be proved; these two evaluations would not change. -/

def salesNode : Node :=
  { name := "mart.sales", kind := .table, aliases := [], declaredDeps := ["stg.orders"],
    sqlRefs := ["stg.orders"], sqlDigest := "h1" }

def ordersNode : Node :=
  { name := "stg.orders", kind := .view, aliases := ["orders"], declaredDeps := ["raw.orders"],
    sqlRefs := ["raw.orders"], sqlDigest := "h0" }

def exGraph : Graph := { nodes := [salesNode, ordersNode], sources := ["raw.orders"] }

/-- Positive: complete closure in topological order. -/
example : checkClosure exGraph "mart.sales" ["stg.orders", "mart.sales"] = true := by decide

/-- A node the target does not depend on, in the graph and outside the closure. -/
def unrelatedNode : Node :=
  { name := "tmp.other", kind := .table, aliases := [], declaredDeps := ["raw.orders"],
    sqlRefs := ["raw.orders"], sqlDigest := "h2" }

example : checkClosure { exGraph with nodes := [salesNode, ordersNode, unrelatedNode] }
    "mart.sales" ["stg.orders", "mart.sales"] = true := by decide

/-- Positive: an incremental model whose incremental query reads the state of its own
table before the run. The reference is in `incrementalRefs`; it is not a declared
dependency. -/
def incSales : Node :=
  { salesNode with kind := .incremental, incrementalRefs := some ["stg.orders", "mart.sales"] }

example : checkClosure { exGraph with nodes := [incSales, ordersNode] } "mart.sales"
    ["stg.orders", "mart.sales"] = true := by decide

/-- Fidelity example (see the head of this section): a closure that lacks a transitive
dependency of the target is refused. Evaluated directly. -/
example : checkClosure exGraph "mart.sales" ["mart.sales"] = false := by decide

/-- Two incremental models that read each other. Only a reference to the node's own table
is a reference to a state before the run; this is a dependency cycle. -/
def cycleA : Node :=
  { name := "a", kind := .incremental, aliases := [], declaredDeps := ["b"], sqlRefs := ["b"],
    sqlDigest := "ha", incrementalRefs := some ["b", "a"] }

def cycleB : Node :=
  { name := "b", kind := .incremental, aliases := [], declaredDeps := ["a"], sqlRefs := ["a"],
    sqlDigest := "hb", incrementalRefs := some ["a", "b"] }

/-- Fidelity example: a cycle of two nodes is refused, in whatever order the closure is
presented. Evaluated directly. -/
example : checkClosure { nodes := [cycleA, cycleB], sources := [] } "a" ["b", "a"] = false := by
  decide

example : checkClosure { nodes := [cycleA, cycleB], sources := [] } "a" ["a", "b"] = false := by
  decide

end Flowtract.Dependency

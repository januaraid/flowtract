import Flowtract.Adapter.Order

/-!
# Reading what earlier runs left in a table

A node may read a table of the project whose maker runs after it. It then finds what earlier runs left there, and in a first run no table at all. The
artifact declares no dependency, and none would be right: the rows are not those this run makes.

Such a table is an input that has a state. It is modelled by a node of its own, `<table> (before)`, that keeps its content between the runs, as an incremental table does: where the
table is there, a run leaves it as it is; where it is not, the node fails, as the statement that reads the table does. So the first run is one of the cases of every goal,
the columns are a premise about the shape only, and nothing about the rows is known but what the author states of `<table> (before)`; it is reported as an outside confirmation.
Nothing is derived from the SQL of the maker: that SQL can have been another one when the rows were written.

The author asks for this by declaring the columns under that name. Without the declaration the read stays refused, with the reason (`Translate.sightText`).
-/

namespace Flowtract.Adapter

/-- 意味: 前までの実行が残した内容を表す名前の、終わりの印。BigQuery のテーブルの名前に括弧は使えない。 -/
def pastSuffix : String := " (before)"

/-- 意味: テーブル `t` に前までの実行が残した内容の名前。例: `p.d.t (before)`。 -/
def pastName (t : String) : String := t ++ pastSuffix

/-- 意味: 名前が、前までの実行が残した内容の名前（`pastName`）の形であること。 -/
def isPastName (n : String) : Bool := pastSuffix.toList.isSuffixOf n.toList

/-- 意味: `pastName` から、もとのテーブルの名前。その形でない名前は、そのまま。 -/
def pastTable (n : String) : String := if isPastName n then String.ofList (n.toList.take (n.length - pastSuffix.length)) else n

/-- 意味: ノード `n` の SQL に書かれたテーブルの名前 `t` が、`n` にとって表すもの。前までの実行が残した内容を読むテーブルでは、その内容の名前。ほかでは、そのまま。 -/
def RawNode.meant (n : RawNode) (t : String) : String := if n.past.contains t then pastName t else t

#guard pastTable (pastName "p.d.t") == "p.d.t" && isPastName (pastName "p.d.t") && !isPastName "p.d.t"

mutual
/-- 意味: 列の型を、SQL に書く形にしたもの。長さ、桁、NOT NULL は書かない。 -/
def typeSql : Schema.ColType → String
  | .range e => "RANGE<" ++ typeSql e ++ ">"
  | .struct fs => "STRUCT<" ++ ", ".intercalate (fieldsSql fs) ++ ">"
  | t => t.name
def fieldsSql : List Schema.Field → List String
  | [] => []
  | .mk n t m :: fs => (backquoted n ++ " " ++ if m = .repeated then "ARRAY<" ++ typeSql t ++ ">" else typeSql t) :: fieldsSql fs
end

/-- **The query that stands for the missing table**: one row whose filter always fails, with the columns of the table.

意味: テーブルがまだ無い実行を表す問い合わせ。宣言された列を持ち、必ず失敗する。 -/
def missingQuery (t : Schema.Table) : String :=
  "SELECT " ++ ", ".intercalate (t.columns.map fun c =>
    "CAST(NULL AS " ++ (if c.mode = .repeated then "ARRAY<" ++ typeSql c.type ++ ">" else typeSql c.type) ++ ") AS " ++ backquoted c.name) ++
    " FROM (SELECT 1 AS `one`) WHERE CAST(ERROR('the table is not there before the first run') AS BOOL)"

/-- 意味: 前までの実行が残した内容を表すノード。`t` は、作者の宣言（名前は `pastName`）。テーブルが在る実行では何も送らず、内容はそのままである。無い実行では、必ず失敗する（`missingQuery`）。
全件更新は無い。 -/
def pastNode (t : Schema.Table) : RawNode where
  name := t.table
  kind := .incremental
  aliases := []
  declaredDeps := []
  compiledSql := some (missingQuery t)
  incremental := some {
    query := some ("SELECT * FROM " ++ backquoted t.table ++ " WHERE FALSE"), strategy := none, uniqueKey := .columns [], update := .append, fullRefresh := .never
    statement := .dataform { method := .insert } }
  relation := backquoted t.table
  runs := { incremental := [] }

/-- 意味: 前までの実行が残した内容として読めない理由。`n` は読むノード、`d` は作者の宣言、`t` はテーブル、`maker` はそれを作るノード、`writers` は、プロジェクトの要素の送る SQL。

* 論理ビューとマテリアライズドビューは、読まれるたびに計算されるので、いつの内容を読むかが、読むノードによって違う。
* `t` がビューなら、前までの実行が残したのは、行ではなく、古い定義である。
* 行が期限で消えるテーブルは、1 回の実行の中でも内容が変わる。
* ほかに `t` へ書く要素があれば、それも、読むノードの後でなければならない。 -/
def earlierFault? (o : Order) (writers : List Writer) (maker : Option RawNode) (d : Schema.Table) (n : RawNode) (t : String) : Option String :=
  if n.kind.computed then some "the node is a view, which is computed when it is read: which contents it finds depends on the reader"
  else if maker.any (·.kind.computed) then some "it is a view, so that earlier runs left an older definition there and no rows"
  else if d.expires.loses || maker.any (·.expires.loses) then some "it loses rows by age, so that its contents can change while the node reads them"
  else if d.columns.isEmpty || d.columns.any fun c => c.pseudo || c.collation.isSome || c.tooFine then
    some ("the declaration of " ++ d.table ++ " has a pseudo column, a collation or a TIMESTAMP finer than microseconds, or no column at all")
  else (writers.find? fun w => (w.writes t || w.fills t) && !(o.before w.name).contains n.name).map fun w =>
    w.name ++ " may write it as well, and no declared order makes " ++ w.name ++ " wait for the node"

theorem earlierFault_none {nodes : List RawNode} {sources : List String} {writers : List Writer} {maker : Option RawNode} {d : Schema.Table} {n : RawNode} {t : String}
    (h : earlierFault? (Order.of nodes sources) writers maker d n t = none) :
    ∀ w ∈ writers, (w.writes t || w.fills t) = true → Earlier (orderEdges nodes) n.name w.name := by
  intro w hw ht
  unfold earlierFault? at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) w hw
  rw [ht, Bool.true_and, Bool.not_eq_true, Bool.not_eq_false'] at this
  exact Order.before_sound this

/-- 意味: ノード `n` の SQL に名前があるテーブルのうち、作るノードが必ず `n` の後に動き、作者が前までの内容の列を宣言しているもの。それぞれに、その宣言と、読めない理由を付ける。 -/
def RawNode.pastReads (o : Order) (writers : List Writer) (nodes : List RawNode) (declared : List Schema.Table) (n : RawNode) : List (String × Schema.Table × Option String) :=
  let known (t : String) := t.toList.contains '.' && t != n.name && !n.declaredDeps.contains t && !n.helpers.contains t && o.names.contains t
  (n.callers.flatMap (namedIn known)).eraseDups.filterMap fun t =>
    match declared.find? (·.table == pastName t) with
    | none => none
    | some d =>
      let maker := nodes.find? (·.name == t)
      if o.sight n.name t maker = some .before then some (t, d, earlierFault? o writers maker d n t) else none

/-- 意味: 前までの内容として読めるテーブルを `RawNode.past` に入れ、その内容を表すノードを依存先に加えたもの。読めない理由があれば、対応範囲の外とする理由に加える。 -/
def RawNode.withPast (rs : List (String × Schema.Table × Option String)) (n : RawNode) : RawNode :=
  let ok := rs.filterMap fun r => if r.2.2.isNone then some r.1 else none
  { n with past := ok, declaredDeps := n.declaredDeps ++ ok.map pastName
           declaredUnsupported := n.declaredUnsupported ++ rs.filterMap fun r => r.2.2.map fun why =>
             ("the contents of earlier runs", "the node reads what earlier runs left in " ++ r.1 ++ ", which is not supported here: " ++ why) }

/-- 意味: 前までの実行が残した内容を読むノードに、それを表すノードを依存先として加え、表すノードを並びの終わりに加えたもの。`declared` は、作者の宣言。 -/
def pastNodes (sources : List String) (writers : List Writer) (declared : List Schema.Table) (nodes : List RawNode) : List RawNode :=
  if declared.any (isPastName ·.table) then
    let o := Order.of nodes sources
    let xs := nodes.map fun n => (n, n.pastReads o writers nodes declared)
    let used := (xs.flatMap fun x => (x.2.filter (·.2.2.isNone)).map (·.1)).eraseDups
    xs.map (fun x => x.1.withPast x.2) ++ (used.filterMap fun t => declared.find? (·.table == pastName t)).map pastNode
  else nodes

theorem pastNodes_from {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} {n : RawNode}
    (hn : n ∈ pastNodes sources writers declared nodes) :
    (∃ n0 ∈ nodes, ∃ rs, n = n0.withPast rs) ∨ n ∈ nodes ∨ ∃ t ∈ declared, isPastName t.table = true ∧ n = pastNode t := by
  unfold pastNodes at hn
  split at hn
  · rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨_, hx, rfl⟩ := List.mem_map.1 hn
      obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hx
      exact .inl ⟨n0, h0, _, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
      obtain ⟨t, -, ht⟩ := List.mem_filterMap.1 hd
      refine .inr (.inr ⟨d, List.mem_of_find?_eq_some ht, ?_, rfl⟩)
      rw [beq_iff_eq.1 (List.find?_some (p := fun d : Schema.Table => d.table == pastName t) ht)]
      exact List.isSuffixOf_iff_suffix.2 ⟨t.toList, by rw [pastName, String.toList_append]⟩
  · exact .inr (.inl hn)

/-- **What this run makes is never taken for the contents of earlier runs.**

題名: 前までの実行の内容を読むとするのは、テーブルを作るノードと、テーブルへ書くプロジェクトのほかの要素のすべてが、宣言された依存をたどって必ず読むノードの後に動き、作者がその内容の列を宣言しているときだけである

述べていないこと: 宣言された列が、実際のテーブルの列と同じこと、プロジェクトの外の何かがテーブルに書き込まないこと（どちらも、外部で確認する前提に挙げる）。

変数:
* `sources` — 宣言されたソース
* `writers` — プロジェクトの要素の送る SQL
* `declared` — 作者の宣言
* `nodes` — プロジェクトのノード
* `n0` — 読むノード
* `t` — 読むテーブル。例: `p.d.t`。その内容の名前は `p.d.t (before)` -/
theorem past_sound {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} {n0 : RawNode} {t : String}
    (h : t ∈ (n0.withPast (n0.pastReads (Order.of nodes sources) writers nodes declared)).past) :
    Earlier (orderEdges nodes) n0.name t ∧ (∀ w ∈ writers, (w.writes t || w.fills t) = true → Earlier (orderEdges nodes) n0.name w.name) ∧ ∃ d ∈ declared, d.table = pastName t := by
  obtain ⟨r, hr, h1⟩ := List.mem_filterMap.1 (show t ∈ List.filterMap _ _ from h)
  split at h1
  · rename_i hnone
    cases h1
    obtain ⟨s, -, h2⟩ := List.mem_filterMap.1 hr
    split at h2
    · cases h2
    · rename_i d hd
      dsimp only at h2
      split at h2
      · rename_i hs
        cases h2
        exact ⟨sight_ordered.2 hs, earlierFault_none (Option.isNone_iff_eq_none.1 hnone), d, List.mem_of_find?_eq_some hd, beq_iff_eq.1 (List.find?_some (p := fun d : Schema.Table => d.table == pastName s) hd)⟩
      · cases h2
  · cases h1

end Flowtract.Adapter

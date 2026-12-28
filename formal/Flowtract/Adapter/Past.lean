import Flowtract.Adapter.Order
import Flowtract.Schema.Earlier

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

/-- 意味: ノード `n` の SQL に書かれたテーブルの名前 `t` が、`n` にとって表すもの。前までの実行が残した内容を読むテーブルでは、その内容の名前。作るノードとの順序が決まっていないテーブルでは、`n` が見る内容の名前（`seenName`）。ほかでは、そのまま。 -/
def RawNode.meant (n : RawNode) (t : String) : String := if n.past.contains t then pastName t else if n.drawn.contains t then seenName t n.name else t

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

/-- **The query that stands for a missing table that the readers make first** (`CREATE TABLE IF NOT EXISTS`): the columns of the table and no row.

意味: テーブルがまだ無く、読むどの文よりも先に、プロジェクトの文が、行の無いテーブルとして作る実行を表す問い合わせ。宣言された列を持つ。 -/
def emptyQuery (t : Schema.Table) : String :=
  "SELECT " ++ ", ".intercalate (t.columns.map fun c =>
    "CAST(NULL AS " ++ (if c.mode = .repeated then "ARRAY<" ++ typeSql c.type ++ ">" else typeSql c.type) ++ ") AS " ++ backquoted c.name) ++ " FROM (SELECT 1 AS `one`) WHERE FALSE"

/-- **The query that stands for a table that may be missing when it is read**: it fails or gives the rows that this run makes, and which of the two is not decided. The table is missing before the first run; whether
the reader comes before the node that makes it is not declared. If it comes first it fails, and otherwise it finds what this run made: a first run that ends has no third contents. The choice is that of the row a LIMIT
keeps, so that the failure is no matter of the order in which an engine evaluates a condition.

意味: テーブル `t` がまだ無い実行で、読む文がテーブルを作るノードより先に動くかもしれず、動けば失敗することを表す問い合わせ。`d` は列を述べる宣言。失敗するか、この実行が `t` に作った行の全体である。どちらかは決まっていない。 -/
def maybeMissingQuery (d : Schema.Table) (t : String) : String :=
  "SELECT " ++ ", ".intercalate (d.columns.map ("v." ++ backquoted ·.name)) ++
    " FROM (SELECT q.k FROM (SELECT k FROM UNNEST([0, 1]) AS k LIMIT 1) AS q WHERE IF(q.k = 0, CAST(ERROR('the table is not there yet when it is read in the first run') AS BOOL), TRUE)) AS p CROSS JOIN " ++ backquoted t ++ " AS v"

/-- 意味: 前までの実行が残した内容を表すノード。`t` は、作者の宣言（名前は `pastName`）。テーブルが在る実行では、行の無い問い合わせの結果を加えるだけで、内容はそのままである。無い実行では、必ず失敗する（`missingQuery`）。
ただし、読むノードが、読む前にテーブルを作る（`begun`）なら、行は無い（`emptyQuery`）。閉包のどの読むノードについてもそうであることは、変換が確かめる（`Translate.begunFault?`）。読むノードと作るノードの順序が決まっていない（`unsure`）なら、失敗するか、この実行が作った行である（`maybeMissingQuery`）。
そのときだけ、もとのテーブルに依存する。この依存は、並びの順を決めるだけで、実際の実行で待つものではない（`awaited`）。全件更新は無い。 -/
def pastNode (t : Schema.Table) (begun : Bool := false) (mayWrite : List String := []) (between : List String := []) (unsure : Bool := false) : RawNode where
  name := t.table
  kind := .incremental
  aliases := []
  declaredDeps := if unsure then [pastTable t.table] else []
  compiledSql := some (if begun then emptyQuery t else if unsure then maybeMissingQuery t (pastTable t.table) else missingQuery t)
  begun
  unsure
  mayWrite
  between
  incremental := some {
    query := some ("SELECT * FROM " ++ backquoted t.table ++ " WHERE FALSE"), strategy := none, uniqueKey := .columns [], update := .append, fullRefresh := .never
    statement := .dataform { method := .insert } }
  relation := backquoted t.table

theorem pastName_isPast (t : String) : isPastName (pastName t) = true := List.isSuffixOf_iff_suffix.2 ⟨t.toList, by rw [pastName, String.toList_append]⟩

/-! ### Who runs the statements that read through a node

A view is computed when a statement reads it. So the contents it finds are those of that moment, and what counts for a view is when the nodes run that open it. -/

/-- 意味: ノード `x` の定義か文が、ビューを開いて `v` を読むこと。`v` 自身を含む。 -/
inductive Opens (nodes : List RawNode) (v : String) : String → Prop
  | self : Opens nodes v v
  | over {m : RawNode} {w : String} : m ∈ nodes → m.kind.computed = true → w ∈ m.declaredDeps → Opens nodes v w → Opens nodes v m.name

/-- 意味: ノード `n` に書かれた問い合わせを、文として実行しうるノード `x`。ビューでなければ `n` 自身、ビューなら、それを直接か、ほかのビューを通して読む、ビューでないノード。 -/
def RunsFor (nodes : List RawNode) (n : RawNode) (x : String) : Prop :=
  (n.kind.computed = false ∧ x = n.name) ∨
    (n.kind.computed = true ∧ ∃ m ∈ nodes, m.name = x ∧ supportedNodeKind m.kind = true ∧ m.kind.computed = false ∧ ∃ w ∈ m.declaredDeps, Opens nodes n.name w)

/-- 意味: `vs` のどれかを読むビューを加えていったもの。`fuel` は、くり返しの上限。 -/
def opening (nodes : List RawNode) : (fuel : Nat) → List String → List String
  | 0, vs => vs
  | fuel + 1, vs =>
    let more := (nodes.filter fun m => m.kind.computed && !vs.contains m.name && m.declaredDeps.any vs.contains).map (·.name)
    if more.isEmpty then vs else opening nodes fuel (vs ++ more)

/-- 意味: `RunsFor` のノードの名前。求めきれなければ「なし」。 -/
def runners (nodes : List RawNode) (n : RawNode) : Option (List String) :=
  if n.kind.computed then
    let vs := opening nodes nodes.length [n.name]
    if vs.contains n.name && nodes.all fun m => !(m.kind.computed && m.declaredDeps.any vs.contains) || vs.contains m.name then
      some ((nodes.filter fun m => supportedNodeKind m.kind && !m.kind.computed && m.declaredDeps.any vs.contains).map (·.name))
    else none
  else some [n.name]

theorem runners_sound {nodes : List RawNode} {n : RawNode} {l : List String} (h : runners nodes n = some l) {x : String} (hx : RunsFor nodes n x) : x ∈ l := by
  unfold runners at h
  rcases hx with ⟨hk, rfl⟩ | ⟨hk, m, hm, rfl, h1, h2, w, hw, ho⟩
  · rw [hk] at h
    cases h
    exact List.mem_singleton.2 rfl
  · rw [hk] at h
    simp only [ite_true] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 hc
      have closed : ∀ {y}, Opens nodes n.name y → (opening nodes nodes.length [n.name]).contains y = true := by
        intro y hy
        induction hy with
        | self => exact c1
        | @over k u hk1 hk2 hu _ ih =>
          have := List.all_eq_true.1 c2 k hk1
          rw [hk2, List.any_eq_true.2 ⟨u, hu, ih⟩] at this
          simpa using this
      refine List.mem_map_of_mem (List.mem_filter.2 ⟨hm, ?_⟩)
      rw [h1, h2, List.any_eq_true.2 ⟨w, hw, closed ho⟩]
      rfl
    · cases h

/-- 意味: SQL の文字列 `text` のどこかに、テーブル `t` を、データセットも書いて挙げる `CREATE TABLE IF NOT EXISTS`（`keepsRows`）があること。何をするかは、変換が、解析器の答えから読む（`GoogleSql.Tree.Scope.beginOf`）。 -/
def beginsIn (t : String) (text : String) : Bool :=
  let ps := (Word.name t).parts.reverse
  anyPlace (fun before v after => v.mayEnd (ps.headD []) && datasetAt before v == (ps.drop 1).head? && keepsRows before after) [] (wordsOf text)

/-- 意味: 宣言された依存先だけの辺。依存閉包に入るのは、これをたどって着くノードである。 -/
def depEdges (nodes : List RawNode) : List (String × String) := nodes.flatMap fun n => n.declaredDeps.map (n.name, ·)

/-- 意味: `x` の依存閉包のノードの名前。`x` は入らない。 -/
def behind (nodes : List RawNode) (x : String) : Std.HashSet String := reached (edges (depEdges nodes)) (nodes.length + 1) [x] {}

/-- 意味: 前までの実行が残した内容として読めない理由。`n` は読むノード、`d` は作者の宣言、`t` はテーブル、`maker` はそれを作るノード、`nodes` は、プロジェクトのノード、`writers` は、プロジェクトの要素の送る SQL。

* `n` がビューなら、読まれるたびに計算されるので、それを開いて読むどのノードも、`t` へ書くものより先に終わらなければならない。
* `t` がビューなら、前までの実行が残したのは、行ではなく、古い定義である。
* 行が期限で消えるテーブルは、1 回の実行の中でも内容が変わる。
* 要素のどれかが、`t` をビューか外部テーブルにしうる（`Writer.shows`）なら、後の実行は、そのビューを通して、その実行の行を読みうる。
* ほかに `t` へ書く要素があれば、それも、読むノードの後でなければならない。
* `t` を、無いときにだけ作る文（`Writer.fills`）は、読むノード自身か、その依存閉包のノードのものでもよい。そのとき、何を作るかを、変換が読む。 -/
def earlierFault? (o : Order) (writers : List Writer) (nodes : List RawNode) (maker : Option RawNode) (d : Schema.Table) (n : RawNode) (t : String) : Option String :=
  if maker.any (·.kind.computed) then some "it is a view, so that earlier runs left an older definition there and no rows. Make it a table, or keep its rows in a table that is made after the read, and read that one"
  else if d.expires.loses || maker.any (·.expires.loses) then some "it loses rows by age, so that its contents can change while the node reads them"
  else if d.columns.isEmpty || d.columns.any fun c => c.pseudo || c.collation.isSome || c.tooFine then
    some ("the declaration of " ++ d.table ++ " has a pseudo column, a collation or a TIMESTAMP finer than microseconds, or no column at all")
  else if let some w := writers.find? (·.shows t) then
    some (w.name ++ " can make a view or an external table of this name. A later run then reads through it what it has itself written, whichever of the two comes first. Let " ++ w.name ++ " store rows there (CREATE TABLE, INSERT), or give the view another name")
  else match runners nodes n with
  | none => some "the node is a view, and which nodes read it could not be found"
  | some xs => ((t, false) :: (writers.filter fun w => w.writes t || w.fills t).map fun w => (w.name, !w.writes t)).findSome? fun (w, fills) =>
      let mine := o.before w
      (xs.find? fun x => !mine.contains x && !(fills && (x == w || (behind nodes x).contains w))).map fun x =>
        if fills then w ++ " makes it where it is missing (CREATE TABLE IF NOT EXISTS), and no declared dependency says whether " ++ w ++ " or " ++ x ++ ", which reads it, is first. Write the statement in " ++ x ++
          " before the read, or make " ++ x ++ " depend on " ++ w
        else if w == n.name then "the node may write it itself. Before the read it may only make it where it is missing: CREATE TABLE IF NOT EXISTS with the columns, PARTITION BY and CLUSTER BY alone, without AS, LIKE, COPY or CLONE"
        else if x == w then "the node is a view, and " ++ w ++ ", which writes the table, reads it, so that it may find there what it has just written. Store the rows of the view in a table that " ++ w ++ " reads in its place"
        else if x = n.name then w ++ " may write it as well, and no declared order makes " ++ w ++ " wait for the node"
        else "the node is a view, which is computed when it is read, and no declared order makes " ++ w ++ ", which writes the table, wait for " ++ x ++ ", which reads the view"

theorem earlierFault_none {nodes nodes' : List RawNode} {sources : List String} {writers : List Writer} {maker : Option RawNode} {d : Schema.Table} {n : RawNode} {t : String}
    (h : earlierFault? (Order.of nodes sources) writers nodes' maker d n t = none) {x : String} (hx : RunsFor nodes' n x) :
    Earlier (orderEdges nodes) x t ∧ ∀ w ∈ writers, w.shows t = false ∧ (w.writes t = true → Earlier (orderEdges nodes) x w.name) ∧
      (w.fills t = true → Earlier (orderEdges nodes) x w.name ∨ x = w.name ∨ Earlier (depEdges nodes') w.name x) := by
  unfold earlierFault? at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i hshow _ xs hxs
  have key : ∀ w ∈ (t, false) :: (writers.filter fun w => w.writes t || w.fills t).map (fun w => (w.name, !w.writes t)),
      Earlier (orderEdges nodes) x w.1 ∨ w.2 = true ∧ (x = w.1 ∨ Earlier (depEdges nodes') w.1 x) := by
    intro w hw
    have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h w hw)) x (runners_sound hxs hx)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, not_and, Bool.eq_false_iff, ne_eq] at this
    by_cases h1 : ((Order.of nodes sources).before w.1).contains x = true
    · exact .inl (Order.before_sound h1)
    · obtain ⟨h2, h3⟩ := Classical.not_imp.1 (this h1)
      exact .inr ⟨h2, (Classical.not_not.1 h3).imp id fun h3 => reached_sound _ _ _ (fun a ha => .inl (List.mem_singleton.1 ha)) (by simp) _ h3⟩
  have at' : ∀ w ∈ writers, (w.writes t || w.fills t) = true → _ := fun w hw ht => key _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hw, ht⟩)))
  refine ⟨(key _ List.mem_cons_self).resolve_right (by simp), fun w hw => ⟨Bool.eq_false_iff.2 (List.find?_eq_none.1 (Option.eq_none_iff_forall_not_mem.2 hshow) w hw), fun ht => ?_, fun ht => ?_⟩⟩
  · exact (at' w hw (by simp [ht])).resolve_right (by simp [ht])
  · exact (at' w hw (by simp [ht])).imp id (·.2)

/-- 意味: ノード `n` の SQL に名前があるテーブルのうち、作るノードが必ず `n` の後に動き、作者が前までの内容の列を宣言しているもの。それぞれに、その宣言と、読めない理由を付ける。 -/
def RawNode.pastReads (o : Order) (writers : List Writer) (nodes : List RawNode) (declared : List Schema.Table) (n : RawNode) : List (String × Schema.Table × Option String) :=
  let known (t : String) := t.toList.contains '.' && t != n.name && !n.declaredDeps.contains t && !n.helpers.contains t && o.names.contains t
  (n.callers.flatMap (namedIn known)).eraseDups.filterMap fun t =>
    match declared.find? (·.table == pastName t) with
    | none => none
    | some d =>
      let maker := nodes.find? (·.name == t)
      if o.sight n.name t maker = some .before then some (t, d, earlierFault? o writers nodes maker d n t) else none

/-- 意味: 前までの内容として読めるテーブルを `RawNode.past` に入れ、その内容を表すノードを依存先に加えたもの。読めない理由があれば、対応範囲の外とする理由に加える。 -/
def RawNode.withPast (rs : List (String × Schema.Table × Option String)) (n : RawNode) : RawNode :=
  let ok := rs.filterMap fun r => if r.2.2.isNone then some r.1 else none
  { n with past := ok, declaredDeps := n.declaredDeps ++ ok.map pastName
           declaredUnsupported := n.declaredUnsupported ++ rs.filterMap fun r => r.2.2.map fun why =>
             ("the contents of earlier runs", "the node reads what earlier runs left in " ++ r.1 ++ ", which is not supported here: " ++ why) }

/-- **What may write the table before the read without being seen.**

意味: 要素 `writers` のうち、実行するもののすべては成果物から分からず、`readers` の問い合わせを実行するノードのどれかより、必ず後に動くとは言えないものの名前。 -/
def unclearBeside (o : Order) (writers : List Writer) (nodes readers : List RawNode) : List String :=
  let xs := readers.map (runners nodes)
  ((writers.filter fun w => w.unclear && xs.any fun
    | none => true
    | some ys => let mine := o.before w.name; ys.any fun y => !mine.contains y).map (·.name)).eraseDups

theorem unclearBeside_all {nodes nodes' : List RawNode} {sources : List String} {writers : List Writer} {readers : List RawNode} {n : RawNode} (hn : n ∈ readers)
    {x : String} (hx : RunsFor nodes' n x) {w : Writer} (hw : w ∈ writers) (hu : w.unclear = true) :
    Earlier (orderEdges nodes) x w.name ∨ w.name ∈ unclearBeside (Order.of nodes sources) writers nodes' readers := by
  by_cases h : ((Order.of nodes sources).before w.name).contains x = true
  · exact .inl (Order.before_sound h)
  · refine .inr (List.mem_eraseDups.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨hw, ?_⟩)))
    rw [hu, Bool.true_and]
    refine List.any_eq_true.2 ⟨_, List.mem_map_of_mem hn, ?_⟩
    cases hr : runners nodes' n with
    | none => rfl
    | some ys => exact List.any_eq_true.2 ⟨x, runners_sound hr hx, by simpa using h⟩

/-- 意味: 名前の集まり `s` が、`x` を待つものをすべて含むと確かめられたこと。 -/
def closedAfter (es : List (String × String)) (x : String) (s : Std.HashSet String) : Bool := es.all fun e => !(e.2 == x || s.contains e.2) || s.contains e.1

/-- 意味: 名前の集まり `s` が、`w` の待つものをすべて含むと確かめられたこと。 -/
def closedBefore (es : List (String × String)) (w : String) (s : Std.HashSet String) : Bool := es.all fun e => !(e.1 == w || s.contains e.1) || s.contains e.2

theorem closedAfter_all {es : List (String × String)} {x b : String} {s : Std.HashSet String} (h : closedAfter es x s = true) (hb : Earlier es x b) : s.contains b = true := by
  have at' : ∀ {c d}, (c, d) ∈ es → d = x ∨ s.contains d = true → s.contains c = true := fun {c d} he hd => by
    have := List.all_eq_true.1 h _ he
    rcases hd with rfl | hd <;> simp_all
  induction hb with
  | dep he => exact at' he (.inl rfl)
  | step he _ ih => exact at' he (.inr ih)

theorem closedBefore_all {es : List (String × String)} {w b : String} {s : Std.HashSet String} (h : closedBefore es w s = true) (hb : Earlier es b w) : s.contains b = true := by
  have at' : ∀ {c d}, (c, d) ∈ es → c = w ∨ s.contains c = true → s.contains d = true := fun {c d} he hc => by
    have := List.all_eq_true.1 h _ he
    rcases hc with rfl | hc <;> simp_all
  have key : ∀ {c}, Earlier es b c → c = w ∨ s.contains c = true → s.contains b = true := fun hc => by
    induction hc with
    | dep he => exact at' he
    | step he _ ih => exact fun h => ih (.inr (at' he h))
  exact key hb (.inl rfl)

/-- **What an order between a reader and a writer goes through.**

意味: `readers` の問い合わせを実行するノードのどれかと、`ws` のどれかの間に、宣言された順序で入りうる要素の名前。求めた集まりが足りないかもしれないときは、すべての要素を挙げる。 -/
def elementsBetween (nodes readers : List RawNode) (ws : List String) : List String :=
  let es := orderEdges nodes
  let all := nodes.map (·.name)
  let back := edges (es.map fun e => (e.2, e.1))
  let there := edges es
  let xs := readers.map (runners nodes)
  if xs.any (·.isNone) then all else
  let after := (xs.flatMap (·.getD [])).eraseDups.map fun x => (x, reached back (nodes.length + 1) [x] {})
  let before := ws.eraseDups.map fun w => (w, reached there (nodes.length + 1) [w] {})
  if after.all (fun a => closedAfter es a.1 a.2) && before.all (fun b => closedBefore es b.1 b.2) then
    all.filter fun b => after.any (·.2.contains b) && before.any (·.2.contains b)
  else all

theorem elementsBetween_all {nodes readers : List RawNode} {ws : List String} {n : RawNode} (hn : n ∈ readers) {x w b : String} (hx : RunsFor nodes n x) (hw : w ∈ ws)
    (h1 : Earlier (orderEdges nodes) x b) (h2 : Earlier (orderEdges nodes) b w) : b ∈ elementsBetween nodes readers ws := by
  have hb : b ∈ nodes.map (·.name) := by
    have : ∃ y, (b, y) ∈ orderEdges nodes := by cases h1 with | dep h => exact ⟨_, h⟩ | step h _ => exact ⟨_, h⟩
    obtain ⟨y, hy⟩ := this
    obtain ⟨m, hm, he⟩ := List.mem_flatMap.1 hy
    obtain ⟨_, _, e⟩ := List.mem_map.1 he
    exact (Prod.mk.inj e).1 ▸ List.mem_map_of_mem (List.mem_filter.1 hm).1
  unfold elementsBetween
  dsimp only
  split
  · exact hb
  · rename_i hsome
    split
    · rename_i hc
      obtain ⟨ha, hbe⟩ := Bool.and_eq_true_iff.1 hc
      cases hr : runners nodes n with
      | none => exact absurd (List.any_eq_true.2 ⟨_, List.mem_map_of_mem hn, by rw [hr]; rfl⟩) hsome
      | some ys =>
        have hy : x ∈ ((readers.map (runners nodes)).flatMap (·.getD [])).eraseDups :=
          List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hn, by rw [hr]; exact runners_sound hr hx⟩)
        have m1 := List.mem_map_of_mem (f := fun x => (x, reached (edges ((orderEdges nodes).map fun e => (e.2, e.1))) (nodes.length + 1) [x] {})) hy
        have m2 := List.mem_map_of_mem (f := fun w => (w, reached (edges (orderEdges nodes)) (nodes.length + 1) [w] {})) (List.mem_eraseDups.2 hw)
        exact List.mem_filter.2 ⟨hb, Bool.and_eq_true_iff.2 ⟨List.any_eq_true.2 ⟨_, m1, closedAfter_all (List.all_eq_true.1 ha _ m1) h1⟩,
          List.any_eq_true.2 ⟨_, m2, closedBefore_all (List.all_eq_true.1 hbe _ m2) h2⟩⟩⟩
    · exact hb

/-- 意味: 前までの実行が残した内容を読むノードに、それを表すノードを依存先として加え、表すノードを並びの終わりに加えたもの。`declared` は、作者の宣言。 -/
def pastNodes (sources : List String) (writers : List Writer) (declared : List Schema.Table) (nodes : List RawNode) : List RawNode :=
  if declared.any (isPastName ·.table) then
    let o := Order.of nodes sources
    let xs := nodes.map fun n => (n, n.pastReads o writers nodes declared)
    let used := (xs.flatMap fun x => (x.2.filter (·.2.2.isNone)).map (·.1)).eraseDups
    xs.map (fun x => x.1.withPast x.2) ++ used.filterMap fun t => (declared.find? (·.table == pastName t)).map fun d =>
      let readers := (xs.filter fun x => x.2.any fun r => r.2.2.isNone && r.1 == t).map (·.1)
      pastNode d (readers.any fun n => !n.kind.computed && n.callers.any (beginsIn t)) (unclearBeside o writers nodes readers)
        (elementsBetween nodes readers (t :: (writers.filter fun w => w.writes t || w.fills t || w.unclear).map (·.name)))
  else nodes

theorem pastNodes_from {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} {n : RawNode}
    (hn : n ∈ pastNodes sources writers declared nodes) :
    (∃ n0 ∈ nodes, ∃ rs, n = n0.withPast rs) ∨ n ∈ nodes ∨ ∃ t ∈ declared, isPastName t.table = true ∧ ∃ begun may mid, n = pastNode t begun may mid := by
  unfold pastNodes at hn
  split at hn
  · rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨_, hx, rfl⟩ := List.mem_map.1 hn
      obtain ⟨n0, h0, rfl⟩ := List.mem_map.1 hx
      exact .inl ⟨n0, h0, _, rfl⟩
    · obtain ⟨t, -, hd⟩ := List.mem_filterMap.1 hn
      obtain ⟨d, ht, rfl⟩ := Option.map_eq_some_iff.1 hd
      refine .inr (.inr ⟨d, List.mem_of_find?_eq_some ht, ?_, _, _, _, rfl⟩)
      rw [beq_iff_eq.1 (List.find?_some (p := fun d : Schema.Table => d.table == pastName t) ht)]
      exact List.isSuffixOf_iff_suffix.2 ⟨t.toList, by rw [pastName, String.toList_append]⟩
  · exact .inr (.inl hn)

/-- **What this run makes is never taken for the contents of earlier runs.**

題名: 前までの実行の内容を読むとするのは、テーブルを作るノードと、テーブルへ書くプロジェクトのほかの要素のすべてが、宣言された依存をたどって必ず、読む文を実行するノードの後に動き、作者がその内容の列を宣言しているときだけである。ただし、列の一覧だけで作る CREATE TABLE IF NOT EXISTS だけは、読む文を実行するノード自身か、その依存閉包のノードが送ってもよい

読むノードがビューなら、読む文を実行するのは、それを開いて読むノードのすべてである（`RunsFor`）。

述べていないこと: ビューが、自分の問い合わせの前後に送る文。`RunsFor` は、ビューの問い合わせを実行するノードだけを言う。前後に、行も列も変えない文のほかの文を送るビューは、変換が断る。宣言された列が、実際のテーブルの列と同じこと、プロジェクトの外の何かがテーブルに書き込まないこと（どちらも、外部で確認する前提に挙げる）。

変数:
* `sources` — 宣言されたソース
* `writers` — プロジェクトの要素の送る SQL
* `declared` — 作者の宣言
* `nodes` — プロジェクトのノード
* `n0` — 読むノード。ビューでもよい
* `t` — 読むテーブル。例: `p.d.t`。その内容の名前は `p.d.t (before)` -/
theorem past_sound {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} {n0 : RawNode} {t : String}
    (h : t ∈ (n0.withPast (n0.pastReads (Order.of nodes sources) writers nodes declared)).past) :
    (∀ x, RunsFor nodes n0 x → Earlier (orderEdges nodes) x t ∧ ∀ w ∈ writers, w.shows t = false ∧ (w.writes t = true → Earlier (orderEdges nodes) x w.name) ∧
      (w.fills t = true → Earlier (orderEdges nodes) x w.name ∨ x = w.name ∨ Earlier (depEdges nodes) w.name x)) ∧
      ∃ d ∈ declared, d.table = pastName t := by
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
      · cases h2
        exact ⟨fun x hx => earlierFault_none (Option.isNone_iff_eq_none.1 hnone) hx, d, List.mem_of_find?_eq_some hd, beq_iff_eq.1 (List.find?_some (p := fun d : Schema.Table => d.table == pastName s) hd)⟩
      · cases h2
  · cases h1

/-- The past node of a table that a node reads, and that the node is among its readers. -/
theorem past_node {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} {n0 : RawNode} (hn : n0 ∈ nodes) {t : String}
    (h : t ∈ (n0.withPast (n0.pastReads (Order.of nodes sources) writers nodes declared)).past) :
    ∃ p ∈ pastNodes sources writers declared nodes, ∃ readers, n0 ∈ readers ∧ p.name = pastName t ∧ p.mayWrite = unclearBeside (Order.of nodes sources) writers nodes readers ∧
      p.between = elementsBetween nodes readers (t :: (writers.filter fun w => w.writes t || w.fills t || w.unclear).map (·.name)) := by
  obtain ⟨-, d, hd, he⟩ := past_sound h
  obtain ⟨r, hr, h1⟩ := List.mem_filterMap.1 (show t ∈ List.filterMap _ _ from h)
  split at h1
  case isFalse => cases h1
  rename_i hnone
  cases h1
  have hf : (declared.find? (·.table == pastName r.1)).isSome = true := List.find?_isSome.2 ⟨d, hd, by simp [he]⟩
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hf
  have hp : declared.any (isPastName ·.table) = true := List.any_eq_true.2 ⟨d, hd, by
    rw [he]; exact List.isSuffixOf_iff_suffix.2 ⟨r.1.toList, by rw [pastName, String.toList_append]⟩⟩
  have mem : (n0, n0.pastReads (Order.of nodes sources) writers nodes declared) ∈ nodes.map fun n => (n, n.pastReads (Order.of nodes sources) writers nodes declared) := List.mem_map_of_mem hn
  unfold pastNodes
  rw [ite_eq_left hp]
  refine ⟨_, List.mem_append_right _ (List.mem_filterMap.2 ⟨r.1, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨_, mem, List.mem_map_of_mem (List.mem_filter.2 ⟨hr, hnone⟩)⟩), by rw [hd']; rfl⟩),
    _, ?_, ?_, rfl, rfl⟩
  · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mem, List.any_eq_true.2 ⟨r, hr, by simp [hnone]⟩⟩, rfl⟩
  · exact beq_iff_eq.1 (List.find?_some (p := fun d : Schema.Table => d.table == pastName r.1) hd')

/-- **Who may write the table unseen is named.**

題名: 前までの実行の内容を読むノードがあるとき、実行するもののすべては成果物から分からない要素は、読む文を実行するノードの後に必ず動くか、その内容を表すノードに、書くかもしれないものとして挙げられる

述べていないこと: その要素が、実際にテーブルに書くかどうか。書かないことは、外部で確認する前提に、名前を挙げて書く。

変数:
* `sources` — 宣言されたソース
* `writers` — プロジェクトの要素の送る SQL
* `declared` — 作者の宣言
* `nodes` — プロジェクトのノード
* `n0` — 読むノード。ビューでもよい
* `t` — 読むテーブル。例: `p.d.t`
* `x` — 読む文を実行するノード
* `w` — 書くかもしれない要素。例: 手続きを呼ぶ操作 -/
theorem past_unclear {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} {n0 : RawNode} (hn : n0 ∈ nodes) {t : String}
    (h : t ∈ (n0.withPast (n0.pastReads (Order.of nodes sources) writers nodes declared)).past) {x : String} (hx : RunsFor nodes n0 x) {w : Writer} (hw : w ∈ writers) (hu : w.unclear = true) :
    Earlier (orderEdges nodes) x w.name ∨ ∃ p ∈ pastNodes sources writers declared nodes, p.name = pastName t ∧ w.name ∈ p.mayWrite := by
  obtain ⟨p, hp, _, hr, e, em, -⟩ := past_node hn h
  exact (unclearBeside_all (sources := sources) hr hx hw hu).imp id fun hm => ⟨p, hp, e, em ▸ hm⟩

/-- **What the order goes through is named.**

題名: 前までの実行の内容を読む文を実行するノードと、そのテーブルに書くか、書くかもしれない要素との間に、宣言された順序で入る要素は、すべて、その内容を表すノードに挙げられる

ツールが、選んだ要素だけを動かすとき、動かさない要素を通る順序は失われうる。挙げた要素のうち、依存閉包の外のものは、外部で確認する前提に、名前を書く。

変数:
* `sources` — 宣言されたソース
* `writers` — プロジェクトの要素の送る SQL
* `declared` — 作者の宣言
* `nodes` — プロジェクトのノード
* `n0` — 読むノード。ビューでもよい
* `t` — 読むテーブル。例: `p.d.t`
* `x` — 読む文を実行するノード
* `w` — 書く要素
* `b` — 間に入る要素 -/
theorem past_between {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes : List RawNode} {n0 : RawNode} (hn : n0 ∈ nodes) {t : String}
    (h : t ∈ (n0.withPast (n0.pastReads (Order.of nodes sources) writers nodes declared)).past) {x : String} (hx : RunsFor nodes n0 x) {w : String}
    (hw : w = t ∨ ∃ k ∈ writers, k.name = w ∧ (k.writes t = true ∨ k.fills t = true ∨ k.unclear = true)) {b : String} (h1 : Earlier (orderEdges nodes) x b) (h2 : Earlier (orderEdges nodes) b w) :
    ∃ p ∈ pastNodes sources writers declared nodes, p.name = pastName t ∧ b ∈ p.between := by
  obtain ⟨p, hp, _, hr, e, -, eb⟩ := past_node hn h
  refine ⟨p, hp, e, eb ▸ elementsBetween_all hr hx ?_ h1 h2⟩
  rcases hw with rfl | ⟨k, hk, rfl, hk'⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hk, by rcases hk' with h | h | h <;> rw [h] <;> simp⟩))

end Flowtract.Adapter

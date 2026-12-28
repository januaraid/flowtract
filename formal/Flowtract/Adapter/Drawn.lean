import Flowtract.Adapter.Past

/-!
# Reading a table when no order is declared

A node may read a table of the project although no declared order says which of the two nodes runs first. It then finds what earlier runs left there, or what this run makes, and which of the two is not
decided. The reading is modelled by a node of its own, `<table> (seen by <reader>)`, whose rows are those of one of the two contents as a whole (`Core.drawn_sem`): every goal is about both.

* **One contents for one statement.** A statement sees every table as it is at one moment, so all references of the reader to the table read this one node, and a comparison between two of them is one of a
  contents with itself. Another reader has a node of its own, because it runs at another moment.
* **Nobody goes back.** Where a reader comes after another reader of the same table by the declared order, it finds what that one found, or what this run makes (`foundBefore`). So no goal is about a run in which the
  earlier reader finds the new contents and the later one the old ones.
* **Two contents and no third.** The maker sends one statement, whose rows appear at once, and nothing else in the project writes the table. The one exception makes the table without rows where it is missing
  (`Writer.fills`), and both the reader and the maker wait for it by declared dependencies. If the maker fails, the table stays as it was: this is the first contents.
* **The first run.** The table can be missing when a reader comes first, and then the reader fails. This is part of the node for the earlier contents (`maybeMissingQuery`), so that normal execution cannot be
  established as long as no order is declared, unless a node that both wait for makes the table where it is missing: then a first run finds a table without rows (`emptyQuery`). Otherwise that node fails or has the rows this run makes, one choice for all readers: a first run that ends has no other contents.
* **In the list the maker stands before its reader.** The new node depends on the table and on its earlier contents. This is no order that a tool keeps, and nothing is concluded from it
  (`awaited`); that the model still has every end of a parallel run is `Translate.step_unordered`.

The author asks for this by declaring the columns of `<table> (before)`, as for any read of earlier contents. Without the declaration, and in every case not covered here, the read stays refused with the reason.
-/

namespace Flowtract.Adapter

/-- 意味: ノードが、1 つのクエリの結果を自分のテーブルに書くだけであること。前後の文も、更新も、契約も、後から加わるキーも無い。 -/
def RawNode.oneQuery (n : RawNode) : Bool := n.kind == .table && n.incremental.isNone && n.external.isNone && n.runs.onlyMain && n.contract.isEmpty && n.late.isEmpty && n.compiledSql.isSome

/-- 意味: 宣言された順序 `es` に、順序の決まっていない読み取り `ps`（読むノードとテーブル）を、テーブルが先という順序として加えると、`p` を通る輪ができること。 -/
def onCircle (nodes : List RawNode) (ps : List (String × String)) (p : String × String) : Bool :=
  (reached (edges (orderEdges nodes ++ ps)) (nodes.length + 1) [p.2] {}).contains p.1 || p.1 == p.2

/-- 意味: 順序の決まっていない読み取りを断る理由。`n` は読むノード、`t` はテーブル、`maker` はそれを作るノード、`d` は作者の宣言、`circle` は、ほかの読み取りと合わせて輪ができること。
`early` は、`n` と `maker` のどちらの依存閉包にもあるノードの名前。その中のノードが、無いときにだけ `t` を作る（`Writer.fills`）のは、断る理由にならない。作った後で、どちらのノードも始まるからである。 -/
def drawnFault? (early : String → Bool) (writers : List Writer) (maker : Option RawNode) (d : Schema.Table) (n : RawNode) (t : String) (circle : Bool) : Option String :=
  let order := ". Declare the dependency on " ++ t
  if writers.any fun w => w.name == n.name && w.fills t && !w.writes t then
    some ("the node itself makes the table where it is missing (CREATE TABLE IF NOT EXISTS), and nothing makes " ++ t ++ " wait for it. Make " ++ t ++ " depend on " ++ n.name)
  else if !maker.any (·.oneQuery) then some ("the node that makes it is not a table made by one query alone, so that the reader may find it between two statements" ++ order)
  else if !n.oneQuery then some ("the reader is not a table made by one query alone: a view, an update, an operation and a node with statements before or after its query are not covered yet" ++ order)
  else if d.expires.loses || maker.any (·.expires.loses) then some ("it loses rows by age, so that it has more than two contents during a run" ++ order)
  else if maker.any (·.filterOn.isSome) then some ("it demands a partition filter, and whether the reader has one is not checked here" ++ order)
  else if d.columns.isEmpty || d.columns.any fun c => c.pseudo || c.collation.isSome || c.tooFine then
    some ("the declaration of " ++ d.table ++ " has a pseudo column, a collation or a TIMESTAMP finer than microseconds, or no column at all")
  else match writers.find? fun w => w.name != t && (w.writes t || w.fills t && !early w.name) with
  | some w => some (if w.writes t then w.name ++ " may write it as well, so that it has more than two contents during a run" ++ order
      else w.name ++ " makes it where it is missing (CREATE TABLE IF NOT EXISTS), and the declared dependencies do not say that " ++ w.name ++ " runs before both the reader and the node that makes the table. Make both depend on " ++ w.name ++ ", or declare the dependency on " ++ t)
  | none => if circle then some ("this reading and others without an order wait for each other in a circle, so that no list of the nodes has every maker before its reader. Declare the dependency on " ++ t ++ ", or that of another reading of the circle") else none

theorem drawnFault_none {early : String → Bool} {writers : List Writer} {maker : Option RawNode} {d : Schema.Table} {n : RawNode} {t : String} {circle : Bool} (h : drawnFault? early writers maker d n t circle = none) :
    n.oneQuery = true ∧ (∃ m, maker = some m ∧ m.oneQuery = true) ∧ circle = false ∧ ∀ w ∈ writers, (w.writes t = true → w.name = t) ∧ (w.fills t = true → w.name = t ∨ early w.name = true) := by
  unfold drawnFault? at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  rename_i h1 h2 _ _ _ _ hf h3
  refine ⟨by simpa using h2, ?_, by simpa using h3, fun w hw => ?_⟩
  · cases maker with
    | none => simp at h1
    | some m => exact ⟨m, rfl, by simpa using h1⟩
  · have := List.find?_eq_none.1 hf w hw
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, Bool.not_eq_false] at this
    by_cases e : w.name = t
    · exact ⟨fun _ => e, fun _ => .inl e⟩
    · exact ⟨fun h => absurd h (this e).1, fun h => .inr ((this e).2 h)⟩

/-- 意味: ノード `n` の SQL に名前があるテーブルのうち、作るノードとの順序が決まっておらず、作者が前までの内容の列を宣言しているもの。それぞれに、その宣言を付ける。 -/
def RawNode.drawnReads (o : Order) (nodes : List RawNode) (declared : List Schema.Table) (n : RawNode) : List (String × Schema.Table) :=
  if isPastName n.name then [] else
  let known (t : String) := t.toList.contains '.' && t != n.name && !n.declaredDeps.contains t && !n.helpers.contains t && !n.past.contains t && o.names.contains t
  (n.callers.flatMap (namedIn known)).eraseDups.filterMap fun t =>
    match o.sight n.name t (nodes.find? (·.name == t)) with
    | some (.either _) => (declared.find? (·.table == pastName t)).map (t, ·)
    | _ => none

/-- 意味: 列の名前のどれとも違う、番号の列の名前。どれよりも長い。 -/
def tagName (t : Schema.Table) : String := String.ofList (List.replicate ((t.columns.map (·.name.length)).foldl max 0 + 1) 'k')

/-- 意味: 前の内容 `b` と、テーブル `t` のいまの内容の、どちらか 1 つの全体を結果とする問い合わせ。`d` は、列を述べる宣言。変換した形は `Core.Rel.drawn` である（`Translate.Delivered.Drawn` が確かめる）。 -/
def seenQuery (d : Schema.Table) (b t : String) : String :=
  let cols := d.columns.map (backquoted ·.name)
  let k := tagName d
  let arm (i from_ : String) := "SELECT " ++ i ++ " AS " ++ k ++ ", " ++ ", ".intercalate cols ++ " FROM " ++ backquoted from_
  "SELECT " ++ ", ".intercalate (cols.map ("v." ++ ·)) ++ " FROM (SELECT k FROM UNNEST([0, 1]) AS k LIMIT 1) AS p JOIN (" ++ arm "0" b ++ " UNION ALL " ++ arm "1" t ++ ") AS v ON v." ++ k ++ " = p.k"

/-- 意味: ノード `r` が、順序の決まっていないテーブル `t` に見る内容を表すノード。`d` は作者の宣言。`b` は、`t` のいまの内容でなければ見る内容の名前（`foundBefore`）。`may` は、実行するもののすべては成果物から分からず、`t` に書かないとは言えない要素。 -/
def seenNode (d : Schema.Table) (b t r : String) (may : List String) : RawNode where
  name := seenName t r
  kind := .table
  aliases := []
  declaredDeps := [b, t]
  compiledSql := some (seenQuery d b t)
  mayWrite := may
  relation := backquoted (seenName t r)

/-- 意味: 順序の決まっていない読み取り `rs` のうち、断る理由の無いものを `RawNode.drawn` に入れ、見る内容を表すノードを依存先に加えたもの。理由があれば、対応範囲の外とする理由に加える。 -/
def RawNode.withDrawn (rs : List (String × Schema.Table × Option String)) (n : RawNode) : RawNode :=
  let ok := rs.filterMap fun r => if r.2.2.isNone then some r.1 else none
  { n with drawn := ok, declaredDeps := n.declaredDeps ++ ok.map (seenName · n.name)
           declaredUnsupported := n.declaredUnsupported ++ rs.filterMap fun r => r.2.2.map fun why =>
             ("a read without an order", "the node reads " ++ r.1 ++ ", and no declared order says which of the two runs first. This is not supported here: " ++ why) }

/-- 意味: 名前 `w` のノードが、`x` と `y` のどちらの依存閉包にもあること。 -/
def behindBoth (nodes : List RawNode) (x y w : String) : Bool := (behind nodes x).contains w && (behind nodes y).contains w

theorem behindBoth_sound {nodes : List RawNode} {x y w : String} (h : behindBoth nodes x y w = true) : Earlier (depEdges nodes) w x ∧ Earlier (depEdges nodes) w y := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  exact ⟨reached_sound _ _ _ (fun a ha => .inl (List.mem_singleton.1 ha)) (by simp) _ h1, reached_sound _ _ _ (fun a ha => .inl (List.mem_singleton.1 ha)) (by simp) _ h2⟩

/-- 意味: 順序の決まっていない読み取りのそれぞれに、断る理由を付けたもの。`nodes0` は、プロジェクトのノード、`xs` は、いまのノードと、その読み取り。 -/
def judged (writers : List Writer) (nodes0 : List RawNode) (xs : List (RawNode × List (String × Schema.Table))) : List (RawNode × List (String × Schema.Table × Option String)) :=
  let ps := xs.flatMap fun x => x.2.map fun r => (x.1.name, r.1)
  xs.map fun x => (x.1, x.2.map fun r => (r.1, r.2, drawnFault? (behindBoth nodes0 x.1.name r.1) writers (nodes0.find? (·.name == r.1)) r.2 x.1 r.1 (onCircle nodes0 ps (x.1.name, r.1))))

/-- **What a reader finds if it does not find what this run makes.** Another reader of the table that comes before it by the declared dependencies has found something already, and nobody goes back behind that. Of
several such readers the last one counts. Where two of them have no order between themselves, one is taken; the other one stays untied (`Translate.untied`).

意味: 順序の決まっていない読み取り `r`（読むノード、テーブル、宣言）が、`r` のノードの依存閉包にある、同じテーブルのほかの読み取りのうち、最も後のものの見る内容の名前。無ければ、前までの実行が残した内容の名前。
`ok` は、受け付けた読み取り。 -/
def foundBefore (nodes0 : List RawNode) (ok : List (RawNode × String × Schema.Table)) (r : RawNode × String × Schema.Table) : String :=
  let mine := behind nodes0 r.1.name
  let us := (ok.filter fun x => x.2.1 == r.2.1 && mine.contains x.1.name && x.1.name != r.1.name).map (·.1.name)
  match us.find? fun u => us.all fun v => v == u || !(behind nodes0 v).contains u with
  | some u => seenName r.2.1 u
  | none => r.2.2.table

/-- 意味: 順序の決まっていない読み取りに、見る内容を表すノードと、必要なら、前までの実行が残した内容を表すノードを加えたもの。`nodes0` は、プロジェクトのノード、`nodes` は、`pastNodes` の結果。 -/
def drawnNodes (sources : List String) (writers : List Writer) (declared : List Schema.Table) (nodes0 nodes : List RawNode) : List RawNode :=
  if declared.any (isPastName ·.table) then
    let o := Order.of nodes0 sources
    let xs := judged writers nodes0 (nodes.map fun n => (n, n.drawnReads o nodes0 declared))
    let ok := xs.flatMap fun x => (x.2.filter (·.2.2.isNone)).map fun r => (x.1, r.1, r.2.1)
    if xs.all (·.2.isEmpty) then nodes else
    let may := ((writers.filter (·.unclear)).map (·.name)).eraseDups
    let used := ((ok.map (·.2.2)).eraseDups).filter fun d => !nodes.any (·.name == d.table)
    xs.map (fun x => x.1.withDrawn x.2) ++ used.map (fun d => pastNode d false may [] true) ++
      ok.map fun r => seenNode r.2.2 (foundBefore nodes0 ok r) r.2.1 r.1.name may
  else nodes

/-- 意味: 作者の宣言 `d` から作ってあるノード。前までの実行が残した内容を表すもの（`pastNode`）か、順序の決まっていない読み取りが見る内容を表すもの（`seenNode`）。後者のテーブルは、宣言が前までの内容の列を述べるテーブルである。 -/
def MadeFrom (d : Schema.Table) (n : RawNode) : Prop :=
  isPastName d.table = true ∧ ((∃ begun may mid unsure, n = pastNode d begun may mid unsure) ∨ ∃ b t r may, d.table = pastName t ∧ n = seenNode d b t r may)

theorem withDrawn_nil {rs : List (String × Schema.Table × Option String)} {n : RawNode} (h : (n.withDrawn rs).unsupported = []) : n.unsupported = [] := by
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at h ⊢
  exact ⟨⟨h.1.1, (List.append_eq_nil_iff.1 h.1.2).1⟩, h.2⟩

theorem drawnReads_declared {o : Order} {nodes : List RawNode} {declared : List Schema.Table} {n : RawNode} {t : String} {d : Schema.Table} (h : (t, d) ∈ n.drawnReads o nodes declared) :
    d ∈ declared ∧ d.table = pastName t ∧ ∃ partway, o.sight n.name t (nodes.find? (·.name == t)) = some (.either partway) := by
  unfold RawNode.drawnReads at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨u, -, h⟩ := List.mem_filterMap.1 h
    split at h
    · rename_i p hp
      obtain ⟨d', hd, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact ⟨List.mem_of_find?_eq_some hd, beq_iff_eq.1 (List.find?_some (p := fun d : Schema.Table => d.table == pastName t) hd), p, hp⟩
    · cases h

/-- What the list of the readings with their reasons is made of. -/
theorem judged_from {writers : List Writer} {nodes0 : List RawNode} {xs : List (RawNode × List (String × Schema.Table))} {n : RawNode} {rs : List (String × Schema.Table × Option String)}
    (h : (n, rs) ∈ judged writers nodes0 xs) : ∃ qs, (n, qs) ∈ xs ∧ ∀ r ∈ rs, (r.1, r.2.1) ∈ qs ∧
      (r.2.2 = none → drawnFault? (behindBoth nodes0 n.name r.1) writers (nodes0.find? (·.name == r.1)) r.2.1 n r.1 (onCircle nodes0 (xs.flatMap fun x => x.2.map fun r => (x.1.name, r.1)) (n.name, r.1)) = none) := by
  obtain ⟨⟨m, qs⟩, hx, e⟩ := List.mem_map.1 h
  cases e
  refine ⟨qs, hx, fun r hr => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
  exact ⟨hq, fun h => h⟩

theorem drawnNodes_from {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes0 nodes : List RawNode} {n : RawNode}
    (hn : n ∈ drawnNodes sources writers declared nodes0 nodes) : (∃ n0 ∈ nodes, ∃ rs, n = n0.withDrawn rs) ∨ n ∈ nodes ∨ ∃ d ∈ declared, MadeFrom d n := by
  unfold drawnNodes at hn
  dsimp only at hn
  split at hn
  case isFalse => exact .inr (.inl hn)
  split at hn
  case isTrue => exact .inr (.inl hn)
  have ok : ∀ r ∈ (judged writers nodes0 (nodes.map fun n => (n, n.drawnReads (Order.of nodes0 sources) nodes0 declared))).flatMap fun x => (x.2.filter (·.2.2.isNone)).map fun r => (x.1, r.1, r.2.1),
      r.2.2 ∈ declared ∧ isPastName r.2.2.table = true ∧ r.2.2.table = pastName r.2.1 := by
    intro r hr
    obtain ⟨⟨m, rs⟩, hx, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    obtain ⟨qs, h1, h2⟩ := judged_from hx
    obtain ⟨m', -, e⟩ := List.mem_map.1 h1
    cases e
    obtain ⟨h3, h4, -⟩ := drawnReads_declared (h2 q (List.mem_filter.1 hq).1).1
    exact ⟨h3, h4 ▸ pastName_isPast _, h4⟩
  rcases List.mem_append.1 hn with hn | hn
  · rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨⟨m, rs⟩, hx, rfl⟩ := List.mem_map.1 hn
      obtain ⟨qs, h1, -⟩ := judged_from hx
      obtain ⟨m', hm, e⟩ := List.mem_map.1 h1
      cases e
      exact .inl ⟨m, hm, rs, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 hd).1)
      exact .inr (.inr ⟨_, (ok r hr).1, (ok r hr).2.1, .inl ⟨_, _, _, _, rfl⟩⟩)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
    exact .inr (.inr ⟨_, (ok r hr).1, (ok r hr).2.1, .inr ⟨_, _, _, _, (ok r hr).2.2, rfl⟩⟩)

/-- **What a drawn reading rests on.**

題名: 順序の決まっていない読み取りを受け付けるのは、読むノードとテーブルを作るノードがどちらも 1 つのクエリでテーブルを作り、作るノードのほかに、そのテーブルに書くと分かる要素が、両方のノードより先に終わる CREATE TABLE IF NOT EXISTS のほかにはプロジェクトに無く、作者が前までの内容の列を宣言しているときだけである

述べていないこと: 実行するもののすべては成果物から分からない要素が、テーブルに書かないこと（見る内容を表すノードに挙げられ、`seen_node`、外部で確認する前提に名前を書く）。プロジェクトの外の何かが書かないこと。

変数:
* `sources` — 宣言されたソース
* `writers` — プロジェクトの要素の送る SQL
* `declared` — 作者の宣言
* `nodes0` — プロジェクトのノード
* `nodes` — 前までの内容を表すノードを加えたもの
* `n` — 受け付けた後の、読むノード
* `t` — 読むテーブル。例: `p.d.t` -/
theorem drawn_sound {sources : List String} {writers : List Writer} {declared : List Schema.Table} {nodes0 nodes : List RawNode} (h0 : ∀ m ∈ nodes, m.drawn = []) {n : RawNode}
    (hn : n ∈ drawnNodes sources writers declared nodes0 nodes) {t : String} (ht : t ∈ n.drawn) :
    n.oneQuery = true ∧ (∃ m ∈ nodes0, m.name = t ∧ m.oneQuery = true) ∧ (∀ w ∈ writers, (w.writes t = true → w.name = t) ∧
      (w.fills t = true → w.name = t ∨ Earlier (depEdges nodes0) w.name n.name ∧ Earlier (depEdges nodes0) w.name t)) ∧ (∃ d ∈ declared, d.table = pastName t) ∧
      ∃ s ∈ drawnNodes sources writers declared nodes0 nodes, s.name = seenName t n.name ∧ ∀ w ∈ writers, w.unclear = true → w.name ∈ s.mayWrite := by
  have hn' := hn
  unfold drawnNodes at hn hn' ⊢
  dsimp only at hn hn' ⊢
  split at hn
  case isFalse => rw [h0 n hn] at ht; cases ht
  split at hn
  case isTrue => rw [h0 n hn] at ht; cases ht
  rename_i hp hall
  rw [ite_eq_left hp, ite_eq_right hall]
  rcases List.mem_append.1 hn with hn | hn
  case inr => obtain ⟨r, -, rfl⟩ := List.mem_map.1 hn; cases ht
  rcases List.mem_append.1 hn with hn | hn
  case inr => obtain ⟨r, -, rfl⟩ := List.mem_map.1 hn; cases ht
  obtain ⟨⟨m, rs⟩, hx, rfl⟩ := List.mem_map.1 hn
  obtain ⟨r, hr, e⟩ := List.mem_filterMap.1 (show t ∈ List.filterMap _ _ from ht)
  split at e
  case isFalse => cases e
  rename_i hnone
  cases e
  obtain ⟨qs, h1, h2⟩ := judged_from hx
  obtain ⟨m', hm, e⟩ := List.mem_map.1 h1
  cases e
  obtain ⟨h3, h4⟩ := h2 r hr
  obtain ⟨h5, h6, -⟩ := drawnReads_declared h3
  obtain ⟨k1, ⟨k, k2, k3⟩, -, k4⟩ := drawnFault_none (h4 (Option.isNone_iff_eq_none.1 hnone))
  refine ⟨k1, ⟨k, List.mem_of_find?_eq_some k2, beq_iff_eq.1 (List.find?_some (p := fun n : RawNode => n.name == r.1) k2), k3⟩, fun w hw => ⟨(k4 w hw).1, fun h => ((k4 w hw).2 h).imp id behindBoth_sound⟩, ⟨_, h5, h6⟩, _,
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, hx, List.mem_map_of_mem (List.mem_filter.2 ⟨hr, hnone⟩)⟩)), rfl, fun w hw hu => ?_⟩
  exact List.mem_eraseDups.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨hw, hu⟩))

end Flowtract.Adapter

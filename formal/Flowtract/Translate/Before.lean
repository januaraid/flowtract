import Flowtract.Translate.Step

/-!
# Flowtract.Translate.Before — what the nodes before a node leave for it

`nodeStep` reads the nodes one after another and keeps what they leave: the declarations a later statement is converted with, the tables the analyzer is told
of, and the names that now stand for a content after a write (`Progress`). Here these are functions of the finished trees, so that a statement about a node can say
which declarations, tables and names it was read with, and not only that there were some.
-/

namespace Flowtract.Translate

open GoogleSql.Tree (Stage Stages Stmt)
open GoogleSql.Core (SqlType after)

/-! ## The columns of a tree -/

/-- 意味: 文の出力の列の、名前と型。 -/
def outColumns (s : Stmt) : List (String × SqlType) := s.output.filterMap fun c => c.2.type.sql?.map (c.1, ·)

/-- 意味: ノード `n` の処理 `s` が作る、`n` のテーブルかビューの列。`n` の最後の内容を作る文のうち、最初のものの出力の列である。 -/
def ownColumns (n : String) (s : Stage) : List (String × SqlType) :=
  ((s.every n).find? (·.name == if s.isUpdate then after n else n)).elim [] (outColumns ·.stmt)

/-- The columns a statement was converted to are those its tree says. -/
theorem outColumns_conv {s : Stmt} {D : GoogleSql.Tree.Decls} {cols r} (h : s.conv D = .ok (cols, r)) : cols = outColumns s := by
  obtain ⟨h1, h2⟩ := GoogleSql.Tree.Stmt.conv_columns h
  clear h
  unfold outColumns
  generalize s.output = l at h1 h2 ⊢
  revert h1 h2
  induction l generalizing cols with
  | nil => intro h1 _; simpa using h1
  | cons c l ih =>
    intro h1 h2
    cases cols with
    | nil => cases h1
    | cons x cols =>
      rw [List.mapM_cons] at h2
      obtain ⟨t, e1, h2⟩ := bind_ok h2
      obtain ⟨ts, e2, h2⟩ := bind_ok h2
      cases h2
      simp only [List.map_cons, List.cons.injEq] at h1
      rw [List.filterMap_cons, GoogleSql.Tree.sqlType_ok e1, ← ih h1.2 e2, ← h1.1]
      rfl

theorem outColumns_answered (s : Stmt) : outColumns s.answered = outColumns s := by
  have key : ∀ (l : List (String × GoogleSql.Tree.Col)) (b : Nat),
      (GoogleSql.Tree.answerOut b l).filterMap (fun c => c.2.type.sql?.map (c.1, ·)) = l.filterMap fun c => c.2.type.sql?.map (c.1, ·) := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons c l ih =>
      intro b
      unfold GoogleSql.Tree.answerOut
      split <;> simp only [List.filterMap_cons, ih]
  unfold Stmt.answered
  split
  · rfl
  · exact key _ _

theorem outColumns_losing (n : Adapter.RawNode) (tables : List Schema.Table) (s : Stmt) : outColumns (losing n tables s) = outColumns s := by
  have h1 : ∀ (e : Schema.Expiry) (s : Stmt), (s.loseRows e).output = s.output := fun e s => by unfold Stmt.loseRows; split <;> rfl
  have h2 : (s.lossy (expiring tables)).output = s.output := by unfold Stmt.lossy; split <;> rfl
  unfold outColumns losing
  rw [h1, h2]

theorem outColumns_reading (moved : List String) (q : GoogleSql.Core.Rel) (s : Stmt) : outColumns (reading moved q s) = outColumns s := by
  unfold reading; split <;> rfl

theorem ownColumns_single (n : String) (v : Bool) (s : Stmt) : ownColumns n (.single v s) = outColumns s := by
  simp [ownColumns, Stage.every, Stage.isUpdate]

theorem ownColumns_cached (n : String) (s : Stmt) : ownColumns n (.cached s) = outColumns s := by
  unfold ownColumns Stage.every
  by_cases h : GoogleSql.Core.refreshOf n = n <;> simp [Stage.isUpdate, h] <;> rfl

theorem ownColumns_stage (n : String) (k : Dependency.NodeKind) (s : Stmt) : ownColumns n (queryStage k s) = outColumns s := by
  unfold queryStage
  split
  · exact ownColumns_single ..
  · rw [ownColumns_cached, outColumns_answered]
  · exact ownColumns_single ..

/-! ## What stands before a node -/

/-- 意味: 名前 `x.1` の、処理 `x.2` のノードの後の文から見える宣言（`seen`）。 -/
def leftDecls (D : GoogleSql.Tree.Decls) (x : String × Stage) : GoogleSql.Tree.Decls :=
  let D := (x.2.others x.1).foldl (wrote x.2) D
  let D := D.add x.1 ((ownColumns x.1 x.2).map (·.1)) ((ownColumns x.1 x.2).map (·.2))
  if x.2.isUpdate then D.add (after x.1) ((ownColumns x.1 x.2).map (·.1)) ((ownColumns x.1 x.2).map (·.2)) else D

/-- 意味: ノードの並び `es` の後の文から見える宣言。`D` は、はじめの宣言。後のノードの作るテーブルが、同じ名前の前の宣言に代わる。 -/
def declsBefore (D : GoogleSql.Tree.Decls) (es : Stages) : GoogleSql.Tree.Decls := es.foldl leftDecls D

/-- 意味: ノードの並び `es` のうち、後のノードがその名前を、書いた後の内容の名前に読み替えるもの。実行の前の内容を持ち越すノードの名前と、操作が自分の名前のほかに残すテーブルの名前。 -/
def movedBefore (es : Stages) : List String := es.flatMap fun x => if x.2.isUpdate then [x.1] else (x.2.others x.1).map (·.1)

/-- 意味: ノードの並び `es` の後のノードを読むときに、解析器へ宣言できる表。`ts` は、宣言された入力テーブル。操作が残すテーブルは、同じ名前の宣言より前に、ノードの作るテーブルは、後に加わる。期限は、ここでは述べない。
`es` のノードの名前を持つ宣言（前までの実行が残した内容の宣言）は除き、そのノードの作るテーブルが代わる。 -/
def shownBefore (ts : List Schema.Table) (es : Stages) : List Schema.Table :=
  es.foldl (fun ts x => leftTables x.1 x.2 ++ ts ++ [outputTable x.1 (ownColumns x.1 x.2)]) (ts.filter fun t => !(es.map (·.1)).contains t.table)

/-- 意味: 読み終えたノードの並び `done` の後の、`Progress.tables`。`shownBefore` に、期限を加えたもの。 -/
def tablesBefore (ts : List Schema.Table) (done : List Done) : List Schema.Table :=
  done.foldl (fun ts e => tablesAfter ts e (ownColumns e.raw.name e.source)) ts

/-- 意味: 渡されたスキーマの宣言。読めない文書なら空。 -/
def StepInput.declared (i : StepInput) : List Schema.Table := match Schema.ofJson i.schemas with
  | .ok ts => ts
  | .error _ => []

/-- 意味: `tables` のどの表も、処理の並び `es` のノードがそれまでに作った列か、渡されたスキーマの宣言の列を、同じ名前で、そのまま持つこと。期限だけは、宣言と違ってよい。 -/
def ShownTables (i : StepInput) (es : Stages) (tables : List Schema.Table) : Prop :=
  ∀ t ∈ tables, ∃ u, foundTable (shownBefore i.declared es) t.table = some u ∧ t = { u with expires := t.expires }

/-- 意味: 処理の並び `es` のうち、名前 `n` のノードより前にあるもの。 -/
def _root_.Flowtract.GoogleSql.Tree.Stages.before (es : Stages) (n : String) : Stages := es.takeWhile (·.1 != n)

/-- What `Progress` holds is what the finished nodes leave. -/
structure Progress.Tracks (f : Fixed) (p : Progress) : Prop where
  decls : p.decls = declsBefore (treeDecls f.static.sources f.contracts) (treesOf p.done)
  tables : p.tables = tablesBefore f.static.sources p.done
  moved : p.moved = movedBefore (treesOf p.done)

theorem Progress.Tracks.start (f : Fixed) : Progress.Tracks f ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], [], []⟩ := ⟨rfl, rfl, rfl⟩

theorem Progress.Tracks.next {f : Fixed} {p : Progress} (h : p.Tracks f) {l : Looked} (hl : ∀ d cols ex, l = .done d cols ex → cols = ownColumns d.raw.name d.source) :
    (p.next l).Tracks f := by
  cases l with
  | wait rs => exact ⟨h.decls, h.tables, h.moved⟩
  | done d cols ex =>
    obtain rfl := hl d cols ex rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [Progress.next, h.decls, treesOf, List.map_append, declsBefore, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      rfl
    · simp only [Progress.next, h.tables, tablesBefore, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · simp only [Progress.next, h.moved, treesOf, List.map_append, movedBefore, List.flatMap_append, movedAfter, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split <;> rfl

/-! ## Reading the target as a table changes nothing of this -/

theorem ownColumns_atReading (d : Done) : ownColumns d.atReading.raw.name d.atReading.source = ownColumns d.raw.name d.source := by
  unfold Done.atReading
  split
  · rename_i s h; rw [h]; simp only [ownColumns_single]; rfl
  · rename_i s h; rw [h, ownColumns_cached]; exact ownColumns_single ..
  · rfl

theorem atReading_left (d : Done) : d.atReading.raw = d.raw ∧ d.atReading.fading = d.fading ∧ d.atReading.source.isUpdate = d.source.isUpdate ∧
    ∀ n, d.atReading.source.others n = d.source.others n ∧ ∀ v, d.atReading.source.columnsOf v = d.source.columnsOf v := by
  unfold Done.atReading
  split <;> (try rename_i h; rw [h]) <;> exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩

private theorem fold_map {α β : Type} {F : α → β → α} {g : β → β} (h : ∀ a b, F a (g b) = F a b) : ∀ (l : List β) (a : α), (l.map g).foldl F a = l.foldl F a
  | [], _ => rfl
  | b :: l, a => by rw [List.map_cons, List.foldl_cons, h, fold_map h l]; rfl

private theorem same_seen (target : String) (d : Done) : let e := if d.raw.name = target then d.atReading else d
    e.raw = d.raw ∧ e.fading = d.fading ∧ ownColumns e.raw.name e.source = ownColumns d.raw.name d.source ∧ e.source.isUpdate = d.source.isUpdate ∧
      ∀ n, e.source.others n = d.source.others n ∧ ∀ v, e.source.columnsOf v = d.source.columnsOf v := by
  dsimp only
  split
  · obtain ⟨h1, h2, h3, h4⟩ := atReading_left d
    exact ⟨h1, h2, ownColumns_atReading d, h3, h4⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem settled_before (target : String) (done : List Done) (k : Nat) :
    (∀ D, declsBefore D (treesOf ((settled target done).take k)) = declsBefore D (treesOf (done.take k))) ∧
      (∀ ts, tablesBefore ts ((settled target done).take k) = tablesBefore ts (done.take k)) ∧
      movedBefore (treesOf ((settled target done).take k)) = movedBefore (treesOf (done.take k)) := by
  unfold settled
  split
  · rw [← List.map_take]
    generalize done.take k = l
    refine ⟨fun D => ?_, fun ts => ?_, ?_⟩
    · simp only [declsBefore, treesOf, List.foldl_map]
      congr 1; funext D d
      obtain ⟨h1, -, h3, h4, h5⟩ := same_seen target d
      have hw : ∀ D o, wrote (if d.raw.name = target then d.atReading else d).source D o = wrote d.source D o := fun D o => by unfold wrote; rw [(h5 "").2]
      rw [h1] at h3
      simp only [leftDecls, h1, h3, h4, (h5 _).1, funext fun D => funext (hw D)]
    · refine fold_map (fun ts d => ?_) l ts
      obtain ⟨h1, h2, h3, -, h5⟩ := same_seen target d
      rw [h1] at h3
      simp only [tablesAfter, h3, leftTables, h1, h2, (h5 _).1, (h5 "").2]
    · simp only [movedBefore, treesOf, List.flatMap_map]
      congr 1; funext d
      obtain ⟨h1, -, -, h4, h5⟩ := same_seen target d
      simp only [h1, h4, (h5 _).1]
  · exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩

end Flowtract.Translate

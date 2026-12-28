import Flowtract.GoogleSql.Tree.Extend
import Flowtract.GoogleSql.Tree.PipelineSim
import Flowtract.GoogleSql.Core.Paths

/-!
# Flowtract.GoogleSql.Tree.Stages — a pipeline whose nodes depend on the state of their table, on the trees

`Tree.Pipeline` is one sequence of statements. A node that is created the first time and updated afterwards does
something else in every case, so a pipeline with such nodes is one sequence of statements **for every case**
(`Stages.nodes`), as in the core (`Core.Stages.closure`).

`Stages.conv` converts every statement once. `Stages.conv_case` says that the result is, in every case, the
conversion of the sequence of statements of that case; so what is proved of the conversion of a pipeline holds for
every case.
-/

namespace Flowtract.GoogleSql.Tree

open Core (SqlType Rel Views Closure Branch Segment Update after refreshOf)

/-- 意味: パイプラインのノード 1 つの処理。
* `single` — 1 つの問い合わせで作り直すテーブルか、論理ビュー。
* `script` — 複数の文。`outs` は、文が作るテーブルのうち、後のノードが読めるもので、プロジェクトの中での名前と、最後の内容の文の並びの中での
  名前の組。1 つのテーブルを作り直すノードでは、ノードの名前のテーブルだけ。空なら、文が成功することだけに意味がある。
* `update` — 実行の前の状態に応じて変わる処理。順に、テーブルが無いとき、あるとき、全件更新のとき（許されていなければ「なし」）、テーブルが在るときの全件更新（その前と同じなら「なし」）。最後の文が、
  名前 `after n` のテーブルを作る。
* `cached` — マテリアライズドビュー。同じ問い合わせを 2 度置く。名前 `refreshOf n` のテーブル（作成と更新の計算。誰も読まない）と、読む文から見える論理ビュー `n`。 -/
inductive Stage where
  | single (isView : Bool) (s : Stmt)
  | script (s : List Node) (outs : List (String × String))
  | update (create update : List Node) (refresh rebuild : Option (List Node))
  | cached (s : Stmt)

abbrev Stages := List (String × Stage)

/-- 意味: 結果の行を、値を変えずに、読む問い合わせへ渡す処理か。 -/
def Stage.asRead : Stage → Bool
  | .single _ s => s.asRead
  | _ => false

/-- 意味: 作成、更新、全件更新、テーブルが在るときの全件更新の、どの場合の文も並べたもの。場合によらず文のすべてを数えるものは、どれもここから作る。 -/
abbrev everyCase (create update : List Node) (refresh rebuild : Option (List Node)) : List Node := create ++ update ++ refresh.getD [] ++ rebuild.getD []

/-- 意味: その場合に実行する文の並び。選び方は `Core.Update.segment` と同じ。 -/
def Stage.nodes (n : String) (b : Branch) : Stage → List Node
  | .single v s => [⟨n, v, s, none⟩]
  | .cached s => [⟨refreshOf n, false, s.saved, none⟩, ⟨n, true, s, none⟩]
  | .script s _ => s
  | .update c u r w =>
    let usual := if b.present then u else c
    if b.refresh then r.elim usual fun r => if b.present then w.getD r else r else usual

/-- 意味: パイプラインの、1 つの場合の文の並び。 -/
def Stages.nodes (es : Stages) (p : String → Branch) : List Node := es.flatMap fun x => x.2.nodes x.1 (p x.1)

/-- 意味: ノードの処理が作る名前のすべて。 -/
def Stage.made (n : String) : Stage → List String
  | .single .. => [n]
  | .cached _ => [refreshOf n, n]
  | .script s _ => (s.map (·.name)).eraseDups
  | .update c u r w => ((everyCase c u r w).map (·.name)).eraseDups

/-- 意味: ノードが使う名前のすべて。実行の前の状態の名前も含む。 -/
def Stage.names (n : String) : Stage → List String
  | x@(.update ..) => n :: x.made n
  | x => x.made n

/-- 意味: ノードの名前のテーブルかビューが、文の並びの中で持つ名前。スクリプトが自分の名前のテーブルを作らなければ「なし」。 -/
def Stage.own? (n : String) : Stage → Option String
  | .single .. => some n
  | .cached _ => some n
  | .script _ outs => outs.lookup n
  | .update .. => some (after n)

def Stages.names (es : Stages) : List String := es.flatMap fun x => x.2.names x.1

/-! ## The conversion -/

/-- 意味: 論理ビューのノードか。 -/
def Stage.isView : Stage → Bool
  | .single v _ => v
  | _ => false

/-- 意味: マテリアライズドビューのノードか。 -/
def Stage.isCached : Stage → Bool
  | .cached _ => true
  | _ => false

/-- 意味: 読む文に、問い合わせの結果そのものとして見えるノードか。論理ビューとマテリアライズドビュー。 -/
def Stage.isRead : Stage → Bool
  | .single v _ => v
  | .cached _ => true
  | _ => false

/-- 意味: 実行の前の状態に応じて処理が変わるノードか。 -/
def Stage.isUpdate : Stage → Bool
  | .update .. => true
  | _ => false

theorem Stage.own_update {n : String} {x : Stage} (h : x.isUpdate = true) : x.own? n = some (after n) := by
  cases x <;> first | rfl | cases h

/-- 意味: 変換したノード。
* `cols` — ノードの名前のテーブルかビューの、列の名前と型。自分の名前のテーブルを作らないスクリプトでは空。
* `outs` — 後のノードが読める名前と、その列の名前と型。
* `stage` — 実行計画。 -/
structure Converted where
  name : String
  cols : List (String × SqlType)
  outs : List (String × List (String × SqlType))
  stage : Core.Stage

def Converted.types (x : Converted) : List SqlType := x.cols.map (·.2)

/-- 意味: 実行の前の状態を持つノードか。 -/
def Converted.hasState (x : Converted) : Bool := x.stage.state?.isSome

/-- 意味: 結果をテーブルに保存する文のノードか。 -/
def Node.Stores (x : Node) : Prop := x.isView = false ∧ x.stmt.asRead = false

/-- The statements of a closure without views. -/
def segmentOf (cl : Closure) : Segment := cl.map fun x => (x.1, ⟨match x.2 with | .result q _ | .view q _ => q, x.2.cols, x.2.delivery.gate⟩)

/-- 意味: 変換した文の並び `cl` の中の、テーブル `out` の列の名前と型。名前は、文の木の出力のもの。 -/
def tableCols (ns : List Node) (cl : Closure) (out : String) : V (List (String × SqlType)) :=
  match (ns.zip cl).find? (·.1.name == out) with
  | some (x, y) => do
    let names := x.stmt.output.map (·.1)
    if names.length ≠ y.2.cols.length then bad "script" s!"the columns of {out}"
    .ok (names.zip y.2.cols)
  | none => bad "script" s!"no statement makes {out}"

/-- 意味: 順に実行する文の並びの変換。どれもテーブルを作る文で、そのうちの 1 つがテーブル `out` を作る。その後に、確かめるだけの文があってもよい。結果は、文の並びと、`out` の列。 -/
def segmentConv (D : Decls) (C : Core.Decls) (vs : Views) (out : String) (ns : List Node) : V (Segment × List (String × SqlType)) := do
  let cl ← nodesConv D C vs ns
  if ns.any fun x => x.isView || x.stmt.asRead then bad "script" s!"a statement for {out} makes no table"
  let cols ← tableCols ns cl out
  .ok (segmentOf cl, cols)

/-- 意味: 後のノードが読めるテーブルの列。テーブルの名前、最後の内容の名前、列の名前と型の組にする。 -/
def outsConv (ns : List Node) (cl : Closure) : List (String × String) → V (List (String × String × List (String × SqlType)))
  | [] => .ok []
  | (t, v) :: outs => do
    let cols ← tableCols ns cl v
    let rest ← outsConv ns cl outs
    .ok ((t, v, cols) :: rest)

/-- 意味: スクリプトの変換。どれもテーブルを作る文で、`outs` のどの内容も、文の 1 つが作る。結果は、文の並びと、`outs` のテーブルの列。 -/
def scriptConv (D : Decls) (C : Core.Decls) (vs : Views) (n : String) (ns : List Node) (outs : List (String × String)) :
    V (Segment × List (String × String × List (String × SqlType))) := do
  let cl ← nodesConv D C vs ns
  if ns.any fun x => x.isView || x.stmt.asRead then bad "script" s!"a statement of {n} makes no table"
  let made ← outsConv ns cl outs
  .ok (segmentOf cl, made)

/-- 意味: 変換したノードを、後のノードが読む表として加える。 -/
def Decls.addCols (D : Decls) (n : String) (cols : List (String × SqlType)) : Decls := D.add n (cols.map (·.1)) (cols.map (·.2))

/-- 意味: 後のノードが読める表 `outs` を、順に加える。 -/
def Decls.grow (D : Decls) (outs : List (String × List (String × SqlType))) : Decls := outs.foldl (fun D o => D.addCols o.1 o.2) D

/-- 意味: 後のノードが読める表 `outs` の列の型を、形式モデルの宣言に、順に加える。 -/
def growTables (C : Core.Decls) (outs : List (String × List (String × SqlType))) : Core.Decls :=
  outs.foldl (fun C o => addTable C o.1 (o.2.map (·.2))) C

/-- 意味: 全件更新の処理の変換。作成の処理と同じ列を持つテーブルを作ること。許されていなければ「なし」。 -/
def refreshConv (D : Decls) (C : Core.Decls) (vs : Views) (n : String) (cols : List (String × SqlType)) : Option (List Node) → V (Option Segment)
  | none => .ok none
  | some r => do
    let (seg, cols') ← segmentConv D C vs (after n) r
    if cols' ≠ cols then refuse (.value "the full refresh of" n "other columns than its creation" "the same columns")
    .ok (some seg)

/-- 意味: ノードを順に変換する。どの文も 1 回だけ変換する。更新の処理と、テーブルが在るときの全件更新の処理は、作成の処理と同じ列を持つ、実行の前の状態を読める。 -/
def stagesConv (D : Decls) (C : Core.Decls) (vs : Views) : Stages → V (List Converted)
  | [] => .ok []
  | (n, .single v s) :: rest => do
    let cl ← nodesConv D C vs [⟨n, v, s, none⟩]
    match cl with
    | [(_, .view r ts)] =>
      let cols := (s.output.map (·.1)).zip ts
      if cols.map (·.2) ≠ ts ∨ cols.map (·.1) ≠ s.output.map (·.1) then bad "pipeline" s!"the columns of {n}"
      .ok (⟨n, cols, [(n, cols)], .view r ts⟩ :: (← stagesConv (D.addCols n cols) C ((n, vs.plan r) :: vs) rest))
    | [(_, .result r ⟨ts, k, g⟩)] =>
      let cols := (s.output.map (·.1)).zip ts
      if cols.map (·.2) ≠ ts ∨ cols.map (·.1) ≠ s.output.map (·.1) then bad "pipeline" s!"the columns of {n}"
      .ok (⟨n, cols, [(n, cols)], .result r ⟨ts, k, g⟩⟩ :: (← stagesConv (D.addCols n cols) (leaveTable C n ⟨ts, k, g⟩) vs rest))
    | _ => bad "pipeline" n
  | (n, .cached s) :: rest => do
    let cl ← nodesConv D C vs [⟨n, true, s, none⟩]
    match cl with
    | [(_, .view r ts)] =>
      let cols := (s.output.map (·.1)).zip ts
      if cols.map (·.2) ≠ ts ∨ cols.map (·.1) ≠ s.output.map (·.1) then bad "pipeline" s!"the columns of {n}"
      .ok (⟨n, cols, [(n, cols)], .cached r ts⟩ :: (← stagesConv (D.addCols n cols) C ((n, vs.plan r) :: vs) rest))
    | _ => bad "pipeline" n
  | (n, .script s outs) :: rest => do
    let (seg, made) ← scriptConv D C vs n s outs
    .ok (⟨n, (made.lookup n).elim [] (·.2), made.map (·.2), .script seg (made.map fun o => ⟨o.1, o.2.1, o.2.2.map (·.2)⟩)⟩ ::
      (← stagesConv (D.grow (made.map (·.2))) (growTables C (made.map (·.2))) vs rest))
  | (n, .update c u r w) :: rest => do
    let (create, cols) ← segmentConv D C vs (after n) c
    let ts := cols.map (·.2)
    let (update, cols') ← segmentConv (D.addCols n cols) (addTable C n ts) vs (after n) u
    if cols' ≠ cols then refuse (.value "the update of" n "other columns than its creation" "the same columns")
    let refresh ← refreshConv D C vs n cols r
    let rebuild ← refreshConv (D.addCols n cols) (addTable C n ts) vs n cols w
    .ok (⟨n, cols, [(after n, cols)], .kept ⟨ts, create, update, refresh, rebuild⟩⟩ :: (← stagesConv (D.addCols (after n) cols) (addTable C (after n) ts) vs rest))

/-- 意味: 名前 `m` が、`n`、`@`、数字の並びの形であるときの `n`。`n` が `@after` で終われば、それを除いたものも。 -/
def numberedOf (m : String) : List String :=
  match m.toList.reverse.dropWhile Char.isDigit with
  | '@' :: r => String.ofList r.reverse :: (if "@after".toList.reverse.isPrefixOf r then [String.ofList (r.drop 6).reverse] else [])
  | _ => []

/-- Some statements of a script make no node. Such a statement has the name of its table with `@` and a number, or with `@after@` and a number, and this name decides whose functions it uses. Only these names must be free;
that a name has `@` in it is no fault.

意味: どのノードの処理も、ほかのノードの名前に、`@` と番号か、`@after@` と番号を付けた名前を使わないこと。 -/
def Stages.signed (es : Stages) : Bool :=
  es.all fun x => (x.2.names x.1).all fun m => (numberedOf m).all fun p => p == x.1 || !es.any (·.1 == p)

/-- A target that is a materialized view is read once and is a table here (`Translate.settled`); another one is a mistake of the caller.

意味: パイプラインの形についての確認。対象は、自分の名前のテーブルかビューを作るノードの 1 つであること。ビューを対象にできるのは、ノードがすべてビューのときだけ。
マテリアライズドビューは、読んだ時点のテーブルに直してから対象にする。名前は互いに異なり、入力テーブルの名前とも異なること。 -/
def Stages.fits (D : Decls) (es : Stages) (target : String) : V Unit := do
  if !decide es.names.Nodup then refuse (.value "the pipeline" ("table " ++ (((es.names.zipIdx.find? fun x => (es.names.take x.2).contains x.1).map fun x => ((x.1.splitOn "@").head?).getD x.1).getD "")) "made by two nodes" "a table that one node makes")
  if es.names.any fun n => (D.tables n).isSome then bad "pipeline" "a node has the name of an input table"
  match es.find? (·.1 = target) with
  | none => bad "pipeline" s!"no node is {target}"
  | some x => do
    if x.2.own? target ≠ some (if x.2.isUpdate then after target else target) then bad "pipeline" s!"no statement makes {target}"
    if x.2.isCached then bad "pipeline" s!"the target {target} is a materialized view that was not read"
    if x.2.isView ∧ es.any (!·.2.isView) then refuse (.value "view" target "over a table" "over views")

/-- 意味: パイプラインの変換。形を確かめて（`Stages.fits`）、ノードを順に変換する。 -/
def Stages.conv (D : Decls) (es : Stages) (target : String) : V (List Converted) := do
  es.fits D target
  stagesConv D D.core [] es

def stagesOf (cs : List Converted) : Core.Stages := cs.map fun x => (x.name, x.stage)

/-- 意味: その場合に、文から見える入力。宣言された入力に、実行の前にある状態のテーブルを加えたもの。 -/
def caseDecls (D : Decls) (cs : List Converted) (p : String → Branch) : Decls :=
  { D with tables := fun n => match cs.find? fun x => x.name = n ∧ x.hasState with
      | some x => if (p n).present then some ⟨x.cols.map (·.1), x.types, (List.range x.types.length).map some⟩ else none
      | none => D.tables n }

/-! ## Statements in a row -/

theorem mapM_length {α β ε : Type} (f : α → Except ε β) : ∀ (l : List α) (r : List β), l.mapM f = .ok r → r.length = l.length
  | [], r, h => by cases h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases h1 : f a with
    | error e => rw [h1] at h; cases h
    | ok b =>
      cases h2 : l.mapM f with
      | error e => rw [h1, h2] at h; cases h
      | ok bs => rw [h1, h2] at h; cases h; simp [mapM_length f l bs h2]

/-- The names and types of the converted columns are those of the output of the tree. -/
theorem Stmt.conv_columns {s : Stmt} {D : Decls} {cols r} (h : s.conv D = .ok (cols, r)) :
    cols.map (·.1) = s.output.map (·.1) ∧ s.output.mapM (fun c => sqlType c.2.type) = .ok (cols.map (·.2)) := by
  change _ = (s.plain D.externs).output.map (·.1) ∧ (s.plain D.externs).output.mapM _ = _
  replace h : (s.plain D.externs).convPlain D = .ok (cols, r) := Stmt.conv_ok h
  generalize s.plain D.externs = s at h
  simp only [Stmt.convPlain, bind_ok] at h
  obtain ⟨q, -, ts, h2, ps, -, h⟩ := h
  have hl := mapM_length _ _ _ h2
  generalize (if ps = List.range q.cols.length then q.rel else Rel.project (ps.map .col) q.rel) = r' at h
  split at h
  · cases h
    rw [List.map_fst_zip (by simp [hl]), List.map_snd_zip (by simp [hl])]
    exact ⟨rfl, h2⟩
  · cases h

theorem nodesConv_next {D : Decls} {C : Core.Decls} {vs : Views} {x : Node} {rest : List Node} {cols : List (String × SqlType)} {r : Rel} {cl : Closure}
    (hv : x.isView = false) (h1 : D.tables x.name = none) (h2 : x.stmt.conv D = .ok (cols, r)) (h3 : (vs.plan r).type? C [] = some (cols.map (·.2)))
    (h4 : ∀ m ∈ (vs.plan r).tables, m ≠ Core.workName ∧ (C.tables m).isSome) (hg : x.gated D C vs (cols.map (·.2)) = true)
    (h5 : nodesConv (D.add x.name (cols.map (·.1)) (cols.map (·.2))) (leaveTable C x.name ⟨cols.map (·.2), x.stmt.asRead, x.gate⟩) vs rest = .ok cl) :
    nodesConv D C vs (x :: rest) = .ok ((x.name, .result r ⟨cols.map (·.2), x.stmt.asRead, x.gate⟩) :: cl) := by
  have h4' : ((vs.plan r).tables.all fun n => decide (n ≠ Core.workName) && (C.tables n).isSome) = true :=
    List.all_eq_true.2 fun m hm => by simp only [(h4 m hm).2, Bool.and_true, decide_eq_true_eq]; exact (h4 m hm).1
  simp only [nodesConv, h1, h2, h3, h4', hg, hv, h5, bind, Except.bind]; simp

theorem nodesConv_next_view {D : Decls} {C : Core.Decls} {vs : Views} {x : Node} {rest : List Node} {cols : List (String × SqlType)} {r : Rel} {cl : Closure}
    (hv : x.isView = true) (h1 : D.tables x.name = none) (h2 : x.stmt.conv D = .ok (cols, r)) (h3 : (vs.plan r).type? C [] = some (cols.map (·.2)))
    (h4 : ∀ m ∈ (vs.plan r).tables, m ≠ Core.workName ∧ (C.tables m).isSome) (hg : x.gated D C vs (cols.map (·.2)) = true)
    (h5 : nodesConv (D.add x.name (cols.map (·.1)) (cols.map (·.2))) C ((x.name, vs.plan r) :: vs) rest = .ok cl) :
    nodesConv D C vs (x :: rest) = .ok ((x.name, .view r (cols.map (·.2))) :: cl) := by
  have h4' : ((vs.plan r).tables.all fun n => decide (n ≠ Core.workName) && (C.tables n).isSome) = true :=
    List.all_eq_true.2 fun m hm => by simp only [(h4 m hm).2, Bool.and_true, decide_eq_true_eq]; exact (h4 m hm).1
  simp only [nodesConv, h1, h2, h3, h4', hg, hv, h5, bind, Except.bind]; simp

theorem Decls.Within.add {D D' : Decls} (h : D.Within D') (n : String) (ns : List String) (ts : List SqlType) : (D.add n ns ts).Within (D'.add n ns ts) where
  tables m l hm := by
    simp only [Decls.add] at hm ⊢
    split at hm
    · rename_i e; rw [ite_eq_left e]; exact hm
    · rename_i e; rw [ite_eq_right e]; exact h.tables m l hm
  contracts := h.contracts
  externs := h.externs
  models := h.models
  inner := h.inner

theorem leaveTable_within {C C' : Core.Decls} (h : C.Within C') (n : String) : ∀ d : Core.Delivery, (leaveTable C n d).Within (leaveTable C' n d)
  | ⟨ts, false, _⟩ => h.set n ts
  | ⟨_, true, _⟩ => h

/-- What the condition of a node reads stays there when more is declared. -/
theorem Node.gated_within {D D' : Decls} {C C' : Core.Decls} {vs : Views} (hD : D.Within D') (hC : C.Within C') {x : Node} {ts : List SqlType}
    (h : x.gated D C vs ts = true) : x.gated D' C' vs ts = true := by
  cases hx : x.gate with
  | none => simp [Node.gated, hx]
  | some g =>
    simp only [Node.gated, hx, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩ := h
    obtain ⟨lay, h4, h5⟩ := Option.map_eq_some_iff.1 g3
    refine ⟨⟨⟨⟨g0, hC.tables _ _ g1⟩, g2⟩, by rw [hD.tables _ _ h4]; exact congrArg some h5⟩, ?_⟩
    cases hb : g.before with
    | none => rfl
    | some b =>
      simp only [hb, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at g4 ⊢
      obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := g4
      refine ⟨⟨⟨hC.tables _ _ b1, b2⟩, b3⟩, ?_⟩
      split at b4
      · rename_i cols m b5
        rw [Stmt.conv_within hD _ _ b5]; exact b4
      · cases b4

theorem addTable_within {C C' : Core.Decls} (h : C.Within C') (n : String) (ts : List SqlType) : (addTable C n ts).Within (addTable C' n ts) :=
  h.set n ts

/-- One more table changes nothing for what was declared without it. -/
theorem Decls.Within.added {D D' : Decls} (h : D.Within D') {n : String} (hf : D'.tables n = none) (ns : List String) (ts : List SqlType) :
    D.Within (D'.add n ns ts) where
  tables m l hm := by
    have hm := h.tables m l hm
    have e : m ≠ n := fun e => by rw [e, hf] at hm; cases hm
    simp only [Decls.add, e, ↓reduceIte]; exact hm
  contracts := h.contracts
  externs := h.externs
  models := h.models
  inner := h.inner

theorem addTable_added {C C' : Core.Decls} (h : C.Within C') {n : String} (hf : C.tables n = none) (ts : List SqlType) :
    C.Within (addTable C' n ts) :=
  ⟨fun m l hm => by
    have e : m ≠ n := fun e => by rw [e, hf] at hm; cases hm
    simp only [addTable, e, ↓reduceIte]; exact h.tables m l hm, h.contracts⟩

/-- What is declared after some statements: other names mean what they meant. -/
structure Follows (D : Decls) (C : Core.Decls) (made : List String) (D' : Decls) (C' : Core.Decls) : Prop where
  other : ∀ m, m ∉ made → D'.tables m = D.tables m ∧ C'.tables m = C.tables m
  contracts : D'.contracts = D.contracts ∧ C'.contracts = C.contracts
  externs : D'.externs = D.externs
  models : D'.models = D.models
  inner : D'.inner = D.inner

/-- **Statements convert to the same plans when more is declared, and what follows them is converted after them.** -/
theorem nodesConv_append : ∀ (a : List Node) {D D' : Decls} {C C' : Core.Decls} {vs : Views} {cl : Closure}, nodesConv D C vs a = .ok cl →
    (∀ x ∈ a, x.Stores) → D.Within D' → C.Within C' → (∀ x ∈ a, D'.tables x.name = none) →
    ∃ D'' C'', Follows D' C' (a.map (·.name)) D'' C'' ∧
      (∀ (k : Nat) x y, a[k]? = some x → cl[k]? = some y →
        D''.tables x.name = some ⟨x.stmt.output.map (·.1), y.2.cols, (List.range y.2.cols.length).map some⟩ ∧ C''.tables x.name = some y.2.cols) ∧
      ∀ rest k, nodesConv D'' C'' vs rest = .ok k → nodesConv D' C' vs (a ++ rest) = .ok (cl ++ k)
  | [], D, D', C, C', vs, cl, h, _, _, _, _ => by
    cases h
    exact ⟨D', C', ⟨fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, fun k _ _ h => by simp at h, fun _ _ hk => hk⟩
  | x :: a, D, D', C, C', vs, cl, h, hv, hD, hC, hf => by
    obtain ⟨-, cols, r, cl', h1, h2, h3, hg, h4⟩ := nodesConv_cons h
    rcases h4 with ⟨e, -⟩ | ⟨e, h4, rfl⟩
    · rw [(hv x List.mem_cons_self).1] at e; cases e
    obtain ⟨hv1, hv2⟩ := hv x List.mem_cons_self
    rw [hv2, leaveTable_stored] at h4
    obtain ⟨-, n2, -⟩ := nodesConv_names _ h
    have hne : ∀ y ∈ a, y.name ≠ x.name := by
      intro y hy he
      have hm := (nodesConv_names _ h4).2.1 y hy
      simp [Decls.add, he] at hm
    obtain ⟨D'', C'', f, hl, hr⟩ := nodesConv_append a h4 (fun y hy => hv y (List.mem_cons_of_mem _ hy))
      (hD.add x.name _ _) (addTable_within hC x.name (cols.map (·.2))) (fun y hy => by simp [Decls.add, hne y hy, hf y (List.mem_cons_of_mem _ hy)])
    have hx : x.name ∉ a.map (·.name) := fun hm => by obtain ⟨y, hy, e⟩ := List.mem_map.1 hm; exact hne y hy e
    refine ⟨D'', C'', ⟨fun m hm => ?_, ⟨f.contracts.1, f.contracts.2⟩, f.externs, f.models, f.inner⟩, fun k y z hy hz => ?_, fun rest k hk => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hm
      simpa [Decls.add, addTable, hm.1] using f.other m hm.2
    · cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy hz
        subst hy hz
        obtain ⟨g1, g2⟩ := f.other x.name hx
        simp [g1, g2, Decls.add, addTable, Core.Node.cols, (Stmt.conv_columns h1).1]
      | succ k => exact hl k y z (by simpa using hy) (by simpa using hz)
    · exact nodesConv_next hv1 (hf x List.mem_cons_self) (Stmt.conv_within hD _ _ h1)
        (Core.Rel.type_within hC h2) (fun m hm => by
          refine ⟨(h3 m hm).1, ?_⟩
          obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.1 (h3 m hm).2; rw [hC.tables m ts ht]; rfl) (Node.gated_within hD hC hg) (by rw [hv2]; exact hr rest k hk)

/-! ## One node -/

theorem unique_of_nodup {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: l, h, a, b, ha, hb, e => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb') h1
    · exact absurd (e ▸ List.mem_map_of_mem ha') h1
    · exact unique_of_nodup h2 ha' hb' e

theorem segmentOf_closure : ∀ {cl : Closure}, (∀ x ∈ cl, x.2.delivery.asRead = false) → (segmentOf cl).closure = cl
  | [], _ => rfl
  | (n, .result q ⟨cols, true, g⟩) :: cl, h => by have := h _ List.mem_cons_self; cases this
  | (n, .result q ⟨cols, false, g⟩) :: cl, h => congrArg ((n, Core.Node.result q ⟨cols, false, g⟩) :: ·) (segmentOf_closure fun x hx => h x (List.mem_cons_of_mem _ hx))
  | (n, .view q cols) :: cl, h => by have := h _ List.mem_cons_self; cases this

/-- The layout of a table with these columns. -/
def layoutOf (cols : List (String × SqlType)) : Layout := ⟨cols.map (·.1), cols.map (·.2), (List.range (cols.map (·.2)).length).map some⟩

theorem addCols_self (D : Decls) (n : String) (cols : List (String × SqlType)) : (D.addCols n cols).tables n = some (layoutOf cols) := by
  simp [Decls.addCols, Decls.add, layoutOf]

theorem addCols_other (D : Decls) {n m : String} (cols : List (String × SqlType)) (h : m ≠ n) : (D.addCols n cols).tables m = D.tables m := by
  simp [Decls.addCols, Decls.add, h]

theorem tableCols_ok {ns : List Node} {cl : Closure} {out : String} {cols : List (String × SqlType)} (h : tableCols ns cl out = .ok cols) :
    ∃ (k : Nat) (x : Node) (y : String × Core.Node), ns[k]? = some x ∧ cl[k]? = some y ∧
      x.name = out ∧ x.stmt.output.map (·.1) = cols.map (·.1) ∧ y.2.cols = cols.map (·.2) := by
  unfold tableCols at h
  split at h
  · rename_i x y hf
    obtain ⟨k, hk⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some hf)
    obtain ⟨hx, hy⟩ := List.getElem?_zip_eq_some.1 hk
    have e1 : x.name = out := by simpa using List.find?_some hf
    simp only [bad_else, Except.ok.injEq, Decidable.not_not] at h
    obtain ⟨e2, rfl⟩ := h
    refine ⟨k, x, y, hx, hy, e1, ?_, ?_⟩
    · rw [List.map_fst_zip (by omega)]
    · rw [List.map_snd_zip (by omega)]
  · simp at h

theorem stores_iff {ns : List Node} : (ns.any fun x => x.isView || x.stmt.asRead) = false ↔ ∀ x ∈ ns, x.Stores := by
  simp [Node.Stores]

/-- Statements that store their results are converted to tables. -/
theorem nodesConv_stores : ∀ {ns : List Node} {D : Decls} {C : Core.Decls} {vs : Views} {cl : Closure}, nodesConv D C vs ns = .ok cl →
    (∀ x ∈ ns, x.Stores) → ∀ x ∈ cl, x.2.delivery.asRead = false
  | [], _, _, _, _, h, _ => by cases h; nofun
  | x :: ns, _, _, _, _, h, hv => by
    obtain ⟨-, cols, r, cl', -, -, -, -, h'⟩ := nodesConv_cons h
    rcases h' with ⟨e, -⟩ | ⟨-, h', rfl⟩
    · exact nomatch e.symm.trans (hv x List.mem_cons_self).1
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (hv x List.mem_cons_self).2
      · exact nodesConv_stores (ns := ns) h' (fun z hz => hv z (List.mem_cons_of_mem _ hz)) y hy

theorem segmentConv_ok {D : Decls} {C : Core.Decls} {vs : Views} {out : String} {ns : List Node} {seg cols}
    (h : segmentConv D C vs out ns = .ok (seg, cols)) :
    nodesConv D C vs ns = .ok seg.closure ∧ (∀ x ∈ ns, x.Stores) ∧ ∃ (k : Nat) (x : Node) (y : String × Core.Node), ns[k]? = some x ∧ seg.closure[k]? = some y ∧
      x.name = out ∧ x.stmt.output.map (·.1) = cols.map (·.1) ∧ y.2.cols = cols.map (·.2) := by
  simp only [segmentConv, bind_ok, bad_else, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨cl, h1, h2, cols', h3, rfl, rfl⟩ := h
  have h2 : ∀ x ∈ ns, x.Stores := stores_iff.1 (Bool.eq_false_iff.2 h2)
  rw [segmentOf_closure (nodesConv_stores h1 h2)]
  exact ⟨h1, h2, tableCols_ok h3⟩

theorem outsConv_ok {ns : List Node} {cl : Closure} : ∀ {outs : List (String × String)} {made}, outsConv ns cl outs = .ok made →
    made.map (fun o => (o.1, o.2.1)) = outs ∧ ∀ o ∈ made, ∃ (k : Nat) (x : Node) (y : String × Core.Node), ns[k]? = some x ∧ cl[k]? = some y ∧
      x.name = o.2.1 ∧ x.stmt.output.map (·.1) = o.2.2.map (·.1) ∧ y.2.cols = o.2.2.map (·.2)
  | [], _, h => by cases h; exact ⟨rfl, nofun⟩
  | (t, v) :: outs, _, h => by
    simp only [outsConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨cols, h1, rest, h2, rfl⟩ := h
    obtain ⟨i1, i2⟩ := outsConv_ok h2
    refine ⟨by rw [List.map_cons, i1], fun o ho => ?_⟩
    rcases List.mem_cons.1 ho with rfl | ho
    · exact tableCols_ok h1
    · exact i2 o ho

theorem scriptConv_ok {D : Decls} {C : Core.Decls} {vs : Views} {n : String} {ns : List Node} {outs : List (String × String)} {seg made}
    (h : scriptConv D C vs n ns outs = .ok (seg, made)) :
    nodesConv D C vs ns = .ok seg.closure ∧ (∀ x ∈ ns, x.Stores) ∧ made.map (fun o => (o.1, o.2.1)) = outs ∧
      ∀ o ∈ made, ∃ (k : Nat) (x : Node) (y : String × Core.Node), ns[k]? = some x ∧ seg.closure[k]? = some y ∧
        x.name = o.2.1 ∧ x.stmt.output.map (·.1) = o.2.2.map (·.1) ∧ y.2.cols = o.2.2.map (·.2) := by
  simp only [scriptConv, bind_ok, bad_else, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨cl, h1, h2, made', h3, rfl, rfl⟩ := h
  have h2 : ∀ x ∈ ns, x.Stores := stores_iff.1 (Bool.eq_false_iff.2 h2)
  rw [segmentOf_closure (nodesConv_stores h1 h2)]
  exact ⟨h1, h2, outsConv_ok h3⟩

/-- An own table of a script is among the converted ones. -/
theorem lookup_made {α : Type} : ∀ {made : List (String × String × α)} {n v : String}, (made.map fun o => (o.1, o.2.1)).lookup n = some v →
    ∃ c, (n, v, c) ∈ made ∧ made.lookup n = some (v, c)
  | [], _, _, h => by cases h
  | (t, w, c) :: made, n, v, h => by
    rw [List.map_cons, List.lookup_cons] at h
    cases e : n == t with
    | true =>
      obtain rfl : n = t := by simpa using e
      simp only [e, Option.some.injEq] at h
      subst h
      exact ⟨c, List.mem_cons_self, by simp⟩
    | false =>
      simp only [e] at h
      obtain ⟨c', h1, h2⟩ := lookup_made h
      exact ⟨c', List.mem_cons_of_mem _ h1, by simpa [List.lookup_cons, e] using h2⟩

/-! What follows some statements still holds what was declared before them, and with it the tables of the statements. -/

theorem addCols_within {D D'' : Decls} (h : D.Within D'') {n : String} {cols : List (String × SqlType)} (ht : D''.tables n = some (layoutOf cols)) :
    (D.addCols n cols).Within D'' := by
  refine ⟨fun m l hm => ?_, h.contracts, h.externs, h.models, h.inner⟩
  by_cases e : m = n
  · rw [e, addCols_self] at hm; cases hm; rw [e]; exact ht
  · rw [addCols_other _ _ e] at hm; exact h.tables m l hm

theorem addTable_into {C C'' : Core.Decls} (h : C.Within C'') {n : String} {ts : List SqlType} (ht : C''.tables n = some ts) : (addTable C n ts).Within C'' := by
  refine ⟨fun m us hm => ?_, h.contracts⟩
  by_cases e : m = n
  · subst e; simp only [addTable, ↓reduceIte] at hm; rw [ht]; exact hm
  · simp only [addTable, e, ↓reduceIte] at hm; exact h.tables m us hm

theorem grow_within : ∀ (outs : List (String × List (String × SqlType))) {D D'' : Decls} {C C'' : Core.Decls}, D.Within D'' → C.Within C'' →
    (∀ o ∈ outs, D''.tables o.1 = some (layoutOf o.2) ∧ C''.tables o.1 = some (o.2.map (·.2))) → (D.grow outs).Within D'' ∧ (growTables C outs).Within C''
  | [], _, _, _, _, hD, hC, _ => ⟨hD, hC⟩
  | o :: outs, D, _, C, _, hD, hC, h => by
    have h1 := h o List.mem_cons_self
    have h2 := grow_within outs (addCols_within hD h1.1) (addTable_into hC h1.2) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simpa only [Decls.grow, growTables, List.foldl_cons] using h2

/-- The statements of one node in a larger pipeline. `outs` are tables they make, each with the columns of the statement that makes it. -/
theorem statements_case {D D₀ D' : Decls} {C C₀ C' : Core.Decls} {vs : Views} {ns : List Node} {cl : Closure} (outs : List (String × List (String × SqlType)))
    (h1 : nodesConv D₀ C₀ vs ns = .ok cl) (h2 : ∀ x ∈ ns, x.Stores)
    (ho : ∀ o ∈ outs, ∃ (k : Nat) (x : Node) (y : String × Core.Node), ns[k]? = some x ∧ cl[k]? = some y ∧
      x.name = o.1 ∧ x.stmt.output.map (·.1) = o.2.map (·.1) ∧ y.2.cols = o.2.map (·.2))
    (h0 : D₀.Within D') (c0 : C₀.Within C') (hD : D.Within D') (hC : C.Within C')
    (hf : ∀ m ∈ ns.map (·.name), D'.tables m = none) (hc : ∀ m ∈ ns.map (·.name), C.tables m = none) :
    ∃ D'' C'', Follows D' C' (ns.map (·.name)) D'' C'' ∧ (D.grow outs).Within D'' ∧ (growTables C outs).Within C'' ∧
      ∀ rest k, nodesConv D'' C'' vs rest = .ok k → nodesConv D' C' vs (ns ++ rest) = .ok (cl ++ k) := by
  obtain ⟨D'', C'', f, hl, hr⟩ := nodesConv_append ns h1 h2 h0 c0 fun x hx => hf _ (List.mem_map_of_mem hx)
  have wD : D.Within D'' := by
    refine ⟨fun m l hm => ?_, fun g c hg => ?_, by rw [f.externs]; exact hD.externs, by rw [f.models]; exact hD.models, by rw [f.inner]; exact hD.inner⟩
    · have hm := hD.tables m l hm
      rw [(f.other m fun hi => by rw [hf m hi] at hm; cases hm).1]; exact hm
    · have := hD.contracts g c hg
      simpa [Core.Decls.contract?, Decls.core, f.contracts.1] using this
  have wC : C.Within C'' := by
    refine ⟨fun m ts hm => ?_, fun g c hg => ?_⟩
    · rw [(f.other m fun hi => by rw [hc m hi] at hm; cases hm).2]; exact hC.tables m ts hm
    · have := hC.contracts g c hg
      simpa [Core.Decls.contract?, f.contracts.2] using this
  obtain ⟨w1, w2⟩ := grow_within outs wD wC fun o hm => by
    obtain ⟨k, x, y, hx, hy, e, e1, e2⟩ := ho o hm
    obtain ⟨l1, l2⟩ := hl k x y hx hy
    rw [← e, l1, l2, e1, e2]
    exact ⟨rfl, rfl⟩
  exact ⟨D'', C'', f, w1, w2, hr⟩

/-- The statements that make one table, in a larger pipeline. -/
theorem segment_case {D D₀ D' : Decls} {C C₀ C' : Core.Decls} {vs : Views} {out : String} {ns : List Node} {seg cols}
    (h : segmentConv D₀ C₀ vs out ns = .ok (seg, cols)) (h0 : D₀.Within D') (c0 : C₀.Within C') (hD : D.Within D') (hC : C.Within C')
    (hf : ∀ m ∈ ns.map (·.name), D'.tables m = none) (hc : ∀ m ∈ ns.map (·.name), C.tables m = none) :
    ∃ D'' C'', Follows D' C' (ns.map (·.name)) D'' C'' ∧ (D.addCols out cols).Within D'' ∧ (addTable C out (cols.map (·.2))).Within C'' ∧
      ∀ rest k, nodesConv D'' C'' vs rest = .ok k → nodesConv D' C' vs (ns ++ rest) = .ok (seg.closure ++ k) := by
  obtain ⟨h1, h2, ho⟩ := segmentConv_ok h
  exact statements_case [(out, cols)] h1 h2 (fun o hm => by cases List.mem_singleton.1 hm; exact ho) h0 c0 hD hC hf hc

/-! ## Every case -/

/-- 意味: ノードの処理が作る名前のすべて。 -/
def Stages.made (es : Stages) : List String := es.flatMap fun x => x.2.made x.1

theorem Stage.made_names (n : String) (x : Stage) : ∀ m ∈ x.made n, m ∈ x.names n := by
  cases x <;> simp only [Stage.names] <;> intro m hm <;> first | exact hm | exact List.mem_cons_of_mem _ hm

theorem Stages.made_names (es : Stages) : ∀ m ∈ es.made, m ∈ es.names := by
  intro m hm
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
  exact List.mem_flatMap.2 ⟨x, hx, Stage.made_names _ _ m hm⟩

/-- The statements of a case make names of the node only. -/
theorem Stage.nodes_made (n : String) (b : Branch) (x : Stage) : ∀ m ∈ (x.nodes n b).map (·.name), m ∈ x.made n := by
  cases x with
  | single v s => simp [Stage.nodes, Stage.made]
  | cached s => simp [Stage.nodes, Stage.made]
  | script s outs => exact fun m hm => List.mem_eraseDups.2 hm
  | update c u r w =>
    intro m hm
    refine List.mem_eraseDups.2 ?_
    simp only [Stage.nodes] at hm
    simp only [List.map_append, List.mem_append]
    cases r <;> cases w <;> cases h1 : b.present <;> cases h2 : b.refresh <;> simp_all

/-- What is asked of the declarations in which a case is converted: the states that are there have their columns, and
no name the pipeline makes is taken. -/
structure Ready (p : String → Branch) (es : Stages) (cs : List Converted) (D : Decls) (C : Core.Decls) : Prop where
  states : ∀ x ∈ cs, x.hasState = true → (p x.name).present = true → D.tables x.name = some (layoutOf x.cols) ∧ C.tables x.name = some x.types
  free : ∀ m ∈ es.made, D.tables m = none

theorem addTable_core {D : Decls} {C : Core.Decls} (h : ∀ m, D.tables m = none → C.tables m = none) (n : String) (cols : List (String × SqlType)) :
    ∀ m, (D.addCols n cols).tables m = none → (addTable C n (cols.map (·.2))).tables m = none := by
  intro m hm
  by_cases e : m = n
  · rw [e, addCols_self] at hm; cases hm
  · rw [addCols_other _ _ e] at hm; simpa [addTable, e] using h m hm

theorem leaveTable_core {D : Decls} {C : Core.Decls} (h : ∀ m, D.tables m = none → C.tables m = none) (n : String) (cols : List (String × SqlType)) :
    ∀ (k : Bool) (g : Option Core.Gate) m, (D.addCols n cols).tables m = none → (leaveTable C n ⟨cols.map (·.2), k, g⟩).tables m = none
  | false, _, m, hm => addTable_core h n cols m hm
  | true, _, m, hm => by
    by_cases e : m = n
    · rw [e, addCols_self] at hm; cases hm
    · rw [addCols_other _ _ e] at hm; exact h m hm

theorem grow_core : ∀ (outs : List (String × List (String × SqlType))) {D : Decls} {C : Core.Decls}, (∀ m, D.tables m = none → C.tables m = none) →
    ∀ m, (D.grow outs).tables m = none → (growTables C outs).tables m = none
  | [], _, _, h => h
  | o :: outs, _, _, h => grow_core outs (addTable_core h o.1 o.2)

/-- The states of a converted pipeline are nodes of it. -/
theorem stagesConv_state : ∀ {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted}, stagesConv D C vs es = .ok cs →
    ∀ x ∈ cs, x.hasState = true → x.name ∈ es.names
  | [], _, _, _, _, h => by cases h; nofun
  | (n, .single v s) :: rest, D, C, vs, cs, h => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    split at h
    all_goals first
      | (simp only [bad_else, bind_ok, Except.ok.injEq] at h
         obtain ⟨-, cs', h', rfl⟩ := h
         intro x hx hs
         rcases List.mem_cons.1 hx with rfl | hx
         · cases hs
         · exact List.mem_append_right _ (stagesConv_state h' x hx hs))
      | (simp at h)
  | (n, .cached s) :: rest, D, C, vs, cs, h => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    split at h
    · simp only [bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      intro x hx hs
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hs
      · exact List.mem_append_right _ (stagesConv_state h' x hx hs)
    · simp at h
  | (n, .script s outs) :: rest, D, C, vs, cs, h => by
    simp only [stagesConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, -, cs', h', rfl⟩ := h
    intro x hx hs
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hs
    · exact List.mem_append_right _ (stagesConv_state h' x hx hs)
  | (n, .update c u r w) :: rest, D, C, vs, cs, h => by
    simp only [stagesConv, bind_ok, refuse_else, Except.ok.injEq] at h
    obtain ⟨⟨seg, cols⟩, -, ⟨seg', cols'⟩, -, -, rf, -, rb, -, cs', h', rfl⟩ := h
    intro x hx hs
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ (stagesConv_state h' x hx hs)

/-- After the statements of one node, the rest of the pipeline is ready. -/
theorem Ready.next {p : String → Branch} {n : String} {st : Stage} {rest : Stages} {x : Converted} {cs : List Converted} {D' D'' : Decls} {C' C'' : Core.Decls}
    {ms : List String} (h : Ready p ((n, st) :: rest) (x :: cs) D' C') (hn : (Stages.names ((n, st) :: rest)).Nodup)
    (hs : ∀ y ∈ cs, y.hasState = true → y.name ∈ rest.names) (hm : ∀ m ∈ ms, m ∈ st.made n) (f : Follows D' C' ms D'' C'') : Ready p rest cs D'' C'' := by
  obtain ⟨-, -, h3⟩ := List.nodup_append.1 (show (st.names n ++ rest.names).Nodup from hn)
  have ne : ∀ m ∈ rest.names, m ∉ ms := fun m hr hi => h3 m (Stage.made_names _ _ m (hm m hi)) m hr rfl
  refine ⟨fun y hy hst hp => ?_, fun m hr => ?_⟩
  · obtain ⟨a, b⟩ := f.other y.name (ne _ (hs y hy hst))
    rw [a, b]; exact h.states y (List.mem_cons_of_mem _ hy) hst hp
  · rw [(f.other m (ne m (Stages.made_names _ m hr))).1]; exact h.free m (List.mem_append_right _ hr)

/-- **Every case is the conversion of its own statements.** -/
theorem stagesConv_case (p : String → Branch) : ∀ (es : Stages) {D D' : Decls} {C C' : Core.Decls} {vs : Views} {cs : List Converted},
    stagesConv D C vs es = .ok cs → D.Within D' → C.Within C' → (∀ m, D.tables m = none → C.tables m = none) → es.names.Nodup →
    Ready p es cs D' C' → nodesConv D' C' vs (es.nodes p) = .ok ((stagesOf cs).closure p)
  | [], _, _, _, _, _, _, h, _, _, _, _, _ => by cases h; rfl
  | (n, .single v s) :: rest, D, D', C, C', vs, cs, h, hD, hC, hDC, hn, hr => by
    have h0 := h
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, h1, h⟩ := h
    obtain ⟨-, cols, r, cl', g1, g2, g3, -, g4⟩ := nodesConv_cons h1
    have hfree : D'.tables n = none := hr.free n (by simp [Stages.made, Stage.made])
    have hz : (s.output.map (·.1)).zip (cols.map (·.2)) = cols := by
      rw [← (Stmt.conv_columns g1).1]; exact (List.zip_of_prod rfl rfl).symm
    have g3' : ∀ m ∈ (vs.plan r).tables, m ≠ Core.workName ∧ (C'.tables m).isSome := fun m hm => by
      refine ⟨(g3 m hm).1, ?_⟩
      obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.1 (g3 m hm).2; rw [hC.tables m ts ht]; rfl
    rcases g4 with ⟨e, g4, rfl⟩ | ⟨e, g4, rfl⟩ <;> cases g4 <;> dsimp only at e h
    · simp only [hz, bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      refine nodesConv_next_view e hfree (Stmt.conv_within hD _ _ g1) (Core.Rel.type_within hC g2) g3' rfl ?_
      refine stagesConv_case p rest h' (hD.add n _ _) hC (fun m hm => hDC m (add_none hm).2) (List.nodup_append.1 hn).2.1 ?_
      exact hr.next hn (stagesConv_state h') (ms := [n]) (by simp [Stage.made])
        ⟨fun m hm => ⟨by simp only [List.mem_singleton] at hm; simp [Decls.add, hm], rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · simp only [hz, bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      refine nodesConv_next e hfree (Stmt.conv_within hD _ _ g1) (Core.Rel.type_within hC g2) g3' rfl ?_
      refine stagesConv_case p rest h' (hD.add n _ _) (leaveTable_within hC n _) (leaveTable_core hDC n cols _ _) (List.nodup_append.1 hn).2.1 ?_
      exact hr.next hn (stagesConv_state h') (ms := [n]) (by simp [Stage.made])
        ⟨fun m hm => by simp only [List.mem_singleton] at hm; simp [Decls.add, leaveTable_tables, hm], ⟨rfl, leaveTable_contracts⟩, rfl, rfl, rfl⟩
  | (n, .cached s) :: rest, D, D', C, C', vs, cs, h, hD, hC, hDC, hn, hr => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, h1, h⟩ := h
    obtain ⟨-, cols, r, cl', g1, g2, g3, -, g4⟩ := nodesConv_cons h1
    have hk : D'.tables (refreshOf n) = none := hr.free (refreshOf n) (by simp [Stages.made, Stage.made])
    have hfree : D'.tables n = none := hr.free n (by simp [Stages.made, Stage.made])
    have hkn : n ≠ refreshOf n := fun e => by
      have h1 : [refreshOf n, n].Nodup := (List.nodup_append.1 (show ([refreshOf n, n] ++ Stages.names rest).Nodup from hn)).1
      exact (List.nodup_cons.1 h1).1 (List.mem_singleton.2 e.symm)
    have hz : (s.output.map (·.1)).zip (cols.map (·.2)) = cols := by
      rw [← (Stmt.conv_columns g1).1]; exact (List.zip_of_prod rfl rfl).symm
    rcases g4 with ⟨-, g4, rfl⟩ | ⟨e, -⟩
    · cases g4
      dsimp only at h
      simp only [hz, bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      have hDk : D.tables (refreshOf n) = none := by
        cases e : D.tables (refreshOf n) with
        | none => rfl
        | some l => have := hD.tables _ l e; rw [hk] at this; cases this
      have wD : D.Within (D'.add (refreshOf n) (cols.map (·.1)) (cols.map (·.2))) := hD.added hk _ _
      have wC : C.Within (addTable C' (refreshOf n) (cols.map (·.2))) := addTable_added hC (hDC _ hDk) _
      have g3' : ∀ m ∈ (vs.plan r).tables, m ≠ Core.workName ∧ (C'.tables m).isSome := fun m hm => by
        refine ⟨(g3 m hm).1, ?_⟩
        obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.1 (g3 m hm).2; rw [hC.tables m ts ht]; rfl
      have g3'' : ∀ m ∈ (vs.plan r).tables, m ≠ Core.workName ∧ ((addTable C' (refreshOf n) (cols.map (·.2))).tables m).isSome := fun m hm => by
        refine ⟨(g3 m hm).1, ?_⟩
        obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.1 (g3 m hm).2; rw [wC.tables m ts ht]; rfl
      refine nodesConv_next (x := ⟨refreshOf n, false, s.saved, none⟩) rfl hk (show s.conv D' = _ from Stmt.conv_within hD _ _ g1) (Core.Rel.type_within hC g2) g3' rfl ?_
      refine nodesConv_next_view (x := ⟨n, true, s, none⟩) rfl (by simp [Decls.add, hkn, hfree]) (Stmt.conv_within wD _ _ g1) (Core.Rel.type_within wC g2) g3'' rfl ?_
      refine stagesConv_case p rest h' (wD.add n _ _) wC (fun m hm => hDC m (add_none hm).2) (List.nodup_append.1 hn).2.1 ?_
      exact hr.next hn (stagesConv_state h') (ms := [refreshOf n, n]) (by simp [Stage.made])
        ⟨fun m hm => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm; simp [Decls.add, leaveTable_tables, hm.1, hm.2],
          ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · cases e
  | (n, .script s outs) :: rest, D, D', C, C', vs, cs, h, hD, hC, hDC, hn, hr => by
    simp only [stagesConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, h1, cs', h', rfl⟩ := h
    obtain ⟨g1, g2, -, g3⟩ := scriptConv_ok h1
    have hin := Stage.nodes_made n (p n) (.script s outs)
    have hf : ∀ m ∈ s.map (·.name), D'.tables m = none := fun m hm => hr.free m (List.mem_append_left _ (hin m hm))
    have hc : ∀ m ∈ s.map (·.name), C.tables m = none := fun m hm => hDC m (by
      cases e : D.tables m with
      | none => rfl
      | some l => have := hD.tables m l e; rw [hf m hm] at this; cases this)
    obtain ⟨D'', C'', f, w1, w2, k⟩ := statements_case (made.map (·.2)) g1 g2
      (fun o ho => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ho; exact g3 z hz) hD hC hD hC hf hc
    exact k _ _ (stagesConv_case p rest h' w1 w2 (grow_core _ hDC) (List.nodup_append.1 hn).2.1 (hr.next hn (stagesConv_state h') hin f))
  | (n, .update c u r w) :: rest, D, D', C, C', vs, cs, h, hD, hC, hDC, hn, hr => by
    simp only [stagesConv, bind_ok, refuse_else, Except.ok.injEq] at h
    obtain ⟨⟨seg, cols⟩, h1, ⟨seg', cols'⟩, h2, e2, rf, h3, rb, h4, cs', h', rfl⟩ := h
    simp only [Decidable.not_not] at e2
    subst e2
    have hin := Stage.nodes_made n (p n) (.update c u r w)
    have hf : ∀ m ∈ (Stage.nodes n (p n) (.update c u r w)).map (·.name), D'.tables m = none := fun m hm => hr.free m (List.mem_append_left _ (hin m hm))
    have hc : ∀ m ∈ (Stage.nodes n (p n) (.update c u r w)).map (·.name), C.tables m = none := fun m hm => hDC m (by
      cases e : D.tables m with
      | none => rfl
      | some l => have := hD.tables m l e; rw [hf m hm] at this; cases this)
    have key : ∃ D₀ C₀, D₀.Within D' ∧ C₀.Within C' ∧
        segmentConv D₀ C₀ vs (after n) (Stage.nodes n (p n) (.update c u r w)) = .ok (Update.segment ⟨cols'.map (·.2), seg, seg', rf, rb⟩ (p n), cols') := by
      have state (hp : (p n).present = true) : (D.addCols n cols').Within D' ∧ (addTable C n (cols'.map (·.2))).Within C' := by
        obtain ⟨s1, s2⟩ := hr.states _ List.mem_cons_self rfl hp
        refine ⟨⟨fun m l hm => ?_, hD.contracts, hD.externs, hD.models, hD.inner⟩, ⟨fun m ts hm => ?_, hC.contracts⟩⟩
        · by_cases e : m = n
          · rw [e, addCols_self] at hm; cases hm; rw [e]; exact s1
          · rw [addCols_other _ _ e] at hm; exact hD.tables m l hm
        · by_cases e : m = n
          · subst e; simp only [addTable, ↓reduceIte] at hm; rw [← hm]; exact s2
          · simp only [addTable, e, ↓reduceIte] at hm; exact hC.tables m ts hm
      have usual : ∃ D₀ C₀, D₀.Within D' ∧ C₀.Within C' ∧
          segmentConv D₀ C₀ vs (after n) (if (p n).present then u else c) = .ok (if (p n).present then seg' else seg, cols') := by
        cases hp : (p n).present with
        | false => exact ⟨D, C, hD, hC, h1⟩
        | true => exact ⟨_, _, (state hp).1, (state hp).2, h2⟩
      simp only [Stage.nodes, Update.segment]
      cases (p n).refresh with
      | false => exact usual
      | true =>
        cases r with
        | none => cases h3; exact usual
        | some r =>
          simp only [refreshConv, bind_ok, refuse_else, Except.ok.injEq, Decidable.not_not] at h3
          obtain ⟨⟨seg'', cols''⟩, h3, e3, rfl⟩ := h3
          subst e3
          have fresh : ∃ D₀ C₀, D₀.Within D' ∧ C₀.Within C' ∧ segmentConv D₀ C₀ vs (after n) r = .ok (seg'', cols'') := ⟨D, C, hD, hC, h3⟩
          cases hp : (p n).present with
          | false => exact fresh
          | true =>
            cases w with
            | none => cases h4; exact fresh
            | some w =>
              simp only [refreshConv, bind_ok, refuse_else, Except.ok.injEq, Decidable.not_not] at h4
              obtain ⟨⟨seg3, cols3⟩, h4, e4, rfl⟩ := h4
              subst e4
              exact ⟨_, _, (state hp).1, (state hp).2, h4⟩
    obtain ⟨D₀, C₀, k1, k2, k3⟩ := key
    obtain ⟨D'', C'', f, w1, w2, k⟩ := segment_case k3 k1 k2 hD hC hf hc
    exact k _ _ (stagesConv_case p rest h' w1 w2 (addTable_core hDC _ cols') (List.nodup_append.1 hn).2.1 (hr.next hn (stagesConv_state h') hin f))

/-- 意味: 実行の前の状態を持つノードの名前。 -/
def Stages.stateNames (es : Stages) : List String := (es.filter (·.2.isUpdate)).map (·.1)

/-- 意味: ノードの結果が、その場合の文の並びの中で持つ名前。 -/
def Stages.final (es : Stages) (n : String) : String := if n ∈ es.stateNames then after n else n

/-- The converted nodes are the nodes, one by one. -/
theorem stagesConv_shape : ∀ {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted}, stagesConv D C vs es = .ok cs →
    cs.map (fun x => (x.name, x.hasState, x.stage.isView)) = es.map fun x => (x.1, x.2.isUpdate, x.2.isView)
  | [], _, _, _, _, h => by cases h; rfl
  | (n, .single v s) :: rest, D, C, vs, cs, h => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, h1, h⟩ := h
    have hv := (nodesConv_names _ h1).1
    split at h
    all_goals first
      | (simp only [bad_else, bind_ok, Except.ok.injEq] at h
         obtain ⟨-, cs', h', rfl⟩ := h
         simp only [List.map_cons, List.map_nil, Core.Node.isView, List.cons.injEq, Prod.mk.injEq, and_true] at hv
         rw [List.map_cons, List.map_cons, stagesConv_shape h', ← hv.2]; rfl)
      | (simp at h)
  | (n, .cached s) :: rest, D, C, vs, cs, h => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    split at h
    · simp only [bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      rw [List.map_cons, List.map_cons, stagesConv_shape h']; rfl
    · simp at h
  | (n, .script s outs) :: rest, D, C, vs, cs, h => by
    simp only [stagesConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, -, cs', h', rfl⟩ := h
    rw [List.map_cons, List.map_cons, stagesConv_shape h']; rfl
  | (n, .update c u r w) :: rest, D, C, vs, cs, h => by
    simp only [stagesConv, bind_ok, refuse_else, Except.ok.injEq] at h
    obtain ⟨⟨seg, cols⟩, -, ⟨seg', cols'⟩, -, -, rf, -, rb, -, cs', h', rfl⟩ := h
    rw [List.map_cons, List.map_cons, stagesConv_shape h']; rfl

theorem stagesConv_states {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted} (h : stagesConv D C vs es = .ok cs) :
    (cs.filter (·.hasState)).map (·.name) = es.stateNames := by
  have := congrArg (fun l => (l.filter (·.2.1)).map (·.1)) (stagesConv_shape h)
  simpa [List.filter_map, Function.comp_def, Stages.stateNames] using this

theorem Stages.stateNames_sublist : ∀ es : Stages, es.stateNames.Sublist es.names
  | [] => .slnil
  | (n, x) :: rest => by
    have ih := Stages.stateNames_sublist rest
    cases x with
    | single v s | script s | cached s => exact ih.trans (List.sublist_append_right ..)
    | update c u r w => exact (ih.trans (List.sublist_append_right ..)).cons_cons n

/-- What the pipeline makes has another name than the states. -/
theorem Stages.made_state : ∀ {es : Stages}, es.names.Nodup → ∀ m ∈ es.made, m ∉ es.stateNames
  | [], _, _, hm, _ => nomatch hm
  | (n, x) :: rest, hn, m, hm, hs => by
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 (show (x.names n ++ Stages.names rest).Nodup from hn)
    have hs : (x.isUpdate = true ∧ m = n) ∨ m ∈ Stages.stateNames rest := by
      cases x <;> simpa [Stages.stateNames, Stage.isUpdate] using hs
    rcases List.mem_append.1 (show m ∈ x.made n ++ Stages.made rest from hm) with hm' | hm' <;> rcases hs with ⟨hu, rfl⟩ | hs
    · cases x with
      | single | script | cached => cases hu
      | update c u r w => exact (List.nodup_cons.1 h1).1 hm'
    · exact h3 m (Stage.made_names _ _ m hm') m ((Stages.stateNames_sublist rest).subset hs) rfl
    · cases x with
      | single | script | cached => cases hu
      | update c u r w => exact h3 m List.mem_cons_self m (Stages.made_names _ m hm') rfl
    · exact Stages.made_state h2 m hm' hs

/-- The columns of a node with one query are those of the output of its tree. -/
theorem stagesConv_single : ∀ {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted}, stagesConv D C vs es = .ok cs →
    ∀ (k : Nat) (n : String) (v : Bool) (s : Stmt), es[k]? = some (n, .single v s) → ∃ x, cs[k]? = some x ∧ x.cols.map (·.1) = s.output.map (·.1) ∧
      s.output.mapM (fun c => sqlType c.2.type) = .ok x.types
  | [], _, _, _, _, _, k, _, _, _, hk => by simp at hk
  | (n, .single v s) :: rest, D, C, vs, cs, h, k, m, v', s', hk => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, h1, h⟩ := h
    obtain ⟨-, cols, r, cl', h2, -, -, -, h3⟩ := nodesConv_cons h1
    obtain ⟨c1, c2⟩ := Stmt.conv_columns h2
    split at h
    all_goals first
      | (simp only [bad_else, bind_ok, Except.ok.injEq] at h
         obtain ⟨hc, cs', h', rfl⟩ := h
         cases k with
         | succ k => exact stagesConv_single h' k m v' s' hk
         | zero =>
           cases hk
           simp only [not_or, Decidable.not_not] at hc
           refine ⟨_, rfl, hc.2, ?_⟩
           rw [Converted.types, hc.1, c2]
           rcases h3 with ⟨-, h3, e⟩ | ⟨-, h3, e⟩ <;> cases h3 <;> cases e <;> rfl)
      | (simp at h)
  | (n, .cached s) :: rest, D, C, vs, cs, h, k, m, v', s', hk => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    split at h
    · simp only [bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      cases k with
      | zero => cases hk
      | succ k => exact stagesConv_single h' k m v' s' hk
    · simp at h
  | (n, .script s outs) :: rest, D, C, vs, cs, h, k, m, v', s', hk => by
    simp only [stagesConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, -, cs', h', rfl⟩ := h
    cases k with
    | zero => cases hk
    | succ k => exact stagesConv_single h' k m v' s' hk
  | (n, .update c u r w) :: rest, D, C, vs, cs, h, k, m, v', s', hk => by
    simp only [stagesConv, bind_ok, refuse_else, Except.ok.injEq] at h
    obtain ⟨⟨seg, cols⟩, -, ⟨seg', cols'⟩, -, -, rf, -, rb, -, cs', h', rfl⟩ := h
    cases k with
    | zero => cases hk
    | succ k => exact stagesConv_single h' k m v' s' hk

/-- Every node is converted with the columns of its tree. -/
theorem nodesConv_columns : ∀ {nodes : List Node} {D : Decls} {C : Core.Decls} {vs : Views} {cl : Closure}, nodesConv D C vs nodes = .ok cl →
    ∀ (k : Nat) (x : Node) (y : String × Core.Node), nodes[k]? = some x → cl[k]? = some y → x.stmt.output.mapM (fun c => sqlType c.2.type) = .ok y.2.cols
  | [], _, _, _, _, _, k, x, _, hk, _ => by simp at hk
  | x :: rest, D, C, vs, cl, h, k, y, z, hk, hz => by
    obtain ⟨-, cols, r, cl', h1, -, -, -, h⟩ := nodesConv_cons h
    cases k with
    | zero =>
      cases hk
      rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> cases hz <;> exact (Stmt.conv_columns h1).2
    | succ k =>
      rcases h with ⟨-, h2, rfl⟩ | ⟨-, h2, rfl⟩ <;> exact nodesConv_columns h2 k y z hk hz

/-- The statement that makes the table has the columns of the result. -/
theorem segmentConv_output {D : Decls} {C : Core.Decls} {vs : Views} {out : String} {ns : List Node} {sc : Segment × List (String × SqlType)}
    (h : segmentConv D C vs out ns = .ok sc) : ∃ y ∈ ns, y.isView = false ∧ y.name = out ∧ y.stmt.output.map (·.1) = sc.2.map (·.1) ∧
      y.stmt.output.mapM (fun c => sqlType c.2.type) = .ok (sc.2.map (·.2)) := by
  obtain ⟨g0, g1, k, y, z, g2, g3, g4, g5, g6⟩ := segmentConv_ok h
  refine ⟨y, List.mem_of_getElem? g2, (g1 y (List.mem_of_getElem? g2)).1, g4, g5, ?_⟩
  rw [← g6]
  exact nodesConv_columns g0 k _ _ g2 g3

/-- **The columns of a node are those of the output of the statement that makes its table, in every case.** `v` is the name of that table
among the statements; only a script without a table of its own name has none. -/
theorem stagesConv_output (p : String → Branch) : ∀ {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted},
    stagesConv D C vs es = .ok cs → ∀ (k : Nat) (x : String × Stage) (c : Converted), es[k]? = some x → cs[k]? = some c →
    ∀ v, x.2.own? x.1 = some v → ∃ y ∈ x.2.nodes x.1 (p x.1), y.name = v ∧ y.stmt.output.map (·.1) = c.cols.map (·.1) ∧
      y.stmt.output.mapM (fun c => sqlType c.2.type) = .ok c.types
  | [], _, _, _, _, _, k, _, _, hk, _, _, _ => by simp at hk
  | (n, .single v s) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, w, hw => by
    cases k with
    | zero =>
      cases hk
      obtain ⟨c', h1, h2, h3⟩ := stagesConv_single h 0 n v s rfl
      cases h1.symm.trans hc
      exact ⟨_, List.mem_singleton_self _, Option.some.inj hw, h2.symm, h3⟩
    | succ k =>
      simp only [stagesConv, bind_ok] at h
      obtain ⟨cl, -, h⟩ := h
      split at h
      all_goals first
        | (simp only [bad_else, bind_ok, Except.ok.injEq] at h
           obtain ⟨-, cs', h', rfl⟩ := h
           exact stagesConv_output p h' k x c hk hc w hw)
        | (simp at h)
  | (n, .cached s) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, w, hw => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, h1, h⟩ := h
    obtain ⟨-, cols, r, cl', h2, -, -, -, h3⟩ := nodesConv_cons h1
    obtain ⟨c1, c2⟩ := Stmt.conv_columns h2
    split at h
    · simp only [bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨ho, cs', h', rfl⟩ := h
      cases k with
      | succ k => exact stagesConv_output p h' k x c hk hc w hw
      | zero =>
        cases hk; cases hc
        simp only [not_or, Decidable.not_not] at ho
        refine ⟨⟨n, true, s, none⟩, List.mem_cons_of_mem _ (List.mem_singleton_self _), Option.some.inj hw, ho.2.symm, ?_⟩
        rw [Converted.types, ho.1, c2]
        rcases h3 with ⟨-, h3, e⟩ | ⟨-, h3, e⟩ <;> cases h3 <;> cases e <;> rfl
    · simp at h
  | (n, .script s outs) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, w, hw => by
    simp only [stagesConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, h1, cs', h', rfl⟩ := h
    cases k with
    | zero =>
      cases hk; cases hc
      obtain ⟨g1, -, g2, g3⟩ := scriptConv_ok h1
      have hw : (made.map fun o => (o.1, o.2.1)).lookup n = some w := by rw [g2]; exact hw
      obtain ⟨cols, hm, hl⟩ := lookup_made hw
      obtain ⟨j, y, z, e1, e2, e3, e4, e5⟩ := g3 _ hm
      refine ⟨y, List.mem_of_getElem? e1, e3, ?_, ?_⟩
      · simpa [hl] using e4
      · rw [nodesConv_columns g1 j y z e1 e2, e5]; simp [Converted.types, hl]
    | succ k => exact stagesConv_output p h' k x c hk hc w hw
  | (n, .update cr u r rw) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, w, hw => by
    simp only [stagesConv, bind_ok, refuse_else, Except.ok.injEq] at h
    obtain ⟨sc, h1, sc', h2, he, rf, h3, rb, h4, cs', h', rfl⟩ := h
    simp only [ne_eq, Decidable.not_not] at he
    cases k with
    | succ k => exact stagesConv_output p h' k x c hk hc w hw
    | zero =>
      cases hk; cases hc
      obtain rfl : after n = w := Option.some.inj hw
      have usual : ∃ y ∈ (if (p n).present then u else cr), y.name = after n ∧ y.stmt.output.map (·.1) = sc.2.map (·.1) ∧
          y.stmt.output.mapM (fun c => sqlType c.2.type) = .ok (sc.2.map (·.2)) := by
        split
        · obtain ⟨y, hy, -, g⟩ := segmentConv_output h2
          exact ⟨y, hy, he ▸ g⟩
        · obtain ⟨y, hy, -, g⟩ := segmentConv_output h1
          exact ⟨y, hy, g⟩
      simp only [Stage.nodes]
      cases (p n).refresh with
      | false => exact usual
      | true =>
        cases r with
        | none => exact usual
        | some r =>
          simp only [refreshConv, bind_ok, refuse_else, ne_eq, Decidable.not_not] at h3
          obtain ⟨sc'', h3, he', -⟩ := h3
          obtain ⟨y, hy, -, g⟩ := segmentConv_output h3
          have fresh : ∃ y ∈ r, y.name = after n ∧ y.stmt.output.map (·.1) = sc.2.map (·.1) ∧
              y.stmt.output.mapM (fun c => sqlType c.2.type) = .ok (sc.2.map (·.2)) := ⟨y, hy, he' ▸ g⟩
          cases (p n).present with
          | false => exact fresh
          | true =>
            cases rw with
            | none => exact fresh
            | some rw =>
              simp only [refreshConv, bind_ok, refuse_else, ne_eq, Decidable.not_not] at h4
              obtain ⟨sc3, h4, he4, -⟩ := h4
              obtain ⟨y, hy, -, g⟩ := segmentConv_output h4
              exact ⟨y, hy, he4 ▸ g⟩

/-- The columns of a state are those of its node. -/
theorem stagesConv_types : ∀ {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted}, stagesConv D C vs es = .ok cs →
    ∀ x ∈ cs, ∀ u, x.stage.state? = some u → u.cols = x.types
  | [], _, _, _, _, h, x, hx, _, _ => by cases h; cases hx
  | (n, .single v s) :: rest, D, C, vs, cs, h, x, hx, u, hu => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    split at h
    all_goals first
      | (simp only [bad_else, bind_ok, Except.ok.injEq] at h
         obtain ⟨-, cs', h', rfl⟩ := h
         rcases List.mem_cons.1 hx with rfl | hx
         · cases hu
         · exact stagesConv_types h' x hx u hu)
      | (simp at h)
  | (n, .cached s) :: rest, D, C, vs, cs, h, x, hx, u, hu => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    split at h
    · simp only [bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hu
      · exact stagesConv_types h' x hx u hu
    · simp at h
  | (n, .script s outs) :: rest, D, C, vs, cs, h, x, hx, u, hu => by
    simp only [stagesConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, -, cs', h', rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hu
    · exact stagesConv_types h' x hx u hu
  | (n, .update c u r w) :: rest, D, C, vs, cs, h, x, hx, u', hu => by
    simp only [stagesConv, bind_ok, refuse_else, Except.ok.injEq] at h
    obtain ⟨⟨seg, cols⟩, -, ⟨seg', cols'⟩, -, -, rf, -, rb, -, cs', h', rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hu; rfl
    · exact stagesConv_types h' x hx u' hu

/-- Every node that is no view, logical or materialized, makes its table, under the name `v`, in every case. -/
theorem stagesConv_last (p : String → Branch) : ∀ {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted}, stagesConv D C vs es = .ok cs →
    ∀ x ∈ es, x.2.isView = false → x.2.isCached = false →
      ∀ v, x.2.own? x.1 = some v → ∃ y ∈ x.2.nodes x.1 (p x.1), y.isView = false ∧ y.name = v
  | [], _, _, _, _, _, _, hx, _, _, _, _ => nomatch hx
  | (n, .cached s) :: rest, D, C, vs, cs, h, x, hx, hv, hc, w, hw => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hc
    split at h
    · simp only [bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      exact stagesConv_last p h' x hx hv hc w hw
    · simp at h
  | (n, .single v s) :: rest, D, C, vs, cs, h, x, hx, hv, hc, w, hw => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, h1, h⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_singleton_self _, hv, Option.some.inj hw⟩
    split at h
    all_goals first
      | (simp only [bad_else, bind_ok, Except.ok.injEq] at h
         obtain ⟨-, cs', h', rfl⟩ := h
         exact stagesConv_last p h' x hx hv hc w hw)
      | (simp at h)
  | (n, .script s outs) :: rest, D, C, vs, cs, h, x, hx, hv, hc, w, hw => by
    simp only [stagesConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, h1, cs', h', rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨-, g1, g2, g3⟩ := scriptConv_ok h1
      have hw : (made.map fun o => (o.1, o.2.1)).lookup n = some w := by rw [g2]; exact hw
      obtain ⟨cols, hm, -⟩ := lookup_made hw
      obtain ⟨_, y, -, e1, -, e2, -⟩ := g3 _ hm
      exact ⟨y, List.mem_of_getElem? e1, (g1 y (List.mem_of_getElem? e1)).1, e2⟩
    · exact stagesConv_last p h' x hx hv hc w hw
  | (n, .update c u r rw) :: rest, D, C, vs, cs, h, x, hx, hv, hc, w, hw => by
    simp only [stagesConv, bind_ok, refuse_else, Except.ok.injEq] at h
    obtain ⟨⟨seg, cols⟩, h1, ⟨seg', cols'⟩, h2, -, rf, h3, rb, h4, cs', h', rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain rfl : after n = w := Option.some.inj hw
      have last : ∀ {D C out ns} {sc : Segment × List (String × SqlType)}, segmentConv D C vs out ns = .ok sc → ∃ y ∈ ns, y.isView = false ∧ y.name = out := by
        intro D C out ns sc h
        obtain ⟨-, g1, _, y, -, g2, -, g3, -⟩ := segmentConv_ok h
        exact ⟨y, List.mem_of_getElem? g2, (g1 y (List.mem_of_getElem? g2)).1, g3⟩
      have usual : ∃ y ∈ (if (p n).present then u else c), y.isView = false ∧ y.name = after n := by
        split
        · exact last h2
        · exact last h1
      simp only [Stage.nodes]
      cases (p n).refresh with
      | false => exact usual
      | true =>
        cases r with
        | none => exact usual
        | some r =>
          simp only [refreshConv, bind_ok] at h3
          obtain ⟨sc, h3, -⟩ := h3
          cases (p n).present with
          | false => exact last h3
          | true =>
            cases rw with
            | none => exact last h3
            | some rw =>
              simp only [refreshConv, bind_ok] at h4
              obtain ⟨sc4, h4, -⟩ := h4
              exact last h4
    · exact stagesConv_last p h' x hx hv hc w hw

/-- The name of the result of a node that makes the table `v` of its own name. A node without a state gives it no other name. -/
theorem final_of_mem {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted} (hn : es.names.Nodup) (h : stagesConv D C vs es = .ok cs)
    {x : String × Stage} (hx : x ∈ es) {v : String} (ho : x.2.own? x.1 = some v) (hv : x.2.isUpdate = false → v = x.1) : es.final x.1 = v := by
  cases hu : x.2.isUpdate with
  | true =>
    rw [← Option.some.inj ((Stage.own_update hu).symm.trans ho)]
    exact ite_eq_left (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, hu⟩))
  | false =>
    rw [hv hu] at ho ⊢
    refine ite_eq_right (Stages.made_state hn _ (List.mem_flatMap.2 ⟨x, hx, ?_⟩))
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
    have hl : cs.length = es.length := by simpa using congrArg List.length (stagesConv_shape h)
    have hc : cs[k]? = some (cs[k]'(by have := (List.getElem?_eq_some_iff.1 hk).1; omega)) := List.getElem?_eq_getElem _
    obtain ⟨y, hy, hyn, -⟩ := stagesConv_output (fun _ => ⟨true, false⟩) h k x _ hk hc _ ho
    exact Stage.nodes_made _ _ _ _ (List.mem_map.2 ⟨y, hy, hyn⟩)

theorem Stages.conv_ok {D : Decls} {es : Stages} {target : String} {cs : List Converted} (h : es.conv D target = .ok cs) :
    es.names.Nodup ∧ (∀ n ∈ es.names, D.tables n = none) ∧
      (∃ x ∈ es, x.1 = target ∧ x.2.own? target = some (if x.2.isUpdate then after target else target) ∧
        x.2.isCached = false ∧ (x.2.isView = true → ∀ y ∈ es, y.2.isView = true)) ∧ stagesConv D D.core [] es = .ok cs := by
  simp only [Stages.conv, bind_ok] at h
  obtain ⟨_, h, h3⟩ := h
  simp only [Stages.fits, refuse_else, bad_else] at h
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, ?_, h3⟩
  split at h
  · simp at h
  · rename_i x hx
    simp only [bad_else] at h
    obtain ⟨ho, hnc, h⟩ := h
    refine ⟨x, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx, Decidable.not_not.1 ho, by simpa using hnc, fun hv y hy => ?_⟩
    by_cases hc : x.2.isView = true ∧ es.any (!·.2.isView) = true
    · rw [ite_eq_left hc] at h; cases h
    · cases hy' : y.2.isView with
      | true => rfl
      | false => exact absurd ⟨hv, List.any_eq_true.2 ⟨y, hy, by simp [hy']⟩⟩ hc

theorem numbered_digits (n : Nat) : ∀ c ∈ (toString n).toList, c.isDigit = true := by
  intro c hc
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem numberedOf_at (n : String) (i : Nat) : n ∈ numberedOf (n ++ ("@" ++ toString i)) ∧ n ∈ numberedOf (after n ++ ("@" ++ toString i)) := by
  have cut : ∀ m : String, (m ++ ("@" ++ toString i)).toList.reverse.dropWhile Char.isDigit = '@' :: m.toList.reverse := fun m => by
    have e : (m ++ ("@" ++ toString i)).toList.reverse = (toString i).toList.reverse ++ '@' :: m.toList.reverse := by
      simp only [String.toList_append, List.reverse_append, List.append_assoc]; rfl
    rw [e, List.dropWhile_append_of_pos fun c hc => numbered_digits i c (List.mem_reverse.1 hc)]
    rfl
  constructor
  · unfold numberedOf; rw [cut]; simp
  · have e : (after n).toList.reverse = "@after".toList.reverse ++ n.toList.reverse := by simp only [after, String.toList_append, List.reverse_append]
    unfold numberedOf; rw [cut]
    show _ ∈ String.ofList _ :: (if "@after".toList.reverse.isPrefixOf (after n).toList.reverse then _ else _)
    rw [e, ite_eq_left (by rw [List.isPrefixOf_iff_prefix]; exact List.prefix_append _ _)]
    have : ("@after".toList.reverse ++ n.toList.reverse).drop 6 = n.toList.reverse := List.drop_left' (by decide)
    rw [this]; simp

/-- 題名: 名前の検査を通ったパイプラインでは、ノードの名前に、`@` と番号か、`@after@` と番号を付けた名前を使うのは、そのノードの処理だけである

変数:
* `es` — パイプラインのノード
* `x` — ノード。例: `mart.daily_sales`
* `y` — ノード
* `m` — `y` の処理が使う名前。例: `mart.daily_sales@3`
* `i` — 番号。例: `3` -/
theorem Stages.signed_own {es : Stages} (h : es.signed = true) {x y : String × Stage} (hx : x ∈ es) (hy : y ∈ es) {m : String} {i : Nat}
    (hm : m = x.1 ++ ("@" ++ toString i) ∨ m = after x.1 ++ ("@" ++ toString i)) (hu : m ∈ y.2.names y.1) : y.1 = x.1 := by
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h y hy) _ hu) x.1 (hm.elim (fun e => e ▸ (numberedOf_at _ i).1) fun e => e ▸ (numberedOf_at _ i).2)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
  rcases h2 with h2 | h2
  · exact h2.symm
  · have : (es.any fun z => z.1 == x.1) = true := List.any_eq_true.2 ⟨x, hx, beq_self_eq_true _⟩
    rw [h2] at this; cases this

/-- 題名: 実行の前の状態に応じて処理が変わるパイプラインの変換は、どの場合でも、その場合に実行する文を順に並べたパイプラインの変換である

**The conversion of a pipeline with cases is, in every case, the conversion of the statements of that case.** So what is proved
of `Pipeline.conv` holds of every case.

変数:
* `D` — 文から見える、宣言された入力。例: `raw.orders` だけの宣言
* `es` — パイプラインのノード。例: 作成と更新の処理を持つ `mart.daily_sales` だけ
* `target` — 対象。例: `mart.daily_sales`
* `cs` — 変換の結果
* `p` — ノードごとの場合。例: どのテーブルも既にあり、全件更新は求められていない -/
theorem Stages.conv_case {D : Decls} {es : Stages} {target : String} {cs : List Converted} (h : es.conv D target = .ok cs) (p : String → Branch) :
    Pipeline.conv (caseDecls D cs p) (es.nodes p) (es.final target) = .ok ((stagesOf cs).closure p) := by
  obtain ⟨h1, h2, ⟨x, hx, rfl, ho, hnc, hv⟩, h3⟩ := Stages.conv_ok h
  have hst := stagesConv_states h3
  have hnd : ((cs.filter (·.hasState)).map (·.name)).Nodup := hst ▸ (Stages.stateNames_sublist es).nodup h1
  -- a name that is no state means what it meant
  have other : ∀ m, m ∉ es.stateNames → (caseDecls D cs p).tables m = D.tables m := by
    intro m hm
    simp only [caseDecls]
    split
    · rename_i y hy
      have := List.find?_some hy
      simp only [decide_eq_true_eq] at this
      exact absurd (hst ▸ List.mem_map.2 ⟨y, List.mem_filter.2 ⟨List.mem_of_find?_eq_some hy, this.2⟩, this.1⟩) hm
    · rfl
  have within : D.Within (caseDecls D cs p) := by
    refine ⟨fun m l hm => ?_, fun _ _ h => h, rfl, rfl, rfl⟩
    rw [other m fun hs => by rw [h2 m ((Stages.stateNames_sublist es).subset hs)] at hm; cases hm]; exact hm
  have ready : Ready p es cs (caseDecls D cs p) (caseDecls D cs p).core := by
    refine ⟨fun y hy hs hp => ?_, fun m hm => ?_⟩
    · have hf : cs.find? (fun x => x.name = y.name ∧ x.hasState) = some y := by
        cases hf : cs.find? (fun x => x.name = y.name ∧ x.hasState) with
        | none => exact absurd hf (by simpa using ⟨y, hy, rfl, hs⟩)
        | some z =>
          have hz := List.find?_some hf
          simp only [decide_eq_true_eq] at hz
          exact congrArg some (unique_of_nodup hnd (List.mem_filter.2 ⟨List.mem_of_find?_eq_some hf, hz.2⟩) (List.mem_filter.2 ⟨hy, hs⟩) hz.1)
      have ht : (caseDecls D cs p).tables y.name = some (layoutOf y.cols) := by
        simp only [caseDecls, hf, hp, ↓reduceIte]; rfl
      exact ⟨ht, by simp only [Decls.core, ht]; rfl⟩
    · rw [other m (Stages.made_state h1 m hm)]; exact h2 m (Stages.made_names es m hm)
  have hconv := stagesConv_case p es h3 within within.core (fun m hm => by simp [Decls.core, hm]) h1 ready
  -- the target is there
  have found : ∃ y ∈ es.nodes p, y.name = es.final x.1 ∧ (y.isView = true → ∀ z ∈ es.nodes p, z.isView = true) := by
    have views : x.2.isView = true → ∀ z ∈ es.nodes p, z.isView = true := by
      intro hx' z hz
      obtain ⟨w, hw, hz⟩ := List.mem_flatMap.1 hz
      have := hv hx' w hw
      obtain ⟨n, w⟩ := w
      cases w with
      | single v s => cases List.mem_singleton.1 hz; exact this
      | script | update | cached => cases this
    by_cases hs : x.1 ∈ es.stateNames
    · obtain ⟨w, hw, e⟩ := List.mem_map.1 hs
      obtain ⟨hw, hu⟩ := List.mem_filter.1 hw
      have hwv : w.2.isView = false := by obtain ⟨n, w⟩ := w; cases w <;> first | rfl | cases hu
      have hwc : w.2.isCached = false := by obtain ⟨n, w⟩ := w; cases w <;> first | rfl | cases hu
      obtain ⟨y, hy, y1, y2⟩ := stagesConv_last p h3 w hw hwv hwc _ (Stage.own_update hu)
      exact ⟨y, List.mem_flatMap.2 ⟨w, hw, hy⟩, by rw [y2, e, Stages.final, ite_eq_left hs], fun e => by rw [y1] at e; cases e⟩
    · have hu : x.2.isUpdate = false := by
        cases hu : x.2.isUpdate with
        | false => rfl
        | true => exact absurd (List.mem_map_of_mem (List.mem_filter.2 ⟨hx, hu⟩)) hs
      cases hxv : x.2.isView with
      | false =>
        obtain ⟨y, hy, y1, y2⟩ := stagesConv_last p h3 x hx hxv hnc _ ho
        exact ⟨y, List.mem_flatMap.2 ⟨x, hx, hy⟩, by rw [y2, Stages.final, ite_eq_right hs]; simp [hu], fun e => by rw [y1] at e; cases e⟩
      | true =>
        obtain ⟨n, w⟩ := x
        cases w with
        | single v s =>
          exact ⟨⟨n, v, s, none⟩, List.mem_flatMap.2 ⟨_, hx, List.mem_singleton_self _⟩, by rw [Stages.final, ite_eq_right hs], fun _ => views hxv⟩
        | script | update | cached => cases hxv
  obtain ⟨y, hy, hyn, hyv⟩ := found
  have hfind : (es.nodes p).find? (·.name = es.final x.1) = some y := by
    cases hf : (es.nodes p).find? (·.name = es.final x.1) with
    | none => exact absurd hf (by simpa using ⟨y, hy, hyn⟩)
    | some z =>
      exact congrArg some (unique_of_nodup (nodesConv_names _ hconv).2.2 (List.mem_of_find?_eq_some hf) hy
        ((by simpa using List.find?_some hf : z.name = es.final x.1).trans hyn.symm))
  simp only [Pipeline.conv, hfind, refuse_else]
  exact ⟨by simpa using hyv, hconv⟩

/-- The names of the results are those of the pipeline of the core. -/
theorem stagesOf_final {D : Decls} {es : Stages} {target : String} {cs : List Converted} (h : es.conv D target = .ok cs) (n : String) :
    (stagesOf cs).final n = es.final n := by
  obtain ⟨-, -, -, h3⟩ := Stages.conv_ok h
  have hst := stagesConv_states h3
  have : ((stagesOf cs).states.lookup n).isSome ↔ n ∈ es.stateNames := by
    rw [← hst, List.lookup_isSome_iff]
    simp only [stagesOf, Core.Stages.states, List.mem_map, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff, beq_iff_eq, Converted.hasState, Option.isSome_iff_exists]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, u, hu, rfl⟩, rfl⟩; exact ⟨x, ⟨hx, u, hu⟩, rfl⟩
    · rintro ⟨x, ⟨hx, u, hu⟩, rfl⟩; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, u, hu, rfl⟩, rfl⟩
  simp only [Core.Stages.final, Stages.final, this]

end Flowtract.GoogleSql.Tree

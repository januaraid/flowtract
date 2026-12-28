import Flowtract.GoogleSql.Core.ViewTypes
import Flowtract.GoogleSql.Tree.Stages

/-!
# Flowtract.GoogleSql.Tree.ConvViews — the conversion of a pipeline, with the types of views found once

`Tree.nodesConv` finds the types of every query with the views in place, which grows with every layer of views.
`nodesBy` carries the columns of the views and reads a view as a table with these columns (`Core.Rel.type_plan`).
The results are the same (`Stages.conv_eq_by`), and the compiled program runs this form.

The columns of a view stay right as long as no table that is made later takes the name of an earlier one. The definitions
do not presuppose this; where a name comes again, the plain form goes on, as for a query that reads the working table of a
recursion from outside, which no conversion gives.
-/

namespace Flowtract.GoogleSql.Tree

open Core (SqlType Rel Views ViewCols Closure Segment after)

/-- 意味: `Tree.nodesConv` と同じ変換。`cs` は、ビュー `vs` の列の型。 -/
def nodesBy (D : Decls) (C : Core.Decls) (vs : Views) (cs : ViewCols) : List Node → V Closure
  | [] => .ok []
  | x :: rest => do
    if (D.tables x.name).isSome then bad "pipeline" s!"two tables have the name {x.name}"
    let (cols, r) ← x.stmt.conv D
    let ts := cols.map (·.2)
    if r.type? (C.over cs) [] ≠ some ts then bad "pipeline" s!"the types of {x.name} differ with the views in place"
    if r.readsWork then nodesConv D C vs (x :: rest)
    else if !x.gated D C vs ts then bad "pipeline" s!"the condition of {x.name}, or the table before it, is not there"
    else if x.isView then do
      .ok ((x.name, .view r ts) :: (← nodesBy (D.add x.name (cols.map (·.1)) ts) C ((x.name, vs.plan r) :: vs) ((x.name, ts) :: cs) rest))
    else if (C.tables x.name).isNone then do
      .ok ((x.name, .result r ⟨ts, x.stmt.asRead, x.gate⟩) :: (← nodesBy (D.add x.name (cols.map (·.1)) ts) (leaveTable C x.name ⟨ts, x.stmt.asRead, x.gate⟩) vs cs rest))
    else do
      .ok ((x.name, .result r ⟨ts, x.stmt.asRead, x.gate⟩) :: (← nodesConv (D.add x.name (cols.map (·.1)) ts) (leaveTable C x.name ⟨ts, x.stmt.asRead, x.gate⟩) vs rest))

/-- What a plan with a type reads is declared. -/
theorem reads_declared {C : Core.Decls} {q : Rel} {ts : List SqlType} (h : q.type? C [] = some ts) (hw : Core.workName ∉ q.tables) :
    (!q.tables.all fun n => decide (n ≠ Core.workName) && (C.tables n).isSome) = false := by
  simp only [Bool.not_eq_false', List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact fun n hn => ⟨fun e => hw (e ▸ hn), Rel.type_tables q h n hn⟩

theorem within_addTable {C : Core.Decls} {n : String} (ts : List SqlType) (h : (C.tables n).isNone = true) : C.Within (addTable C n ts) :=
  Core.Decls.within_set (Option.isNone_iff_eq_none.1 h)

theorem within_leaveTable {C : Core.Decls} {n : String} (h : (C.tables n).isNone = true) : ∀ d : Core.Delivery, C.Within (leaveTable C n d)
  | ⟨ts, false, _⟩ => within_addTable ts h
  | ⟨_, true, _⟩ => ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem nodesBy_eq : ∀ (ns : List Node) {D : Decls} {C : Core.Decls} {vs : Views} {cs : ViewCols}, vs.Typed C cs →
    nodesBy D C vs cs ns = nodesConv D C vs ns
  | [], _, _, _, _, _ => rfl
  | x :: rest, D, C, vs, cs, h => by
    rw [nodesBy]
    by_cases hp : ∃ a, x.stmt.conv D = .ok a ∧ a.2.readsWork = true ∧ (D.tables x.name).isSome = false ∧ a.2.type? (C.over cs) [] = some (a.1.map (·.2))
    · obtain ⟨⟨cols, r⟩, h1, h2, h3, h4⟩ := hp
      dsimp only at h2 h4
      simp only [h1, h2, h3, h4, bind, Except.bind, Bool.false_eq_true, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [nodesConv]
    by_cases hd : (D.tables x.name).isSome = true
    · simp only [hd, ↓reduceIte]; rfl
    simp only [hd, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    cases hx : x.stmt.conv D with
    | error e => rfl
    | ok a =>
      obtain ⟨cols, r⟩ := a
      dsimp only
      rw [← Rel.type_plan h r []]
      by_cases ht : (vs.plan r).type? C [] = some (cols.map (·.2))
      · have hw : r.readsWork = false := Bool.eq_false_iff.2 fun e =>
          hp ⟨_, hx, e, Bool.eq_false_iff.2 hd, (Rel.type_plan h r []).symm.trans ht⟩
        rw [ite_eq_right (Decidable.not_not.2 ht), ite_eq_right (Decidable.not_not.2 ht), reads_declared ht (h.plan_work hw)]
        simp only [hw, Bool.false_eq_true, ↓reduceIte]
        by_cases hg : x.gated D C vs (cols.map (·.2)) = true
        case neg => simp only [hg]; rfl
        simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hv : x.isView = true
        · simp only [hv, ↓reduceIte, nodesBy_eq rest (h.cons hw ht)]
        · by_cases hn : (C.tables x.name).isNone = true
          · have hw := nodesBy_eq rest (D := D.add x.name (cols.map (·.1)) (cols.map (·.2)))
              (h.within (within_leaveTable hn ⟨cols.map (·.2), x.stmt.asRead, x.gate⟩))
            simp only [hv, hn, Bool.false_eq_true, ↓reduceIte]
            exact congrArg (fun v : V Closure => v.bind fun l => .ok ((x.name, .result r ⟨cols.map (·.2), x.stmt.asRead, x.gate⟩) :: l)) hw
          · simp only [hv, hn, Bool.false_eq_true, ↓reduceIte]
      · rw [ite_eq_left ht, ite_eq_left ht]; rfl

/-- `segmentConv` with the columns of the views. -/
def segmentBy (D : Decls) (C : Core.Decls) (vs : Views) (cs : ViewCols) (out : String) (ns : List Node) : V (Segment × List (String × SqlType)) := do
  let cl ← nodesBy D C vs cs ns
  if ns.any fun x => x.isView || x.stmt.asRead then bad "script" s!"a statement for {out} makes no table"
  let cols ← tableCols ns cl out
  .ok (segmentOf cl, cols)

/-- `scriptConv` with the columns of the views. -/
def scriptBy (D : Decls) (C : Core.Decls) (vs : Views) (cs : ViewCols) (n : String) (ns : List Node) (outs : List (String × String)) :
    V (Segment × List (String × String × List (String × SqlType))) := do
  let cl ← nodesBy D C vs cs ns
  if ns.any fun x => x.isView || x.stmt.asRead then bad "script" s!"a statement of {n} makes no table"
  let made ← outsConv ns cl outs
  .ok (segmentOf cl, made)

/-- `refreshConv` with the columns of the views. -/
def refreshBy (D : Decls) (C : Core.Decls) (vs : Views) (cs : ViewCols) (n : String) (cols : List (String × SqlType)) : Option (List Node) → V (Option Segment)
  | none => .ok none
  | some r => do
    let (seg, cols') ← segmentBy D C vs cs (after n) r
    if cols' ≠ cols then refuse (.value "the full refresh of" n "other columns than its creation" "the same columns")
    .ok (some seg)

section
variable {D : Decls} {C : Core.Decls} {vs : Views} {cs : ViewCols}

theorem segmentBy_eq (h : vs.Typed C cs) (out : String) (ns : List Node) : segmentBy D C vs cs out ns = segmentConv D C vs out ns := by
  unfold segmentBy segmentConv; rw [nodesBy_eq ns h]

theorem scriptBy_eq (h : vs.Typed C cs) (n : String) (ns : List Node) (outs : List (String × String)) :
    scriptBy D C vs cs n ns outs = scriptConv D C vs n ns outs := by
  unfold scriptBy scriptConv; rw [nodesBy_eq ns h]

theorem refreshBy_eq (h : vs.Typed C cs) (n : String) (cols : List (String × SqlType)) : ∀ r, refreshBy D C vs cs n cols r = refreshConv D C vs n cols r
  | none => rfl
  | some r => by simp only [refreshBy, refreshConv, segmentBy_eq h]

end

/-- 意味: 後のノードが読む表 `outs` の名前が、どれも新しいこと。 -/
def newTables (C : Core.Decls) (outs : List (String × List (String × SqlType))) : Bool :=
  match outs with
  | [] => true
  | o :: rest => (C.tables o.1).isNone && newTables (addTable C o.1 (o.2.map (·.2))) rest

theorem newTables_within : ∀ {outs : List (String × List (String × SqlType))} {C : Core.Decls}, newTables C outs = true → C.Within (growTables C outs)
  | [], _, _ => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | o :: rest, C, h => by
    simp only [newTables, Bool.and_eq_true] at h
    have h1 : C.Within (addTable C o.1 (o.2.map (·.2))) := Core.Decls.within_set (Option.isNone_iff_eq_none.1 h.1)
    have h2 := newTables_within h.2
    exact ⟨fun n ts e => h2.tables n ts (h1.tables n ts e), fun f c e => h2.contracts f c (h1.contracts f c e)⟩

/-- 意味: `Tree.stagesConv` と同じ変換。`cs` は、ビュー `vs` の列の型。 -/
def stagesBy (D : Decls) (C : Core.Decls) (vs : Views) (cs : ViewCols) : Stages → V (List Converted)
  | [] => .ok []
  | (n, .single v s) :: rest => do
    let cl ← nodesBy D C vs cs [⟨n, v, s, none⟩]
    match cl with
    | [(_, .view r ts)] =>
      let cols := (s.output.map (·.1)).zip ts
      if cols.map (·.2) ≠ ts ∨ cols.map (·.1) ≠ s.output.map (·.1) then bad "pipeline" s!"the columns of {n}"
      if r.type? (C.over cs) [] = some ts ∧ r.readsWork = false then
        .ok (⟨n, cols, [(n, cols)], .view r ts⟩ :: (← stagesBy (D.addCols n cols) C ((n, vs.plan r) :: vs) ((n, ts) :: cs) rest))
      else .ok (⟨n, cols, [(n, cols)], .view r ts⟩ :: (← stagesConv (D.addCols n cols) C ((n, vs.plan r) :: vs) rest))
    | [(_, .result r ⟨ts, k, g⟩)] =>
      let cols := (s.output.map (·.1)).zip ts
      if cols.map (·.2) ≠ ts ∨ cols.map (·.1) ≠ s.output.map (·.1) then bad "pipeline" s!"the columns of {n}"
      if (C.tables n).isNone then
        .ok (⟨n, cols, [(n, cols)], .result r ⟨ts, k, g⟩⟩ :: (← stagesBy (D.addCols n cols) (leaveTable C n ⟨ts, k, g⟩) vs cs rest))
      else .ok (⟨n, cols, [(n, cols)], .result r ⟨ts, k, g⟩⟩ :: (← stagesConv (D.addCols n cols) (leaveTable C n ⟨ts, k, g⟩) vs rest))
    | _ => bad "pipeline" n
  | (n, .cached s) :: rest => do
    let cl ← nodesBy D C vs cs [⟨n, true, s, none⟩]
    match cl with
    | [(_, .view r ts)] =>
      let cols := (s.output.map (·.1)).zip ts
      if cols.map (·.2) ≠ ts ∨ cols.map (·.1) ≠ s.output.map (·.1) then bad "pipeline" s!"the columns of {n}"
      if r.type? (C.over cs) [] = some ts ∧ r.readsWork = false then
        .ok (⟨n, cols, [(n, cols)], .cached r ts⟩ :: (← stagesBy (D.addCols n cols) C ((n, vs.plan r) :: vs) ((n, ts) :: cs) rest))
      else .ok (⟨n, cols, [(n, cols)], .cached r ts⟩ :: (← stagesConv (D.addCols n cols) C ((n, vs.plan r) :: vs) rest))
    | _ => bad "pipeline" n
  | (n, .script s outs) :: rest => do
    let (seg, made) ← scriptBy D C vs cs n s outs
    let l ← if newTables C (made.map (·.2)) then stagesBy (D.grow (made.map (·.2))) (growTables C (made.map (·.2))) vs cs rest
      else stagesConv (D.grow (made.map (·.2))) (growTables C (made.map (·.2))) vs rest
    .ok (⟨n, (made.lookup n).elim [] (·.2), made.map (·.2), .script seg (made.map fun o => ⟨o.1, o.2.1, o.2.2.map (·.2)⟩)⟩ :: l)
  | (n, .update c u r w) :: rest => do
    let (create, cols) ← segmentBy D C vs cs (after n) c
    let ts := cols.map (·.2)
    let (update, cols') ← if (C.tables n).isNone then segmentBy (D.addCols n cols) (addTable C n ts) vs cs (after n) u
      else segmentConv (D.addCols n cols) (addTable C n ts) vs (after n) u
    if cols' ≠ cols then refuse (.value "the update of" n "other columns than its creation" "the same columns")
    let refresh ← refreshBy D C vs cs n cols r
    let rebuild ← if (C.tables n).isNone then refreshBy (D.addCols n cols) (addTable C n ts) vs cs n cols w
      else refreshConv (D.addCols n cols) (addTable C n ts) vs n cols w
    let l ← if (C.tables (after n)).isNone then stagesBy (D.addCols (after n) cols) (addTable C (after n) ts) vs cs rest
      else stagesConv (D.addCols (after n) cols) (addTable C (after n) ts) vs rest
    .ok (⟨n, cols, [(after n, cols)], .kept ⟨ts, create, update, refresh, rebuild⟩⟩ :: l)

theorem stagesBy_eq : ∀ (es : Stages) {D : Decls} {C : Core.Decls} {vs : Views} {cs : ViewCols}, vs.Typed C cs →
    stagesBy D C vs cs es = stagesConv D C vs es
  | [], _, _, _, _, _ => rfl
  | (n, .single v s) :: rest, D, C, vs, cs, h => by
    rw [stagesBy, stagesConv]
    rw [nodesBy_eq _ h]
    cases nodesConv D C vs [⟨n, v, s, none⟩] with
    | error e => rfl
    | ok cl =>
      simp only [bind, Except.bind]
      split
      · dsimp only
        split
        · rfl
        · split
          · rename_i ht; rw [stagesBy_eq rest (h.cons ht.2 ((Rel.type_plan h _ _).trans ht.1))]
          · rfl
      · dsimp only
        split
        · rfl
        · split
          · rename_i hn; rw [stagesBy_eq rest (h.within (within_leaveTable hn _))]
          · rfl
      · rename_i h1 h2
        split <;> first | rfl | exact absurd rfl (h1 _ _ _) | exact absurd rfl (h2 _ _ _ _ _)
  | (n, .cached s) :: rest, D, C, vs, cs, h => by
    rw [stagesBy, stagesConv]
    rw [nodesBy_eq _ h]
    cases nodesConv D C vs [⟨n, true, s, none⟩] with
    | error e => rfl
    | ok cl =>
      simp only [bind, Except.bind]
      split
      · dsimp only
        split
        · rfl
        · split
          · rename_i ht; rw [stagesBy_eq rest (h.cons ht.2 ((Rel.type_plan h _ _).trans ht.1))]
          · rfl
      · rename_i h1
        split <;> first | rfl | exact absurd rfl (h1 _ _ _)
  | (n, .script s outs) :: rest, D, C, vs, cs, h => by
    rw [stagesBy, stagesConv]
    rw [scriptBy_eq h]
    cases scriptConv D C vs n s outs with
    | error e => rfl
    | ok a =>
      obtain ⟨seg, made⟩ := a
      simp only [bind, Except.bind]
      split
      · rename_i hn; rw [stagesBy_eq rest (h.within (newTables_within hn))]
      · rfl
  | (n, .update c u r w) :: rest, D, C, vs, cs, h => by
    rw [stagesBy, stagesConv]
    rw [segmentBy_eq h]
    cases segmentConv D C vs (after n) c with
    | error e => rfl
    | ok a =>
      obtain ⟨create, cols⟩ := a
      simp only [bind, Except.bind, refreshBy_eq h]
      by_cases hn : (C.tables n).isNone = true <;> by_cases hm : (C.tables (after n)).isNone = true
      · simp only [hn, hm, ↓reduceIte, segmentBy_eq (h.within (within_addTable (cols.map (·.2)) hn)), refreshBy_eq (h.within (within_addTable (cols.map (·.2)) hn)),
          stagesBy_eq rest (h.within (within_addTable (cols.map (·.2)) hm))]
      · simp only [hn, hm, Bool.false_eq_true, ↓reduceIte, segmentBy_eq (h.within (within_addTable (cols.map (·.2)) hn)), refreshBy_eq (h.within (within_addTable (cols.map (·.2)) hn))]
      · simp only [hn, hm, Bool.false_eq_true, ↓reduceIte, stagesBy_eq rest (h.within (within_addTable (cols.map (·.2)) hm))]
      · simp only [hn, hm, Bool.false_eq_true, ↓reduceIte]

/-- `Stages.conv` as the compiled program runs it. -/
def Stages.convBy (D : Decls) (es : Stages) (target : String) : V (List Converted) := do
  es.fits D target
  stagesBy D D.core [] [] es

/-- 題名: ビューの列の型を 1 回だけ求める変換の結果は、定義どおりの変換の結果と同じである

**The conversion that finds the types of a view once gives the result of the definition**, whether it succeeds or refuses. -/
@[csimp] theorem Stages.conv_eq_by : @Stages.conv = @Stages.convBy := by
  funext D es target
  unfold Stages.conv Stages.convBy
  rw [stagesBy_eq es .nil]

end Flowtract.GoogleSql.Tree

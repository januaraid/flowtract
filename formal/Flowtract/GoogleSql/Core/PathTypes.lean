import Flowtract.GoogleSql.Core.Paths
import Flowtract.GoogleSql.Core.ViewTypes

/-!
# Flowtract.GoogleSql.Core.PathTypes — checking the types of a pipeline, with the types of views found once

`Stages.typed` finds the types of every query with the views in place. `Stages.typedBy` reads a view as a table with its
columns (`Rel.type_plan`) and gives the same answer; the instance at the end decides `Stages.WellTyped` with it. Where a
table takes the name of an earlier one, or a view reads the working table of a recursion from outside, the plain form goes on, as in `Tree.nodesBy`.
-/

namespace Flowtract.GoogleSql.Core

variable {D : Decls} {vs : Views} {cs : ViewCols}

namespace Closure

/-- 意味: `Closure.typed` と同じ判定。`cs` は、ビュー `vs` の列の型。 -/
def typedBy (D : Decls) (vs : Views) (cs : ViewCols) : Closure → Bool
  | [] => true
  | (n, .view q cols) :: rest => decide (q.type? (D.over cs) [] = some cols) &&
      if q.readsWork then typed D ((n, vs.plan q) :: vs) rest else typedBy D ((n, vs.plan q) :: vs) ((n, cols) :: cs) rest
  | (n, .result q cols) :: rest => decide (q.type? (D.over cs) [] = some cols.types) && cols.typed D &&
      if (D.tables n).isNone then typedBy (D.left n cols) vs cs rest else typed (D.left n cols) vs rest

theorem typedBy_eq : ∀ (nodes : Closure) {D : Decls} {vs : Views} {cs : ViewCols}, vs.Typed D cs → typedBy D vs cs nodes = typed D vs nodes
  | [], _, _, _, _ => rfl
  | (n, .view q cols) :: rest, D, vs, cs, h => by
    rw [typedBy, typed]
    rw [Rel.type_plan h]
    by_cases ht : q.type? (D.over cs) [] = some cols
    · split
      · rfl
      · rename_i hw; rw [typedBy_eq rest (h.cons (Bool.eq_false_iff.2 hw) ((Rel.type_plan h q []).trans ht))]
    · simp only [ht, decide_false, Bool.false_and]
  | (n, .result q cols) :: rest, D, vs, cs, h => by
    rw [typedBy, typed]
    rw [Rel.type_plan h]
    split
    · rename_i hn; rw [typedBy_eq rest (h.within (Decls.within_left (Option.isNone_iff_eq_none.1 hn)))]
    · rfl

end Closure

/-- `Segment.ok` with the columns of the views. -/
def Segment.okBy (D : Decls) (vs : Views) (cs : ViewCols) (outs : List (String × List SqlType)) (s : Segment) : Bool :=
  Closure.typedBy D vs cs s.closure && decide (s.map (·.1)).Nodup && outs.all fun o => decide (o ∈ s.map fun x => (x.1, x.2.cols))

theorem Segment.okBy_eq (h : vs.Typed D cs) (outs : List (String × List SqlType)) (s : Segment) : s.okBy D vs cs outs = s.ok D vs outs := by
  unfold Segment.okBy Segment.ok; rw [Closure.typedBy_eq _ h]

/-- 意味: 加える表の名前が、どれも新しいこと。 -/
def Decls.fresh (D : Decls) : List (String × List SqlType) → Bool
  | [] => true
  | o :: rest => (D.tables o.1).isNone && (D.set o.1 o.2).fresh rest

theorem Decls.fresh_within : ∀ {outs : List (String × List SqlType)} {D : Decls}, D.fresh outs = true → D.Within (D.sets outs)
  | [], _, _ => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | o :: rest, D, h => by
    simp only [Decls.fresh, Bool.and_eq_true] at h
    have h1 : D.Within (D.set o.1 o.2) := Decls.within_set (Option.isNone_iff_eq_none.1 h.1)
    have h2 := Decls.fresh_within h.2
    exact ⟨fun n ts e => h2.tables n ts (h1.tables n ts e), fun f c e => h2.contracts f c (h1.contracts f c e)⟩

namespace Stages

/-- 意味: `Stages.typed` と同じ判定。`cs` は、ビュー `vs` の列の型。 -/
def typedBy (D : Decls) (vs : Views) (cs : ViewCols) : Stages → Bool
  | [] => true
  | (n, .view q cols) :: rest => decide (q.type? (D.over cs) [] = some cols) &&
      if q.readsWork then typed D ((n, vs.plan q) :: vs) rest else typedBy D ((n, vs.plan q) :: vs) ((n, cols) :: cs) rest
  | (n, .result q cols) :: rest => decide (q.type? (D.over cs) [] = some cols.types) && cols.typed D &&
      if (D.tables n).isNone then typedBy (D.left n cols) vs cs rest else typed (D.left n cols) vs rest
  | (n, .cached q cols) :: rest => decide (q.type? (D.over cs) [] = some cols) &&
      if q.readsWork then typed D ((n, vs.plan q) :: vs) rest else typedBy D ((n, vs.plan q) :: vs) ((n, cols) :: cs) rest
  | (_, .script s outs) :: rest => s.okBy D vs cs (outs.map Output.told) &&
      if D.fresh (outs.map Output.told) then typedBy (D.sets (outs.map Output.told)) vs cs rest else typed (D.sets (outs.map Output.told)) vs rest
  | (n, .kept u) :: rest =>
    u.create.okBy D vs cs [(after n, u.cols)] &&
      (if (D.tables n).isNone then u.update.okBy (D.set n u.cols) vs cs [(after n, u.cols)] && u.rebuild.all fun s => s.okBy (D.set n u.cols) vs cs [(after n, u.cols)]
        else u.update.ok (D.set n u.cols) vs [(after n, u.cols)] && u.rebuild.all fun s => s.ok (D.set n u.cols) vs [(after n, u.cols)]) &&
      (u.refresh.all fun s => s.okBy D vs cs [(after n, u.cols)]) &&
      if (D.tables (after n)).isNone then typedBy (D.set (after n) u.cols) vs cs rest else typed (D.set (after n) u.cols) vs rest

/-- 題名: ビューの列の型を 1 回だけ求める判定は、ビューをその場所に置いた判定と同じである

**The check that finds the types of a view once gives the answer of the definition.** -/
theorem typedBy_eq : ∀ (es : Stages) {D : Decls} {vs : Views} {cs : ViewCols}, vs.Typed D cs → typedBy D vs cs es = typed D vs es
  | [], _, _, _, _ => rfl
  | (n, .view q cols) :: rest, D, vs, cs, h | (n, .cached q cols) :: rest, D, vs, cs, h => by
    rw [typedBy, typed]
    rw [Rel.type_plan h]
    by_cases ht : q.type? (D.over cs) [] = some cols
    · split
      · rfl
      · rename_i hw; rw [typedBy_eq rest (h.cons (Bool.eq_false_iff.2 hw) ((Rel.type_plan h q []).trans ht))]
    · simp only [ht, decide_false, Bool.false_and]
  | (n, .result q cols) :: rest, D, vs, cs, h => by
    rw [typedBy, typed]
    rw [Rel.type_plan h]
    split
    · rename_i hn; rw [typedBy_eq rest (h.within (Decls.within_left (Option.isNone_iff_eq_none.1 hn)))]
    · rfl
  | (n, .script s outs) :: rest, D, vs, cs, h => by
    rw [typedBy, typed]
    rw [Segment.okBy_eq h]
    split
    · rename_i hn; rw [typedBy_eq rest (h.within (Decls.fresh_within hn))]
    · rfl
  | (n, .kept u) :: rest, D, vs, cs, h => by
    rw [typedBy, typed]
    have h1 : (if (D.tables n).isNone then u.update.okBy (D.set n u.cols) vs cs [(after n, u.cols)] && u.rebuild.all fun s => s.okBy (D.set n u.cols) vs cs [(after n, u.cols)]
        else u.update.ok (D.set n u.cols) vs [(after n, u.cols)] && u.rebuild.all fun s => s.ok (D.set n u.cols) vs [(after n, u.cols)]) =
        (u.update.ok (D.set n u.cols) vs [(after n, u.cols)] && u.rebuild.all fun s => s.ok (D.set n u.cols) vs [(after n, u.cols)]) := by
      split
      · rename_i hn
        have e := fun s : Segment => Segment.okBy_eq (D := D.set n u.cols) (h.within (Decls.within_set (Option.isNone_iff_eq_none.1 hn))) [(after n, u.cols)] s
        rw [e, show (fun s : Segment => s.okBy (D.set n u.cols) vs cs [(after n, u.cols)]) = _ from funext e]
      · rfl
    have h2 : (if (D.tables (after n)).isNone then typedBy (D.set (after n) u.cols) vs cs rest else typed (D.set (after n) u.cols) vs rest) =
        typed (D.set (after n) u.cols) vs rest := by
      split
      · rename_i hn; exact typedBy_eq rest (h.within (Decls.within_set (Option.isNone_iff_eq_none.1 hn)))
      · rfl
    rw [h1, h2, Segment.okBy_eq h, show (fun s : Segment => s.okBy D vs cs [(after n, u.cols)]) = fun s => s.ok D vs [(after n, u.cols)] from
      funext (Segment.okBy_eq h _)]

/-- 意味: `Stages.typed` と同じ判定。前にビューが無ければ、どのビューの列の型も 1 回だけ求める。 -/
def typedOnce (D : Decls) : Views → Stages → Bool
  | [], es => typedBy D [] [] es
  | vs, es => typed D vs es

/-- 題名: 実行するときの、どの問い合わせにも型が付くかの判定は、どのビューの列の型も 1 回だけ求めるものである

The report asks for the types of the closure several times. With the views in place, a view that reads the one below twice doubles the
work at every level. -/
@[csimp] theorem typed_run : @typed = @typedOnce := by
  funext D vs es
  cases vs with
  | nil => exact (typedBy_eq es .nil).symm
  | cons => rfl

instance {D : Decls} {es : Stages} : Decidable (WellTyped D es) :=
  have := @List.nodupDecidable _ nameEq es.names
  decidable_of_iff (es.names.Nodup ∧ (∀ n ∈ es.names, D.tables n = none) ∧ typedBy D [] [] es = true ∧
    ∀ x ∈ es, x.2.written.all SqlType.exists = true)
    (typedBy_eq es (D := D) .nil ▸ ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩)

end Stages

end Flowtract.GoogleSql.Core

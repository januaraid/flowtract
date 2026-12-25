import Flowtract.GoogleSql.Core.Within

/-!
# Flowtract.GoogleSql.Core.ViewTypes — the types of a plan with views in it, without the views in place

A view is put in the place where it is read (`Views.plan`). With views over views the plan of a reader grows with every
layer, up to a doubling per layer, and so did the time to find its types. The types of a plan with the views in place are
the types of the query itself where every view is read as a table with the columns of the view (`Rel.type_plan`). This is
what is computed; the definitions stay as they are.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: ビューの列の型。新しいものが先。 -/
abbrev ViewCols := List (String × List SqlType)

/-- 意味: ビューを、その列を持つテーブルとして読む宣言。 -/
def Decls.over (D : Decls) (cs : ViewCols) : Decls := { D with tables := fun n => (cs.lookup n).or (D.tables n) }

/-- 意味: `cs` が、ビュー `vs` の列の型であること。 -/
structure Views.Typed (D : Decls) (vs : Views) (cs : ViewCols) : Prop where
  typed : ∀ n p, vs.lookup n = some p → ∃ c, cs.lookup n = some c ∧ p.type? D [] = some c
  only : ∀ n, vs.lookup n = none → cs.lookup n = none

mutual
/-- An expression that has a type without an outer row has it inside every query. -/
theorem Expr.type_outer {ts : List SqlType} (os : List SqlType) : ∀ {e : Expr} {t : SqlType}, e.type? [] ts = some t → e.type? os ts = some t
  | .col _, _, h => h
  | .outer _, _, h => by simp [Expr.type?] at h
  | .lit _ _, _, h => h
  | .call _ as, _, h | .safe _ as, _, h => by
    simp only [Expr.type?] at h ⊢
    obtain ⟨us, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [Expr.types_outer os h1]; exact h2
  | .conn _ as, _, h => by
    simp only [Expr.type?] at h ⊢
    split at h
    · rename_i us h1; rw [Expr.types_outer os h1]; exact h
    · cases h
  | .ite c a b, _, h => by
    simp only [Expr.type?] at h ⊢
    split at h
    · rename_i t u h1 h2 h3; rw [Expr.type_outer os h1, Expr.type_outer os h2, Expr.type_outer os h3]; exact h
    · cases h
  | .ifNull a b, _, h => by
    simp only [Expr.type?] at h ⊢
    split at h
    · rename_i t u h1 h2; rw [Expr.type_outer os h1, Expr.type_outer os h2]; exact h
    · cases h
theorem Expr.types_outer {ts : List SqlType} (os : List SqlType) : ∀ {es : List Expr} {us : List SqlType},
    Expr.types? [] ts es = some us → Expr.types? os ts es = some us
  | [], _, h => h
  | e :: es, _, h => by
    simp only [Expr.types?] at h ⊢
    split at h
    · rename_i t us h1 h2; rw [Expr.type_outer os h1, Expr.types_outer os h2]; exact h
    · cases h
end

theorem aggTypes_outer {D : Decls} {ts : List SqlType} (os : List SqlType) : ∀ {as : List AggCall} {us : List SqlType},
    aggTypes? D [] ts as = some us → aggTypes? D os ts as = some us
  | [], _, h => h
  | a :: as, _, h => by
    simp only [aggTypes?] at h ⊢
    split at h
    · rename_i t us h1 h2
      obtain ⟨x, hx, h1⟩ := Option.bind_eq_some_iff.1 h1
      rw [Expr.types_outer os hx, Option.bind_some, h1, aggTypes_outer os h2]; exact h
    · cases h

/-- 題名: 外側の行を読まない問い合わせの列の型は、どの問い合わせの中に置いても同じである

A query that has a type by itself has the same type inside every query. -/
theorem Rel.type_outer {D : Decls} (os : List SqlType) : ∀ {q : Rel} {ts : List SqlType}, q.type? D [] = some ts → q.type? D os = some ts
  | .scan _, _, h => h
  | .values .., _, h => h
  | .filter p q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq
      rw [Rel.type_outer os hq]
      dsimp only
      split at h
      · rename_i hp; rw [Expr.type_outer os hp, ite_eq_left rfl]; exact h
      · cases h
    · cases h
  | .project p q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq; rw [Rel.type_outer os hq]; exact Expr.types_outer os h
    · cases h
  | .unnest p _ q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq
      rw [Rel.type_outer os hq]
      dsimp only
      split at h
      · rename_i t hp; rw [Expr.type_outer os hp]; exact h
      · cases h
    · cases h
  | .distinct q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq; rw [Rel.type_outer os hq]; exact h
    · cases h
  | .limit p _ q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq
      rw [Rel.type_outer os hq]
      dsimp only
      split at h
      · rename_i t hp; rw [Expr.types_outer os hp]; exact h
      · cases h
    · cases h
  | .join k wl wr on l r, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i a b h1 h2
      rw [Rel.type_outer os h1, Rel.type_outer os h2]
      dsimp only
      split at h
      · rename_i hc; rw [ite_eq_left ⟨hc.1, hc.2.1, Expr.type_outer os hc.2.2⟩]; exact h
      · cases h
    · cases h
  | .union l r, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i a b h1 h2; rw [Rel.type_outer os h1, Rel.type_outer os h2]; exact h
    · cases h
  | .agg keys aggs q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq
      rw [Rel.type_outer os hq]
      dsimp only
      split at h
      · rename_i a b h1 h2; rw [Expr.types_outer os h1, aggTypes_outer os h2]; exact h
      · cases h
    · cases h
  | .window part order f args q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq
      rw [Rel.type_outer os hq]
      dsimp only
      split at h
      · rename_i a b t h1 h2 h3
        obtain ⟨x, hx, h3⟩ := Option.bind_eq_some_iff.1 h3
        rw [Expr.types_outer os h1, Expr.types_outer os h2, Expr.types_outer os hx, Option.bind_some, h3]; exact h
      · cases h
    · cases h
  | .apply k n sub q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq; rw [Rel.type_outer os hq]; exact h
    · cases h
  | .call f _ args q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us c hq hc
      rw [Rel.type_outer os hq, hc]
      dsimp only
      split at h
      · rename_i hv
        rw [ite_eq_left hv]
        split at h
        · split at h
          · rename_i ha; rw [ite_eq_left (Expr.types_outer os ha)]; exact h
          · cases h
        · cases h
      · cases h
    · cases h
  | .rowwise f _ _ _ q, ts, h | .table f _ q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us c hq hc; rw [Rel.type_outer os hq, hc]; exact h
    · cases h

section
variable {D : Decls} {vs : Views} {cs : ViewCols}

theorem AggFn.type_over (cs : ViewCols) (ts : List SqlType) : ∀ f : AggFn, f.type? (D.over cs) ts = f.type? D ts
  | .of m a => by
    have := AggFn.type_over cs (ts.take m.args) a
    simp only [AggFn.type?, this]
  | .ext .. | .countStar | .count | .countDistinct | .sum | .min | .max | .anyValue | .arrayAgg
  | .arrayAggBy .. | .stringAgg .. | .lib _ => rfl

theorem WinFn.type_over (cs : ViewCols) (ts : List SqlType) (f : WinFn) : f.type? (D.over cs) ts = f.type? D ts := by
  cases f <;> simp only [WinFn.type?, AggFn.type_over] <;> rfl

theorem aggTypes_over (cs : ViewCols) (os ts : List SqlType) : ∀ as : List AggCall, aggTypes? (D.over cs) os ts as = aggTypes? D os ts as
  | [] => rfl
  | a :: as => by
    simp only [aggTypes?, aggTypes_over cs os ts as, show a.fn.type? (D.over cs) = a.fn.type? D from funext (AggFn.type_over cs · _)]

/-- 題名: ビューをその場所に置いた計画の列の型は、ビューをその列を持つテーブルとして読んだ型と同じである

**The types of a plan with the views in place are found without putting them there.** -/
theorem Rel.type_plan (h : vs.Typed D cs) : ∀ (q : Rel) (os : List SqlType), (vs.plan q).type? D os = q.type? (D.over cs) os
  | .scan n, os => by
    show ((vs.lookup n).getD (.scan n)).type? D os = (cs.lookup n).or (D.tables n)
    cases hv : vs.lookup n with
    | none => rw [h.only n hv]; rfl
    | some p =>
      obtain ⟨c, h1, h2⟩ := h.typed n p hv
      rw [h1]; exact Rel.type_outer os h2
  | .values .., _ => rfl
  | .filter _ q, os | .project _ q, os | .unnest _ _ q, os | .distinct q, os | .limit _ _ q, os => by
    have := Rel.type_plan h q os
    simp only [Views.plan] at this
    simp only [Views.plan, Rel.inline, Rel.type?, this]
  | .join _ _ _ _ l r, os | .union l r, os => by
    have h1 := Rel.type_plan h l os
    have h2 := Rel.type_plan h r os
    simp only [Views.plan] at h1 h2
    simp only [Views.plan, Rel.inline, Rel.type?, h1, h2]
  | .agg _ _ q, os => by
    have := Rel.type_plan h q os
    simp only [Views.plan] at this
    simp only [Views.plan, Rel.inline, Rel.type?, this, aggTypes_over]
  | .window _ _ f _ q, os => by
    have := Rel.type_plan h q os
    simp only [Views.plan] at this
    simp only [Views.plan, Rel.inline, Rel.type?, this, show f.type? (D.over cs) = f.type? D from funext (WinFn.type_over cs · f)]
  | .apply _ _ sub q, os => by
    have h1 := Rel.type_plan h q os
    have h2 := fun os => Rel.type_plan h sub os
    simp only [Views.plan] at h1 h2
    simp only [Views.plan, Rel.inline, Rel.type?, h1, h2]
  | .call f _ _ q, os | .rowwise f _ _ _ q, os | .table f _ q, os => by
    have := Rel.type_plan h q os
    simp only [Views.plan] at this
    simp only [Views.plan, Rel.inline, Rel.type?, this, show (D.over cs).contract? f = D.contract? f from rfl]

theorem Views.Typed.nil : Views.Typed D [] [] := ⟨nofun, fun _ _ => rfl⟩

theorem Views.Typed.cons {n : String} {q : Rel} {cols : List SqlType} (h : vs.Typed D cs) (hq : (vs.plan q).type? D [] = some cols) :
    Views.Typed D ((n, vs.plan q) :: vs) ((n, cols) :: cs) where
  typed m p hm := by
    rw [List.lookup_cons] at hm ⊢
    split at hm
    · cases hm; exact ⟨cols, rfl, hq⟩
    · exact h.typed m p hm
  only m hm := by
    rw [List.lookup_cons] at hm ⊢
    split at hm
    · cases hm
    · exact h.only m hm

theorem Views.Typed.within {D' : Decls} (h : vs.Typed D cs) (hw : D.Within D') : vs.Typed D' cs :=
  ⟨fun n p hp => let ⟨c, h1, h2⟩ := h.typed n p hp; ⟨c, h1, Rel.type_within hw h2⟩, h.only⟩

/-- One more table, of a new name. -/
theorem Decls.within_set {n : String} {cols : List SqlType} (h : D.tables n = none) : D.Within (D.set n cols) where
  tables m ts hm := by
    have : m ≠ n := fun e => by rw [e, h] at hm; cases hm
    simpa [Decls.set, this] using hm
  contracts _ _ h := h

end

end Flowtract.GoogleSql.Core

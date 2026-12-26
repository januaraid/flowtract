import Flowtract.GoogleSql.Core.Established

/-!
# Flowtract.GoogleSql.Core.Within — the types of a plan when more is declared

A plan that has a type with the declarations `D` has the same type with every `D'` that says the same of what `D` declares.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: `D'` は、`D` が述べるテーブルの列と契約を、同じ内容で述べている。ほかのものを述べていてもよい。 -/
structure Decls.Within (D D' : Decls) : Prop where
  tables : ∀ n ts, D.tables n = some ts → D'.tables n = some ts
  contracts : ∀ f c, D.contract? f = some c → D'.contract? f = some c

variable {D D' : Decls}

theorem AggFn.type_within (h : D.Within D') {ts : List SqlType} {t : SqlType} : ∀ {f : AggFn}, f.type? D ts = some t → f.type? D' ts = some t
  | .ext f consts, ht => by
    simp only [AggFn.type?] at ht ⊢
    split at ht
    · rename_i c hc; rw [h.contracts f c hc]; exact ht
    · cases ht
  | .of m a, ht => by
    simp only [AggFn.type?] at ht ⊢
    split at ht
    · rename_i hm; rw [ite_eq_left hm]; exact AggFn.type_within h ht
    · cases ht
  | .countStar, ht | .count, ht | .countDistinct, ht | .sum, ht | .min, ht | .max, ht | .anyValue, ht | .arrayAgg, ht
  | .arrayAggBy .., ht | .stringAgg .., ht | .lib _, ht => ht

theorem WinFn.type_within (h : D.Within D') {ts : List SqlType} {t : SqlType} : ∀ {f : WinFn}, f.type? D ts = some t → f.type? D' ts = some t
  | .ext f consts, ht => by
    simp only [WinFn.type?] at ht ⊢
    split at ht
    · rename_i c hc; rw [h.contracts f c hc]; exact ht
    · cases ht
  | .whole a, ht => AggFn.type_within h (f := a) ht
  | .frame a .., ht => by
    simp only [WinFn.type?] at ht ⊢
    split at ht
    · rename_i hc; rw [ite_eq_left hc]; exact AggFn.type_within h (f := a) ht
    · cases ht
  | .rowNumber, ht | .lag, ht | .lead, ht | .sumRows, ht | .pos .., ht => ht

theorem aggTypes_within (h : D.Within D') {os ts : List SqlType} : ∀ {as : List AggCall} {us : List SqlType},
    aggTypes? D os ts as = some us → aggTypes? D' os ts as = some us
  | [], _, ht => ht
  | a :: as, us, ht => by
    simp only [aggTypes?] at ht ⊢
    split at ht
    · rename_i t us' h1 h2
      obtain ⟨x, hx, h1⟩ := Option.bind_eq_some_iff.1 h1
      rw [hx, Option.bind_some, AggFn.type_within h h1, aggTypes_within h h2]
      exact ht
    · cases ht

theorem Decls.Within.set {D D' : Decls} (h : D.Within D') (n : String) (cols : List SqlType) : (D.set n cols).Within (D'.set n cols) where
  tables m ts e := by
    simp only [Decls.set] at e ⊢
    split at e
    · rename_i hm; simpa [hm] using e
    · rename_i hm; simpa [hm] using h.tables m ts e
  contracts := h.contracts

theorem Decls.Within.left {D D' : Decls} (h : D.Within D') (n : String) (d : Delivery) : (D.left n d).Within (D'.left n d) where
  tables m ts e := by
    simp only [Decls.left_tables] at e ⊢
    split at e
    · rename_i hm; simpa [hm] using e
    · rename_i hm; simpa [hm] using h.tables m ts e
  contracts f c e := by
    unfold Decls.contract? at e ⊢; rw [Decls.left_contracts] at e ⊢; exact h.contracts f c e

/-- 題名: 計画に付いた型は、宣言を増やしても変わらない -/
theorem Rel.type_within {D D' : Decls} (h : D.Within D') : ∀ {q : Rel} {os ts : List SqlType}, q.type? D os = some ts → q.type? D' os = some ts
  | .scan n, _, _, ht => h.tables n _ ht
  | .values .., _, _, ht => ht
  | .filter p q, os, ts, ht | .project p q, os, ts, ht | .unnest p _ q, os, ts, ht | .distinct q, os, ts, ht | .limit p _ q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us hq; rw [Rel.type_within h hq]; exact ht
    · cases ht
  | .join k wl wr on l r, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i a b h1 h2; rw [Rel.type_within h h1, Rel.type_within h h2]; exact ht
    · cases ht
  | .union l r, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i a b h1 h2; rw [Rel.type_within h h1, Rel.type_within h h2]; exact ht
    · cases ht
  | .agg keys aggs q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us hq
      rw [Rel.type_within h hq]
      dsimp only
      split at ht
      · rename_i a b h1 h2; rw [h1, aggTypes_within h h2]; exact ht
      · cases ht
    · cases ht
  | .window part order f args q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us hq
      rw [Rel.type_within h hq]
      dsimp only
      split at ht
      · rename_i a b t h1 h2 h3
        obtain ⟨x, hx, h3⟩ := Option.bind_eq_some_iff.1 h3
        rw [h1, h2, hx, Option.bind_some, WinFn.type_within h h3]; exact ht
      · cases ht
    · cases ht
  | .apply k n sub q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us hq
      rw [Rel.type_within h hq]
      dsimp only
      split at ht
      · rename_i hn
        rw [ite_eq_left hn]
        cases hs : sub.type? D us with
        | none => rw [hs] at ht; cases k <;> cases ht
        | some x => rw [hs] at ht; rw [Rel.type_within h hs]; exact ht
      · cases ht
    · cases ht
  | .call f _ _ q, os, ts, ht | .rowwise f _ _ _ q, os, ts, ht | .table f _ q, os, ts, ht => by
    simp only [Rel.type?] at ht ⊢
    split at ht
    · rename_i us c hq hc; rw [Rel.type_within h hq, h.contracts f c hc]; exact ht
    · cases ht
  | .recur d b st, os, ts, ht => by
    obtain ⟨hb, hs, hd⟩ := Rel.type?_recur ht
    simp only [Rel.type?, Rel.type_within h hb]
    exact ite_eq_left ⟨Rel.type_within (h.set workName ts) hs, hd⟩

theorem Delivery.typed_within {D D' : Decls} (h : D.Within D') {d : Delivery} (ht : d.typed D = true) : d.typed D' = true :=
  Delivery.typed_iff.2 fun g hg =>
    let ⟨h1, h2⟩ := Delivery.typed_iff.1 ht g hg
    ⟨h.tables _ _ h1, fun b hb => h.tables _ _ (h2 b hb)⟩

theorem Closure.typed_within : ∀ (nodes : Closure) {D D' : Decls} {vs : Views}, D.Within D' → Closure.typed D vs nodes = true →
    Closure.typed D' vs nodes = true
  | [], _, _, _, _, _ => rfl
  | (n, .view q cols) :: rest, _, _, _, h, e => by
    simp only [Closure.typed, Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    exact ⟨Rel.type_within h e.1, typed_within rest h e.2⟩
  | (n, .result q cols) :: rest, _, _, _, h, e => by
    simp only [Closure.typed, Bool.and_eq_true, decide_eq_true_eq] at e ⊢
    exact ⟨⟨Rel.type_within h e.1.1, Delivery.typed_within h e.1.2⟩, typed_within rest (h.left n cols) e.2⟩

end Flowtract.GoogleSql.Core

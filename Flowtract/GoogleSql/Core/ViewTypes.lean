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

/-- 意味: 問い合わせが、再帰の作業テーブルを、再帰の外で読むか。変換が作る問い合わせは読まない。 -/
def Rel.readsWork (q : Rel) : Bool := q.tables.any fun n => @decide (n = workName) (nameEq n workName)

theorem Rel.readsWork_false {q : Rel} : q.readsWork = false ↔ workName ∉ q.tables := by
  simp only [Rel.readsWork, List.any_eq_false, decide_eq_true_eq]
  exact ⟨fun h hm => h _ hm rfl, fun h n hn e => h (e ▸ hn)⟩

/-- 意味: `cs` が、ビュー `vs` の列の型であること。どのビューも、再帰の作業テーブルを再帰の外で読まない。 -/
structure Views.Typed (D : Decls) (vs : Views) (cs : ViewCols) : Prop where
  typed : ∀ n p, vs.lookup n = some p → ∃ c, cs.lookup n = some c ∧ p.type? D [] = some c ∧ workName ∉ p.tables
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
theorem Rel.type_outer (os : List SqlType) : ∀ {D : Decls} {q : Rel} {ts : List SqlType}, q.type? D [] = some ts → q.type? D os = some ts
  | _, .scan _, _, h => h
  | _, .values .., _, h => h
  | _, .filter p q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq
      rw [Rel.type_outer os hq]
      dsimp only
      split at h
      · rename_i hp; rw [Expr.type_outer os hp, ite_eq_left rfl]; exact h
      · cases h
    · cases h
  | _, .project p q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq; rw [Rel.type_outer os hq]; exact Expr.types_outer os h
    · cases h
  | _, .unnest p _ q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq
      rw [Rel.type_outer os hq]
      dsimp only
      split at h
      · rename_i t hp; rw [Expr.type_outer os hp]; exact h
      · cases h
    · cases h
  | _, .distinct q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq; rw [Rel.type_outer os hq]; exact h
    · cases h
  | _, .limit p _ q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq
      rw [Rel.type_outer os hq]
      dsimp only
      split at h
      · rename_i t hp; rw [Expr.types_outer os hp]; exact h
      · cases h
    · cases h
  | _, .join k wl wr on l r, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i a b h1 h2
      rw [Rel.type_outer os h1, Rel.type_outer os h2]
      dsimp only
      split at h
      · rename_i hc; rw [ite_eq_left ⟨hc.1, hc.2.1, Expr.type_outer os hc.2.2⟩]; exact h
      · cases h
    · cases h
  | _, .union l r, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i a b h1 h2; rw [Rel.type_outer os h1, Rel.type_outer os h2]; exact h
    · cases h
  | _, .agg keys aggs q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq
      rw [Rel.type_outer os hq]
      dsimp only
      split at h
      · rename_i a b h1 h2; rw [Expr.types_outer os h1, aggTypes_outer os h2]; exact h
      · cases h
    · cases h
  | _, .window part order f args q, ts, h => by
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
  | _, .apply k n sub q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us hq; rw [Rel.type_outer os hq]; exact h
    · cases h
  | _, .call f _ args q, ts, h => by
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
  | _, .rowwise f _ _ _ q, ts, h | _, .table f _ q, ts, h => by
    simp only [Rel.type?] at h ⊢
    split at h
    · rename_i us c hq hc; rw [Rel.type_outer os hq, hc]; exact h
    · cases h
  | D, .recur d b st, ts, h => by
    obtain ⟨hb, hs, hd⟩ := Rel.type?_recur h
    simp only [Rel.type?, Rel.type_outer os hb]
    exact ite_eq_left ⟨Rel.type_outer os hs, hd⟩

section
variable {D : Decls} {vs : Views} {cs : ViewCols}

theorem AggFn.type_over (T : String → Option (List SqlType)) (ts : List SqlType) : ∀ f : AggFn, f.type? { D with tables := T } ts = f.type? D ts
  | .of m a => by
    have := AggFn.type_over T (ts.take m.args) a
    simp only [AggFn.type?, this]
  | .ext .. | .countStar | .count | .countDistinct | .sum | .min | .max | .anyValue | .arrayAgg
  | .arrayAggBy .. | .stringAgg .. | .lib _ => rfl

theorem WinFn.type_over (T : String → Option (List SqlType)) (ts : List SqlType) (f : WinFn) : f.type? { D with tables := T } ts = f.type? D ts := by
  cases f <;> simp only [WinFn.type?, AggFn.type_over] <;> rfl

theorem aggTypes_over (T : String → Option (List SqlType)) (os ts : List SqlType) :
    ∀ as : List AggCall, aggTypes? { D with tables := T } os ts as = aggTypes? D os ts as
  | [] => rfl
  | a :: as => by
    simp only [aggTypes?, aggTypes_over T os ts as, show a.fn.type? { D with tables := T } = a.fn.type? D from funext (AggFn.type_over T · _)]

/-- **The types of a plan depend on the tables it reads only.** -/
theorem Rel.type_reads (q : Rel) : ∀ {D : Decls} {T : String → Option (List SqlType)} (os : List SqlType), (∀ n ∈ q.tables, T n = D.tables n) →
    q.type? { D with tables := T } os = q.type? D os := by
  induction q with
  | scan n => exact fun _ h => h n (List.mem_singleton.2 rfl)
  | values ts rows => exact fun _ _ => rfl
  | join k wl wr on l r ihl ihr | union l r ihl ihr =>
    intro D T os h
    simp only [Rel.type?, ihl _ fun n hn => h n (List.mem_append_left _ hn), ihr _ fun n hn => h n (List.mem_append_right _ hn)]
  | apply k n sub q ihs ih =>
    intro D T os h
    simp only [Rel.type?, ihs _ fun n hn => h n (List.mem_append_left _ hn), ih _ fun n hn => h n (List.mem_append_right _ hn)]
  | agg keys aggs q ih => intro D T os h; simp only [Rel.type?, ih _ h, aggTypes_over]
  | window part order f args q ih =>
    intro D T os h
    simp only [Rel.type?, ih _ h, show f.type? { D with tables := T } = f.type? D from funext (WinFn.type_over T · f)]
  | call f consts args q ih | rowwise f consts is n q ih | table f consts q ih =>
    intro D T os h
    simp only [Rel.type?, ih _ h, show Decls.contract? { D with tables := T } f = D.contract? f from rfl]
  | recur d b st ihb ihs =>
    intro D T os h
    simp only [Rel.type?, ihb _ fun n hn => h n (List.mem_append_left _ hn)]
    cases b.type? D os with
    | none => rfl
    | some ts =>
      have : st.type? (Decls.set { D with tables := T } workName ts) os = st.type? (D.set workName ts) os :=
        ihs (D := D.set workName ts) (T := (Decls.set { D with tables := T } workName ts).tables) os fun n hn => by
          by_cases he : n = workName
          · simp only [Decls.set, he, ↓reduceIte]
          · simpa only [Decls.set, he, ↓reduceIte] using h n (List.mem_append_right _ (List.mem_filter.2 ⟨hn, by simpa using he⟩))
      simp only [this]
  | _ => rename_i ih; intro D T os h; simp only [Rel.type?, ih _ h]

/-- The tables `T` say of every query `v` puts in place of a name its columns, and of the other names what `D` says. -/
structure Stands (D : Decls) (v : String → Option Rel) (T : String → Option (List SqlType)) : Prop where
  some : ∀ n p, v n = some p → ∃ c, T n = some c ∧ p.type? D [] = some c ∧ workName ∉ p.tables
  none : ∀ n, v n = none → T n = D.tables n

/-- Inside an iteration the working table is there, and no view has its name. -/
theorem Stands.step {v : String → Option Rel} {T : String → Option (List SqlType)} (h : Stands D v T) (ts : List SqlType) :
    Stands (D.set workName ts) (fun n => if n = workName then Option.none else v n) (Decls.set { D with tables := T } workName ts).tables where
  some n p hp := by
    by_cases he : n = workName
    · simp [he] at hp
    · simp only [he, ↓reduceIte] at hp
      obtain ⟨c, h1, h2, h3⟩ := h.some n p hp
      refine ⟨c, by simpa only [Decls.set, he, ↓reduceIte] using h1, ?_, h3⟩
      exact (Rel.type_reads p (D := D) (T := (D.set workName ts).tables) [] fun m hm => by
        simp only [Decls.set, show m ≠ workName from fun e => h3 (e ▸ hm), ↓reduceIte]).trans h2
  none n hn := by
    by_cases he : n = workName
    · simp only [Decls.set, he, ↓reduceIte]
    · simp only [he, ↓reduceIte] at hn
      simpa only [Decls.set, he, ↓reduceIte] using h.none n hn

theorem Rel.type_inline : ∀ (q : Rel) {D : Decls} {v : String → Option Rel} {T : String → Option (List SqlType)} (_ : Stands D v T) (os : List SqlType),
    (q.inline v).type? D os = q.type? { D with tables := T } os
  | .scan n, D, v, T, h, os => by
    show ((v n).getD (.scan n)).type? D os = T n
    cases hv : v n with
    | none => rw [h.none n hv]; rfl
    | some p =>
      obtain ⟨c, h1, h2, -⟩ := h.some n p hv
      rw [h1]; exact Rel.type_outer os h2
  | .values .., _, _, _, _, _ => rfl
  | .filter _ q, _, _, _, h, os | .project _ q, _, _, _, h, os | .unnest _ _ q, _, _, _, h, os | .distinct q, _, _, _, h, os
  | .limit _ _ q, _, _, _, h, os => by simp only [Rel.inline, Rel.type?, Rel.type_inline q h]
  | .join _ _ _ _ l r, _, _, _, h, os | .union l r, _, _, _, h, os => by simp only [Rel.inline, Rel.type?, Rel.type_inline l h, Rel.type_inline r h]
  | .agg _ _ q, _, _, _, h, os => by simp only [Rel.inline, Rel.type?, Rel.type_inline q h, aggTypes_over]
  | .window _ _ f _ q, D, _, T, h, os => by
    simp only [Rel.inline, Rel.type?, Rel.type_inline q h, show f.type? { D with tables := T } = f.type? D from funext (WinFn.type_over T · f)]
  | .apply _ _ sub q, _, _, _, h, os => by simp only [Rel.inline, Rel.type?, Rel.type_inline q h, Rel.type_inline sub h]
  | .call f _ _ q, D, _, T, h, os | .rowwise f _ _ _ q, D, _, T, h, os | .table f _ q, D, _, T, h, os => by
    simp only [Rel.inline, Rel.type?, Rel.type_inline q h, show Decls.contract? { D with tables := T } f = D.contract? f from rfl]
  | .recur d b st, D, _, T, h, os => by
    simp only [Rel.inline, Rel.type?, Rel.type_inline b h]
    cases b.type? { D with tables := T } os with
    | none => rfl
    | some ts =>
      have : (st.inline _).type? (D.set workName ts) os = st.type? (Decls.set { D with tables := T } workName ts) os := Rel.type_inline st (h.step ts) os
      simp only [this]

/-- 題名: ビューをその場所に置いた計画の列の型は、ビューをその列を持つテーブルとして読んだ型と同じである

**The types of a plan with the views in place are found without putting them there.** -/
theorem Rel.type_plan (h : vs.Typed D cs) (q : Rel) (os : List SqlType) : (vs.plan q).type? D os = q.type? (D.over cs) os :=
  Rel.type_inline q ⟨fun n p hp => by
    obtain ⟨c, h1, h2⟩ := h.typed n p hp
    exact ⟨c, by rw [h1]; rfl, h2⟩, fun n hn => by rw [h.only n hn]; rfl⟩ os

/-- Views that do not read the working table bring no reading of it. -/
theorem Rel.inline_work {v : String → Option Rel} (h : ∀ n p, v n = some p → workName ∉ p.tables) : ∀ q : Rel, workName ∉ q.tables → workName ∉ (q.inline v).tables
  | .scan n, hq => by
    show workName ∉ ((v n).getD (.scan n)).tables
    cases hv : v n with
    | none => exact hq
    | some p => exact h n p hv
  | .values .., hq => hq
  | .filter _ q, hq | .project _ q, hq | .unnest _ _ q, hq | .distinct q, hq | .limit _ _ q, hq | .agg _ _ q, hq | .window _ _ _ _ q, hq
  | .call _ _ _ q, hq | .rowwise _ _ _ _ q, hq | .table _ _ q, hq => Rel.inline_work h q hq
  | .join _ _ _ _ l r, hq | .union l r, hq | .apply _ _ l r, hq => by
    simp only [Rel.tables, Rel.inline, List.mem_append, not_or] at hq ⊢
    exact ⟨Rel.inline_work h l hq.1, Rel.inline_work h r hq.2⟩
  | .recur _ b st, hq => by
    simp only [Rel.tables, Rel.inline, List.mem_append, not_or] at hq ⊢
    exact ⟨Rel.inline_work h b hq.1, fun hm => by simp at hm⟩

theorem Views.Typed.plan_work (h : vs.Typed D cs) {q : Rel} (hq : q.readsWork = false) : workName ∉ (vs.plan q).tables :=
  Rel.inline_work (fun n p hp => (h.typed n p hp).choose_spec.2.2) q (Rel.readsWork_false.1 hq)

theorem Views.Typed.nil : Views.Typed D [] [] := ⟨nofun, fun _ _ => rfl⟩

theorem Views.Typed.cons {n : String} {q : Rel} {cols : List SqlType} (h : vs.Typed D cs) (hw : q.readsWork = false)
    (hq : (vs.plan q).type? D [] = some cols) :
    Views.Typed D ((n, vs.plan q) :: vs) ((n, cols) :: cs) where
  typed m p hm := by
    rw [List.lookup_cons] at hm ⊢
    split at hm
    · cases hm; exact ⟨cols, rfl, hq, h.plan_work hw⟩
    · exact h.typed m p hm
  only m hm := by
    rw [List.lookup_cons] at hm ⊢
    split at hm
    · cases hm
    · exact h.only m hm

theorem Views.Typed.within {D' : Decls} (h : vs.Typed D cs) (hw : D.Within D') : vs.Typed D' cs :=
  ⟨fun n p hp => let ⟨c, h1, h2, h3⟩ := h.typed n p hp; ⟨c, h1, Rel.type_within hw h2, h3⟩, h.only⟩

/-- One more table, of a new name. -/
theorem Decls.within_set {n : String} {cols : List SqlType} (h : D.tables n = none) : D.Within (D.set n cols) where
  tables m ts hm := by
    have : m ≠ n := fun e => by rw [e, h] at hm; cases hm
    simpa [Decls.set, this] using hm
  contracts _ _ h := h

theorem Decls.within_left {n : String} {d : Delivery} (h : D.tables n = none) : D.Within (D.left n d) where
  tables m ts hm := by
    have : m ≠ n := fun e => by rw [e, h] at hm; cases hm
    simpa [Decls.left_tables, this] using hm
  contracts f c hc := by unfold Decls.contract? at hc ⊢; rwa [Decls.left_contracts]

end

end Flowtract.GoogleSql.Core

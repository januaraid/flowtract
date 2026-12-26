import Flowtract.GoogleSql.Tree.Script.Eval

/-!
# Flowtract.GoogleSql.Tree.Script.Limits — an error for a value that does not fit

`Scan.limited` passes the rows of a scan on unchanged, and fails exactly when a row that is to be written has a value its column
does not accept.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

/-! ## Lists of pairs -/

section Pairs
variable {α β γ δ : Type}

theorem each_annot {E : α → β → Prop} {G : α → β → γ} {f : δ → α} : ∀ {ps : List δ} {l : List γ},
    Each (fun r r' => ∃ v, E r v ∧ r' = G r v) (ps.map f) l ↔
      ∃ qs : List (δ × β), qs.map (·.1) = ps ∧ (∀ q ∈ qs, E (f q.1) q.2) ∧ l = qs.map fun q => G (f q.1) q.2
  | [], [] => ⟨fun _ => ⟨[], rfl, by simp, rfl⟩, fun _ => trivial⟩
  | [], _ :: _ => ⟨False.elim, fun ⟨qs, h1, _, h2⟩ => by rw [List.map_eq_nil_iff.1 h1] at h2; cases h2⟩
  | _ :: _, [] => ⟨False.elim, fun ⟨qs, h1, _, h2⟩ => by rw [List.map_eq_nil_iff.1 h2.symm] at h1; cases h1⟩
  | p :: ps, a :: l => by
    constructor
    · rintro ⟨⟨v, h1, rfl⟩, h2⟩
      obtain ⟨qs, rfl, h3, rfl⟩ := each_annot.1 h2
      exact ⟨(p, v) :: qs, rfl, by simpa using ⟨h1, fun a b h => h3 (a, b) h⟩, rfl⟩
    · rintro ⟨qs, h1, h2, h3⟩
      cases qs with
      | nil => cases h1
      | cons q qs =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        obtain ⟨rfl, rfl⟩ := List.cons.inj h3
        exact ⟨⟨q.2, h2 q (by simp), rfl⟩, each_annot.2 ⟨qs, rfl, fun q hq => h2 q (by simp [hq]), rfl⟩⟩

theorem each_pairs {R : α → β → Prop} {f : δ → α} {ps : List δ} {m : List β} : Each R (ps.map f) m ↔
    ∃ qs : List (δ × β), qs.map (·.1) = ps ∧ (∀ q ∈ qs, R (f q.1) q.2) ∧ m = qs.map (·.2) := by
  rw [← each_annot (G := fun _ v => v)]
  exact each_iff fun a b => by simp

theorem each_fun {R : α → β → Prop} {f : δ → α} {g : δ → β} : ∀ {ps : List δ} {m : List β}, (∀ p ∈ ps, ∀ b, R (f p) b ↔ b = g p) →
    (Each R (ps.map f) m ↔ m = ps.map g)
  | [], [], _ => by simp [Each]
  | [], _ :: _, _ | _ :: _, [], _ => by simp [Each]
  | p :: ps, b :: m, h => by
    simp only [List.map_cons, Each, List.cons.injEq, h p List.mem_cons_self b]
    exact and_congr_right fun _ => each_fun fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem mapM_fun {f : δ → α} {g : α → Option β} {k : δ → β} {ps : List δ} (h : ∀ p ∈ ps, g (f p) = some (k p)) {m : List β} :
    (ps.map f).mapM g = some m ↔ m = ps.map k := by
  rw [each_mapM]
  exact each_fun fun p hp b => by rw [h p hp]; simp [eq_comm]

theorem held_map {f : δ → α} {w : δ → Value} : ∀ {ps : List δ}, held (ps.map f) (ps.map w) = (ps.filter fun p => w p = some (.bool true)).map f
  | [] => rfl
  | p :: ps => by
    have ih := held_map (f := f) (w := w) (ps := ps)
    unfold held at ih ⊢
    by_cases h : w p = some (.bool true) <;> simp [h, ih]

theorem shuffle_map' {f : δ → α} {l m : List α} (h : m.Perm l) : ∀ {ps : List δ}, ps.map f = m → ∃ qs : List δ, qs.Perm ps ∧ l = qs.map f := by
  induction h with
  | nil => intro ps h; exact ⟨ps, .refl _, h.symm⟩
  | cons a _ ih =>
    intro ps h
    match ps, h with
    | p :: ps, h =>
      obtain ⟨h1, h2⟩ := List.cons.inj h
      obtain ⟨qs, h3, rfl⟩ := ih h2
      exact ⟨p :: qs, h3.cons p, by rw [← h1]; rfl⟩
  | swap a b l =>
    intro ps h
    match ps, h with
    | p :: q :: ps, h =>
      obtain ⟨h1, h⟩ := List.cons.inj h
      obtain ⟨h2, h3⟩ := List.cons.inj h
      exact ⟨q :: p :: ps, .swap p q ps, by rw [← h1, ← h2, ← h3]; rfl⟩
  | trans _ _ ih1 ih2 =>
    intro ps h
    obtain ⟨qs, h3, h4⟩ := ih1 h
    obtain ⟨qs', h5, h6⟩ := ih2 h4.symm
    exact ⟨qs', h5.trans h3, h6⟩

/-- RowsRun in another order come from the same things in another order. -/
theorem shuffle_map {f : δ → α} {l : List α} {ps : List δ} (h : l.Perm (ps.map f)) : ∃ qs : List δ, qs.Perm ps ∧ l = qs.map f := shuffle_map' h.symm rfl

theorem each_one {R : α → β → Prop} {a : α} {b : β} (h : R a b) : Each R [a] [b] := ⟨h, trivial⟩
theorem each_two {R : α → β → Prop} {a a' : α} {b b' : β} (h : R a b) (h' : R a' b') : Each R [a, a'] [b, b'] := ⟨h, h', trivial⟩

end Pairs

variable {M : Meaning} {x : Ctx} {o : Asn}

theorem project_map {cs : List Col} {ps : List (Col × Expr)} {i : Scan} {l' : List Asn} :
    Scan.Ev M x o (.project (hd cs) ps i) (.ok l') ↔ ∃ l, Scan.Ev M x o i (.ok l) ∧ ∃ qs : List (Asn × List Value),
      qs.map (·.1) = l ∧ (∀ q ∈ qs, Exprs.Ev M x o q.1 (ps.map (·.2)) (.ok q.2)) ∧
      l' = qs.map fun q => (q.1.with (.of (ps.map (·.1.id)) q.2)).only (hd cs).ids := by
  rw [project_ok]
  exact exists_congr fun l => and_congr_right fun _ => by
    conv => lhs; rw [← List.map_id l]
    exact each_annot (f := id)

theorem exprs_one {r : Asn} {e : Expr} {vs : List Value} : Exprs.Ev M x o r [e] (.ok vs) ↔ ∃ v, vs = [v] ∧ Expr.Ev M x o r e (.ok v) := by
  rw [exprs_ok]
  match vs with
  | [] => simp [Each]
  | [v] => simp [Each]
  | _ :: _ :: _ => simp [Each]

theorem exprs_one_err {r : Asn} {e : Expr} {err : Err} : Exprs.Ev M x o r [e] (.error err) ↔ Expr.Ev M x o r e (.error err) := by
  rw [exprs_err]; simp

/-- 意味: 1 列を足す走査の結果。 -/
theorem plus_ok {c : Col} {e : Expr} {i : Scan} {l' : List Asn} :
    Scan.Ev M x o (i.plus [(c, e)]) (.ok l') ↔ ∃ l, Scan.Ev M x o i (.ok l) ∧ ∃ qs : List (Asn × Value),
      qs.map (·.1) = l ∧ (∀ q ∈ qs, Expr.Ev M x o q.1 e (.ok q.2)) ∧
      l' = qs.map fun q => (q.1.with (.of [c.id] [q.2])).only (hd (i.head.all ++ [c])).ids := by
  unfold Scan.plus
  rw [project_ok]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  have h := each_annot (f := id) (E := fun r v => Expr.Ev M x o r e (.ok v)) (G := fun r v => (r.with (.of [c.id] [v])).only (hd (i.head.all ++ [c])).ids) (ps := l) (l := l')
  rw [List.map_id] at h
  refine Iff.trans ?_ h
  refine each_iff fun r r' => ⟨?_, ?_⟩
  · rintro ⟨vs, h, rfl⟩; obtain ⟨v, rfl, h'⟩ := exprs_one.1 h; exact ⟨v, h', rfl⟩
  · rintro ⟨v, h, rfl⟩; exact ⟨[v], exprs_one.2 ⟨v, rfl, h⟩, rfl⟩

theorem plus_err {c : Col} {e : Expr} {i : Scan} {err : Err} : Scan.Ev M x o (i.plus [(c, e)]) (.error err) ↔
    Scan.Ev M x o i (.error err) ∨ ∃ l, Scan.Ev M x o i (.ok l) ∧ ∃ r ∈ l, Expr.Ev M x o r e (.error err) := by
  unfold Scan.plus
  rw [project_err]
  simp only [List.map_cons, List.map_nil, exprs_one_err]

/-! ## The helper functions -/

/-- 意味: LENGTH の値。 -/
def lengthOf : Value → Except Err Value
  | none => .ok none
  | some (.str s) => Core.size? .length s.length
  | some (.bytes b) => Core.size? .length b.length
  | some _ => .error .typeMismatch

/-- **The functions the translation uses mean what they mean in GoogleSQL**: ROW_NUMBER, IS NULL, LENGTH and `>`.

意味: 翻訳が使う 4 つの関数が、GoogleSQL の意味を持ち、外部の処理の呼び出しではないこと。 -/
structure Helpers (M : Meaning) : Prop where
  rowNumber : ∀ (s : Core.Spot) res, (s.rows[s.row]?).getD [] = [] → (M.pos (fn "GoogleSQL:row_number") intT "" s res ↔
    if Core.InInt64 (s.row + 1 : Nat) then res = .ok (some (.int (s.row + 1 : Nat))) else res = .error (.size .rowNumber))
  rowWin : ∀ t rows res, ¬ M.win (fn "GoogleSQL:row_number") t rows res
  isNull : ∀ t v res, M.scalar (fn "GoogleSQL:$is_null") [] t [v] res ↔ res = .ok (some (.bool v.isNone))
  greater : ∀ t (a b : Int) res, M.scalar (fn "GoogleSQL:$greater") [] t [some (.int a), some (.int b)] res ↔ res = .ok (some (.bool (decide (b < a))))
  greaterNull : ∀ t (b : Int) res, M.scalar (fn "GoogleSQL:$greater") [] t [none, some (.int b)] res ↔ res = .ok none
  length : ∀ t v res, M.scalar (fn "GoogleSQL:length") [] t [v] res ↔ res = lengthOf v
  error : ∀ t v res, M.scalar (fn "GoogleSQL:error") [] t [v] res ↔ res = .error .argument
  form : ∀ n ps rs res, n ∈ ["GoogleSQL:$is_null", "GoogleSQL:$greater", "GoogleSQL:length", "GoogleSQL:error"] → ¬ M.form (fn n) ps rs res
  apart : ∀ n, n ∈ ["GoogleSQL:$is_null", "GoogleSQL:$greater", "GoogleSQL:length", "GoogleSQL:if", "GoogleSQL:$case_with_value", "GoogleSQL:error"] → ¬ M.apart (fn n)

/-- 意味: 特別な形でない関数の呼び出しに許される結果。引数の値からの結果か、引数のエラー。 -/
theorem callEv_iff {n : String} {t : Ty} {as : List Expr} {r : Asn} (hn : n ∉ lazyNames) (hf : ∀ ps rs res, ¬ M.form (fn n) ps rs res)
    (ha : ∀ a ∈ as, partOf a = none) {res} : Expr.Ev M x o r (.call (fn n) t as) res ↔
      (∃ vs, Exprs.Ev M x o r as (.ok vs) ∧ M.scalar (fn n) [] t vs res) ∨ ∃ e, Exprs.Ev M x o r as (.error e) ∧ res = .error e := by
  have h1 : valueArgs as = as := List.filter_eq_self.2 fun a h => by simp [ha a h]
  have h2 : as.filterMap partOf = [] := List.filterMap_eq_nil_iff.2 ha
  have hn' : ∀ m ∈ lazyNames, n ≠ m := fun m hm e => hn (e ▸ hm)
  simp only [lazyNames, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn'
  constructor
  · intro h
    generalize he : Expr.call (fn n) t as = e at h
    cases h with
    | call _ h3 h4 => cases he; rw [h1] at h3; rw [h2] at h4; exact .inl ⟨_, h3, h4⟩
    | callErr _ h3 => cases he; rw [h1] at h3; exact .inr ⟨_, h3, rfl⟩
    | callForm _ _ h3 => cases he; exact absurd h3 (hf _ _ _)
    | conn h3 => cases he; simp [isAnd, isOr, fn, hn'] at h3
    | connBad h3 => cases he; simp [isAnd, isOr, fn, hn'] at h3
    | first h3 => cases he; simp [fn, hn'] at h3
    | caseNo h3 | caseWith h3 | caseErr h3 | ifTrue h3 | ifElse h3 | ifErr h3 | ifBad h3 => cases he; simp [fn, hn'] at h3
    | early h3 => cases he; exact absurd h3 hn
    | _ => cases he
  · rintro (⟨vs, h3, h4⟩ | ⟨e, h3, rfl⟩)
    · exact .call hn (by rwa [h1]) (by rwa [h2])
    · exact .callErr hn (by rwa [h1])

theorem exprs_is {r : Asn} : ∀ {as : List Expr} {vs : List Value}, Each (Is M x o r) as vs → ∀ res, Exprs.Ev M x o r as res ↔ res = .ok vs
  | [], [], _, res => ⟨fun h => by cases h with | nil => rfl | err h _ => simp at h, fun h => h ▸ .nil⟩
  | a :: as, v :: vs, h, res => by
    cases res with
    | ok us =>
      rw [exprs_ok]
      cases us with
      | nil => simp [Each]
      | cons u us =>
        simp only [Each, h.1 _, Except.ok.injEq, List.cons.injEq]
        rw [← exprs_ok, exprs_is h.2]; simp
    | error e =>
      rw [exprs_err]
      simp only [reduceCtorEq, iff_false, not_exists, not_and, List.mem_cons]
      rintro b (rfl | hb) hc
      · exact absurd ((h.1 _).1 hc) (by simp)
      · exact absurd ((exprs_is h.2 _).1 (exprs_err.2 ⟨b, hb, hc⟩)) (by simp)

theorem call_is {n : String} {t : Ty} {as : List Expr} {vs : List Value} {r : Asn} (hn : n ∉ lazyNames) (hf : ∀ ps rs res, ¬ M.form (fn n) ps rs res)
    (ha : ∀ a ∈ as, partOf a = none) (hv : Each (Is M x o r) as vs) {res} :
    Expr.Ev M x o r (.call (fn n) t as) res ↔ M.scalar (fn n) [] t vs res := by
  rw [callEv_iff hn hf ha]
  simp [exprs_is hv]

/-! ## A value that does not fit -/

/-- 意味: 列の値が制限に合えば FALSE、合わなければ TRUE かエラーになること。 -/
def Told (M : Meaning) (x : Ctx) (o r : Asn) (e : Expr) (fits : Bool) : Prop :=
  if fits then Is M x o r e (some (.bool false)) else
    (∀ res, Expr.Ev M x o r e res → res = .ok (some (.bool true)) ∨ ∃ e, res = .error e) ∧ ∃ res, Expr.Ev M x o r e res

theorem tells_yes {r : Asn} {e : Expr} (h : Is M x o r e (some (.bool true))) : Told M x o r e false :=
  ⟨fun res hr => .inl ((h res).1 hr), _, (h _).2 rfl⟩

theorem tells_if {t : Ty} {r : Asn} {c a b : Expr} {v : Value} {f : Bool} (hc : Is M x o r c v) (hv : v.isBoolish = true) (hq : ∀ a' ∈ [c, a, b], Calm M a')
    (h : Told M x o r (if v = some (.bool true) then a else b) f) : Told M x o r (ifE t c a b) f := by
  have he : ∀ res, Expr.Ev M x o r (ifE t c a b) res ↔ Expr.Ev M x o r (if v = some (.bool true) then a else b) res := fun res => by
    rw [if_known hc]; simp [hv, quiet_early hq]
  unfold Told Is at *
  simpa only [he] using h

theorem partOf_at {c : Col} : partOf (at_ c) = none := rfl
theorem partOf_num {n : Nat} : partOf (num n) = none := rfl

variable (hP : Helpers M)
include hP

theorem quiet_if {t : Ty} {as : List Expr} (h : ∀ a ∈ as, Calm M a) : Calm M (.call (fn "GoogleSQL:if") t as) := quiet_call (hP.apart _ (by simp)) h

theorem misfit_quiet : ∀ cs, Calm M (misfit cs)
  | [] => quiet_lit
  | (c, l) :: cs => by
    have ih := misfit_quiet cs
    have h1 : ∀ n, Calm M (ifE boolT (.call (fn "GoogleSQL:$greater") boolT [.call (fn "GoogleSQL:length") intT [at_ c], num n]) yes (misfit cs)) := fun n =>
      quiet_if hP (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨quiet_call (hP.apart _ (by simp)) ?_, quiet_lit, ih⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨quiet_call (hP.apart _ (by simp)) (by simpa [at_] using quiet_col), quiet_lit⟩)
    have h2 : ∀ rest, Calm M rest → Calm M (ifE boolT (.call (fn "GoogleSQL:$is_null") boolT [at_ c]) yes rest) := fun rest hr =>
      quiet_if hP (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨quiet_call (hP.apart _ (by simp)) (by simpa [at_] using quiet_col), quiet_lit, hr⟩)
    unfold misfit
    cases l.length <;> cases l.required <;> simp only [tooLong, ite_true, Bool.false_eq_true, ite_false] <;> first | exact ih | exact h1 _ | exact h2 _ ih | exact h2 _ (h1 _)

theorem is_isNull {r : Asn} {c : Col} {v : Value} (h : r c.id = some v) : Is M x o r (.call (fn "GoogleSQL:$is_null") boolT [at_ c]) (some (.bool v.isNone)) := fun res => by
  rw [call_is (vs := [v]) (by decide) (fun _ _ _ => hP.form _ _ _ _ (by simp)) (by simp [partOf_at]) (each_one (is_at h)), hP.isNull]

/-- 意味: 長さの比較の結果。合えば TRUE 以外の真偽値、合わなければ TRUE か、決まった 1 つのエラー。 -/
def LongIs (M : Meaning) (x : Ctx) (o r : Asn) (e : Expr) (fits : Bool) : Prop :=
  (fits = true ∧ ∃ u : Value, u ≠ some (.bool true) ∧ u.isBoolish = true ∧ Is M x o r e u) ∨
  (fits = false ∧ (Is M x o r e (some (.bool true)) ∨ ∃ err, ∀ res, Expr.Ev M x o r e res ↔ res = .error err))

theorem long_iff {r : Asn} {c : Col} {v : Value} {n : Nat} (h : r c.id = some v) (hn : (n : Int) ≤ Core.int64Max) :
    LongIs M x o r (.call (fn "GoogleSQL:$greater") boolT [.call (fn "GoogleSQL:length") intT [at_ c], num n]) ((Limit.mk false (some n) none none).fits v) := by
  generalize he : Expr.call (fn "GoogleSQL:$greater") boolT [.call (fn "GoogleSQL:length") intT [at_ c], num n] = e
  have hl : ∀ res, Expr.Ev M x o r (.call (fn "GoogleSQL:length") intT [at_ c]) res ↔ res = lengthOf v := fun res => by
    rw [call_is (vs := [v]) (by decide) (fun _ _ _ => hP.form _ _ _ _ (by simp)) (by simp [partOf_at]) (each_one (is_at h)), hP.length]
  have ok : ∀ u, lengthOf v = .ok u → ∀ res, Expr.Ev M x o r e res ↔ M.scalar (fn "GoogleSQL:$greater") [] boolT [u, some (.int n)] res := fun u hu res => by
    subst he; exact call_is (vs := [u, some (.int n)]) (by decide) (fun _ _ _ => hP.form _ _ _ _ (by simp)) (by simp [partOf_num]; rfl) (each_two (fun res => by rw [hl, hu]) (is_num n))
  have bad : ∀ err, lengthOf v = .error err → ∀ res, Expr.Ev M x o r e res ↔ res = .error err := fun err hu res => by
    subst he
    refine (callEv_iff (by decide) (fun _ _ _ => hP.form _ _ _ _ (by simp)) (by simp [partOf_num]; rfl)).trans ⟨?_, ?_⟩
    · rintro (⟨vs, h3, _⟩ | ⟨e', h3, rfl⟩)
      · have := exprs_ok.1 h3
        cases vs with
        | nil => exact this.elim
        | cons => exact absurd ((hl _).1 this.1) (by rw [hu]; simp)
      · obtain ⟨a, ha, h4⟩ := exprs_err.1 h3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · rw [(hl _).1 h4, hu]
        · exact absurd ((is_num n _).1 h4) (by simp)
    · rintro rfl
      exact .inr ⟨_, exprs_err.2 ⟨.call (fn "GoogleSQL:length") intT [at_ c], by simp, (hl _).2 hu.symm⟩, rfl⟩
  have size : ∀ k : Nat, lengthOf v = Core.size? .length k → (Limit.mk false (some n) none none).fits v = decide (k ≤ n) → LongIs M x o r e ((Limit.mk false (some n) none none).fits v) := fun k h1 h2 => by
    by_cases hk : Core.InInt64 (k : Int)
    · have h3 : lengthOf v = .ok (some (.int k)) := by rw [h1]; simp [Core.size?, hk]
      have h4 : Is M x o r e (some (.bool (decide ((n : Int) < k)))) := fun res => by rw [ok _ h3, hP.greater]
      by_cases hkn : k ≤ n
      · exact Or.inl ⟨by simp [h2, hkn], _, by simpa using hkn, rfl, h4⟩
      · exact Or.inr ⟨by simp [h2, hkn], .inl (by rwa [decide_eq_true (by omega)] at h4)⟩
    · have h3 : ¬ k ≤ n := fun hkn => hk ⟨by simp only [Core.int64Min]; omega, by omega⟩
      exact Or.inr ⟨by simp [h2, h3], .inr ⟨_, bad (.size .length) (by rw [h1]; simp only [Core.size?, ite_eq_right hk])⟩⟩
  match hv : v with
  | none => exact .inl ⟨by simp [Limit.fits], none, by simp, rfl, fun res => by rw [ok none rfl, hP.greaterNull]⟩
  | some d => cases d <;> first
    | exact .inr ⟨by simp [Limit.fits], .inr ⟨_, bad _ rfl⟩⟩
    | exact size _ rfl (by simp [Limit.fits])

theorem misfit_tells {r : Asn} : ∀ {vs : List Col} {ls : List Limit} {us : List Value}, r.vals (vs.map (·.id)) = some us →
    (∀ l ∈ ls, ((l.length.getD 0 : Nat) : Int) ≤ Core.int64Max) → Told M x o r (misfit (vs.zip ls)) (fitsAll ls us)
  | [], ls, us, h, _ => by
    cases h; cases ls <;> exact is_no
  | _ :: _, [], us, h, _ => by cases us <;> exact is_no
  | c :: vs, l :: ls, us, h, hl => by
    simp only [Asn.vals, List.map_cons, List.mapM_cons] at h
    obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    have ih := misfit_tells (vs := vs) (ls := ls) (us := us') h2 fun l h => hl l (List.mem_cons_of_mem _ h)
    have q := misfit_quiet hP (vs.zip ls)
    have rest : Told M x o r (tooLong c (misfit (vs.zip ls)) l.length) ((Limit.mk false l.length none none).fits u && fitsAll ls us') := by
      cases hn : l.length with
      | none => simpa [Limit.fits, tooLong] using ih
      | some n =>
        have hql : ∀ a ∈ [Expr.call (fn "GoogleSQL:$greater") boolT [.call (fn "GoogleSQL:length") intT [at_ c], num n], yes, misfit (vs.zip ls)], Calm M a := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨quiet_call (hP.apart _ (by simp)) ?_, quiet_lit, q⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨quiet_call (hP.apart _ (by simp)) (by simpa [at_] using quiet_col), quiet_lit⟩
        rcases long_iff (x := x) (o := o) hP (n := n) h1 (by have := hl l (by simp); simpa [hn] using this) with ⟨h3, w, h4, h5, h6⟩ | ⟨h3, h6 | ⟨err, h6⟩⟩
        · simp only [h3, Bool.true_and]
          exact tells_if h6 h5 hql (by simpa only [ite_eq_right h4] using ih)
        · simp only [h3, Bool.false_and]
          exact tells_if h6 rfl hql (by simpa using tells_yes is_yes)
        · simp only [h3, Bool.false_and]
          refine ⟨fun res hr => ?_, _, .ifErr rfl ((h6 _).2 rfl)⟩
          rcases if_iff.1 hr with ⟨h7, _⟩ | ⟨_, h7, _⟩ | ⟨e, _, h7⟩ | ⟨_, h7, _⟩ | h7
          · exact absurd ((h6 _).1 h7) (by simp)
          · exact absurd ((h6 _).1 h7) (by simp)
          · exact .inr ⟨e, h7⟩
          · exact absurd ((h6 _).1 h7) (by simp)
          · exact absurd h7 (quiet_early hql)
    have hf : fitsAll (l :: ls) (u :: us') = (!(l.required && u.isNone) && ((Limit.mk false l.length none none).fits u && fitsAll ls us')) := by
      simp [fitsAll, Limit.fits, Bool.and_assoc]
    simp only [List.zip_cons_cons, misfit]
    rw [hf]
    cases hr : l.required with
    | false => simpa using rest
    | true =>
      simp only [ite_true, Bool.true_and]
      refine tells_if (is_isNull hP h1) rfl ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨quiet_call (hP.apart _ (by simp)) (by simpa [at_] using quiet_col), quiet_lit, ?_⟩
        have := misfit_quiet hP ((c, { l with required := false }) :: vs.zip ls)
        simpa [misfit] using this
      · cases u with
        | none => simpa using tells_yes is_yes
        | some _ => simpa using rest

omit hP

/-! ## The guard -/

theorem two_rows {b : ColId} {res} : Scan.Ev M x o (twoRows b) res ↔ res = .ok [Asn.of [b] [some (.int 1)], Asn.of [b] [some (.int 1)]] := by
  have hc : (hd [new b "two" intT]).ids = [b] := rfl
  have one : ∀ res, Scan.Ev M x o (.project (hd [new b "two" intT]) [(new b "two" intT, num 1)] (.singleRow (hd []))) res ↔ res = .ok [Asn.of [b] [some (.int 1)]] := fun res => by
    cases res with
    | ok l =>
      rw [project_ok]
      simp only [single_ok, Except.ok.injEq, exists_eq_left]
      have hx : (Asn.empty.with (.of [b] [some (.int 1)])).only [b] = Asn.of [b] [some (.int 1)] := by
        funext i; simp only [Asn.only, Asn.with, Asn.of, Asn.empty, List.mem_singleton]; split <;> simp
      cases l with
      | nil => simp [Each]
      | cons r l =>
        cases l with
        | nil =>
          simp only [Each, and_true, List.map_cons, List.map_nil, List.cons.injEq, exprs_one]
          constructor
          · rintro ⟨vs, ⟨v, rfl, h⟩, rfl⟩; cases (is_num 1 _).1 h; exact hx
          · rintro rfl; exact ⟨_, ⟨_, rfl, (is_num 1 _).2 rfl⟩, hx.symm⟩
        | cons => simp [Each]
    | error e =>
      rw [project_err]
      simp only [single_ok, reduceCtorEq, false_or, Except.ok.injEq, exists_eq_left, List.mem_singleton, List.map_cons, List.map_nil, exprs_one_err, iff_false]
      intro h; cases (is_num 1 _).1 h
  have hk : (kept [new b "two" intT]).map (·.id) = [b] := rfl
  have hv : (Asn.of [b] [some (.int 1)]).vals [b] = some [some (.int 1)] := by simp [Asn.vals, Asn.of]
  unfold twoRows
  cases res with
  | ok l =>
    refine union_ok.trans ⟨?_, ?_⟩
    · rintro ⟨vss, h1, h2⟩
      have h3 : vss = [[[some (.int 1)]], [[some (.int 1)]]] := by
        rw [← List.map_id (List.replicate _ _)] at h1
        refine (each_fun (f := id) (g := fun _ => [[some (.int 1)]]) fun p hp v => ?_).1 h1
        rw [List.eq_of_mem_replicate hp]
        simp only [id, Gives, one, Except.ok.injEq, exists_eq_left, hk, List.mapM_cons, List.mapM_nil, hv]
        simp [eq_comm]
      subst h3
      have h4 : l.Perm (List.replicate 2 (Asn.of [b] [some (.int 1)])) := h2
      rw [List.perm_replicate.1 h4]; rfl
    · intro h
      cases h
      refine ⟨[[[some (.int 1)]], [[some (.int 1)]]], ?_, .refl _⟩
      have : Gives M x o (.project (hd [new b "two" intT]) [(new b "two" intT, num 1)] (.singleRow (hd []))) [new b "two" intT] [[some (.int 1)]] :=
        ⟨_, (one _).2 rfl, by rw [hk, List.mapM_cons, hv]; rfl⟩
      exact ⟨this, this, trivial⟩
  | error e =>
    refine union_err.trans ⟨?_, fun h => by cases h⟩
    rintro ⟨i, h1, h2⟩
    rw [List.eq_of_mem_replicate h1] at h2
    cases (one _).1 h2

/-- 意味: `failIf` は、列 `bad` が TRUE の行でエラー、そのほかの行で NULL。 -/
theorem failIf_ev {r : Asn} {b : ColId} {bad : Col} {v : Value} (h : r bad.id = some v) {res} :
    Expr.Ev M x o r (failIf b bad) res ↔ res = if v = some (.bool true) then .error .manyRows else .ok none := by
  have hp : ∀ p, Params o r [(bad, false)] p ↔ p = .of [bad.id] [v] := fun p => by simp [Params, h]
  have hs : ∀ res, Scan.Ev M x (.of [bad.id] [v]) (.filter (hd [new b "two" intT]) (twoRows b) (out bad)) res ↔
      res = .ok (if v = some (.bool true) then [Asn.of [b] [some (.int 1)], Asn.of [b] [some (.int 1)]] else []) := fun res => by
    have hb : ∀ r res, Expr.Ev M x (.of [bad.id] [v]) r (out bad) res ↔ res = .ok v := fun r => is_out (by simp [Asn.of])
    have hx : (Asn.of [b] [some (.int 1)]).only [b] = Asn.of [b] [some (.int 1)] := by
      funext i; simp only [Asn.only, Asn.of, Asn.empty, List.mem_singleton]; split <;> simp_all
    have hc : (hd [new b "two" intT]).ids = [b] := rfl
    cases res with
    | ok l =>
      rw [filter_ok]
      simp only [two_rows, Except.ok.injEq, exists_and_left, exists_eq_left, hb, hc]
      constructor
      · rintro ⟨vs, h1, rfl⟩
        have h1 := (each_fun (f := id) (g := fun _ => v) (R := fun _ (u : Value) => u = v) (fun _ _ _ => .rfl)).1 (by simpa using h1)
        subst h1
        by_cases hv : v = some (.bool true) <;> simp [held, hv, hx]
      · rintro rfl
        refine ⟨[v, v], ⟨rfl, rfl, trivial⟩, ?_⟩
        by_cases hv : v = some (.bool true) <;> simp [held, hv, hx]
    | error e =>
      rw [filter_err]
      simp [two_rows, hb]
  unfold failIf
  constructor
  · intro hr
    generalize he : Expr.subquery intT "SCALAR" [(bad, false)] none (.filter (hd [new b "two" intT]) (twoRows b) (out bad)) = e at hr
    cases hr with
    | scalarNone h1 h2 =>
      cases he; rw [(hp _).1 h1, hs] at h2
      by_cases hv : v = some (.bool true)
      · simp [hv] at h2
      · simp [hv]
    | scalarOne h1 h2 _ =>
      cases he; rw [(hp _).1 h1, hs] at h2
      by_cases hv : v = some (.bool true) <;> simp [hv] at h2
    | scalarMany h1 h2 =>
      cases he; rw [(hp _).1 h1, hs] at h2
      by_cases hv : v = some (.bool true)
      · simp [hv]
      · simp [hv] at h2
    | subErr h1 h2 => cases he; rw [(hp _).1 h1, hs] at h2; cases h2
    | «exists» | array | arrayMany | «in» | inNone | inErr => simp at he
    | _ => cases he
  · rintro rfl
    by_cases hv : v = some (.bool true)
    · rw [ite_eq_left hv]
      exact .scalarMany ((hp _).2 rfl) ((hs _).2 (by rw [ite_eq_left hv]))
    · rw [ite_eq_right hv]
      exact .scalarNone ((hp _).2 rfl) ((hs _).2 (by rw [ite_eq_right hv]))

/-! ## The rows of a scan, guarded -/

/-- 意味: 走査 `s` の行に、`e` が TRUE ならエラーになる列を足したもの。 -/
def Scan.guarded (s : Scan) (b : ColId) (e : Expr) : Scan :=
  (s.plus [(new b "bad" boolT, e)]).plus [(new (b + 1) "guard" intT, failIf (b + 2) (new b "bad" boolT))]

/-- 意味: 走査 `s` の行 `r` を、`guarded` が渡すときの形。 -/
def passed (s : Scan) (b : ColId) (r : Asn) : Asn :=
  (((r.with (.of [b] [some (.bool false)])).only (hd (s.head.all ++ [new b "bad" boolT])).ids).with (.of [b + 1] [none])).only
    (hd (s.head.all ++ [new b "bad" boolT] ++ [new (b + 1) "guard" intT])).ids

theorem mem_ids {cs : List Col} {i : ColId} : i ∈ (hd cs).ids ↔ ∃ c ∈ cs, c.type.sql?.isSome = true ∧ c.id = i := by
  simp [Head.ids, Head.cols, kept, hd, List.mem_filter, and_assoc]

theorem mem_ids_append {cs ds : List Col} {i : ColId} : i ∈ (hd (cs ++ ds)).ids ↔ i ∈ (hd cs).ids ∨ i ∈ (hd ds).ids := by
  simp only [mem_ids, List.mem_append, or_and_right, exists_or]

theorem ids_hd {h : Head} {i : ColId} : i ∈ h.ids ↔ i ∈ (hd h.all).ids := .rfl

theorem passed_same {s : Scan} {b : ColId} (hb : ∀ c ∈ s.head.all, c.id < b) {r : Asn} {is : List ColId} (hi : ∀ i ∈ is, i ∈ s.head.ids) :
    Asn.Same is (passed s b r) r := fun i h => by
  have h1 := ids_hd.1 (hi i h)
  have h2 : i < b := by obtain ⟨c, h3, _, rfl⟩ := mem_ids.1 h1; exact hb c h3
  have h3 : i ∉ [b] := by rw [List.mem_singleton]; exact Nat.ne_of_lt h2
  have h4 : i ∉ [b + 1] := by rw [List.mem_singleton]; exact Nat.ne_of_lt (Nat.lt_succ_of_lt h2)
  unfold passed
  rw [only_of (mem_ids_append.2 (.inl (mem_ids_append.2 (.inl h1)))), with_other h4, only_of (mem_ids_append.2 (.inl h1)),
    with_other h3]

/-- 意味: 行 `r` での、`guarded` の列 `e` の結果。`okay` の行では FALSE、そのほかの行では TRUE で、エラーになりうるのは、`okay` でない行と
`odd` の行だけ。 -/
structure Judged (M : Meaning) (x : Ctx) (o r : Asn) (e : Expr) (okay odd : Prop) : Prop where
  ok : ∀ v, Expr.Ev M x o r e (.ok v) → (okay ∧ v = some (.bool false)) ∨ (¬ okay ∧ v = some (.bool true))
  yes : okay → Expr.Ev M x o r e (.ok (some (.bool false)))
  err : ∀ err, Expr.Ev M x o r e (.error err) → ¬ okay ∨ odd
  odd : odd → ∃ err, Expr.Ev M x o r e (.error err)
  some : ∃ res, Expr.Ev M x o r e res

theorem judged_of {r : Asn} {e : Expr} {okay : Prop} {f : Bool} (hf : f = true ↔ okay) (h : Told M x o r e f) : Judged M x o r e okay False := by
  cases f with
  | true =>
    have hk := hf.1 rfl
    exact ⟨fun v hv => .inl ⟨hk, by cases (h _).1 hv; rfl⟩, fun _ => (h _).2 rfl, fun _ he => (by cases (h _).1 he), False.elim, _, (h _).2 rfl⟩
  | false =>
    have hk : ¬ okay := fun hk => by simpa using hf.2 hk
    exact ⟨fun v hv => .inr ⟨hk, by rcases h.1 _ hv with h3 | ⟨_, h3⟩ <;> cases h3; rfl⟩, fun h => absurd h hk, fun _ _ => .inl hk, False.elim, h.2⟩

/-- **The guard lets the rows through or fails.**

意味: `guarded` は、どの行も `okay` なら行をそのまま渡し、`okay` でない行か `odd` の行があればエラーになりうる。 -/
theorem guarded_ev {s : Scan} {b : ColId} {e : Expr} {okay odd : Asn → Prop}
    (h : ∀ l, Scan.Ev M x o s (.ok l) → ∀ r ∈ l, Judged M x o r e (okay r) (odd r)) :
    (∀ l', Scan.Ev M x o (s.guarded b e) (.ok l') ↔ ∃ l, Scan.Ev M x o s (.ok l) ∧ (∀ r ∈ l, okay r) ∧ l' = l.map (passed s b)) ∧
    ((∃ err, Scan.Ev M x o (s.guarded b e) (.error err)) ↔ (∃ err, Scan.Ev M x o s (.error err)) ∨
      ∃ l, Scan.Ev M x o s (.ok l) ∧ ∃ r ∈ l, ¬ okay r ∨ odd r) := by
  let row (q : Asn × Value) : Asn := (q.1.with (.of [b] [q.2])).only (hd (s.head.all ++ [new b "bad" boolT])).ids
  have hrow : ∀ q, row q b = some q.2 := fun q => by
    show Asn.only _ _ b = _
    rw [only_of (i := b) (mem_ids_append.2 (.inr (mem_ids.2 ⟨new b "bad" boolT, by simp, rfl, rfl⟩)))]; simp [Asn.with, Asn.of]
  have hg : ∀ q res, Expr.Ev M x o (row q) (failIf (b + 2) (new b "bad" boolT)) res ↔ res = if q.2 = some (.bool true) then .error .manyRows else .ok none :=
    fun q res => failIf_ev (hrow q)
  -- what the first column may be
  have hv : ∀ l, Scan.Ev M x o s (.ok l) → ∀ r ∈ l, ∀ v, Expr.Ev M x o r e (.ok v) → (okay r ∧ v = some (.bool false)) ∨ (¬ okay r ∧ v = some (.bool true)) :=
    fun l hl r hr => (h l hl r hr).ok
  constructor
  · intro l'
    unfold Scan.guarded
    rw [plus_ok]
    constructor
    · rintro ⟨l1, h1, qs2, h2, h3, rfl⟩
      obtain ⟨l, h4, qs, rfl, h5, rfl⟩ := plus_ok.1 h1
      obtain ⟨gs, rfl, h6, rfl⟩ : ∃ gs : List ((Asn × Value) × Value), gs.map (·.1) = qs ∧ (∀ g ∈ gs, g.2 = none ∧ g.1.2 ≠ some (.bool true)) ∧
          qs2 = gs.map fun g => (row g.1, g.2) := by
        have h7 : Each (fun q (v : Value) => v = none ∧ (q : Asn × Value).2 ≠ some (.bool true)) (qs.map id) (qs2.map (·.2)) := by
          rw [List.map_id]
          have h8 : qs2.map (·.1) = qs.map row := h2
          have : Each (fun r v => Expr.Ev M x o r (failIf (b + 2) (new b "bad" boolT)) (.ok v)) (qs2.map (·.1)) (qs2.map (·.2)) := .of_map _ _ h3
          rw [h8, each_map_left] at this
          refine each_imp ?_ this
          intro q _ v _ hq
          have := (hg q _).1 hq
          by_cases ht : q.2 = some (.bool true)
          · simp [ht] at this
          · exact ⟨by simpa [ht] using this, ht⟩
        obtain ⟨gs, h9, h10, h11⟩ := each_pairs.1 h7
        refine ⟨gs, h9, h10, ?_⟩
        have h12 : qs2.map (·.1) = gs.map fun g => row g.1 := by rw [show qs2.map (·.1) = qs.map row from h2, ← h9, List.map_map]; rfl
        rw [← List.zip_unzip qs2, List.unzip_eq_map, h11, h12, List.zip_map']
      have hk : ∀ g ∈ gs, okay g.1.1 ∧ g.1.2 = some (.bool false) := fun g hg' => by
        have hm : g.1 ∈ gs.map (·.1) := List.mem_map_of_mem hg'
        rcases hv _ h4 g.1.1 (List.mem_map_of_mem hm) _ (h5 _ hm) with h7 | ⟨_, h7⟩
        · exact h7
        · exact absurd h7 (h6 g hg').2
      refine ⟨_, h4, ?_, ?_⟩
      · intro r hr
        simp only [List.map_map, List.mem_map, Function.comp] at hr
        obtain ⟨g, hg', rfl⟩ := hr
        exact (hk g hg').1
      · simp only [List.map_map]
        refine List.map_congr_left fun g hg' => ?_
        simp only [Function.comp, passed, row, (hk g hg').2, (h6 g hg').1]
        rfl
    · rintro ⟨l, h1, h2, rfl⟩
      refine ⟨l.map fun r => row (r, some (.bool false)), plus_ok.2 ⟨l, h1, l.map fun r => (r, some (.bool false)), by simp [List.map_map, Function.comp_def], ?_, by simp [List.map_map, Function.comp_def, row, new]⟩,
        l.map fun r => (row (r, some (.bool false)), none), by simp [List.map_map, Function.comp_def], ?_, ?_⟩
      · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro r hr
        exact (h l h1 r hr).yes (h2 r hr)
      · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro r _
        exact (hg _ _).2 (by simp)
      · simp only [List.map_map]; rfl
  · unfold Scan.guarded
    simp only [plus_err]
    constructor
    · rintro ⟨err, (h1 | ⟨l, h1, r, hr, h2⟩) | ⟨l1, h1, r, hr, h2⟩⟩
      · exact .inl ⟨_, h1⟩
      · exact .inr ⟨l, h1, r, hr, (h l h1 r hr).err _ h2⟩
      · obtain ⟨l, h4, qs, rfl, h5, rfl⟩ := plus_ok.1 h1
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        have h6 := (hg q _).1 h2
        by_cases ht : q.2 = some (.bool true)
        · refine .inr ⟨_, h4, q.1, List.mem_map_of_mem hq, .inl ?_⟩
          rcases hv _ h4 q.1 (List.mem_map_of_mem hq) _ (h5 q hq) with ⟨_, h7⟩ | ⟨h7, _⟩
          · rw [h7] at ht; simp at ht
          · exact h7
        · simp [ht] at h6
    · rintro (⟨err, h1⟩ | ⟨l, h1, r, hr, h2⟩)
      · exact ⟨err, .inl (.inl h1)⟩
      · -- every row has some outcome; the first column fails somewhere, or the guard does
        by_cases hall : ∃ r ∈ l, ∃ err, Expr.Ev M x o r e (.error err)
        · obtain ⟨r, hr, err, h3⟩ := hall
          exact ⟨err, .inl (.inr ⟨l, h1, r, hr, h3⟩)⟩
        · have : ∀ m : List Asn, (∀ r ∈ m, r ∈ l) → ∃ qs : List (Asn × Value), qs.map (·.1) = m ∧ ∀ q ∈ qs, Expr.Ev M x o q.1 e (.ok q.2) := by
            intro m hm
            induction m with
            | nil => exact ⟨[], rfl, by simp⟩
            | cons a m ih =>
              obtain ⟨qs, h3, h4⟩ := ih fun r hr => hm r (List.mem_cons_of_mem _ hr)
              have ha := hm a List.mem_cons_self
              obtain ⟨v, h6⟩ : ∃ v, Expr.Ev M x o a e (.ok v) := by
                obtain ⟨res, h6⟩ := (h l h1 a ha).some
                cases res with
                | ok v => exact ⟨v, h6⟩
                | error err => exact absurd ⟨a, ha, err, h6⟩ hall
              exact ⟨(a, v) :: qs, by rw [List.map_cons, h3], by simpa using ⟨h6, fun a b h => h4 (a, b) h⟩⟩
          have h2 : ¬ okay r := h2.resolve_right fun hx => hall ⟨r, hr, (h l h1 r hr).odd hx⟩
          obtain ⟨qs, h3, h4⟩ := this l fun _ h => h
          subst h3
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
          refine ⟨.manyRows, .inr ⟨_, plus_ok.2 ⟨_, h1, qs, rfl, h4, rfl⟩, row q, List.mem_map_of_mem hq, (hg q _).2 ?_⟩⟩
          rcases hv _ h1 q.1 hr _ (h4 q hq) with ⟨h5, _⟩ | ⟨_, h5⟩
          · exact absurd h5 h2
          · rw [h5]; rfl

/-! ## The limits of a table -/

theorem fits_none : ∀ {ls : List Limit} {us : List Value}, ls.all (· = {}) = true → fitsAll ls us = true
  | [], _, _ | _ :: _, [], _ => by simp [fitsAll]
  | l :: ls, u :: us, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [fitsAll, h.1, fits_none h.2, Bool.and_true]
    simp [Limit.fits]

/-- 意味: 走査 `s` の行 `r` が、書いてよい行であること。`when_` が TRUE なら、列 `vs` の値が制限に合う。 -/
def Fitting (M : Meaning) (x : Ctx) (o : Asn) (when_ : Expr) (vs : List Col) (ls : List Limit) (r : Asn) : Prop :=
  Expr.Ev M x o r when_ (.ok (some (.bool true))) → ∀ us, r.vals (vs.map (·.id)) = some us → fitsAll ls us = true

/-- 意味: `when_` の値が真偽値でも NULL でもない行。受け付けられた SQL では起こらない。 -/
def Odd (M : Meaning) (x : Ctx) (o : Asn) (when_ : Expr) (r : Asn) : Prop := ∃ v : Value, Expr.Ev M x o r when_ (.ok v) ∧ v.isBoolish = false

/-- 意味: `Scan.limited` は、書く行がどれも制限に合えば、行の列の値を変えずに渡し、合わない行があればエラーになる。`is` は、走査の列のどれか。 -/
theorem limited_all (hP : Helpers M) {s : Scan} {b : ColId} {when_ : Expr} {vs : List Col} {ls : List Limit}
    (hb : ∀ c ∈ s.head.all, c.id < b) (hq : Calm M when_)
    (hl : ∀ l ∈ ls, ((l.length.getD 0 : Nat) : Int) ≤ Core.int64Max)
    (h : ∀ l, Scan.Ev M x o s (.ok l) → ∀ r ∈ l, (∃ v : Value, Is M x o r when_ v) ∧ ∃ us, r.vals (vs.map (·.id)) = some us) :
    (∀ is : List ColId, (∀ i ∈ is, i ∈ s.head.ids) → ∀ us, (∃ l, Scan.Ev M x o (s.limited b when_ vs ls) (.ok l) ∧ l.mapM (Asn.vals · is) = some us) ↔
      ∃ l, Scan.Ev M x o s (.ok l) ∧ (∀ r ∈ l, Fitting M x o when_ vs ls r) ∧ l.mapM (Asn.vals · is) = some us) ∧
    ((∃ err, Scan.Ev M x o (s.limited b when_ vs ls) (.error err)) → (∃ err, Scan.Ev M x o s (.error err)) ∨
      ∃ l, Scan.Ev M x o s (.ok l) ∧ ∃ r ∈ l, ¬ Fitting M x o when_ vs ls r ∨ Odd M x o when_ r) ∧
    (((∃ err, Scan.Ev M x o s (.error err)) ∨ ∃ l, Scan.Ev M x o s (.ok l) ∧ ∃ r ∈ l, ¬ Fitting M x o when_ vs ls r) →
      ∃ err, Scan.Ev M x o (s.limited b when_ vs ls) (.error err)) := by
  by_cases hn : ls.all (· = {}) = true
  · have hf : ∀ r, Fitting M x o when_ vs ls r := fun r _ us _ => fits_none hn
    have he : s.limited b when_ vs ls = s := by simp only [Scan.limited, hn, ite_true]
    rw [he]
    refine ⟨fun _ _ us => by simp only [hf, implies_true, true_and], .inl, ?_⟩
    rintro (h | ⟨_, _, r, _, h⟩)
    · exact h
    · exact absurd (hf r) h
  · have hg := guarded_ev (M := M) (x := x) (o := o) (s := s) (b := b) (e := ifE boolT when_ (misfit (vs.zip ls)) no) (okay := Fitting M x o when_ vs ls)
      (odd := Odd M x o when_) (by
      intro l h1 r hr
      obtain ⟨⟨v, h3⟩, us, h4⟩ := h l h1 r hr
      have h3' : ∀ res, Expr.Ev M x o r when_ res ↔ res = .ok v := h3
      have hq' : ∀ a ∈ [when_, misfit (vs.zip ls), no], Calm M a := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hq, misfit_quiet hP _, quiet_lit⟩
      have ho : Odd M x o when_ r ↔ v.isBoolish = false :=
        ⟨fun ⟨u, hu, hu'⟩ => by cases (h3' _).1 hu; exact hu', fun hv => ⟨v, (h3' _).2 rfl, hv⟩⟩
      by_cases ht : v = some (.bool true)
      · have := judged_of (okay := Fitting M x o when_ vs ls r) (f := fitsAll ls us) (by simp only [Fitting, h3', ht, h4, Option.some.injEq, forall_eq', forall_const])
          (tells_if (t := boolT) h3 (by rw [ht]; rfl) hq' (by simpa [ht] using misfit_tells hP h4 hl))
        exact ⟨this.ok, this.yes, fun err he => (this.err err he).imp id False.elim, fun hx => (by rw [ho, ht] at hx; cases hx), this.some⟩
      · have hf : Fitting M x o when_ vs ls r := by
          simp only [Fitting, h3', Except.ok.injEq]
          exact fun h => absurd h.symm ht
        have hk := fun res => if_known (t := boolT) (a := misfit (vs.zip ls)) (b := no) (res := res) h3
        have hno : ∀ res, Expr.Ev M x o r no res ↔ res = .ok (some (.bool false)) := is_no
        simp only [ite_eq_right ht, hno, quiet_early hq', or_false] at hk
        refine ⟨fun v hv => .inl ⟨hf, ?_⟩, fun _ => (hk _).2 (.inl rfl), fun err he => .inr (ho.2 ?_), fun hx => ⟨_, (hk _).2 (.inr ⟨ho.1 hx, rfl⟩)⟩, _, (hk _).2 (.inl rfl)⟩
        · simpa using (hk _).1 hv
        · rcases (hk _).1 he with h | h
          · cases h
          · exact h.1)
    have he : s.limited b when_ vs ls = s.guarded b (ifE boolT when_ (misfit (vs.zip ls)) no) := by simp only [Scan.limited, hn]; rfl
    rw [he]
    refine ⟨fun is hi us => ?_, hg.2.1, fun h => hg.2.2 (h.imp id fun ⟨l, h1, r, hr, h2⟩ => ⟨l, h1, r, hr, .inl h2⟩)⟩
    simp only [hg.1]
    constructor
    · rintro ⟨_, ⟨l, h1, h2, rfl⟩, h3⟩
      refine ⟨l, h1, h2, ?_⟩
      rw [each_mapM, each_map_left] at h3
      exact each_mapM.2 (each_imp (fun r _ _ _ h => by rwa [vals_same (passed_same hb hi)] at h) h3)
    · rintro ⟨l, h1, h2, h3⟩
      refine ⟨_, ⟨l, h1, h2, rfl⟩, ?_⟩
      rw [each_mapM, each_map_left]
      exact each_imp (fun r _ _ _ h => by rwa [vals_same (passed_same hb hi)]) (each_mapM.1 h3)

/-- 意味: `Scan.limited` が渡す、列 `vs` の値。書く行がどれも制限に合えば、行の列の値を変えずに渡し、合わない行があればエラーになる。 -/
theorem limited_ev (hP : Helpers M) {s : Scan} {b : ColId} {when_ : Expr} {vs : List Col} {ls : List Limit}
    (hb : ∀ c ∈ s.head.all, c.id < b) (hs : ∀ c ∈ vs, c.id ∈ s.head.ids) (hq : Calm M when_)
    (hl : ∀ l ∈ ls, ((l.length.getD 0 : Nat) : Int) ≤ Core.int64Max)
    (h : ∀ l, Scan.Ev M x o s (.ok l) → ∀ r ∈ l, (∃ v : Value, Is M x o r when_ v) ∧ ∃ us, r.vals (vs.map (·.id)) = some us) :
    (∀ us, (∃ l, Scan.Ev M x o (s.limited b when_ vs ls) (.ok l) ∧ l.mapM (Asn.vals · (vs.map (·.id))) = some us) ↔
      ∃ l, Scan.Ev M x o s (.ok l) ∧ (∀ r ∈ l, Fitting M x o when_ vs ls r) ∧ l.mapM (Asn.vals · (vs.map (·.id))) = some us) ∧
    ((∃ err, Scan.Ev M x o (s.limited b when_ vs ls) (.error err)) → (∃ err, Scan.Ev M x o s (.error err)) ∨
      ∃ l, Scan.Ev M x o s (.ok l) ∧ ∃ r ∈ l, ¬ Fitting M x o when_ vs ls r ∨ Odd M x o when_ r) ∧
    (((∃ err, Scan.Ev M x o s (.error err)) ∨ ∃ l, Scan.Ev M x o s (.ok l) ∧ ∃ r ∈ l, ¬ Fitting M x o when_ vs ls r) →
      ∃ err, Scan.Ev M x o (s.limited b when_ vs ls) (.error err)) :=
  have h1 := limited_all hP hb hq hl h
  ⟨h1.1 _ (by simpa using hs), h1.2⟩

end Flowtract.GoogleSql.Tree

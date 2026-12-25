import Flowtract.GoogleSql.Tree.Script.ActsNode

/-!
# Flowtract.GoogleSql.Tree.Script.Last — the third query of a MERGE

It takes the rows of the table no clause changes and the rows the clauses write, and fails if a clause changes a row of the table
that has several rows in the join (`last_agree`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

variable {M : Meaning} {T : Tables} {t : Target} {x : Ctx} {o : Asn} {δ : Type}

/-- One value for each member of a list. -/
theorem pick_values {l : List δ} {P : δ → Value → Prop} (h : ∀ a ∈ l, ∃ v, P a v) : ∃ f : δ → Value, ∀ a ∈ l, P a (f a) := by
  classical
  refine ⟨fun a => if h : ∃ v, P a v then Classical.choose h else none, fun a ha => ?_⟩
  simp only [dite_eq_left (h a ha)]
  exact Classical.choose_spec (h a ha)

/-! ## Scans that cannot fail -/

/-- 意味: 走査 `s` が、エラーにならず、`ps` のそれぞれから作った行 `f p` を、どれかの順に渡すこと。 -/
def RowsRun (M : Meaning) (x : Ctx) (o : Asn) (s : Scan) (ps : List δ) (f : δ → Asn) : Prop :=
  ∀ res, Scan.Ev M x o s res ↔ ∃ qs : List δ, qs.Perm ps ∧ res = .ok (qs.map f)

theorem rows_table {h : Head} {n a : String} {is : List Nat} {R : List (List Value)} (hT : ∀ r, x.tables n r ↔ r = .ok (R.map store))
    {ps : List δ} {row g : δ → List Value} (hR : R.Perm (ps.map row)) (hg : ∀ p ∈ ps, (h.at is).mapM (store (row p)) = some (g p)) :
    RowsRun M x o (.table h n a is) ps fun p => .of h.ids (g p) := by
  intro res
  cases res with
  | error e => exact ⟨fun h => absurd h (stored_err hT), fun ⟨_, _, h⟩ => by cases h⟩
  | ok l =>
    have h1 : ∀ r ∈ R, (h.at is).mapM (store r) = some (((h.at is).mapM (store r)).getD []) := fun r hr => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hR.mem_iff.1 hr)
      rw [hg p hp]; rfl
    rw [stored_ok hT h1]
    have h2 : (R.map fun r => Asn.of h.ids (((h.at is).mapM (store r)).getD [])).Perm (ps.map fun p => .of h.ids (g p)) := by
      refine (hR.map _).trans ?_
      rw [List.map_map]
      refine List.Perm.of_eq (List.map_congr_left fun p hp => ?_)
      simp only [Function.comp, hg p hp, Option.getD_some]
    constructor
    · intro h3
      obtain ⟨qs, h4, rfl⟩ := shuffle_map (h3.trans h2)
      exact ⟨qs, h4, rfl⟩
    · rintro ⟨qs, h3, h4⟩
      cases h4
      exact (h3.map _).trans h2.symm

theorem rows_plus {s : Scan} {ps : List δ} {f : δ → Asn} (hs : RowsRun M x o s ps f) {c : Col} {e : Expr} {v : δ → Value} (he : ∀ p ∈ ps, Is M x o (f p) e (v p)) :
    RowsRun M x o (s.plus [(c, e)]) ps fun p => ((f p).with (.of [c.id] [v p])).only (hd (s.head.all ++ [c])).ids := by
  intro res
  have h0 : ∀ l, Scan.Ev M x o s (.ok l) ↔ _ := fun l => hs (.ok l)
  cases res with
  | error err =>
    rw [plus_err]
    constructor
    · rintro (h | ⟨l, h1, r, h2, h3⟩)
      · obtain ⟨_, _, h⟩ := (hs _).1 h; cases h
      · obtain ⟨qs, h4, h5⟩ := (h0 l).1 h1
        cases h5
        obtain ⟨p, h6, rfl⟩ := List.mem_map.1 h2
        cases (he p (h4.mem_iff.1 h6) _).1 h3
    · rintro ⟨_, _, h⟩; cases h
  | ok l' =>
    rw [plus_each]
    constructor
    · rintro ⟨l, h1, h2⟩
      obtain ⟨qs, h4, h5⟩ := (h0 l).1 h1
      cases h5
      refine ⟨qs, h4, congrArg _ ((each_fun fun p hp r => ?_).1 h2)⟩
      constructor
      · rintro ⟨u, h6, rfl⟩; cases (he p (h4.mem_iff.1 hp) _).1 h6; rfl
      · rintro rfl; exact ⟨_, (he p (h4.mem_iff.1 hp) _).2 rfl, rfl⟩
    · rintro ⟨qs, h1, h2⟩
      cases h2
      exact ⟨_, (h0 _).2 ⟨qs, h1, rfl⟩, each_maps fun p hp => ⟨_, (he p (h1.mem_iff.1 hp) _).2 rfl, rfl⟩⟩

theorem rows_filter {s : Scan} {ps : List δ} {f : δ → Asn} (hs : RowsRun M x o s ps f) {cs : List Col} {e : Expr} {k : δ → Bool}
    (he : ∀ p ∈ ps, Is M x o (f p) e (some (.bool (k p)))) : RowsRun M x o (.filter (hd cs) s e) (ps.filter k) fun p => (f p).only (hd cs).ids := by
  intro res
  have h0 : ∀ l, Scan.Ev M x o s (.ok l) ↔ _ := fun l => hs (.ok l)
  have h1 : ∀ qs : List δ, held (qs.map f) (qs.map fun p => some (.bool (k p))) = (qs.filter k).map f := fun qs => by
    rw [held_map]; congr 1; exact List.filter_congr fun p _ => by simp
  cases res with
  | error err =>
    rw [filter_err]
    constructor
    · rintro (h | ⟨l, h1, r, h2, h3⟩)
      · obtain ⟨_, _, h⟩ := (hs _).1 h; cases h
      · obtain ⟨qs, h4, h5⟩ := (h0 l).1 h1
        cases h5
        obtain ⟨p, h6, rfl⟩ := List.mem_map.1 h2
        cases (he p (h4.mem_iff.1 h6) _).1 h3
    · rintro ⟨_, _, h⟩; cases h
  | ok l' =>
    rw [filter_ok]
    constructor
    · rintro ⟨l, vs, h2, h3, rfl⟩
      obtain ⟨qs, h4, h5⟩ := (h0 l).1 h2
      cases h5
      have h6 := (each_fun (g := fun p => some (.bool (k p))) fun p hp v => (he p (h4.mem_iff.1 hp) (.ok v)).trans (by simp)).1 h3
      subst h6
      rw [h1, List.map_map]
      exact ⟨_, h4.filter k, rfl⟩
    · rintro ⟨qs, h2, h3⟩
      cases h3
      have h4 : (qs ++ ps.filter fun p => !k p).Perm ps := (h2.append_right _).trans (List.filter_append_perm k ps)
      have h5 : (qs ++ ps.filter fun p => !k p).filter k = qs := by
        rw [List.filter_append, List.filter_eq_self.2 fun p hp => (List.mem_filter.1 (h2.mem_iff.1 hp)).2, List.filter_filter]
        simp
      refine ⟨_, _, (h0 _).2 ⟨_, h4, rfl⟩, (each_fun (g := fun p => some (.bool (k p))) fun p hp v => (he p (h4.mem_iff.1 hp) (.ok v)).trans (by simp)).2 rfl, ?_⟩
      rw [h1, h5, List.map_map]; rfl

theorem rows_gives {s : Scan} {ps : List δ} {f : δ → Asn} (hs : RowsRun M x o s ps f) {cs : List Col} {g : δ → List Value}
    (hg : ∀ p ∈ ps, (f p).vals ((kept cs).map (·.id)) = some (g p)) {vs : List (List Value)} : Gives M x o s cs vs ↔ vs.Perm (ps.map g) := by
  constructor
  · rintro ⟨l, h1, h2⟩
    obtain ⟨qs, h3, h4⟩ := (hs _).1 h1
    cases h4
    rw [mapM_fun fun p hp => hg p (h3.mem_iff.1 hp)] at h2
    exact h2 ▸ h3.map _
  · intro h
    obtain ⟨qs, h3, rfl⟩ := shuffle_map h
    exact ⟨_, (hs _).2 ⟨qs, h3, rfl⟩, (mapM_fun fun p hp => hg p (h3.mem_iff.1 hp)).2 rfl⟩

/-! ## Subqueries over such scans -/

theorem exists_is {r p : Asn} {ty : Ty} {ps : List (Col × Bool)} {s : Scan} (hp : ∀ q, Params o r ps q ↔ q = p) {ds : List δ} {f : δ → Asn}
    (hs : RowsRun M x p s ds f) : Is M x o r (.subquery ty "EXISTS" ps none s) (some (.bool !ds.isEmpty)) := by
  have he : ∀ {qs : List δ}, qs.Perm ds → (qs.map f).isEmpty = ds.isEmpty := fun h => by
    have := h.length_eq
    rw [Bool.eq_iff_iff]; simp only [List.isEmpty_iff, ← List.length_eq_zero_iff, List.length_map, this]
  intro res
  constructor
  · intro hr
    generalize hk : ("EXISTS" : String) = k at hr
    generalize hi : (none : Option Expr) = i at hr
    cases hr with
    | «exists» h1 h2 =>
      rw [(hp _).1 h1] at h2
      obtain ⟨qs, h3, h4⟩ := (hs _).1 h2
      cases h4; rw [he h3]
    | subErr h1 h2 =>
      rw [(hp _).1 h1] at h2
      obtain ⟨_, _, h⟩ := (hs _).1 h2; cases h
    | scalarNone | scalarOne | scalarMany | array | arrayMany => simp at hk
    | «in» | inNone | inErr => cases hi
  · rintro rfl
    rw [← he (.refl _)]
    exact .exists ((hp _).2 rfl) ((hs _).2 ⟨_, .refl _, rfl⟩)

/-- 意味: 1 行以下ならいつも決まった値、2 行以上ならいつもエラー。 -/
theorem scalar_res {r p : Asn} {ty : Ty} {ps : List (Col × Bool)} {s : Scan} (hp : ∀ q, Params o r ps q ↔ q = p) {ds : List δ} {f : δ → Asn}
    (hs : RowsRun M x p s ds f) (hv : ∀ d ∈ ds, ∃ v, (f d).vals s.head.ids = some [v]) :
    if 2 ≤ ds.length then ∀ res, Expr.Ev M x o r (.subquery ty "SCALAR" ps none s) res ↔ res = .error .manyRows
    else ∃ v, Is M x o r (.subquery ty "SCALAR" ps none s) v := by
  have hinv : ∀ res, Expr.Ev M x o r (.subquery ty "SCALAR" ps none s) res → ∃ qs : List δ, qs.Perm ds ∧ match qs with
      | [] => res = .ok none
      | [d] => ∃ v, (f d).vals s.head.ids = some [v] ∧ res = .ok v
      | _ => res = .error .manyRows := by
    intro res hr
    generalize hk : ("SCALAR" : String) = k at hr
    generalize hi : (none : Option Expr) = i at hr
    cases hr with
    | scalarNone h1 h2 =>
      rw [(hp _).1 h1] at h2
      obtain ⟨qs, h3, h4⟩ := (hs _).1 h2
      simp only [Except.ok.injEq] at h4
      have := List.map_eq_nil_iff.1 h4.symm
      subst this
      exact ⟨[], h3, rfl⟩
    | scalarOne h1 h2 h5 =>
      rw [(hp _).1 h1] at h2
      obtain ⟨qs, h3, h4⟩ := (hs _).1 h2
      simp only [Except.ok.injEq] at h4
      match qs, h4 with
      | [d], h4 => cases h4; exact ⟨[d], h3, _, h5, rfl⟩
    | scalarMany h1 h2 =>
      rw [(hp _).1 h1] at h2
      obtain ⟨qs, h3, h4⟩ := (hs _).1 h2
      simp only [Except.ok.injEq] at h4
      match qs, h4 with
      | d :: d' :: qs, h4 => exact ⟨d :: d' :: qs, h3, rfl⟩
    | subErr h1 h2 =>
      rw [(hp _).1 h1] at h2
      obtain ⟨_, _, h⟩ := (hs _).1 h2; cases h
    | «exists» | array | arrayMany => simp at hk
    | «in» | inNone | inErr => cases hi
  have hself := (hs _).2 ⟨ds, .refl _, rfl⟩
  match ds, hinv, hself, hv with
  | [], hinv, hself, _ =>
    refine ⟨none, fun res => ⟨fun h => ?_, fun h => h ▸ .scalarNone ((hp _).2 rfl) hself⟩⟩
    obtain ⟨qs, h1, h2⟩ := hinv res h
    cases h1.eq_nil; exact h2
  | [d], hinv, hself, hv =>
    obtain ⟨v, h3⟩ := hv d List.mem_cons_self
    refine ⟨v, fun res => ⟨fun h => ?_, fun h => h ▸ .scalarOne ((hp _).2 rfl) hself h3⟩⟩
    obtain ⟨qs, h1, h2⟩ := hinv res h
    cases List.perm_singleton.1 h1
    obtain ⟨u, h4, rfl⟩ := h2
    rw [h3] at h4; cases h4; rfl
  | d :: d' :: ds, hinv, hself, _ =>
    rw [ite_eq_left (by simp)]
    refine fun res => ⟨fun h => ?_, fun h => h ▸ .scalarMany ((hp _).2 rfl) hself⟩
    obtain ⟨qs, h1, h2⟩ := hinv res h
    match qs, h1.length_eq, h2 with
    | _ :: _ :: _, _, h2 => exact h2

/-! ## The rows of the second query, read back -/

/-- 意味: 2 番目の問い合わせの結果の 1 行。テーブルの行の番号、当てはまる句の番号、新しい値。 -/
abbrev Line := Option Nat × Nat × List Value

def Line.vals (a : Line) : List Value := (a.1.map fun (i : Nat) => .int (i + 1)) :: some (.int a.2.1) :: a.2.2

/-- 意味: 句が当てはまるテーブルの行に、結合の結果の行が複数あること。 -/
def Line.Bad (ls : List Line) (a : Line) : Prop := a.2.1 ≠ 0 ∧ a.1.isSome = true ∧ 2 ≤ (ls.filter (·.1 = a.1)).length

theorem same_label {l : Option Nat} {i : Nat} : sameValue (l.map fun (i : Nat) => .int (i + 1)) (some (.int (i + 1))) = decide (l = some i) := by
  cases l with
  | none => simp [same_none]
  | some j =>
    simp only [Option.map_some, same_int, Option.some.injEq]
    exact decide_eq_decide.2 ⟨fun h => by omega, fun h => by omega⟩

theorem same_labels {l l' : Option Nat} : sameValue (l.map fun (i : Nat) => .int (i + 1)) (l'.map fun (i : Nat) => .int (i + 1)) =
    decide (l = l' ∧ l'.isSome = true) := by
  cases l' with
  | none => simp [none_same]
  | some i => rw [Option.map_some, same_label]; simp

theorem whole_label {l : Option Nat} : Whole (l.map fun (i : Nat) => .int (i + 1)) := by
  cases l
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

theorem quiet_case (hP : Helpers M) {ty : Ty} {a d : Expr} {ws : List (Expr × Expr)} (ha : Calm M a) (hd : Calm M d) (hw : ∀ w ∈ ws, Calm M w.1 ∧ Calm M w.2) :
    Calm M (caseE ty a ws d) := by
  unfold caseE
  split
  · exact hd
  · refine quiet_call (hP.apart _ (by simp)) ?_
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false]
    rintro _ (rfl | ⟨w, h, rfl | rfl⟩ | rfl)
    · exact ha
    · exact (hw w h).1
    · exact (hw w h).2
    · exact hd

/-- 意味: 比べる値が 1 つの CASE。 -/
theorem is_case1 {ty : Ty} {a w e d : Expr} {v u y : Value} {r : Asn} (hx : Is M x o r a v) (hv : Whole v) (ha : Calm M a) (hd : Calm M d) (hw : Is M x o r w u)
    (hu : Whole u) (hq : Calm M w) (he : Calm M e) (h : Is M x o r (if sameValue v u then e else d) y) : Is M x o r (caseE ty a [(w, e)] d) y :=
  is_case (ws := [(w, u, e)]) hx hv ha hd (by simpa using ⟨hw, hu, hq⟩) (by simpa using he) (by simpa [branch] using h)

section
variable {b : ColId} {acts : String} {ls : List Line} {A : List (List Value)}

/-- 意味: 句が当てはまるかどうかの列。 -/
theorem kept_flag (hP : Helpers M) (hA : A.Perm (ls.map Line.vals)) (hT : ∀ r, x.tables acts r ↔ r = .ok (A.map store)) {r : Asn} {i : Nat}
    (hr : r b = some (some (.int (i + 1)))) :
    Is M x o r (.subquery boolT "EXISTS" [((mergeCols b t).row, false)] none
      (.filter (hd [(mergeCols b t).other]) (.table ⟨[(mergeCols b t).other, (mergeCols b t).otherAct], false, false⟩ acts "" [0, 1])
        (caseE boolT (at_ (mergeCols b t).other) [(out (mergeCols b t).row, caseE boolT (at_ (mergeCols b t).otherAct) [(num 0, no)] yes)] no)))
      (some (.bool (ls.any fun a => decide (a.1 = some i) && decide (a.2.1 ≠ 0)))) := by
  let k := mergeCols b t
  have hp : ∀ q, Params o r [(k.row, false)] q ↔ q = .of [b] [some (.int (i + 1))] := fun q => by
    have hr' : r k.row.id = some (some (.int (i + 1))) := hr
    simp only [Params, List.mapM_cons, List.mapM_nil, hr']
    simp; rfl
  have h1 : RowsRun M x (.of [b] [some (.int (i + 1))]) (.table ⟨[k.other, k.otherAct], false, false⟩ acts "" [0, 1]) ls
      fun a => .of [b + 4, b + 5] [a.1.map fun (i : Nat) => .int (i + 1), some (.int a.2.1)] :=
    rows_table hT hA fun a _ => rfl
  have h2 := rows_filter (cs := [k.other]) (e := caseE boolT (at_ k.other) [(out k.row, caseE boolT (at_ k.otherAct) [(num 0, no)] yes)] no)
    (k := fun a => decide (a.1 = some i) && decide (a.2.1 ≠ 0)) h1 (fun a _ => by
      have ho : (Asn.of [b + 4, b + 5] [a.1.map fun (i : Nat) => .int (i + 1), some (.int a.2.1)]) k.other.id = some (a.1.map fun (i : Nat) => .int (i + 1)) := by
        show Asn.of _ _ (b + 4) = _; simp [Asn.of]
      have ha : (Asn.of [b + 4, b + 5] [a.1.map fun (i : Nat) => .int (i + 1), some (.int a.2.1)]) k.otherAct.id = some (some (.int a.2.1)) := by
        show Asn.of _ _ (b + 5) = _
        have : b + 5 ≠ b + 4 := fun h => absurd (Nat.add_left_cancel h) (by decide)
        simp [Asn.of]
      have hq : Calm M (caseE boolT (at_ k.otherAct) [(num 0, no)] yes) := quiet_case hP quiet_col quiet_lit (by simpa using ⟨quiet_lit, quiet_lit⟩)
      refine is_case1 (is_at ho) whole_label quiet_col quiet_lit (is_out (c := k.row) (v := some (.int (i + 1))) (by show Asn.of [b] _ b = _; simp [Asn.of]))
        (.inr ⟨_, rfl⟩) quiet_col hq ?_
      rw [same_label]
      by_cases h : a.1 = some i
      · simp only [decide_eq_true h, ite_true, Bool.true_and]
        refine is_case1 (is_at ha) (.inr ⟨_, rfl⟩) quiet_col quiet_lit (is_num 0) (.inr ⟨_, rfl⟩) quiet_lit quiet_lit ?_
        rw [same_int]
        by_cases h0 : a.2.1 = 0
        · simpa [h0] using is_no
        · have : ¬ (a.2.1 : Int) = (0 : Nat) := by omega
          simpa [h0, this] using is_yes
      · simpa [h] using is_no)
  have h3 := exists_is (ty := boolT) hp h2
  have h4 : (!(ls.filter fun a => decide (a.1 = some i) && decide (a.2.1 ≠ 0)).isEmpty) = ls.any fun a => decide (a.1 = some i) && decide (a.2.1 ≠ 0) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.mem_filter, List.any_eq_true]
  rwa [h4] at h3

/-- 意味: 複数の組を見つける列。 -/
theorem guard_res (hP : Helpers M) (hA : A.Perm (ls.map Line.vals)) (hT : ∀ r, x.tables acts r ↔ r = .ok (A.map store)) {r : Asn} {a : Line}
    (hr : r b = some (a.1.map fun (i : Nat) => .int (i + 1))) (hr' : r (b + 3) = some (some (.int a.2.1))) :
    let e : Expr := .subquery intT "SCALAR" [((mergeCols b t).row, false), ((mergeCols b t).act, false)] none
      (.filter (hd [(mergeCols b t).other]) (.table ⟨[(mergeCols b t).other], false, false⟩ acts "" [0])
        (caseE boolT (out (mergeCols b t).act) [(num 0, no)] (caseE boolT (at_ (mergeCols b t).other) [(out (mergeCols b t).row, yes)] no)))
    (a.Bad ls → ∀ res, Expr.Ev M x o r e res ↔ res = .error .manyRows) ∧ (¬ a.Bad ls → ∃ v, Is M x o r e v) := by
  intro e
  let k := mergeCols b t
  let p : Asn := .of [b, b + 3] [a.1.map fun (i : Nat) => .int (i + 1), some (.int a.2.1)]
  have hne : b + 3 ≠ b := Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))
  have hp : ∀ q, Params o r [(k.row, false), (k.act, false)] q ↔ q = p := fun q => by
    have h1 : r k.row.id = _ := hr
    have h2 : r k.act.id = _ := hr'
    simp only [Params, List.mapM_cons, List.mapM_nil, h1, h2]
    simp; rfl
  have h1 : RowsRun M x p (.table ⟨[k.other], false, false⟩ acts "" [0]) ls fun a => .of [b + 4] [a.1.map fun (i : Nat) => .int (i + 1)] :=
    rows_table hT hA fun a _ => rfl
  have h2 := rows_filter (cs := [k.other]) (e := caseE boolT (out k.act) [(num 0, no)] (caseE boolT (at_ k.other) [(out k.row, yes)] no))
    (k := fun a' : Line => decide (a.2.1 ≠ 0) && decide (a'.1 = a.1 ∧ a.1.isSome = true)) h1 (fun a' _ => by
      have ho : (Asn.of [b + 4] [a'.1.map fun (i : Nat) => .int (i + 1)]) k.other.id = some (a'.1.map fun (i : Nat) => .int (i + 1)) := by
        show Asn.of _ _ (b + 4) = _; simp [Asn.of]
      have hp1 : p k.row.id = some (a.1.map fun (i : Nat) => .int (i + 1)) := by show Asn.of _ _ b = _; simp [Asn.of]
      have hp2 : p k.act.id = some (some (.int a.2.1)) := by show Asn.of _ _ (b + 3) = _; simp [Asn.of]
      have hq : Calm M (caseE boolT (at_ k.other) [(out k.row, yes)] no) := quiet_case hP quiet_col quiet_lit (by simpa using ⟨quiet_col, quiet_lit⟩)
      refine is_case1 (is_out hp2) (.inr ⟨_, rfl⟩) quiet_col hq (is_num 0) (.inr ⟨_, rfl⟩) quiet_lit quiet_lit ?_
      rw [same_int]
      by_cases h0 : a.2.1 = 0
      · simpa [h0] using is_no
      · have : ¬ (a.2.1 : Int) = (0 : Nat) := by omega
        simp only [this, decide_false, Bool.false_eq_true, ite_false, ne_eq, h0, not_false_eq_true, decide_true, Bool.true_and]
        refine is_case1 (is_at ho) whole_label quiet_col quiet_lit (is_out hp1) whole_label quiet_col quiet_lit ?_
        rw [same_labels]
        by_cases h : a'.1 = a.1 ∧ a.1.isSome = true
        · simpa only [h, and_self, decide_true, ite_true] using is_yes
        · simpa only [h, decide_false, Bool.false_eq_true, ite_false] using is_no)
  have h3 := scalar_res (ty := intT) hp h2 (fun a' _ => by
    refine ⟨a'.1.map fun (i : Nat) => .int (i + 1), ?_⟩
    show Asn.vals (Asn.only [b + 4] _) [b + 4] = _
    simp [Asn.vals, Asn.only, Asn.of])
  have h4 : 2 ≤ (ls.filter fun a' : Line => decide (a.2.1 ≠ 0) && decide (a'.1 = a.1 ∧ a.1.isSome = true)).length ↔ a.Bad ls := by
    unfold Line.Bad
    have hf : ∀ l : List Line, l.filter (fun _ => false) = [] := fun l => List.filter_eq_nil_iff.2 (by simp)
    by_cases h0 : a.2.1 = 0
    · simp [h0, hf]
    · by_cases h5 : a.1.isSome = true
      · simp [h0, h5]
      · simp [h0, h5, hf]
  constructor
  · intro hb; rwa [ite_eq_left (h4.2 hb)] at h3
  · intro hb; rwa [ite_eq_right (fun h => hb (h4.1 h))] at h3

/-- 意味: どの句も当てはまらないテーブルの行。 -/
def keeps (ls : List Line) (q : Asn × Nat) : Bool := !ls.any fun a => decide (a.1 = some q.2) && decide (a.2.1 ≠ 0)

theorem kept_gives (hP : Helpers M) (ht : t.Sound) (hb : ∀ i ∈ t.ids, i < b) {old : String} {ts : List (Asn × Nat)} (hts : ∀ q ∈ ts, t.Has q.1)
    {R : List (List Value)} (hR : R.Perm (ts.map t.row)) (hO : ∀ r, x.tables old r ↔ r = .ok (R.map store)) (hA : A.Perm (ls.map Line.vals))
    (hT : ∀ r, x.tables acts r ↔ r = .ok (A.map store)) :
    (∀ e, ¬ Scan.Ev M x o (keptScan (mergeCols b t) t old acts) (.error e)) ∧
    ∀ vs, Gives M x o (keptScan (mergeCols b t) t old acts) t.cols vs ↔ vs.Perm ((ts.filter (keeps ls)).map fun q => t.val q.1) := by
  let k := mergeCols b t
  have hka : AllKept (t.cols ++ [k.row]) := fun c hc => by
    rcases List.mem_append.1 hc with h | h
    · exact ht.types c h
    · cases List.mem_singleton.1 h; rfl
  have hids : Head.ids ⟨t.cols ++ [k.row], false, false⟩ = t.ids ++ [b] := (ids_snoc (c := k.row) rfl).trans (by rw [ht.types.ids]; rfl)
  have hlen : (t.cols ++ [k.row]).length = t.cols.length + 1 := by simp
  have h1 := rows_table (M := M) (o := o) (h := ⟨t.cols ++ [k.row], false, false⟩) (a := "") (is := List.range (t.cols.length + 1)) (row := t.row) (g := t.row) hO hR fun q hq => by
    rw [← hlen, at_all hka, hlen, ← ht.row_length (a := q) (by obtain ⟨v, h, _⟩ := hts q hq; simp [h])]
    exact store_range
  rw [hids] at h1
  have hrow : ∀ q ∈ ts, (Asn.of (t.ids ++ [b]) (t.row q)) b = some (some (.int (q.2 + 1))) := fun q hq => by
    have : b ∉ t.ids := fun h => Nat.lt_irrefl _ (hb b h)
    rw [Target.row, of_snoc (hts q hq).length]; simp [this]
  have h2 := rows_plus (c := k.flag) h1 fun q hq => kept_flag (t := t) (o := o) hP hA hT (hrow q hq)
  have h3 := rows_filter (cs := t.cols) (e := ifE boolT (at_ k.flag) no yes) (k := keeps ls) h2 fun q hq => by
    refine is_if (v := some (.bool (ls.any fun a => decide (a.1 = some q.2) && decide (a.2.1 ≠ 0)))) (is_at ?_) rfl quiet_bools ?_
    · rw [only_of (mem_ids_append.2 (.inr (mem_ids.2 ⟨k.flag, by simp, rfl, rfl⟩)))]
      simp [Asn.with, Asn.of]
    · unfold keeps
      cases ls.any fun a => decide (a.1 = some q.2) && decide (a.2.1 ≠ 0)
      · exact is_yes
      · exact is_no
  refine ⟨fun e h => ?_, fun vs => rows_gives h3 fun q hq => ?_⟩
  · obtain ⟨_, _, h⟩ := (h3 _).1 h; cases h
  · have hq := (List.mem_filter.1 hq).1
    rw [ht.types.kept, ht.types.ids]
    show Asn.vals (Asn.only t.ids _) t.ids = _
    rw [vals_same (r' := .of (t.ids ++ [b]) (t.row q)) fun i hi => ?_]
    · have := vals_of (is := t.ids ++ [b]) (vs := t.row q) (List.nodup_append.2 ⟨ht.nodup, by simp, by
        intro i hi j hj; rw [List.mem_singleton.1 hj]; exact Nat.ne_of_lt (hb i hi)⟩) (by simp [Target.row, (hts q hq).length])
      rw [vals_append] at this
      obtain ⟨u, h4, h5⟩ := Option.bind_eq_some_iff.1 this
      obtain ⟨w, _, h6⟩ := Option.map_eq_some_iff.1 h5
      rw [h4]
      exact congrArg some (List.append_inj h6 (by rw [vals_length h4, (hts q hq).length])).1
    · rw [only_of hi, only_of (mem_ids_append.2 (.inl (by
        show i ∈ Head.ids ⟨t.cols ++ [k.row], false, false⟩
        rw [hids]; exact List.mem_append_left _ hi))), with_other]
      intro h
      have : i = b + 6 := List.mem_singleton.1 h
      exact absurd (hb i hi) (by rw [this]; exact Nat.not_lt.2 (Nat.le_add_right _ _))

theorem written_gives (hP : Helpers M) (ht : t.Sound) {cs : List Clause} (hl : ∀ a ∈ ls, a.2.2.length = t.cols.length) (hA : A.Perm (ls.map Line.vals))
    (hT : ∀ r, x.tables acts r ↔ r = .ok (A.map store)) :
    ((∀ a ∈ ls, ¬ a.Bad ls) → (∀ e, ¬ Scan.Ev M x o (writtenScan (mergeCols b t) t acts cs) (.error e)) ∧
      ∀ vs, Gives M x o (writtenScan (mergeCols b t) t acts cs) (mergeCols b t).vals vs ↔ vs.Perm ((ls.filter fun a => (written cs a.2.1).isSome).map (·.2.2))) ∧
    ((∃ a ∈ ls, a.Bad ls) → (∀ l, ¬ Scan.Ev M x o (writtenScan (mergeCols b t) t acts cs) (.ok l)) ∧
      ∃ e, Scan.Ev M x o (writtenScan (mergeCols b t) t acts cs) (.error e)) := by
  let k := mergeCols b t
  have hk : AllKept k.vals := fresh_kept ht.types
  have hka : AllKept (k.row :: k.act :: k.vals) := by
    intro c hc; rcases List.mem_cons.1 hc with rfl | hc; rfl
    rcases List.mem_cons.1 hc with rfl | hc; rfl; exact hk c hc
  have hids : Head.ids ⟨k.row :: k.act :: k.vals, false, false⟩ = b :: (b + 3) :: k.vals.map (·.id) := hka.ids
  have hvl : k.vals.length = t.cols.length := fresh_length
  have hval : ∀ i ∈ k.vals.map (·.id), b + 7 ≤ i ∧ i < k.next := fun i hi => by
    obtain ⟨d, h1, rfl⟩ := List.mem_map.1 hi; exact (mem_fresh h1).1
  have hnb : b ∉ k.vals.map (·.id) := fun h => absurd (hval _ h).1 (Nat.not_le.2 (Nat.lt_add_of_pos_right (by decide)))
  have hna : b + 3 ∉ k.vals.map (·.id) := fun h => absurd (hval _ h).1 (Nat.not_le.2 (Nat.add_lt_add_left (by decide) b))
  have hlen : (k.row :: k.act :: k.vals).length = t.cols.length + 2 := by simp [hvl]
  have hal : ∀ a ∈ ls, a.vals.length = t.cols.length + 2 := fun a ha => by simp [Line.vals, hl a ha]
  let g : Expr := .subquery intT "SCALAR" [(k.row, false), (k.act, false)] none
      (.filter (hd [k.other]) (.table ⟨[k.other], false, false⟩ acts "" [0])
        (caseE boolT (out k.act) [(num 0, no)] (caseE boolT (at_ k.other) [(out k.row, yes)] no)))
  let G : Col := new (k.next + 1) "guard" intT
  have hw : writtenScan k t acts cs = .filter (hd k.vals) (Scan.plus (.table ⟨k.row :: k.act :: k.vals, false, false⟩ acts "" (List.range (t.cols.length + 2))) [(G, g)]) (writesExpr k cs) := rfl
  have h1 := rows_table (M := M) (o := o) (h := ⟨k.row :: k.act :: k.vals, false, false⟩) (a := "") (is := List.range (t.cols.length + 2)) (g := Line.vals) hT hA fun a ha => by
    rw [← hlen, at_all hka, hlen, ← hal a ha]
    exact store_range
  rw [hids] at h1
  have hr1 : ∀ a : Line, (Asn.of (b :: (b + 3) :: k.vals.map (·.id)) a.vals) b = some (a.1.map fun (i : Nat) => .int (i + 1)) := fun a => by simp [Line.vals, Asn.of]
  have hr2 : ∀ a : Line, (Asn.of (b :: (b + 3) :: k.vals.map (·.id)) a.vals) (b + 3) = some (some (.int a.2.1)) := fun a => by simp [Line.vals, Asn.of]
  have hg := fun a : Line => guard_res (t := t) (o := o) hP hA hT (hr1 a) (hr2 a)
  change ((∀ a ∈ ls, ¬ a.Bad ls) → (∀ e, ¬ Scan.Ev M x o (writtenScan k t acts cs) (.error e)) ∧
      ∀ vs, Gives M x o (writtenScan k t acts cs) k.vals vs ↔ _) ∧ (_ → (∀ l, ¬ Scan.Ev M x o (writtenScan k t acts cs) (.ok l)) ∧ ∃ e, Scan.Ev M x o (writtenScan k t acts cs) (.error e))
  rw [hw]
  constructor
  · intro hbad
    obtain ⟨v, hv⟩ : ∃ v : Line → Value, ∀ a ∈ ls, Is M x o (.of (b :: (b + 3) :: k.vals.map (·.id)) a.vals) g (v a) := by
      exact pick_values fun a ha => (hg a).2 (hbad a ha)
    have h2 := rows_plus (c := G) h1 hv
    have hin : ∀ i ∈ b :: (b + 3) :: k.vals.map (·.id), i ∈ (hd ((k.row :: k.act :: k.vals) ++ [G])).ids := fun i hi =>
      mem_ids_append.2 (.inl (by show i ∈ Head.ids ⟨k.row :: k.act :: k.vals, false, false⟩; rw [hids]; exact hi))
    have hng : ∀ i ∈ b :: (b + 3) :: k.vals.map (·.id), i ∉ [G.id] := fun i hi h => by
      have h3 : i = k.next + 1 := List.mem_singleton.1 h
      have h4 : i < k.next := by
        have hlt : ∀ j : Nat, j < 7 → b + j < b + 7 + t.cols.length := fun j h => Nat.lt_of_lt_of_le (Nat.add_lt_add_left h b) (Nat.le_add_right _ _)
        rcases List.mem_cons.1 hi with rfl | hi
        · exact hlt 0 (by decide)
        rcases List.mem_cons.1 hi with rfl | hi
        · exact hlt 3 (by decide)
        · exact (hval i hi).2
      rw [h3] at h4
      exact Nat.not_succ_le_self _ (Nat.le_of_lt h4)
    have hsame : ∀ a : Line, Asn.Same (b :: (b + 3) :: k.vals.map (·.id))
        (((Asn.of (b :: (b + 3) :: k.vals.map (·.id)) a.vals).with (.of [G.id] [v a])).only (hd ((k.row :: k.act :: k.vals) ++ [G])).ids)
        (.of (b :: (b + 3) :: k.vals.map (·.id)) a.vals) := fun a i hi => by rw [only_of (hin i hi), with_other (hng i hi)]
    have h3 := rows_filter (cs := k.vals) (e := writesExpr k cs) (k := fun a : Line => (written cs a.2.1).isSome) h2 fun a _ =>
      writes_is ((hsame a (b + 3) (by simp)).trans (hr2 a))
    refine ⟨fun e h => ?_, fun vs => rows_gives h3 fun a ha => ?_⟩
    · obtain ⟨_, _, h⟩ := (h3 _).1 h; cases h
    · have ha := (List.mem_filter.1 ha).1
      rw [hk.kept, hk.ids]
      rw [vals_same (only_same fun _ h => h)]
      refine (vals_same ((hsame a).sub fun i hi => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))).trans ?_
      have h4 := vals_of (is := b :: (b + 3) :: k.vals.map (·.id)) (vs := a.vals) (List.nodup_cons.2 ⟨by
        intro h; rcases List.mem_cons.1 h with h | h
        · exact absurd h (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide)))
        · exact hnb h, List.nodup_cons.2 ⟨hna, fresh_nodup⟩⟩) (by simp [hal a ha, hvl])
      rw [show b :: (b + 3) :: k.vals.map (·.id) = [b, b + 3] ++ k.vals.map (·.id) from rfl, vals_append] at h4
      obtain ⟨u, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨w, h7, h8⟩ := Option.map_eq_some_iff.1 h6
      have h9 := vals_length h5
      have h10 : u ++ w = [a.1.map fun (i : Nat) => .int (i + 1), some (.int a.2.1)] ++ a.2.2 := h8
      rw [show b :: (b + 3) :: k.vals.map (·.id) = [b, b + 3] ++ k.vals.map (·.id) from rfl, h7, (List.append_inj h10 (by simpa using h9)).2]
  · rintro ⟨a, ha, hbad⟩
    have he := (hg a).1 hbad
    have hself := (h1 _).2 ⟨ls, .refl _, rfl⟩
    refine ⟨fun l h => ?_, .manyRows, filter_err.2 (.inl (plus_err.2 (.inr ⟨_, hself, _, List.mem_map_of_mem ha, (he _).2 rfl⟩)))⟩
    obtain ⟨l1, _, h2, _, _⟩ := filter_ok.1 h
    obtain ⟨l2, h3, h4⟩ := plus_each.1 h2
    obtain ⟨qs, h5, h6⟩ := (h1 _).1 h3
    cases h6
    obtain ⟨_, _, _, v, h7, _⟩ := each_mem h4 _ (List.mem_map_of_mem (h5.mem_iff.2 ha))
    cases (he _).1 h7

/-- **The third query of a MERGE.**

意味: 結果の行は、どの句も当てはまらないテーブルの行と、句が書いた行。エラーになるのは、句が当てはまるテーブルの行に、結合の結果の行が
複数あるとき。 -/
theorem last_agree (hP : Helpers M) (ht : t.Sound) (hb : ∀ i ∈ t.ids, i < b) {old : String} {ts : List (Asn × Nat)} (hts : ∀ q ∈ ts, t.Has q.1)
    {R : List (List Value)} (hR : R.Perm (ts.map t.row)) (hO : ∀ r, T old r ↔ r = .ok (R.map store)) {cs : List Clause}
    (hl : ∀ a ∈ ls, a.2.2.length = t.cols.length) (hA : A.Perm (ls.map Line.vals)) (hT : ∀ r, T acts r ↔ r = .ok (A.map store)) :
    let N := stmtOf t.cols (mergeScan (mergeCols b t) t old acts cs)
    (∀ rows, Stmt.Ev M T N (.ok rows) ↔ (∀ a ∈ ls, ¬ a.Bad ls) ∧
      rows.Perm (((ts.filter (keeps ls)).map fun q => t.val q.1) ++ (ls.filter fun a => (written cs a.2.1).isSome).map (·.2.2))) ∧
    ((∃ e, Stmt.Ev M T N (.error e)) ↔ ∃ a ∈ ls, a.Bad ls) := by
  intro N
  let x : Ctx := .mk T []
  have h1 := kept_gives (M := M) (x := x) (o := .empty) hP ht hb hts hR hO hA hT
  have h2 := written_gives (M := M) (x := x) (o := .empty) (b := b) (cs := cs) hP ht hl hA hT
  have hbad : (¬ ∀ a ∈ ls, ¬ a.Bad ls) ↔ ∃ a ∈ ls, a.Bad ls := by simp
  constructor
  · intro rows
    rw [stmt_ok]
    show (∃ us, (∃ l, Scan.Ev M x .empty (unionOf t.cols _) (.ok l) ∧ _) ∧ _) ↔ _
    simp only [union_vals ht.types ht.nodup (is := [(keptScan (mergeCols b t) t old acts, t.cols), (writtenScan (mergeCols b t) t acts cs, (mergeCols b t).vals)]) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by rw [ht.types.kept], (congrArg List.length (fresh_kept ht.types : AllKept (mergeCols b t).vals).kept).trans fresh_length⟩)]
    constructor
    · rintro ⟨us, ⟨vss, h3, h4⟩, h5⟩
      match vss, h3 with
      | [v, w], h3 =>
        have hn : ∀ a ∈ ls, ¬ a.Bad ls := Classical.not_not.1 fun h => by
          obtain ⟨l, h6, _⟩ := h3.2.1
          exact (h2.2 (hbad.1 h)).1 l h6
        refine ⟨hn, h5.trans (h4.trans ?_)⟩
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact ((h1.2 v).1 h3.1).append (((h2.1 hn).2 w).1 h3.2.1)
    · rintro ⟨hn, h3⟩
      exact ⟨_, ⟨[_, _], ⟨(h1.2 _).2 (.refl _), ((h2.1 hn).2 _).2 (.refl _), trivial⟩, by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact .refl _⟩, h3⟩
  · simp only [stmt_err]
    show (∃ e, Scan.Ev M x .empty (unionOf t.cols _) (.error e)) ↔ _
    simp only [union_err, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro ⟨e, h | h⟩
      · exact absurd h (h1.1 e)
      · exact hbad.1 fun hn => (h2.1 hn).1 e h
    · intro h
      obtain ⟨e, h⟩ := (h2.2 h).2
      exact ⟨e, .inr h⟩

end

end Flowtract.GoogleSql.Tree

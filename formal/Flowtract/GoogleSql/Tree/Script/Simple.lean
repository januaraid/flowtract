import Flowtract.GoogleSql.Tree.Script.Limits

/-!
# Flowtract.GoogleSql.Tree.Script.Simple — INSERT, UPDATE, DELETE and TRUNCATE as queries

For each of them: the query of `Dml.nodes` permits exactly the rows the statement permits, and it may fail exactly when the
statement may.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

/-! ## Two ways to the same outcomes -/

/-- **The same outcomes.** Which error it is, is left open: the translation has its own ways to fail.

意味: 2 つの処理に、同じ結果が許され、エラーになりうるかどうかも同じであること。エラーの種類は問わない。 -/
def Alike {α : Type} (R S : Except Err α → Prop) : Prop := (∀ a, R (.ok a) ↔ S (.ok a)) ∧ ((∃ e, R (.error e)) ↔ ∃ e, S (.error e))

variable {M : Meaning} {T : Tables}

theorem stmt_ok {cs : List Col} {s : Scan} {rows : List (List Value)} : Stmt.Ev M T (stmtOf cs s) (.ok rows) ↔
    ∃ us, (∃ l, Scan.Ev M (.mk T []) .empty s (.ok l) ∧ l.mapM (Asn.vals · (cs.map (·.id))) = some us) ∧ rows.Perm us := by
  have h0 : ((stmtOf cs s).output.map (·.2.id)) = cs.map (·.id) := by simp [stmtOf, Function.comp_def]
  constructor
  · intro h
    cases h with
    | rows h1 h2 h3 => rw [h0] at h2; exact ⟨_, ⟨_, h1, h2⟩, h3⟩
  · rintro ⟨us, ⟨l, h1, h2⟩, h3⟩
    exact .rows h1 (by rwa [h0]) h3

theorem stmt_err {s : Stmt} {e : Err} : Stmt.Ev M T s (.error e) ↔ Scan.Ev M (.mk T []) .empty s.scan (.error e) :=
  ⟨fun h => by cases h with | err h => exact h, .err⟩

/-! ## The rows of the table -/

/-- 意味: 列がどれも値の意味を持つ型であること。 -/
def AllKept (cs : List Col) : Prop := ∀ c ∈ cs, c.type.sql?.isSome = true

theorem AllKept.kept {cs : List Col} (h : AllKept cs) : kept cs = cs := List.filter_eq_self.2 h

theorem AllKept.ids {cs : List Col} (h : AllKept cs) : (hd cs).ids = cs.map (·.id) := by
  show (Flowtract.GoogleSql.Tree.kept cs).map _ = _
  rw [h.kept]

structure Target.Sound (t : Target) : Prop where
  types : AllKept t.cols
  nodup : t.ids.Nodup
  limits : ∀ l ∈ t.limits, ((l.length.getD 0 : Nat) : Int) ≤ Core.int64Max

theorem Target.sound_iff {t : Target} : t.sound = true ↔ t.Sound := by
  simp only [Target.sound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

variable {t : Target} {x : Ctx} {o : Asn}

theorem Target.head_ids (ht : t.Sound) : t.scan.head.ids = t.ids := ht.types.ids

theorem table_rows {h : Head} {n a : String} {is : List Nat} {l : List Asn} (h1 : Scan.Ev M x o (.table h n a is) (.ok l)) (hn : h.ids.Nodup)
    (hl : h.ids.length = (h.at is).length) : ∀ r ∈ l, ∃ v, r.vals h.ids = some v ∧ r = .of h.ids v := by
  cases h1 with
  | table h1 h2 h3 =>
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (h3.mem_iff.1 hr)
    obtain ⟨s, hs⟩ : ∃ s : Stored, (h.at is).mapM s = some v := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have h4 := each_mapM.1 h2
      have h5 := Core.Each.length h4
      obtain ⟨b, h6, h7⟩ := Core.Each.get h4 (i := i) (List.getElem?_eq_getElem (by omega))
      rw [List.getElem?_eq_getElem hi] at h6; cases h6
      exact ⟨_, h7⟩
    have h6 : h.ids.length = v.length := by rw [hl]; exact Core.Each.length (each_mapM.1 hs)
    exact ⟨v, vals_of hn h6, rfl⟩

theorem Target.Sound.rows (ht : t.Sound) {l : List Asn} (h : Scan.Ev M x o t.scan (.ok l)) : ∀ r ∈ l, ∃ v, r.vals t.ids = some v ∧ r = .of t.ids v := by
  have h1 := table_rows h (by rw [show Head.ids ⟨t.cols, false, []⟩ = t.ids from ht.types.ids]; exact ht.nodup) (by
    rw [show Head.ids ⟨t.cols, false, []⟩ = t.ids from ht.types.ids]
    simp only [Head.at, Target.ids, List.length_map]
    rw [List.filter_eq_self.2 fun p hp => ht.types _ (List.of_mem_zip hp).1]; simp)
  rwa [show Head.ids ⟨t.cols, false, []⟩ = t.ids from ht.types.ids] at h1

/-- 意味: 行の、テーブルの列の値。 -/
def Target.val (t : Target) (r : Asn) : List Value := (r.vals t.ids).getD []

theorem Target.Sound.vals (ht : t.Sound) {l : List Asn} (h : Scan.Ev M x o t.scan (.ok l)) {r : Asn} (hr : r ∈ l) : r.vals t.ids = some (t.val r) := by
  obtain ⟨v, h1, _⟩ := ht.rows h r hr
  simp [Target.val, h1]

/-! ## DELETE and TRUNCATE -/

theorem above_gt {is : List ColId} {i : ColId} (h : i ∈ is) : i < above is := by
  have : ∀ (is : List Nat) (a : Nat), a ≤ is.foldl max a ∧ ∀ i ∈ is, i ≤ is.foldl max a := by
    intro is
    induction is with
    | nil => intro a; simp
    | cons b is ih =>
      intro a
      have := ih (max a b)
      refine ⟨by simp only [List.foldl_cons]; omega, fun i hi => ?_⟩
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · exact this.2 i hi
  exact Nat.lt_succ_of_le ((this is 0).2 i h)

/-- 意味: 条件の値の列が真偽値かどうかによらず、`IF(v, FALSE, TRUE)` が値を返すなら、それは「`v` が TRUE でない」。 -/
theorem flip_ok {r : Asn} {c : Col} {v w : Value} (h : r c.id = some v) :
    Expr.Ev M x o r (ifE boolT (at_ c) no yes) (.ok w) ↔ w = some (.bool (decide (v ≠ some (.bool true)))) := by
  have h1 : ∀ res, Expr.Ev M x o r (at_ c) res ↔ res = .ok v := is_at h
  have h2 : ∀ res, Expr.Ev M x o r yes res ↔ res = .ok (some (.bool true)) := is_yes
  have h3 : ∀ res, Expr.Ev M x o r no res ↔ res = .ok (some (.bool false)) := is_no
  rw [if_ok]
  simp only [h1, h2, h3, Except.ok.injEq]
  by_cases hv : v = some (.bool true)
  · subst hv; simp
  · simp only [ne_eq, hv, not_false_eq_true, decide_true]
    exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨_, _, _, h⟩; exact absurd h.symm hv; exact h, fun h => .inr ⟨v, rfl, hv, h⟩⟩

theorem quiet_bools {c : Col} : ∀ a ∈ [at_ c, no, yes], Calm M a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨quiet_col, quiet_lit, quiet_lit⟩

theorem flip_err {r : Asn} {c : Col} {v : Value} (h : r c.id = some v) :
    (∃ e, Expr.Ev M x o r (ifE boolT (at_ c) no yes) (.error e)) ↔ v.isBoolish = false := by
  have hk := fun e => if_known (M := M) (x := x) (o := o) (t := boolT) (a := no) (b := yes) (res := .error e) (is_at h)
  constructor
  · rintro ⟨e, he⟩
    rcases (hk e).1 he with h | h | h
    · split at h
      · cases (is_no _).1 h
      · cases (is_yes _).1 h
    · exact h.1
    · exact absurd h (quiet_early quiet_bools)
  · intro hv
    exact ⟨_, (hk _).2 (.inr (.inl ⟨hv, rfl⟩))⟩

/-- 意味: `row` は、行に条件の値の列を足したもの。 -/
def tagged (cs : List Col) (v : Col) (q : Asn × Value) : Asn := (q.1.with (.of [v.id] [q.2])).only (hd (cs ++ [v])).ids

theorem tagged_tag {cs : List Col} {v : Col} (hv : v.type.sql?.isSome = true) {q : Asn × Value} : tagged cs v q v.id = some q.2 := by
  unfold tagged
  rw [only_of (mem_ids_append.2 (.inr (mem_ids.2 ⟨v, by simp, hv, rfl⟩)))]
  simp [Asn.with, Asn.of]

theorem tagged_same {cs : List Col} {v : Col} {q : Asn × Value} (hv : ∀ i ∈ (hd cs).ids, i ≠ v.id) : Asn.Same (hd cs).ids (tagged cs v q) q.1 := fun i hi => by
  unfold tagged
  rw [only_of (mem_ids_append.2 (.inl hi)), with_other (by simpa using hv i hi)]

theorem zip_pairs {α β : Type} (qs : List (α × β)) : (qs.map (·.1)).zip (qs.map (·.2)) = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [ih]

theorem delete_agree (ht : t.Sound) {b : ColId} (hb : ∀ i ∈ t.ids, i < b) {c : Expr} :
    Alike (Stmt.Ev M T (stmtOf t.cols (deleteScan b t c))) (Dml.Ev M (.mk T []) t (.delete c)) := by
  let v := new b "holds" boolT
  have hne : ∀ i ∈ (hd t.cols).ids, i ≠ v.id := fun i hi => by rw [ht.types.ids] at hi; exact Nat.ne_of_lt (hb i hi)
  have tag : ∀ q, tagged t.cols v q v.id = some q.2 := fun q => tagged_tag rfl
  constructor
  · intro rows
    rw [stmt_ok]
    unfold deleteScan
    simp only [filter_ok]
    constructor
    · rintro ⟨us, ⟨_, ⟨l1, vs, h1, h2, rfl⟩, h3⟩, h4⟩
      obtain ⟨ts, h5, qs, rfl, h6, rfl⟩ := plus_ok.1 h1
      have h7 := (each_fun (f := tagged t.cols v) fun q _ w => flip_ok (tag q)).1 h2
      subst h7
      rw [show (List.map (fun q : Asn × Value => (q.1.with (.of [(new b "holds" boolT).id] [q.2])).only (hd (t.scan.head.all ++ [new b "holds" boolT])).ids) qs) =
        qs.map (tagged t.cols v) from rfl, held_map, List.map_map] at h3
      refine .delete h5 (vs := qs.map (·.2)) (.of_map _ _ h6) (kept := us) ?_ h4
      rw [zip_pairs, each_map_left]
      rw [each_mapM, each_map_left] at h3
      simp only [Option.some.injEq, Core.Datum.bool.injEq, decide_eq_true_eq] at h3
      refine each_imp ?_ h3
      intro q _ u _ h
      rw [← h]
      refine (vals_same fun i hi => ?_).symm
      simp only [Function.comp]
      have hi' : i ∈ (hd t.cols).ids := by rw [ht.types.ids]; exact hi
      rw [only_of hi', tagged_same hne i hi']
    · intro h
      cases h with
      | delete h1 h2 h3 h4 =>
        rename_i ts vs kept
        rw [← List.map_id ts] at h2
        obtain ⟨qs, h5, h6, rfl⟩ := each_pairs.1 h2
        subst h5
        rw [zip_pairs, each_map_left] at h3
        refine ⟨kept, ⟨_, ⟨qs.map (tagged t.cols v), qs.map fun q => some (.bool (decide (q.2 ≠ some (.bool true)))), plus_ok.2 ⟨_, h1, qs, rfl, h6, rfl⟩,
          (each_fun fun q _ w => flip_ok (tag q)).2 rfl, rfl⟩, ?_⟩, h4⟩
        rw [held_map, List.map_map, each_mapM, each_map_left]
        simp only [Option.some.injEq, Core.Datum.bool.injEq, decide_eq_true_eq]
        refine each_imp ?_ h3
        intro q _ u _ h
        rw [← h]
        refine vals_same fun i hi => ?_
        simp only [Function.comp]
        have hi' : i ∈ (hd t.cols).ids := by rw [ht.types.ids]; exact hi
        rw [only_of hi', tagged_same hne i hi']
  · simp only [stmt_err]
    show (∃ e, Scan.Ev M _ _ (deleteScan b t c) _) ↔ _
    unfold deleteScan
    simp only [filter_err, plus_err]
    constructor
    · rintro ⟨e, (h | ⟨ts, h1, r, h2, h3⟩) | ⟨l, h1, r, h2, h3⟩⟩
      · exact ⟨e, .scanErr (by simp) h⟩
      · exact ⟨e, .deleteCond h1 h2 h3⟩
      · obtain ⟨ts, h4, qs, rfl, h5, rfl⟩ := plus_ok.1 h1
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h2
        exact ⟨_, .deleteBad h4 (vs := qs.map (·.2)) (.of_map _ _ h5) (List.mem_map_of_mem hq) ((flip_err (tag q)).1 ⟨e, h3⟩)⟩
    · rintro ⟨e, h⟩
      cases h with
      | deleteCond h1 h2 h3 => exact ⟨e, .inl (.inr ⟨_, h1, _, h2, h3⟩)⟩
      | deleteBad h1 h2 h3 h4 =>
        rename_i ts vs u
        rw [← List.map_id ts] at h2
        obtain ⟨qs, h5, h6, rfl⟩ := each_pairs.1 h2
        subst h5
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h3
        obtain ⟨e, he⟩ := (flip_err (M := M) (x := .mk T []) (o := .empty) (tag q)).2 h4
        exact ⟨e, .inr ⟨_, plus_ok.2 ⟨_, h1, qs, rfl, h6, rfl⟩, _, List.mem_map_of_mem hq, he⟩⟩
      | scanErr _ h => exact ⟨e, .inl (.inl h)⟩

theorem truncate_agree : Alike (Stmt.Ev M T (stmtOf t.cols (noRows t.cols))) (Dml.Ev M (.mk T []) t .truncate) := by
  have hn : ∀ r, Each (Is M (.mk T []) .empty r) (t.cols.map nullOf) (t.cols.map fun _ => none) := fun r => .of_map _ _ fun c _ => is_null c
  have he : (t.cols.map fun c => (c, nullOf c)).map (·.2) = t.cols.map nullOf := by simp [Function.comp_def]
  constructor
  · intro rows
    rw [stmt_ok]
    unfold noRows
    simp only [filter_ok]
    constructor
    · rintro ⟨us, ⟨_, ⟨l, vs, _, h1, rfl⟩, h2⟩, h3⟩
      have h4 : ∀ {l : List Asn} {vs : List Value}, Each (fun r v => Expr.Ev M (.mk T []) .empty r no (.ok v)) l vs → held l vs = [] := by
        intro l
        induction l with
        | nil => intro vs _; rfl
        | cons r l ih =>
          intro vs h
          cases vs with
          | nil => rfl
          | cons v vs => cases (is_no _).1 h.1; simpa [held] using ih h.2
      rw [h4 h1] at h2
      cases h2
      rw [h3.eq_nil]
      exact .truncate
    · intro h
      cases h
      refine ⟨[], ⟨[], ⟨[(Asn.empty.with (.of ((t.cols.map fun c => (c, nullOf c)).map (·.1.id)) (t.cols.map fun _ => none))).only (hd t.cols).ids],
        [some (.bool false)], project_ok.2 ⟨_, single_ok.2 rfl, ?_⟩, each_one (is_no _ |>.2 rfl), rfl⟩, rfl⟩, .refl _⟩
      exact ⟨⟨_, by rw [he]; exact (exprs_is (hn _) _).2 rfl, rfl⟩, trivial⟩
  · simp only [stmt_err]
    show (∃ e, Scan.Ev M _ _ (noRows t.cols) _) ↔ _
    unfold noRows
    simp only [filter_err, project_err, single_ok, he]
    constructor
    · rintro ⟨e, (h | ⟨l, _, r, _, h⟩) | ⟨_, _, r, _, h⟩⟩
      · cases h
      · cases (exprs_is (hn _) _).1 h
      · cases (is_no _).1 h
    · rintro ⟨e, h⟩
      cases h with
      | scanErr h => exact absurd rfl h

/-! ## New columns -/

theorem fresh_length {b : ColId} {cs : List Col} : (fresh b cs).length = cs.length := by simp [fresh]

theorem fresh_ids {b : ColId} {cs : List Col} : (fresh b cs).map (·.id) = List.range' b cs.length := by
  simp only [fresh, List.map_map]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_zipIdx]
  by_cases h : i < cs.length
  · simp [h, Build.new]
  · simp [h]

theorem mem_fresh {b : ColId} {cs : List Col} {c : Col} (h : c ∈ fresh b cs) : (b ≤ c.id ∧ c.id < b + cs.length) ∧ ∃ d ∈ cs, c.type = d.type := by
  refine ⟨?_, ?_⟩
  · have : c.id ∈ (fresh b cs).map (·.id) := List.mem_map_of_mem h
    rw [fresh_ids, List.mem_range'_1] at this
    exact this
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact ⟨p.1, List.fst_mem_of_mem_zipIdx hp, rfl⟩

theorem fresh_kept {b : ColId} {cs : List Col} (h : AllKept cs) : AllKept (fresh b cs) := fun c hc => by
  obtain ⟨_, d, hd', he⟩ := mem_fresh hc
  rw [he]; exact h d hd'

theorem fresh_nodup {b : ColId} {cs : List Col} : ((fresh b cs).map (·.id)).Nodup := by rw [fresh_ids]; exact List.nodup_range'

theorem zip_fst {α β : Type} : ∀ {l : List α} {m : List β}, l.length = m.length → (l.zip m).map (·.1) = l
  | [], _, _ => rfl
  | a :: l, b :: m, h => by simp [zip_fst (l := l) (m := m) (by simpa using h)]

theorem zip_snd {α β : Type} : ∀ {l : List α} {m : List β}, l.length = m.length → (l.zip m).map (·.2) = m
  | [], [], _ => rfl
  | a :: l, b :: m, h => by simp [zip_snd (l := l) (m := m) (by simpa using h)]

/-! ## INSERT -/

theorem unionOf_head {cs : List Col} {is : List (Scan × List Col)} : (unionOf cs is).head.all = cs := rfl

/-- 意味: 走査をつなげたものの行の値は、それぞれの走査の行の値をつなげたもの。 -/
theorem union_vals {cs : List Col} (hk : AllKept cs) (hn : (cs.map (·.id)).Nodup) {is : List (Scan × List Col)} (hl : ∀ i ∈ is, (kept i.2).length = cs.length)
    {us : List (List Value)} : (∃ l, Scan.Ev M x o (unionOf cs is) (.ok l) ∧ l.mapM (Asn.vals · (cs.map (·.id))) = some us) ↔
      ∃ vss, Each (fun (i : Scan × List Col) v => Gives M x o i.1 i.2 v) is vss ∧ us.Perm vss.flatten := by
  have hi : Head.ids ⟨cs, false, []⟩ = cs.map (·.id) := hk.ids
  have hw : ∀ {vss}, Each (fun (i : Scan × List Col) v => Gives M x o i.1 i.2 v) is vss → ∀ v ∈ vss.flatten, (Asn.of (cs.map (·.id)) v).vals (cs.map (·.id)) = some v := by
    intro vss h v hv
    obtain ⟨w, hw, hv⟩ := List.mem_flatten.1 hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have h5 := Core.Each.length h
    obtain ⟨b, h6, l, _, h7⟩ := Core.Each.get h (i := i) (List.getElem?_eq_getElem (by omega))
    rw [List.getElem?_eq_getElem hi] at h6; cases h6
    refine vals_of hn ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have h8 := each_mapM.1 h7
    have h9 := Core.Each.length h8
    obtain ⟨u, h10, h11⟩ := Core.Each.get h8 (i := j) (List.getElem?_eq_getElem (by omega))
    rw [List.getElem?_eq_getElem hj] at h10; cases h10
    rw [vals_length h11, List.length_map, List.length_map]
    exact (hl _ (List.getElem_mem _)).symm
  simp only [union_ok, hi]
  constructor
  · rintro ⟨l, ⟨vss, h1, h2⟩, h3⟩
    refine ⟨vss, h1, ?_⟩
    obtain ⟨qs, h4, rfl⟩ := shuffle_map h2
    rw [mapM_fun (k := id) fun p hp => hw h1 p (h4.mem_iff.1 hp), List.map_id] at h3
    rw [h3]; exact h4
  · rintro ⟨vss, h1, h2⟩
    refine ⟨_, ⟨vss, h1, h2.map _⟩, ?_⟩
    rw [mapM_fun (k := id) fun p hp => hw h1 p (h2.mem_iff.1 hp), List.map_id]

/-- 意味: ソース 1 つの、新しい行の値。 -/
theorem source_vals {vs : List Col} (hk : AllKept vs) (hn : (vs.map (·.id)).Nodup) {s : Scan} {es : List Expr} (hl : es.length = vs.length) {new : List (List Value)} :
    Gives M x o (.project (hd vs) (vs.zip es) s) vs new ↔ ∃ l, Scan.Ev M x o s (.ok l) ∧ Each (fun r v => Exprs.Ev M x o r es (.ok v)) l new := by
  have h2 : (vs.zip es).map (·.2) = es := zip_snd hl.symm
  have h1 : (vs.zip es).map (·.1.id) = vs.map (·.id) := by
    rw [show (fun p : Col × Expr => p.1.id) = (·.id) ∘ (·.1) from rfl, ← List.map_map, zip_fst hl.symm]
  have hv : ∀ (q : Asn × List Value), Exprs.Ev M x o q.1 es (.ok q.2) →
      ((q.1.with (.of (vs.map (·.id)) q.2)).only (hd vs).ids).vals (vs.map (·.id)) = some q.2 := fun q hq => by
    rw [vals_same (only_same (by rw [hk.ids]; exact fun _ h => h))]
    exact vals_with hn (by rw [Exprs.ev_length hq, List.length_map, hl])
  unfold Gives
  rw [hk.kept]
  simp only [project_map, h1, h2]
  constructor
  · rintro ⟨_, ⟨l, h3, qs, rfl, h4, rfl⟩, h5⟩
    refine ⟨_, h3, ?_⟩
    rw [mapM_fun (k := (·.2)) fun q hq => hv q (h4 q hq)] at h5
    rw [h5]; exact .of_map _ _ h4
  · rintro ⟨l, h3, h4⟩
    rw [← List.map_id l] at h4
    obtain ⟨qs, h5, h6, rfl⟩ := each_pairs.1 h4
    exact ⟨_, ⟨l, h3, qs, h5, h6, rfl⟩, (mapM_fun (k := (·.2)) fun q hq => hv q (h6 q hq)).2 rfl⟩

theorem added_ok : ∀ {src : List (Scan × List Expr)} {new : List (List Value)}, Added.Ev M x src (.ok new) ↔
    ∃ vss, Each (fun (s : Scan × List Expr) v => ∃ l, Scan.Ev M x .empty s.1 (.ok l) ∧ Each (fun r v => Exprs.Ev M x .empty r s.2 (.ok v)) l v) src vss ∧ new = vss.flatten
  | [], new => ⟨fun h => by cases h; exact ⟨[], trivial, rfl⟩, fun ⟨vss, h1, h2⟩ => by
      cases vss with
      | nil => subst h2; exact .nil
      | cons => exact h1.elim⟩
  | (s, es) :: src, new => by
    constructor
    · intro h
      cases h with
      | cons h1 h2 h3 => obtain ⟨vss, h4, rfl⟩ := added_ok.1 h3; exact ⟨_ :: vss, ⟨⟨_, h1, h2⟩, h4⟩, rfl⟩
    · rintro ⟨vss, h1, rfl⟩
      cases vss with
      | nil => exact h1.elim
      | cons v vss => obtain ⟨⟨l, h2, h3⟩, h4⟩ := h1; exact .cons h2 h3 (added_ok.2 ⟨vss, h4, rfl⟩)

/-- 意味: 列の値が決まっている行では、`Fitting` は、書くなら制限に合うこと。 -/
theorem fine_iff {when_ : Expr} {vs : List Col} {ls : List Limit} {r : Asn} {v : Value} {us : List Value} (h1 : Is M x o r when_ v)
    (h2 : r.vals (vs.map (·.id)) = some us) : Fitting M x o when_ vs ls r ↔ (v = some (.bool true) → fitsAll ls us = true) := by
  have h1 : ∀ res, Expr.Ev M x o r when_ res ↔ res = .ok v := h1
  simp only [Fitting, h1, h2, Option.some.injEq, forall_eq', Except.ok.injEq, eq_comm]

theorem mapM_all {l : List Asn} {is : List ColId} {us : List (List Value)} (h : l.mapM (Asn.vals · is) = some us) (P : List Value → Prop) :
    (∀ r ∈ l, ∀ u, r.vals is = some u → P u) ↔ ∀ u ∈ us, P u := by
  induction l generalizing us with
  | nil => cases h; simp
  | cons r l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    simp only [List.mem_cons, forall_eq_or_imp, ih h2, h1, Option.some.injEq, forall_eq']

theorem vals_there {l : List Asn} {is : List ColId} {us : List (List Value)} (h : l.mapM (Asn.vals · is) = some us) : ∀ r ∈ l, ∃ u, r.vals is = some u := by
  intro r hr
  obtain ⟨b, _, _, h1⟩ := each_mem (each_mapM.1 h) r hr
  exact ⟨b, h1⟩

/-- 意味: `Scan.settled` を使わない INSERT の走査。 -/
theorem insertScan_asIs (b : ColId) (t : Target) (src : List (Scan × List Expr)) : insertScan .asIs b t src = unionOf t.cols [(t.scan, t.cols),
    ((unionOf (fresh b t.cols) (src.map fun s => (.project (hd (fresh b t.cols)) ((fresh b t.cols).zip s.2) s.1, fresh b t.cols))).limited .asIs
      (b + (fresh b t.cols).length) yes (fresh b t.cols) t.limits, fresh b t.cols)] := by
  simp only [insertScan, Scan.asIs, ite_self]

theorem insert_agree (hP : Helpers M) (ht : t.Sound) {b : ColId} {src : List (Scan × List Expr)} (hs : ∀ s ∈ src, s.2.length = t.cols.length) :
    Alike (Stmt.Ev M T (stmtOf t.cols (insertScan .asIs b t src))) (Dml.Ev M (.mk T []) t (.insert src)) := by
  let x : Ctx := .mk T []
  let vs := fresh b t.cols
  let u := unionOf vs (src.map fun s => (Scan.project (hd vs) (vs.zip s.2) s.1, vs))
  let lim := u.limited .asIs (b + vs.length) yes vs t.limits
  have hk : AllKept vs := fresh_kept ht.types
  have hn : (vs.map (·.id)).Nodup := fresh_nodup
  have hvl : vs.length = t.cols.length := fresh_length
  have huh : u.head.ids = vs.map (·.id) := hk.ids
  -- the rows of the sources
  have hu : ∀ us, (∃ l, Scan.Ev M x .empty u (.ok l) ∧ l.mapM (Asn.vals · (vs.map (·.id))) = some us) ↔ ∃ new, Added.Ev M x src (.ok new) ∧ us.Perm new := fun us => by
    rw [union_vals hk hn (fun i hi => by obtain ⟨s, _, rfl⟩ := List.mem_map.1 hi; rw [hk.kept])]
    simp only [added_ok, each_map_left]
    constructor
    · rintro ⟨vss, h1, h2⟩
      exact ⟨_, ⟨vss, each_imp (fun s h _ _ => (source_vals hk hn ((hs s h).trans hvl.symm)).1) h1, rfl⟩, h2⟩
    · rintro ⟨_, ⟨vss, h1, rfl⟩, h2⟩
      exact ⟨vss, each_imp (fun s h _ _ => (source_vals hk hn ((hs s h).trans hvl.symm)).2) h1, h2⟩
  have hvals : ∀ l, Scan.Ev M x .empty u (.ok l) → ∃ us, l.mapM (Asn.vals · (vs.map (·.id))) = some us := fun l hl => by
    obtain ⟨vss, h1, h2⟩ := union_ok.1 hl
    obtain ⟨qs, h4, rfl⟩ := shuffle_map h2
    have hi : Head.ids ⟨vs, false, []⟩ = vs.map (·.id) := hk.ids
    refine ⟨qs, (mapM_fun (k := id) fun p hp => ?_).2 (List.map_id _).symm⟩
    rw [hi]
    refine vals_of hn ?_
    obtain ⟨w, hw, hv⟩ := List.mem_flatten.1 (h4.mem_iff.1 hp)
    rw [each_map_left] at h1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have h5 := Core.Each.length h1
    obtain ⟨b, h6, h7⟩ := Core.Each.get h1 (i := i) (List.getElem?_eq_getElem (by omega))
    rw [List.getElem?_eq_getElem hi] at h6; cases h6
    obtain ⟨l, _, h8⟩ := (source_vals hk hn ((hs _ (List.getElem_mem _)).trans hvl.symm)).1 h7
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have h9 := Core.Each.length h8
    obtain ⟨u, h10, h11⟩ := Core.Each.get h8 (i := j) (List.getElem?_eq_getElem (by omega))
    rw [List.getElem?_eq_getElem hj] at h10; cases h10
    rw [Exprs.ev_length h11, List.length_map, hs _ (List.getElem_mem _), hvl]
  have hlim := limited_ev (M := M) (x := x) (o := .empty) hP (s := u) (b := b + vs.length) (when_ := yes) (vs := vs) (ls := t.limits)
    (fun c hc => by rw [hvl]; exact (mem_fresh hc).1.2) (fun c hc => by rw [huh]; exact List.mem_map_of_mem hc) quiet_lit ht.limits
    (fun l hl r hr => ⟨⟨_, is_yes⟩, by obtain ⟨us, h⟩ := hvals l hl; exact vals_there h r hr⟩)
  have hfine : ∀ {l : List Asn} {us : List (List Value)}, l.mapM (Asn.vals · (vs.map (·.id))) = some us → ((∀ r ∈ l, Fitting M x .empty yes vs t.limits r) ↔ ∀ u ∈ us, fitsAll t.limits u = true) := fun {l us} h => by
    rw [← mapM_all h]
    refine forall_congr' fun r => forall_congr' fun _ => ?_
    have : ∀ res, Expr.Ev M x .empty r yes res ↔ res = .ok (some (.bool true)) := is_yes
    simp only [Fitting, this, forall_const]
  have hnodd : ∀ r, ¬ Odd M x .empty yes r := fun r ⟨v, h1, h2⟩ => by cases (is_yes _).1 h1; cases h2
  -- the two parts
  have hparts : ∀ us, (∃ l, Scan.Ev M x .empty (insertScan .asIs b t src) (.ok l) ∧ l.mapM (Asn.vals · (t.cols.map (·.id))) = some us) ↔
      ∃ old new, Gives M x .empty t.scan t.cols old ∧ Gives M x .empty lim vs new ∧ us.Perm (old ++ new) := fun us => by
    rw [insertScan_asIs]
    refine (union_vals ht.types ht.nodup (is := [(t.scan, t.cols), (lim, vs)]) (by simp [ht.types.kept, hk.kept, hvl])).trans ?_
    constructor
    · rintro ⟨vss, h1, h2⟩
      match vss, h1 with
      | [old, new], h1 => exact ⟨old, new, h1.1, h1.2.1, by simpa using h2⟩
    · rintro ⟨old, new, h1, h2, h3⟩
      exact ⟨[old, new], ⟨h1, h2, trivial⟩, by simpa using h3⟩
  have hold : ∀ old, Gives M x .empty t.scan t.cols old ↔ ∃ ts, Scan.Ev M x .empty t.scan (.ok ts) ∧ Each (fun r v => r.vals t.ids = some v) ts old := fun old => by
    unfold Gives; rw [ht.types.kept]; simp only [each_mapM]; rfl
  have hnew : ∀ new, Gives M x .empty lim vs new ↔ ∃ add, Added.Ev M x src (.ok add) ∧ new.Perm add ∧ ∀ r ∈ add, fitsAll t.limits r = true := fun new => by
    unfold Gives; rw [hk.kept, hlim.1]
    constructor
    · rintro ⟨l, h1, h2, h3⟩
      obtain ⟨add, h4, h5⟩ := (hu new).1 ⟨l, h1, h3⟩
      exact ⟨add, h4, h5, fun r hr => (hfine h3).1 h2 r (h5.mem_iff.2 hr)⟩
    · rintro ⟨add, h1, h2, h3⟩
      obtain ⟨l, h4, h5⟩ := (hu new).2 ⟨add, h1, h2⟩
      exact ⟨l, h4, (hfine h5).2 fun r hr => h3 r (h2.mem_iff.1 hr), h5⟩
  constructor
  · intro rows
    rw [stmt_ok]
    simp only [show Ctx.mk T [] = x from rfl, hparts, hold, hnew]
    constructor
    · rintro ⟨us, ⟨old, new, ⟨ts, h1, h2⟩, ⟨add, h3, h4, h5⟩, h6⟩, h7⟩
      exact .insert h1 h2 h3 h5 (h7.trans (h6.trans (h4.append_left _)))
    · intro h
      cases h with
      | insert h1 h2 h3 h4 h5 => exact ⟨_, ⟨_, _, ⟨_, h1, h2⟩, ⟨_, h3, .refl _, h4⟩, h5⟩, .refl _⟩
  · simp only [stmt_err]
    have herr : ∀ e, Scan.Ev M x .empty (insertScan .asIs b t src) (.error e) ↔ Scan.Ev M x .empty t.scan (.error e) ∨ Scan.Ev M x .empty lim (.error e) := fun e => by
      rw [insertScan_asIs]
      refine (union_err (is := [(t.scan, t.cols), (lim, vs)])).trans ?_
      simp
    show (∃ e, Scan.Ev M x .empty (insertScan .asIs b t src) (.error e)) ↔ _
    simp only [herr]
    have hue : (∃ e, Scan.Ev M x .empty u (.error e)) ↔ ∃ e, Added.Ev M x src (.error e) := by
      constructor
      · rintro ⟨e, h⟩
        obtain ⟨i, h1, h2⟩ := union_err.1 h
        obtain ⟨s, h3, rfl⟩ := List.mem_map.1 h1
        rcases project_err.1 h2 with h4 | ⟨l, h4, r, h5, h6⟩
        · exact ⟨e, .scanErr (s := s.1) (es := s.2) h3 h4⟩
        · rw [zip_snd (hvl.trans (hs s h3).symm)] at h6
          exact ⟨e, .err (s := s.1) (es := s.2) h3 h4 h5 h6⟩
      · rintro ⟨e, h⟩
        cases h with
        | scanErr h1 h2 => exact ⟨e, union_err.2 ⟨_, List.mem_map_of_mem h1, project_err.2 (.inl h2)⟩⟩
        | err h1 h2 h3 h4 =>
          refine ⟨e, union_err.2 ⟨_, List.mem_map_of_mem h1, project_err.2 (.inr ⟨_, h2, _, h3, ?_⟩)⟩⟩
          rwa [zip_snd (hvl.trans (hs _ h1).symm)]
    constructor
    · rintro ⟨e, h | h⟩
      · exact ⟨e, .scanErr (by simp) h⟩
      · rcases hlim.2.1 ⟨e, h⟩ with h | ⟨l, h1, r, h2, h3⟩
        · obtain ⟨e, h⟩ := hue.1 h; exact ⟨e, .insertErr h⟩
        · have h3 := h3.resolve_right (hnodd r)
          obtain ⟨us, h4⟩ := hvals l h1
          obtain ⟨add, h5, h6⟩ := (hu us).1 ⟨l, h1, h4⟩
          have h7 : ¬ ∀ u ∈ us, fitsAll t.limits u = true := fun h => h3 ((hfine h4).2 h r h2)
          simp only [Classical.not_forall] at h7
          obtain ⟨w, h8, h9⟩ := h7
          exact ⟨_, .insertUnfit h5 (h6.mem_iff.1 h8) (by simpa using h9)⟩
    · rintro ⟨e, h⟩
      cases h with
      | insertErr h => obtain ⟨e, h⟩ := hlim.2.2 (.inl (hue.2 ⟨e, h⟩)); exact ⟨e, .inr h⟩
      | insertUnfit h1 h2 h3 =>
        obtain ⟨l, h4, h5⟩ := (hu _).2 ⟨_, h1, .refl _⟩
        obtain ⟨e, h⟩ := hlim.2.2 (.inr ⟨l, h4, by
          have h6 : ¬ ∀ r ∈ l, Fitting M x .empty yes vs t.limits r := fun h => by have := (hfine h5).1 h _ h2; rw [h3] at this; cases this
          simp only [Classical.not_forall] at h6
          obtain ⟨r, h7, h8⟩ := h6
          exact ⟨r, h7, h8⟩⟩)
        exact ⟨e, .inr h⟩
      | scanErr _ h => exact ⟨e, .inl h⟩

/-! ## UPDATE -/

theorem exprs_each {δ : Type} {r : Asn} {f : δ → Expr} {l : List δ} {vs : List Value} :
    Exprs.Ev M x o r (l.map f) (.ok vs) ↔ Each (fun d v => Expr.Ev M x o r (f d) (.ok v)) l vs := by rw [exprs_ok, each_map_left]

/-- 意味: UPDATE の式が値を返すのは、文の意味での新しい値のとき。 -/
theorem setExpr_ok {r r' : Asn} {v : Col} {u w : Value} {c : Col × Option Expr} (hv : r' v.id = some u) (hc : r' c.1.id = r c.1.id)
    (he : ∀ e, c.2 = some e → Asn.Same e.reads r' r) : Expr.Ev M x .empty r' (setExpr v c) (.ok w) ↔ NewValue M x r u c w := by
  have h1 : ∀ res, Expr.Ev M x .empty r' (at_ v) res ↔ res = .ok u := is_at hv
  have h2 : Expr.Ev M x .empty r' (at_ c.1) (.ok w) ↔ r c.1.id = some w := by
    rw [← hc]
    exact ⟨fun h => by cases h with | col h => exact h, .col⟩
  unfold setExpr NewValue
  cases hs : c.2 with
  | none => exact h2
  | some e =>
    simp only
    rw [if_ok]
    simp only [h1, h2, Except.ok.injEq, Expr.ev_on (he e hs)]
    by_cases hu : u = some (.bool true)
    · subst hu; simp
    · simp only [ite_eq_right hu]
      exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨_, _, _, h⟩; exact absurd h.symm hu; exact h, fun h => .inr ⟨u, rfl, hu, h⟩⟩

/-- 意味: UPDATE の式がエラーになりうる場合。 -/
theorem setExpr_err {r r' : Asn} {v : Col} {u : Value} {c : Col × Option Expr} (hv : r' v.id = some u) (hc : ∃ w, r' c.1.id = some w)
    (he : ∀ e, c.2 = some e → Asn.Same e.reads r' r) : (∃ err, Expr.Ev M x .empty r' (setExpr v c) (.error err)) ↔
      ∃ e, c.2 = some e ∧ ((u = some (.bool true) ∧ ∃ err, Expr.Ev M x .empty r e (.error err)) ∨ u.isBoolish = false ∨
        ∃ p err, Apart M e p ∧ Expr.Ev M x .empty r p (.error err)) := by
  have h1 : ∀ res, Expr.Ev M x .empty r' (at_ v) res ↔ res = .ok u := is_at hv
  obtain ⟨w, hw⟩ := hc
  have h2 : ∀ res, Expr.Ev M x .empty r' (at_ c.1) res ↔ res = .ok w := is_at hw
  unfold setExpr
  cases hs : c.2 with
  | none => simp [h2]
  | some e =>
    simp only [Option.some.injEq, exists_eq_left', if_iff, h1, h2, Except.ok.injEq, reduceCtorEq, and_false, exists_false, false_or, false_and,
      Expr.ev_on (he e hs)]
    have hap : ∀ p, Apart M e p → ∀ res, Expr.Ev M x .empty r' p res ↔ Expr.Ev M x .empty r p res := fun p hp res => Expr.ev_on ((he e hs).sub hp.reads)
    constructor
    · rintro ⟨err, ⟨h3, h4⟩ | ⟨u', h3, h4, _⟩ | ⟨a, h3, p, e', h4, h5, h6⟩⟩
      · exact .inl ⟨h3.symm, err, h4⟩
      · exact .inr (.inl (h3 ▸ h4))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl
        · exact absurd h4 (quiet_col _)
        · exact .inr (.inr ⟨p, e', h4, (hap p h4 _).1 h5⟩)
        · exact absurd h4 (quiet_col _)
    · rintro (⟨h3, err, h4⟩ | h3 | ⟨p, err, h4, h5⟩)
      · exact ⟨err, .inl ⟨h3.symm, h4⟩⟩
      · exact ⟨_, .inr (.inl ⟨u, rfl, h3, rfl⟩)⟩
      · exact ⟨err, .inr (.inr ⟨e, by simp, p, err, h4, (hap p h4 _).2 h5, rfl⟩)⟩

theorem stmtAt_ok {out : List (String × Col)} {s : Scan} {rows : List (List Value)} : Stmt.Ev M T ⟨out, s, false⟩ (.ok rows) ↔
    ∃ us, (∃ l, Scan.Ev M (.mk T []) .empty s (.ok l) ∧ l.mapM (Asn.vals · (out.map (·.2.id))) = some us) ∧ rows.Perm us := by
  constructor
  · intro h
    cases h with
    | rows h1 h2 h3 => exact ⟨_, ⟨_, h1, h2⟩, h3⟩
  · rintro ⟨us, ⟨l, h1, h2⟩, h3⟩
    exact .rows h1 h2 h3

theorem update_agree (hP : Helpers M) (ht : t.Sound) {b : ColId} (hb : ∀ i ∈ t.ids, i < b) {c : Expr} {sets : List (Option Expr)}
    (hl : sets.length = t.cols.length) (hany : ∃ e, some e ∈ sets) (hr : ∀ e, some e ∈ sets → ∀ i ∈ e.reads, i ∈ t.ids) {names : List String}
    (hnm : names.length = t.cols.length) :
    Alike (Stmt.Ev M T ⟨names.zip (fresh (b + 1) t.cols), updateScan .asIs b t c sets, false⟩) (Dml.Ev M (.mk T []) t (.update c sets)) := by
  let x : Ctx := .mk T []
  let v := new b "holds" boolT
  let vs := fresh (b + 1) t.cols
  let ps := vs.zip ((t.cols.zip sets).map (setExpr v))
  let s := Scan.project (hd (v :: vs)) ps (t.scan.plus [(v, c)])
  let row (q : Asn × Value) := tagged t.cols v q
  let row' (q : (Asn × Value) × List Value) : Asn := ((row q.1).with (.of (vs.map (·.id)) q.2)).only (hd (v :: vs)).ids
  have hk : AllKept vs := fresh_kept ht.types
  have hn : (vs.map (·.id)).Nodup := fresh_nodup
  have hvl : vs.length = t.cols.length := fresh_length
  have hel : ((t.cols.zip sets).map (setExpr v)).length = vs.length := by simp [hvl, hl]
  have hp1 : ps.map (·.2) = (t.cols.zip sets).map (setExpr v) := zip_snd hel.symm
  have hp2 : ps.map (·.1.id) = vs.map (·.id) := by
    rw [show (fun p : Col × Expr => p.1.id) = (·.id) ∘ (·.1) from rfl, ← List.map_map, zip_fst hel.symm]
  have hne : ∀ i ∈ (hd t.cols).ids, i ≠ v.id := fun i hi => by rw [ht.types.ids] at hi; exact Nat.ne_of_lt (hb i hi)
  have tag : ∀ q, row q v.id = some q.2 := fun q => tagged_tag rfl
  have same : ∀ q, Asn.Same t.ids (row q) q.1 := fun q => by have := tagged_same (q := q) hne; rwa [ht.types.ids] at this
  have hvsv : v.id ∉ vs.map (·.id) := fun h => by
    obtain ⟨d, h1, h2⟩ := List.mem_map.1 h
    have := (mem_fresh h1).1.1
    rw [h2] at this
    exact Nat.not_succ_le_self b this
  have hallk : AllKept (v :: vs) := by intro d hd'; rcases List.mem_cons.1 hd' with rfl | h; rfl; exact hk d h
  have tag' : ∀ q, row' q v.id = some q.1.2 := fun q => by
    show Asn.only _ _ v.id = _
    rw [only_of (by rw [hallk.ids]; simp), with_other hvsv, tag]
  have val' : ∀ q, q.2.length = vs.length → (row' q).vals (vs.map (·.id)) = some q.2 := fun q hq => by
    rw [vals_same (only_same (by rw [hallk.ids]; intro i hi; exact List.mem_cons_of_mem _ hi))]
    exact vals_with hn (by rw [hq, List.length_map])
  have hset : ∀ d ∈ t.cols.zip sets, d.1.id ∈ t.ids ∧ ∀ e, d.2 = some e → ∀ i ∈ e.reads, i ∈ t.ids := fun d hd' =>
    ⟨List.mem_map_of_mem (List.of_mem_zip hd').1, fun e he => hr e (he ▸ (List.of_mem_zip hd').2)⟩
  -- the rows of the first scan
  have h1 : ∀ l, Scan.Ev M x .empty (t.scan.plus [(v, c)]) (.ok l) ↔ ∃ ts, Scan.Ev M x .empty t.scan (.ok ts) ∧ ∃ qs : List (Asn × Value),
      qs.map (·.1) = ts ∧ (∀ q ∈ qs, Expr.Ev M x .empty q.1 c (.ok q.2)) ∧ l = qs.map row := fun l => plus_ok
  -- the new values
  have hvals : ∀ q ws, Exprs.Ev M x .empty (row q) (ps.map (·.2)) (.ok ws) ↔ Each (NewValue M x q.1 q.2) (t.cols.zip sets) ws := fun q ws => by
    rw [hp1, exprs_each]
    exact ⟨each_imp fun d hd' w _ => (setExpr_ok (tag q) (same q _ (hset d hd').1) fun e he => (same q).sub ((hset d hd').2 e he)).1,
      each_imp fun d hd' w _ => (setExpr_ok (tag q) (same q _ (hset d hd').1) fun e he => (same q).sub ((hset d hd').2 e he)).2⟩
  have hs : ∀ l, Scan.Ev M x .empty s (.ok l) ↔ ∃ ts, Scan.Ev M x .empty t.scan (.ok ts) ∧ ∃ qs : List ((Asn × Value) × List Value),
      qs.map (·.1.1) = ts ∧ (∀ q ∈ qs, Expr.Ev M x .empty q.1.1 c (.ok q.1.2) ∧ Each (NewValue M x q.1.1 q.1.2) (t.cols.zip sets) q.2) ∧
      l = qs.map row' := fun l => by
    show Scan.Ev M x .empty (Scan.project (hd (v :: vs)) ps _) _ ↔ _
    simp only [project_map, h1, hp2]
    constructor
    · rintro ⟨_, ⟨ts, h2, qs, rfl, h3, rfl⟩, rs, h4, h5, rfl⟩
      have h6 : Each (fun q ws => Exprs.Ev M x .empty (row q) (ps.map (·.2)) (.ok ws)) (qs.map id) (rs.map (·.2)) := by
        rw [List.map_id, ← each_map_left (R := fun r ws => Exprs.Ev M x .empty r (ps.map (·.2)) (.ok ws)) row, ← h4]
        exact .of_map _ _ h5
      obtain ⟨zs, h7, h8, h9⟩ := each_pairs.1 h6
      refine ⟨_, h2, zs, by rw [← h7, List.map_map]; rfl, fun z hz => ⟨h3 _ (h7 ▸ List.mem_map_of_mem hz), (hvals _ _).1 (h8 z hz)⟩, ?_⟩
      have h10 : rs.map (·.1) = zs.map fun z => row z.1 := by rw [h4, ← h7, List.map_map]; rfl
      rw [← zip_pairs rs, h9, h10, List.zip_map', List.map_map]
      rfl
    · rintro ⟨ts, h2, qs, rfl, h3, rfl⟩
      exact ⟨_, ⟨_, h2, qs.map (·.1), by simp [Function.comp_def], by simpa using fun a b c h => (h3 _ h).1, rfl⟩, qs.map fun q => (row q.1, q.2),
        by simp [Function.comp_def], by
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          exact fun q hq => (hvals _ _).2 (h3 q hq).2, by simp only [List.map_map]; rfl⟩
  have hlen : ∀ {q : (Asn × Value) × List Value}, Each (NewValue M x q.1.1 q.1.2) (t.cols.zip sets) q.2 → q.2.length = vs.length := fun h => by
    rw [← Core.Each.length h, List.length_zip, hl, hvl]; simp
  have hin : ∀ i ∈ vs.map (·.id), i ∈ s.head.ids := fun i hi => by
    show i ∈ (hd (v :: vs)).ids
    rw [hallk.ids]; exact List.mem_cons_of_mem _ hi
  have hlim := limited_ev (M := M) (x := x) (o := .empty) hP (s := s) (b := b + 1 + vs.length) (when_ := at_ v) (vs := vs) (ls := t.limits)
    (fun d hd' => by
      rcases List.mem_cons.1 hd' with rfl | h
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_add_right _ _)
      · rw [hvl]; exact (mem_fresh h).1.2)
    (fun d hd' => hin _ (List.mem_map_of_mem hd')) quiet_col ht.limits
    (fun l hl' r hr' => by
      obtain ⟨ts, _, qs, _, h3, rfl⟩ := (hs l).1 hl'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr'
      exact ⟨⟨_, is_at (tag' q)⟩, _, val' q (hlen (h3 q hq).2)⟩)
  have hfine : ∀ q : (Asn × Value) × List Value, Each (NewValue M x q.1.1 q.1.2) (t.cols.zip sets) q.2 →
      (Fitting M x .empty (at_ v) vs t.limits (row' q) ↔ (q.1.2 = some (.bool true) → fitsAll t.limits q.2 = true)) := fun q hq =>
    fine_iff (is_at (tag' q)) (val' q (hlen hq))
  have hout : (names.zip vs).map (·.2.id) = vs.map (·.id) := by
    rw [show (fun p : String × Col => p.2.id) = (·.id) ∘ (·.2) from rfl, ← List.map_map, zip_snd (hnm.trans hvl.symm)]
  -- lists of the statement as one list of pairs
  have pairs : ∀ {ts : List Asn} {cs : List Value} {ns : List (List Value)}, Each (fun r u => Expr.Ev M x .empty r c (.ok u)) ts cs →
      Each (fun p r => Each (NewValue M x p.1 p.2) (t.cols.zip sets) r) (ts.zip cs) ns → ∃ qs : List ((Asn × Value) × List Value), ts = qs.map (·.1.1) ∧
        cs = qs.map (·.1.2) ∧ ns = qs.map (·.2) ∧ ∀ q ∈ qs, Expr.Ev M x .empty q.1.1 c (.ok q.1.2) ∧ Each (NewValue M x q.1.1 q.1.2) (t.cols.zip sets) q.2 := by
    intro ts cs ns h2 h3
    rw [← List.map_id ts] at h2
    obtain ⟨ps, h4, h5, rfl⟩ := each_pairs.1 h2
    subst h4
    rw [zip_pairs, ← List.map_id ps] at h3
    obtain ⟨qs, h6, h7, rfl⟩ := each_pairs.1 h3
    subst h6
    exact ⟨qs, by simp [Function.comp_def], by simp [Function.comp_def], rfl, fun q hq => ⟨h5 _ (List.mem_map_of_mem hq), h7 q hq⟩⟩
  constructor
  · intro rows
    rw [stmtAt_ok]
    simp only [show fresh (b + 1) t.cols = vs from rfl, hout]
    show (∃ us, (∃ l, Scan.Ev M x .empty (s.limited .asIs (b + 1 + vs.length) (at_ v) vs t.limits) (.ok l) ∧ _) ∧ _) ↔ _
    simp only [hlim.1, hs]
    constructor
    · rintro ⟨us, ⟨_, ⟨ts, h2, qs, h3, h4, rfl⟩, h5, h6⟩, h7⟩
      rw [mapM_fun (k := (·.2)) fun q hq => val' q (hlen (h4 q hq).2)] at h6
      subst h6 h3
      refine .update h2 (vs := qs.map (·.1.2)) (.of_map _ _ fun q hq => (h4 q hq).1) (new := qs.map (·.2)) ?_ ?_ h7
      · rw [List.zip_map']; exact .of_map _ _ fun q hq => (h4 q hq).2
      · rw [List.zip_map']
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact fun q hq => (hfine q (h4 q hq).2).1 (h5 _ (List.mem_map_of_mem hq))
    · intro h
      cases h with
      | update h2 h3 h4 h5 h6 =>
        obtain ⟨qs, rfl, rfl, rfl, h7⟩ := pairs h3 h4
        rw [List.zip_map'] at h5
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h5
        refine ⟨_, ⟨_, ⟨_, h2, qs, rfl, h7, rfl⟩, ?_, (mapM_fun (k := (·.2)) fun q hq => val' q (hlen (h7 q hq).2)).2 rfl⟩, h6⟩
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact fun q hq => (hfine q (h7 q hq).2).2 (h5 q hq)
  · simp only [stmt_err]
    show (∃ e, Scan.Ev M x .empty (s.limited .asIs (b + 1 + vs.length) (at_ v) vs t.limits) (.error e)) ↔ _
    have hserr : ∀ e, Scan.Ev M x .empty s (.error e) ↔ (Scan.Ev M x .empty t.scan (.error e) ∨ ∃ ts, Scan.Ev M x .empty t.scan (.ok ts) ∧ ∃ r ∈ ts,
        Expr.Ev M x .empty r c (.error e)) ∨ ∃ l, Scan.Ev M x .empty (t.scan.plus [(v, c)]) (.ok l) ∧ ∃ r ∈ l, Exprs.Ev M x .empty r (ps.map (·.2)) (.error e) := fun e => by
      show Scan.Ev M x .empty (Scan.project (hd (v :: vs)) ps _) _ ↔ _
      rw [project_err, plus_err]
    -- an error of a new value
    have hbad : ∀ q : Asn × Value, (∃ w, q.1.vals t.ids = some w) → ((∃ e, Exprs.Ev M x .empty (row q) (ps.map (·.2)) (.error e)) ↔ ∃ e, some e ∈ sets ∧
        ((q.2 = some (.bool true) ∧ ∃ err, Expr.Ev M x .empty q.1 e (.error err)) ∨ q.2.isBoolish = false ∨
          ∃ p err, Apart M e p ∧ Expr.Ev M x .empty q.1 p (.error err))) := fun q hq => by
      have hcol : ∀ d ∈ t.cols.zip sets, ∃ w, row q d.1.id = some w := fun d hd' => by
        obtain ⟨w, hw⟩ := hq
        rw [same q _ (hset d hd').1]
        obtain ⟨u, _, _, h⟩ := each_mem (each_mapM.1 hw) _ (hset d hd').1
        exact ⟨u, h⟩
      have hd1 : ∀ d ∈ t.cols.zip sets, _ := fun d hd' =>
        setExpr_err (M := M) (x := x) (c := d) (tag q) (hcol d hd') fun e he => (same q).sub ((hset d hd').2 e he)
      rw [hp1]
      simp only [exprs_err, List.mem_map]
      constructor
      · rintro ⟨e, _, ⟨d, h2, rfl⟩, h3⟩
        obtain ⟨a, h4, h5⟩ := (hd1 d h2).1 ⟨e, h3⟩
        exact ⟨a, h4 ▸ (List.of_mem_zip h2).2, h5⟩
      · rintro ⟨a, h2, h3⟩
        have h4 : some a ∈ (t.cols.zip sets).map (·.2) := by rw [zip_snd hl.symm]; exact h2
        obtain ⟨d, h5, h6⟩ := List.mem_map.1 h4
        obtain ⟨e, h7⟩ := (hd1 d h5).2 ⟨a, h6, h3⟩
        exact ⟨e, _, ⟨d, h5, rfl⟩, h7⟩
    have hrow : ∀ {ts : List Asn}, Scan.Ev M x .empty t.scan (.ok ts) → ∀ r ∈ ts, ∃ w, r.vals t.ids = some w := fun h r hr' => ⟨_, ht.vals h hr'⟩
    have hsets : (t.cols.zip sets).map (·.2) = sets := zip_snd hl.symm
    constructor
    · rintro ⟨e, h⟩
      rcases hlim.2.1 ⟨e, h⟩ with ⟨e, h⟩ | ⟨l, h2, r, h3, h4⟩
      · rcases (hserr e).1 h with (h | ⟨ts, h2, r, h3, h4⟩) | ⟨l, h2, r, h3, h4⟩
        · exact ⟨e, .scanErr (by simp) h⟩
        · exact ⟨e, .updateCond h2 h3 h4⟩
        · obtain ⟨ts, h5, qs, rfl, h6, rfl⟩ := (h1 l).1 h2
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h3
          have h7 : Each (fun r u => Expr.Ev M x .empty r c (.ok u)) (qs.map (·.1)) (qs.map (·.2)) := .of_map _ _ h6
          obtain ⟨a, h8, ⟨h9, err, h10⟩ | h9 | ⟨p, err, h9, h10⟩⟩ := (hbad q (hrow h5 _ (List.mem_map_of_mem hq))).1 ⟨e, h4⟩
          · exact ⟨err, .updateErr h5 h7 (r := q.1) (by rw [zip_pairs, ← h9]; exact hq) (by rwa [hsets]) h10⟩
          · exact ⟨_, .updateBad h5 h7 (List.mem_map_of_mem hq) h9⟩
          · exact ⟨err, .updateEarly h5 h7 (List.mem_map_of_mem hq) (by rwa [hsets]) h9 h10⟩
      · obtain ⟨ts, h5, qs, rfl, h6, rfl⟩ := (hs l).1 h2
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h3
        have h7 : Each (fun r u => Expr.Ev M x .empty r c (.ok u)) (qs.map (·.1.1)) (qs.map (·.1.2)) := .of_map _ _ fun q hq => (h6 q hq).1
        rcases h4 with h4 | ⟨u, h4, h8⟩
        · rw [hfine q (h6 q hq).2, Classical.not_imp] at h4
          refine ⟨_, .updateUnfit h5 h7 (new := qs.map (·.2)) (r := q.2) ?_ ?_ (by simpa using h4.2)⟩
          · rw [List.zip_map']; exact .of_map _ _ fun q hq => (h6 q hq).2
          · rw [List.zip_map']; exact List.mem_map.2 ⟨q, hq, by rw [h4.1]⟩
        · cases (is_at (tag' q) _).1 h4
          exact ⟨_, .updateBad h5 h7 (List.mem_map_of_mem hq) h8⟩
    · rintro ⟨e, h⟩
      have back : ∀ {ts : List Asn} {cs : List Value} {r u}, Scan.Ev M x .empty t.scan (.ok ts) → Each (fun r u => Expr.Ev M x .empty r c (.ok u)) ts cs →
          (r, u) ∈ ts.zip cs → (∃ e, some e ∈ sets ∧ ((u = some (.bool true) ∧ ∃ err, Expr.Ev M x .empty r e (.error err)) ∨ u.isBoolish = false ∨
            ∃ p err, Apart M e p ∧ Expr.Ev M x .empty r p (.error err))) → ∃ e, Scan.Ev M x .empty (s.limited .asIs (b + 1 + vs.length) (at_ v) vs t.limits) (.error e) := by
        intro ts cs r u h2 h3 h4 h5
        rw [← List.map_id ts] at h3
        obtain ⟨qs, h6, h7, rfl⟩ := each_pairs.1 h3
        subst h6
        rw [zip_pairs] at h4
        obtain ⟨e, h8⟩ := (hbad (r, u) (hrow h2 _ (List.mem_map_of_mem h4))).2 h5
        exact hlim.2.2 (.inl ⟨e, (hserr e).2 (.inr ⟨_, (h1 _).2 ⟨_, h2, qs, rfl, h7, rfl⟩, _, List.mem_map_of_mem h4, h8⟩)⟩)
      cases h with
      | updateCond h2 h3 h4 => exact hlim.2.2 (.inl ⟨e, (hserr e).2 (.inl (.inr ⟨_, h2, _, h3, h4⟩))⟩)
      | updateErr h2 h3 h4 h5 h6 => rw [hsets] at h5; exact back h2 h3 h4 ⟨_, h5, .inl ⟨rfl, _, h6⟩⟩
      | updateEarly h2 h3 h4 h5 h6 h7 =>
        rw [hsets] at h5
        obtain ⟨u, _, h8, _⟩ := each_mem h3 _ h4
        exact back h2 h3 h8 ⟨_, h5, .inr (.inr ⟨_, _, h6, h7⟩)⟩
      | updateBad h2 h3 h4 h5 =>
        rename_i ts cs u
        obtain ⟨a, ha⟩ := hany
        have : ∃ r, (r, u) ∈ ts.zip cs := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h4
          have := Core.Each.length h3
          exact ⟨ts[i], List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩⟩
        obtain ⟨r, h6⟩ := this
        exact back h2 h3 h6 ⟨a, ha, .inr (.inl h5)⟩
      | updateUnfit h2 h3 h4 h5 h6 =>
        obtain ⟨qs, rfl, rfl, rfl, h7⟩ := pairs h3 h4
        rw [List.zip_map'] at h5
        obtain ⟨q, hq, h8⟩ := List.mem_map.1 h5
        obtain ⟨h9, rfl⟩ := Prod.mk.inj h8
        refine hlim.2.2 (.inr ⟨_, (hs _).2 ⟨_, h2, qs, rfl, h7, rfl⟩, _, List.mem_map_of_mem hq, ?_⟩)
        rw [hfine q (h7 q hq).2, h6]
        simp [h9]
      | scanErr _ h => exact hlim.2.2 (.inl ⟨e, (hserr e).2 (.inl (.inl h))⟩)

end Flowtract.GoogleSql.Tree

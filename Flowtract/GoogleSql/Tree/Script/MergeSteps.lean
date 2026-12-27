import Flowtract.GoogleSql.Tree.Script.Merged
import Flowtract.GoogleSql.Tree.Script.Settled

/-!
# Flowtract.GoogleSql.Tree.Script.MergeSteps — the three queries of a MERGE, one after the other

`merge_steps`: with the results of the first two queries stored in between, the last one leaves the rows that the statement
leaves, and one of them can fail exactly if the statement can.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each Row SqlType)
open Build

variable {M : Meaning} {T : Tables} {t : Target} {x y : Ctx} {s : Scan} {on : Expr} {cs : List Clause}

/-- 意味: テーブルにある行が、もう一度書き込んでも変わらないこと。書き込まれた行は、どれもそうである（`Row.write_again`）。 -/
def Target.Settled (M : Meaning) (x : Ctx) (t : Target) : Prop :=
  ∀ ts, Scan.Ev M x .empty t.scan (.ok ts) → ∀ r ∈ ts, Row.write (t.val r) t.types = some (t.val r)

section
variable (ht : t.Sound)
include ht

theorem Target.Sound.has {ts : List Asn} (h : Scan.Ev M x .empty t.scan (.ok ts)) : ∀ q ∈ ts.zipIdx, t.Has q.1 := fun _ hq =>
  ht.rows h _ (List.fst_mem_of_mem_zipIdx hq)

theorem write_row {ts : List Asn} (h : Scan.Ev M x .empty t.scan (.ok ts)) (hk : t.Settled M x) : ∀ q ∈ ts.zipIdx, Row.write (t.row q) (t.types ++ [.int64]) = some (t.row q) := by
  intro q hq
  have h1 := ht.has h q hq
  have h2 : (t.val q.1).length = t.types.length := by rw [h1.length, Target.types, allKept_types ht.types]; simp [Target.ids]
  unfold Target.row
  rw [write_append h2, hk ts h _ (List.fst_mem_of_mem_zipIdx hq)]
  have h3 := write_int (i := some ((q.2 : Int) + 1)) (v := []) (ts := [])
  simp only [Option.map_some] at h3
  rw [h3]
  have h4 : Row.write [] [] = some [] := Row.write_asIs rfl []
  rw [h4]; rfl

/-- 意味: 最初の問い合わせの結果を書き込んだもの。 -/
theorem step_old (hP : Helpers M) {b : ColId} (hb : ∀ i ∈ t.ids, i < b) (hk : t.Settled M (.mk T [])) :
    let N := stmtOf (t.cols ++ [(mergeCols b t).row]) (numberScan (mergeCols b t) t)
    (∀ R, Put N.types (Stmt.Ev M T N) (.ok R) ↔ ∃ ts, Scan.Ev M (.mk T []) .empty t.scan (.ok ts) ∧ Core.InInt64 ts.length ∧ R.Perm (ts.zipIdx.map t.row)) ∧
    ((∃ e, Put N.types (Stmt.Ev M T N) (.error e)) ↔
      (∃ e, Scan.Ev M (.mk T []) .empty t.scan (.error e)) ∨ ∃ ts, Scan.Ev M (.mk T []) .empty t.scan (.ok ts) ∧ ¬ Core.InInt64 ts.length) := by
  intro N
  have h1 := number_ev (M := M) (T := T) (k := mergeCols b t) hP ht rfl (fun h => Nat.lt_irrefl _ (hb _ h))
  have hT : N.types = t.types ++ [.int64] := by rw [stmtOf_types, List.filterMap_append]; rfl
  have hw : ∀ {ts : List Asn} {res : List (List Value)}, Scan.Ev M (.mk T []) .empty t.scan (.ok ts) → res.Perm (ts.zipIdx.map t.row) → writeAll N.types res = some res := by
    intro ts res h2 h3
    rw [hT]
    refine mapM_id fun r hr => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (h3.mem_iff.1 hr)
    exact write_row ht h2 hk q hq
  constructor
  · intro R
    rw [put_ok]
    constructor
    · rintro ⟨res, h2, h3⟩
      obtain ⟨ts, h4, h5, h6⟩ := (h1.1 res).1 h2
      rw [hw h4 h6] at h3; cases h3
      exact ⟨ts, h4, h5, h6⟩
    · rintro ⟨ts, h4, h5, h6⟩
      exact ⟨R, (h1.1 R).2 ⟨ts, h4, h5, h6⟩, hw h4 h6⟩
  · rw [put_err, h1.2]
    refine or_iff_left ?_
    rintro ⟨res, h2, h3⟩
    obtain ⟨ts, h4, h5, h6⟩ := (h1.1 res).1 h2
    rw [hw h4 h6] at h3; cases h3

/-- 意味: 書き込んだ値の並び。書き込めないときは意味を持たない。 -/
def put (t : Target) (v : List Value) : List Value := (Row.write v t.types).getD []

/-- 意味: 2 番目の問い合わせの結果の 1 行を、書き込んだもの。 -/
def Act.toLine (t : Target) (z : Act) : Line := (z.1.target, z.2.1, put t (t.line z.2.2))

/-- 意味: 書く行が、どれも書き込めること。 -/
def Storable (t : Target) (zs : List Act) : Prop := ∀ v ∈ news zs, (Row.write v t.types).isSome = true

omit ht in
theorem line_stored {zs : List Act} : Storable t zs ↔ ∀ z ∈ zs, (Row.write (t.line z.2.2) t.types).isSome = true := by
  constructor
  · intro h z hz
    cases hw : z.2.2 with
    | some v => exact h v (List.mem_filterMap.2 ⟨z, hz, hw⟩)
    | none =>
      obtain ⟨v, h1⟩ := write_nulls (n := t.cols.length) (ts := t.types)
      show (Row.write (t.cols.map fun _ => none) t.types).isSome = true
      rw [List.map_const', h1]; rfl
  · intro h v hv
    obtain ⟨z, hz, h1⟩ := List.mem_filterMap.1 hv
    have := h z hz
    rwa [h1] at this

omit ht in
theorem write_line {z : Act} : Row.write (z.line t) (.int64 :: .int64 :: t.types) =
    (Row.write (t.line z.2.2) t.types).map fun v => (z.1.target.map fun (i : Nat) => .int (i + 1)) :: some (.int z.2.1) :: v := by
  have h1 := write_int (i := z.1.target.map fun (i : Nat) => (i : Int) + 1) (v := some (.int z.2.1) :: t.line z.2.2) (ts := .int64 :: t.types)
  have h2 := write_int (i := some (z.2.1 : Int)) (v := t.line z.2.2) (ts := t.types)
  simp only [Option.map_map, Option.map_some] at h1 h2
  unfold Act.line
  refine h1.trans ?_
  rw [h2, Option.map_map]; rfl

omit ht in
theorem lines_ok {zs : List Act} (h : Storable t zs) : writeAll (.int64 :: .int64 :: t.types) (zs.map (Act.line t)) = some ((zs.map (Act.toLine t)).map Line.vals) := by
  rw [List.map_map]
  refine (mapM_fun fun z hz => ?_).2 rfl
  have h1 := (line_stored).1 h z hz
  obtain ⟨v, h2⟩ := Option.isSome_iff_exists.1 h1
  rw [write_line, h2]
  simp [Line.vals, Act.toLine, put, h2]

omit ht in
theorem lines_none {zs : List Act} (h : ¬ Storable t zs) : writeAll (.int64 :: .int64 :: t.types) (zs.map (Act.line t)) = none := by
  refine mapM_none.2 ?_
  rw [line_stored] at h
  simp only [Classical.not_forall] at h
  obtain ⟨z, hz, h1⟩ := h
  refine ⟨_, List.mem_map_of_mem hz, ?_⟩
  rw [write_line, Option.not_isSome_iff_eq_none.1 h1]; rfl

/-- 意味: 2 番目の問い合わせの結果を書き込んだもの。 -/
theorem step_acts (hP : Helpers M) {b : ColId} (hd3 : Apart3 t s b) {T1 : Tables} {old : String} {ts : List Asn} (hts : Scan.Ev M (.mk T []) .empty t.scan (.ok ts))
    {R : List (List Value)} (hR : R.Perm (ts.zipIdx.map t.row)) (hT : ∀ r, T1 old r ↔ r = .ok (R.map store)) (hon : ∀ i ∈ on.reads, i ∈ t.ids ++ s.head.ids)
    (hc : ClausesOk t s cs) (h1 : SameParts M (.mk T []) (.mk T1 []) s on cs) (h2 : SameParts M (.mk T1 []) (.mk T []) s on cs) :
    let k := mergeCols b t
    let N := stmtOf (k.row :: k.act :: k.vals) (actScan .asIs k t old s on cs)
    (∀ A, Put N.types (Stmt.Ev M T1 N) (.ok A) ↔ ∃ zs : List Act, JoinOf M (.mk T []) t s on ts.zipIdx (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M (.mk T []) cs) ∧
      (∀ z ∈ zs, z.Fits t) ∧ Storable t zs ∧ A.Perm ((zs.map (Act.toLine t)).map Line.vals)) ∧
    ((∃ e, Put N.types (Stmt.Ev M T1 N) (.error e)) ↔ ActsFail M (.mk T []) t s on cs ts.zipIdx ∨
      ∃ zs : List Act, JoinOf M (.mk T []) t s on ts.zipIdx (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M (.mk T []) cs) ∧ (∀ z ∈ zs, z.Fits t) ∧ ¬ Storable t zs) := by
  intro k N
  have h3 := acts_agree (M := M) (T := T1) hP hd3 ht (ht.has hts) hR hT hon hc
  have hty : N.types = .int64 :: .int64 :: t.types := by
    rw [stmtOf_types]
    exact congrArg (fun l => SqlType.int64 :: SqlType.int64 :: l) fresh_types
  have hback : ∀ res, Stmt.Ev M T1 N (.ok res) ↔ ∃ zs : List Act, JoinOf M (.mk T []) t s on ts.zipIdx (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M (.mk T []) cs) ∧
      (∀ z ∈ zs, z.Fits t) ∧ res.Perm (zs.map (Act.line t)) := fun res =>
    (h3.1 res).trans ⟨fun ⟨zs, h4, h5, h6⟩ => ⟨zs, h2.join h4, fun z hz => h2.act (h5 z hz), h6⟩, fun ⟨zs, h4, h5, h6⟩ => ⟨zs, h1.join h4, fun z hz => h1.act (h5 z hz), h6⟩⟩
  have hst : ∀ {zs : List Act} {m}, writeAll (.int64 :: .int64 :: t.types) (zs.map (Act.line t)) = some m → Storable t zs := fun {zs m} h =>
    Classical.byContradiction fun hn => by rw [lines_none hn] at h; cases h
  rw [hty]
  constructor
  · intro A
    rw [put_ok]
    constructor
    · rintro ⟨res, h4, h5⟩
      obtain ⟨zs, h6, h7, h8, h9⟩ := (hback res).1 h4
      obtain ⟨m, h10, h11⟩ := mapM_shuffle h9 h5
      have h12 := hst h10
      cases (lines_ok h12).symm.trans h10
      exact ⟨zs, h6, h7, h8, h12, h11⟩
    · rintro ⟨zs, h6, h7, h8, h9, h10⟩
      obtain ⟨res, h11, h12⟩ := perm_mapM.2 ⟨_, lines_ok h9, h10⟩
      exact ⟨res, (hback res).2 ⟨zs, h6, h7, h8, h11⟩, h12⟩
  · rw [put_err]
    refine or_congr (h3.2.trans ⟨h2.fail, h1.fail⟩) ⟨?_, ?_⟩
    · rintro ⟨res, h4, h5⟩
      obtain ⟨zs, h6, h7, h8, h9⟩ := (hback res).1 h4
      refine ⟨zs, h6, h7, h8, fun h => ?_⟩
      obtain ⟨m, h10, _⟩ := perm_mapM.2 ⟨_, lines_ok h, .refl _⟩
      obtain ⟨a, h11, h12⟩ := mapM_none.1 h5
      have := mapM_none (f := (Row.write · (.int64 :: .int64 :: t.types))).2 ⟨a, h9.mem_iff.1 h11, h12⟩
      exact absurd ((lines_ok h).symm.trans this) nofun
    · rintro ⟨zs, h6, h7, h8, h9⟩
      exact ⟨_, (hback _).2 ⟨zs, h6, h7, h8, .refl _⟩, lines_none h9⟩

/-- 意味: 結合の結果に許される最後の行。 -/
def finalRows (t : Target) (ts : List (Asn × Nat)) (zs : List Act) : List (List Value) :=
  ((ts.filter fun q => spared zs q.2).map fun q => t.val q.1) ++ (news zs).map (put t)

omit ht in
theorem put_fixed {v : List Value} (h : (Row.write v t.types).isSome = true) : Row.write (put t v) t.types = some (put t v) := by
  obtain ⟨w, h1⟩ := Option.isSome_iff_exists.1 h
  simp only [put, h1, Option.getD_some]
  exact Row.write_again h1

omit ht in
theorem final_fixed {ts : List Asn} (hts : Scan.Ev M x .empty t.scan (.ok ts)) (hk : t.Settled M x) {zs : List Act} (hs : Storable t zs) :
    ∀ r ∈ finalRows t ts.zipIdx zs, Row.write r t.types = some r := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    exact hk ts hts _ (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hq).1)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    exact put_fixed (hs v hv)

/-- 意味: 最後の問い合わせの結果を書き込んだもの。 -/
theorem step_last (hP : Helpers M) {b : ColId} (hb : ∀ i ∈ t.ids, i < b) {T2 : Tables} {old acts : String} {ts : List Asn} {M' : Meaning} {x' : Ctx}
    (hts : Scan.Ev M' x' .empty t.scan (.ok ts)) (hk : t.Settled M' x')
    {R A : List (List Value)} (hR : R.Perm (ts.zipIdx.map t.row)) (hO : ∀ r, T2 old r ↔ r = .ok (R.map store)) {zs : List Act} (hz : ∀ z ∈ zs, z.Is M' x' cs)
    (hc : ClausesOk t s cs) (hs : Storable t zs) (hA : A.Perm ((zs.map (Act.toLine t)).map Line.vals)) (hT : ∀ r, T2 acts r ↔ r = .ok (A.map store)) :
    let N := stmtOf t.cols (mergeScan (mergeCols b t) t old acts cs)
    (∀ rows, Put N.types (Stmt.Ev M T2 N) (.ok rows) ↔ ¬ Clashing cs zs ∧ rows.Perm (finalRows t ts.zipIdx zs)) ∧
    ((∃ e, Put N.types (Stmt.Ev M T2 N) (.error e)) ↔ Many zs) := by
  intro N
  have hlen : ∀ z ∈ zs, (t.line z.2.2).length = t.cols.length := by
    intro z hm
    have h := (hz z hm).2
    unfold Wrote at h
    cases hw : written cs z.2.1 with
    | none => rw [hw] at h; rw [h]; simp [Target.line]
    | some es =>
      rw [hw] at h
      obtain ⟨vs, h1, h2⟩ := h
      obtain ⟨c, h3, h4⟩ := mem_of_written hw
      rw [h1]
      exact (Exprs.ev_length h2).trans (hc.length c h3 es h4)
  have hl : ∀ a ∈ zs.map (Act.toLine t), a.2.2.length = t.cols.length := by
    intro a ha
    obtain ⟨z, hm, rfl⟩ := List.mem_map.1 ha
    obtain ⟨v, h1⟩ := Option.isSome_iff_exists.1 ((line_stored).1 hs z hm)
    show (put t (t.line z.2.2)).length = _
    simp only [put, h1, Option.getD_some]
    rw [written_len h1, hlen z hm]
  have h1 := last_agree (M := M) (T := T2) hP ht hb (ht.has hts) hR hO (cs := cs) hl hA hT
  have hbad : (∃ a ∈ zs.map (Act.toLine t), Line.Bad (zs.map (Act.toLine t)) a) ↔ Many zs := by
    have : (∃ a ∈ zs.map (Act.toLine t), Line.Bad (zs.map (Act.toLine t)) a) ↔ ∃ z ∈ zs, Line.Bad (zs.map (Act.toLine t)) (z.toLine t) :=
      ⟨fun ⟨a, ha, h⟩ => by obtain ⟨z, hm, rfl⟩ := List.mem_map.1 ha; exact ⟨z, hm, h⟩, fun ⟨z, hm, h⟩ => ⟨_, List.mem_map_of_mem hm, h⟩⟩
    rw [this]
    refine exists_congr fun z => and_congr_right fun _ => ?_
    unfold Line.Bad
    rw [List.filter_map, List.length_map]
    exact .rfl
  have hclash : (∃ a ∈ zs.map (Act.toLine t), Line.Clash cs (zs.map (Act.toLine t)) a) ↔ Clashing cs zs := by
    constructor
    · rintro ⟨_, ha, h1, h2, h3⟩
      obtain ⟨z, hm, rfl⟩ := List.mem_map.1 ha
      rw [List.filter_map, List.length_map] at h3
      exact ⟨z, hm, h1, h2, h3⟩
    · rintro ⟨z, hm, h1, h2, h3⟩
      refine ⟨_, List.mem_map_of_mem hm, h1, h2, ?_⟩
      rw [List.filter_map, List.length_map]
      exact h3
  have hall : (∀ a ∈ zs.map (Act.toLine t), ¬ Line.Clash cs (zs.map (Act.toLine t)) a) ↔ ¬ Clashing cs zs := by rw [← hclash]; simp
  have hrows : ((ts.zipIdx.filter (keeps (zs.map (Act.toLine t)))).map fun q => t.val q.1) ++
      ((zs.map (Act.toLine t)).filter fun a => (written cs a.2.1).isSome).map (·.2.2) = finalRows t ts.zipIdx zs := by
    unfold finalRows
    congr 1
    · congr 1
      refine List.filter_congr fun q _ => ?_
      unfold keeps spared
      rw [List.any_map]; rfl
    · unfold news
      rw [List.filter_map, List.map_map]
      have : ∀ l : List Act, (∀ z ∈ l, z.Is M' x' cs) →
          (l.filter ((fun a : Line => (written cs a.2.1).isSome) ∘ Act.toLine t)).map ((·.2.2) ∘ Act.toLine t) = (l.filterMap (·.2.2)).map (put t) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons z l ih =>
          have h2 := (hl z List.mem_cons_self).2.isSome
          have ih := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
          have h3 : ((fun a : Line => (written cs a.2.1).isSome) ∘ Act.toLine t) z = (written cs z.2.1).isSome := rfl
          rw [List.filter_cons, List.filterMap_cons, h3, ← h2]
          cases hw : z.2.2 with
          | none => simpa using ih
          | some v =>
            simp only [Option.isSome_some, ite_true, List.map_cons, ih]
            congr 1
            show put t (t.line z.2.2) = _
            rw [hw]; rfl
      exact this zs hz
  have hty : N.types = t.types := stmtOf_types
  rw [hrows, hall] at h1
  rw [hty]
  have hw : ∀ {res}, res.Perm (finalRows t ts.zipIdx zs) → writeAll t.types res = some res := fun h =>
    mapM_id fun r hr => final_fixed hts hk hs r (h.mem_iff.1 hr)
  constructor
  · intro rows
    rw [put_ok]
    constructor
    · rintro ⟨res, h2, h3⟩
      have h4 := (h1.1 res).1 h2
      rw [hw h4.2] at h3; cases h3; exact h4
    · intro h; exact ⟨rows, (h1.1 rows).2 h, hw h.2⟩
  · rw [put_err, h1.2, hbad]
    refine or_iff_left ?_
    rintro ⟨res, h2, h3⟩
    rw [hw ((h1.1 res).1 h2).2] at h3; cases h3

/-! ## The three steps together -/

omit ht in
/-- 意味: 番号の付け方によらず、同じ結果になること。 -/
theorem ordered_acts {ts : List Asn} (h1 : Scan.Ev M x .empty t.scan (.ok ts)) {zs : List Act} (h2 : JoinOf M x t s on ts.zipIdx (zs.map (·.1)))
    (h3 : ∀ z ∈ zs, z.Is M x cs) : ∃ ts' ss hits, ∃ zs' : List Act, Scan.Ev M x .empty t.scan (.ok ts') ∧ ts'.length = ts.length ∧ Source M x s ss ∧
      Hits M x on ts'.zipIdx ss hits ∧ zs'.map (·.1) = joined t.scan.head s.head ts'.zipIdx ss hits ∧ (∀ z ∈ zs', z.Is M x cs) ∧
      ((∀ z ∈ zs, z.Fits t) → ∀ z ∈ zs', z.Fits t) ∧ (Many zs ↔ Many zs') ∧
      (Clashing cs zs ↔ Clashing cs zs') ∧ (Storable t zs ↔ Storable t zs') ∧
      (finalRows t ts.zipIdx zs).Perm (finalRows t ts'.zipIdx zs') := by
  obtain ⟨ts', ss, hits, f, hq, h14, h15, h16, h17, h18⟩ := h2.ordered
  obtain ⟨zs, h19, rfl⟩ := unmap h17
  change ∀ z ∈ zs.map (Act.relabel f), _ at h3
  have hlab : ∀ z ∈ zs, ∀ i, z.1.target = some i → i < ts'.length := by
    intro z hz i hi
    obtain ⟨a, h20, rfl⟩ := joined_label (h19 ▸ List.mem_map_of_mem hz) hi
    have := (List.mem_zipIdx h20).2.1; simpa using this
  refine ⟨ts', ss, hits, zs, scan_perm h1 h14, h14.length_eq, h15, h16, h19, fun z hz => h3 (z.relabel f) (List.mem_map_of_mem hz),
    fun h z hz => h (z.relabel f) (List.mem_map_of_mem hz), many_relabel h18 hlab, clash_relabel h18 hlab, ?_, ?_⟩
  · change Storable t (zs.map (Act.relabel f)) ↔ _
    unfold Storable; rw [news_relabel]
  · change (finalRows t ts.zipIdx (zs.map (Act.relabel f))).Perm _
    unfold finalRows
    rw [news_relabel]
    refine List.Perm.append_right _ ?_
    refine ((hq.symm.filter _).map _).trans (.of_eq ?_)
    rw [List.filter_map, List.map_map]
    refine congrArg (List.map _) (List.filter_congr fun q hq => ?_)
    exact spared_relabel h18 hlab (by have := (List.mem_zipIdx (x := q.1) (i := q.2) hq).2.1; simpa using this)

omit ht in
theorem final_put (hk : t.Settled M x) {ts : List Asn} {zs : List Act} (h1 : Scan.Ev M x .empty t.scan (.ok ts)) (h2 : Storable t zs) :
    writeAll t.types (((ts.zipIdx.filter fun q => spared zs q.2).map fun q => t.val q.1) ++ news zs) = some (finalRows t ts.zipIdx zs) := by
  refine mapM_append'.2 ⟨_, _, mapM_id fun r hr => ?_, ?_, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    exact hk ts h1 _ (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hq).1)
  · have h3 := (mapM_fun (f := id) (g := (Row.write · t.types)) (k := put t) (ps := news zs) (m := (news zs).map (put t)) fun v hv => by
      obtain ⟨w, h3⟩ := Option.isSome_iff_exists.1 (h2 v hv)
      simp [put, h3]).2 rfl
    rwa [List.map_id] at h3

omit ht in
theorem storable_of {zs : List Act} {l m : List (List Value)} (h : writeAll t.types (l ++ news zs) = some m) : Storable t zs := fun v hv => by
  obtain ⟨_, b, _, h14, _⟩ := mapM_append'.1 h
  cases h15 : Row.write v t.types with
  | some _ => rfl
  | none => rw [mapM_none.2 ⟨v, hv, h15⟩] at h14; cases h14

/-- 意味: 書き込みを含めて、MERGE に許される結果。 -/
theorem merge_put (hk : t.Settled M x) {rows : List (List Value)} : Dml.Put M x t (.merge s on cs) (.ok rows) ↔
    ∃ ts, ∃ zs : List Act, Scan.Ev M x .empty t.scan (.ok ts) ∧ Core.InInt64 ts.length ∧ JoinOf M x t s on ts.zipIdx (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M x cs) ∧
      (∀ z ∈ zs, z.Fits t) ∧ Storable t zs ∧ ¬ Clashing cs zs ∧ rows.Perm (finalRows t ts.zipIdx zs) := by
  unfold Dml.Put
  rw [put_ok]
  constructor
  · rintro ⟨res, h1, h2⟩
    obtain ⟨ts, ss, hits, zs, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := (merge_ok ht).1 h1
    obtain ⟨m, h12, h13⟩ := mapM_shuffle h11 h2
    have hs : Storable t zs := storable_of h12
    cases (final_put hk h3 hs).symm.trans h12
    exact ⟨ts, zs, h3, h4, ⟨_, ss, hits, .refl _, h5, h6, h7⟩, h8, h10, hs, h9, h13⟩
  · rintro ⟨ts, zs, h3, h4, h5, h8, h10, hs, h9, h13⟩
    obtain ⟨ts', ss, hits, zs', k1, k2, k3, k4, k5, k6, k7, _, k8, k9, k10⟩ := ordered_acts h3 h5 h8
    obtain ⟨res, h20, h21⟩ := perm_mapM.2 ⟨_, final_put hk k1 (k9.1 hs), h13.trans k10⟩
    exact ⟨res, (merge_ok ht).2 ⟨ts', ss, hits, zs', k1, by rw [k2]; exact h4, k3, k4, k5, k6, fun h => h9 (k8.2 h), k7 h10, h20⟩, h21⟩

/-- 意味: 書き込みを含めて、MERGE がエラーになりうるとき。 -/
theorem merge_put_err (hk : t.Settled M x) : (∃ e, Dml.Put M x t (.merge s on cs) (.error e)) ↔ (∃ e, Scan.Ev M x .empty t.scan (.error e)) ∨
    ∃ ts, Scan.Ev M x .empty t.scan (.ok ts) ∧ (¬ Core.InInt64 ts.length ∨ (ActsFail M x t s on cs ts.zipIdx ∨
      ∃ zs : List Act, JoinOf M x t s on ts.zipIdx (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M x cs) ∧ (∀ z ∈ zs, z.Fits t) ∧ ¬ Storable t zs) ∨
      ∃ zs : List Act, JoinOf M x t s on ts.zipIdx (zs.map (·.1)) ∧ (∀ z ∈ zs, z.Is M x cs) ∧ (∀ z ∈ zs, z.Fits t) ∧ Storable t zs ∧ Many zs) := by
  unfold Dml.Put
  rw [put_err, merge_err]
  constructor
  · rintro ((h | ⟨ts, h1, h | h | ⟨ss, hits, zs, h2, h3, h4, h5, h6⟩⟩) | ⟨res, h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨ts, h1, .inl h⟩
    · exact .inr ⟨ts, h1, .inr (.inl (.inl h))⟩
    · have hj : JoinOf M x t s on ts.zipIdx (zs.map (·.1)) := ⟨_, ss, hits, .refl _, h2, h3, h4⟩
      by_cases h7 : ∀ z ∈ zs, z.Fits t
      · by_cases h8 : Storable t zs
        · exact .inr ⟨ts, h1, .inr (.inr ⟨zs, hj, h5, h7, h8, h6⟩)⟩
        · exact .inr ⟨ts, h1, .inr (.inl (.inr ⟨zs, hj, h5, h7, h8⟩))⟩
      · simp only [Classical.not_forall] at h7
        obtain ⟨z, h7, h8⟩ := h7
        exact .inr ⟨ts, h1, .inr (.inl (.inl (.inr (.inr (.inr (.inr ⟨zs, hj, h5, z, h7, h8⟩))))))⟩
    · obtain ⟨ts, ss, hits, zs, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := (merge_ok ht).1 h1
      refine .inr ⟨ts, h3, .inr (.inl (.inr ⟨zs, ⟨_, ss, hits, .refl _, h5, h6, h7⟩, h8, h10, fun h => ?_⟩))⟩
      obtain ⟨a, h12, h13⟩ := mapM_none.1 h2
      have := mapM_none (f := (Row.write · t.types)).2 ⟨a, h11.mem_iff.1 h12, h13⟩
      exact absurd ((final_put hk h3 h).symm.trans this) nofun
  · rintro (h | ⟨ts, h1, h | (h | ⟨zs, h2, h3, h4, h5⟩) | ⟨zs, h2, h3, h4, h5, h6⟩⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨ts, h1, .inl h⟩)
    · exact .inl (.inr ⟨ts, h1, .inr (.inl h)⟩)
    · obtain ⟨ts', ss, hits, zs', k1, k2, k3, k4, k5, k6, k7, k8, _, k9, k10⟩ := ordered_acts h1 h2 h3
      by_cases h7 : Core.InInt64 ts'.length
      · by_cases h8 : Many zs'
        · exact .inl (.inr ⟨ts', k1, .inr (.inr ⟨ss, hits, zs', k3, k4, k5, k6, h8⟩)⟩)
        · refine .inr ⟨_, (merge_ok ht).2 ⟨ts', ss, hits, zs', k1, h7, k3, k4, k5, k6, fun h => h8 (clash_many h), k7 h4, .refl _⟩, ?_⟩
          rw [k9] at h5
          cases h9 : writeAll t.types (((ts'.zipIdx.filter fun q => spared zs' q.2).map fun q => t.val q.1) ++ news zs') with
          | none => rfl
          | some m => exact absurd (storable_of h9) h5
      · exact .inl (.inr ⟨ts', k1, .inl h7⟩)
    · obtain ⟨ts', ss, hits, zs', k1, k2, k3, k4, k5, k6, k7, k8, _, k9, k10⟩ := ordered_acts h1 h2 h3
      exact .inl (.inr ⟨ts', k1, .inr (.inr ⟨ss, hits, zs', k3, k4, k5, k6, k8.1 h6⟩)⟩)

end

/-- **MERGE is its three queries.**

意味: 3 つの問い合わせを順に実行し、結果をその都度書き込むと、最後の問い合わせの結果は MERGE の結果であり、どれかがエラーになりうるのは、
MERGE がエラーになりうるときである。 -/
theorem merge_steps {M0 M1 M2 : Meaning} (hP0 : Helpers M0) (hP1 : Helpers M1) (hP2 : Helpers M2) (ht : t.Sound) {b : ColId} (hd3 : Apart3 t s b)
    (hon : ∀ i ∈ on.reads, i ∈ t.ids ++ s.head.ids) (hc : ClausesOk t s cs) {T0 T : Tables} {T1 : List (List Value) → Tables}
    {T2 : List (List Value) → List (List Value) → Tables} {old acts : String} {p : String → Bool}
    (h0 : ∀ res, Scan.Ev M0 (.mk T0 []) .empty t.scan res ↔ Scan.Ev M1 (.mk T []) .empty t.scan res) (h1 : ∀ R, SameTables p id T (T1 R))
    (h1o : ∀ R r, T1 R old r ↔ r = .ok (R.map store)) (h2o : ∀ R A r, T2 R A old r ↔ r = .ok (R.map store))
    (h2a : ∀ R A r, T2 R A acts r ↔ r = .ok (A.map store)) (hn : (Dml.merge s on cs).only p = true) (hk : t.Settled M1 (.mk T [])) :
    let k := mergeCols b t
    let N0 := stmtOf (t.cols ++ [k.row]) (numberScan k t)
    let N1 := stmtOf (k.row :: k.act :: k.vals) (actScan .settled k t old s on cs)
    let N2 := stmtOf t.cols (mergeScan k t old acts cs)
    (∀ rows, (∃ R A, Put N0.types (Stmt.Ev M0 T0 N0) (.ok R) ∧ Put N1.types (Stmt.Ev M1 (T1 R) N1) (.ok A) ∧ Put N2.types (Stmt.Ev M2 (T2 R A) N2) (.ok rows)) ↔
      Dml.Put M1 (.mk T []) t (.merge s on cs) (.ok rows)) ∧
    (((∃ e, Put N0.types (Stmt.Ev M0 T0 N0) (.error e)) ∨ ∃ R, Put N0.types (Stmt.Ev M0 T0 N0) (.ok R) ∧
        ((∃ e, Put N1.types (Stmt.Ev M1 (T1 R) N1) (.error e)) ∨ ∃ A, Put N1.types (Stmt.Ev M1 (T1 R) N1) (.ok A) ∧ ∃ e, Put N2.types (Stmt.Ev M2 (T2 R A) N2) (.error e))) ↔
      ∃ e, Dml.Put M1 (.mk T []) t (.merge s on cs) (.error e)) := by
  intro k N0 N1 N2
  have hk0 : t.Settled M0 (.mk T0 []) := fun ts h => hk ts ((h0 _).1 h)
  have s0 := step_old (M := M0) (T := T0) ht hP0 hd3.table hk0
  simp only [h0] at s0
  have p1 : ∀ R, SameParts M1 (.mk T []) (.mk (T1 R) []) s on cs := fun R => .of (h1 R) hn
  have p2 : ∀ R, SameParts M1 (.mk (T1 R) []) (.mk T []) s on cs := fun R => .of ⟨fun n hp r => ((h1 R).tables n hp r).symm, (h1 R).work, rfl⟩ hn
  have s1 := fun {R ts} (h : Scan.Ev M1 (.mk T []) .empty t.scan (.ok ts)) (hR : R.Perm (ts.zipIdx.map t.row)) =>
    have h1 := step_acts ht hP1 hd3 h hR (h1o R) hon hc (p1 R) (p2 R)
    have h2 := (acts_settled (M := M1) (T := T1 R) (t := t) b old s on cs).put (ts := N1.types)
    And.intro (fun A => (h2.1 A).trans (h1.1 A)) (h2.2.trans h1.2)
  have s2 := fun {R A ts zs} (h : Scan.Ev M1 (.mk T []) .empty t.scan (.ok ts)) (hR : R.Perm (ts.zipIdx.map t.row)) (hz : ∀ z ∈ zs, z.Is M1 (.mk T []) cs)
      (hs : Storable t zs) (hA : A.Perm ((zs.map (Act.toLine t)).map Line.vals)) =>
    step_last ht hP2 hd3.table h hk hR (h2o R A) hz hc hs hA (h2a R A)
  constructor
  · intro rows
    rw [merge_put ht hk]
    constructor
    · rintro ⟨R, A, h2, h3, h4⟩
      obtain ⟨ts, h5, h6, h7⟩ := (s0.1 R).1 h2
      obtain ⟨zs, h8, h9, h10, h11, h12⟩ := ((s1 h5 h7).1 A).1 h3
      obtain ⟨h13, h14⟩ := ((s2 h5 h7 h9 h11 h12).1 rows).1 h4
      exact ⟨ts, zs, h5, h6, h8, h9, h10, h11, h13, h14⟩
    · rintro ⟨ts, zs, h5, h6, h8, h9, h10, h11, h13, h14⟩
      exact ⟨_, _, (s0.1 _).2 ⟨ts, h5, h6, .refl _⟩, ((s1 h5 (.refl _)).1 _).2 ⟨zs, h8, h9, h10, h11, .refl _⟩, ((s2 h5 (.refl _) h9 h11 (.refl _)).1 rows).2 ⟨h13, h14⟩⟩
  · rw [merge_put_err ht hk]
    constructor
    · rintro (h | ⟨R, h2, h | ⟨A, h3, h⟩⟩)
      · rcases s0.2.1 h with h | ⟨ts, h5, h6⟩
        · exact .inl h
        · exact .inr ⟨ts, h5, .inl h6⟩
      · obtain ⟨ts, h5, h6, h7⟩ := (s0.1 R).1 h2
        exact .inr ⟨ts, h5, .inr (.inl ((s1 h5 h7).2.1 h))⟩
      · obtain ⟨ts, h5, h6, h7⟩ := (s0.1 R).1 h2
        obtain ⟨zs, h8, h9, h10, h11, h12⟩ := ((s1 h5 h7).1 A).1 h3
        exact .inr ⟨ts, h5, .inr (.inr ⟨zs, h8, h9, h10, h11, (s2 h5 h7 h9 h11 h12).2.1 h⟩)⟩
    · rintro (h | ⟨ts, h5, h⟩)
      · exact .inl (s0.2.2 (.inl h))
      · by_cases h6 : Core.InInt64 ts.length
        · refine .inr ⟨_, (s0.1 _).2 ⟨ts, h5, h6, .refl _⟩, ?_⟩
          rcases h with h | h | ⟨zs, h8, h9, h10, h11, h12⟩
          · exact absurd h6 h
          · exact .inl ((s1 h5 (.refl _)).2.2 h)
          · exact .inr ⟨_, ((s1 h5 (.refl _)).1 _).2 ⟨zs, h8, h9, h10, h11, .refl _⟩, (s2 h5 (.refl _) h9 h11 (.refl _)).2.2 h12⟩
        · exact .inl (s0.2.2 (.inr ⟨ts, h5, h6⟩))

end Flowtract.GoogleSql.Tree

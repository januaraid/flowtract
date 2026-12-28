import Flowtract.GoogleSql.Tree.KeyedOnce
import Flowtract.GoogleSql.Tree.PlainSet

/-!
# UNION, INTERSECT and EXCEPT DISTINCT of rows whose equal values differ

`SetGroups.Ev` says the three operations with the equality of the documentation (`sameRow`) and without the text the reader groups by: `0` and `-0` are one row, two INTERVALs of the same length are one
row, NaN is one row with NaN. Which of the equal values is shown is not documented; every value of a row of the group is permitted, for each column on its own. `keyedSet_all`: the scan the reader writes
(`keyedUnion`, `keyedSources`) loses no result of it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value Datum Each World)

/-- 意味: 列 `cs` の値の並び `a` と `b` が、集合演算で同じ行とされること。どの列の値も、公式の文書の意味で等しい（`sameKey`）。 -/
def sameRow (cs : List Col) (a b : List Value) : Bool := sameKey (cs.map fun c => (c, .col c false)) a b

/-- 意味: 入力ごとの行の並び `vss` について、行 `k` が集合演算 `kind` の結果にあること。

* `UNION DISTINCT` — どの行も。
* `INTERSECT DISTINCT` — どの入力にも、同じとされる行がある。
* `EXCEPT DISTINCT` — 2 つ目からのどの入力にも、同じとされる行が無い。 -/
def InSet (kind : String) (cs : List Col) (vss : List (List (List Value))) (k : List Value) : Prop :=
  match kind, vss with
  | "UNION_DISTINCT", _ => True
  | "INTERSECT_DISTINCT", _ => ∀ vs ∈ vss, ∃ r ∈ vs, sameRow cs r k = true
  | "EXCEPT_DISTINCT", _ :: rest => ∀ vs ∈ rest, ∀ r ∈ vs, sameRow cs r k = false
  | _, _ => False

/-- 意味: 列の値の並び `d` が、`k` と同じとされる行のどれかから、列ごとに 1 つずつ取ったものであること。 -/
def ShownRow (cs : List Col) (all : List (List Value)) (k d : List Value) : Prop :=
  d.length = cs.length ∧ ∀ (j : Nat) v, d[j]? = some v → ∃ r ∈ all, sameRow cs r k = true ∧ r[j]? = some v

/-- 意味: 集合演算 `kind` の結果の行 `ds`。同じとされる行ごとに、結果にあるもの（`InSet`）から 1 行ずつで、その値は、同じとされる行のどれかの値。どの行の値が入るかは、公式の文書に無い。同じとされる行の
中の値であることは、BigQuery の観察に基づく仮定である。 -/
def SetGroups (kind : String) (cs : List Col) (vss : List (List (List Value))) (ds : List (List Value)) : Prop :=
  ∃ ks : List (List Value), (∀ k ∈ ks, k ∈ vss.flatten ∧ InSet kind cs vss k) ∧ ks.Pairwise (fun a b => sameRow cs a b = false) ∧
    (∀ k ∈ vss.flatten, InSet kind cs vss k → ∃ k' ∈ ks, sameRow cs k k' = true) ∧ Each (ShownRow cs vss.flatten) ks ds

/-- 意味: 入力 `is` の集合演算 `kind` で、列 `h` を渡すものに許される結果。入力のどれかが失敗すれば、全体が失敗しうる。 -/
inductive SetGroups.Ev (M : Meaning) (x : Ctx) (o : Asn) (h : Head) (kind : String) (is : List (Scan × List Col)) : Except Err (List Asn) → Prop where
  | rows {vss ds} : Each (fun i vs => Inputs.Ev M x o [i] (.ok vs)) is vss → SetGroups kind h.all vss ds → SetGroups.Ev M x o h kind is (.ok (ds.map (Asn.of h.ids)))
  | err {e} : Inputs.Ev M x o is (.error e) → SetGroups.Ev M x o h kind is (.error e)

/-! ## The equality of rows -/

section
variable {cs : List Col}

theorem sameRow_iff {a b : List Value} (ha : a.length = cs.length) (hb : b.length = cs.length) :
    sameRow cs a b = true ↔ keyTexts (cs.map fun c => (c, .col c false)) a = keyTexts (cs.map fun c => (c, .col c false)) b := sameKey_iff (by simpa using ha) (by simpa using hb)

theorem sameRow_self {a : List Value} (ha : a.length = cs.length) : sameRow cs a a = true := (sameRow_iff ha ha).2 rfl

theorem sameRow_swap {a b : List Value} (ha : a.length = cs.length) (hb : b.length = cs.length) : sameRow cs a b = sameRow cs b a := by
  rw [Bool.eq_iff_iff, sameRow_iff ha hb, sameRow_iff hb ha]; exact eq_comm

theorem sameRow_right {a b c : List Value} (ha : a.length = cs.length) (hb : b.length = cs.length) (hc : c.length = cs.length) (h : sameRow cs b c = true) :
    sameRow cs a b = sameRow cs a c := by
  rw [Bool.eq_iff_iff, sameRow_iff ha hb, sameRow_iff ha hc, (sameRow_iff hb hc).1 h]

/-- One row for each group of equal rows. -/
theorem one_each : ∀ {l : List (List Value)}, (∀ k ∈ l, k.length = cs.length) → ∃ ks : List (List Value), (∀ k ∈ ks, k ∈ l) ∧
    ks.Pairwise (fun a b => sameRow cs a b = false) ∧ ∀ k ∈ l, ∃ k' ∈ ks, sameRow cs k k' = true
  | [], _ => ⟨[], nofun, .nil, nofun⟩
  | k :: l, hl => by
    obtain ⟨ks, h1, h2, h3⟩ := one_each (l := l) fun k h => hl k (List.mem_cons_of_mem _ h)
    by_cases h : ∃ k' ∈ ks, sameRow cs k k' = true
    · exact ⟨ks, fun k h => List.mem_cons_of_mem _ (h1 k h), h2, fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ h) (h3 a)⟩
    · refine ⟨k :: ks, fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ List.mem_cons_self ..) fun h => List.mem_cons_of_mem _ (h1 a h),
        List.pairwise_cons.2 ⟨fun a ha => Bool.eq_false_iff.2 fun e => h ⟨a, ha, e⟩, h2⟩, fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨a, List.mem_cons_self .., sameRow_self (hl a (List.mem_cons_self ..))⟩
      · obtain ⟨k', h4, h5⟩ := h3 a ha; exact ⟨k', List.mem_cons_of_mem _ h4, h5⟩

end

/-! ## The grouping -/

/-- 意味: `k` と同じとされる行の真偽値が、どの列でも `g` の下で TRUE であること。 -/
def KeptAlike (cs : List Col) (g : List Bool → Bool) (m : Nat) (ps : List Tagged) (k : List Value) : Prop :=
  ∀ t < m, g ((ps.filter fun p => sameRow cs p.1 k).map fun p => p.2.getD t false) = true

variable {D : Decls} {w : World} {node : String} {x : Ctx} {o : Asn}

/-- The filters of `allOf` pass on the rows that are TRUE. -/
theorem allOf_ok {M : Meaning} {h : Head} (ho : h.ordered = false) : ∀ {cs : List Col} {s : Scan} {l : List Asn}, Scan.Ev M x o s (.ok l) →
    (∀ r ∈ l, Asn.only h.ids r = r ∧ ∀ c ∈ cs, ∃ v, r c.id = some v) → Scan.Ev M x o (allOf h cs s) (.ok (l.filter (good cs)))
  | [], s, l, h1, _ => by rw [show l.filter (good []) = l from List.filter_eq_self.2 fun _ _ => rfl]; exact h1
  | c :: cs, s, l, h1, h2 => by
    have h3 := (keep_settled (M := M) (x := x) (o := o) (p := .col c false) (f := fun r => (r c.id).getD none) (l := l) (fun r hr => by
      obtain ⟨v, e⟩ := (h2 r hr).2 c (List.mem_cons_self ..); rw [e]; exact col_settled e) _).2 rfl
    have h4 : Scan.Ev M x o (.filter h s (.col c false)) (.ok (l.filter fun r => (r c.id).getD none = some (.bool true))) := by
      refine .filter h1 h3 ?_
      unfold Delivered; rw [ho]
      rw [ite_eq_right (by simp), List.map_congr_left (g := id) fun r hr => (h2 r (List.mem_filter.1 hr).1).1, List.map_id]
    have h5 := allOf_ok ho (cs := cs) h4 fun r hr => ⟨(h2 r (List.mem_filter.1 hr).1).1, fun c hc => (h2 r (List.mem_filter.1 hr).1).2 c (List.mem_cons_of_mem _ hc)⟩
    have e : (l.filter fun r => (r c.id).getD none = some (.bool true)).filter (good cs) = l.filter (good (c :: cs)) := by
      rw [List.filter_filter]
      refine List.filter_congr fun r hr => ?_
      obtain ⟨v, e⟩ := (h2 r hr).2 c (List.mem_cons_self ..)
      simp only [good, List.all_cons, e, Option.getD_some, Option.some.injEq]
      exact Bool.and_comm ..
    rw [e] at h5; exact h5

theorem allOf_input {M : Meaning} {h : Head} {e : Err} : ∀ {cs : List Col} {s : Scan}, Scan.Ev M x o s (.error e) → Scan.Ev M x o (allOf h cs s) (.error e)
  | [], _, h1 => h1
  | c :: cs, s, h1 => by
    have h2 : Scan.Ev M x o (.filter h s (.col c false)) (.error e) := .input (List.mem_singleton.2 rfl) h1
    exact allOf_input (cs := cs) h2

section
variable {h : Head} {fcs : List Col} {f : Fn} {g : List Bool → Bool}

/-- The columns the rows are grouped by. -/
abbrev rowKeys (h : Head) : List (Col × Expr) := h.all.map fun c => (c, .col c false)
/-- The functions over the flags of a group. -/
abbrev flagAggs (f : Fn) (fcs : List Col) : List (Col × Agg) := fcs.map fun c => (c, .mk f boolTy [.col c false] false "" none [] none)

/-- The row of a group: the values shown, then what the functions say of the flags. -/
def groupRow (h : Head) (fcs : List Col) (g : List Bool → Bool) (ps : List Tagged) (k d : List Value) : Asn :=
  (Asn.of (h.all.map (·.id)) d).with (.of (fcs.map (·.id)) ((List.range fcs.length).map fun t => bv (g ((ps.filter fun p => sameRow h.all p.1 k).map fun p => p.2.getD t false))))

/-- **The groups of rows with flags.** Any choice of one row for each group, and of shown values, is an outcome of the scan the reader writes. -/
theorem grouped_all (hD : D.KeysOwn) (hf : fcs ≠ [] → FlagAgg (meaning D w node) f g) (hne : h.all ≠ []) (hn : (h.all.map (·.id)).Nodup)
    (ha : Apart' h.all fcs) {wide : Head} {U : Scan} {ps : List Tagged} (hp : ∀ p ∈ ps, p.1.length = h.all.length ∧ p.2.length = fcs.length)
    (hU : Scan.Ev (meaning D w node) x o U (.ok (ps.map fun p => Asn.of ((h.all ++ fcs).map (·.id)) p.vals)))
    {ks ds : List (List Value)} (h1 : ∀ k ∈ ks, k ∈ ps.map (·.1)) (h2 : ks.Pairwise fun a b => sameRow h.all a b = false) (h3 : ∀ k ∈ ps.map (·.1), ∃ k' ∈ ks, sameRow h.all k k' = true)
    (h4 : Each (ShownRow h.all (ps.map (·.1))) ks ds) :
    Scan.Passes (meaning D w node) x o wide (keyedAggregate wide U (rowKeys h) (flagAggs f fcs)) (.ok ((ks.zip ds).map fun k => groupRow h fcs g ps k.1 k.2)) := by
  let R : Tagged → Asn := fun p => Asn.of ((h.all ++ fcs).map (·.id)) p.vals
  have kids : (rowKeys h).map (·.1.id) = h.all.map (·.id) := by simp
  have aids : (flagAggs f fcs).map (·.1.id) = fcs.map (·.id) := by simp
  have apart : keysApart U.head (rowKeys h) (flagAggs f fcs) = true := by
    have e1 : (rowKeys h).map (·.1) ++ (flagAggs f fcs).map (·.1) = h.all ++ fcs := by
      rw [List.map_map, List.map_map]; exact congr (congrArg _ (List.map_id _)) (List.map_id _)
    have e2 : (rowKeys h).all (·.2.isCol) = true := by simp [Expr.isCol]
    unfold keysApart
    rw [e1, e2, Bool.or_true, Bool.true_or, Bool.and_true]
    refine distinct_nodup.2 ?_
    rw [List.map_append]
    exact List.nodup_append.2 ⟨hn, ha.nodup, fun a h1 b h2 e => ha.apart a h1 (e ▸ h2)⟩
  refine keyedAggregate_all hD (by simpa using hne) apart hU ?_
  have rv : ∀ p ∈ ps, (R p).vals (h.all.map (·.id)) = some p.1 := fun p hm => by
    refine (vals_congr fun i hi => ?_).trans (of_vals hn (by simpa using (hp p hm).1.symm))
    simp only [R, Tagged.vals, List.map_append]
    rw [of_append (by simpa using (hp p hm).1.symm), of_none (ids := fcs.map (·.id)) (ha.apart i hi), Option.or_none]
  have hz : ∀ k, groupOf (rowKeys h) ((ps.map R).zip (ps.map (·.1))) k = (ps.filter fun p => sameRow h.all p.1 k).map fun p => (R p, p.1) := fun k => by
    clear hp hU rv h1 h2 h3 h4
    unfold groupOf
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have e : sameKey (rowKeys h) p.1 k = sameRow h.all p.1 k := rfl
      simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, e, ih]
      split <;> rfl
  refine .rows (kv := ps.map (·.1)) (ks := ks) ?_ h1 h2 h3 ?_
  · rw [argRows_settled (f := fun r => (r.vals (h.all.map (·.id))).getD []) fun r hr => ?_]
    · rw [List.map_map]
      exact congrArg _ (List.map_congr_left fun p hm => by rw [Function.comp_apply, show (Asn.of _ p.vals).vals _ = some p.1 from rv p hm]; rfl)
    · obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hr
      refine exprs_settled ?_
      rw [rv p hm, Option.getD_some, show (rowKeys h).map (·.2) = h.all.map fun c => Expr.col c false by simp]
      exact Each.map_left.1 (Each.mono (fun c v e => col_settled e) (Each.map_left.2 (vals_iff.1 (rv p hm))))
  · refine Each.of_get (by simp [← Each.length h4]) fun i k r e1 e2 => ?_
    obtain ⟨d, e3, h5, h6⟩ := Each.get h4 e1
    obtain rfl : groupRow h fcs g ps k d = r := by
      rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (k, d))).2 ⟨e1, e3⟩] at e2; exact Option.some.inj e2
    refine ⟨d, _, by simpa using h5, fun j v e => ?_, ?_, by rw [kids, aids]; rfl⟩
    · obtain ⟨u, h7, h8, h9⟩ := h6 j v e
      obtain ⟨p, h10, rfl⟩ := List.mem_map.1 h7
      exact ⟨(R p, p.1), by rw [hz]; exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨h10, h8⟩, rfl⟩, h9⟩
    · rw [hz, List.map_map]
      refine (aggs_settled (Each.of_get (by simp) fun t a v e4 e5 => ?_) _).2 rfl
      simp only [List.getElem?_map, Option.map_eq_some_iff] at e4 e5
      obtain ⟨c, e4, rfl⟩ := e4
      obtain ⟨t', e5, rfl⟩ := e5
      obtain rfl : t = t' := by
        obtain ⟨_, e5⟩ := List.getElem?_eq_some_iff.1 e5
        simpa using e5
      intro res
      have hg : ps.filter (fun p => sameRow h.all p.1 k) ≠ [] := by
        obtain ⟨p, h7, h8⟩ := List.mem_map.1 (h1 k (List.mem_of_getElem? e1))
        exact List.ne_nil_of_mem (List.mem_filter.2 ⟨h7, by rw [h8]; exact sameRow_self (h8 ▸ (hp p h7).1)⟩)
      let B : Asn → Bool := fun r => r c.id = some (bv true)
      have hB : ∀ p ∈ ps, R p c.id = some (bv (p.2.getD t false)) ∧ B (R p) = p.2.getD t false := fun p hm => by
        have := flag_at (p := p) ha.apart ha.nodup (by simpa using (hp p hm).1.symm) (hp p hm).2.symm e4
        rw [← List.map_append] at this
        refine ⟨this, ?_⟩
        simp only [B, R, this]; cases p.2.getD t false <;> simp
      rw [flag_agg (hf (List.ne_nil_of_mem (List.mem_of_getElem? e4))) (B := B) (by simpa using hg) fun r hr => by
        obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hr
        have := hB p (List.mem_filter.1 hm).1
        exact this.1.trans (by rw [show B (((·.1) ∘ fun p => (R p, p.1)) p) = B (R p) from rfl, this.2])]
      have e6 : ((ps.filter fun p => sameRow h.all p.1 k).map ((·.1) ∘ fun p => (R p, p.1))).map B = (ps.filter fun p => sameRow h.all p.1 k).map fun p => p.2.getD t false := by
        rw [List.map_map]; exact List.map_congr_left fun p hm => (hB p (List.mem_filter.1 hm).1).2
      rw [e6]

theorem groupRow_flag (ha : Apart' h.all fcs) (ps : List Tagged) (k d : List Value) {t : Nat} {c : Col} (hc : fcs[t]? = some c) :
    groupRow h fcs g ps k d c.id = some (bv (g ((ps.filter fun p => sameRow h.all p.1 k).map fun p => p.2.getD t false))) := by
  have ht : t < fcs.length := (List.getElem?_eq_some_iff.1 hc).1
  simp only [groupRow, Asn.with, of_first (findIdx_self ha.nodup hc) (vs := (List.range fcs.length).map fun t => bv (g ((ps.filter fun p => sameRow h.all p.1 k).map fun p => p.2.getD t false))) (by simp),
    List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.some_or]

theorem groupRow_good (ha : Apart' h.all fcs) (ps : List Tagged) (k d : List Value) : good fcs (groupRow h fcs g ps k d) = true ↔ KeptAlike h.all g fcs.length ps k := by
  simp only [good, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hq t ht
    have hc : fcs[t]? = some fcs[t] := List.getElem?_eq_getElem ht
    have := hq _ (List.mem_of_getElem? hc)
    rw [groupRow_flag ha ps k d hc] at this
    simpa using this
  · intro hq c hc
    obtain ⟨t, ht⟩ := List.getElem?_of_mem hc
    rw [groupRow_flag ha ps k d ht, hq t (List.getElem?_eq_some_iff.1 ht).1]

theorem groupRow_only (ha : Apart' h.all fcs) (ht : h.all.all (·.type.sql?.isSome) = true) (ps : List Tagged) (k d : List Value) :
    Asn.only (⟨h.all ++ fcs, false, []⟩ : Head).ids (groupRow h fcs g ps k d) = groupRow h fcs g ps k d := by
  have wids : (⟨h.all ++ fcs, false, []⟩ : Head).ids = h.all.map (·.id) ++ fcs.map (·.id) := by simp only [Head.ids, Head.cols, ha.kept ht, List.map_append]
  funext i; simp only [Asn.only, wids]; split
  · rfl
  · rename_i hi; simp only [List.mem_append, not_or] at hi
    simp only [groupRow, Asn.with, of_none hi.1, of_none hi.2, Option.or_none]

theorem groupRow_head (ha : Apart' h.all fcs) (ht : h.all.all (·.type.sql?.isSome) = true) (ps : List Tagged) (k d : List Value) :
    Asn.only h.ids (groupRow h fcs g ps k d) = Asn.of h.ids d := by
  have hids : h.ids = h.all.map (·.id) := by simp only [Head.ids, Head.cols, kept_all ht]
  funext i; simp only [Asn.only, hids]; split
  · rename_i hi; simp only [groupRow, Asn.with, of_none (ha.apart i hi), Option.none_or]
  · rename_i hi; exact (of_none hi).symm

theorem KeptAlike.congr {cs : List Col} {m : Nat} {ps : List Tagged} (hp : ∀ p ∈ ps, p.1.length = cs.length) {k k' : List Value} (hk : k.length = cs.length) (hk' : k'.length = cs.length)
    (hs : sameRow cs k k' = true) : KeptAlike cs g m ps k ↔ KeptAlike cs g m ps k' := by
  unfold KeptAlike
  rw [List.filter_congr fun p hm => sameRow_right (hp p hm) hk hk' hs]

/-- **The groups whose flags are all TRUE.** Any choice of one row for each of them, and of shown values, is an outcome of the scan the reader writes. -/
theorem kept_all_groups (hD : D.KeysOwn) (hf : fcs ≠ [] → FlagAgg (meaning D w node) f g) (hne : h.all ≠ []) (ht : h.all.all (·.type.sql?.isSome) = true) (hn : (h.all.map (·.id)).Nodup)
    (ha : Apart' h.all fcs) {U : Scan} {ps : List Tagged} (hp : ∀ p ∈ ps, p.1.length = h.all.length ∧ p.2.length = fcs.length)
    (hU : Scan.Ev (meaning D w node) x o U (.ok (ps.map fun p => Asn.of ((h.all ++ fcs).map (·.id)) p.vals)))
    {ks ds : List (List Value)} (h1 : ∀ k ∈ ks, k ∈ ps.map (·.1) ∧ KeptAlike h.all g fcs.length ps k) (h2 : ks.Pairwise fun a b => sameRow h.all a b = false)
    (h3 : ∀ k ∈ ps.map (·.1), KeptAlike h.all g fcs.length ps k → ∃ k' ∈ ks, sameRow h.all k k' = true) (h4 : Each (ShownRow h.all (ps.map (·.1))) ks ds) :
    Scan.Ev (meaning D w node) x o (.project h [] (allOf ⟨h.all ++ fcs, false, []⟩ fcs (keyedAggregate ⟨h.all ++ fcs, false, []⟩ U (rowKeys h) (flagAggs f fcs))))
      (.ok (ds.map (Asn.of h.ids))) := by
  classical
  have len : ∀ k ∈ ps.map (·.1), k.length = h.all.length := fun k hk => by obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hk; exact (hp p hm).1
  obtain ⟨es, e1, e2, e3⟩ := one_each (cs := h.all) (l := (ps.map (·.1)).filter fun k => decide ¬KeptAlike h.all g fcs.length ps k) fun k hk => len k (List.mem_filter.1 hk).1
  have e1 : ∀ k ∈ es, k ∈ ps.map (·.1) ∧ ¬KeptAlike h.all g fcs.length ps k := fun k hk => by simpa using List.mem_filter.1 (e1 k hk)
  have hall := grouped_all (g := g) hD hf hne hn ha (wide := ⟨h.all ++ fcs, false, []⟩) hp hU (ks := ks ++ es) (ds := ds ++ es)
    (fun k hk => (List.mem_append.1 hk).elim (fun hk => (h1 k hk).1) fun hk => (e1 k hk).1)
    (List.pairwise_append.2 ⟨h2, e2, fun a ha b hb => Bool.eq_false_iff.2 fun e =>
      (e1 b hb).2 ((KeptAlike.congr (fun p hm => (hp p hm).1) (len a (h1 a ha).1) (len b (e1 b hb).1) e).1 (h1 a ha).2)⟩)
    (fun k hk => by
      by_cases hc : KeptAlike h.all g fcs.length ps k
      · obtain ⟨k', h5, h6⟩ := h3 k hk hc; exact ⟨k', List.mem_append_left _ h5, h6⟩
      · obtain ⟨k', h5, h6⟩ := e3 k (List.mem_filter.2 ⟨hk, by simpa using hc⟩); exact ⟨k', List.mem_append_right _ h5, h6⟩)
    (Each.of_get (by simp [Each.length h4]) fun i a b h5 h6 => by
      have hl := Each.length h4
      by_cases hi : i < ks.length
      · rw [List.getElem?_append_left hi] at h5
        rw [List.getElem?_append_left (hl ▸ hi)] at h6
        obtain ⟨d, h7, h8⟩ := Each.get h4 h5
        rw [h6] at h7; cases h7; exact h8
      · rw [List.getElem?_append_right (Nat.not_lt.1 hi)] at h5
        rw [List.getElem?_append_right (hl ▸ Nat.not_lt.1 hi), ← hl, h5] at h6
        cases h6
        have hm := (e1 a (List.mem_of_getElem? h5)).1
        exact ⟨len a hm, fun j v h7 => ⟨a, hm, sameRow_self (len a hm), h7⟩⟩)
  rw [List.zip_append (Each.length h4), List.map_append] at hall
  have hA := hall _ (delivered_self _ _)
  rw [← List.map_append, List.map_map, List.map_congr_left (g := fun k => groupRow h fcs g ps k.1 k.2) fun k _ => groupRow_only ha ht ps k.1 k.2] at hA
  have hB := allOf_ok (h := ⟨h.all ++ fcs, false, []⟩) rfl (cs := fcs) hA fun r hr => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨groupRow_only ha ht ps k.1 k.2, fun c hc => ?_⟩
    obtain ⟨t, hc⟩ := List.getElem?_of_mem hc
    exact ⟨_, groupRow_flag ha ps k.1 k.2 hc⟩
  have hC := (project_settled (M := meaning D w node) (x := x) (o := o) (h := h) (cs := []) (f := fun _ => []) (fun _ _ r _ => exprs_settled (es := []) (vs := []) trivial) (.ok _)).2
    ⟨_, hB, delivered_self _ _⟩
  have noNew : ∀ l : List Asn, (l.map fun r => r.with (.of (([] : List (Col × Expr)).map (·.1.id)) [])) = l := fun l => by
    refine (List.map_congr_left (g := id) fun r _ => ?_).trans (List.map_id l)
    funext i; simp [Asn.with, Asn.of, Asn.empty]
  rw [noNew, List.map_append, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil, List.map_map] at hC
  · have e : (ks.zip ds).map (Asn.only h.ids ∘ fun k => groupRow h fcs g ps k.1 k.2) = ds.map (Asn.of h.ids) := by
      rw [List.map_congr_left (g := Asn.of h.ids ∘ (·.2)) fun k _ => groupRow_head ha ht ps k.1 k.2, ← List.map_map, List.map_snd_zip (Nat.le_of_eq (Each.length h4).symm)]
    rwa [e] at hC
  · intro r hr hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    exact (e1 k.1 (List.of_mem_zip (a := k.1) (b := k.2) hk).1).2 ((groupRow_good ha ps k.1 k.2).1 hg)
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    exact (groupRow_good ha ps k.1 k.2).2 (h1 k.1 (List.of_mem_zip (a := k.1) (b := k.2) hk).1).2

end

/-! ## The flags of the three operations -/

theorem flags_rows : ∀ {vss : List (List (List Value))} {fls : List (List Bool)}, vss.length = fls.length → (withFlags vss fls).map (·.1) = vss.flatten
  | [], [], _ => rfl
  | vs :: vss, fl :: fls, h => by
    rw [withFlags, List.map_append, flags_rows (by simpa using h), List.map_map, List.flatten_cons]
    exact congrArg (· ++ _) (List.map_id vs)

theorem intersect_alike {cs : List Col} {vss : List (List (List Value))} (k : List Value) :
    KeptAlike cs (·.any id) vss.length (withFlags vss (sourceFlags "INTERSECT_DISTINCT" vss.length)) k ↔ InSet "INTERSECT_DISTINCT" cs vss k := by
  have fl : ∀ j b, (sourceFlags "INTERSECT_DISTINCT" vss.length)[j]? = some b ↔ j < vss.length ∧ b = (List.range vss.length).map (· == j) := fun j b => by
    simp only [sourceFlags, ↓reduceIte, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range]
    constructor
    · rintro ⟨a, ⟨h, rfl⟩, rfl⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨j, ⟨h, rfl⟩, rfl⟩
  simp only [KeptAlike, InSet, List.any_eq_true, List.mem_map, List.mem_filter, mem_tagged, fl]
  constructor
  · intro h vs hv
    obtain ⟨t, ht⟩ := List.getElem?_of_mem hv
    obtain ⟨_, ⟨p, ⟨⟨j, vs', h1, ⟨h2, h3⟩, h4⟩, h6⟩, rfl⟩, h5⟩ := h t (List.getElem?_eq_some_iff.1 ht).1
    have ht' := (List.getElem?_eq_some_iff.1 ht).1
    have : t = j := by
      rw [h3] at h5
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht'] using h5
    subst this; rw [ht] at h1; cases h1; exact ⟨p.1, h4, h6⟩
  · intro h t ht
    have h1 : vss[t]? = some vss[t] := List.getElem?_eq_getElem ht
    obtain ⟨r, h2, h3⟩ := h _ (List.mem_of_getElem? h1)
    refine ⟨true, ⟨(r, (List.range vss.length).map (· == t)), ⟨⟨t, _, h1, ⟨ht, rfl⟩, h2⟩, h3⟩, ?_⟩, rfl⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]

theorem except_alike {cs : List Col} {a : List (List Value)} {rest : List (List (List Value))} (k : List Value) :
    KeptAlike cs (·.all id) 1 (withFlags (a :: rest) (sourceFlags "EXCEPT_DISTINCT" (rest.length + 1))) k ↔ InSet "EXCEPT_DISTINCT" cs (a :: rest) k := by
  have fl : ∀ j b, (sourceFlags "EXCEPT_DISTINCT" (rest.length + 1))[j]? = some b ↔ j < rest.length + 1 ∧ b = [j == 0] := fun j b => by
    simp only [sourceFlags, show ("EXCEPT_DISTINCT" = "INTERSECT_DISTINCT") = False from by simp, ↓reduceIte, List.getElem?_map, Option.map_eq_some_iff,
      List.getElem?_eq_some_iff, List.length_range, List.getElem_range]
    constructor
    · rintro ⟨a, ⟨h, rfl⟩, rfl⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨j, ⟨h, rfl⟩, rfl⟩
  simp only [KeptAlike, InSet, List.all_eq_true, List.mem_map, List.mem_filter, mem_tagged, fl]
  constructor
  · intro h vs hv r hr
    obtain ⟨t, ht⟩ := List.getElem?_of_mem hv
    refine Bool.eq_false_iff.2 fun hs => ?_
    have := h 0 Nat.one_pos _ ⟨(r, [t + 1 == 0]), ⟨⟨t + 1, vs, ht, ⟨Nat.succ_lt_succ (List.getElem?_eq_some_iff.1 ht).1, rfl⟩, hr⟩, hs⟩, rfl⟩
    simp at this
  · rintro h t ht _ ⟨p, ⟨⟨j, vs, h1, ⟨h2, h3⟩, h4⟩, h5⟩, rfl⟩
    obtain rfl : t = 0 := by omega
    cases j with
    | zero => rw [h3]; rfl
    | succ j => exact absurd h5 (Bool.eq_false_iff.1 (h vs (List.mem_of_getElem? h1) _ h4))

theorem rowsets_all {M : Meaning} : ∀ {is : List (Scan × List Col)} {vss : List (List (List Value))}, Rowsets M x o is vss → Inputs.Ev M x o is (.ok vss.flatten)
  | [], [], _ => .nil
  | _ :: _, _ :: _, ⟨h1, h2⟩ => inputs_cons.2 ⟨_, _, rfl, h1, rowsets_all h2⟩

/-! ## No result is lost -/

/-- 意味: `INTERSECT DISTINCT` と `EXCEPT DISTINCT` の書き方が足す 2 つの集約関数が、外部の処理として宣言されていないこと。 -/
def Decls.FlagsOwn (D : Decls) : Prop := ∀ kind, Extern.leaves D.externs (sourceFn kind) = true

theorem keyedUnion_all (hD : D.KeysOwn) {h : Head} {is : List (Scan × List Col)} (hs : setFits h is = true) {res : Except Err (List Asn)}
    (hr : SetGroups.Ev (meaning D w node) x o h "UNION_DISTINCT" is res) : Scan.Ev (meaning D w node) x o (keyedUnion h is) res := by
  cases hr with
  | err h1 => exact keyedAggregate_input (.unionErr h1)
  | @rows vss ds h1 h2 =>
    obtain ⟨ks, h6, h7, h8, h9⟩ := h2
    simp only [setFits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨-, n1⟩, n2⟩, n3⟩, n4⟩ := hs
    have ht := List.all_eq_true.2 n3
    have wd := rowsets_width (n := h.all.length) (fun i hi => ⟨List.all_eq_true.2 (n4 i hi).1, (n4 i hi).2⟩) h1
    let ps : List Tagged := vss.flatten.map (·, [])
    have fst : ps.map (·.1) = vss.flatten := by rw [List.map_map]; exact List.map_id _
    have a1 : Apart' h.all [] := ⟨.nil, fun _ _ => List.not_mem_nil, nofun⟩
    have hids : ∀ b n, (⟨h.all, b, n⟩ : Head).ids = h.all.map (·.id) := fun b n => by simp only [Head.ids, Head.cols, kept_all ht]
    have hU : Scan.Ev (meaning D w node) x o (.setOp ⟨h.all, false, []⟩ "UNION_ALL" is) (.ok (ps.map fun p => Asn.of ((h.all ++ ([] : List Col)).map (·.id)) p.vals)) := by
      refine .unionAll (rowsets_all h1) ?_
      rw [hids, List.map_map]
      refine List.Perm.of_eq (List.map_congr_left fun v _ => ?_)
      simp only [Function.comp_apply, Tagged.vals, List.map_nil, List.append_nil]
    have hg := grouped_all (f := builtin "logical_and") (g := (·.all id)) (h := h) hD (fun e => absurd rfl e) (by simpa using n1) (distinct_nodup.1 n2) a1 (wide := h) (ps := ps)
      (fun p hp => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
        obtain ⟨vs, h10, h11⟩ := List.mem_flatten.1 hv
        exact ⟨wd vs h10 v h11, rfl⟩) hU (by rw [fst]; exact fun k hk => (h6 k hk).1) h7 (by rw [fst]; exact fun k hk => h8 k hk trivial) (by rw [fst]; exact h9)
    have := hg _ (delivered_self _ _)
    rw [List.map_map] at this
    have e : (ks.zip ds).map (Asn.only h.ids ∘ fun k => groupRow h [] (·.all id) ps k.1 k.2) = ds.map (Asn.of h.ids) := by
      rw [List.map_congr_left (g := Asn.of h.ids ∘ (·.2)) fun k _ => groupRow_head a1 ht ps k.1 k.2, ← List.map_map, List.map_snd_zip (Nat.le_of_eq (Each.length h9).symm)]
    rw [e] at this; exact this

theorem keyedSources_all (hD : D.KeysOwn) (hF : D.FlagsOwn) {h : Head} {kind : String} (hk : kind = "INTERSECT_DISTINCT" ∨ kind = "EXCEPT_DISTINCT") {is : List (Scan × List Col)}
    (hs : setFits h is = true) {res : Except Err (List Asn)} (hr : SetGroups.Ev (meaning D w node) x o h kind is res) : Scan.Ev (meaning D w node) x o (keyedSources h kind is) res := by
  simp only [setFits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩ := hs
  have ht := List.all_eq_true.2 n3
  let m := if kind = "INTERSECT_DISTINCT" then is.length else 1
  let all := h.all ++ is.flatMap (·.2)
  let fcs := flagCols (freshId all) m
  let fls := sourceFlags kind is.length
  have a1 : Apart' h.all fcs := flagCols_apart fun c hc => List.mem_append_left _ hc
  have a2 : ∀ i ∈ is, i.2.all (·.type.sql?.isSome) = true ∧ Apart' i.2 fcs := fun i hi =>
    ⟨List.all_eq_true.2 (n4 i hi).1, flagCols_apart fun c hc => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, hc⟩)⟩
  have lf : fcs.length = m := by simp [fcs, flagCols]
  have ln : is.length = fls.length := by simp only [fls, sourceFlags]; split <;> simp
  have lm : ∀ fl ∈ fls, fcs.length = fl.length := fun fl hf => by
    rw [lf]; simp only [fls, sourceFlags, m] at hf ⊢
    split at hf <;> rename_i e <;> obtain ⟨_, -, rfl⟩ := List.mem_map.1 hf <;> simp [e]
  obtain ⟨u1, u2, u3⟩ := all_flagged (M := meaning D w node) (x := x) (o := o) ln a2 lm
  change Scan.Ev _ _ _ (.project h [] (allOf ⟨h.all ++ fcs, false, []⟩ fcs (keyedAggregate ⟨h.all ++ fcs, false, []⟩ (.setOp ⟨h.all ++ fcs, false, []⟩ "UNION_ALL" (is.zipWith (flagged fcs) fls))
    (rowKeys h) (flagAggs (sourceFn kind) fcs)))) _
  cases hr with
  | err h1 => exact .input (List.mem_singleton.2 rfl) (allOf_input (keyedAggregate_input (.unionErr ((u3 _).2 h1))))
  | @rows vss ds h1 h2 =>
    obtain ⟨ks, h6, h7, h8, h9⟩ := h2
    have hv := Each.length h1
    have hn : vss ≠ [] := by rintro rfl; exact n0 (List.length_eq_zero_iff.1 hv)
    have wd := rowsets_width (n := h.all.length) (fun i hi => ⟨List.all_eq_true.2 (n4 i hi).1, (n4 i hi).2⟩) h1
    have fst : (withFlags vss fls).map (·.1) = vss.flatten := flags_rows (hv ▸ ln)
    obtain ⟨g, hg, hin⟩ : ∃ g, FlagAgg (meaning D w node) (sourceFn kind) g ∧ ∀ k, KeptAlike h.all g fcs.length (withFlags vss fls) k ↔ InSet kind h.all vss k := by
      rw [lf]
      rcases hk with rfl | rfl
      · exact ⟨_, or_flags (hF "INTERSECT_DISTINCT"), fun k => by simp only [fls, m, ↓reduceIte, hv]; exact intersect_alike k⟩
      · obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hn
        exact ⟨_, and_flags (hF "EXCEPT_DISTINCT"), fun k => by
          simp only [fls, m, hv, List.length_cons, show ("EXCEPT_DISTINCT" = "INTERSECT_DISTINCT") = False from by simp, ↓reduceIte]; exact except_alike k⟩
    have hU : Scan.Ev (meaning D w node) x o (.setOp ⟨h.all ++ fcs, false, []⟩ "UNION_ALL" (is.zipWith (flagged fcs) fls))
        (.ok ((withFlags vss fls).map fun p => Asn.of ((h.all ++ fcs).map (·.id)) p.vals)) := by
      have ho : (⟨h.all ++ fcs, false, []⟩ : Head).ids = (h.all ++ fcs).map (·.id) := by simp only [Head.ids, Head.cols, a1.kept ht]
      have := Scan.Ev.unionAll (h := ⟨h.all ++ fcs, false, []⟩) (u2 vss h1) (.refl _)
      rwa [ho, List.map_map] at this
    refine kept_all_groups (g := g) hD (fun _ => hg) (by simpa using n1) ht (distinct_nodup.1 n2) a1 (fun p hp => ?_) hU (ks := ks)
      (by simp only [fst, hin]; exact h6) h7 (by simp only [fst, hin]; exact h8) (by rw [fst]; exact h9)
    obtain ⟨j, vs, h10, h11, h12⟩ := mem_tagged.1 hp
    exact ⟨wd vs (List.mem_of_getElem? h10) _ h12, (lm _ (List.mem_of_getElem? h11)).symm⟩

/-- 題名: 値の等しい行が違う値を持ちうるときの UNION、INTERSECT、EXCEPT の DISTINCT は、許される結果を 1 つも失わない

変数:
* `D` — 変換が使う宣言
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `x` — 見えている名前とテーブル
* `o` — 外側の行
* `h` — 渡す列
* `kind` — 集合演算の種類
* `is` — 入力
* `res` — 値の等しさで述べた集合演算に許される結果 -/
theorem keyedSet_all (hD : D.KeysOwn) (hF : D.FlagsOwn) {h : Head} {kind : String} {is : List (Scan × List Col)} (hk : kind ∈ setKinds) (hx : h.all.any Col.inexact = true)
    (hs : setFits h is = true) {res : Except Err (List Asn)} (hr : SetGroups.Ev (meaning D w node) x o h kind is res) : Scan.Ev (meaning D w node) x o (readSetOp h kind is) res := by
  have body : ∀ {a b : Scan}, Scan.Ev (meaning D w node) x o b res → Scan.Ev (meaning D w node) x o (.keyed h a b) res := fun hb => by
    cases res with
    | ok l => refine .keyed hb ?_; split <;> first | rfl | exact .refl _
    | error e => exact .keyedErr hb
  simp only [setKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  unfold readSetOp
  rcases hk with rfl | hk
  · rw [ite_eq_left ⟨rfl, hx⟩]; exact body (keyedUnion_all hD hs hr)
  · rw [ite_eq_right (by rcases hk with rfl | rfl <;> simp), ite_eq_left ⟨hk, hx, hs⟩]; exact body (keyedSources_all hD hF hk hs hr)

end Flowtract.GoogleSql.Tree

import Flowtract.Translate.PartCopied
import Flowtract.GoogleSql.Tree.Script.CopyForm
import Flowtract.GoogleSql.Tree.Script.Updates
import Flowtract.GoogleSql.Tree.Aging
import Flowtract.GoogleSql.Core.Merge.Partitions

/-!
# Flowtract.Translate.CopyRows — what the statements in place of copy jobs do

`copyForm?` accepts one form of statements. Here: every successful run of statements of that form replaces exactly the partitions of the rows of the intermediate
table, each as a whole, and so leaves what one copy job per partition leaves (`copies_run`). Nothing is assumed about the list of the partitions or about the condition
of the MERGE: both are followed from the statements that were read.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Datum Value Err Row)
open Build

/-! ## The functions -/

/-- 意味: 分割の列の値 `v` の属する分割。例: 日付への切り捨てなら、その日。 -/
def CopyKey.of (k : CopyKey) (v : Value) : Value := match Core.Family.app k.cut [v] with
  | .ok p => p
  | .error _ => none

/-- 意味: 行 `r` の属する分割。分割の列が NULL なら NULL。

例: 日への切り捨てなら、行の TIMESTAMP の列の値の日。 -/
def CopyKey.part (k : CopyKey) (r : List Value) : Value := k.of (r[k.place]?.getD none)

variable {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn}

theorem plain_call {f : Fn} {t : Ty} {as : List Expr} {n : Nat} {g : Core.Fn} (h : plainOp? D.env f (as.filterMap partOf) t n = some (.fn g))
    (hn : (valueArgs as).length = n) {res : Except Err Value} (he : Expr.Ev (meaning D w node) x o r (.call f t as) res) :
    (∃ vs, Exprs.Ev (meaning D w node) x o r (valueArgs as) (.ok vs) ∧ res = g.app w.env vs) ∨ ∃ e, Exprs.Ev (meaning D w node) x o r (valueArgs as) (.error e) ∧ res = .error e := by
  unfold plainOp? at h
  split at h
  · cases h
  rename_i hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  obtain ⟨h2, h3⟩ := not_or.1 h2
  have h2 : freshOf f.name = none := by simpa using h2
  have h3 : scalarCallee D f = none := by
    have : D.extern? f.name f.sig = none := by simpa [Decls.env] using h3
    unfold scalarCallee; rw [this]; rfl
  cases he with
  | call _ a b =>
    refine .inl ⟨_, a, ?_⟩
    simp only [meaning, h3, h2] at b
    obtain ⟨op, c, d⟩ := b
    rw [Exprs.ev_length a, hn, h] at c; cases c; exact d
  | callErr _ a => exact .inr ⟨_, a, rfl⟩
  | callForm _ _ a =>
    obtain ⟨-, -, h4, op', b, c⟩ := a
    cases called_early_for h h4 b c
    exact c.elim
  | conn hx _ _ => exact absurd (by rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> (first | unfold isAnd at hx | unfold isOr at hx) <;> rw [hx] <;> decide) h1
  | connBad hx _ _ _ => exact absurd (by rcases hx with hx | hx <;> (first | unfold isAnd at hx | unfold isOr at hx) <;> rw [hx] <;> decide) h1
  | ifTrue hx _ _ | ifElse hx _ _ _ | ifErr hx _ | ifBad hx _ _ | caseNo hx _ | caseWith hx _ _ | caseErr hx _ => exact absurd (by rw [hx]; decide) h1
  | first hx _ => exact absurd (by rcases hx with hx | hx <;> rw [hx] <;> decide) h1
  | early hx _ _ _ => exact absurd hx h1

theorem col_ev {M : Meaning} {c : Col} {res : Except Err Value} (h : Expr.Ev M x o r (.col c false) res) : ∃ v, r c.id = some v ∧ res = .ok v := by
  cases h with
  | col h => exact ⟨_, h, rfl⟩

theorem bareCols_ev {M : Meaning} {c : Col} {res} (h : Exprs.Ev M x o r [.col c false] res) : ∃ v, r c.id = some v ∧ res = .ok [v] := by
  cases h with
  | cons h1 h2 =>
    obtain ⟨v, e, h1⟩ := col_ev h1
    cases h1; cases h2; exact ⟨_, e, rfl⟩
  | err h1 h2 =>
    obtain rfl := List.mem_singleton.1 h1
    obtain ⟨_, _, h⟩ := col_ev h2; cases h

theorem valueArgs_parts : ∀ {us : List Expr}, (us.all fun u => (partOf u).isSome) = true → valueArgs us = []
  | [], _ => rfl
  | u :: us, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := valueArgs_parts h.2
    unfold valueArgs at this ⊢
    rw [List.filter_cons, this]
    cases hu : partOf u with
    | none => rw [hu] at h; cases h.1
    | some => rfl

/-- What a cut gives: NULL for NULL only, and otherwise a value that `=` compares as it is. -/
theorem cut_value {k : Core.TimeFn} (hk : (∃ p, k = .trunc p) ∨ k = .dateOf) {u v : Value} (h : Core.Family.app k [u] = .ok v) :
    (u = none ↔ v = none) ∧ (v = none ∨ v.plain = true) := by
  cases u with
  | none => cases h; exact ⟨Iff.rfl, .inl rfl⟩
  | some d =>
    have h : Core.Checked.on k [d] = .ok v := h
    unfold Core.Checked.on at h
    split at h
    · cases h
    · split at h
      · rename_i e hr
        split at h
        · cases h
          refine ⟨by simp, .inr ?_⟩
          rcases hk with ⟨p, rfl⟩ | rfl <;> cases d <;> first | (cases hr; rfl) | (cases hr)
        · cases h
      · cases h

theorem cut_ok {p : Expr} {cut : Core.TimeFn} {c : Col} (h : cutOf? D.env p = some (cut, c)) {v : Value}
    (he : Expr.Ev (meaning D w node) x o r p (.ok v)) : ((∃ q, cut = .trunc q) ∨ cut = .dateOf) ∧ ∃ u, r c.id = some u ∧ Core.Family.app cut [u] = .ok v := by
  unfold cutOf? at h
  split at h
  · rename_i f t c' us
    split at h
    · rename_i hu
      have hv : valueArgs (.col c' false :: us) = [.col c' false] := by
        have := valueArgs_parts hu
        unfold valueArgs at this ⊢
        rw [List.filter_cons, this]; rfl
      have hp : (Expr.col c' false :: us).filterMap partOf = us.filterMap partOf := by rw [List.filterMap_cons]; rfl
      have key : ∀ {g : Core.TimeFn}, plainOp? D.env f (us.filterMap partOf) t 1 = some (.fn (.lib (.time g))) → ∃ u, r c'.id = some u ∧ Core.Family.app g [u] = .ok v := by
        intro g hg
        rcases plain_call (hp ▸ hg) (by rw [hv]; rfl) he with ⟨vs, h1, h2⟩ | ⟨e, h1, -⟩
        · rw [hv] at h1
          obtain ⟨u, h3, h4⟩ := bareCols_ev h1
          cases h4
          exact ⟨u, h3, h2.symm⟩
        · rw [hv] at h1
          obtain ⟨_, _, h⟩ := bareCols_ev h1; cases h
      split at h
      · rename_i hg; cases h; exact ⟨.inl ⟨_, rfl⟩, key hg⟩
      · rename_i hg; cases h; exact ⟨.inr rfl, key hg⟩
      · cases h
    · cases h
  · cases h

/-! ## Scans -/

theorem placed_value : ∀ {is : List ColId} {vs : List Value} {i : ColId} {k : Nat}, is.length = vs.length → is.findIdx? (· = i) = some k →
    ∃ v, vs[k]? = some v ∧ Asn.of is vs i = some v
  | [], _, _, _, _, h => by cases h
  | c :: is, [], _, _, h, _ => by cases h
  | c :: is, v :: vs, i, k, hl, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · rename_i e
      cases h
      exact ⟨v, rfl, by simp only [Asn.of]; rw [ite_eq_left (of_decide_eq_true e).symm]⟩
    · rename_i e
      obtain ⟨k', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨u, h2, h3⟩ := placed_value (Nat.succ.inj hl) h1
      refine ⟨u, by simpa using h2, ?_⟩
      simp only [Asn.of]; rw [ite_eq_right fun e' => e (decide_eq_true e'.symm)]; exact h3

/-- 意味: 名前 `n` を読んで、位置 `is` の値が得られるなら、それが行 `rows` であること。 -/
def ReadsAt (x : Ctx) (n : String) (is : List Nat) (rows : List (List Value)) : Prop :=
  ∀ t rows', x.tables n (.ok t) → t.mapM (fun r => is.mapM r) = some rows' → rows' = rows

/-- The rows of the scan of the intermediate table, each with its partition. -/
theorem copied_places {M : Meaning} {ht : Head} {n a : String} {is : List Nat} {rows : List (List Value)} (hr : ReadsAt x n (ht.at is) rows) {l : List Asn}
    (h : Scan.Ev M x o (.table ht n a is) (.ok l)) : l.Perm (rows.map (Asn.of ht.ids)) ∧ ∀ r ∈ rows, r.length = (ht.at is).length := by
  cases h with
  | table h1 h2 h3 =>
    obtain rfl := hr _ _ h1 h2
    refine ⟨h3, fun r hr => ?_⟩
    obtain ⟨s, _, h5⟩ := Each.of_mem (each_mapM.1 h2) r hr
    exact (each_length (each_mapM.1 h5)).symm

/-- 意味: 行 `b` の列は、行 `a` のものか、値 `v` を持つ列 `i` であること。 -/
def AddsColumn (a : Asn) (i : ColId) (v : Value) (b : Asn) : Prop := ∀ j u, b j = some u → (j = i ∧ u = v) ∨ (j ≠ i ∧ a j = some u)

theorem adds_only {a : Asn} {i : ColId} {v : Value} {is : List ColId} : AddsColumn a i v ((a.with (.of [i] [v])).only is) := by
  intro j u h
  simp only [Asn.only] at h
  split at h
  · by_cases e : j = i
    · subst e
      simp only [Asn.with, Asn.of, ↓reduceIte, Option.some_or, Option.some.injEq] at h
      exact .inl ⟨rfl, h.symm⟩
    · rw [with_other (by simpa using e)] at h; exact .inr ⟨e, h⟩
  · cases h

theorem one_project {M : Meaning} {h : Head} {d : Col} {e : Expr} {i : Scan} {l' : List Asn} (hp : Scan.Ev M x o (.project h [(d, e)] i) (.ok l')) {P : Asn → Prop}
    (hi : ∀ l, Scan.Ev M x o i (.ok l) → ∃ a, l = [a] ∧ P a) : ∃ b a v, l' = [b] ∧ P a ∧ Expr.Ev M x o a e (.ok v) ∧ AddsColumn a d.id v b := by
  cases hp with
  | project h1 h2 h3 =>
    obtain ⟨a, rfl, ha⟩ := hi _ h1
    cases h2 with
    | cons h4 h5 =>
      cases h5
      cases h4 with
      | cons h6 h7 =>
        cases h7
        exact ⟨_, a, _, List.perm_singleton.1 (delivered_perm h3), ha, h6, adds_only⟩

/-! ## The list of the partitions -/

/-- 意味: 値 `v` が、行 `rows` の分割の、NULL を除いた一覧 `ps`（重複は無い）を、1 つの項目の STRUCT に入れたものか、分割のある行が無いときの NULL であること。分割のある行が無ければ、空の一覧のこともある。 -/
def ListsCopied (k : CopyKey) (rows : List (List Value)) (v : Value) (ps : List Value) : Prop :=
  (v = none ∧ ps = [] ∨ v = some (.struct [some (.arr ps)])) ∧ ps.Nodup ∧ (∀ p ∈ ps, Value.plain p = true) ∧ (∀ p, p ∈ ps ↔ p ≠ none ∧ ∃ r ∈ rows, k.part r = p) ∧
    ∀ r ∈ rows, k.part r = none → r[k.place]? = some none

theorem keyPlace_ok {ht : Head} {is : List Nat} {c : Col} {k : Nat} (h : keyPlace ht is c = some k) :
    ht.ids.length = (ht.at is).length ∧ ht.ids.findIdx? (· = c.id) = some k ∧ ht.ids.Nodup := by
  unfold keyPlace at h
  split at h
  · rename_i e; exact ⟨e.2, h, e.1⟩
  · cases h

/-- What the cut gives on a row of the scan is the partition of the row. -/
theorem cut_part {p : Expr} {cut : Core.TimeFn} {c : Col} (hc : cutOf? D.env p = some (cut, c)) {ids : List ColId} {row : List Value} {s : String} {is : List Nat} {k : Nat}
    (hl : ids.length = row.length) (hk : ids.findIdx? (· = c.id) = some k) (hr : r c.id = Asn.of ids row c.id) {v : Value} (he : Expr.Ev (meaning D w node) x o r p (.ok v)) :
    v = CopyKey.part ⟨s, is, k, cut⟩ row ∧ (v = none ∨ v.plain = true) ∧ (v = none ↔ row[k]? = some none) := by
  obtain ⟨h1, u, h2, h3⟩ := cut_ok hc he
  obtain ⟨u', h4, h5⟩ := placed_value hl hk
  rw [hr, h5] at h2; cases h2
  obtain ⟨h6, h7⟩ := cut_value h1 h3
  refine ⟨?_, h7, ?_⟩
  · unfold CopyKey.part CopyKey.of; simp only [h4, Option.getD_some, h3]
  · rw [h4, ← h6]; simp

theorem distinct_once {rows : List Core.Row} : (Core.distinctRows rows).Nodup := by
  have e := Core.distinctRows_standard _ rows (Nat.le_refl _)
  have : ((Core.distinctRows rows).map Core.Row.standard).Nodup := e ▸ Core.nodup_eraseDups _ _ (Nat.le_refl _)
  exact this.of_map _ fun _ _ h e => h (congrArg _ e)

/-- What ARRAY_AGG(DISTINCT … IGNORE NULLS) gives. -/
theorem listed_agg {af : Fn} {t : Ty} {p : Expr} (ha : t.sql?.bind (aggOf af.name) = some .arrayAgg) (ho : D.env.outside af.name af.sig = false) {k : CopyKey} {l : List Asn}
    {rows : List (List Value)} {f : List Value → Asn} (hl : l.Perm (rows.map f))
    (hp : ∀ r ∈ rows, ∀ v, Expr.Ev (meaning D w node) x o (f r) p (.ok v) → v = k.part r ∧ (v = none ∨ v.plain = true) ∧ (k.part r = none → r[k.place]? = some none)) {v : Value}
    (h : Agg.Ev (meaning D w node) x o (.mk af t [p] true "IGNORE_NULLS" none [] none) l (.ok v)) :
    ∃ ps, (v = none ∧ ps = [] ∨ v = some (.arr ps)) ∧ ps.Nodup ∧ (∀ p ∈ ps, Value.plain p = true) ∧ (∀ p, p ∈ ps ↔ p ≠ none ∧ ∃ r ∈ rows, k.part r = p) ∧
      ∀ r ∈ rows, k.part r = none → r[k.place]? = some none := by
  cases h with
  | mk h1 h2 =>
    have e1 := argRows_each h1
    have h3 : ∀ a ∈ l, ∃ r ∈ rows, a = f r := fun a ha => let ⟨r, h, e⟩ := List.mem_map.1 (hl.mem_iff.1 ha); ⟨r, h, e.symm⟩
    have one : ∀ a v, Exprs.Ev (meaning D w node) x o a [p] (.ok v) → ∃ u, v = [u] ∧ Expr.Ev (meaning D w node) x o a p (.ok u) := by
      intro a v h
      cases h with
      | cons h h' => cases h'; exact ⟨_, rfl, h⟩
    have from' : ∀ v, v ∈ _ → _ := fun v hv => Each.of_mem e1 v hv
    have to' : ∀ a ∈ l, _ := fun a ha => Each.to_mem e1 a ha
    rename_i vs
    have cells : ∀ z ∈ vs, ∃ r ∈ rows, z = [k.part r] ∧ (k.part r = none ∨ (k.part r).plain = true) := fun z hz => by
      obtain ⟨a, ha, he⟩ := from' z hz
      obtain ⟨r, hr, rfl⟩ := h3 a ha
      obtain ⟨u, rfl, hu⟩ := one _ _ he
      obtain ⟨rfl, h4, -⟩ := hp r hr u hu
      exact ⟨r, hr, rfl, h4⟩
    have there : ∀ r ∈ rows, [k.part r] ∈ vs := fun r hr => by
      obtain ⟨z, hz, he⟩ := to' (f r) (hl.mem_iff.2 (List.mem_map_of_mem hr))
      obtain ⟨u, rfl, hu⟩ := one _ _ he
      exact (hp r hr u hu).1 ▸ hz
    have empt : ∀ r ∈ rows, k.part r = none → r[k.place]? = some none := fun r hr => by
      obtain ⟨z, hz, he⟩ := to' (f r) (hl.mem_iff.2 (List.mem_map_of_mem hr))
      obtain ⟨u, rfl, hu⟩ := one _ _ he
      exact (hp r hr u hu).2.2
    rcases h2 with ⟨used, h4, h5⟩ | ⟨used, e, h4, h5, -⟩
    · obtain ⟨rows', n, h6, -, -, h7, -, h8⟩ := h4
      obtain h6 : n = none := h6
      subst h6
      have h7 := ReadFrom.bare.1 h7
      obtain ⟨s, sh, -, h5⟩ := h5
      have ho : D.extern? af.name af.sig = none := by simpa [Decls.env] using ho
      rw [ho] at h5
      obtain ⟨a, h9, h5⟩ := h5
      rw [ha] at h9; cases h9
      have h8 : used = Core.distinctRows ((rows'.map (·.take 1)).filter fun r => (r.headD none).isSome) := by
        rw [h8]; simp [nullsRead, withoutNulls, once, chosenRows]
      have mem : ∀ z, z ∈ (rows'.map (·.take 1)).filter (fun r => (r.headD none).isSome) ↔ ∃ u, u ≠ none ∧ z = [u] ∧ ∃ r ∈ rows, k.part r = u := by
        intro z
        rw [List.mem_filter, List.mem_map]
        constructor
        · rintro ⟨⟨z', h, rfl⟩, h'⟩
          obtain ⟨r, hr, rfl, -⟩ := cells z' (h7.mem_iff.1 h)
          exact ⟨_, by simpa [Option.isSome_iff_ne_none] using h', rfl, r, hr, rfl⟩
        · rintro ⟨u, hu, rfl, r, hr, rfl⟩
          exact ⟨⟨_, h7.mem_iff.2 (there r hr), rfl⟩, by simpa [Option.isSome_iff_ne_none] using hu⟩
      have pl : ∀ z ∈ (rows'.map (·.take 1)).filter (fun r => (r.headD none).isSome), ∀ v ∈ z, v = none ∨ Value.plain v = true := by
        intro z hz v hv
        obtain ⟨u, hu, rfl, r, hr, rfl⟩ := (mem z).1 hz
        obtain rfl := List.mem_singleton.1 hv
        obtain ⟨r', -, e, h'⟩ := cells _ (there r hr)
        rw [(List.cons.inj e).1]; exact h'
      have nd := distinct_once (rows := (rows'.map (·.take 1)).filter fun r => (r.headD none).isSome)
      have mem' : ∀ z, z ∈ used ↔ ∃ u, u ≠ none ∧ z = [u] ∧ ∃ r ∈ rows, k.part r = u := fun z =>
        ⟨fun h => (mem z).1 (Core.distinctRows_mem _ _ (Nat.le_refl _) _ (h8 ▸ h)), fun h => h8 ▸ Core.Partitions.distinct_mem pl ((mem z).2 h)⟩
      rw [← h8] at nd
      have mc : ∀ q, q ∈ Core.firstCol used ↔ q ≠ none ∧ ∃ r ∈ rows, k.part r = q := fun q => by
        constructor
        · intro h
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
          obtain ⟨u, hu, rfl, h'⟩ := (mem' z).1 hz
          exact ⟨hu, h'⟩
        · rintro ⟨hu, h⟩
          exact List.mem_map.2 ⟨[q], (mem' _).2 ⟨q, hu, rfl, h⟩, rfl⟩
      have nc : (Core.firstCol used).Nodup := by
        refine List.pairwise_map.2 (nd.imp_of_mem fun {a b} ha hb hab e => hab ?_)
        obtain ⟨u, -, rfl, -⟩ := (mem' a).1 ha
        obtain ⟨u', -, rfl, -⟩ := (mem' b).1 hb
        exact congrArg (fun u => [u]) e
      have pc : ∀ q ∈ Core.firstCol used, Value.plain q = true := fun q hq => by
        obtain ⟨h1, r, hr, rfl⟩ := (mc q).1 hq
        obtain ⟨r', -, e, h'⟩ := cells _ (there r hr)
        have e := (List.cons.inj e).1
        rw [e] at h1 ⊢; exact h'.resolve_left h1
      simp only [Core.AggFn.run, Core.Shuffle.still_run] at h5
      split at h5
      · rename_i hy
        obtain rfl := List.isEmpty_iff.1 hy
        rcases h5 with ⟨_, h, _⟩ | ⟨-, h⟩
        · cases h
        · cases h; exact ⟨[], .inl ⟨rfl, rfl⟩, nc, pc, mc, empt⟩
      · by_cases hz : Core.InInt64 (Core.firstCol used).length
        · simp only [hz, ↓reduceIte] at h5
          rcases h5 with ⟨_, h, _⟩ | ⟨-, h⟩
          · cases h
          · cases h; exact ⟨_, .inr rfl, nc, pc, mc, empt⟩
        · simp only [hz, ↓reduceIte] at h5
          rcases h5 with ⟨_, _, h⟩ | ⟨h, _⟩ <;> cases h
    · cases h4

private theorem all_one : ∀ l : List Asn, ((l.zip (l.map fun _ => ([] : List Value))).filter fun r => decide (r.2 = [])).map (·.1) = l
  | [] => rfl
  | a :: l => by simpa [List.filter_cons] using all_one l

theorem one_group {M : Meaning} {h : Head} {i : Scan} {d : Col} {a : Agg} {l' : List Asn} (hp : Scan.Ev M x o (.aggregate h i [] [(d, a)]) (.ok l')) :
    ∃ l b v, Scan.Ev M x o i (.ok l) ∧ l' = [b] ∧ Agg.Ev M x o a l (.ok v) ∧ AddsColumn .empty d.id v b := by
  cases hp with
  | aggregate h1 h2 h3 h4 h5 =>
    rw [ite_eq_left rfl] at h3
    subst h3
    have h2 := args_nil.1 h2
    cases h2
    cases h4 with
    | cons h6 h7 =>
      cases h7
      cases h6 with
      | cons h8 h9 =>
        cases h9
        rw [all_one] at h8
        exact ⟨_, _, _, h1, List.perm_singleton.1 (delivered_perm h5), h8, adds_only⟩

/-- A projection that computes nothing. -/
theorem no_project {M : Meaning} {h : Head} {i : Scan} {l' : List Asn} (hp : Scan.Ev M x o (.project h [] i) (.ok l')) :
    ∃ l, Scan.Ev M x o i (.ok l) ∧ l'.Perm (l.map (Asn.only h.ids)) := by
  cases hp with
  | project h1 h2 h3 =>
    refine ⟨_, h1, ?_⟩
    have e : ∀ {l k : List Asn}, Computed.Ev M x o [] l (.ok k) → k = l := by
      intro l
      induction l with
      | nil => intro k h; cases h; rfl
      | cons a l ih =>
        intro k h
        cases h with
        | cons h4 h5 => cases h4; rw [ih h5]; exact congrArg (· :: l) (funext fun j => rfl)
    rw [e h2] at h3
    exact delivered_perm h3

theorem only_some {is : List ColId} {a : Asn} {j : ColId} {u : Value} (h : a.only is j = some u) : a j = some u := by
  unfold Asn.only at h; split at h
  · exact h
  · cases h

theorem params_nil {p : Asn} (h : Params o r [] p) : p = .empty := by
  obtain ⟨vs, h, rfl⟩ := h; cases h; rfl

/-- 意味: 1 行 1 列の問い合わせを値にする、外側の行を読まないサブクエリの値。 -/
theorem scalar_one {M : Meaning} {t : Ty} {s : Scan} {v : Value} {T : Tables} {ws : List (String × Scan × Asn × Ctx)} {P : Asn → Prop}
    (hi : ∀ l, Scan.Ev M (.mk T ws) .empty s (.ok l) → ∃ a, l = [a] ∧ P a) (h : Expr.Ev M (.mk T ws) o r (.subquery t "SCALAR" [] none s) (.ok v)) :
    ∃ a, P a ∧ a.vals s.head.ids = some [v] := by
  generalize hk : "SCALAR" = kind at h
  cases h with
  | scalarNone hp hs => rw [params_nil hp] at hs; obtain ⟨_, h, _⟩ := hi _ hs; cases h
  | scalarOne hp hs hv => rw [params_nil hp] at hs; obtain ⟨_, h, h'⟩ := hi _ hs; cases h; exact ⟨_, h', hv⟩
  | «exists» | array => exact absurd hk (by decide)

theorem vals_one {a : Asn} {i : ColId} {v : Value} (h : a.vals [i] = some [v]) : a i = some v := by
  cases e : a i <;> simp [Asn.vals, e] at h ⊢
  exact h

theorem if_inv {M : Meaning} {f : Fn} {t : Ty} {c a b : Expr} {v : Value} (hn : f.name = "GoogleSQL:if") (h : Expr.Ev M x o r (.call f t [c, a, b]) (.ok v)) :
    (Expr.Ev M x o r c (.ok (some (.bool true))) ∧ Expr.Ev M x o r a (.ok v)) ∨ ∃ u, Expr.Ev M x o r c (.ok u) ∧ u ≠ some (.bool true) ∧ Expr.Ev M x o r b (.ok v) := by
  cases h with
  | call hx _ _ | callForm hx _ _ => exact absurd (by rw [hn]; decide) hx
  | conn hx _ _ => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> (first | unfold isAnd at hx | unfold isOr at hx) <;> rw [hn] at hx <;> exact absurd hx (by decide)
  | first hx _ => rcases hx with hx | hx <;> rw [hn] at hx <;> exact absurd hx (by decide)
  | caseNo hx _ | caseWith hx _ _ => rw [hn] at hx; exact absurd hx (by decide)
  | ifTrue _ h1 h2 => exact .inl ⟨h1, h2⟩
  | ifElse _ h1 h2 h3 => exact .inr ⟨_, h1, h2, h3⟩

theorem isNull_ev {f : Fn} {t : Ty} {c : Col} (h : isOp D.env f t 1 (.fn .isNull) = true) {res : Except Err Value}
    (he : Expr.Ev (meaning D w node) x o r (.call f t [.col c false]) res) : ∃ u, r c.id = some u ∧ res = .ok (some (.bool u.isNone)) := by
  rcases plain_call (as := [.col c false]) (of_decide_eq_true h) rfl he with ⟨vs, h1, h2⟩ | ⟨e, h1, -⟩ <;> obtain ⟨u, h3, h4⟩ := bareCols_ev h1 <;> cases h4
  exact ⟨u, h3, h2⟩

section
variable {af : Fn} {at' et t4 t5 t6 : Ty} {h8 h7 h6 h5 h4 h3 ht h0 : Head} {c8 d8 d7 d6 d5 d4 a e g : Col} {n8 src al : String} {is : List Nat} {p : Expr}
  {b3 : Bool}

/-- 題名: 変数に入れる値は、中間テーブルの行の分割の、NULL を除いた、重複の無い一覧である -/
theorem list_query {k : CopyKey} {T : Tables} {rows : List (List Value)} (hr : ReadsAt (.mk T []) src (ht.at is) rows)
    (hp : ∀ r ∈ rows, r.length = (ht.at is).length → ∀ v, Expr.Ev (meaning D w node) (.mk T []) .empty (Asn.of ht.ids r) p (.ok v) → v = k.part r ∧ (v = none ∨ v.plain = true) ∧ (k.part r = none → r[k.place]? = some none))
    (n2 : isOp D.env (Build.fn "GoogleSQL:$is_null") Build.boolT 1 (.fn .isNull) = true) (n5 : D.env.outside af.name af.sig = false)
    (n7 : at'.sql?.bind (aggOf af.name) = some .arrayAgg) (n8' : h5.ids = [d5.id]) (n9 : c8.id = d8.id) (n10 : a.id = d7.id) (n12 : e.id = d6.id) (n13 : g.id = d4.id)
    {R : List (List Value)}
    (he : Stmt.Ev (meaning D w node) T ⟨[(n8, c8)], .project h8 [(d8, heldValue (.array et) (.col a false))]
      (.project h7 [(d7, .getField t4 (.col e false) 0)]
        (.project h6 [(d6, .subquery t5 "SCALAR" [] none
          (.project h5 [(d5, .makeStruct t6 [.col g false])]
            (.project h4 [] (.aggregate h3 (.table ht src al is) [] [(d4, .mk af at' [p] true "IGNORE_NULLS" none [] none)]))))]
          (.singleRow h0))), b3⟩ (.ok R)) : ∃ v ps, R = [[v]] ∧ ListsCopied k rows v ps := by
  let L (v : Value) : Prop := ∃ ps, (v = none ∧ ps = [] ∨ v = some (.arr ps)) ∧ ps.Nodup ∧ (∀ p ∈ ps, Value.plain p = true) ∧ (∀ p, p ∈ ps ↔ p ≠ none ∧ ∃ r ∈ rows, k.part r = p) ∧
    ∀ r ∈ rows, k.part r = none → r[k.place]? = some none
  have s1 : ∀ l, Scan.Ev (meaning D w node) (.mk T []) .empty (.project h4 [] (.aggregate h3 (.table ht src al is) [] [(d4, .mk af at' [p] true "IGNORE_NULLS" none [] none)])) (.ok l) →
      ∃ a, l = [a] ∧ ∀ v, a g.id = some v → L v := by
    intro l h
    obtain ⟨l1, h1, h2⟩ := no_project h
    obtain ⟨l2, b, v, h3, rfl, h4, h5⟩ := one_group h1
    refine ⟨_, List.perm_singleton.1 h2, fun u hu => ?_⟩
    rcases h5 _ _ (only_some hu) with ⟨-, rfl⟩ | ⟨h, -⟩
    · obtain ⟨h6, h7⟩ := copied_places hr h3
      exact listed_agg n7 n5 h6 (fun r hr => hp r hr (h7 r hr)) h4
    · exact absurd n13 h
  have s2 : ∀ l, Scan.Ev (meaning D w node) (.mk T []) .empty
      (.project h5 [(d5, .makeStruct t6 [.col g false])] (.project h4 [] (.aggregate h3 (.table ht src al is) [] [(d4, .mk af at' [p] true "IGNORE_NULLS" none [] none)]))) (.ok l) → ∃ a, l = [a] ∧ ∀ v, a d5.id = some v → ∃ u, v = some (.struct [u]) ∧ L u := by
    intro l h
    obtain ⟨b, a, v, rfl, h1, h2, h3⟩ := one_project (d := d5) (e := .makeStruct t6 [.col g false]) (h := h5) h s1
    refine ⟨b, rfl, fun u hu => ?_⟩
    rcases h3 _ _ hu with ⟨-, rfl⟩ | ⟨h, -⟩
    · cases h2 with
      | makeStruct h2 => obtain ⟨z, h4, h5⟩ := bareCols_ev h2; cases h5; exact ⟨z, rfl, h1 z h4⟩
    · exact absurd rfl h
  have s3 : ∀ l, Scan.Ev (meaning D w node) (.mk T []) .empty
      (.project h6 [(d6, .subquery t5 "SCALAR" [] none (.project h5 [(d5, .makeStruct t6 [.col g false])] (.project h4 [] (.aggregate h3 (.table ht src al is) [] [(d4, .mk af at' [p] true "IGNORE_NULLS" none [] none)]))))] (.singleRow h0)) (.ok l) → ∃ a, l = [a] ∧ ∀ v, a e.id = some v → ∃ u, v = some (.struct [u]) ∧ L u := by
    intro l h
    obtain ⟨b, a, v, rfl, -, h2, h3⟩ := one_project (d := d6) (h := h6) (i := .singleRow h0) (P := fun _ => True) h fun l h => ⟨_, by cases h; rfl, trivial⟩
    refine ⟨b, rfl, fun u hu => ?_⟩
    rcases h3 _ _ hu with ⟨-, rfl⟩ | ⟨h, -⟩
    · obtain ⟨a', h4, h5⟩ := scalar_one s2 h2
      exact h4 _ (vals_one (n8' ▸ h5))
    · exact absurd n12 h
  have s4 : ∀ l, Scan.Ev (meaning D w node) (.mk T []) .empty
      (.project h7 [(d7, .getField t4 (.col e false) 0)] (.project h6 [(d6, .subquery t5 "SCALAR" [] none (.project h5 [(d5, .makeStruct t6 [.col g false])] (.project h4 [] (.aggregate h3 (.table ht src al is) [] [(d4, .mk af at' [p] true "IGNORE_NULLS" none [] none)]))))] (.singleRow h0))) (.ok l) → ∃ a, l = [a] ∧ ∀ v, a d7.id = some v → L v := by
    intro l h
    obtain ⟨b, a, v, rfl, h1, h2, h3⟩ := one_project (d := d7) (e := .getField t4 (.col e false) 0) (h := h7) h s3
    refine ⟨b, rfl, fun u hu => ?_⟩
    rcases h3 _ _ hu with ⟨-, rfl⟩ | ⟨h, -⟩
    · cases h2 with
      | getField h4 h5 =>
        obtain ⟨z, h6, h7⟩ := col_ev h4
        obtain ⟨u, h8, h9⟩ := h1 z h6
        cases h7; cases h8; cases h5; exact h9
      | getNull h4 =>
        obtain ⟨z, h6, h7⟩ := col_ev h4
        obtain ⟨u, h8, h9⟩ := h1 z h6
        cases h7; cases h8
    · exact absurd rfl h
  cases he with
  | rows k1 k2 k3 =>
    obtain ⟨b', a', v, rfl, h1, h2, h3⟩ := one_project k1 s4
    have hv : ∃ z, b' c8.id = some z ∧ R = [[z]] := by
      simp only [List.map_cons, List.map_nil] at k2
      cases k2' : b' c8.id with
      | none => simp [Asn.vals, k2'] at k2
      | some z =>
        simp [Asn.vals, k2'] at k2
        subst k2
        exact ⟨z, rfl, List.perm_singleton.1 k3⟩
    obtain ⟨z, hz, rfl⟩ := hv
    rcases h3 _ _ hz with ⟨-, rfl⟩ | ⟨h, -⟩
    · obtain ⟨w', hw⟩ : ∃ u, a' a.id = some u := by
        have := h2
        unfold heldValue ifE at this
        rcases if_inv rfl this with ⟨h4, -⟩ | ⟨u, h4, -, -⟩ <;> (obtain ⟨u, h6, -⟩ := isNull_ev n2 h4; exact ⟨u, h6⟩)
      obtain ⟨ps, h8, h9⟩ := h1 w' (n10 ▸ hw)
      rcases heldCol_ev hw (fun _ h => by obtain ⟨u, h6, h7⟩ := isNull_ev n2 h; rw [hw] at h6; cases h6; exact Except.ok.inj h7) h2 with ⟨rfl, h5⟩ | ⟨rfl, h5⟩
      · rcases h8 with ⟨rfl, -⟩ | rfl
        · exact absurd rfl h5
        · exact ⟨_, ps, rfl, .inr rfl, h9⟩
      · obtain rfl := (h8.resolve_right nofun).2
        rcases h5 with rfl | rfl
        · exact ⟨_, [], rfl, .inl ⟨rfl, rfl⟩, h9⟩
        · exact ⟨_, [], rfl, .inr rfl, h9⟩
    · exact absurd n9 h

end

theorem list_ok {q : Stmt} {k : CopyKey} (h : copyList? D.env q = some k) {T : Tables} {rows : List (List Value)} (hr : ReadsAt (.mk T []) k.source k.at rows)
    {R : List (List Value)} (he : Stmt.Ev (meaning D w node) T q (.ok R)) : ∃ v ps, R = [[v]] ∧ ListsCopied k rows v ps := by
  unfold copyList? at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨n2, rfl, rfl, n5, rfl, n7, -, n8, n9, n10, n12, n13⟩ := hc
      obtain ⟨a, ha, na⟩ := Option.map_eq_some_iff.1 n10
      obtain ⟨et, he'⟩ := heldCol_eq ha
      subst he'
      split at h
      · rename_i cut c hcut
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨h1, h2, -⟩ := keyPlace_ok hj
        exact list_query hr (fun r hr hl v hv => let h := cut_part hcut (h1.trans hl.symm) h2 rfl hv; ⟨h.1, h.2.1, fun e => h.2.2.1 (h.1.trans e)⟩) n2 n5 n7 n8 n9 na n12 n13 he
      · cases h
    · cases h
  · cases h

/-! ## The check -/

theorem none_left {M : Meaning} {h1 h2 ht : Head} {cs : List (Col × Expr)} {src al : String} {is : List Nat} {p : Expr} {l : List Asn}
    (h : Scan.Ev M x o (.project h1 cs (.filter h2 (.table ht src al is) p)) (.ok l)) (hl : l = []) :
    ∃ l0, Scan.Ev M x o (.table ht src al is) (.ok l0) ∧ ∀ r ∈ l0, ∃ v, Expr.Ev M x o r p (.ok v) ∧ v ≠ some (.bool true) := by
  cases h with
  | project k1 k2 k3 =>
    have k3 := delivered_perm k3
    rw [hl] at k3
    have k3 := List.map_eq_nil_iff.1 (List.nil_perm.1 k3)
    subst k3
    cases k2
    cases k1 with
    | filter k4 k5 k6 =>
      have k6 := List.map_eq_nil_iff.1 (List.nil_perm.1 (delivered_perm k6))
      subst k6
      refine ⟨_, k4, fun r hr => ?_⟩
      obtain ⟨vs, k7, k8⟩ := keep_ok.1 k5
      obtain ⟨v, hv, k9⟩ := each_mem k7 r hr
      refine ⟨v, k9.2, fun e => ?_⟩
      subst e
      have : r ∈ held _ vs := List.mem_map.2 ⟨(r, some (.bool true)), List.mem_filter.2 ⟨k9.1, by simp⟩, rfl⟩
      rw [← k8] at this; cases this

theorem or_holds {M : Meaning} {f : Fn} {t : Ty} {a b : Expr} {v : Value} (hn : f.name = "GoogleSQL:$or") (h : Expr.Ev M x o r (.call f t [a, b]) (.ok v))
    (ha : ∀ res, Expr.Ev M x o r a res → res = .ok (some (.bool true))) : v = some (.bool true) := by
  cases h with
  | call hx _ _ | callForm hx _ _ => exact absurd (by rw [hn]; decide) hx
  | first hx _ => rcases hx with hx | hx <;> rw [hn] at hx <;> exact absurd hx (by decide)
  | caseNo hx _ | caseWith hx _ _ => rw [hn] at hx; exact absurd hx (by decide)
  | conn hx h1 h2 =>
    rcases hx with ⟨hx, -⟩ | ⟨-, rfl⟩
    · unfold isAnd at hx; rw [hn] at hx; exact absurd hx (by decide)
    cases h1 with
    | cons h3 h4 =>
      cases h4 with
      | cons h5 h6 =>
        cases h6
        obtain rfl := ha _ h3
        rcases h2 with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, h', _⟩ | ⟨h, _⟩
        · cases h
        · cases h; rfl
        · obtain ⟨e, h'⟩ := h' (.head _)
          simp only [List.mem_cons, reduceCtorEq, Except.ok.injEq, false_or, List.not_mem_nil, or_false] at h h'
          rw [← h'] at h; cases h
        · have := h _ (.head _); cases this

/-- 題名: 確認の文が真なら、中間テーブルのどの行も、分割の列が NULL でない -/
theorem check_query {notF orF nullF : Fn} {notT t1 t2 nullT : Ty} {h0 h1 h2 h3 ht : Head} {c0 d0 c : Col} {n0 src al : String} {is : List Nat} {cs : List (Col × Expr)} {rest : Expr} {b : Bool}
    {T : Tables} {rows : List (List Value)} (hr : ReadsAt (.mk T []) src (ht.at is) rows) (n1 : isOp D.env notF notT 1 (.fn .not) = true) (n3 : orF.name = "GoogleSQL:$or")
    (n4 : isOp D.env nullF nullT 1 (.fn .isNull) = true) (n5 : c0.id = d0.id)
    (he : Stmt.Ev (meaning D w node) T ⟨[(n0, c0)], .project h0 [(d0, .call notF notT [.subquery t1 "EXISTS" [] none (.project h1 cs (.filter h2 (.table ht src al is)
      (.call orF t2 [.call nullF nullT [.col c false], rest])))])] (.singleRow h3), b⟩ (.ok [[some (.bool true)]])) :
    ∀ r ∈ rows, r.length = (ht.at is).length ∧ Asn.of ht.ids r c.id ≠ some none := by
  cases he with
  | rows k1 k2 k3 =>
    obtain ⟨b, a, v, rfl, -, h2, h3⟩ := one_project (P := fun _ => True) k1 fun l h => ⟨_, by cases h; rfl, trivial⟩
    have hv : v = some (.bool true) := by
      simp only [List.map_cons, List.map_nil] at k2
      cases k2' : b c0.id with
      | none => simp [Asn.vals, k2'] at k2
      | some z =>
        simp [Asn.vals, k2'] at k2
        subst k2
        have k3 := List.perm_singleton.1 k3.symm
        rcases h3 _ _ k2' with ⟨-, rfl⟩ | ⟨h, -⟩
        · simpa using k3
        · exact absurd n5 h
    subst hv
    have n1' : plainOp? D.env notF [] notT 1 = some (.fn .not) := of_decide_eq_true n1
    have pc := fun h hn => plain_call (g := .not) (n := 1) h hn h2
    rcases pc n1' rfl with ⟨vs, h4, h5⟩ | ⟨e, -, h4⟩
    · have h4 : Exprs.Ev _ _ _ _ [_] _ := h4
      cases h4 with
      | cons h6 h7 =>
        cases h7
        generalize hk : "EXISTS" = kind at h6
        cases h6 with
        | scalarNone _ _ | scalarOne _ _ _ | array _ _ _ => exact absurd hk (by decide)
        | «exists» hp hs =>
          rw [params_nil hp] at hs
          rename_i l _
          have hl : l = [] := by cases l <;> first | rfl | cases h5
          obtain ⟨l0, h8, h9⟩ := none_left hs hl
          obtain ⟨h10, h11⟩ := copied_places hr h8
          refine fun r hr' => ⟨h11 r hr', fun h => ?_⟩
          obtain ⟨v, h12, h13⟩ := h9 _ (h10.mem_iff.2 (List.mem_map_of_mem hr'))
          exact h13 (or_holds n3 h12 fun res h' => by obtain ⟨u, h14, rfl⟩ := isNull_ev n4 h'; rw [h] at h14; cases h14; rfl)
    · cases h4

theorem copyCheck_ok {q : Stmt} {src : String} {at' : List Nat} {k : Nat} (h : copyChecked? D.env q = some (src, at', k)) {T : Tables} {rows : List (List Value)}
    (hr : ReadsAt (.mk T []) src at' rows) (he : Stmt.Ev (meaning D w node) T q (.ok [[some (.bool true)]])) : ∀ r ∈ rows, r[k]? ≠ some none := by
  unfold copyChecked? at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨n1, rfl, n3, n4, n5⟩ := hc
      obtain ⟨j, hj, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      obtain ⟨p1, p2, -⟩ := keyPlace_ok hj
      intro r hr' e
      obtain ⟨h1, h2⟩ := check_query hr n1 n3 n4 n5 he r hr'
      obtain ⟨u, h3, h4⟩ := placed_value (p1.trans h1.symm) p2
      rw [e] at h3; cases h3; exact h2 h4
    · cases h
  · cases h

/-! ## The MERGE -/

open Flowtract.Adapter (Partly copyAll)

theorem cut_whole {p : Expr} {y : Core.TimeFn × Col} (h : cutOf? D.env p = some y) : partOf p = none := by
  unfold cutOf? at h
  split at h
  · rfl
  · cases h

theorem cols_vals {M : Meaning} : ∀ {es : List Expr} {ids : List ColId} {v : List Value}, es.map colOf? = ids.map some → Exprs.Ev M x o r es (.ok v) → r.vals ids = some v
  | [], [], _, _, h => by cases h; rfl
  | [], _ :: _, _, e, _ | _ :: _, [], _, e, _ => by cases e
  | a :: es, i :: ids, v, e, h => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    unfold colOf? at e1
    split at e1
    · cases e1
      cases h with
      | cons h1 h2 =>
        obtain ⟨u, h3, h4⟩ := col_ev h1
        cases h4
        have := cols_vals e2 h2
        simp only [Asn.vals] at this ⊢
        simp [h3, this]
    · cases e1

theorem vals_right {a b : Asn} {ids : List ColId} {v : List Value} (h : b.vals ids = some v) : (a.with b).vals ids = some v :=
  vals_iff.2 (each_imp (fun i _ u _ e => by simp only [Asn.with, e, Option.some_or]) (vals_iff.1 h))

/-- 意味: 変数のテーブル `v` を読むと、値 `val` の行が、ちょうど 1 つ得られること。 -/
def HasValue (T : Tables) (v : String) (val : Value) : Prop := ∀ t, T v (.ok t) → t = [store [val]]

theorem variable_ev {M : Meaning} {T : Tables} {v al : String} {val : Value} (hv : HasValue T v val) {h : Head} {z : Nat} (hz : h.at [z] = [0]) (hi : h.ids.length = 1) {t t' : Ty} {u : Value}
    (he : Expr.Ev M (.mk T []) o r (.getField t (.subquery t' "SCALAR" [] none (.table h v al [z])) 0) (.ok u)) :
    val = none ∧ u = none ∨ ∃ xs, val = some (.struct xs) ∧ xs[0]? = some u := by
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.1 hi
  have one : ∀ l, Scan.Ev M (.mk T []) .empty (.table h v al [z]) (.ok l) → ∃ a, l = [a] ∧ a = .of [i] [val] := by
    intro l hs
    cases hs with
    | table h1 h2 h3 =>
      obtain rfl := hv _ h1
      rw [hz] at h2
      cases h2
      rw [hi] at h3
      exact ⟨_, List.perm_singleton.1 h3, rfl⟩
  have sub : ∀ y, Expr.Ev M (.mk T []) o r (.subquery t' "SCALAR" [] none (.table h v al [z])) (.ok y) → y = val := by
    intro y hy
    obtain ⟨a, rfl, h2⟩ := scalar_one one hy
    have h2 : (Asn.of [i] [val]).vals h.ids = some [y] := h2
    rw [hi] at h2
    simpa [Asn.of] using (vals_one h2).symm
  cases he with
  | getField h1 h2 => exact .inr ⟨_, (sub _ h1).symm, h2⟩
  | getNull h1 => exact .inl ⟨(sub _ h1).symm, rfl⟩

theorem inArray_mem {p : Value} (hp : p = none ∨ p.plain = true) {ps : List Value} (hs : ∀ q ∈ ps, Value.plain q = true) : Core.inArray p ps = some (.bool true) ↔ p ∈ ps := by
  rw [Core.inArray_true]
  constructor
  · rintro ⟨q, hq, h⟩
    rcases hp with rfl | hp
    · have e : Core.equal? none q = none := by cases q <;> rfl
      rw [e] at h; cases h
    · exact (Core.equal?_plain hp (hs q hq)).1 h ▸ hq
  · intro h; exact ⟨p, h, (Core.equal?_plain (hs p h) (hs p h)).2 rfl⟩

theorem two_args {a b : Expr} (ha : partOf a = none) (hb : partOf b = none) : valueArgs [a, b] = [a, b] ∧ [a, b].filterMap partOf = [] := by
  constructor
  · unfold valueArgs; rw [List.filter_cons, List.filter_cons, ha, hb]; rfl
  · rw [List.filterMap_cons, List.filterMap_cons, ha, hb]; rfl

theorem merge_query {t : Target} {T : Tables} {rows after : List (List Value)} {src al v' al' : String} {hs hb hv' : Head} {is : List Nat} {z j : Nat} {b0 : Bool} {b1 : Int} {inF : Fn}
    {t0 t1 t2 inT : Ty} {p : Expr} {es : List Expr} {cut : Core.TimeFn} {c : Col}
    (hr : ReadsAt (.mk T []) src (hb.at is) rows) {val : Value} {ps : List Value} {listed : List (List Value)} (hv : HasValue T v' val) (hl : ListsCopied ⟨src, hb.at is, j, cut⟩ listed val ps)
    (n1 : isOp D.env inF inT 2 (.fn (.lib (.arr .inArray))) = true) (n3 : hv'.at [z] = [0]) (n7 : hv'.ids.length = 1) (n8 : hs.ids = hb.ids) (n9 : hb.ids.Nodup)
    (n10 : es.map colOf? = hb.ids.map some) (n11 : hb.ids.length = (hb.at is).length) (ht : t.Sound) (n13 : ∀ i ∈ t.ids, i ∉ hs.ids)
    (hcut : cutOf? D.env p = some (cut, c)) (hj : t.ids.findIdx? (· = c.id) = some j)
    (he : Dml.Ev (meaning D w node) (.mk T []) t (.merge (.project hs [] (.table hb src al is)) (.lit t0 (.bool false) b0 b1)
      [⟨.target, .call inF inT [p, .getField t1 (.subquery t2 "SCALAR" [] none (.table hv' v' al' [z])) 0], none⟩, ⟨.source, yes, some es⟩]) (.ok after)) :
    ∃ ts new, Scan.Ev (meaning D w node) (.mk T []) .empty t.scan (.ok ts) ∧ new.Perm rows ∧
      ((∀ r ∈ rows, (CopyKey.mk src (hb.at is) j cut).part r ∈ ps) → (copyAll (CopyKey.mk src (hb.at is) j cut).part new (ts.map t.val) ps).Perm after) ∧
      ∀ qs : List Value, (∀ q ∈ qs, q ∈ ps) → Partly (CopyKey.mk src (hb.at is) j cut).part (ts.map t.val) after (copyAll (CopyKey.mk src (hb.at is) j cut).part new (ts.map t.val) qs) := by
  have hc : ∀ l, Scan.Ev (meaning D w node) (.mk T []) .empty t.scan (.ok l) → ∀ r ∈ l, ∀ u,
      Expr.Ev (meaning D w node) (.mk T []) .empty (r.with (nullRow hs)) (.call inF inT [p, .getField t1 (.subquery t2 "SCALAR" [] none (.table hv' v' al' [z])) 0]) (.ok u) →
        (u = some (.bool true) ↔ CopyKey.part ⟨src, hb.at is, j, cut⟩ (t.val r) ∈ ps) := by
    intro l hs' r hr' u hu
    have hp := cut_whole hcut
    obtain ⟨e1, e2⟩ := two_args (b := .getField t1 (.subquery t2 "SCALAR" [] none (.table hv' v' al' [z])) 0) hp rfl
    have n1' : plainOp? D.env inF [] inT 2 = some (.fn (.lib (.arr .inArray))) := of_decide_eq_true n1
    rcases plain_call (e2.symm ▸ n1') (by rw [e1]; rfl) hu with ⟨vs, h1, h2⟩ | ⟨_, _, h⟩
    case inr => cases h
    rw [e1] at h1
    cases h1 with
    | cons h3 h4 =>
      cases h4 with
      | cons h4 h5 =>
        cases h5
        have hi : c.id ∈ t.ids := by
          obtain ⟨h, e, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
          exact (of_decide_eq_true e) ▸ List.getElem_mem h
        obtain ⟨row, h6, h7⟩ := ht.rows hs' r hr'
        have hx : (r.with (nullRow hs)) c.id = Asn.of t.ids (t.val r) c.id := by
          have : t.val r = row := by simp [Target.val, h6]
          rw [this, ← h7]
          have : nullRow hs c.id = none := of_absent (n13 _ hi)
          simp [Asn.with, this]
        obtain ⟨h8, h9, -⟩ := cut_part (s := src) (is := hb.at is) hcut (vals_length (ht.vals hs' hr')).symm hj hx h3
        have hy := hl.1
        have key : u = some (.bool false) ∧ ps = [] ∨ u = Core.inArray (CopyKey.part ⟨src, hb.at is, j, cut⟩ (t.val r)) ps := by
          rcases variable_ev hv n3 n7 h4 with ⟨rfl, rfl⟩ | ⟨xs, rfl, h10⟩
          · rcases hy with ⟨-, hy⟩ | hy
            · cases h2; exact .inl ⟨rfl, hy⟩
            · cases hy
          · rcases hy with ⟨hy, -⟩ | hy
            · cases hy
            · cases hy; cases h10; rw [← h8]; cases h2; exact .inr rfl
        rcases key with ⟨rfl, rfl⟩ | rfl
        · simp
        · exact inArray_mem (h8 ▸ h9) hl.2.2.1
  obtain ⟨ts, ss, new, h1, h2, h3, h4, h5⟩ := merge_copies (part := CopyKey.part ⟨src, hb.at is, j, cut⟩) (ps := ps) ht (fun _ => is_lit rfl) hc he
  have hn : new.Perm rows := by
    obtain ⟨l, h6, rfl⟩ := h2
    obtain ⟨l0, h7, h8⟩ := no_project h6
    obtain ⟨h9, h10⟩ := copied_places hr h7
    have hi : ∀ row ∈ rows, ∀ v, Exprs.Ev (meaning D w node) (.mk T []) .empty ((nullRow t.scan.head).with (((Asn.of hb.ids row).only hs.ids).only hs.ids)) es (.ok v) → v = row := by
      intro row hr' v h
      have h11 := cols_vals n10 h
      have h12 : (((Asn.of hb.ids row).only hs.ids).only hs.ids).vals hb.ids = some row := by
        rw [n8, vals_same (only_same fun _ h => h), vals_same (only_same fun _ h => h)]
        exact vals_of n9 (n11.trans (h10 row hr').symm)
      rw [vals_right h12] at h11
      exact (Option.some.inj h11).symm
    have h13 : (l.map (Asn.only hs.ids)).Perm (rows.map fun row => ((Asn.of hb.ids row).only hs.ids).only hs.ids) := by
      refine (h8.map _).trans (((h9.map _).map _).trans (.of_eq ?_))
      simp [Function.comp_def]
    have h14 : Core.Each (fun b v => v = (b.vals hb.ids).getD []) (l.map (Asn.only hs.ids)) new := by
      refine each_imp (fun b hb' v _ h => ?_) h3
      obtain ⟨row, hr', rfl⟩ := List.mem_map.1 (h13.mem_iff.1 hb')
      have h12 : (((Asn.of hb.ids row).only hs.ids).only hs.ids).vals hb.ids = some row := by
        rw [n8, vals_same (only_same fun _ h => h), vals_same (only_same fun _ h => h)]
        exact vals_of n9 (n11.trans (h10 row hr').symm)
      rw [hi row hr' v h, h12]; rfl
    rw [each_eq.1 h14]
    refine (h13.map _).trans (.of_eq ?_)
    rw [List.map_map]
    conv => rhs; rw [← List.map_id rows]
    refine List.map_congr_left fun row hr' => ?_
    have h12 : (((Asn.of hb.ids row).only hs.ids).only hs.ids).vals hb.ids = some row := by
      rw [n8, vals_same (only_same fun _ h => h), vals_same (only_same fun _ h => h)]
      exact vals_of n9 (n11.trans (h10 row hr').symm)
    simp only [Function.comp, h12]; rfl
  exact ⟨ts, new, h1, hn, fun hz => h4 hl.2.1 fun r hr => hz r (hn.mem_iff.1 hr), h5⟩

/-- The list may come from other rows (`listed`) than the MERGE finds (`rows`): between the two statements rows can expire.

題名: 複製の代わりの MERGE は、変数の一覧にある分割を、中間テーブルの行の分割で、丸ごと置き換える -/
theorem mergeCopies_ok {t : Target} {d : Dml} {v : String} {k : CopyKey} (h : copyMerge? D.env t d = some (v, k)) {T : Tables} {rows after : List (List Value)}
    (hr : ReadsAt (.mk T []) k.source k.at rows) {val : Value} {ps : List Value} {listed : List (List Value)} (hv : HasValue T v val) (hl : ListsCopied k listed val ps)
    (he : Dml.Ev (meaning D w node) (.mk T []) t d (.ok after)) : ∃ ts new, Scan.Ev (meaning D w node) (.mk T []) .empty t.scan (.ok ts) ∧ new.Perm rows ∧
      ((∀ r ∈ rows, k.part r ∈ ps) → (copyAll k.part new (ts.map t.val) ps).Perm after) ∧
      ∀ qs : List Value, (∀ q ∈ qs, q ∈ ps) → Partly k.part (ts.map t.val) after (copyAll k.part new (ts.map t.val) qs) := by
  unfold copyMerge? at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨n1, rfl, n3, rfl, rfl, rfl, n7, n8, n9, n10, n11, n12, n13, -⟩ := hc
      split at h
      · rename_i cut c hcut
        obtain ⟨j, hj, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        exact merge_query hr hv hl n1 n3 n7 n8 n9 n10 n11 (Target.sound_iff.1 n12) n13 hcut hj he
      · cases h
    · cases h
  · cases h

end Flowtract.GoogleSql.Tree

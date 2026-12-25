import Flowtract.GoogleSql.Tree.Script.GateRun

/-!
# Flowtract.GoogleSql.Tree.Script.GateOpen — a statement under a flag that is TRUE

`Dml.under_open`: where the flag is TRUE, the statement with the condition permits everything the statement as written permits. An UPDATE is
left out: it is written as a MERGE with a source of one row, as an UPDATE that reads a variable is (`RawStmt.commands`), and that this
permits what the UPDATE permits is trusted here.

Not proved: that the statement with the condition permits nothing more there than the statement as written (a counterexample from a branch that is
taken rests on it); that the statements the reader delivers satisfy the hypotheses; the step from `Control.flat_ok`, which speaks about a script with branches,
to these two theorems.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

variable {M : Meaning} {x : Ctx} {o r r' : Asn} {f : Flag} {t : Target} {b : ColId} {g q : Expr}

/-- 意味: TRUE の値。 -/
abbrev yesV : Value := some (.bool true)

theorem Expr.under_open {a : Expr} {res} (hg : Is M x o r g yesV) (h : Expr.Ev M x o r a res) : Expr.Ev M x o r (Expr.under g a) res := by
  unfold Expr.under
  split
  · exact h
  · exact h
  · exact (if_known hg).2 (.inl h)

theorem Exprs.under_open {o r : Asn} (hg : Is M x o r g yesV) {as : List Expr} : ∀ {res}, Exprs.Ev M x o r as res → Exprs.Ev M x o r (as.map (Expr.under g)) res
  | .ok _, h => exprs_ok.2 ((each_map_left _).2 (each_imp (fun _ _ _ _ h => Expr.under_open hg h) (exprs_ok.1 h)))
  | .error _, h => by
    obtain ⟨a, h1, h2⟩ := exprs_err.1 h
    exact exprs_err.2 ⟨_, List.mem_map_of_mem h1, Expr.under_open hg h2⟩

/-! ## The source -/

/-- 意味: ソースの行に、変数の値の列を加えたもの。 -/
def withFlag (b : ColId) (r : Asn) : Asn := r.with (.of [b] [yesV])

theorem withFlag_at {i : ColId} : withFlag b r i = if i = b then some yesV else r i := by
  simp only [withFlag, Asn.with, Asn.of, Asn.empty]; split <;> simp

theorem is_flag (h : r (f.at b).id = some yesV) : Is M x o r (at_ (f.at b)) yesV := is_at h

theorem under_open_scan (h : f.Holds x yesV) {s : Scan} {l : List Asn} (hs : Scan.Ev M x o s (.ok l)) :
    Scan.Ev M x o (s.under b f) (.ok (l.map fun r => (withFlag b r).only (s.head.ids ++ [b]))) :=
  (under_ok h).2 ⟨l, hs, by rw [ite_eq_left rfl]; rfl⟩

theorem under_open_err {s : Scan} {e : Err} (hs : Scan.Ev M x o s (.error e)) : Scan.Ev M x o (s.under b f) (.error e) := by
  unfold Scan.under
  exact filter_err.2 (.inl (plus_err.2 (.inl hs)))

theorem under_ids (h : f.Holds x yesV) {s : Scan} : (s.under b f).head.ids = s.head.ids ++ [b] :=
  ids_snoc (c := f.at b) (by simp [Flag.at, h.type, boolT, Ty.sql?])

theorem source_open (h : f.Holds x yesV) {s : Scan} {ss} (hs : Source M x s ss) : Source M x (s.under b f) (ss.map (withFlag b)) := by
  obtain ⟨l, h1, rfl⟩ := hs
  refine ⟨_, under_open_scan h h1, ?_⟩
  rw [under_ids h, List.map_map, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  funext i
  simp only [Function.comp, Asn.only, withFlag_at, List.mem_append, List.mem_singleton]
  by_cases h1 : i = b <;> by_cases h2 : i ∈ s.head.ids <;> simp [h1, h2]

/-! ## INSERT -/

theorem Added.Ev.under_open (h : f.Holds x yesV) : ∀ {src : List (Scan × List Expr)} {res}, Added.Ev M x src res →
    (∀ s ∈ src, ∀ i ∈ Expr.readsAll s.2, i ∈ s.1.head.ids ∧ i ≠ b) →
    Added.Ev M x (src.map fun s => (s.1.under b f, s.2.map (Expr.under (at_ (f.at b))))) res := by
  have row : ∀ {s : Scan} {es : List Expr} {r res}, (∀ i ∈ Expr.readsAll es, i ∈ s.head.ids ∧ i ≠ b) → Exprs.Ev M x .empty r es res →
      Exprs.Ev M x .empty ((withFlag b r).only (s.head.ids ++ [b])) (es.map (Expr.under (at_ (f.at b)))) res := by
    intro s es r res hn hr
    refine Exprs.under_open (is_flag (by simp [Flag.at, Asn.only, withFlag_at])) ((Exprs.ev_on fun i hi => ?_).2 hr)
    obtain ⟨h1, h2⟩ := hn i hi
    simp [Asn.only, withFlag_at, h1, h2]
  intro src res hr
  induction hr with
  | nil => exact fun _ => .nil
  | cons h1 h2 _ ih =>
    intro hn
    exact .cons (under_open_scan h h1) ((each_map_left _).2 (each_imp (fun _ _ _ _ h3 => row (hn _ List.mem_cons_self) h3) h2))
      (ih fun s hs => hn s (List.mem_cons_of_mem _ hs))
  | scanErr h1 h2 => exact fun _ => .scanErr (List.mem_map_of_mem h1) (under_open_err h2)
  | err h1 h2 h3 h4 => exact fun hn => .err (List.mem_map_of_mem h1) (under_open_scan h h2) (List.mem_map_of_mem h3) (row (hn _ h1) h4)

/-! ## MERGE -/

/-- 意味: 結合の行 `j` に、変数の値の列を加えたものが `j'` であること。ソースの行を持たない組では、その列の値については何も言わない。 -/
structure Marked (b : ColId) (j j' : Joined Nat) : Prop where
  side : j'.side = j.side
  target : j'.target = j.target
  row : ∀ i, i ≠ b → j'.row i = j.row i
  flag : j.side ≠ .target → j'.row b = some yesV

theorem null_flagged {h h' : Head} (hi : h'.ids = h.ids ++ [b]) {i : ColId} (hn : i ≠ b) : nullRow h' i = nullRow h i := by
  by_cases h1 : i ∈ h.ids
  · rw [nullRow_mem h1, nullRow_mem (by rw [hi]; exact List.mem_append_left _ h1)]
  · rw [nullRow_not h1, nullRow_not (by rw [hi]; simp [h1, hn])]

theorem joined_marked {th h h' : Head} (hi : h'.ids = h.ids ++ [b]) {ts : List (Asn × Nat)} {ss : List Asn} {hits : List (List Bool)} :
    Each (Marked b) (joined th h ts ss hits) (joined th h' ts (ss.map (withFlag b)) hits) := by
  have hw : ∀ a r : Asn, (∀ i, i ≠ b → (a.with (withFlag b r)) i = (a.with r) i) ∧ (a.with (withFlag b r)) b = some yesV := fun a r =>
    ⟨fun i hn => by simp [Asn.with, withFlag_at, hn], by simp [Asn.with, withFlag_at]⟩
  unfold joined
  refine each_append (each_flatMap fun a _ => ?_) ?_
  · split
    · rw [List.zip_map_left, List.filter_map, List.map_map]
      exact each_maps fun p _ => ⟨rfl, rfl, (hw _ _).1, fun _ => (hw _ _).2⟩
    · exact each_one ⟨rfl, rfl, fun i hn => by simp only [Asn.with, null_flagged hi hn], fun h => absurd rfl h⟩
  · rw [List.zipIdx_map, List.filter_map, List.map_map]
    exact each_maps fun p _ => ⟨rfl, rfl, (hw _ _).1, fun _ => (hw _ _).2⟩

theorem under_side {c : Clause} : (c.under g q).side = c.side := by unfold Clause.under; split <;> simp_all

theorem numbered_under (cs : List Clause) : numbered (cs.map (Clause.under g q)) = (numbered cs).map fun c => (c.1, c.2.under g q) := by
  simp [numbered, List.zipIdx_map, Function.comp_def]

theorem clausesFor_open (side : Side) (cs : List Clause) :
    clausesFor side (cs.map (Clause.under g q)) = (clausesFor side cs).map fun c => (c.1, c.2.under g q) := by
  simp only [clausesFor, numbered_under, List.filter_map]
  congr 1
  exact List.filter_congr fun c _ => by simp [under_side]

theorem written_open (cs : List Clause) (n : Nat) :
    written (cs.map (Clause.under g q)) n = ((numbered cs).lookup n).bind fun c => c.act.map (·.map (Expr.under (if c.side = .target then q else g))) := by
  simp only [written, numbered_under, lookup_map (f := Clause.under g q)]
  cases (numbered cs).lookup n with
  | none => rfl
  | some c => unfold Clause.under; cases h : c.side <;> simp [h]

theorem numbered_lookup' {cs : List Clause} {n : Nat} {c : Clause} (h : (n, c) ∈ numbered cs) : (numbered cs).lookup n = some c := by
  suffices ∀ (cs : List Clause) (k : Nat), (n, c) ∈ (cs.zipIdx k).map (fun c => (c.2 + 1, c.1)) → k < n ∧ ((cs.zipIdx k).map fun c => (c.2 + 1, c.1)).lookup n = some c from
    (this cs 0 h).2
  intro cs
  induction cs with
  | nil => intro k h; cases h
  | cons d cs ih =>
    intro k h
    simp only [List.zipIdx_cons, List.map_cons, List.mem_cons, List.lookup_cons] at h ⊢
    rcases h with h | h
    · cases h; simp
    · obtain ⟨h1, h2⟩ := ih (k + 1) h
      exact ⟨by omega, by rw [beq_eq_false_iff_ne.2 (by omega)]; exact h2⟩

/-- The clause that was chosen is one for the kind of the row. -/
theorem chosen_side {cs : List Clause} {side : Side} {n : Nat} (h : Chosen.Ev M x r (clausesFor side cs) (.ok n)) :
    n = 0 ∨ ∃ c ∈ cs, (numbered cs).lookup n = some c ∧ c.side = side := by
  have key : ∀ {l res}, Chosen.Ev M x r l res → res = .ok n → n = 0 ∨ ∃ c, (n, c) ∈ l := by
    intro l res h
    induction h with
    | nil => intro e; cases e; exact .inl rfl
    | hit => intro e; cases e; exact .inr ⟨_, List.mem_cons_self⟩
    | miss _ _ _ ih => intro e; exact (ih e).imp id fun ⟨c, hc⟩ => ⟨c, List.mem_cons_of_mem _ hc⟩
    | err | bad => intro e; cases e
  refine (key h rfl).imp id fun ⟨c, hc⟩ => ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
  exact ⟨c, mem_numbered h1, numbered_lookup' h1, by simpa using h2⟩

section
variable {cs : List Clause} {j j' : Joined Nat}

/-- 意味: 式 `a` が、変数の値の列を読まないこと。 -/
abbrev Expr.Unlit (b : ColId) (a : Expr) : Prop := ∀ i ∈ a.reads, i ≠ b

theorem Marked.ev (hl : Marked b j j') {a : Expr} (hn : a.Unlit b) {res} (h : Expr.Ev M x .empty j.row a res) : Expr.Ev M x .empty j'.row a res :=
  (Expr.ev_on fun i hi => hl.row i (hn i hi)).2 h

theorem Marked.gate (h : f.Holds x yesV) (hl : Marked b j j') {side : Side} (hs : side = j.side) :
    Is M x .empty j'.row (if side = .target then f.read (b + 1) else at_ (f.at b)) yesV := by
  split
  · exact Flag.read_is h
  · rename_i hn; exact is_flag (hl.flag (hs ▸ hn))

theorem Marked.cond (h : f.Holds x yesV) (hl : Marked b j j') {c : Clause} (hs : c.side = j.side) (hn : c.cond.Unlit b) {res}
    (hr : Expr.Ev M x .empty j.row c.cond res) : Expr.Ev M x .empty j'.row (c.under (at_ (f.at b)) (f.read (b + 1))).cond res := by
  have h1 := hl.gate (M := M) h hs
  unfold Clause.under
  split
  · exact (if_known (Flag.read_is h)).2 (.inl (hl.ev hn hr))
  · rename_i h2; rw [ite_eq_right h2] at h1; exact Expr.under_open h1 (hl.ev hn hr)

theorem Marked.chosen (h : f.Holds x yesV) (hl : Marked b j j') (hn : ∀ c ∈ cs, c.cond.Unlit b) {res} (hr : Chosen.Ev M x j.row (clausesFor j.side cs) res) :
    Chosen.Ev M x j'.row (clausesFor j'.side (cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1))))) res := by
  rw [clausesFor_open, hl.side]
  have hc : ∀ c ∈ clausesFor j.side cs, c.2.side = j.side ∧ c.2.cond.Unlit b := fun c hc => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
    exact ⟨by simpa using h2, hn _ (mem_numbered h1)⟩
  generalize clausesFor j.side cs = l at hr hc
  induction hr with
  | nil => exact .nil
  | hit h1 => have h2 := hc _ List.mem_cons_self; exact .hit (hl.cond h h2.1 h2.2 h1)
  | miss h1 h2 _ ih => have h3 := hc _ List.mem_cons_self; exact .miss (hl.cond h h3.1 h3.2 h1) h2 (ih fun c h => hc c (List.mem_cons_of_mem _ h))
  | err h1 => have h2 := hc _ List.mem_cons_self; exact .err (hl.cond h h2.1 h2.2 h1)
  | bad h1 h2 => have h3 := hc _ List.mem_cons_self; exact .bad (hl.cond h h3.1 h3.2 h1) h2

theorem Marked.exprs (h : f.Holds x yesV) (hl : Marked b j j') (hn : ∀ c ∈ cs, ∀ a ∈ c.values, a.Unlit b) {n : Nat} {es : List Expr}
    (hc : Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) (hw : written cs n = some es) :
    ∃ es', written (cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1)))) n = some es' ∧ ∀ res, Exprs.Ev M x .empty j.row es res → Exprs.Ev M x .empty j'.row es' res := by
  rcases chosen_side hc with rfl | ⟨c, hm, h1, h2⟩
  · rw [written_zero] at hw; cases hw
  · have h3 : c.act = some es := by simpa [written, h1] using hw
    refine ⟨es.map (Expr.under (if c.side = .target then f.read (b + 1) else at_ (f.at b))), by rw [written_open, h1]; simp [h3], fun res hr => ?_⟩
    refine Exprs.under_open (hl.gate h h2) ((Exprs.ev_on fun i hi => ?_).2 hr)
    obtain ⟨a, h4, h5⟩ := mem_readsAll.1 hi
    exact hl.row i (hn c hm a (by simpa [Clause.values, h3] using h4) i h5)

theorem written_none {n : Nat} (h : written cs n = none) : written (cs.map (Clause.under g q)) n = none := by
  rw [written_open]
  unfold written at h
  cases h1 : (numbered cs).lookup n with
  | none => rfl
  | some c => rw [h1] at h; simp only [Option.bind_some] at h ⊢; rw [h]; rfl

theorem written_same {n : Nat} : (written (cs.map (Clause.under g q)) n).isSome = (written cs n).isSome := by
  rw [written_open]
  unfold written
  cases (numbered cs).lookup n <;> simp

theorem Marked.wrote (h : f.Holds x yesV) (hl : Marked b j j') (hn : ∀ c ∈ cs, ∀ a ∈ c.values, a.Unlit b) {n : Nat} {w}
    (hc : Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) (hw : Wrote M x cs j.row n w) :
    Wrote M x (cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1)))) j'.row n w := by
  unfold Wrote at hw ⊢
  cases h1 : written cs n with
  | none => rw [h1] at hw; rw [written_none h1]; exact hw
  | some es =>
    rw [h1] at hw
    obtain ⟨es', h2, h3⟩ := hl.exprs h hn hc h1
    obtain ⟨vs, h4, h5⟩ := hw
    rw [h2]; exact ⟨vs, h4, h3 _ h5⟩

theorem apart_open (hP : Helpers M) {a p : Expr} (h : Apart M a p) : Apart M (Expr.under g a) p := by
  unfold Expr.under
  split
  · exact h
  · exact h
  · exact (apart_if hP).2 (.inr (.inl h))

/-- A part of a clause that may be computed early stays one. -/
theorem apart_clause (hP : Helpers M) {c : Clause} {p : Expr} : (Apart M c.cond p → Apart M (c.under g q).cond p) ∧
    ∀ a ∈ c.values, Apart M a p → ∃ a' ∈ (c.under g q).values, Apart M a' p := by
  have hv : ∀ {k : Expr}, ∀ a ∈ c.values, Apart M a p → ∃ a' ∈ (c.act.map (·.map (Expr.under k))).getD [], Apart M a' p := by
    intro k a ha hp
    cases h : c.act with
    | none => simp [Clause.values, h] at ha
    | some es =>
      simp only [Clause.values, h, Option.getD_some] at ha
      exact ⟨_, List.mem_map_of_mem ha, apart_open hP hp⟩
  unfold Clause.under
  split
  · exact ⟨fun h => (apart_if hP).2 (.inr (.inl h)), hv⟩
  · exact ⟨apart_open hP, hv⟩

end

/-- 意味: 結合の行と、それに当てはまる句の番号の組から、`Twice`、`Clash`、`untouched` が使う部分だけを取り出したもの。 -/
def marks (js : List (Joined Nat)) (ns : List Nat) : List (Option Nat × Nat) := (js.zip ns).map fun p => (p.1.target, p.2)

theorem marked_marks : ∀ {js js' : List (Joined Nat)} {ns : List Nat}, Each (Marked b) js js' → marks js' ns = marks js ns
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | j :: js, j' :: js', n :: ns, h => by
    have ih := marked_marks (ns := ns) h.2
    simp only [marks, List.zip_cons_cons, List.map_cons, h.1.target] at ih ⊢
    rw [ih]

theorem marked_targets : ∀ {js js' : List (Joined Nat)}, Each (Marked b) js js' → js'.map (·.target) = js.map (·.target)
  | [], [], _ => rfl
  | j :: js, j' :: js', h => by simp only [List.map_cons, h.1.target, marked_targets h.2]

theorem some_marks {js : List (Joined Nat)} {ns : List Nat} {P : Option Nat → Nat → Prop} : (∃ p ∈ js.zip ns, P p.1.target p.2) ↔ ∃ m ∈ marks js ns, P m.1 m.2 := by
  simp only [marks, List.mem_map]
  exact ⟨fun ⟨p, h, h1⟩ => ⟨_, ⟨p, h, rfl⟩, h1⟩, fun ⟨_, ⟨p, h, h2⟩, h1⟩ => ⟨p, h, by subst h2; exact h1⟩⟩

theorem marked_clash {cs : List Clause} {js js' : List (Joined Nat)} {ns} (h : Each (Marked b) js js') : Clash (cs.map (Clause.under g q)) js' ns ↔ Clash cs js ns := by
  have count : ∀ (js : List (Joined Nat)) i, ((js.zip ns).filter fun p => decide (p.1.target = some i) && decide (p.2 ≠ 0)).length =
      ((marks js ns).filter fun m => decide (m.1 = some i) && decide (m.2 ≠ 0)).length := fun js i => by
    rw [marks, List.filter_map, List.length_map]; rfl
  unfold Clash
  refine exists_congr fun i => ?_
  rw [count, count, marked_marks h, some_marks (P := fun a n => a = some i ∧ (written (cs.map (Clause.under g q)) n).isSome = true),
    some_marks (P := fun a n => a = some i ∧ (written cs n).isSome = true), marked_marks h]
  simp only [written_same]

theorem marked_twice {js js' : List (Joined Nat)} {ns} (h : Each (Marked b) js js') : Twice js' ns ↔ Twice js ns := by
  have count : ∀ (js : List (Joined Nat)) i, (js.filter (·.target = some i)).length = ((js.map (·.target)).filter (· = some i)).length := fun js i => by
    rw [List.filter_map, List.length_map]; rfl
  unfold Twice
  refine exists_congr fun i => ?_
  rw [count, count, marked_targets h, some_marks (P := fun a n => a = some i ∧ n ≠ 0), some_marks (P := fun a n => a = some i ∧ n ≠ 0), marked_marks h]

theorem marked_untouched {ts : List (Asn × Nat)} {js js' : List (Joined Nat)} {ns} (h : Each (Marked b) js js') : untouched ts js' ns = untouched ts js ns := by
  have all : ∀ (js : List (Joined Nat)) (i : Nat), ((js.zip ns).all fun p => decide (p.1.target = some i → p.2 = 0)) =
      (marks js ns).all fun m => decide (m.1 = some i → m.2 = 0) := fun js i => by rw [marks, List.all_map]; rfl
  simp only [untouched, all, marked_marks h]

/-- 意味: 文の式が読む列。 -/
def Dml.reads : Dml → List ColId
  | .insert src => src.flatMap fun s => Expr.readsAll s.2
  | .update c sets => c.reads ++ Expr.readsAll (sets.filterMap id)
  | .delete c => c.reads
  | .truncate => []
  | .merge _ on cs => on.reads ++ cs.flatMap fun c => Expr.readsAll (c.cond :: c.values)

theorem merge_open (hP : Helpers M) (h : f.Holds x yesV) {s : Scan} {on : Expr} {cs : List Clause} {res}
    (hn : ∀ i ∈ (Dml.merge s on cs).reads, i ∈ (Dml.merge s on cs).ids t) (hr : Dml.Ev M x t (.merge s on cs) res) : Dml.Ev M x t (mergeUnder t f s on cs) res := by
  unfold mergeUnder
  have hb : ∀ i ∈ (Dml.merge s on cs).reads, i ≠ above ((Dml.merge s on cs).ids t) := fun i hi => Nat.ne_of_lt (above_gt (hn i hi))
  generalize above ((Dml.merge s on cs).ids t) = b at hb
  have hbo : on.Unlit b := fun i hi => hb i (List.mem_append_left _ hi)
  have hbc : ∀ c ∈ cs, ∀ a ∈ c.cond :: c.values, a.Unlit b := fun c hc a ha i hi =>
    hb i (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, mem_readsAll.2 ⟨a, ha, hi⟩⟩))
  have hb1 : ∀ c ∈ cs, c.cond.Unlit b := fun c hc => hbc c hc _ List.mem_cons_self
  have hb2 : ∀ c ∈ cs, ∀ a ∈ c.values, a.Unlit b := fun c hc a ha => hbc c hc a (List.mem_cons_of_mem _ ha)
  have hon : ∀ {a ss res}, OnEach.Ev M x .empty (some on) a ss res →
      OnEach.Ev M x .empty (some (Expr.under (at_ (f.at b)) on)) a (ss.map (withFlag b)) res := by
    intro a ss res h1
    have h2 := (onEach_iff (a' := a) (f := withFlag b) fun r _ i hi => by simp [Asn.with, withFlag_at, hbo i hi]).2 h1
    have h3 : ∀ r ∈ ss.map (withFlag b), Is M x .empty (a.with r) (at_ (f.at b)) yesV := fun r hr => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hr
      exact is_flag (by simp [Flag.at, Asn.with, withFlag_at])
    clear h1
    generalize ss.map (withFlag b) = rs at h2 h3
    generalize hp : some on = p at h2
    induction rs generalizing res with
    | nil => cases h2 with
      | nil => exact .nil
      | cross => cases hp
      | err h4 _ => cases h4
    | cons r rs ih =>
      cases h2 with
      | cross => cases hp
      | cons h4 h5 => cases hp; exact .cons (Expr.under_open (h3 _ List.mem_cons_self) h4) (ih (fun r hr => h3 r (List.mem_cons_of_mem _ hr)) h5)
      | err h4 h5 => cases hp; exact .err h4 (Expr.under_open (h3 _ h4) h5)
  have hits : ∀ {ts ss hs}, Each (fun r bs => OnEach.Ev M x .empty (some on) r ss (.ok bs)) ts hs →
      Each (fun r bs => OnEach.Ev M x .empty (some (Expr.under (at_ (f.at b)) on)) r (ss.map (withFlag b)) (.ok bs)) ts hs := each_imp fun _ _ _ _ => hon
  have hl : ∀ {ts : List (Asn × Nat)} {ss hs}, Each (Marked b) (joined t.scan.head s.head ts ss hs) (joined t.scan.head (s.under b f).head ts (ss.map (withFlag b)) hs) :=
    joined_marked (under_ids h)
  -- the clauses chosen, row by row
  have hch : ∀ {js js' : List (Joined Nat)} {ns}, Each (Marked b) js js' → Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns →
      Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side (cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1))))) (.ok n)) js' ns := by
    intro js
    induction js with
    | nil => intro js' ns h1 h2; cases js' with | nil => (cases ns with | nil => exact trivial | cons => cases h2) | cons => cases h1
    | cons j js ih =>
      intro js' ns h1 h2
      cases js' with
      | nil => cases h1
      | cons j' js' => cases ns with
        | nil => cases h2
        | cons n ns => exact ⟨h1.1.chosen h hb1 h2.1, ih h1.2 h2.2⟩
  have hwr : ∀ {js js' : List (Joined Nat)} {ns ws}, Each (Marked b) js js' → Each (fun j n => Chosen.Ev M x j.row (clausesFor j.side cs) (.ok n)) js ns →
      Each (fun p v => Wrote M x cs p.1.row p.2 v) (js.zip ns) ws →
      Each (fun p v => Wrote M x (cs.map (Clause.under (at_ (f.at b)) (f.read (b + 1)))) p.1.row p.2 v) (js'.zip ns) ws := by
    intro js
    induction js with
    | nil => intro js' ns ws h1 _ h3; cases js' with | nil => (cases ws with | nil => exact trivial | cons => cases h3) | cons => cases h1
    | cons j js ih =>
      intro js' ns ws h1 h2 h3
      cases js' with
      | nil => cases h1
      | cons j' js' => cases ns with
        | nil => cases h2
        | cons n ns => cases ws with
          | nil => cases h3
          | cons w ws => exact ⟨h1.1.wrote h hb2 h2.1 h3.1, ih h1.2 h2.2 h3.2⟩
  have pick : ∀ {js js' : List (Joined Nat)} {ns : List Nat} {j n}, Each (Marked b) js js' → (j, n) ∈ js.zip ns → ∃ j', (j', n) ∈ js'.zip ns ∧ Marked b j j' := by
    intro js
    induction js with
    | nil => intro js' ns j n _ h2; simp at h2
    | cons j js ih =>
      intro js' ns k n h1 h2
      cases js' with
      | nil => cases h1
      | cons j' js' => cases ns with
        | nil => simp at h2
        | cons m ns =>
          rcases List.mem_cons.1 h2 with h2 | h2
          · cases h2; exact ⟨j', List.mem_cons_self, h1.1⟩
          · obtain ⟨k', h3, h4⟩ := ih h1.2 h2; exact ⟨k', List.mem_cons_of_mem _ h3, h4⟩
  cases hr with
  | merge h1 h2 h3 h4 hj h5 h6 h7 h8 h9 h10 =>
    subst hj
    exact .merge h1 h2 (source_open h h3) (hits h4) rfl (hch hl h5) (hwr hl h5 h6) (fun h11 => h7 ((marked_clash hl).1 h11)) h8
      (by rw [marked_untouched hl]; exact h9) h10
  | mergeMany h1 h2 => exact .mergeMany h1 h2
  | mergeSource h1 h2 => exact .mergeSource h1 (under_open_err h2)
  | mergeOn h1 h2 h3 h4 => exact .mergeOn h1 (source_open h h2) h3 (hon h4)
  | mergeCond h1 h2 h3 h4 h5 =>
    obtain ⟨j', h6, _, h7⟩ := each_mem hl _ h4
    exact .mergeCond h1 (source_open h h2) (hits h3) h6 (h7.chosen h hb1 h5)
  | mergeCondEarly h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨j', h8, _, h9⟩ := each_mem hl _ h4
    exact .mergeCondEarly h1 (source_open h h2) (hits h3) h8 (List.mem_map_of_mem h5) ((apart_clause hP).1 h6) (h9.ev (fun i hi => hb1 _ h5 i (h6.reads i hi)) h7)
  | mergeErr h1 h2 h3 hj h4 h5 h6 h7 =>
    subst hj
    obtain ⟨j', h8, h9⟩ := pick hl h5
    obtain ⟨es', h10, h11⟩ := h9.exprs h hb2 (each_zip h4 _ h5) h6
    exact .mergeErr h1 (source_open h h2) (hits h3) rfl (hch hl h4) h8 h10 (h11 _ h7)
  | mergeEarly h1 h2 h3 hj h4 h5 h6 h7 h8 h9 =>
    subst hj
    obtain ⟨j', h10, _, h11⟩ := each_mem hl _ h5
    obtain ⟨a', h12, h13⟩ := (apart_clause hP).2 _ h7 h8
    exact .mergeEarly h1 (source_open h h2) (hits h3) rfl (hch hl h4) h10 (List.mem_map_of_mem h6) h12 h13 (h11.ev (fun i hi => hb2 _ h6 _ h7 i (h8.reads i hi)) h9)
  | mergeUnfit h1 h2 h3 hj h4 h5 h6 =>
    subst hj
    exact .mergeUnfit h1 (source_open h h2) (hits h3) rfl (hch hl h4) (hwr hl h4 h5) (h6.imp (fun h7 => ⟨(marked_twice hl).2 h7.1, h7.2⟩) id)
  | scanErr _ h1 => exact .scanErr (by simp) h1

/-- 題名: 実行する分岐の INSERT、DELETE、TRUNCATE、MERGE では、書かれた文に許される結果は、条件を付けた文にも許される

変数:
* `M` — 関数の意味
* `x` — テーブルの内容と、実行の環境
* `f` — 文を実行するかどうかを決める変数
* `t` — 文が行を変えるテーブル
* `d` — 書かれた文
* `res` — 書かれた文の結果 -/
theorem Dml.under_open (hP : Helpers M) (h : f.Holds x yesV) {d : Dml} {res} (hu : ∀ c sets, d ≠ .update c sets) (hn : ∀ i ∈ d.reads, i ∈ d.ids t)
    (hi : ∀ src, d = .insert src → ∀ s ∈ src, ∀ i ∈ Expr.readsAll s.2, i ∈ s.1.head.ids)
    (ht : d = .truncate → ∃ ts, Scan.Ev M x .empty t.scan (.ok ts)) (hr : Dml.Ev M x t d res) : Dml.Ev M x t (d.under t f) res := by
  cases d with
  | update c sets => exact absurd rfl (hu c sets)
  | merge s on cs => exact merge_open hP h hn hr
  | insert src =>
    have ha : ∀ {res}, Added.Ev M x src res → Added.Ev M x (src.map fun s => (s.1.under (above ((Dml.insert src).ids t)) f,
        s.2.map (Expr.under (at_ (f.at (above ((Dml.insert src).ids t))))))) res := fun h1 => h1.under_open h fun s hs i h2 =>
      ⟨hi src rfl s hs i h2, Nat.ne_of_lt (above_gt (hn i (List.mem_flatMap.2 ⟨s, hs, h2⟩)))⟩
    cases hr with
    | insert h1 h2 h3 h4 h5 => exact .insert h1 h2 (ha h3) h4 h5
    | insertErr h1 => exact .insertErr (ha h1)
    | insertUnfit h1 h2 h3 => exact .insertUnfit (ha h1) h2 h3
    | scanErr _ h1 => exact .scanErr (by simp [Dml.under]) h1
  | delete c =>
    have hc : ∀ {r res}, Expr.Ev M x .empty r c res → Expr.Ev M x .empty r (ifE boolT (f.read (above ((Dml.delete c).ids t))) c no) res := fun h1 =>
      (if_known (Flag.read_is h)).2 (.inl h1)
    cases hr with
    | delete h1 h2 h3 h4 => exact .delete h1 (each_imp (fun _ _ _ _ => hc) h2) h3 h4
    | deleteCond h1 h2 h3 => exact .deleteCond h1 h2 (hc h3)
    | deleteBad h1 h2 h3 h4 => exact .deleteBad h1 (each_imp (fun _ _ _ _ => hc) h2) h3 h4
    | scanErr _ h1 => exact .scanErr (by simp [Dml.under]) h1
  | truncate =>
    obtain ⟨ts, h1⟩ := ht rfl
    cases hr with
    | truncate =>
      have h2 : Each (fun r v => Expr.Ev M x .empty r (f.read (above ((Dml.truncate).ids t))) (.ok v)) ts (ts.map fun _ => yesV) :=
        each_eq.2 rfl |> each_imp fun _ _ _ _ h3 => (Flag.read_is h _).2 (by rw [h3])
      refine .delete h1 h2 ?_ (.refl _)
      rw [List.filter_eq_nil_iff.2 fun p hp => ?_]
      · exact trivial
      · obtain ⟨_, _, h3⟩ := List.mem_map.1 (List.of_mem_zip hp).2
        simp [← h3]
    | scanErr h2 _ => exact absurd rfl h2

end Flowtract.GoogleSql.Tree

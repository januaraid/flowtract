import Flowtract.Whole.Run

/-!
# Flowtract.Whole.RunExists — every permitted order of the nodes has a run

`run_of_order`: whatever the nodes send, however their statements end, and in whichever order that respects the declared dependencies the tool takes them, there is a record of the run. So a claim about all records leaves no order out, and
the definitions of a run get stuck nowhere: a node ends, or it stops.
-/

namespace Flowtract.Whole

open GoogleSql.Tree (State)
open GoogleSql.Tree.Reference (Memory Outcome World run_some walk_run)

/-! ## Finitely many routines -/

/-- 意味: 関数か手続きのある名前が、一覧 `l` にあるものだけであること。 -/
def Store.Few (s : Store) : Prop := ∃ l : List String, ∀ n, (s (.function n)).isSome = true ∨ (s (.procedure n)).isSome = true → n ∈ l

theorem Store.Few.over {a b : Store} : a.Few → b.Few → (a.over b).Few
  | ⟨l, h⟩, ⟨l', h'⟩ => ⟨l ++ l', fun n hn => by
    simp only [Store.over, Option.isSome_or, Bool.or_eq_true] at hn
    rcases hn with (hn | hn) | (hn | hn)
    · exact List.mem_append_left _ (h n (.inl hn))
    · exact List.mem_append_right _ (h' n (.inl hn))
    · exact List.mem_append_left _ (h n (.inr hn))
    · exact List.mem_append_right _ (h' n (.inr hn))⟩

theorem Store.few_none : Store.none.Few := ⟨[], fun _ h => by simp [Store.none] at h⟩

theorem Store.Few.put {s : Store} (h : s.Few) (n : String) (t : Option Thing) : (s.put (.table n) t).Few := by
  obtain ⟨l, h⟩ := h
  exact ⟨l, fun k hk => h k (by simpa [Store.put] using hk)⟩

theorem written_few (C : String → Columns) (st : State) : (written C st).Few := ⟨[], fun _ h => by simp [written] at h⟩

theorem lookup_mem {α : Type} {n : String} : ∀ {l : List (String × α)} {a : α}, l.lookup n = some a → n ∈ l.map (·.1)
  | (k, x) :: l, a, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; exact List.mem_cons.2 (.inl (by simpa using e))
    · exact .tail _ (lookup_mem h)

theorem routines_few (f : Store) (m : Memory) : (routines f m).Few := ⟨m.funs.map (·.1) ++ m.procs.map (·.1), fun n h => by
  rcases h with h | h <;> unfold routines at h <;> dsimp only at h <;> split at h
  · split at h
    · exact List.mem_append_left _ (lookup_mem ‹_›)
    · cases h
  · cases h
  · split at h
    · exact List.mem_append_right _ (lookup_mem ‹_›)
    · cases h
  · cases h⟩

/-- A list that gives what a function on finitely many names gives. -/
theorem listed {α : Type} (F : String → Option α) : ∀ l : List String, ∃ g : List (String × α), ∀ n, g.lookup n = if n ∈ l then F n else none
  | [] => ⟨[], fun _ => rfl⟩
  | k :: l => by
    obtain ⟨g, h⟩ := listed F l
    cases e : F k with
    | none => exact ⟨g, fun n => by
        rw [h]
        by_cases hn : n = k
        · subst hn; simp [e]
        · simp [hn]⟩
    | some a => exact ⟨(k, a) :: g, fun n => by
        rw [List.lookup_cons, h]
        by_cases hn : n = k
        · subst hn; simp [e]
        · simp [hn, beq_false_of_ne hn]⟩

/-- 意味: テーブルとビューの名前が、限りのある数であること。 -/
def Store.Short (s : Store) : Prop := ∃ l : List String, ∀ n, (s (.table n)).isSome = true → n ∈ l

theorem Store.short_none : Store.none.Short := ⟨[], fun _ h => by simp [Store.none] at h⟩

theorem Store.Short.over {a b : Store} : a.Short → b.Short → (a.over b).Short := fun ⟨l, h⟩ ⟨l', h'⟩ =>
  ⟨l ++ l', fun n hn => by
    unfold Store.over at hn
    cases e : a (.table n) with
    | none => rw [e] at hn; exact List.mem_append_right _ (h' n hn)
    | some _ => exact List.mem_append_left _ (h n (by rw [e]; rfl))⟩

theorem Store.Short.put {s : Store} : s.Short → ∀ (n : String) (t : Option Thing), (s.put (.table n) t).Short := fun ⟨l, h⟩ n t =>
  ⟨n :: l, fun x hx => by
    by_cases e : x = n
    · exact e ▸ .head _
    · exact .tail _ (h x (by simpa [Store.put, e] using hx))⟩

theorem written_short (C : String → Columns) (st : State) : (written C st).Short := ⟨st.map (·.1), fun n h => by
  unfold written at h
  dsimp only at h
  split at h
  · cases e : st.lookup n with
    | none => rw [e] at h; cases h
    | some _ => exact lookup_mem e
  · cases h⟩

theorem routines_short (f : Store) (m : Memory) : (routines f m).Short := ⟨[], fun _ h => by simp [routines] at h⟩

theorem Store.Short.rest {s : Store} : s.Short → s.rest.Short := fun ⟨l, h⟩ => ⟨l, fun n hn => h n (by
  unfold Store.rest at hn
  dsimp only at hn
  split at hn
  · cases hn
  · exact hn)⟩

theorem Store.Few.rest {s : Store} : s.Few → s.rest.Few := id

theorem held_some {w : Store} {n : String} (h : (w.held n).isSome = true) : (w (.table n)).isSome = true := by
  unfold Store.held at h
  split at h
  · cases e : w (.table n) with
    | none => rw [e] at h; cases h
    | some _ => rfl
  · cases h

theorem begins_some {f w : Store} (h : f.Few) (hw : w.Short) (t : Nat) : ∃ m, Begins f w t m := by
  obtain ⟨l, h⟩ := h
  obtain ⟨lt, hw⟩ := hw
  obtain ⟨T, hT⟩ := listed w.held lt
  obtain ⟨g, hg⟩ := listed (fun n => match f (.function n) with | some (some (.function d)) => some d | _ => none) l
  obtain ⟨p, hp⟩ := listed (fun n => match f (.procedure n) with | some (some (.procedure d)) => some d | _ => none) l
  refine ⟨{ tables := T, funs := g, procs := p, now := t }, rfl, fun n => ?_, rfl, rfl, rfl, rfl, rfl, fun n d => ?_, fun n d => ?_⟩
  · show T.lookup n = _
    rw [hT]
    split
    · rfl
    · next hn => exact (Option.not_isSome_iff_eq_none.1 fun h' => hn (hw n (held_some h'))).symm
  · show g.lookup n = _ ↔ _
    rw [hg]
    constructor
    · intro e
      split at e
      · split at e
        · cases e; assumption
        · cases e
      · cases e
    · intro e
      rw [ite_eq_left (h n (.inl (by rw [e]; rfl))), e]
  · show p.lookup n = _ ↔ _
    rw [hp]
    constructor
    · intro e
      split at e
      · split at e
        · cases e; assumption
        · cases e
      · cases e
    · intro e
      rw [ite_eq_left (h n (.inr (by rw [e]; rfl))), e]

/-! ## A job ends or stops -/

variable {s : Site} {k : String} {clock : Nat → Nat} {finds : Nat → Store}

theorem columned_some (h : Option (Option Thing)) : ∃ b, Columned h b := by
  match h with
  | some (some (.rows cs _)) => exact ⟨some cs, rfl⟩
  | some none | some (some (.view _)) => exact ⟨none, rfl⟩
  | none | some (some .other) | some (some (.function _)) | some (some (.procedure _)) => exact ⟨none, trivial⟩

theorem carries_some (W : World) (known) (found : Nat → Store) (m m' : Memory) (K : String → Option Columns) (c) : ∃ K', Carries W known found m m' K K' c := by
  have h : ∀ n, ∃ a, ∃ b, (if (m.tables.lookup n).isSome = true then b = K n else ∃ i, m.now ≤ i ∧ (i ≤ m'.now ∨ i = m.now) ∧ Columned (found i (.table n)) b) ∧ Code.columns W known n c b a := fun n => by
    split
    · obtain ⟨a, h⟩ := Code.columns_some W known n c (K n); exact ⟨a, _, rfl, h⟩
    · obtain ⟨b, h⟩ := columned_some (found m.now (.table n))
      obtain ⟨a, h'⟩ := Code.columns_some W known n c b
      exact ⟨a, b, ⟨_, Nat.le_refl _, .inr rfl, h⟩, h'⟩
  exact Classical.axiomOfChoice h

theorem keeps_some (m : Memory) (K : String → Option Columns) : ∃ C, Keeps m K C := ⟨fun n => (K n).getD [], fun _ n c h => by simp [h]⟩

theorem job_some (f : Store) (j : Nat) : ∀ (cs : List Act) (a : Nat) (w : Store) (K : String → Option Columns) (m : Memory), ∃ r S, Job s k clock finds f j a w K m cs r S
  | [], _, _, K, m => let ⟨_, h⟩ := keeps_some m K; ⟨_, _, .done .refl h⟩
  | .code c :: cs, a, w, K, m => by
    by_cases h : c.Forever (s.around k clock finds w) m
    · exact ⟨_, _, .endless fun d => (walk_run.2 (h d)).choose_spec⟩
    obtain ⟨n, h⟩ := Classical.not_forall.1 h
    obtain ⟨o, ho⟩ := run_some (s.around k clock finds w) n c m
    obtain ⟨l, ho'⟩ := walk_run (π := []).2 ho
    by_cases h1 : ∃ m', o = .on m'
    · obtain ⟨m', rfl⟩ := h1
      obtain ⟨K', hK⟩ := carries_some (s.around k clock finds w) (bodies m) (fun i => w.over (finds i)) m m' K c
      obtain ⟨r, S, hr⟩ := job_some f j cs (a + 1) w K' m'
      exact ⟨r, _, .next ho' hK hr⟩
    by_cases h2 : ∃ m', o = .returned m'
    · obtain ⟨m', rfl⟩ := h2
      obtain ⟨K', hK⟩ := carries_some (s.around k clock finds w) (bodies m) (fun i => w.over (finds i)) m m' K c
      obtain ⟨C, hC⟩ := keeps_some m' K'
      exact ⟨_, _, .returned ho' hK hC .refl⟩
    exact ⟨_, _, .stops ho' (fun m' => ⟨fun e => h1 ⟨m', e⟩, fun e => h2 ⟨m', e⟩⟩) fun e => h (e ▸ ho)⟩
  | .view n q :: cs, a, w, K, m => by
    by_cases h : m.saved = none
    · obtain ⟨r, S, hr⟩ := job_some f j cs (a + 1) _ _ _
      exact ⟨r, S, .view (q := q) (n := n) h .refl hr⟩
    · exact ⟨_, _, .open (Option.isSome_iff_ne_none.2 h) nofun⟩
  | .drop v n :: cs, a, w, K, m => by
    by_cases h : m.saved = none
    · obtain ⟨C, -⟩ := keeps_some m K
      by_cases hv : if v then ¬ (((written C m.tables).over w).over (finds m.now)).isTable n else ¬ (((written C m.tables).over w).over (finds m.now)).isView n
      · obtain ⟨r, S, hr⟩ := job_some f j cs (a + 1) _ _ _
        exact ⟨r, S, .drop (C := C) h .refl hv hr⟩
      · refine ⟨_, _, .other (C := C) (Nat.le_refl m.now) ?_ ?_⟩
        · cases v
          · obtain ⟨_, e⟩ := Classical.not_not.1 hv; rw [e]; nofun
          · obtain ⟨_, _, e⟩ := Classical.not_not.1 hv; rw [e]; nofun
        · cases v
          · obtain ⟨_, e⟩ := Classical.not_not.1 hv; rintro ⟨_, _, e'⟩; rw [e] at e'; cases e'
          · obtain ⟨_, _, e⟩ := Classical.not_not.1 hv; rintro ⟨_, e'⟩; rw [e] at e'; cases e'
    · exact ⟨_, _, .open (Option.isSome_iff_ne_none.2 h) nofun⟩

theorem Job.few {f w : Store} {j a K m cs l i S} (hw : w.Few) (h : Job s k clock finds f j a w K m cs (some (l, i)) S) : l.Few := by
  generalize e : some (l, i) = r at h
  induction h with
  | done | returned => cases e; exact (written_few _ _).over ((routines_few _ _).over hw)
  | next _ _ _ ih => exact ih hw e
  | stops | endless | clash | kind | other | «open» => cases e
  | view _ _ _ ih | drop _ _ _ _ ih => exact ih (hw.put _ _) e

theorem Job.short {f w : Store} {j a K m cs l i S} (hw : w.Short) (h : Job s k clock finds f j a w K m cs (some (l, i)) S) : l.Short := by
  generalize e : some (l, i) = r at h
  induction h with
  | done | returned => cases e; exact (written_short _ _).over ((routines_short _ _).over hw)
  | next _ _ _ ih => exact ih hw e
  | stops | endless | clash | kind | other | «open» => cases e
  | view _ _ _ ih | drop _ _ _ _ ih => exact ih (hw.put _ _) e

/-- Whatever stands in the warehouse, a tool that looks at it sees something that fits. -/
theorem sight_some (s : Store) : ∃ x : Sight, x.Fits s := by
  refine ⟨⟨fun n => match s (.table n) with | some (some (.rows ..)) => .table | some (some (.view _)) => .view | some (some .other) => .other | _ => .absent,
    fun n => match s (.table n) with | some (some (.rows cs _)) => cs | _ => [], fun _ => ""⟩, fun n => ?_⟩
  cases e : s (.table n) with
  | none => trivial
  | some t => cases t with
    | none => simp [e]
    | some t => cases t <;> simp [e]

theorem jobs_some (hf : ∀ i, (finds i).Few) : ∀ (p : Sending) (n : Nat) (w : Store) (t : Nat), w.Few → w.Short → ∃ r S, Jobs s k clock finds n w t p r S
  | .done, _, _, _, _, _ => ⟨_, _, .nil⟩
  | .stop, _, _, _, _, _ => ⟨_, _, .stop⟩
  | .look next, n, w, t, hw, hw' => by
    obtain ⟨x, hx⟩ := sight_some (w.over (finds t))
    obtain ⟨r, S, h⟩ := jobs_some hf (next x) n w t hw hw'
    exact ⟨r, S, .look (Nat.le_refl t) hx h⟩
  | .job ls next, n, w, t, hw, hw' => by
    cases e : actsOf ls with
    | none => exact ⟨_, .none, .mute e nofun⟩
    | some as =>
      obtain ⟨m, hm⟩ := begins_some (hw.over (hf t)) hw' t
      obtain ⟨r, S, hr⟩ := job_some (s := s) (k := k) (clock := clock) (finds := finds) (w.over (finds t)) n as 0 w.rest w.columns m
      cases r with
      | none => exact ⟨_, _, .stops e hm hr⟩
      | some x =>
        obtain ⟨r, S', h⟩ := jobs_some hf next (n + 1) x.1 x.2 (hr.few hw.rest) (hr.short hw'.rest)
        exact ⟨r, _, .cons e hm hr h⟩
  | .delete m next, n, w, t, hw, hw' => by
    obtain ⟨r, S, h⟩ := jobs_some hf next n _ t (hw.put _ _) (hw'.put _ _)
    exact ⟨r, S, .deleted (Nat.le_refl t) h⟩

theorem Jobs.few {w : Store} {j t p l i S} (hw : w.Few) (h : Jobs s k clock finds j w t p (some (l, i)) S) : l.Few := by
  generalize e : some (l, i) = r at h
  induction h with
  | nil => cases e; exact hw
  | look _ _ _ ih => exact ih hw e
  | cons _ _ h _ ih => exact ih (h.few hw.rest) e
  | deleted _ _ ih => exact ih (hw.put _ _) e
  | stop | stops | mute | refused => cases e

theorem did_some (s : Site) (look : Look) (n : Node) (c : Course) (hf : ∀ i, (c.finds i).Few) : ∃ o S, n.Did s look { c with stood := S } o :=
  jobs_some hf _ _ _ _ Store.few_none Store.short_none

/-- What a node sends has a course, whatever the tool sees. -/
theorem Sending.path_some : ∀ p : Sending, ∃ js, p.Path js
  | .done => ⟨_, .done⟩
  | .stop => ⟨_, .stop⟩
  | .look next => let ⟨_, h⟩ := path_some (next ⟨fun _ => .absent, fun _ => [], fun _ => ""⟩); ⟨_, .look h⟩
  | .job _ next => let ⟨_, h⟩ := path_some next; ⟨_, .job h⟩
  | .delete _ next => let ⟨_, h⟩ := path_some next; ⟨_, .delete h⟩

/-! ## The nodes one after another -/

/-- 意味: 記録 `r` の中で、並び `order` のノードが、この順に、1 つずつ実行されていること。 -/
def Record.Orderly (r : Record) (order : List Node) : Prop :=
  order.Pairwise fun a b => ∀ c, r b.name = some c → ∃ c' e l, r a.name = some c' ∧ c'.fate = .ended e l ∧ e ≤ c.begins

/-- 意味: ノード `past` を実行し終えた、時刻 `t` の記録 `r`。`w` は、そのときの倉庫。 -/
structure Reached (s : Site) (look : Look) (ns past : List Node) (r : Record) (t : Nat) (w : Store) : Prop where
  ran : ∀ n ∈ past, ∃ c e l, r n.name = some c ∧ c.fate = .ended e l ∧ e ≤ t
  only : ∀ k c, r k = some c → ∃ n ∈ past, n.name = k
  each : ∀ n ∈ past, ∀ c, r n.name = some c → c.Of s look ns r n ∧ (∀ i, c.clock i ≤ t)
  last : ∀ x, r.Last s.start t x (w x)
  few : w.Few
  orderly : r.Orderly past

/-- 意味: 記録 `r` に、ノード `k` の記録 `c` を加えたもの。 -/
def Record.with (r : Record) (k : String) (c : Course) : Record := fun j => if j = k then some c else r j

theorem Record.with_self (r : Record) (k : String) (c : Course) : r.with k c k = some c := ite_eq_left rfl
theorem Record.with_other {r : Record} {k j : String} {c : Course} (h : j ≠ k) : r.with k c j = r j := ite_eq_right h

theorem last_same {r r' : Record} {start : Store} {u : Nat} (h : ∀ x m e t, r'.Left u x m e t ↔ r.Left u x m e t) {x h0} : r'.Last start u x h0 ↔ r.Last start u x h0 := by
  unfold Record.Last
  simp only [h]

/-- The record with one more node that ends behind `u` shows the same at `u`. -/
theorem left_later {r : Record} {k : String} {c : Course} {u : Nat} (hk : r k = none) (hc : ∀ e l, c.fate = .ended e l → u < e) (x m e t) :
    (r.with k c).Left u x m e t ↔ r.Left u x m e t := by
  unfold Record.Left
  by_cases hm : m = k
  · subst hm
    simp only [Record.with_self, hk]
    constructor
    · rintro ⟨c', l, e', h1, h2, -⟩; cases e'; exact absurd (hc _ _ h1) (by omega)
    · rintro ⟨_, _, h, -⟩; cases h
  · simp only [Record.with_other hm]

theorem ne_of_some {r : Record} {k m : String} {c : Course} (hk : r k = none) (h : r m = some c) : m ≠ k := fun e => by rw [e, hk] at h; cases h

theorem shown_later {s : Site} {look : Look} {ns : List Node} {r : Record} {k : String} {c : Course} {u : Nat} (hk : r k = none) (hc : ∀ e l, c.fate = .ended e l → u < e) {j x h}
    (hs : r.Shown s look ns j u x h) : (r.with k c).Shown s look ns j u x h := by
  rcases hs with hs | ⟨n, hn, h1, c', h2, h3⟩
  · obtain ⟨h0, h1, h2⟩ := hs; exact .inl ⟨h0, (last_same (left_later hk hc)).2 h1, h2⟩
  · exact .inr ⟨n, hn, h1, c', by rwa [Record.with_other (ne_of_some hk h2)], h3⟩

theorem of_later {s : Site} {look : Look} {ns : List Node} {r : Record} {k : String} {c c' : Course} {n : Node} {t : Nat} (hk : r k = none) (hc : ∀ e l, c.fate = .ended e l → t < e)
    (ht : ∀ i, c'.clock i ≤ t) (h : c'.Of s look ns r n) : c'.Of s look ns (r.with k c) n where
  ready m hm := by
    obtain ⟨c1, e, l, h1, h2⟩ := h.ready m hm
    exact ⟨c1, e, l, by rwa [Record.with_other (ne_of_some hk h1)], h2⟩
  from_ := h.from_
  forward := h.forward
  sees i x := shown_later hk (fun e l h' => Nat.lt_of_le_of_lt (ht i) (hc e l h')) (h.sees i x)
  did := h.did

/-- One more node: it ends, or the run ends here. -/
theorem Reached.step {s : Site} {look : Look} {ns past : List Node} {r : Record} {t : Nat} {w : Store} (h : Reached s look ns past r t w) {n : Node} (hn : n ∈ ns) (hsub : ∀ m ∈ past, m ∈ ns)
    (hu : ∀ a ∈ ns, ∀ b ∈ ns, a.name = b.name → a = b) (hnew : ∀ m ∈ past, m.name ≠ n.name) (hafter : ∀ m ∈ n.after, ∃ x ∈ past, x.name = m) :
    (∃ r' t' w', Reached s look ns (past ++ [n]) r' t' w') ∨ ∃ r', IsRun s look ns r' ∧ r'.Orderly (past ++ [n]) ∧ ∀ k, (r' k).isSome = true → k ∈ (past ++ [n]).map (·.name) := by
  have hk : r n.name = none := by
    cases e : r n.name with
    | none => rfl
    | some c => obtain ⟨m, hm, e'⟩ := h.only _ _ e; exact absurd e' (hnew m hm)
  -- the record of the new node, whatever its end
  have of (c : Course) (hb : c.begins = t) (hcl : c.clock = fun _ => t) (hf : c.finds = fun _ => w) (he : ∀ e l, c.fate = .ended e l → t < e)
      (hd : match c.fate with | .ended e l => ∃ i, n.Did s look c (some (l, i)) ∧ c.clock i < e | .stopped => n.Did s look c none | .underway => True) :
      c.Of s look ns (r.with n.name c) n := by
    refine ⟨fun m hm => ?_, by rw [hb, hcl]; exact Nat.le_refl _, fun i j _ => by rw [hcl]; exact Nat.le_refl _, fun i x => ?_, hd⟩
    · obtain ⟨x, hx, rfl⟩ := hafter m hm
      obtain ⟨c', e, l, h1, h2, h3⟩ := h.ran x hx
      exact ⟨c', e, l, by rwa [Record.with_other (hnew x hx)], h2, hb ▸ h3⟩
    · rw [hcl, hf]
      exact .inl ⟨_, (last_same (left_later hk he)).2 (h.last x), .inl rfl⟩
  have each (c : Course) (hc : ∀ i, c.clock i ≤ t) (he : ∀ e l, c.fate = .ended e l → t < e) (ho : c.Of s look ns (r.with n.name c) n) :
      ∀ m ∈ past ++ [n], ∀ c', r.with n.name c m.name = some c' → c'.Of s look ns (r.with n.name c) m ∧ ∀ i, c'.clock i ≤ t := by
    intro m hm c' hc'
    rcases List.mem_append.1 hm with hm | hm
    · rw [Record.with_other (hnew m hm)] at hc'
      obtain ⟨h1, h2⟩ := h.each m hm c' hc'
      exact ⟨of_later hk he h2 h1, h2⟩
    · obtain rfl := List.mem_singleton.1 hm
      rw [Record.with_self] at hc'; cases hc'
      exact ⟨ho, hc⟩
  have order (c : Course) (hb : c.begins = t) : (r.with n.name c).Orderly (past ++ [n]) := by
    refine List.pairwise_append.2 ⟨h.orderly.imp_of_mem fun {a b} ha hb' hab c' hc' => ?_, List.pairwise_singleton _ _, fun a ha b hb' c' hc' => ?_⟩
    · rw [Record.with_other (hnew b hb')] at hc'
      obtain ⟨c1, e, l, h1, h2⟩ := hab c' hc'
      exact ⟨c1, e, l, by rwa [Record.with_other (hnew a ha)], h2⟩
    · obtain rfl := List.mem_singleton.1 hb'
      rw [Record.with_self] at hc'; cases hc'
      obtain ⟨c1, e, l, h1, h2, h3⟩ := h.ran a ha
      exact ⟨c1, e, l, by rwa [Record.with_other (hnew a ha)], h2, hb ▸ h3⟩
  have only (c : Course) : ∀ k c', r.with n.name c k = some c' → ∃ m ∈ past ++ [n], m.name = k := by
    intro k c' hc'
    by_cases e : k = n.name
    · exact ⟨n, List.mem_append_right _ (.head _), e.symm⟩
    · rw [Record.with_other e] at hc'
      obtain ⟨m, hm, e⟩ := h.only _ _ hc'
      exact ⟨m, List.mem_append_left _ hm, e⟩
  have sub : ∀ m ∈ past ++ [n], m ∈ ns := fun m hm => (List.mem_append.1 hm).elim (hsub m) fun hm => List.mem_singleton.1 hm ▸ hn
  obtain ⟨o, S, ho⟩ := did_some s look n ⟨t, fun _ => t, fun _ => w, .none, .stopped⟩ fun _ => h.few
  cases o with
  | none =>
    let c : Course := ⟨t, fun _ => t, fun _ => w, S, .stopped⟩
    have hof := of c rfl rfl rfl nofun ho
    refine .inr ⟨r.with n.name c, ⟨fun k c' hc => ?_, fun m hm c' hc => ?_, fun hs => absurd ⟨c, Record.with_self .., rfl⟩ (hs n hn)⟩, order c rfl, fun k hk' => ?_⟩
    · obtain ⟨m, hm, e⟩ := only c k c' hc
      exact ⟨m, sub m hm, e⟩
    · obtain ⟨m', hm', e⟩ := only c _ c' hc
      cases hu _ (sub _ hm') _ hm e
      exact (each c (fun _ => Nat.le_refl _) nofun hof _ hm' c' hc).1
    · obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 hk'
      obtain ⟨m, hm, e⟩ := only c k c' hc
      exact List.mem_map.2 ⟨m, hm, e⟩
  | some x =>
    obtain ⟨l, i⟩ := x
    let c : Course := ⟨t, fun _ => t, fun _ => w, S, .ended (t + 1) l⟩
    have he : ∀ e l', c.fate = .ended e l' → t < e := fun e l' h => by cases h; exact Nat.lt_succ_self t
    have hd : n.Did s look c (some (l, i)) := ho
    have hof := of c rfl rfl rfl he ⟨i, hd, Nat.lt_succ_self t⟩
    have few : l.Few := Jobs.few Store.few_none hd
    have mine : ∀ x m e v, (r.with n.name c).Left (t + 1) x m e v ↔ (m = n.name ∧ e = t + 1 ∧ l x = some v) ∨ r.Left (t + 1) x m e v := by
      intro x m e v
      unfold Record.Left
      by_cases hm : m = n.name
      · subst hm
        simp only [Record.with_self, hk]
        constructor
        · rintro ⟨_, _, e1, e2, -, e3⟩; cases e1; cases e2; exact .inl ⟨trivial, rfl, e3⟩
        · rintro (⟨-, rfl, e3⟩ | ⟨_, _, h, -⟩)
          · exact ⟨c, l, by simp, rfl, Nat.le_refl _, e3⟩
          · cases h
      · simp only [Record.with_other hm, hm, false_and, false_or]
    have past_ends : ∀ x m e v, r.Left (t + 1) x m e v → e ≤ t := by
      rintro x m e v ⟨c', l', h1, h2, -⟩
      obtain ⟨m', hm', rfl⟩ := h.only _ _ h1
      obtain ⟨c1, e1, l1, e2, e3, e4⟩ := h.ran m' hm'
      rw [h1] at e2; cases e2; rw [h2] at e3; cases e3
      exact e4
    refine .inl ⟨r.with n.name c, t + 1, l.over w, fun m hm => ?_, only c, fun m hm c' hc => ?_, fun x => ?_, few.over h.few, order c rfl⟩
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨c', e, l', h1, h2, h3⟩ := h.ran m hm
        exact ⟨c', e, l', by rwa [Record.with_other (hnew m hm)], h2, Nat.le_succ_of_le h3⟩
      · obtain rfl := List.mem_singleton.1 hm
        exact ⟨c, t + 1, l, Record.with_self .., rfl, Nat.le_refl _⟩
    · obtain ⟨h1, h2⟩ := each c (fun _ => Nat.le_refl _) he hof m hm c' hc
      exact ⟨h1, fun i => Nat.le_succ_of_le (h2 i)⟩
    · cases hx : l x with
      | some v =>
        refine .inl ⟨n.name, t + 1, v, (mine ..).2 (.inl ⟨rfl, rfl, hx⟩), fun m' e' t' h' => ?_, by simp [Store.over, hx]⟩
        rcases (mine ..).1 h' with ⟨-, rfl, -⟩ | h'
        · exact Nat.le_refl _
        · exact Nat.le_succ_of_le (past_ends _ _ _ _ h')
      | none =>
        have same : ∀ m e v, (r.with n.name c).Left (t + 1) x m e v ↔ r.Left t x m e v := by
          intro m e v
          rw [mine, hx]
          constructor
          · rintro (⟨-, -, h'⟩ | h')
            · cases h'
            · have := past_ends _ _ _ _ h'
              obtain ⟨c', l', h1, h2, -, h4⟩ := h'
              exact ⟨c', l', h1, h2, this, h4⟩
          · rintro ⟨c', l', h1, h2, h3, h4⟩
            exact .inr ⟨c', l', h1, h2, Nat.le_succ_of_le h3, h4⟩
        have : (l.over w) x = w x := by simp [Store.over, hx]
        rw [this]
        unfold Record.Last
        simp only [same]
        exact h.last x

theorem eq_of_name : ∀ {l : List Node}, (l.map (·.name)).Nodup → ∀ a ∈ l, ∀ b ∈ l, a.name = b.name → a = b
  | [], _, _, h, _, _, _ => nomatch h
  | x :: l, h, a, ha, b, hb, e => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', e.symm⟩) h1
    · exact absurd (List.mem_map (l := l).2 ⟨a, ha', e⟩) h1
    · exact eq_of_name h2 a ha' b hb' e

/-- **Every order that respects the dependencies has a run.**

題名: 宣言された依存の順を守るどの順に実行しても、実行の記録がある

述べていないこと: どのノードも普通に終わること。記録は、普通に終わらなかったノードのところで終わる。

変数:
* `s` — 実行の周り
* `look` — ツールが見たもの
* `ns` — ツールが実行するノード
* `order` — ノードを実行する順。例: 名前の順に並べ、依存する先を前に出したもの
* `past` — 前に並ぶノード -/
theorem run_of_order {s : Site} {look : Look} {ns order : List Node} (hp : order.Perm ns) (hu : (ns.map (·.name)).Nodup) (hs : s.start.Few)
    (hafter : ∀ past n rest, order = past ++ n :: rest → ∀ m ∈ n.after, ∃ x ∈ past, x.name = m) : ∃ r, IsRun s look ns r ∧ r.Orderly order := by
  have uniq : ∀ a ∈ ns, ∀ b ∈ ns, a.name = b.name → a = b := eq_of_name hu
  have hu' : (order.map (·.name)).Nodup := ((hp.map _).nodup_iff).2 hu
  have go : ∀ (rest past : List Node), order = past ++ rest → (∃ r t w, Reached s look ns past r t w) → ∃ r, IsRun s look ns r ∧ r.Orderly order := by
    intro rest
    induction rest with
    | nil =>
      rintro past e ⟨r, t, w, h⟩
      rw [List.append_nil] at e; subst e
      refine ⟨r, ⟨fun k c hc => ?_, fun n hn c hc => (h.each n (hp.mem_iff.2 hn) c hc).1, fun _ n hn => ?_⟩, h.orderly⟩
      · obtain ⟨n, hn, e⟩ := h.only k c hc; exact ⟨n, hp.mem_iff.1 hn, e⟩
      · obtain ⟨c, e, l, h1, h2, -⟩ := h.ran n (hp.mem_iff.2 hn); exact ⟨c, e, l, h1, h2⟩
    | cons n rest ih =>
      rintro past e ⟨r, t, w, h⟩
      have sub : ∀ m ∈ past ++ n :: rest, m ∈ ns := fun m hm => hp.mem_iff.1 (e ▸ hm)
      have hnew : ∀ m ∈ past, m.name ≠ n.name := by
        rw [e, List.map_append, List.nodup_append] at hu'
        exact fun m hm e' => hu'.2.2 _ (List.mem_map_of_mem hm) _ (List.mem_map_of_mem (.head _)) e'
      rcases h.step (sub n (List.mem_append_right _ (.head _))) (fun m hm => sub m (List.mem_append_left _ hm)) uniq hnew (hafter past n rest e) with h' | ⟨r', h1, h2, h3⟩
      · exact ih (past ++ [n]) (by rw [e, List.append_assoc]; rfl) h'
      · refine ⟨r', h1, ?_⟩
        have e' : order = (past ++ [n]) ++ rest := by rw [e, List.append_assoc]; rfl
        rw [e']
        have hu'' := hu'
        rw [e', List.map_append, List.nodup_append] at hu''
        have later : ∀ b ∈ rest, r' b.name = none := fun b hb => by
          cases hc : r' b.name with
          | none => rfl
          | some c => exact absurd rfl (hu''.2.2 _ (h3 _ (by rw [hc]; rfl)) _ (List.mem_map_of_mem hb))
        refine List.pairwise_append.2 ⟨h2, List.pairwise_iff_forall_sublist.2 fun {a b} hab c hc => ?_, fun a _ b hb c hc => ?_⟩ 
        · rw [later b (hab.subset (.tail _ (.head _)))] at hc; cases hc
        · rw [later b hb] at hc; cases hc
  refine go order [] rfl ⟨fun _ => none, 0, s.start, nofun, nofun, nofun, fun x => .inr ⟨?_, rfl⟩, hs, .nil⟩
  rintro m e t ⟨_, _, h, -⟩; cases h

end Flowtract.Whole

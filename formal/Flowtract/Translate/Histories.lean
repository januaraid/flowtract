import Flowtract.Translate.Faithful

/-!
# Flowtract.Translate.Histories — what the new names of the readings stand for

`Readers.ok` checks the names of the readings and says nothing of what gets one. Here it is shown of the names the conversion delivers: a new name
belongs to an input or to a view, and in the pipeline of the goals it is an input or the copy of a view. So no reading can be taken for a declared table
that no statement reads (`Verify.history_database`).
-/

namespace Flowtract.Translate
open Flowtract.GoogleSql (Tree.Stages Tree.Stage Tree.Node Tree.Stmt Tree.Reader Tree.Readers Tree.statementOf)

theorem viewReach_query {es : Tree.Stages} : ∀ v ∈ viewReach es, ∃ st s, (v.1, st) ∈ es ∧ st.query? = some s := by
  suffices ∀ (es : Tree.Stages) (vs : List (String × List String)) (P : String → Prop), (∀ v ∈ vs, P v.1) → (∀ e ∈ es, ∀ s, e.2.query? = some s → P e.1) →
      ∀ v ∈ es.foldl (fun vs e => match e.2.query? with | some s => (e.1, reachOf vs s) :: vs | none => vs) vs, P v.1 from
    this es [] (fun n => ∃ st s, (n, st) ∈ es ∧ st.query? = some s) nofun fun e he s hs => ⟨e.2, s, he, hs⟩
  intro es
  induction es with
  | nil => exact fun vs P h _ => h
  | cons e es ih =>
    intro vs P h1 h2
    refine ih _ P ?_ fun e' he' => h2 e' (.tail _ he')
    intro v hv
    dsimp only at hv
    split at hv
    · rename_i s hq
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h2 e (.head _) s hq
      · exact h1 v hv
    · exact h1 v hv

/-- What gets a new name is an input whose content may differ from statement to statement, or a view. -/
theorem namedReaders_added {steady inputs : List String} {es : Tree.Stages} {target : String} {long : Bool} :
    ∀ a ∈ (namedReaders steady inputs es target long).added, varies steady inputs a.1 = true ∨ ∃ st s, (a.1, st) ∈ es ∧ st.query? = some s := by
  intro a ha
  obtain ⟨r, hr, ha⟩ := List.mem_flatMap.1 ha
  unfold namedReaders at hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
  dsimp only at ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 ha
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨u, hu, e⟩ := List.mem_filterMap.1 (List.mem_filter.1 ht).1
    split at e
    · cases e
    · cases e; exact .inl (List.mem_filter.1 hu).2
  · obtain ⟨v, hv, e⟩ := List.mem_filterMap.1 ha
    obtain ⟨w, hw, e'⟩ := List.mem_filterMap.1 (List.mem_filter.1 hv).1
    have h1 : v.1 = w.1 := by
      split at e'
      · cases e'; rfl
      · cases e'
    have h2 : a.1 = v.1 := by
      split at e
      · cases e; rfl
      · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
    rw [h2, h1]
    exact .inr (viewReach_query w hw)

/-- A new name begins with the name it stands for. -/
theorem namedReaders_longer {steady inputs : List String} {es : Tree.Stages} {target : String} {long : Bool} :
    ∀ a ∈ (namedReaders steady inputs es target long).added, ∃ s, a.2 = a.1 ++ s := by
  intro a ha
  obtain ⟨r, hr, ha⟩ := List.mem_flatMap.1 ha
  unfold namedReaders at hr
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
  dsimp only at ha
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨t, -, e⟩ := List.mem_filterMap.1 ha
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨"@" ++ l, String.append_assoc⟩
  · obtain ⟨v, -, e⟩ := List.mem_filterMap.1 ha
    split at e
    · cases e; exact ⟨"@" ++ (Tree.statementOf x.node.name ++ ("#" ++ toString x.branch)), by simp only [String.append_assoc]⟩
    · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨"@" ++ l, String.append_assoc⟩

theorem Delivered.added_longer (d : Delivered) : ∀ a ∈ d.readers.added, ∃ s, a.2 = a.1 ++ s := by
  unfold Delivered.readers
  cases h : readers? d.steady (d.inputs.map (·.table)) d.trees d.target with
  | none => exact nofun
  | some rs =>
    unfold readers? at h
    dsimp only at h
    split at h
    · cases h; exact namedReaders_longer
    · split at h
      · cases h; exact namedReaders_longer
      · cases h

theorem readers?_added {steady inputs : List String} {es : Tree.Stages} {target : String} {rs : Tree.Readers} (h : readers? steady inputs es target = some rs) :
    ∀ a ∈ rs.added, a.1 ∈ inputs ∨ ∃ st s, (a.1, st) ∈ es ∧ st.query? = some s := by
  have key : ∀ long, rs = namedReaders steady inputs (es.withReader target) target long → ∀ a ∈ rs.added, a.1 ∈ inputs ∨ ∃ st s, (a.1, st) ∈ es ∧ st.query? = some s := by
    rintro long rfl a ha
    refine (namedReaders_added a ha).imp (fun h => ?_) fun ⟨st, s, h1, h2⟩ => ⟨st, s, ?_, h2⟩
    · simp only [varies, Bool.and_eq_true, List.contains_iff_mem] at h; exact h.1.2
    · unfold GoogleSql.Tree.Stages.withReader at h1
      split at h1
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact h1
        · rw [(List.mem_singleton.1 h1 |> Prod.mk.inj).2] at h2; cases h2
      · exact h1
  unfold readers? at h
  dsimp only at h
  split at h
  · cases h; exact key _ rfl
  · split at h
    · cases h; exact key _ rfl
    · cases h

theorem Delivered.added_kind (d : Delivered) : ∀ a ∈ d.readers.added, a.1 ∈ d.inputs.map (·.table) ∨ ∃ st s, (a.1, st) ∈ d.trees ∧ st.query? = some s := by
  unfold Delivered.readers
  cases h : readers? d.steady (d.inputs.map (·.table)) d.trees d.target with
  | none => exact nofun
  | some rs => exact readers?_added h

/-- The copy of a view that a statement reads under a new name is a view of the rewritten pipeline. -/
theorem copy_there {rs : Tree.Readers} {es : Tree.Stages} {target m x : String} {st : Tree.Stage} {s : Tree.Stmt} (hm : (m, st) ∈ es) (hs : st.query? = some s)
    {r : Tree.Reader} (hr : r ∈ rs) (hl : r.names.lookup m = some x) : ∃ st', (x, st') ∈ es.splitFor rs target ∧ st'.isView = true := by
  have hc : ∃ s', (x, s') ∈ rs.copies m s := by
    unfold GoogleSql.Tree.Readers.copies
    cases hf : rs.find? (·.names.lookup m == some x) with
    | none => exact absurd (List.find?_eq_none.1 hf r hr) (by simp [hl])
    | some r' => exact ⟨_, List.mem_filterMap.2 ⟨x, List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨r, hr, hl⟩), by rw [hf]; rfl⟩⟩
  obtain ⟨s', hc⟩ := hc
  have h1 : (x, GoogleSql.Tree.Stage.single true s') ∈ st.split rs m := by
    cases st with
    | single v q => cases v with
      | true => cases hs; exact .tail _ (List.mem_map.2 ⟨_, hc, rfl⟩)
      | false => cases hs
    | cached q => cases hs; exact .tail _ (.tail _ (List.mem_map.2 ⟨_, hc, rfl⟩))
    | script => cases hs
    | update => cases hs
  unfold GoogleSql.Tree.Stages.splitFor GoogleSql.Tree.Stage.splitFor
  by_cases e : m = target
  · exact ⟨_, List.mem_flatMap.2 ⟨_, hm, by simp only [e, ↓reduceIte]; exact List.mem_map.2 ⟨_, e ▸ h1, rfl⟩⟩, rfl⟩
  · exact ⟨_, List.mem_flatMap.2 ⟨_, hm, by simp only [e, ↓reduceIte]; exact h1⟩, rfl⟩

/-- 題名: 文が新しい名前で読むものは、証明目標の入力か、証明目標のパイプラインのビューである -/
theorem Delivered.Separate.reading_kind {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) {p : String → GoogleSql.Core.Branch} {k m : String} (h : d.Reads p k m) :
    d.read.nameIn d.readers p k m = m ∨ d.read.nameIn d.readers p k m ∈ d.goal.inputs.map (·.table) ∨ d.read.nameIn d.readers p k m ∈ d.goal.stages.names := by
  obtain ⟨hk, hm⟩ := h
  obtain ⟨r, hr, h1, -⟩ := hs.good.runs p hk
  rw [show d.read.nameIn d.readers p k = _ from GoogleSql.Tree.Readers.nameIn_of h1]
  cases hl : r.names.lookup m with
  | none => exact .inl (by simp [GoogleSql.Tree.Reader.name, hl])
  | some x =>
    have hx : r.name m = x := by simp [GoogleSql.Tree.Reader.name, hl]
    have ha : (m, x) ∈ d.readers.added := GoogleSql.Tree.Readers.added_of hr (GoogleSql.Tree.Readers.lookup_mem hl)
    rw [hx]
    refine .inr ?_
    rcases hs.goal with ⟨e, -⟩ | ⟨⟨L, hL, hn⟩, ht, hi, -⟩
    · rw [e] at ha; cases ha
    · rcases d.added_kind _ ha with hm | ⟨st, s, hm, hq⟩
      · refine .inl ?_
        obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
        rw [hi]
        exact List.mem_map.2 ⟨{ t with table := x }, List.mem_flatMap.2 ⟨t, ht, .tail _ (List.mem_map.2 ⟨x, List.mem_eraseDups.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨ha, by simp [e]⟩, rfl⟩), rfl⟩)⟩, rfl⟩
      · refine .inr ?_
        obtain ⟨st', h2, h3⟩ := copy_there (target := d.target) hm hq hr hl
        obtain ⟨-, -, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hL
        have h4 : (x, st'.isUpdate, true) ∈ L.map fun x => (x.name, x.hasState, x.stage.isView) := by
          rw [GoogleSql.Tree.stagesConv_shape hsc]; exact List.mem_map.2 ⟨_, h2, by rw [h3]⟩
        obtain ⟨c, hc, e⟩ := List.mem_map.1 h4
        simp only [Prod.mk.injEq] at e
        obtain ⟨e0, -, hv0⟩ := e
        have h5 : (c.name, c.cols, c.stage) ∈ d.goal.nodes.map fun n => (n.name, n.columns, n.stage) := by rw [hn]; exact List.mem_map.2 ⟨c, hc, rfl⟩
        obtain ⟨n, hn, e'⟩ := List.mem_map.1 h5
        simp only [Prod.mk.injEq] at e'
        obtain ⟨e1, -, e2⟩ := e'
        refine List.mem_flatMap.2 ⟨(n.name, n.stage), List.mem_map.2 ⟨n, hn, rfl⟩, ?_⟩
        have hv : n.stage.isView = true := by rw [e2]; exact hv0
        dsimp only
        rw [e1, e0]
        cases hst : n.stage <;> rw [hst] at hv <;> simp_all [GoogleSql.Core.Stage.names, GoogleSql.Core.Stage.isView]

/-- 題名: 新しい名前で読まれるのは、入力か、パイプラインのノードだけである -/
theorem Delivered.Separate.reading_from {d : Delivered} {cs : List ContractDecl} (hs : d.Separate cs) {p : String → GoogleSql.Core.Branch} {k m : String} (h : d.Reads p k m) :
    d.read.nameIn d.readers p k m = m ∨ m ∈ d.inputs.map (·.table) ∨ m ∈ d.trees.map (·.1) := by
  obtain ⟨hk, -⟩ := h
  obtain ⟨r, hr, h1, -⟩ := hs.good.runs p hk
  rw [show d.read.nameIn d.readers p k = _ from GoogleSql.Tree.Readers.nameIn_of h1]
  cases hl : r.names.lookup m with
  | none => exact .inl (by simp [GoogleSql.Tree.Reader.name, hl])
  | some x =>
    exact .inr ((d.added_kind _ (GoogleSql.Tree.Readers.added_of hr (GoogleSql.Tree.Readers.lookup_mem hl))).imp id fun ⟨_, _, h1, _⟩ => List.mem_map.2 ⟨_, h1, rfl⟩)

end Flowtract.Translate

import Flowtract.Whole.OneRun

/-!
# Flowtract.Whole.OneVerified — an established verification of one node, and a run of it

`one_run` says that a run of one node is one of the results the goals speak about; `verified_run` says what an established verification proves of these results, in surroundings that satisfy the premises (`Setting`). Here the two are joined: `setting_of` builds
the surroundings from what the printed premises say of the run (`Setup.Means`), and `one_verified` draws the conclusion about the run itself.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Err Table RunWorld)
open GoogleSql.Tree (Stmt Tables)
open Translate (Delivered StepInput contractsOf step FullTables)
open Verify (Case Input Project FactsHold PrintedPremise printedPremises Setting outcome)

variable {U : Type} {sha : ByteArray → String} {si : StepInput} {format : Cli.Format} {toFile : Bool}

/-! ## One node with one statement has one name for each reading -/

private theorem eraseDups_short {α : Type} [BEq α] {l : List α} (h : l.length ≤ 1) : l.eraseDups.length ≤ 1 := by
  match l, h with
  | [], _ => simp
  | [_], _ => simp [List.eraseDups_cons]

private theorem single_one {around : Translate.ReadContext} {T target t : String} {q : Stmt} :
    Translate.single (Translate.nodeReads around [(T, .single false q)] target (Translate.allReadings [(T, .single false q)]) t) = true := by
  unfold Translate.single
  split
  · rfl
  · rename_i r h
    have hr := (List.mem_filter.1 (h ▸ List.mem_singleton.2 rfl)).1
    obtain ⟨e, he, h1⟩ := List.mem_filterMap.1 hr
    cases List.mem_singleton.1 he
    dsimp only at h1
    obtain ⟨-, h1⟩ := Option.ite_none_right_eq_some.1 h1
    cases Option.some.inj h1
    simp only [Translate.NodeReads.once, GoogleSql.Tree.Stage.branches, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
    refine eraseDups_short ?_
    rw [List.length_map]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    simp [Translate.allReadings, GoogleSql.Tree.Stage.branches]
  · rename_i h1 h2
    have h3 : ∀ l : List Translate.NodeReads, l.length ≤ 1 → (∀ r, l = [r] → False) → (l = [] → False) → False
      | [], _, _, h => h rfl
      | [r], _, h, _ => h r rfl
    refine (h3 _ (Nat.le_trans (List.length_filter_le _ _) ?_) h2 h1).elim
    exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_refl 1)

theorem namedReaders_one {steady inputs : List String} {T target : String} {q : Stmt} {long : Bool} :
    (Translate.namedReaders steady inputs [(T, .single false q)] target long).added = [] := by
  unfold Translate.namedReaders GoogleSql.Tree.Readers.added
  simp [single_one]

theorem readers_one {d : Delivered} {T : String} {q : Stmt} (h : d.trees = [(T, .single false q)]) (ht : d.target = T) : d.readers.added = [] := by
  have hv : GoogleSql.Tree.Stages.withReader [(T, .single false q)] T = [(T, .single false q)] := by
    simp [GoogleSql.Tree.Stages.withReader, GoogleSql.Tree.Stages.viewed?, GoogleSql.Tree.Stage.query?]
  unfold Delivered.readers Translate.readers?
  rw [h, ht, hv]
  dsimp only
  split
  · exact namedReaders_one
  · split
    · exact namedReaders_one
    · rfl

theorem reads_one {d : Delivered} {T : String} {q : Stmt} (h : d.trees = [(T, .single false q)]) (ht : d.target = T) {p : Case} {k m : String} (hr : d.Reads p k m) :
    m = GoogleSql.Core.workName ∨ m ∈ q.scan.mentions := by
  have hv : GoogleSql.Tree.Stages.withReader [(T, .single false q)] T = [(T, .single false q)] := by
    simp [GoogleSql.Tree.Stages.withReader, GoogleSql.Tree.Stages.viewed?, GoogleSql.Tree.Stage.query?]
  have key : ∀ {steady inputs : List String} {long : Bool}, ∀ r ∈ Translate.namedReaders steady inputs [(T, .single false q)] T long, m ∈ r.reach → m = GoogleSql.Core.workName ∨ m ∈ q.scan.mentions := by
    intro steady inputs long r hr hm
    unfold Translate.namedReaders at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    rcases List.mem_cons.1 (List.mem_eraseDups.1 hm) with hm | hm
    · exact .inl hm
    · simp only [Translate.allReadings, GoogleSql.Tree.Stage.branches, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      have hm := List.mem_eraseDups.1 hm
      simp [Translate.viewReach, GoogleSql.Tree.Stage.query?, GoogleSql.Tree.Node.readsBy, Translate.reachOf, List.mem_eraseDups] at hm
      exact .inr hm
  obtain ⟨-, hr⟩ := hr
  unfold GoogleSql.Tree.Stages.readsIn at hr
  obtain ⟨r, hr, hm⟩ := (Option.any_eq_true _ _).1 hr
  have hm : m ∈ r.reach := by simpa using hm
  obtain ⟨e, -, hr⟩ := Option.bind_eq_some_iff.1 hr
  have hr := List.mem_of_find?_eq_some hr
  unfold Delivered.readers Translate.readers? at hr
  rw [h, ht, hv] at hr
  dsimp only at hr
  split at hr
  · exact key r hr hm
  · split at hr
    · exact key r hr hm
    · cases hr

/-! ## The surroundings the goals speak about -/

variable {S : Setup U} {i : Input} {L : Project} {T : String} {q : Stmt}

/-- 意味: 1 つの文しか行われない実行では、入力の名前の指す内容が、その文の見つけた内容であること。 -/
theorem Setup.Names.at_one {ts : List Schema.Table} {rs ss} {u : Nat} (hn : S.Names ts rs ss) (h : ∀ k v, S.Stands k v ↔ k = some T ∧ v = u) :
    ∀ t ∈ ts, S.tables t.table = S.nature.full u t.table := by
  intro t ht
  rcases hn.plain t ht with ⟨k, P, v, -, hv, e⟩ | hn
  · have : S.Stands k v := by
      cases k with
      | none => exact hv
      | some k => obtain ⟨c, x, i, h1, -, h2⟩ := hv; exact ⟨c, x, i, h1, trivial, h2⟩
    rw [e, ((h k v).1 this).2]
  · exact absurd ((h _ _).2 ⟨rfl, rfl⟩) (hn _ _ _ trivial)

theorem states_one {d : Delivered} (ht : d.trees = [(T, .single false q)]) (hf : ∀ n, d.stages.final n = d.trees.final n) : d.stages.states = [] ∧ d.states = [] := by
  obtain ⟨nd, hnd, h1, -⟩ : ∃ nd, d.nodes = [nd] ∧ nd.name = T ∧ nd.source = .single false q := by
    unfold Delivered.trees at ht
    obtain ⟨nd, h1, h2⟩ := List.map_eq_singleton_iff.1 ht
    exact ⟨nd, h1, congrArg (·.1) h2, congrArg (·.2) h2⟩
  have hs : d.stages = [(T, nd.stage)] := by unfold Delivered.stages; rw [hnd]; simp [h1]
  have h2 : nd.stage.state? = none := by
    have h3 := hf T
    rw [ht, hs] at h3
    cases e : nd.stage.state? with
    | none => rfl
    | some u =>
      have h4 : GoogleSql.Core.Stages.final [(T, nd.stage)] T = GoogleSql.Core.after T := by simp [GoogleSql.Core.Stages.final, GoogleSql.Core.Stages.states, e]
      have h5 : GoogleSql.Tree.Stages.final [(T, .single false q)] T = T := by simp [GoogleSql.Tree.Stages.final, GoogleSql.Tree.Stages.stateNames, GoogleSql.Tree.Stage.isUpdate]
      rw [h4, h5] at h3
      have := congrArg String.length h3
      unfold GoogleSql.Core.after at this
      rw [String.length_append] at this
      exact absurd this (by have : "@after".length = 6 := by decide +kernel
                            omega)
  exact ⟨by rw [hs]; simp [GoogleSql.Core.Stages.states, h2], by unfold Delivered.states; rw [hnd]; simp [Translate.CoreNode.hasState, h2]⟩

theorem goal_alone {d : Delivered} {cs} (hs : d.Separate cs) (h : d.readers.added = []) : d.goal = d := hs.alone h

theorem setting_of {r : Report} {c : Case} (hstep : step sha si = .done format toFile i.translation) {cs} (hcs : contractsOf sha si = .ok cs)
    (ht : i.translation.trees = [(T, .single false q)]) (htarget : i.translation.target = T)
    (hm : ∀ p ∈ printedPremises i r, S.States i L.contracts c p) (hn : S.Names (i.translation.inputs ++ i.unread) [] []) {u : Nat}
    (h : ∀ k v, S.Stands k v ↔ k = some T ∧ v = u) (hs : ∀ k, S.speak k = (some T, u))
    (hin : ∀ m ∈ q.scan.mentions, m ∈ i.translation.inputs.map (·.table)) (hwork : S.nature.full u GoogleSql.Core.workName = none) :
    Setting i.translation i.unread L.contracts c S.world S.tables ∧ i.translation.Holds c (fun _ => S.nature.full u) S.tables ∧
      i.model.moment S.world = S.moment := by
  have hb : S.Stands (some T) u := (h _ _).2 ⟨rfl, rfl⟩
  have hworld := world_const hs
  have hadd := readers_one ht htarget
  have hsep := Translate.step_separate hstep hcs
  have hsound := Translate.step_sound hstep hcs
  have hgoal := goal_alone hsep hadd
  obtain ⟨hst, hst'⟩ := states_one ht hsound.final
  have hamong : i.translation.among = [] := by rw [hsep.among, Translate.goalAmong_nil _ hadd]
  have hboth : (Verify.modelOf i.translation i.unread).among = [] := by
    show i.translation.among ++ i.translation.goal.tied = []
    rw [hamong, hgoal]; unfold Delivered.tied; rw [hst']; rfl
  have hfinal : i.translation.stages.final T = T := by simp [GoogleSql.Core.Stages.final, hst]
  have hname := hn.at_one h
  have kept : ∀ t ∈ i.translation.inputs ++ i.unread, S.Kept t := fun t ht => hm (.premise (.inputSchema t)) (by
    unfold printedPremises
    simp only [List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inl (.inl ⟨_, .inr ⟨t, by simpa using ht, rfl⟩, rfl⟩))))))
  have rows : ∀ t ∈ i.translation.inputs ++ i.unread, ∃ rows, S.tables t.table = some rows ∧ (∀ r ∈ rows, r.Fits t.columns) ∧ Verify.schemaHolds t S.tables.kept := fun t ht => by
    obtain ⟨rows, h1, h2, h3⟩ := kept t ht _ _ hb
    refine ⟨rows, by rw [hname t ht, h1], h2, ?_⟩
    obtain ⟨l, h4, h5⟩ := h3
    refine ⟨l, ?_, h5⟩
    unfold FullTables.kept at h4 ⊢
    rw [hname t ht]; exact h4
  have hinputs : ((i.model.at c).inputs) = i.translation.inputs ++ i.unread := by
    show (i.translation.goal.inputs ++ i.unread) ++ i.translation.goal.states.filter _ = _
    rw [hgoal, hst']; simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    have ht : t ∈ i.translation.goal.states := ht
    rw [hgoal, hst'] at ht; cases ht
  · rw [hgoal]
    intro t ht
    have ht : t ∈ i.translation.inputs := by unfold Delivered.present at ht; rw [hst'] at ht; simpa using ht
    obtain ⟨rows, h1, h2, -⟩ := rows t (List.mem_append_left _ ht)
    exact ⟨rows, h1, h2⟩
  · intro t ht
    have ht : t ∈ (i.model.at c).inputs := ht
    rw [hinputs] at ht
    obtain ⟨_, -, -, h1⟩ := rows t ht
    exact h1
  · intro n x hx
    obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
    have hd : d ∈ i.translation.goal.goalContracts := hd
    rw [hgoal] at hd
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    have := hm (.contract i.contractsTerm i.translation.reader d0) (by
      unfold printedPremises
      simp only [List.mem_append, List.mem_map]
      exact .inl (.inl (.inl (.inr ⟨d0, hd0, rfl⟩)))) y hy _ _ hb
    rw [hworld]
    exact this _ (List.mem_singleton.2 rfl)
  · intro E hE st k hk
    have hk : k ∈ GoogleSql.Core.Closure.sizes (i.translation.goal.stages.closure c) (i.translation.goal.stages.final i.translation.target) := hk
    rw [hgoal, htarget, hfinal] at hk
    have h1 : k ∈ i.translation.goal.stages.sizes i.translation.target := by
      rw [hgoal]
      unfold GoogleSql.Core.Stages.sizes
      rw [ite_eq_left hst, htarget, GoogleSql.Core.Stages.closure_const hst _ c]
      exact hk
    rw [← Translate.Delivered.premises_kinds] at h1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h1
    exact hm (.environment p.1 p.2) (by
      unfold printedPremises Verify.generatedPremises
      simp only [List.mem_append, List.mem_map]
      exact .inl (.inl (.inr (.inl ⟨p, hp, rfl⟩)))) E hE st
  · refine ⟨fun n hn => ?_, fun _ _ => by rw [hworld]; exact Int.le_refl _⟩
    have hn : n ∈ i.model.clocks := hn
    have h1 : i.translation.clockNodes ≠ [] := by
      intro e
      have h2 : i.translation.goal.stages.clocked i.translation.target = [] := by
        unfold Delivered.clockNodes at e
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        have := List.mem_eraseDups.2 (List.mem_map_of_mem (f := GoogleSql.Core.ownerOf) (List.mem_map_of_mem (f := (·.1)) hx))
        rw [e] at this; cases this
      have h3 : i.model.clocks = [] := Verify.Program.clocks_nil.2 (by
        show i.translation.goal.stages.clocked i.translation.target = []
        exact h2)
      rw [h3] at hn; cases hn
    rw [hworld]
    exact (hm (.clock i.translation.clockNodes) (by
      unfold printedPremises Verify.generatedPremises
      simp only [List.mem_append]
      exact .inl (.inl (.inr (.inr (by rw [ite_eq_right (by simpa using h1)]; exact List.mem_singleton.2 rfl)))))).1 (some T) _ ⟨fun _ e => .inr ((Option.some.inj e).symm.trans htarget.symm), hb⟩
  · refine Verify.named_nil ?_
    unfold Verify.Program.amongAt
    split
    · exact hboth
    · show (Verify.modelOf i.translation i.unread).among.map _ = []; rw [hboth]; rfl
  · intro k m hk
    rw [GoogleSql.Tree.Readers.nameIn_none hadd]
    rcases reads_one ht htarget hk with rfl | hk
    · exact hwork.trans hn.work.symm
    · obtain ⟨t, h1, h2⟩ := List.mem_map.1 (hin m hk)
      rw [← h2]
      exact (hname t (List.mem_append_left _ h1)).symm
  · unfold Setup.moment
    simp only [hs, hworld]

/-! ## The run itself -/

/-- 意味: 問い合わせ `q` の出力の列が、名前・型・順序のとおり `cs` であること。`CREATE TABLE … AS q` の作るテーブルの列である。 -/
def _root_.Flowtract.GoogleSql.Tree.Stmt.Columns (q : Stmt) (cs : List OutputColumn) : Prop :=
  q.shown.Are cs

theorem columns_one {d : Delivered} {cs : List OutputColumn} (ht : d.trees = [(T, .single false q)]) (h : Verify.SqlColumns d T cs) : q.Columns cs := by
  obtain ⟨y, hy, -, h1, h2⟩ := h fun _ => ⟨true, false⟩
  rw [ht] at hy
  simp [GoogleSql.Tree.Stages.nodes, GoogleSql.Tree.Stage.nodes] at hy
  subst hy
  exact ⟨by simpa [Stmt.shown, Function.comp_def] using h1, by simpa [Stmt.shown, List.mapM_map, Function.comp_def] using h2⟩

theorem finds_rows {s : Site} {h : Store} {u : Nat} {cols : Columns} {rows : List (List GoogleSql.Core.Value)} {out : Except Err (List GoogleSql.Tree.Stored)}
    (e : h (.table T) = some (some (.rows cols rows))) : s.Finds h u T out ↔ out = .ok (rows.map GoogleSql.Tree.store) := by
  constructor
  · rintro ⟨k, h1⟩
    cases k with
    | zero => exact h1.elim
    | succ k => unfold seen at h1; rw [e] at h1; exact h1
  · intro h1; exact ⟨1, by unfold seen; rw [e]; exact h1⟩

theorem last_one {s : Store} {r : Record} {n : Node} {look : Look} {st : Site} {co : Course} {u e : Nat} {l : Store} {x : Thing} {h : Option (Option Thing)} (hr : IsRun st look [n] r)
    (h1 : r n.name = some co) (h2 : co.fate = .ended e l) (h3 : l (.table n.name) = some (some x)) (hu : e ≤ u) (hh : r.Last s u (.table n.name) h) : h = some (some x) := by
  have only : ∀ m e' t, r.Left u (.table n.name) m e' t → t = some x := by
    rintro m e' t ⟨c, l', h4, h5, h6, h7⟩
    obtain ⟨n', hn', rfl⟩ := hr.named m c h4
    cases List.mem_singleton.1 hn'
    rw [h1] at h4; cases h4
    rw [h2] at h5; cases h5
    exact Option.some.inj (h7.symm.trans h3)
  rcases hh with ⟨m, e', t, h4, -, h5⟩ | ⟨h4, -⟩
  · rw [h5, only _ _ _ h4]
  · exact absurd ⟨co, l, h1, h2, hu, h3⟩ (h4 _ _ _)

/-- **The verification of one node, and a run of it.** The conclusion says more than the general claim needs: the reader finds one content and no other, because the target is a table and no row of it goes by its age. -/
theorem one_verified {r : Report} {c : Case} {n : Node} (hstep : step sha si = .done format toFile i.translation) {cs} (hcs : contractsOf sha si = .ok cs)
    (hshape : L.toReqLib.shape = (Verify.libOf i.consts).toReqLib.shape) (hf : FactsHold i L) (h0 : Cli.exitCode (outcome i) = 0)
    (ht : i.translation.trees = [(n.name, .single false q)]) (htarget : i.translation.target = n.name) (hq : q.asRead = false)
    (hin : ∀ m ∈ q.scan.mentions, m ∈ i.translation.inputs.map (·.table) ∧ m ≠ n.name) (hlast : lasting n.name = true) (hfade : n.fades = false)
    {q' : Stmt} (he : Same q q') (hs : n.Anew S.look q')
    (hnodes : S.nodes = [n]) {places} (hu : S.Timed places) (hbehind : S.Behind)
    (hl : Lawful cs S.look [n] S.site S.nature) (hfound : S.site.start (.table n.name) ≠ some (some .other)) (hr : IsRun S.site S.look [n] S.record)
    (hm : ∀ p ∈ printedPremises i r, S.States i L.contracts c p) (hn : S.Names (i.translation.inputs ++ i.unread) [] [])
    (ha : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds S.moment S.tables.kept) :
    S.record.Ended n.name ∧ ∃ t, S.house (.table n.name) = some (some (.rows q'.shown t)) ∧ (∀ out, S.site.Finds S.house S.read n.name out ↔ out = .ok (t.map GoogleSql.Tree.store)) ∧
      ∀ p ∈ i.spec.propositions, p.kind = .post → ∃ rd, L.req p.statement = some rd ∧ q.Columns rd.columns ∧ @rd.post S.moment S.tables.kept t := by
  obtain ⟨co, u, h1, hstands, hspeak, h⟩ := one_run hcs c hnodes hl hfound hr hlast hfade hu he hs ht htarget hq
  have hwork : S.nature.full u GoogleSql.Core.workName = none := by
    cases e : S.nature.full u GoogleSql.Core.workName with
    | none => rfl
    | some rows => exact (hl.work _ _ ((hl.content _ _ _ e _).2 rfl)).elim
  obtain ⟨hset, hholds, hmoment⟩ := setting_of hstep hcs ht htarget hm hn hstands hspeak (fun m hm => (hin m hm).1) hwork
  have ha' : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds (i.model.moment S.world) S.tables.kept := by
    rw [hmoment]; exact ha
  obtain ⟨-, hall, hpost⟩ := Verify.verified_run i L hstep hshape hf h0 c _ _ hset hholds ha'
  have hex := Verify.verified_run_exists i L hstep hshape hf h0 c _ _ hset hholds ha' fun _ => {}
  have found : ∀ m ∈ q.scan.mentions, m ≠ n.name ∧ (S.nature.full u m).isSome = true := fun m hm' => by
    obtain ⟨h2, h3⟩ := hin m hm'
    obtain ⟨t, h4, rfl⟩ := List.mem_map.1 h2
    refine ⟨h3, ?_⟩
    obtain ⟨rows, h5, -⟩ := hset.rows t (by
      rw [goal_alone (Translate.step_separate hstep hcs) (readers_one ht htarget)]; exact List.mem_append_left _ h4)
    rw [← hn.at_one hstands t (List.mem_append_left _ h4), h5]; rfl
  have hg : ∀ j x r, ¬ S.site.gone j x r := fun j x r h => by
    obtain ⟨m, hm, -, h⟩ := hl.fades _ _ _ h
    cases List.mem_singleton.1 hm; rw [hfade] at h; cases h
  rcases h found with ⟨rows, l, e, h2, h3, h4⟩ | ⟨-, h⟩
  · have hhouse := last_one hr h1 h3 h4 (hbehind.over _ _ h1 _ _ h3) (unfaded hg (hbehind.holds _))
    refine ⟨⟨co, e, l, h1, h3⟩, rows, hhouse, fun out => finds_rows hhouse, fun p hp hk => ?_⟩
    obtain ⟨rd, h5, h6, h7⟩ := hpost p hp hk
    obtain ⟨t, h8, h9⟩ := h7 _ h2
    cases h8
    exact ⟨rd, h5, columns_one ht (htarget ▸ h6), hmoment ▸ h9⟩
  · rcases h with ⟨e, h⟩ | h
    · obtain ⟨t, h⟩ := hall _ h; cases h
    · exact absurd ⟨_, hex⟩ h

end Flowtract.Whole

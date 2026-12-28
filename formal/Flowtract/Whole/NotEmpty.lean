import Flowtract.Whole.Occurs

/-!
# Flowtract.Whole.NotEmpty — every established verification of the smallest pipeline speaks about some run

`premises_met` leaves one question: is there an input, a moment and an answer of the external processing that satisfies the premises in the sense of the goals (`Suits`)? An established verification has already answered it. It is accepted only together with a proof that the premises
can hold together (`Verify.satGoal`), and the world and the tables of that proof are carried here from the formal model to the warehouse. So `one_table_verified` holds of no established verification merely because nothing satisfies its hypotheses, except where one of the two conditions below fails.

Two conditions remain, because the proof of satisfiability is about one run of the model:

* no size is measured (`hsizes`). The printed premise asks that a size fits in every way the engine can choose, the proof shows one way
* no assumption of the author tells apart moments other than the one at which the statement of the target begins (`hmoment`). The run has one statement, so the other names stand for nothing there

The remaining hypotheses are facts of the translation that can be read off it: no two declared inputs have one name (`hnames`), none has the name the model keeps for itself (`hwork`), and the report lists the schemas of the inputs only through the list that is printed (`hr`).
-/

namespace Flowtract.Whole

open GoogleSql.Core (Clock Database RunWorld)
open Translate (FullTables FullRow ContractDecl modelColumns)
open Verify (Input Case outcome FactsHold printedPremises)

/-- The rows of a model lifted to every declared column: under the name of a declared table its rows, elsewhere nothing. -/
theorem lifted {ts : List Schema.Table} (hn : (ts.map (·.table)).Nodup) {db : Database} (h : ∀ t ∈ ts, Verify.schemaHolds t db) :
    ∃ H : FullTables Unit, (∀ t ∈ ts, (∃ rows, H t.table = some rows ∧ (∀ r ∈ rows, r.Fits t.columns) ∧ Verify.schemaHolds t H.kept) ∧ H.kept t.table = db t.table) ∧ ∀ n, n ∉ ts.map (·.table) → H n = none := by
  let H : FullTables Unit := fun n => match ts.find? (·.table = n) with
    | some t => (db n).map (·.map (Verify.fillRow () t.columns))
    | none => none
  refine ⟨H, fun t ht => ?_, fun n hn' => ?_⟩
  · obtain ⟨rows, h1, h2⟩ := h t ht
    have e : H t.table = some (rows.map (Verify.fillRow () t.columns)) := by
      cases hf : ts.find? (·.table = t.table) with
      | none => exact absurd (List.find?_eq_none.1 hf t ht) (by simp)
      | some t' =>
        obtain rfl := Verify.same_table hn (List.mem_of_find?_eq_some hf) ht (by simpa using List.find?_some hf)
        simp only [H, hf, h1, Option.map_some]
    have k : H.kept t.table = db t.table := by
      rw [FullTables.kept, e, h1, Option.map_some, List.map_map]
      exact congrArg some ((List.map_congr_left fun r hr => Verify.fillRow_kept () t.columns r (by simpa [modelColumns] using (h2 r hr).stored.typed.length)).trans (List.map_id _))
    refine ⟨⟨_, e, fun r hr => ?_, rows, k.trans h1, h2⟩, k⟩
    obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
    exact Verify.fillRow_fits () t.columns r'
  · cases hf : ts.find? (·.table = n) with
    | none => simp only [H, hf]
    | some t => exact absurd (List.mem_map.2 ⟨t, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩) hn'

/-- An assumption that holds of the tables of the model holds of the lifted ones: it reads only tables that are there. -/
theorem lifted_assumption [RunMoment] {ts : List Schema.Table} {db : Database} {H : FullTables Unit} (h1 : ∀ t ∈ ts, H.kept t.table = db t.table) (h2 : ∀ n, n ∉ ts.map (·.table) → H n = none) {d : AssumptionDef} (h : d.holds db) : d.holds H.kept := by
  intro hs
  have e : ∀ n ∈ d.tables, H.kept n = db n := fun n hn => by
    by_cases hm : n ∈ ts.map (·.table)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm; exact h1 t ht
    · have := hs n hn; simp [FullTables.kept, h2 n hm] at this
  have : restrictTo H.kept d.tables = restrictTo db d.tables := by
    funext n
    unfold restrictTo
    split
    · rename_i hn; exact e n (by simpa using hn)
    · rfl
  rw [this]
  exact h fun n hn => e n hn ▸ hs n hn

/-- 題名: 報告に載る前提は、報告と入力の宣言、契約、大きさ、時計、そのほかのどれかから来る -/
theorem printed_cases {i : Input} {r : Report} {x : Verify.PrintedPremise} (h : x ∈ printedPremises i r) :
    (∃ q, (q ∈ r.outsidePremises ∨ ∃ t ∈ i.translation.inputs ++ i.unread, q = .inputSchema t) ∧ x = .premise q) ∨ (∃ d ∈ i.translation.contracts, x = .contract i.contractsTerm i.translation.reader d) ∨
      (∃ p ∈ i.translation.premises, x = .environment p.1 p.2) ∨ (i.translation.clockNodes ≠ [] ∧ x = .clock i.translation.clockNodes) ∨
      (x = .inputsUnchanged i.translation.repeated ∨ x = .sqlValidity ∨ (∃ l, x = .rowsVisible l) ∨ (∃ t l, x = .reading t l) ∨ ∃ a b, x = .statementSuccess a b) := by
  simp only [printedPremises, Verify.generatedPremises, Verify.inputsUnchangedOf, Verify.rowsVisibleOf, List.mem_append, List.mem_map] at h
  rcases h with (((((⟨q, h | ⟨t, h, e⟩, rfl⟩ | h | h) | h) | ⟨d, h, rfl⟩) | ⟨p, h, rfl⟩ | h) | ⟨t, -, rfl⟩) | ⟨p, -, rfl⟩
  · exact .inl ⟨q, .inl h, rfl⟩
  · exact .inl ⟨q, .inr ⟨t, List.mem_append.2 h, e.symm⟩, rfl⟩
  · split at h
    · cases h
    · exact .inr (.inr (.inr (.inr (.inl (List.mem_singleton.1 h)))))
  · split at h
    · cases h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_singleton.1 h⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (List.mem_singleton.1 h))))))
  · exact .inr (.inl ⟨d, h, rfl⟩)
  · exact .inr (.inr (.inl ⟨p, h, rfl⟩))
  · split at h
    · cases h
    · rename_i e; exact .inr (.inr (.inr (.inl ⟨fun e' => e (by rw [e']; rfl), List.mem_singleton.1 h⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))))))

/-- **An established verification of a plain table speaks about at least one run.** For the artifact of the run there is a BigQuery, a warehouse without the table and a run in it that satisfy every hypothesis of `one_table_verified`.

題名: 通常のテーブル 1 つの検証が成立するなら、その定理の仮定をすべて満たす実行が、少なくとも 1 つある

変数:
* `i`、`L`、`r`、`c` — 検証の入力、Lean の環境にある命題と前提の値、報告、実行の場合
* `sha`、`si`、`format`、`toFile`、`cs` — 変換の段の引数と、プロジェクトの契約
* `Says` — 解析器の答えが述べる問い合わせ。1 つの答えに 1 つだけ述べる
* `Writes` — 解析器の答えが述べる、スクリプトの働き。1 つの答えの並びに 1 つだけ述べる
* `j`、`t`、`T`、`sql` — 成果物、その中のテーブルの要素、テーブルの名前、その問い合わせ
* `u` — 入力テーブルの宣言。`Report` を作る定義は、これを自分では挙げない。印刷する一覧が、変換の入力から加える
* `d`、`a` — 作成者の前提の定義と、その参照
* `m`、`m'` — 前提が名指しできる 2 組の時点。対象を作る文を始める時点は同じ -/
theorem established_occurs {i : Input} {L : Verify.Project} {r : Report} {c : Case} {sha : ByteArray → String} {si : Translate.StepInput} {format : Cli.Format} {toFile : Bool} {cs : List ContractDecl} {Says : Saying} (hsays : Says.Settled) {Writes : Scripting} (hwrites : Writes.Settled) {j t : Adapter.Json} {T sql : String}
    (hstep : Translate.step sha si = .done format toFile i.translation) (hcs : Translate.contractsOf sha si = .ok cs)
    (hshape : L.toReqLib.shape = (Verify.libOf i.consts).toReqLib.shape) (hf : FactsHold i L) (h0 : Cli.exitCode (outcome i) = 0)
    (hone : i.translation.nodes.map (·.name) = [T]) (hv : ∀ n ∈ i.translation.nodes, n.versions = []) (hx : Adapter.expirationPremise ∉ i.translation.readingPremises)
    (hq : ∀ rep, si.reading.report = some rep → ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name = T → Translate.queryOnly raw = true)
    (hc : Dataform.Compiled si.read j) (ht : t ∈ Dataform.section j "tables") (hs : Dataform.Plain t T sql) (hal : Dataform.Alone j t)
    (hnames : ((i.translation.inputs ++ i.unread).map (·.table)).Nodup) (hwork : GoogleSql.Core.workName ∉ (i.translation.inputs ++ i.unread).map (·.table)) (hsizes : i.translation.premises = []) (hr : ∀ u, OutsidePremise.inputSchema u ∉ r.outsidePremises)
    (hmoment : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → ∀ (m m' : RunMoment) (db : Database), m.clock = m'.clock → @d.holds m db → @d.holds m' db) :
    ∃ (speech : Speech) (S : Setup Unit), Spoken sha si cs Says Writes speech T ∧ Sent si speech T S.nodes ∧ S.target = T ∧ S.Behind ∧ S.Timed Setup.wholly ∧ S.site.start (.table T) = some none ∧
      Lawful cs S.look S.nodes S.site S.nature ∧ Happens cs S.site S.look S.nodes (said (printedPremises i r)) S.nature S.record ∧ (∀ p ∈ printedPremises i r, S.Means i L.contracts c p) ∧ (∀ ts, S.Names ts [] []) ∧
      ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds S.moment S.tables.kept := by
  have h' : Cli.exitCode (Verify.outcomeWith i L) = 0 := by rw [Verify.outcome_lib_irrelevant i L (Verify.libOf i.consts) hshape]; exact h0
  obtain ⟨_, _, _, _, _, -, -, -, ⟨h5, -⟩, h6, -, -, -⟩ := answered_one hstep hc ht hs hone hv hx hq
  have hsep := Translate.step_separate hstep hcs
  have hgoal := goal_alone hsep (readers_one h5 h6)
  obtain ⟨hst, hst'⟩ := states_one h5 (Translate.step_sound hstep hcs).final
  obtain ⟨bs, hbs, -, -, ⟨p, -, E, db, st, hrun⟩, -⟩ := Verify.verified_core i L hf h'
  have hin : ∀ t ∈ i.translation.inputs ++ i.unread, Verify.schemaHolds t db := fun t ht => hrun.input.1 t (by
    show t ∈ (i.translation.goal.inputs ++ i.unread) ++ i.translation.goal.states.filter _
    rw [hgoal]; exact List.mem_append_left _ ht)
  obtain ⟨H, k1, k2⟩ := lifted hnames hin
  have htarget : (i.model.at p).target = T := by
    show i.translation.goal.stages.final i.translation.target = T
    rw [hgoal, h6]; simp [GoogleSql.Core.Stages.final, hst]
  have suits : ∀ x ∈ printedPremises i r, Suits i L.contracts c ⟨⟨E.day T, E.fns.mix (E.own T)⟩, E.ext⟩ ⟨fun _ => E.day T, E.fns, E.ext, fun _ => E.own T⟩ H T none ⟨⟨fun _ => .absent, fun _ => [], fun _ => ""⟩, false⟩ x := by
    intro x hx
    cases x with
    | premise x =>
      cases x with
      | existingSchema e => exact fun _ _ _ h => nomatch h
      | inputSchema t =>
        refine (k1 t ?_).1
        rcases printed_cases hx with ⟨q, h, e⟩ | ⟨_, -, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩ | e | e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
        rcases h with h | h
        · exact absurd h (hr t)
        · obtain ⟨t', h, e⟩ := h; cases e; exact h
      | _ => trivial
    | reading _ _ => exact ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    | contract _ reader x =>
      intro y hy z hz
      cases List.mem_singleton.1 hz
      rcases printed_cases hx with ⟨_, -, e⟩ | ⟨d, hd, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩ | e | e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
      have := hrun.world T ((x.apart i.translation.reader).seen y) (List.mem_filterMap.2 ⟨x.apart i.translation.reader, by
        show _ ∈ i.translation.goal.goalContracts
        rw [hgoal]; exact List.mem_map_of_mem hd, by rw [hy]; rfl⟩)
      exact this
    | environment k ns =>
      rcases printed_cases hx with ⟨_, -, e⟩ | ⟨_, -, e⟩ | ⟨p, h, e⟩ | ⟨-, e⟩ | e | e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
      rw [hsizes] at h; cases h
    | clock ns =>
      rcases printed_cases hx with ⟨_, -, e⟩ | ⟨_, -, e⟩ | ⟨_, -, e⟩ | ⟨h, e⟩ | e | e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
      have ne : i.model.nodes.clocked i.model.target ≠ [] := fun e' => h (by
        unfold Translate.Delivered.clockNodes
        rw [show i.translation.goal.stages.clocked i.translation.target = [] from e']; rfl)
      have : T ∈ i.model.clocks := by
        unfold Verify.Program.clocks
        rw [ite_eq_right ne]
        exact List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_singleton.2 (htarget.symm)))
      exact hrun.clock.inService T this
    | inputsUnchanged ts =>
      rcases printed_cases hx with ⟨_, -, e⟩ | ⟨_, -, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩ | e | e | ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e
      intro n hn
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hn).1
      obtain ⟨⟨rows, h, -⟩, -⟩ := k1 t (List.mem_append_left _ ht)
      rw [h]; rfl
    | _ => trivial
  have assumed : ∀ a ∈ i.stated, ∀ d : AssumptionDef, L.assume a = some d.toPremise → @d.holds ⟨E.day T, fun _ => E.day T⟩ H.kept := by
    intro a ha d hd
    have h1 : some d.toPremise ∈ bs.map (some ·.toPremise) := hbs ▸ hd ▸ List.mem_map_of_mem ha
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h1
    obtain rfl := Verify.toPremise_inj (Option.some.inj e)
    have h2 : @b.holds ((i.model.at p).moment E) db := hrun.input.2 _ hb
    have h3 := hmoment a ha _ hd ((i.model.at p).moment E) ⟨E.day T, fun _ => E.day T⟩ db (by show E.day (i.model.at p).target = E.day T; rw [htarget]) h2
    exact @lifted_assumption ⟨E.day T, fun _ => E.day T⟩ _ db _ (fun t ht => (k1 t ht).2) k2 _ h3
  obtain ⟨speech, S, g1, g2, -, g3, -, g4, g5, g6, g7, g8, g9, g10, g11⟩ := premises_met (i := i) (L := L) (r := r) (c := c) (sha := sha) (si := si) cs hsays hwrites hc ht hs hal (E.day T) E.fns (E.own T) E.ext H (k2 _ hwork)
    (st := none) trivial (look := ⟨⟨fun _ => .absent, fun _ => [], fun _ => ""⟩, false⟩) ⟨rfl, rfl⟩ suits assumed
  exact ⟨speech, S, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩

end Flowtract.Whole

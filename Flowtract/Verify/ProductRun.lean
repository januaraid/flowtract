import Flowtract.Verify.Render
import Flowtract.Verify.EndToEnd
import Flowtract.Assist

/-!
# Flowtract.Verify.ProductRun — what the run of the product guarantees, stated about the run

Many requirements are stated for every checker and every request (`Flowtract.verify`,
`Flowtract.Assist.diagnose`). The product runs `Verify.outcome`, `Verify.draftOutcome` and
`Verify.proofOutcome` on the checkers and the request it builds from the facts of the run
(`Verify.checkers`, `Verify.request`). The theorems here are about these definitions, and
about the lists the report of the run really prints. They show which of the general cases can
occur in a run and which cannot: no evidence of a run declares a goal of its own, and no
proof that assumptions contradict each other is accepted.
-/

namespace Flowtract.Verify

open Flowtract Flowtract.GoogleSql Flowtract.Pipeline

/-! ## The check of a draft and of proofs (`flowtract check`) -/

/-- 題名: 製品の下書き検査が問題を挙げないのは、識別子や定数に問題が無く、対象・前提・命題の文がそろっているとき、かつそのときに限る

**The draft check of the product reports no problem exactly for a sound draft**: the concrete
form has no problem, the identification is well formed, the target is the named one, every
assumption is defined, and every proposition of the author has a statement about the target.

変数:
* `consts` — 読み取った定数の一覧
* `d` — 要件体系の識別値
* `s` — 要件の下書き。例: 命題が 3 件ある `mart.valid_orders` の要件体系
* `t` — コマンドラインで指定した対象（指定が無ければ「なし」）
* `a` — 下書きが挙げる前提
* `p` — 作成者の命題 -/
theorem draftProblems_nil_iff (consts : List Spec.ConstInfo) (d : Digest) (s : Spec.System)
    (t : Option String) :
    draftProblems consts d s t = [] ↔
      s.problems consts = [] ∧ (s.identity consts d []).WellFormed ∧ s.target = t.getD s.target ∧
      (∀ a ∈ (s.identity consts d []).allAssumptions, ∃ x, (libOf consts).assume a = some x) ∧
      ∀ p ∈ s.propositions, ∃ rd, (libOf consts).req (Spec.refOf consts p.statement).2 = some rd ∧
        rd.target = s.target := by
  simp only [draftProblems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filterMap_eq_nil_iff]
  refine and_congr_right fun hp => ?_
  have hres : ∀ p ∈ s.propositions, p.id ≠ Spec.normalExecutionId := by
    intro p hm he
    simp only [Spec.System.problems, List.append_eq_nil_iff] at hp
    have h4 := hp.1.1.1.1.1.1.2
    split at h4
    · cases h4
    · rename_i h; exact h (List.any_eq_true.2 ⟨p, hm, by simp [he]⟩)
  have hread : ∀ p ∈ s.propositions, Spec.statementProblem consts p.statement = none := by
    intro p hm
    simp only [Spec.System.problems, List.append_eq_nil_iff] at hp
    exact List.filterMap_eq_nil_iff.1 hp.1.1.2 _ (List.mem_eraseDups.2 (List.mem_map.2 ⟨p, hm, rfl⟩))
  constructor
  · intro h
    simp only [Assist.draftProblems, List.mem_append, List.mem_map, List.mem_filter] at h
    have hw : (s.identity consts d []).WellFormed := by
      by_cases hw : (s.identity consts d []).WellFormed
      · exact hw
      · have := h .notWellFormed (by simp [hw])
        simp at this
    have ht : s.target = t.getD s.target := by
      by_cases ht : s.target = t.getD s.target
      · exact ht
      · have := h .wrongTarget (by simp [Spec.System.identity, ht])
        simp at this
    refine ⟨hw, ht, fun a ha => ?_, fun p hm => ?_⟩
    · cases hx : (libOf consts).assume a with
      | some x => exact ⟨x, rfl⟩
      | none =>
        have := h (.assumptionUndefined a) (.inl (.inr ⟨a, ⟨ha, by
          rw [show (draftCheckers consts).lib.assume a = none from hx]; rfl⟩, rfl⟩))
        simp at this
    · let q : PropSpec := ⟨p.id, p.kind, (Spec.refOf consts p.statement).2,
        p.assumptions.map (Spec.refOf consts)⟩
      have hq : q ∈ (s.identity consts d []).propositions :=
        List.mem_map.2 ⟨p, List.mem_append_left _ hm, rfl⟩
      rw [ht]
      refine (Assist.statementDefined_iff (draftCheckers consts) (t.getD s.target) q).1 ?_
      cases hx : Assist.statementDefined (draftCheckers consts) (t.getD s.target) q with
      | true => rfl
      | false =>
        have := h (.statementUndefined q.key) (.inr ⟨q, ⟨hq, by simp [hx]⟩, rfl⟩)
        simp [PropSpec.key, q, hres p hm] at this
        obtain ⟨x, hx1, -, -, hx2⟩ := this
        exact absurd (hread x hx1) hx2
  · rintro ⟨hw, ht, ha, hs⟩ x hx
    simp only [Assist.draftProblems, List.mem_append, List.mem_map, List.mem_filter] at hx
    rcases hx with ((hx | hx) | ⟨a, ⟨h1, h2⟩, rfl⟩) | ⟨q, ⟨h1, h2⟩, rfl⟩
    · simp [hw] at hx
    · rw [ite_eq_left (show (s.identity consts d []).target = t.getD s.target from ht)] at hx
      cases hx
    · obtain ⟨x, hx⟩ := ha a h1
      rw [show (draftCheckers consts).lib.assume a = some x from hx] at h2
      cases h2
    · obtain ⟨p, hm, rfl⟩ := List.mem_map.1 h1
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨rd, h3, h4⟩ := hs p hm
        have := (Assist.statementDefined_iff (draftCheckers consts) (t.getD s.target)
          (⟨p.id, p.kind, (Spec.refOf consts p.statement).2,
            p.assumptions.map (Spec.refOf consts)⟩ : PropSpec)).2 ⟨rd, h3, h4.trans ht⟩
        simp [this] at h2
      · have : p.id = Spec.normalExecutionId := by
          unfold Spec.System.runProposition at hm
          cases hh : s.propositions.head? with
          | none => simp [hh] at hm
          | some q => simp [hh] at hm; rw [hm]
        simp [PropSpec.key, this]

/-- 題名: 製品の下書き検査は、命題も前提もまだ無い下書きに、識別子の問題が無ければ、問題を挙げない

**A draft without any proposition passes the check of the product** when the target and the
identifiers of its requirements are in order.

変数:
* `consts` — 読み取った定数の一覧
* `d` — 要件体系の識別値
* `s` — 条件を言葉だけで書いた下書き -/
theorem draft_words_only_ok (consts : List Spec.ConstInfo) (d : Digest) (s : Spec.System)
    (hp : s.propositions = []) (ha : s.commonAssumptions = []) (ht : s.target ≠ "")
    (hid : ∀ r ∈ s.requirements, r.id ≠ "" ∧ r.id ≠ Spec.normalExecutionId)
    (hn : (s.requirements.map (·.id)).Nodup) : draftProblems consts d s none = [] := by
  have hall : s.allPropositions = [] := Spec.System.allPropositions_nil s hp
  have hdup : Spec.duplicates (s.requirements.map (·.id)) = [] := by
    have : ((s.requirements.map (·.id)).filter fun x =>
        decide (1 < (s.requirements.map (·.id)).count x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a _
      have := List.nodup_iff_count.1 hn a
      simp; omega
    simp [Spec.duplicates, this]
  refine (draftProblems_nil_iff consts d s none).2 ⟨?_, ?_, rfl, ?_, ?_⟩
  · have h1 : (s.requirements.any (·.id == "")) = false := by
      rw [List.any_eq_false]; intro r hr; simpa using (hid r hr).1
    have h2 : (s.requirements.any (·.id == Spec.normalExecutionId)) = false := by
      rw [List.any_eq_false]; intro r hr; simpa using (hid r hr).2
    simp [Spec.System.problems, ht, h1, h2, hdup, hp, Spec.System.statements, Spec.System.columnProblems,
      Spec.System.assumptions, ha, show Spec.duplicates ([] : List (String × ObligationKind)) = [] from rfl]
  · constructor <;> simp [Spec.System.identity, hall, ha, SpecIdentity.allAssumptions]
  · simp [Spec.System.identity, hall, ha, SpecIdentity.allAssumptions]
  · simp [hp]

/-- 題名: 下書きの検査が終了コード 0 で終わるのは、問題が 1 件も無いとき、かつそのときに限る

変数:
* `consts` — 読み取った定数の一覧
* `d` — 要件体系の識別値
* `s` — 要件の下書き
* `t` — コマンドラインで指定した対象 -/
theorem draftOutcome_zero (consts : List Spec.ConstInfo) (d : Digest) (s : Spec.System)
    (t : Option String) :
    Cli.exitCode (draftOutcome consts d s t) = 0 ↔ draftProblems consts d s t = [] := by
  unfold draftOutcome
  cases draftProblems consts d s t <;> simp [Cli.exitCode, Cli.Outcome.exitClass, ExitClass.code]

/-- 題名: 証明の検査が終了コード 0 で終わるのは、実行に異常が無く、証拠の書き方に問題が無く、どの証拠も受け入れられる証明であるとき、かつそのときに限る

**The check of proofs of the product ends with 0 exactly for acceptable evidence.** A list
without any evidence has no problem either.

変数:
* `i` — 検証の入力
* `ev` — 依頼の証拠 -/
theorem proofOutcome_zero (i : Input) : Cli.exitCode (proofOutcome i) = 0 ↔
    fault i = none ∧ Spec.evidenceProblems i.consts i.system i.evidence = [] ∧
      ∀ ev ∈ (request i).evidence,
        Assist.Acceptable (checkers i (libOf i.consts)) (.pipeline (request i)) (.proof ev) := by
  unfold proofOutcome
  cases hf : fault i with
  | some o => simp [fault_exit i o hf]
  | none =>
    simp only [true_and]
    have : ∀ n, Cli.exitCode (.checked n) = 0 ↔ n = 0 := by
      intro n; cases n <;> simp [Cli.exitCode, Cli.Outcome.exitClass, ExitClass.code]
    rw [this, Nat.add_eq_zero_iff, List.length_eq_zero_iff, List.length_eq_zero_iff,
      List.flatMap_eq_nil_iff]
    simp only [Assist.proofProblems_nil_iff]

/-! ## The requirement system of the target -/

/-- **The requirement system a run is about**: the one for the named target among those the
project states. None or more than one for the target is an error.

意味: プロジェクトが挙げた要件体系の中から、指定された対象のものを選ぶ。対象のものが 1 つも無いとき、2 つ以上
あるときは、理由の文を返して断る。 -/
def systemFor (target : String) (systems : List Spec.System) (constant : String) :
    Except String Spec.System :=
  match systems.filter (·.target == target) with
  | [s] => .ok s
  | [] => .error ("the constant " ++ constant ++ " states no requirement system for the target " ++ target)
  | _ => .error ("the constant " ++ constant ++ " states more than one requirement system for the target " ++ target)

/-- 題名: 対象の要件体系が選ばれるのは、その対象の要件体系がちょうど 1 つのとき、かつそのときに限り、選ばれるのはその 1 つである

**One requirement system per target**: with none or with two for the target, none is chosen.

変数:
* `t` — 指定された対象
* `ss` — プロジェクトが挙げた要件体系
* `c` — それを挙げた定数の名前
* `s` — 選ばれた要件体系 -/
theorem systemFor_unique (t : String) (ss : List Spec.System) (c : String) :
    ((∃ s, systemFor t ss c = .ok s) ↔ (ss.filter (·.target == t)).length = 1) ∧
      ∀ s, systemFor t ss c = .ok s → s ∈ ss ∧ s.target = t ∧ ∀ s' ∈ ss, s'.target = t → s' = s := by
  unfold systemFor
  cases h : ss.filter (·.target == t) with
  | nil => simp
  | cons a l =>
    cases l with
    | cons b l => simp
    | nil =>
      refine ⟨by simp, fun s hs => ?_⟩
      cases hs
      have hm : ∀ x, x ∈ ss.filter (·.target == t) ↔ x = a := by simp [h]
      have ha := List.mem_filter.1 ((hm a).2 rfl)
      exact ⟨ha.1, by simpa using ha.2,
        fun s' h1 h2 => (hm s').1 (List.mem_filter.2 ⟨h1, by simp [h2]⟩)⟩

/-- 意味: 挙げた要件体系のうち、2 つ以上の要件体系が同じ対象を持つとき、その対象の名前の一覧。 -/
def repeatedTargets (ss : List Spec.System) : List String :=
  (ss.map (·.target)).eraseDups.filter fun t => 1 < (ss.map (·.target)).count t

/-- **The problems of the drafts a check is about**: a target with more than one requirement
system, and the problems of each draft (`draftProblems`). Every draft comes with the facts
read for it.

意味: 下書きの検査（`flowtract check --artifact requirement`）が、検査する要件体系の全体について挙げる問題。
同じ対象の要件体系が 2 つ以上あることと、要件体系ごとの問題である。 -/
def draftSetProblems (target : Option String)
    (ds : List (Spec.System × List Spec.ConstInfo × Digest)) : List String :=
  (repeatedTargets (ds.map (·.1))).map (fun t =>
      "more than one requirement system is stated for the target " ++ t ++
        "; a target has exactly one: merge their requirements into one system") ++
    ds.flatMap fun d => (draftProblems d.2.1 d.2.2 d.1 target).map fun p => d.1.target ++ ": " ++ p

/-- 題名: 下書きの検査に問題が無いのは、同じ対象の要件体系が 2 つ無く、どの要件体系にも問題が無いとき、かつそのときに限る

変数:
* `target` — 指定された対象（あれば）
* `ds` — 検査する要件体系と、それぞれについて読み取った定数の一覧と識別値の組
* `d` — そのうちの 1 組 -/
theorem draftSetProblems_nil_iff (target : Option String)
    (ds : List (Spec.System × List Spec.ConstInfo × Digest)) :
    draftSetProblems target ds = [] ↔
      (ds.map (·.1.target)).Nodup ∧ ∀ d ∈ ds, draftProblems d.2.1 d.2.2 d.1 target = [] := by
  have h : repeatedTargets (ds.map (·.1)) = [] ↔ (ds.map (·.1.target)).Nodup := by
    unfold repeatedTargets
    rw [List.filter_eq_nil_iff, List.nodup_iff_count, List.map_map]
    simp only [List.mem_eraseDups, decide_eq_true_eq, Nat.not_lt]
    constructor
    · intro h t
      by_cases ht : t ∈ ds.map (·.1.target)
      · exact h t ht
      · rw [List.count_eq_zero.2 ht]; exact Nat.zero_le 1
    · intro h t _; exact h t
  simp only [draftSetProblems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.flatMap_eq_nil_iff, h]

/-! ## The evidence of a run -/

/-- 題名: 検証が成立したなら、どの命題にも、今回の目標を証明し、依存する公理が propext・Classical.choice・Quot.sound だけの定理がある

**Exit code 0 rests on proofs whose recorded axioms are the three allowed ones.**

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `p` — 検証が判定する命題
* `used` — 証明が使う前提
* `en` — 証拠と事実の組
* `f` — その事実
* `a` — 定理が依存する公理 -/
theorem established_axioms (i : Input) (L : ReqLib) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ used, ∃ en ∈ entries i,
      en.goal = some (genGoal i.spec i.impl.version p used) ∧ en.proofAccepted = true ∧
      ∃ f, en.fact = some f ∧ ∀ a ∈ f.proof.axioms, a ∈ allowedAxioms := by
  intro p hp
  obtain ⟨used, _, ⟨en, hen, hg, hacc, hcl⟩, _⟩ := established_accepted i L h p hp
  refine ⟨used, en, hen, hg, hacc, ?_⟩
  cases hf : en.fact with
  | none => simp [Entry.proofClean, hf] at hcl
  | some f =>
    refine ⟨f, rfl, ?_⟩
    simpa [Entry.proofClean, hf, TheoremFact.clean, List.all_eq_true] using hcl

/-- **The kernel's answers about the satisfiability theorems of an item of evidence are
right**: what it accepted is the certified goal it was asked about.

意味: 証拠 1 件の、前提が同時に成り立ちうることの定理についてのカーネルの答えが正しいこと。受理した
定理について、問うた目標（木で述べた充足可能性の目標）が成り立つ。`Entry.ProofHolds` の、充足可能性の
定理についてのもの。 -/
def Entry.WitnessHolds (i : Input) (L : ReqLib) (en : Entry) : Prop :=
  ∀ f x, en.fact = some f → en.expected = some x →
    (f.witness.accepted x.witness = true → f.witness.clean = true →
      x.witness.Certified i.consts L i.model.toTree) ∧
    (∀ w t, f.usedWitness = some w → x.usedWitness = some t → w.accepted t = true →
      w.clean = true → t.Certified i.consts L i.model.toTree)

/-- 題名: 終了コード 0 のとき、どの命題でも、明示された前提とスキーマの前提を同時に満たす入力がある（受理された事実が正しいという仮定のもとで）

**An established verification is not vacuous**: for every proposition, the one of normal
execution included, some input satisfies the declared schemas and every assumption stated for
the proposition. This holds for closures with logical views, too.

変数:
* `i` — 検証の入力
* `L` — プロジェクトの実際の定義のライブラリ
* `en` — 証拠と事実の組
* `p` — 検証が判定する命題
* `user` — その命題に、名前で挙げて明示された前提の参照
* `as` — その前提の定義 -/
theorem established_satisfiable (i : Input) (L : ReqLib)
    (hwit : ∀ en ∈ entries i, en.WitnessHolds i L)
    (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ (user : AssumptionSet) (as : List AssumptionDef),
      i.spec.statedFor p = i.premises ++ user ∧ user.map L.assume = as.map some ∧
        satGoal i.model as := by
  intro p hp
  obtain ⟨-, -, -, d, en, hen, hw⟩ := established_accepted i L h p hp
  have hW := hwit en hen
  simp only [entries, List.mem_map] at hen
  obtain ⟨⟨e, k⟩, -, rfl⟩ := hen
  simp only [Entry.witnesses, Bool.and_eq_true, Option.isNone_iff_eq_none] at hw
  obtain ⟨hcx, hw⟩ := hw
  cases hf : (i.facts[k]?).join with
  | none => simp [hf] at hw
  | some f =>
    cases hx : expected i.system e with
    | none => simp [hf, hx] at hw
    | some x =>
      obtain ⟨h1, h2⟩ := hW f x hf hx
      have hx' := hx
      simp only [expected, hcx, Option.map_eq_some_iff] at hx'
      obtain ⟨sp, hsp, rfl⟩ := hx'
      simp only [hf, hx, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
      rcases hw with ⟨⟨⟨hst, -⟩, hacc⟩, hcl⟩ | ⟨hu, hw⟩
      · obtain ⟨ds, hds, hg⟩ := h1 hacc hcl
        refine ⟨_, ds, ?_, hds, (certSat_iff _ _).1 hg⟩
        rw [propOf_propositionOf, hsp] at hst
        simp only [Option.map_some, Option.some.injEq] at hst
        rw [← hst]
        simp [SpecIdentity.statedFor, Input.spec, Spec.System.identity]
      · cases huw : f.usedWitness with
        | none => simp [huw] at hw
        | some w =>
          cases hew : e.usedWitness with
          | none => simp [huw, hew] at hw
          | some t =>
            simp only [huw, hew, Option.map_some, Bool.and_eq_true] at hw
            obtain ⟨ds, hds, hg⟩ := h2 w (.sat e.used) huw (by simp [hew]) hw.1.2 hw.2
            exact ⟨_, ds, hu.symm, hds, (certSat_iff _ _).1 hg⟩

private theorem key_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', hab.symm⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨a, ha', hab⟩) hn.1
    · exact key_inj hn.2 ha' hb' hab

/-- 題名: 命題の識別に重複が無ければ、製品の実行では、宣言した目標の違いを理由に「使われなかった」と挙がる証拠は無い

**No evidence of a run declares a goal of its own**, so the list of evidence declared for
another goal is empty. What a theorem proves is asked of the kernel, not read from a record.

変数:
* `i` — 検証の入力 -/
theorem unused_nil (i : Input) (hk : (i.spec.propositions.map (·.key)).Nodup) :
    unusedEvidence (request i) = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun u hu => ?_
  obtain ⟨p, hp, e, he, hke, _, _, _, _, hm, _⟩ :=
    unused_sound (checkers i (libOf i.consts)) (request i) u hu
  simp only [request, List.mem_map] at he hp hm
  obtain ⟨en, hen, rfl⟩ := he
  simp only [entries, List.mem_map] at hen
  obtain ⟨⟨ev, k⟩, _, rfl⟩ := hen
  have hke' : (ev.proposition, ev.kind) = p.key := hke
  have hfind : i.propOf ev = some p := by
    unfold Input.propOf
    cases hf : i.spec.propositions.find? (fun p => p.key == (ev.proposition, ev.kind)) with
    | none => exact absurd (List.find?_eq_none.1 hf p hp) (by simp [hke'])
    | some q =>
      have hq := List.mem_of_find?_eq_some hf
      have hq2 := List.find?_some hf
      simp only [beq_iff_eq] at hq2
      rw [key_inj hk hq hp (hq2.trans hke')]
  revert hm
  simp only [declaredGoalMismatch, Entry.toEvidence, hfind, Input.goalRefs]
  by_cases hc : ev.counterexample.isSome = true <;> simp [hc]

/-- 題名: 製品の検査器は、前提の集合が矛盾するという答えを返さない

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `S` — 前提の集合
* `a` — 証拠に添えられたもの -/
theorem satResult_run (i : Input) (L : ReqLib) (S : AssumptionSet) (a : SatArtifact) :
    satResult (checkers i L) S a ≠ .contradictory := by
  cases a <;> simp [satResult, checkers] <;> split <;> simp

/-- 題名: 製品の実行では、判定が「前提の矛盾」になる証拠は無い

**No run gives the verdict "the assumptions contradict each other"**: the evidence of a
project has no place for such a proof. Assumptions that cannot hold together show as a
missing witness, and the proposition stays not proved.

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `p` — 仕様の命題 -/
theorem run_no_invalid (i : Input) (L : ReqLib) (p : PropSpec) :
    ¬ HasVerdict (checkers i L) (request i) p .invalidAssumptions := by
  rintro ⟨e, _, _, h⟩
  have h1 := satResult_run i L ((request i).spec.statedFor p) e.statedSat
  have h2 := satResult_run i L e.artifact.used e.usedSat
  unfold evidenceVerdict at h
  cases ha : e.artifact <;> simp only [ha, observeWith, Artifact.used] at h h2 <;>
    simp only [classify] at h <;> (repeat' split at h) <;> simp_all

/-- 題名: 製品の実行では、命題の未証明の理由に「前提の矛盾」が挙がることは無い

**A run never reports that the assumptions contradict each other.** When no proof is
accepted together with a satisfiability witness, the reason printed is that no proof was
accepted, never that the assumptions were shown to be contradictory: the product has no
evidence that shows a contradiction, so failing to show that the assumptions can hold
together is never worded as their contradiction.

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `p` — 仕様の命題 -/
theorem run_reasons_no_contradiction (i : Input) (L : ReqLib) (p : PropSpec) :
    NotProvedReason.invalidAssumptions ∉ rowReasons (checkers i L) (request i) p := by
  have hn := run_no_invalid i L p
  intro h
  unfold rowReasons rowOutcome at h
  cases hpre : propositionPrecheck (checkers i L) (request i) p with
  | some x =>
    simp only [hpre, List.mem_singleton] at h
    subst h
    simp only [propositionPrecheck] at hpre
    repeat' split at hpre
    all_goals simp_all
  | none =>
    simp only [hpre] at h
    by_cases ha : HasAnomaly (checkers i L) (request i) p
    · simp only [ha, ↓reduceIte, List.mem_singleton] at h
      cases h
    · simp only [ha, ↓reduceIte] at h
      by_cases hp : HasVerdict (checkers i L) (request i) p .proved
      · simp only [hp, ↓reduceIte] at h
        by_cases hi : HasVerdict (checkers i L) (request i) p .invalidAssumptions
        · exact hn hi
        · simp only [hi, ↓reduceIte] at h
          by_cases ho : outputColumnsOk (checkers i L) (request i) p = true
          · simp [ho] at h
          · simp [ho] at h
      · simp only [hp, ↓reduceIte] at h
        by_cases hr : HasVerdict (checkers i L) (request i) p .refuted
        · simp [hr] at h
        · simp only [hr, ↓reduceIte] at h
          by_cases he : (attemptsOf (request i) p).isEmpty = true
          · simp [he] at h
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨e, he, hr⟩ := List.mem_filterMap.1 h
            simp only [attemptsOf, List.mem_filter, beq_iff_eq] at he
            apply hn
            refine ⟨e, he.1, he.2, ?_⟩
            cases hv : evidenceVerdict (checkers i L) (request i).spec (request i).impl.version p e <;>
              simp_all [Verdict.reason]

/-- 題名: 製品の実行では、前提の充足可能性についての食い違いは起こらない

**No run has an anomaly about the satisfiability of assumptions**: the product accepts no
proof that assumptions contradict each other, so there is nothing for a witness to
contradict.

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `p` — 仕様の命題 -/
theorem run_no_satConflict (i : Input) (L : ReqLib) (p : PropSpec) :
    ¬ HasSatConflict (checkers i L) (request i) p := by
  have hs : ∀ (q : PropSpec) (e : ProofEvidence),
      statedSatOf (checkers i L) (request i).spec (request i).impl.version q e ≠ .contradictory ∧
      usedSatOf (checkers i L) (request i).spec (request i).impl.version q e ≠ .contradictory := by
    intro q e
    have h1 := satResult_run i L ((request i).spec.statedFor q) e.statedSat
    have h2 := satResult_run i L e.artifact.used e.usedSat
    unfold statedSatOf usedSatOf observeWith
    cases ha : e.artifact <;> simp only [ha, Artifact.used] at h2 <;>
      simp only [Observation.statedSat, Observation.usedSat] <;> (repeat' split) <;> simp_all
  have hc : ∀ q e S, ¬ CarriesSat (checkers i L) (request i) q e S .contradictory := by
    rintro q e S (⟨_, h⟩ | ⟨_, h⟩)
    · exact (hs q e).1 h
    · exact (hs q e).2 h
  rintro ⟨⟨e, _, _, S, _, (⟨_, q, _, ⟨e', _, _, C, _, _, hC⟩, _⟩ | ⟨hC, _⟩)⟩, _⟩
  · exact hc _ _ _ hC
  · exact hc _ _ _ hC

/-- 題名: 製品の実行で、命題に技術的な異常があるのは、検査を通った証明と確認済みの反例の両方があるとき、かつそのときに限る

**In a run the only anomaly is a checked proof next to a confirmed counterexample** of the
same proposition. The other kind the definitions know, a witness of a set of assumptions next
to a proof that a part of it is contradictory, cannot occur, because no such proof is
accepted (`run_no_satConflict`).

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `p` — 仕様の命題 -/
theorem run_anomaly_iff (i : Input) (L : ReqLib) (p : PropSpec) :
    HasAnomaly (checkers i L) (request i) p ↔ HasConflict (checkers i L) (request i) p :=
  ⟨fun h => h.resolve_right (run_no_satConflict i L p), Or.inl⟩

/-- 題名: 製品の実行で、報告に至った要件検証の終了コードが 5 になるのは、ある命題に検査を通った証明と確認済みの反例の両方があるとき、かつそのときに限る

**On the product path, exit code 5 of a verification that reached its report means exactly
that some proposition has a checked proof and a confirmed counterexample.**

変数:
* `i` — 検証の入力
* `L` — 証拠が名指す定理を引く先 -/
theorem run_exit_five_iff (i : Input) (L : ReqLib) :
    Cli.exitCode (Cli.verifyOutcome (checkers i L) (request i)) = 5 ↔
      ∃ p ∈ (request i).spec.propositions, HasConflict (checkers i L) (request i) p := by
  rw [Cli.exit_verify_five_iff]
  simp only [run_anomaly_iff]

/-- 題名: 証明と証拠についての事実を差し替えても、検証する仕様・実装・対象と、証明目標のモデルは変わらない

**What has to be proved does not depend on the proofs given.** This holds by the form of the
definitions: the request takes nothing but its evidence from them.

変数:
* `i` — 検証の入力
* `es` — 別の証拠の一覧
* `fs` — それについての事実 -/
theorem evidence_keeps_question (i : Input) (es : List Spec.Evidence)
    (fs : List (Option EvidenceFact)) :
    (request { i with evidence := es, facts := fs }).spec = (request i).spec ∧
    (request { i with evidence := es, facts := fs }).impl = (request i).impl ∧
    (request { i with evidence := es, facts := fs }).target = (request i).target ∧
    ({ i with evidence := es, facts := fs } : Input).model = i.model := ⟨rfl, rfl, rfl, rfl⟩

/-- 題名: 証拠に求める定理の形は、事後条件の命題なら事後条件の目標かその反例、成功の保証の命題なら成功か正常実行の目標かその反例であり、両者は重ならない

**The theorem asked for a postcondition is never the one asked for a success proposition.**

変数:
* `s` — 要件体系
* `e` — 証拠
* `p` — 証拠が指す命題
* `x` — その証拠に求める目標
* `st` — 要件の文の定数
* `as` — 前提の定数の並び
* `c` — 反例のデータの定数 -/
theorem expected_kind (s : Spec.System) (e : Spec.Evidence) (p : Spec.Proposition) (x : Expected)
    (hp : propositionOf s e = some p) (hx : expected s e = some x) :
    (p.kind = .post → (∃ st as, x.proof = .post st as) ∨ ∃ st as c, x.proof = .postRefutes st as c) ∧
    (p.kind = .success → (∃ st as, x.proof = .success st as) ∨ (∃ as, x.proof = .run as) ∨
      ∃ as c, x.proof = .runRefutes as c) := by
  simp only [expected, hp, Option.map_some, Option.some.injEq] at hx
  subst hx
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hr : isRun p = false := by simp [isRun, hk]
    cases e.counterexample with
    | none => exact .inl ⟨p.statement, e.used, by simp [hr, hk]⟩
    | some c => exact .inr ⟨_, _, c, by simp [hk]; exact ⟨rfl, rfl⟩⟩
  · cases e.counterexample with
    | none =>
      cases hr : isRun p with
      | true => exact .inr (.inl ⟨e.used, by simp⟩)
      | false => exact .inl ⟨p.statement, e.used, by simp [hk]⟩
    | some c => exact .inr (.inr ⟨_, c, by simp [hk]; rfl⟩)

/-- 題名: 検証が成立したなら、要件体系のどの命題にも、その命題への証拠で「証明済み」と判定されたものがあり、その命題への反例は 1 つも確認されていない

**Nothing of the requirement system is left out**: exit code 0 gives a proved item of
evidence for every proposition as it was read — its identifier, kind, statement and
assumptions —, the proposition of normal execution included.

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `p` — 要件体系の命題（作成者の命題と、正常実行の命題）
* `q` — 検証が判定する形にしたその命題 -/
theorem established_every_proposition (i : Input) (L : ReqLib)
    (h : Cli.exitCode (outcomeWith i L) = 0) :
    ∀ p ∈ i.system.allPropositions, ∃ q ∈ i.spec.propositions,
      q = ⟨p.id, p.kind, (Spec.refOf i.consts p.statement).2,
        p.assumptions.map (Spec.refOf i.consts)⟩ ∧
      HasVerdict (checkers i L) (request i) q .proved ∧
      ¬ HasVerdict (checkers i L) (request i) q .refuted := by
  intro p hp
  have hq := List.mem_map_of_mem (f := fun p : Spec.Proposition =>
    (⟨p.id, p.kind, (Spec.refOf i.consts p.statement).2,
      p.assumptions.map (Spec.refOf i.consts)⟩ : PropSpec)) hp
  have hv := (verify_iff _ _).1 (outcome_zero i L h)
  have ho := (provedNoConflict_hasVerdict _ _ _).1 (hv.obligations _ hq)
  exact ⟨_, hq, rfl, ho.1, ho.2.1⟩

/-- What is established about the last item of evidence when one is added to a run.

意味: 検証の入力 `i` の証拠の最後に、証拠 1 件 `e` と、それについての事実 `f` を足した入力。 -/
def Input.add (i : Input) (e : Spec.Evidence) (f : Option EvidenceFact) : Input :=
  { i with evidence := i.evidence ++ [e], facts := i.facts ++ [f] }

private theorem entries_add (i : Input) (e : Spec.Evidence) (f : Option EvidenceFact)
    (hl : i.facts.length = i.evidence.length) :
    ∃ en : Entry, en.evidence = e ∧ en.fact = f ∧ entries (i.add e f) = entries i ++ [en] := by
  refine ⟨{ evidence := e, fact := f, expected := expected i.system e
            goal := (i.propOf e).map fun p => genGoal i.spec i.impl.version p (i.goalRefs e p)
            stated := (i.propOf e).map i.spec.statedFor, used := i.usedRefs e }, rfl, rfl, ?_⟩
  unfold entries Input.add
  simp only [List.zipIdx_append, List.map_append, List.zipIdx_cons, List.zipIdx_nil,
    List.map_cons, List.map_nil]
  congr 1
  · refine List.map_congr_left fun x hx => ?_
    have hk : x.2 < i.facts.length := by
      have := List.snd_lt_of_mem_zipIdx hx
      omega
    simp only [List.getElem?_append_left hk]
    rfl
  · simp [← hl]
    exact ⟨rfl, rfl, rfl⟩

/-- 題名: 成立する検証に、反例でない証拠を 1 件足しても、検証は成立したままである

**A proof that proves nothing of this run does no harm.** To a run that ends with exit code 0
one more item of evidence is added: for a proposition of the system, not a counterexample, for
instance a theorem written for an earlier implementation. If nothing ends the run before its
report (`fault`: the check did not fail, its assumptions have names of their own), the run
still ends with 0. The theorem of the added item must not be one the run already counts and
depend on an axiom that is not allowed: the same theorem has the same axioms, so this cannot
happen with true facts.

変数:
* `i` — 成立した検証の入力
* `L` — ライブラリ
* `e` — 足す証拠。例: 直す前の SQL について書いた証明
* `f` — その証拠について確かめた事実。例: 今回の目標とは一致しない
* `en` — もとの検証の証拠
* `g` — 足す証拠についての事実 -/
theorem extra_proof_no_harm (i : Input) (L : ReqLib) (e : Spec.Evidence) (f : Option EvidenceFact)
    (hl : i.facts.length = i.evidence.length)
    (h : Cli.exitCode (outcomeWith i L) = 0)
    (hk : ∃ p ∈ i.system.allPropositions, p.id = e.proposition ∧ p.kind = e.kind)
    (hcx : e.counterexample = none)
    (hd : (∃ g, f = some g ∧ g.proof.clean = true) ∨
      ∀ en ∈ entries i, en.proofDigest ≠ (f.map (·.proof.digest)).getD "")
    (hf : fault (i.add e f) = none) :
    Cli.exitCode (outcomeWith (i.add e f) L) = 0 := by
  obtain ⟨new, hne, hnf, hent⟩ := entries_add i e f hl
  have hv := (verify_iff _ _).1 (outcome_zero i L h)
  have hev : (request (i.add e f)).evidence =
      (request i).evidence ++ [Entry.toEvidence i new] := by
    show (entries (i.add e f)).map (Entry.toEvidence (i.add e f)) = _
    rw [hent, List.map_append]
    rfl
  have hnr : new.refutes = false := by simp [Entry.refutes, hne, hcx]
  have hker : ∀ g prf, (checkers i L).kernel g prf = true →
      (checkers (i.add e f) L).kernel g prf = true := by
    intro g prf hk
    simp only [checkers, hent, List.any_append, Bool.or_eq_true] at hk ⊢
    exact .inl hk
  have hsat : ∀ as d, (checkers i L).satWitness as d = true →
      (checkers (i.add e f) L).satWitness as d = true := by
    intro as d hk
    simp only [checkers, hent, List.any_append, Bool.or_eq_true] at hk ⊢
    exact .inl hk
  have hcex : ∀ g w, (checkers (i.add e f) L).counterexample g w =
      (checkers i L).counterexample g w := by
    intro g w
    simp [checkers, hent, hnr]
  have haud : ∀ en ∈ entries i, (checkers i L).audit en.proofDigest = true →
      (checkers (i.add e f) L).audit en.proofDigest = true := by
    intro en hen ha
    simp only [checkers, hent, List.any_append, List.all_append, Bool.and_eq_true,
      Bool.or_eq_true] at ha ⊢
    refine ⟨.inl ha.1, ha.2, ?_⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, bne_iff_ne]
    rcases hd with ⟨g, rfl, hg⟩ | hd
    · exact .inr (by simp [Entry.proofClean, hnf, hg])
    · exact .inl fun he => hd en hen (he.symm.trans (by simp [Entry.proofDigest, hnf]))
  unfold outcomeWith
  rw [hf]
  refine (Cli.exit_verify _ _).2 ((verify_iff _ _).2 ?_)
  refine ⟨hv.wellFormed, hv.target, hv.specification, hv.nonempty, ?_, ?_, hv.version, hv.support,
    hv.types, hv.columns, ?_⟩
  · intro x hx
    rw [hev] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hv.bindings x hx
    · rw [List.mem_singleton.1 hx]; rfl
  · intro x hx
    rw [hev] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hv.matched x hx
    · obtain ⟨p, hp, h1, h2⟩ := hk
      rw [List.mem_singleton.1 hx]
      refine ⟨_, List.mem_map_of_mem hp, ?_⟩
      simp [Entry.toEvidence, PropSpec.key, hne, h1, h2]
  · intro p hp
    obtain ⟨⟨x, hx, hxk, hxp⟩, hno⟩ := hv.obligations p hp
    refine ⟨⟨x, by rw [hev]; exact List.mem_append_left _ hx, hxk, ?_⟩, ?_⟩
    · obtain ⟨en, hen, rfl⟩ := List.mem_map.1 hx
      obtain ⟨prf, used, ha, hg, h1, h2, h3, d, h4, h5⟩ := observeWith_proved hxp
      have hprf : prf = en.proofDigest := by
        simp only [Entry.toEvidence] at ha
        split at ha
        · cases ha
        · cases ha; rfl
      subst hprf
      have hu : satResult (checkers (i.add e f) L) used (Entry.toEvidence i en).usedSat ≠
          .contradictory := satResult_run _ _ _ _
      show classify (observeWith (checkers (i.add e f) L) (i.spec.statedFor p)
        (genGoal i.spec i.impl.version p) _ _ _ _) = .proved
      refine (classify_proved_iff _).2 ⟨satResult (checkers (i.add e f) L) used
        (Entry.toEvidence i en).usedSat, ?_, hu⟩
      rw [ha, h4, hg]
      have h5' := hsat _ _ h5
      have h1' := hker _ _ h1
      simp only [observeWith, satResult, Observation.proof.injEq, Bool.and_eq_true, beq_iff_eq]
      exact ⟨rfl, ⟨h1', haud en hen h2⟩, h3, ite_eq_left h5', trivial⟩
    · intro y hy hyk
      refine ⟨fun hr => ?_, fun hi => run_no_invalid (i.add e f) L p
        ⟨y, hy, by simpa using hyk, hi⟩⟩
      obtain ⟨w, ha, hc⟩ := observeWith_refuted hr
      rw [hev] at hy
      rcases List.mem_append.1 hy with hy | hy
      · refine (hno y hy hyk).1 ?_
        rw [hcex] at hc
        have hr' := (classify_refuted_iff _).1 hr
        rw [ha] at hr'
        simp only [observeWith, Observation.counterexample.injEq, Bool.and_eq_true] at hr'
        refine (classify_refuted_iff _).2 ?_
        rw [ha]
        simp only [observeWith, Observation.counterexample.injEq, Bool.and_eq_true]
        exact ⟨hr'.1, hc⟩
      · rw [List.mem_singleton.1 hy] at ha
        simp [Entry.toEvidence, hne, hcx] at ha

/-! ## Ends of a run -/

/-- 題名: 検査そのものが失敗した実行は、終了コード 5 で終わり、報告を持たない

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `d` — 失敗の理由
* `r` — 報告 -/
theorem checkFailure_exit (i : Input) (L : ReqLib) (d : String) (h : checkFailure i = some d) :
    Cli.exitCode (outcomeWith i L) = 5 ∧ ∀ r, outcomeWith i L ≠ .verified r := by
  simp [outcomeWith, fault, h, Cli.exitCode, Cli.Outcome.exitClass, ExitClass.code]

/-- 題名: モデル・要件体系・証拠のどれかの読み取りをカーネルが確かめなければ、終了コード 5 で終わり、報告を持たない

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `r` — 報告 -/
theorem uncertified_exit (i : Input) (L : ReqLib) (h : i.certificates ≠ ⟨.yes, .yes, .yes⟩) :
    Cli.exitCode (outcomeWith i L) = 5 ∧ ∀ r, outcomeWith i L ≠ .verified r := by
  have hc : certificateFailure i.certificates ≠ none := by
    intro hn; apply h
    rcases hi : i.certificates with ⟨m, s, e⟩
    rw [hi] at hn
    cases m <;> cases s <;> cases e <;> simp [certificateFailure, Option.orElse] at hn ⊢
  unfold outcomeWith fault
  cases checkFailure i with
  | some d => simp [Cli.exitCode, Cli.Outcome.exitClass, ExitClass.code]
  | none =>
    cases hd : certificateFailure i.certificates with
    | none => exact absurd hd hc
    | some d => simp [Cli.exitCode, Cli.Outcome.exitClass, ExitClass.code]

/-- 題名: 製品の検証が終了コード 1 で終わるのは、報告の前に終わる事情が無く、報告が「成立しない」のとき、かつそのときに限る

変数:
* `i` — 検証の入力
* `L` — ライブラリ -/
theorem outcome_one (i : Input) (L : ReqLib) : Cli.exitCode (outcomeWith i L) = 1 ↔
    fault i = none ∧ Cli.exitCode (Cli.verifyOutcome (checkers i L) (request i)) = 1 := by
  unfold outcomeWith
  cases hf : fault i with
  | none => simp
  | some o =>
    unfold fault at hf
    (repeat' split at hf) <;> cases hf <;> simp [Cli.exitCode, Cli.Outcome.exitClass, ExitClass.code]

/-- 題名: 反例が 1 つでも確認されていれば、検証は終了コード 0 で終わらない

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `en` — 確認された反例の証拠 -/
theorem confirmed_not_established (i : Input) (L : ReqLib) (en : Entry) (hen : en ∈ entries i)
    (hr : en.refutes = true) : Cli.exitCode (outcomeWith i L) ≠ 0 := by
  have hen' := hen
  simp only [entries, List.mem_map] at hen
  obtain ⟨⟨e, k⟩, -, rfl⟩ := hen
  simp only [Entry.refutes, Bool.and_eq_true] at hr
  obtain ⟨hc, hm⟩ := hr
  cases hx : expected i.system e with
  | none => rw [hx] at hm; split at hm <;> simp_all
  | some x =>
    simp only [expected, Option.map_eq_some_iff] at hx
    obtain ⟨sp, hsp, -⟩ := hx
    cases hp : i.propOf e with
    | none => rw [propOf_propositionOf, hsp] at hp; cases hp
    | some p =>
      have hf := hp
      simp only [Input.propOf] at hf
      have hkey := List.find?_some hf
      simp only [beq_iff_eq] at hkey
      refine counterexample_not_established i L p (List.mem_of_find?_eq_some hf) _ hen' hkey.symm ?_ ?_
      · simp [hp, Input.goalRefs, hc]
      · simp only [Entry.refutes, Bool.and_eq_true]; exact ⟨hc, hm⟩

/-- 題名: 事後条件・成功・正常実行・充足可能性のどの証明目標も、入力が宣言したスキーマに合い（REQUIRED の列に NULL が無いことを含む）、前提をすべて満たすことを条件に持つ

**Every goal has the schema premise.** The first three speak about every such input, the last
one says that there is one.

変数:
* `m` — 検証の対象のモデル
* `rd` — 要件の文
* `as` — 前提の並び
* `ctx` — 実行時の文脈
* `db` — 入力のデータベース
* `t` — 成功した実行の対象のテーブル
* `o` — 実行の結果 -/
theorem goals_input_premise (m : Model) (rd : ReqDef) (as : List AssumptionDef) :
    (postGoal m rd as ↔ ∀ ctx db, inputsConform m db → (∀ a ∈ as, a.holds db) →
      ∀ t, modelSem ctx m db (.success t) → rd.post db t) ∧
    (runGoal m as ↔ ∀ ctx db, inputsConform m db → (∀ a ∈ as, a.holds db) →
      (∃ t, modelSem ctx m db (.success t)) ∧ ∀ o, modelSem ctx m db o → ∃ t, o = .success t) ∧
    (successGoal m rd as ↔ runGoal m as) ∧
    (satGoal m as ↔ ∃ db, inputsConform m db ∧ ∀ a ∈ as, a.holds db) := by
  refine ⟨?_, ?_, successGoal_iff_runGoal m rd as, Iff.rfl⟩
  · simp only [postGoal, PartialCorrect, Admissible]
    exact ⟨fun h c db h1 h2 t ht => h c db t ⟨h1, h2⟩ ht, fun h c db t h1 ht => h c db h1.1 h1.2 t ht⟩
  · simp only [runGoal, TotalSuccess, Admissible]
    constructor
    · intro h c db h1 h2
      exact h c db ⟨h1, h2⟩
    · intro h c db h1
      exact h c db h1.1 h1.2

end Flowtract.Verify

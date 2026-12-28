import Flowtract.Verify.EndToEnd

/-!
# Flowtract.Verify.ReadingRight — what a run says about the project's own constants, and about a single row

`verified_schemas` says that the schemas of an established run are the ones the project declares. Here: the same of the
requirement systems and of the evidence; that both sides use one semantics; and that a single proposition reported as proved holds,
whatever the exit code of the run is.
-/

namespace Flowtract.Verify

/-- 題名: 終了コード 0 のとき、プロジェクトがビルドされた形式意味論とツールの形式意味論は、同じ識別値を持つ

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — ライブラリ -/
theorem established_same_semantics (i : Input) (L : Project) (h : Cli.exitCode (outcomeWith i L) = 0) :
    i.projectSemantics = i.toolSemantics := by
  obtain ⟨_, _, -, -, -, -, hsv, -⟩ := ((verify_iff _ _).1 (outcome_zero i L h)).version
  exact hsv

/-- 題名: 終了コード 0 のとき、検証した要件体系は、プロジェクトの定数にある要件体系の一つで、そのどの命題も、正常実行の命題とともに検証の対象に入っている。証拠の一覧も、プロジェクトの定数のものである（カーネルの答えが正しいという仮定のもとで）

**No proposition of the project's constant is lost by the reading.** The kernel is asked whether the constants of the project have the trees of the
values the program read; if its answers are right, the system the verification decides on is one of the constant, but for the texts shown to people.

述べていないこと: 要件体系の一覧から、名前を指定された対象のものを選ぶ処理。選んだものが、読み取った一覧の一つであることを仮定に置く。

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義
* `read` — プログラムが読み取った要件体系の一覧
* `systems`、`evidence` — プロジェクトの定数の値。例: `Shop.systems` と `Shop.evidence`
* `s` — 検証した要件体系の、プロジェクトの定数でのもの
* `p` — その命題 -/
theorem verified_systems (i : Input) (L : Project) (read systems : List Spec.System) (evidence : List Spec.Evidence)
    (hsel : i.system ∈ read)
    (hsys : i.certificates.systems = .yes → Spec.systemsTree systems = Spec.systemsTree read)
    (hev : i.certificates.evidence = .yes → Spec.evidenceTree evidence = Spec.evidenceTree i.evidence)
    (h : Cli.exitCode (outcomeWith i L) = 0) :
    evidence = i.evidence ∧ ∃ s ∈ systems, s.withoutDisplay = i.system.withoutDisplay ∧ s.target = i.system.target ∧
      i.spec = s.identity i.consts i.specDigest i.premises ∧
      ∀ p ∈ s.allPropositions, ∃ q ∈ i.spec.propositions, q.id = p.id ∧ q.kind = p.kind := by
  have hc := established_certified i L h
  refine ⟨Spec.evidenceTree_injective (hev (by rw [hc])), ?_⟩
  have hm : i.system.withoutDisplay ∈ systems.map Spec.System.withoutDisplay := by
    rw [Spec.systemsTree_injective (hsys (by rw [hc]))]
    exact List.mem_map_of_mem hsel
  obtain ⟨s, hs, e⟩ := List.mem_map.1 hm
  have hid : i.spec = s.identity i.consts i.specDigest i.premises := by
    rw [← Spec.System.withoutDisplay_identity, e, Spec.System.withoutDisplay_identity]; rfl
  refine ⟨s, hs, e, by show s.withoutDisplay.target = i.system.withoutDisplay.target; rw [e], hid, fun p hp => ?_⟩
  rw [hid]
  exact ⟨_, List.mem_map_of_mem hp, rfl, rfl⟩

/-- 題名: （カーネルの答えが正しいという仮定のもとで）結果が「証明済み」の命題は、検証の終了コードが何であっても、今回の形式モデルの上で、明示された前提のもとで成り立つ

**A row that says proved is right by itself**, also in a run that ends with another exit code because of other propositions.

変数:
* `i` — 検証の入力。例: `mart.valid_orders` の検証の入力
* `L` — プロジェクトの実際の定義
* `en` — 証拠と事実の組。例: 証明 `Shop.Proofs.amountsPositive` を挙げた証拠
* `p` — 結果が「証明済み」の命題。例: `R-01.positive`
* `user`、`as` — 証明が使う前提の参照と、その定義。例: なし
* `rd` — 命題の文の定義。例: 「金額はすべて正」 -/
theorem proved_row_holds (i : Input) (L : Project)
    (hproof : ∀ en ∈ entries i, en.proofAccepted = true → en.proofClean = true → en.ProofHolds i L)
    (p : PropSpec) (h : rowResult (checkers i L) (request i) p = .proved) :
    ∃ (user : AssumptionSet) (rd : ReqDef) (as : List AssumptionDef),
      (∀ a ∈ user, a ∈ i.spec.statedFor p) ∧ L.req p.statement = some rd ∧
      user.map L.assume = as.map (some ·.toPremise) ∧
      match p.kind with
      | .post => i.model.postGoal L.contracts rd as
      | .success => i.model.successGoal L.contracts rd as := by
  obtain ⟨-, -, ⟨rd0, hrd0, -⟩, -, ⟨⟨e', -, -, hpr⟩, -⟩, -⟩ := (rowResult_proved_iff _ _ p).1 h
  have hrd0' : L.req p.statement = some rd0 := hrd0
  obtain ⟨prf, used, -, -, hk, hau, hw, -⟩ := observeWith_proved hpr
  have hsub := withinStated_sub hw
  obtain ⟨en, hen, hg, hacc, hclean⟩ := kernel_accepted i L _ prf hk hau
  obtain ⟨x, hx, hcert⟩ := hproof en hen hacc hclean
  simp only [entries, List.mem_map] at hen
  obtain ⟨⟨e, k⟩, hek, rfl⟩ := hen
  have hcx : e.counterexample = none := by
    simp only [Entry.proofAccepted, Bool.and_eq_true, Option.isNone_iff_eq_none] at hacc
    exact hacc.1
  simp only [expected, hcx, Option.map_eq_some_iff] at hx
  obtain ⟨sp, hsp, rfl⟩ := hx
  simp only [propOf_propositionOf, hsp, Option.map_some, Option.some.injEq, genGoal,
    Goal.mk.injEq, Input.goalRefs, hcx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hg
  obtain ⟨hkind, -, -, hstmt, hused⟩ := hg
  have hmem : ∀ a ∈ e.used.map (Spec.refOf i.consts), a ∈ i.spec.statedFor p := fun a ha =>
    hsub a (by rw [← hused]; exact List.mem_append_right _ ha)
  cases hr : isRun sp with
  | true =>
    simp only [hr, ↓reduceIte, GoalTerm.Certified] at hcert
    obtain ⟨ds, hasm, hgoal⟩ := hcert
    have hk : sp.kind = .success := by
      simp only [isRun, Bool.and_eq_true, beq_iff_eq] at hr
      exact hr.2
    refine ⟨e.used.map (Spec.refOf i.consts), rd0, ds, hmem, hrd0', hasm, ?_⟩
    rw [← hkind, hk]
    exact (certRun_iff _ _ _).1 hgoal
  | false =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at hcert
    cases hk : sp.kind with
    | post =>
      simp only [hk, GoalTerm.Certified] at hcert
      obtain ⟨rd, ds, hreq, hasm, hgoal⟩ := hcert
      refine ⟨e.used.map (Spec.refOf i.consts), rd, ds, hmem, hstmt ▸ hreq, hasm, ?_⟩
      rw [← hkind, hk]
      exact (certPost_iff _ _ _ _).1 hgoal
    | success =>
      simp only [hk, GoalTerm.Certified] at hcert
      obtain ⟨rd, ds, hreq, hasm, hgoal⟩ := hcert
      refine ⟨e.used.map (Spec.refOf i.consts), rd, ds, hmem, hstmt ▸ hreq, hasm, ?_⟩
      rw [← hkind, hk]
      exact (certSuccess_iff _ _ _ _).1 hgoal

end Flowtract.Verify

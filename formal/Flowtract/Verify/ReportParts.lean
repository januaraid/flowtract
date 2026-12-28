import Flowtract.Verify.PrintedReport
import Flowtract.Verify.InputPremises
import Flowtract.Verify.ProductRun
import Flowtract.Translate.ReadTwice

/-!
# Flowtract.Verify.ReportParts — single pieces of the two reports

`reports_same_items` says that both reports print the same items. Here it is said of the pieces inside an item that a reader relies on: the reasons why a proposition is
not proved, the evidence that contradicts itself, the differences of the output columns, and the places of the mode REQUIRED.
-/

namespace Flowtract

open Flowtract.Adapter (Json)

/-- 題名: （検査器が健全なら）初回の作成について「すべて」と示された成功の保証の命題は、対象テーブルが無いどの入力についても成り立ち、更新前の状態についての前提を何も求めない

**The counterpart of `coverage_creation` for normal execution and other success propositions**: every run of a creation is a success, and there is one.

変数:
* `E` — 信頼される翻訳
* `c` — 信頼する検査器一式。例: 製品に組み込まれた検査器
* `r` — 検証の依頼。例: 増分更新の対象テーブル sales_daily についての依頼
* `p` — 仕様の命題（成功の保証）。例: 正常実行の命題
* `cv` — その命題の行に載る範囲。例: 初回の作成について「すべて」
* `rd` — 命題の文の定義
* `w` — 任意の実行の世界。例: ある日付と、外部の処理の答え
* `sem` — その世界での、実装の版の、対象テーブルについての意味
* `db` — 対象テーブルが無い入力データベース
* `a` — 受理された証明が使う前提
* `d` — その定義 -/
theorem coverage_success_creation (E : Elab) (c : Checkers) (hc : CheckersSound E c) (r : Request) (p : PropSpec) (hk : p.kind = .success) (cv : PreStateCoverage)
    (h : rowCoverage c r p = some cv) (hi : cv.initial = .every) :
    ∃ rd, E.lib.req p.statement = some rd ∧ rd.target = r.spec.target ∧ ∀ w, ∃ sem,
      versionSem E w r.impl.version r.spec.target = some sem ∧
      letI := E.moment w
      ∀ db : GoogleSql.Core.Database, db r.spec.target = none →
        (∀ a ∈ rowUsed c r p, ∀ d, E.lib.assume a = some d → d.about r.spec.target ≠ .preState → d.holds w db) →
        TotalSuccess sem ⟨fun x => x = db, @rd.post (E.moment w), true⟩ := by
  have hpr := coverage_only_proved c r p cv h (Or.inl (by rw [hi]; decide))
  unfold rowCoverage at h
  split at h
  · cases h
    have hd := ((coverageOf_spec _ _).2.1.1 hi).2
    have hg := rowUsed_sufficient E c hc r p hpr
    simp only [Goal.denote, genGoal, hk] at hg
    obtain ⟨rd, h1, h2, hg⟩ := hg
    refine ⟨rd, h1, h2, fun w => ?_⟩
    obtain ⟨sem, h3, hpc⟩ := hg w
    refine ⟨sem, h3, fun db hn ha => ?_⟩
    have hu := used_hold (w := w) (db := db) hc hd fun a hm d he => by
      by_cases hp : d.about r.spec.target = .preState
      · exact @Premise.preState_created (E.moment w) d _ hp w db hn
      · exact ha a hm d he hp
    exact fun x hx => hpc x (by cases hx; exact hu)
  · cases h

end Flowtract

namespace Flowtract.Verify

open Flowtract.Adapter (Json)

/-- 題名: 報告は、REQUIRED であることに証明目標が依っている列と項目の 1 つ 1 つを、外部で確かめるそのテーブルの前提の文の中で、外側からの名前の並びで挙げる

**Every place of `requiredNames` is named by the premise of its table** in the JSON report: the sentence that asks for the mode REQUIRED ends with the list of these places. The text
report prints the columns of the table with their modes, down to the fields inside a STRUCT.

変数:
* `i` — 検証の入力
* `r` — 報告
* `t` — 宣言された入力テーブル。例: `raw.customers`
* `p` — REQUIRED の列か項目の、外側からの名前の並び。例: `address`、`city`
* `before`、`after` — 文の、残りの部分 -/
theorem required_named (i : Input) (r : Report) (t : Schema.Table) (h : t ∈ i.translation.inputs ++ i.unread) (p : List String) (hp : p ∈ Translate.requiredNames t)
    (hf : GoogleSql.Core.fromFiles t.table = false) :
    ∃ l, itemsJson i r .outsidePremises = .arr l ∧ premiseJson (.inputSchema t) ∈ l ∧ (premiseJson (.inputSchema t)).getStr? "table" = some t.table ∧
      ∃ before after : String, (premiseJson (.inputSchema t)).getStr? "text" =
        some (before ++ " This is a premise of every proof goal Flowtract generates from this model, for: " ++ ", ".intercalate ((Translate.requiredNames t).map (".".intercalate ·)) ++
          ". REQUIRED is an enforced constraint of BigQuery" ++ after) := by
  obtain ⟨l, hl, hx⟩ := inputSchema_listed i r t h
  refine ⟨l, hl, hx, rfl, ?_⟩
  have full : ∀ (as : List Ask) (a : Ask), a ∈ as → ∃ x y, Ask.full as = x ++ a.text ++ y := by
    intro as
    induction as with
    | nil => exact fun _ h => nomatch h
    | cons b as ih =>
      intro a ha
      cases as with
      | nil => cases List.mem_singleton.1 ha; exact ⟨"", "", by simp [Ask.full]⟩
      | cons c as =>
        rw [Ask.full]
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact ⟨"", " " ++ Ask.full (c :: as), by simp [String.append_assoc]⟩
          · obtain ⟨x, y, e⟩ := ih a ha; exact ⟨b.text ++ " " ++ x, y, by rw [e]; simp [String.append_assoc]⟩
        · exact nofun
  let names := ", ".intercalate ((Translate.requiredNames t).map (".".intercalate ·))
  have hm : Translate.requiredAsk names ∈ Translate.schemaAsks t := by
    unfold Translate.schemaAsks; rw [ite_eq_right (by simp [hf])]; dsimp only
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    rw [ite_eq_right (by simp [List.ne_nil_of_mem hp])]
    exact .head _
  obtain ⟨x, y, e⟩ := full _ _ hm
  have ht : (Translate.requiredAsk names).text = (Translate.requiredAsk "").en ++ " This is a premise of every proof goal Flowtract generates from this model, for: " ++ names ++
      ". REQUIRED is an enforced constraint of BigQuery; PRIMARY KEY and other constraints that are not enforced are not such a premise." := by
    unfold Ask.text
    rw [ite_eq_right (by simp [Translate.requiredAsk, String.isEmpty_iff])]
    simp only [Translate.requiredAsk, String.append_assoc]
    rfl
  refine ⟨Translate.inputLead t ++ x ++ (Translate.requiredAsk "").en, "; PRIMARY KEY and other constraints that are not enforced are not such a premise." ++ y, ?_⟩
  have h1 : (premiseJson (.inputSchema t)).getStr? "text" = some (Translate.inputLead t ++ Ask.full (Translate.schemaAsks t)) :=
    PrintedPremise.text_json (.premise (.inputSchema t))
  have cut : ". REQUIRED is an enforced constraint of BigQuery; PRIMARY KEY and other constraints that are not enforced are not such a premise." =
      ". REQUIRED is an enforced constraint of BigQuery" ++ "; PRIMARY KEY and other constraints that are not enforced are not such a premise." := by decide +kernel
  rw [h1, e, ht, cut]
  simp only [String.append_assoc, names]

/-- What stands in the row of a proposition of an item of evidence that names it. -/
theorem own_evidence_printed (i : Input) (row : ObligationRow) (en : Entry) (hen : en ∈ entries i) (hk : (en.evidence.proposition, en.evidence.kind) = row.key) :
    ∀ x, x = .proposition row ∨ x = .run row → ∃ es, (itemJson i x).get? "evidence" = some (.arr es) ∧ entryJson i en ∈ es ∧ ∀ l ∈ entryLines i en, l ∈ itemLines i x := by
  have ho : en ∈ (entries i).filter fun en => (en.evidence.proposition, en.evidence.kind) == row.key := List.mem_filter.2 ⟨hen, beq_iff_eq.2 hk⟩
  rintro x (rfl | rfl)
  · refine ⟨_, rfl, List.mem_map_of_mem ho, fun l hl => ?_⟩
    simp only [itemLines, obligationLines, List.mem_append, List.mem_flatMap]
    exact by first | exact .inr ⟨en, ho, hl⟩ | exact .inl (.inr ⟨en, ho, hl⟩)
  · refine ⟨_, rfl, List.mem_map_of_mem ho, fun l hl => ?_⟩
    simp only [itemLines, runLines, List.mem_append, List.mem_flatMap]
    exact by first | exact .inr ⟨en, ho, hl⟩ | exact .inl (.inr ⟨en, ho, hl⟩)

/-- **An item of evidence stands in the row of a proposition of the report**, in both forms of it.

意味: 証拠 `en` が、報告 `r` の、名前と種類が `k` の命題の行に、JSON の報告にも文の報告にも書かれること。 -/
def InRow (i : Input) (r : Report) (k : String × ObligationKind) (en : Entry) : Prop :=
  ∃ row ∈ r.obligations, row.key = k ∧ ∀ x, x = .proposition row ∨ x = .run row →
    ∃ es, (itemJson i x).get? "evidence" = some (.arr es) ∧ entryJson i en ∈ es ∧ ∀ l ∈ entryLines i en, l ∈ itemLines i x

theorem entry_in_row (i : Input) (L : Project) {q : PropSpec} (hq : q ∈ i.spec.propositions) {en : Entry} (hen : en ∈ entries i)
    (hk : (en.evidence.proposition, en.evidence.kind) = q.key) : InRow i (mkReport (checkers i L) (request i)) q.key en :=
  ⟨obligationRow (checkers i L) (request i) q, List.mem_map.2 ⟨q, hq, rfl⟩, rfl, own_evidence_printed i _ _ hen hk⟩

/-- What an item of evidence with a goal is about. -/
theorem entry_goal_prop (i : Input) {en : Entry} (hen : en ∈ entries i) {p : PropSpec} {used : AssumptionSet} (hg : en.goal = some (genGoal i.spec i.impl.version p used)) :
    ∃ q ∈ i.spec.propositions, q.kind = p.kind ∧ q.statement = p.statement ∧ (en.evidence.proposition, en.evidence.kind) = q.key := by
  simp only [entries, List.mem_map] at hen
  obtain ⟨⟨e, k⟩, -, rfl⟩ := hen
  simp only [Option.map_eq_some_iff] at hg
  obtain ⟨q, hq, hg⟩ := hg
  simp only [genGoal, Goal.mk.injEq] at hg
  exact ⟨q, List.mem_of_find?_eq_some hq, hg.1, hg.2.2.2.1, (beq_iff_eq.1 (List.find?_some (p := fun p : PropSpec => p.key == (e.proposition, e.kind)) hq)).symm⟩

/-- 題名: 要件の文が引く、宣言されたテーブルを、SQL のどの文も読まないなら、そのことが、テーブルの名前とともに、JSON の報告でも文の報告でも、その要件の行に書かれる

変数:
* `i` — 検証の入力
* `row` — 報告の、命題の行
* `x` — その命題の、要件体系での文
* `t` — どの文も読まない、宣言されたテーブル。例: `raw.refunds`
* `c` — 命題の文の定数について、引くテーブルの名前を挙げたもの
* `ts` — 書かれるテーブルの名前のすべて
* `note` — 書かれる文 -/
theorem unread_printed (i : Input) (row : ObligationRow) {x : PropositionText} (hx : findText i.system row.key = some x) {t : Schema.Table} (ht : t ∈ i.unread)
    {c : Spec.ConstInfo} (hc : c ∈ i.consts) (hn : c.name = x.proposition.statement) (hu : t.table ∈ c.tables) :
    ∃ note, (itemJson i (.proposition row)).get? "unreadTables" = some (.str note) ∧ "      table not read: " ++ note ∈ itemLines i (.proposition row) ∧
      ∃ ts, t.table ∈ ts ∧ note = ", ".intercalate ts ++ ": declared, but no statement of the dependency closure reads it. Is a join missing in the SQL? The requirement can be proved only if it holds whatever rows this table has; a counterexample lists its rows." := by
  have hm : t.table ∈ unreadNames i x.proposition.statement.toString := by
    unfold unreadNames
    refine List.mem_filter.2 ⟨List.mem_map_of_mem ht, List.any_eq_true.2 ⟨c, hc, ?_⟩⟩
    simp [hn, hu]
  have hv : unreadNote i ((findText i.system row.key).map (·.proposition.statement.toString)) = some (unreadNamesText (unreadNames i x.proposition.statement.toString)) := by
    rw [hx]
    unfold unreadNote
    dsimp only [Option.map_some, Option.elim_some]
    split
    · rename_i h; exact absurd (List.isEmpty_iff.1 h) (List.ne_nil_of_mem hm)
    · rfl
  refine ⟨_, ?_, ?_, _, hm, rfl⟩
  · show some (optStr (unreadNote i _)) = _
    rw [hv]; rfl
  · simp only [itemLines, obligationLines, List.mem_append]
    rw [hv]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (List.mem_singleton.2 rfl)))))))

/-- 題名: 検査を通った証明と確認された反例の食い違う命題では、報告に、受理されたと書かれた証明の証拠と、確認されたと書かれた反例の証拠が、どちらも並ぶ。並ぶ行は、その命題か、同じ文を述べる別の命題のものである

**Evidence that contradicts itself is printed, both sides of it, each with what was decided of it.** `a` and `b` are the items given for the proposition and stand in its row. The proof that was
accepted and the counterexample that was confirmed, `a'` and `b'`, prove and refute the statement of the proposition by the same theorems, and are printed as accepted and as confirmed. They are
given for a proposition with the same statement of the same kind. If no other proposition has it, they stand in the same row.

変数:
* `i` — 検証の入力
* `L` — プロジェクトの実際の定義
* `p` — 要件体系の命題
* `a` — 命題に出された証明の証拠
* `a'` — 受理された証明の証拠
* `b` — 命題に出された反例の証拠
* `b'` — 確認された反例の証拠
* `used` — 証明が使う前提
* `en` — 受理された証明か、確認された反例の証拠
* `q` — それを出された命題。`p` と同じ種類の、同じ文を述べる -/
theorem conflict_printed (i : Input) (L : Project) {p : PropSpec} (hp : p ∈ i.spec.propositions) (h : HasConflict (checkers i L) (request i) p) :
    ∃ a ∈ entries i, ∃ a' ∈ entries i, ∃ b ∈ entries i, ∃ b' ∈ entries i, ∃ used,
      (a.evidence.counterexample = none ∧ a'.proofDigest = a.proofDigest ∧ a'.goal = some (genGoal i.spec i.impl.version p used) ∧
        (entryJson i a').get? "accepted" = some (.bool true)) ∧
      (b.evidence.counterexample.isSome = true ∧ b'.proofDigest = b.proofDigest ∧ b'.goal = some (genGoal i.spec i.impl.version p (i.spec.statedFor p)) ∧
        ((entryJson i b').get? "counterexample").bind (·.get? "confirmed") = some (.bool true)) ∧
      InRow i (mkReport (checkers i L) (request i)) p.key a ∧ InRow i (mkReport (checkers i L) (request i)) p.key b ∧
      ∀ en, en = a' ∨ en = b' → ∃ q ∈ i.spec.propositions, q.kind = p.kind ∧ q.statement = p.statement ∧ InRow i (mkReport (checkers i L) (request i)) q.key en := by
  obtain ⟨-, ⟨e, he, hke, hcp⟩, f, hf, hkf, hv⟩ := h
  obtain ⟨prf, used, hart, -, hk, hau, -⟩ := (checkedProof_iff _ _ _ _ _).1 hcp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hf
  have hca : a.evidence.counterexample = none ∧ a.proofDigest = prf := by
    simp only [Entry.toEvidence] at hart
    split at hart
    · cases hart
    · rename_i hn; cases hart; exact ⟨by simpa using hn, rfl⟩
  obtain ⟨a', ha', hga, hda, hpa, hcl⟩ : ∃ en ∈ entries i, en.goal = some (genGoal i.spec i.impl.version p used) ∧ en.proofDigest = prf ∧ en.proofAccepted = true ∧ en.proofClean = true := by
    simp only [checkers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hk hau
    obtain ⟨en, hen, ⟨hg, hd⟩, hacc⟩ := hk
    exact ⟨en, hen, hg, hd, hacc, (hau.2 en hen).resolve_left (fun h => h hd)⟩
  obtain ⟨w, hw, hcw⟩ := observeWith_refuted hv
  have hcb : b.evidence.counterexample.isSome = true ∧ b.proofDigest = w := by
    simp only [Entry.toEvidence] at hw
    split at hw
    · rename_i hn; cases hw; exact ⟨hn, rfl⟩
    · cases hw
  obtain ⟨b', hb', hgb, hdb, hrb⟩ : ∃ en ∈ entries i, en.goal = some (genGoal i.spec i.impl.version p (i.spec.statedFor p)) ∧ en.proofDigest = w ∧ en.refutes = true := by
    simp only [checkers, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcw
    obtain ⟨en, hen, ⟨hg, hd⟩, hr⟩ := hcw
    exact ⟨en, hen, hg, hd, hr⟩
  refine ⟨a, ha, a', ha', b, hb, b', hb', used, ⟨hca.1, by rw [hda, hca.2], hga, ?_⟩, ⟨hcb.1, by rw [hdb, hcb.2], hgb, ?_⟩, entry_in_row i L hp ha hke, entry_in_row i L hp hb hkf, ?_⟩
  · have hn : a'.evidence.counterexample = none := by
      simp only [Entry.proofAccepted, Bool.and_eq_true, Option.isNone_iff_eq_none] at hpa; exact hpa.1
    unfold entryJson; rw [hn, hpa, hcl]; rfl
  · have hs : b'.evidence.counterexample.isSome = true := by simp only [Entry.refutes, Bool.and_eq_true] at hrb; exact hrb.1
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
    unfold entryJson; rw [hc, hrb]; rfl
  · rintro en (rfl | rfl)
    · obtain ⟨q, hq, h1, h2, h3⟩ := entry_goal_prop i ha' hga
      exact ⟨q, hq, h1, h2, entry_in_row i L hq ha' h3⟩
    · obtain ⟨q, hq, h1, h2, h3⟩ := entry_goal_prop i hb' hgb
      exact ⟨q, hq, h1, h2, entry_in_row i L hq hb' h3⟩

/-- 題名: 報告の出る検証では、確認された反例は、終了コードや、命題の結果が何であっても、その命題の行に、確認されたと書かれて並ぶ

**A confirmed counterexample is in the row of its proposition, whatever else is wrong.** `confirmed_printed_anyway` says that it is among the counterexamples the report sets out, with the input and
the violation, if nothing keeps the proposition from being decided. Here nothing is supposed: with a statement about other columns, an unsupported part or evidence that contradicts itself, the
counterexample still stands in the row.

変数:
* `i` — 検証の入力
* `L` — ライブラリ
* `r` — その実行の報告
* `en` — 確認された反例の証拠 -/
theorem confirmed_in_row (i : Input) (L : Project) (r : Report) (ho : outcomeWith i L = .verified r) (en : Entry) (hen : en ∈ entries i) (hr : en.refutes = true) :
    InRow i r (en.evidence.proposition, en.evidence.kind) en ∧ ((entryJson i en).get? "counterexample").bind (·.get? "confirmed") = some (.bool true) := by
  have hrep : r = mkReport (checkers i L) (request i) := by
    unfold outcomeWith at ho
    cases h : fault i with
    | none => rw [h] at ho; simpa only [Cli.verifyOutcome, Cli.Outcome.verified.injEq, eq_comm] using ho
    | some o => rw [h] at ho; dsimp only at ho; subst ho; exact absurd rfl (fault_not_verified i _ h r)
  have hr' := hr
  simp only [Entry.refutes, Bool.and_eq_true] at hr'
  obtain ⟨hc, hm⟩ := hr'
  obtain ⟨q, hq, hk⟩ : ∃ q ∈ i.spec.propositions, (en.evidence.proposition, en.evidence.kind) = q.key := by
    have hen' := hen
    simp only [entries, List.mem_map] at hen'
    obtain ⟨⟨e, k⟩, -, rfl⟩ := hen'
    dsimp only at hm ⊢
    cases hx : expected i.system e with
    | none => rw [hx] at hm; split at hm <;> simp_all
    | some x =>
      simp only [expected, Option.map_eq_some_iff] at hx
      obtain ⟨sp, hsp, -⟩ := hx
      cases hp : i.propOf e with
      | none => rw [propOf_propositionOf, hsp] at hp; cases hp
      | some p => exact ⟨p, List.mem_of_find?_eq_some hp, (beq_iff_eq.1 (List.find?_some (p := fun p : PropSpec => p.key == (e.proposition, e.kind)) hp)).symm⟩
  refine ⟨hrep ▸ hk ▸ entry_in_row i L hq hen hk, ?_⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
  unfold entryJson; rw [hc, hr]; rfl

/-- 題名: 1 つの文の問い合わせが、ビューを通して違う 2 つの場所で読む入力は、どれも、文の中で行が変わらないことを確認する前提の一覧に、名前で入る

**Every input a statement reads at two places is in the list** the premise prints (`inputsUnchanged_listed`). A place is one at which the query asks for the content of the table
(`Delivered.ReadAt`), a view being replaced by its query. The statement is the one the goals are about: a query of the formal model of the node.

変数:
* `i` — 検証の入力
* `r` — 報告
* `t` — 外部の入力テーブル。例: `raw.orders`
* `n` — 閉包のノード。例: `mart.sales`
* `q` — そのノードの問い合わせ
* `p`、`p'` — `t` を読む、違う 2 つの場所。例: 結合の左の中と、右の中 -/
theorem read_twice_listed (i : Input) (r : Report) (t : Schema.Table) (ht : t ∈ i.translation.inputs)
    (hp : ¬ (t.table.splitOn "@past:").length > 1) (n : Translate.CoreNode) (hn : n ∈ i.translation.nodes) (q : GoogleSql.Core.Rel) (hq : q ∈ Translate.Delivered.plansOf n.stage)
    {p p' : List Nat} (h1 : i.translation.ReadAt t.table q p) (h2 : i.translation.ReadAt t.table q p') (hne : p ≠ p') :
    t.table ∈ i.translation.repeated ∧ ∃ l, itemsJson i r .outsidePremises = .arr l ∧ (PrintedPremise.inputsUnchanged i.translation.repeated).toJson ∈ l :=
  have hm := Translate.read_twice_repeated ht hp hn hq h1 h2 hne
  ⟨hm, inputsUnchanged_listed i r (List.ne_nil_of_mem hm)⟩

/-- 題名: 副問い合わせか、再帰の段の中で読む入力は、1 度だけ書かれていても、文の中で行が変わらないことを確認する前提の一覧に、名前で入る

**Every input read in a part that may be computed again and again is in the list**, though it is written once: a subquery (scalar, EXISTS, IN, ARRAY; correlated or not), the step of a recursion.

変数:
* `i` — 検証の入力
* `r` — 報告
* `t` — 外部の入力テーブル。例: 部品表の外部テーブル
* `n` — 閉包のノード
* `q` — そのノードの問い合わせ
* `part` — `q` の中の、副問い合わせの値を足す処理か、再帰
* `again` — その副問い合わせか、再帰の段
* `p` — `again` の中の、`t` を読む場所 -/
theorem read_again_listed (i : Input) (r : Report) (t : Schema.Table) (ht : t ∈ i.translation.inputs)
    (hp : ¬ (t.table.splitOn "@past:").length > 1) (n : Translate.CoreNode) (hn : n ∈ i.translation.nodes) (q : GoogleSql.Core.Rel) (hq : q ∈ Translate.Delivered.plansOf n.stage)
    {part again : GoogleSql.Core.Rel} {s s' : GoogleSql.Core.Site} {b : Bool} (hw : GoogleSql.Core.Rel.Within q s part s' b)
    (hpart : (∃ k m rows, part = .apply k m again rows) ∨ ∃ u base, part = .recur u base again) {p : List Nat} (h : i.translation.ReadAt t.table again p) :
    t.table ∈ i.translation.repeated ∧ ∃ l, itemsJson i r .outsidePremises = .arr l ∧ (PrintedPremise.inputsUnchanged i.translation.repeated).toJson ∈ l :=
  have hm := Translate.read_again_repeated ht hp hn hq hw hpart h
  ⟨hm, inputsUnchanged_listed i r (List.ne_nil_of_mem hm)⟩

/-- 題名: ノードが依存する入力は、ノードの文が、書かれたテーブルの名前が多くても 1 つの、1 つの SELECT である場合を除いて、どれも、文の中で行が変わらないことを確認する前提の一覧に、名前で入る

**Every input a statement names twice, as it is written, is in the list**, also one the plan no longer reads twice. The names are those of the resolved statement: an entry of WITH that nobody refers to counts.
A node that sends INSERT, MERGE or several statements has no single SELECT, so every input it depends on is listed. The analyzer is given the declared dependencies only, so an input a statement names is one of them.

変数:
* `i` — 検証の入力
* `r` — 報告
* `t` — 外部の入力テーブル。例: `raw.orders`
* `n` — 閉包のノード
* `v` — ノードがビューかどうか
* `s` — ノードの、解析器の答えから読んだ SELECT 文 -/
theorem written_twice_listed (i : Input) (r : Report) (t : Schema.Table) (ht : t ∈ i.translation.inputs)
    (hp : ¬ (t.table.splitOn "@past:").length > 1) (n : Translate.CoreNode) (hn : n ∈ i.translation.nodes) (hd : t.table ∈ n.dependencies)
    (hs : ∀ v s, n.source = .single v s → 1 < s.scan.mentions.length) :
    t.table ∈ i.translation.repeated ∧ ∃ l, itemsJson i r .outsidePremises = .arr l ∧ (PrintedPremise.inputsUnchanged i.translation.repeated).toJson ∈ l :=
  have hm := Translate.written_repeated ht hp hn hd hs
  ⟨hm, inputsUnchanged_listed i r (List.ne_nil_of_mem hm)⟩

/-- 題名: 製品の検証が終了コード 0 で終わるのは、報告の前に終わる事情が無く、検証が成立する条件がすべて満たされているとき、かつそのときに限る

変数:
* `i` — 検証の入力
* `L` — ライブラリ -/
theorem outcome_zero_iff (i : Input) (L : Project) : Cli.exitCode (outcomeWith i L) = 0 ↔ fault i = none ∧ verify (checkers i L) (request i) = true := by
  refine ⟨fun h => ⟨?_, outcome_zero i L h⟩, fun ⟨hf, hv⟩ => ?_⟩
  · cases hf : fault i with
    | none => rfl
    | some o => unfold outcomeWith at h; rw [hf] at h; exact absurd h (fault_exit i o hf)
  · unfold outcomeWith; rw [hf]; exact (Cli.exit_verify _ _).2 hv

/-- The lines of a section that belong to no item are in the text report. -/
theorem section_other (i : Input) (g : Origin) (r : Report) (s : TextSection) (hs : s ∈ textSections i r) (l : String) (hl : l ∈ s.other) :
    oneLine l ∈ reportLines i g (.verified r) := by
  have h1 : l ∈ (textSections i r).flatMap (·.lines i r) := by
    refine List.mem_flatMap.2 ⟨s, hs, ?_⟩
    unfold TextSection.lines; dsimp only
    rw [ite_eq_right (by simp only [List.isEmpty_iff, List.append_eq_nil_iff, not_and]; exact fun _ => List.ne_nil_of_mem hl)]
    simp [hl]
  unfold reportLines; dsimp only
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ h1))

/-- 題名: 仕様の述べる出力の列と SQL の出力の列の食い違いは、1 件も漏れずに、位置と両側の列とともに、JSON の報告にも文の報告にも書かれる

変数:
* `i` — 検証の入力
* `g` — 要件体系と証拠の出どころ
* `r` — 報告
* `s` — 仕様の述べる列
* `a` — SQL の出力の列
* `d` — 食い違い 1 件。例: 位置 1 の、`amount_cents` と `price`
* `l` — JSON の報告の、食い違いの一覧
* `x` — その 1 件 -/
theorem columns_printed (i : Input) (g : Origin) (r : Report) (s a : List OutputColumn) (hs : r.statedColumns = some s) (ha : r.sqlColumns = some a) :
    ∃ l, ((reportJson i g (.verified r)).get? "outputColumns").bind (·.get? "differences") = some (.arr l) ∧ l.length = (columnDifferences s a).length ∧
      ∀ d ∈ columnDifferences s a,
        (∃ x ∈ l, x.get? "position" = some (Translate.nat d.position) ∧ (x.get? "stated").bind (·.getStr? "name") = d.stated.map (·.name) ∧
          (x.get? "stated").bind (·.getStr? "type") = d.stated.map (·.type.text) ∧ (x.get? "sql").bind (·.getStr? "name") = d.actual.map (·.name) ∧
          (x.get? "sql").bind (·.getStr? "type") = d.actual.map (·.type.text)) ∧
        oneLine ("  - " ++ differenceText d) ∈ reportLines i g (.verified r) := by
  have hj : (reportJson i g (.verified r)).get? "outputColumns" = some (outputColumnsJson (some s) (some a)) := by
    rw [show outputColumnsJson (some s) (some a) = outputColumnsJson r.statedColumns r.sqlColumns by rw [hs, ha]]
    unfold reportJson; by_cases hv : viewTarget i.translation <;> simp only [hv, ↓reduceIte, Bool.false_eq_true] <;> rfl
  rw [hj]
  refine ⟨_, rfl, by simp, fun d hd => ⟨⟨_, List.mem_map_of_mem hd, rfl, ?_⟩, ?_⟩⟩
  · obtain ⟨p, x, y⟩ := d
    cases x <;> cases y <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · refine section_other i g r _ (.head _) _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [hs, ha]; dsimp only
    rw [ite_eq_right (List.ne_nil_of_mem hd)]
    exact .tail _ (List.mem_map.2 ⟨d, hd, rfl⟩)

/-- 題名: 命題が証明されていない理由は、どれも、同じ文で、JSON の報告にも文の報告にも、その命題の行に書かれる

変数:
* `i` — 検証の入力
* `row` — 命題の行
* `x` — その行を項目にしたもの
* `w` — 証明されていない理由。例: 証拠が無い
* `l` — JSON の報告の、理由の一覧 -/
theorem reasons_printed (i : Input) (row : ObligationRow) (x : ReportItem) (hx : x = .proposition row ∨ x = .run row) :
    ∃ l, (itemJson i x).get? "reasons" = some (.arr l) ∧ l.map (·.getStr? "text") = row.reasons.map (fun w => some (rowReasonText i row w)) ∧
      ∀ w ∈ row.reasons, "      reason: " ++ rowReasonText i row w ∈ itemLines i x := by
  rcases hx with rfl | rfl
  · refine ⟨_, rfl, by rw [List.map_map]; rfl, fun w hw => ?_⟩
    have := List.mem_map_of_mem (f := fun x => "      reason: " ++ rowReasonText i row x) hw
    simp only [itemLines, obligationLines, List.mem_append]
    first | exact .inl (.inr this) | exact .inl (.inl (.inr this))
  · refine ⟨_, rfl, by rw [List.map_map]; rfl, fun w hw => ?_⟩
    have := List.mem_map_of_mem (f := fun x => "      reason: " ++ rowReasonText i row x) hw
    simp only [itemLines, runLines, List.mem_append]
    first | exact .inl (.inr this) | exact .inl (.inl (.inr this))

/-- 題名: 命題の無い条件は、名前と文と、作成者の述べた理由が、JSON の報告にも文の報告にも書かれる

変数:
* `i` — 検証の入力
* `x` — 命題の無い条件。例: 「担当者が毎朝確かめる」 -/
theorem unformalized_printed (i : Input) (x : UnformalizedCondition) :
    (itemJson i (.unformalized x)).getStr? "condition" = some x.label ∧ (itemJson i (.unformalized x)).getStr? "text" = some x.text ∧
    "  - " ++ (x.label ++ ": " ++ x.text) ∈ itemLines i (.unformalized x) ∧
    (x.reason ≠ "" → (itemJson i (.unformalized x)).getStr? "notFormalizedBecause" = some x.reason ∧
      "      " ++ ("why it is not formalized (the author's words): " ++ x.reason) ∈ itemLines i (.unformalized x)) := by
  refine ⟨rfl, rfl, .head _, fun h => ⟨?_, ?_⟩⟩
  · unfold itemJson; dsimp only; rw [ite_eq_right h]; rfl
  · unfold itemLines; dsimp only; rw [ite_eq_right h]; exact .tail _ (.head _)

end Flowtract.Verify

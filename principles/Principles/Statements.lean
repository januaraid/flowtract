import Flowtract

/-!
# Principles.Statements — what the product's specification already guarantees about a principle

Each theorem says, in the form a principle needs it, something the formal specification of
the product proves; the proof is the theorem of the product, by reference. If the product's
theorem is removed or weakened, this file no longer compiles.

Every theorem here is about definitions of the product's specification. None has a
hypothesis of the form "the developer (or an AI) reported that …": a principle about how
people and AIs work stays without a proposition, with a criterion and a way to check it
(`Principles.Index`).
-/

namespace Principles

open Flowtract

/-! ## B. Development driven by the formal specification -/

/-- 題名: 要件が「証明済み」と示されるなら、形式命題の無い条件は 1 つも無い

A requirement shown as proved has no condition without a proposition.

変数:
* `cs` — 条件ごとの命題の結果の並び。例: [[証明済み], [証明済み, 証明済み]]
* `c` — そのうちの条件 1 つの、命題の結果の並び -/
theorem proved_requirement_has_no_open_condition (cs : List (List Verify.Status.Verdict))
    (h : Verify.Status.requirementStatus cs = .proved) : ∀ c ∈ cs, c ≠ [] :=
  fun _ hc he => ((Verify.Status.requirementStatus_proved_iff cs).1 h).2.1 (he ▸ hc)

/-- 題名: 作成者の形式命題が 1 つも無い要件体系の検証は、終了コード 0 で終わらない

A requirement system without a proposition never ends with exit code 0.

変数:
* `i` — 検証の入力。例: 条件を言葉で書いただけの要件体系の検証 -/
theorem nothing_to_verify_is_not_established (i : Verify.Input)
    (h : i.system.propositions = []) : Cli.exitCode (Verify.outcome i) ≠ 0 :=
  Verify.no_proposition_not_established i _ h

/-- 題名: 証拠に書き添えられた来歴を書き換えても、証拠の判定は変わらない

What is claimed about the origin of a piece of evidence has no influence on its verdict.

変数:
* `c` — 検査器の一式
* `s` — 要件体系の識別情報
* `v` — 検証している実装の版
* `p` — 命題
* `e` — 提出された証拠
* `b` — 書き換えた来歴。例: 別の作成者や別の版を名乗る来歴 -/
theorem claimed_origin_does_not_change_verdict (c : Checkers) (s : SpecIdentity)
    (v : VersionIdentity) (p : PropSpec) (e : ProofEvidence) (b : EvidenceBinding) :
    evidenceVerdict c s v p { e with binding := b } = evidenceVerdict c s v p e :=
  verdict_ignores_binding c s v p e b

/-! ## C. Uncertainty -/

/-- 題名: 現在の証明状況として数えるのは、現在の対象と対応する保存結果の状況だけである

Only a saved result that corresponds to the present object gives a present state.

変数:
* `ts` — 検証対象ごとの、保存した結果から求めた内容
* `tg` — 検証対象の名前
* `x` — 現在の状況として数えた、要件の証明状況 -/
theorem present_state_needs_correspondence (ts : List Verify.Status.TargetStates) (tg : String)
    (x : Verify.Status.RequirementState) (h : (tg, x) ∈ Verify.Status.presentKnown ts) :
    ∃ t ∈ ts, t.target = tg ∧ t.correspondence = .corresponds := by
  obtain ⟨t, ht, hn, hc, _⟩ := Verify.Status.presentKnown_corresponds ts tg x h
  exact ⟨t, ht, hn, hc⟩

/-- 題名: 前提が「今回の証明では未使用」と報告されるのは、検証が成立したときだけである

No assumption is reported as unused unless the verification is established: before that, what
the missing proofs will need is not known.

変数:
* `c` — 検査器の一式
* `r` — 検証の依頼
* `a` — 未使用と報告された前提 -/
theorem unused_only_when_established (c : Checkers) (r : Request) (a : String × Digest)
    (h : a ∈ (mkReport c r).assumptionsWith .unused) : verify c r = true :=
  (unused_sound_usage c r a h).1

/-- 題名: 利用者のファイルへの許される書き込みは、呼び出しが指定した出力先か保存先への書き込みだけである

A permitted write to a file of the user goes into a directory the invocation names.

変数:
* `g` — 許可の根拠になる、コマンドの呼び出し
* `e` — 許可された、利用者のファイルへの書き込み（Flowtract 専用のビルド領域への書き込みは含まない） -/
theorem writes_stay_in_named_places (g : Effects.Grant) (e : Effects.Effect)
    (he : e.cls = .localWrite) (h : Effects.allowed g e = true) :
    ∃ dir name, (g.invocation.get .out = some dir ∨ g.invocation.get .saveResult = some dir) ∧
      (e = .createFile dir name ∨ e = .replaceFile dir name ∨ e = .replaceGenerated dir name) := by
  obtain ⟨dir, name, hd, _, hk⟩ := Effects.write_confined g e he h
  exact ⟨dir, name, hd, hk⟩

/-! ## D. Minimal information -/

/-- 題名: 目的・目標・手段の下にある要件を状況ごとに数えた数の合計は、異なる要件の数に等しい

A requirement several means need is counted once.

変数:
* `state` — 要件ごとの証明状況（分からなければ「なし」）
* `refs` — 下にある要件の参照。例: 2 つの手段がどちらも挙げた `R-01` を含む並び -/
theorem shared_requirement_is_counted_once
    (state : Catalog.ItemRef → Option Verify.Status.State) (refs : List Catalog.ItemRef) :
    (Verify.Status.goalBreakdown state refs).total = refs.eraseDups.length :=
  Verify.Status.goalBreakdown_total state refs

/-- 題名: 条件の形式命題の読み下しに、言葉の付いていない名前が残っていれば、その場所が品質検査の一覧に挙がる

A name without words in the reading of a proposition of a condition is always listed.

変数:
* `x` — 品質検査の入力（カタログの宣言と、条件に挙がる命題の場所）
* `p` — 命題に出会う場所。例: 要件 `R-01` の条件 1
* `d` — その場所の宣言
* `r` — その宣言の読み下しについて分かっていること
* `n` — 読み下しにそのまま残った内部の名前。例: `toTree` -/
theorem internal_name_in_reading_is_listed (x : Reading.Quality.Input)
    (p : Reading.Quality.Place) (d : Reading.Quality.Decl) (r : Reading.Quality.ReadingFacts)
    (n : String) (hp : p ∈ x.places) (hd : x.decls.find? (·.name == p.declaration) = some d)
    (hr : d.reading = some r) (hn : n ∈ r.bare) :
    ∃ f ∈ Reading.Quality.findings x, f.place = some p ∧ f.issue = .bareName n :=
  Reading.Quality.bareName_listed x p d r n hp hd hr hn

/-- 題名: 要件体系のどの要件のどの条件も、文・形式命題・説明ごと、カタログのその要件の項目にある

The catalog keeps every condition of a requirement system, with or without a proposition.

変数:
* `group` — カタログの索引の名前
* `s` — 要件体系。例: 形式命題の無い条件を含む要件体系
* `r` — その要件
* `c` — 要件の条件
* `i` — カタログの項目
* `p` — カタログの項目の条件 -/
theorem catalog_keeps_every_condition (group : String) (s : Spec.System) :
    ∀ r ∈ s.requirements, ∀ c ∈ r.conditions,
      ∃ i ∈ Describe.Check.systemItems group s, i.id = r.id ∧
        ∃ p ∈ i.parts, p.title = c.text ∧
          p.statements = c.propositions.map (·.statement.toString) ∧
          p.description = c.description.sections := by
  intro r hr c hc
  have h := Describe.Check.systemItems_conditions group s
  have hm := List.mem_map_of_mem (f := fun r : Spec.Requirement => (s.target, r.id,
    r.conditions.map fun c => (c.text, c.propositions.map (·.statement.toString),
      c.description.sections))) hr
  rw [← h] at hm
  obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at he
  have hc' := List.mem_map_of_mem (f := fun c : Spec.Condition => (c.text,
    c.propositions.map (·.statement.toString), c.description.sections)) hc
  rw [← he.2.2] at hc'
  obtain ⟨p, hp, hq⟩ := List.mem_map.1 hc'
  simp only [Prod.mk.injEq] at hq
  exact ⟨i, hi, he.2.1, p, hp, hq.1, hq.2.1, hq.2.2⟩

/-! ## E. Texts and words -/

/-- 題名: 表示用の文だけが違う 2 つの要件体系は、ほかの入力が同じなら、検証の終わり方が同じである

Titles, purposes, the words of conditions and descriptions have no influence on a verification.

変数:
* `s` — 要件体系
* `t` — 題名・目的・条件の文・説明だけを書き直した要件体系
* `i` — 要件体系以外の、検証の入力 -/
theorem rewording_does_not_change_outcome {s t : Spec.System}
    (h : s.withoutDisplay = t.withoutDisplay) (i : Verify.Input) :
    Verify.outcome { i with system := s } = Verify.outcome { i with system := t } :=
  Verify.outcome_same_without_display h i

/-- 題名: 同じ文の読み下しが 2 つの命題のどちらについても検査を通るなら、2 つの命題は、書かれる部分がすべて等しい

If one displayed text passes the check of a reading against two propositions, the two agree in
everything that is written: the same constants, variables, quantifiers, premises, arguments and
branches. `O` is the judge that says which answers of Lean are right; the answers the check
used are supposed to be right.

変数:
* `O` — Lean の答えの正しさの基準
* `meaning` — 読み戻した構造から、辞書を使って項を組み立てる対応
* `text` — 画面に出す読み下しの文字列
* `l` — `a` の検査で、文字列から読み戻した論理の構造
* `l'` — `b` の検査で、文字列から読み戻した論理の構造
* `a` — 元の命題の 1 つ
* `b` — 元の命題のもう 1 つ
* `ans` — `a` の検査で使った、Lean の答え
* `ans'` — `b` の検査で使った、Lean の答え -/
theorem same_reading_same_proposition {G : Reading.Grammar} {ix : Reading.Index G}
    (O : Reading.Judge) (meaning : Reading.Logic → Reading.Term)
    {text : Reading.Txt} {l l' : Reading.Logic} {a b : Reading.Term}
    {ans ans' : Reading.Ask → Bool}
    (readA : Reading.understand ix text = some l) (readB : Reading.understand ix text = some l')
    (checkA : (Reading.check ans [] a (meaning l)).1 = none)
    (checkB : (Reading.check ans' [] b (meaning l')).1 = none)
    (answersA : Reading.Answered O ans (Reading.check ans [] a (meaning l)).2)
    (answersB : Reading.Answered O ans' (Reading.check ans' [] b (meaning l')).2)
    (whole : (meaning l).proofless = true) : a.written = b.written := by
  obtain rfl : l = l' := Option.some.inj (readA.symm.trans readB)
  exact Reading.corresponds_determined (Reading.check_sound O ans [] a (meaning l) checkA answersA)
    (Reading.check_sound O ans' [] b (meaning l) checkB answersB) whole

/-! ## G. Autonomous development -/

/-- 題名: 外部のプログラムを起動しうるコマンドは、どれも時間の上限とメモリの上限を指定できる

Every operation that may start a program accepts a time limit and a memory limit.

変数:
* `op` — コマンドの操作。例: `verify` -/
theorem programs_run_under_limits (op : Cli.Operation) (h : Effects.programs op ≠ []) :
    Cli.Opt.timeLimit ∈ op.allowed ∧ Cli.Opt.memoryLimit ∈ op.allowed :=
  Effects.limits_cover_programs op h

end Principles

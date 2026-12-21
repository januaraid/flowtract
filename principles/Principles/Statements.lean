import Flowtract

/-!
# Principles.Statements — what the product's specification already guarantees about a principle

Each theorem says, in the form a principle needs it, something the formal specification of
the product proves; the proof uses the theorem of the product. If that theorem is removed or its
statement weakened, this file no longer compiles; a changed definition below it is not noticed.

Every theorem here is about definitions of the product's specification. None has a
hypothesis of the form "the developer (or an AI) reported that …": a principle about how
people and AIs work stays without a proposition, with a criterion and a way to check it
(`Principles.Index`).
-/

namespace Principles

open Flowtract

/-! ## A. Fitness for the purpose -/

/-- 題名: 検証の判定が終了コード 0 なら、どの命題にも、明示された前提だけを使う今回の目標の証明としてカーネルが受理し、認められた公理だけに依存する定理を挙げた証拠と、明示された前提が同時に成り立ちうることを示す、受理された定理がある

A proof an external AI or a person wrote counts for a verification only as checked: if the
judgement `Verify.outcome` of the specification ends with exit code 0, every proposition has
assumptions `used` among those stated for it, an item of evidence for the goal this run generated
under `used` whose theorem the fact table records as accepted by the kernel and depending on
allowed axioms only, and an accepted theorem showing that the stated assumptions can hold together.

モデルの限界: 仕様の定義 `Verify.outcome` についての定理で、事実の表に書かれたことを前提にしている。証明についてだけ述べ、反例やこれから外部 AI に任せる成果物は扱わない。判定が決定論的であることも述べない。

信頼境界: 事実の表の中身は Lean のカーネルの答えで、検証器のプログラムのコードを通って判定に届く。

変数:
* `i` — 検証の入力
* `p` — 要件体系の命題（検証での識別）
* `used` — 使う前提（証明が使う前提）
* `en` — 証拠の組（証拠と、それについて分かった事実）
* `d` — 充足可能性の定理の内容の識別値 -/
theorem written_proof_counts_after_check (i : Verify.Input)
    (h : Cli.exitCode (Verify.outcome i) = 0) :
    ∀ p ∈ i.spec.propositions, ∃ used, (∀ a ∈ used, a ∈ i.spec.statedFor p) ∧
      (∃ en ∈ Verify.entries i, en.goal = some (genGoal i.spec i.impl.version p used) ∧
        en.proofAccepted = true ∧ en.proofClean = true) ∧
      ∃ d, ∃ en ∈ Verify.entries i, en.witnesses (i.spec.statedFor p) d = true :=
  Verify.established_accepted i _ h

/-- 題名: 外部 AI の作業の規則は、コマンドの説明でも、その作業の作業パッケージでも、同じ規則が同じ順で、規則ごとに定めた文とともに示される

What `describe` prints about a task and what the work package of that task carries are the same
rules, each printed with the one text the specification gives it.

モデルの限界: コマンドの説明と作業パッケージを作る定義についての保証。README や Skill のような文書に書かれた文が、この規則と一致することは述べない。

変数:
* `c` — 成果物を検査するための検査器
* `ctx` — 作業パッケージの材料になる、ツールとプロジェクトの情報
* `w` — 外部 AI に渡す作業。例: 対象 `sales_daily` の要件を新しく書く作業
* `d` — コマンドの説明の、その作業についての部分 -/
theorem task_rules_have_one_source (c : Checkers) (ctx : Assist.Context) (w : Assist.Work) :
    ∃ d ∈ Assist.workDescription.tasks, d.task = w.task ∧
      d.directives = (Assist.package c ctx w).directives.map fun r => (r, r.text) := by
  obtain ⟨d, hd, ht, hr, htext, _⟩ := Assist.workDescription_task w.task
  refine ⟨d, hd, ht, ?_⟩
  rw [(Assist.package_current c ctx w).2.2.2.2.2.2.1, ← hr, List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun x hx => ?_)
  exact Prod.ext rfl (htext x hx)

/-! ## B. Development driven by the formal specification -/

/-- 題名: 要件が「証明済み」と示されるなら、形式命題の無い条件は 1 つも無い

A requirement shown as proved has no condition without a proposition.

変数:
* `cs` — 条件ごとの命題の結果の並び。例: [[証明済み], [証明済み, 証明済み]]
* `c` — そのうちの条件 1 つの、命題の結果の並び -/
theorem proved_requirement_has_no_open_condition (cs : List (List Verify.Status.Verdict))
    (h : Verify.Status.requirementStatus cs = .proved) : ∀ c ∈ cs, c ≠ [] :=
  fun _ hc he => ((Verify.Status.requirementStatus_proved_iff cs).1 h).2.1 (he ▸ hc)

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

/-- 題名: 利用者のファイルへの許される書き込みは、呼び出しが指定した出力先か保存先への書き込みだけである

A permitted write to a file of the user goes into a directory the invocation names.

モデルの限界: 許可を決める定義についての保証で、プログラムがその範囲で動くことは証明していない。docs は、出力先の下にディレクトリを作って書き、前に作ったカタログのファイルを消す。この定義は、どちらも扱っていない。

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

/-- 題名: 目的・目標・手段の下にある条件を印ごとに数えた数の合計は、異なる要件の条件の数の合計に等しい

The conditions of a requirement several means need are counted once.

変数:
* `marks` — 要件ごとの、条件の印（証明済み、未証明、反例あり、未形式化、形式化済み）の並び
* `refs` — 下にある要件の参照。例: 2 つの手段がどちらも挙げた `R-01` を含む並び -/
theorem shared_condition_is_counted_once
    (marks : Catalog.ItemRef → List Verify.Status.Mark) (refs : List Catalog.ItemRef) :
    (Verify.Status.goalBreakdown marks refs).total =
      (refs.eraseDups.map fun r => (marks r).length).sum :=
  Verify.Status.goalBreakdown_total marks refs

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
* `x` — その要件と、Flowtract が加えたものかどうか
* `c` — 要件の条件
* `i` — カタログの項目
* `p` — カタログの項目の条件 -/
theorem catalog_keeps_every_condition (group : String) (s : Spec.System) :
    ∀ x ∈ Describe.Check.shownRequirements s, ∀ c ∈ x.2.conditions,
      ∃ i ∈ Describe.Check.systemItems group s, i.id = x.2.id ∧
        ∃ p ∈ i.parts, p.title = c.text ∧
          p.statements = c.propositions.map (fun q => (Describe.Check.propositionInfo x.1 q).statement) ∧
          p.description = c.description.sections := by
  intro x hr c hc
  have h := Describe.Check.systemItems_conditions group s
  have hm := List.mem_map_of_mem (f := fun x : Bool × Spec.Requirement => (s.target, x.2.id,
    x.2.conditions.map fun c => (c.text, c.propositions.map (fun q => (Describe.Check.propositionInfo x.1 q).statement),
      c.description.sections))) hr
  rw [← h] at hm
  obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at he
  have hc' := List.mem_map_of_mem (f := fun c : Spec.Condition => (c.text,
    c.propositions.map (fun q => (Describe.Check.propositionInfo x.1 q).statement), c.description.sections)) hc
  rw [← he.2.2] at hc'
  obtain ⟨p, hp, hq⟩ := List.mem_map.1 hc'
  simp only [Prod.mk.injEq] at hq
  exact ⟨i, hi, he.2.1, p, hp, hq.1, hq.2.1, hq.2.2⟩

/-! ## E. Texts and words -/

/-- 題名: 表示用の文だけが違う 2 つの要件体系は、ほかの入力が同じなら、検証の終わり方が同じである

Titles, purposes, the words of conditions and descriptions have no influence on a verification.

モデルの限界: 検証をもう一度行ったときの終わり方についての保証。保存してある検証結果が、今の対象の結果と認められるかどうかは述べない。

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

/-! ## H. Keeping what was given to users -/

/-- 題名: 前の版にあった要件は、今の版に同じ内容で残っているか、要件の差分に、無くなった要件か変わった要件として必ず挙がる

A requirement of the earlier version that is not in the present one as it was is listed by the
requirement difference, as removed or as changed.

モデルの限界: 要件どうしの比較についての保証。機能が製品から消えたのに、その要件が残っていることは、この比較には表れない。

変数:
* `old` — 前の版の要件の一覧
* `new` — 今の版の要件の一覧
* `o` — 前の版の要件。例: 今の版では削られた要件 `R-07`
* `n` — 今の版で、同じ対象の同じ番号の要件 -/
theorem dropped_requirement_is_listed (old new : List Catalog.GeneralItem) :
    ∀ o ∈ old, o ∈ new ∨ o ∈ (Catalog.requirementDelta old new).removed ∨
      ∃ n ∈ new, o.key = n.key ∧
        (o, n, Catalog.itemChanges o n) ∈ (Catalog.requirementDelta old new).changed :=
  (Catalog.requirementDelta_covers old new).2

end Principles

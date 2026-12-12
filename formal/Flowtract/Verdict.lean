/-!
# Flowtract.Verdict — classification of checked evidence and the result shown to the user

`classify` maps an `Observation` to a verdict. An observation is **computed by the
trusted checkers from the submitted artifacts** (`Flowtract.observeWith`), never copied
from an untrusted report. The link between checker results and the mathematical
propositions is established in `Flowtract.Verification` (`verify_semantic_sound`).

Rules of the internal classification (`Verdict`, seven values):
* tool failure declared by the author of the evidence → error; construct without formal
  semantics, as declared by the author → unsupported (a failure of Flowtract's own
  checkers is not an observation: it ends the run as a processing failure);
* timeout / exhausted search → unknown (a failed search is never a refutation);
* counterexample re-validated under the *stated* assumptions → refuted;
  a submitted counterexample that fails validation → error;
* proof: statement differs from the stated one → error; the kernel re-check or the audit
  of axiom dependencies fails → error;
* the stated assumption set is shown contradictory, or the proof uses only stated
  assumptions and the set it uses is shown contradictory → invalid assumptions;
* proof uses only stated assumptions and the **stated set** is witnessed satisfiable →
  proved;
* proof uses an assumption that is not stated, the stated set is witnessed satisfiable
  and the used set is witnessed satisfiable or shown contradictory → conditional. A
  contradiction among assumptions the specification does not state says nothing about the
  stated ones: such a proof is "not proved, unstated assumption", and it never counts
  against another proof of the same proposition;
* otherwise (a satisfiability witness is missing) → unknown, while the fact that the
  proof was kernel-checked is recorded separately (`kernelChecked`).

The postcondition guarantee and the success guarantee are separate obligations
(`ObligationKind`), each classified on its own.

What a person is shown is coarser (`Result`): proved, not proved, counterexample. Every
verdict other than proved and refuted is "not proved", with its reason
(`NotProvedReason`). A conditional proof is never shown as proved, and a technical
failure is never shown as a counterexample (`result_proved_iff`, `result_refuted_iff`,
`failure_not_decisive`).
-/

namespace Flowtract

/-- 意味: 内容から決まる識別子（ダイジェスト）。SQL、命題の文、仮定の定義、証拠などの成果物を、
その内容そのもので特定するための文字列。

例: ノード stg_orders のコンパイル済み SQL から計算したハッシュ値。 -/
abbrev Digest := String

/-- Assumption references: id and digest of the stated definition.

意味: 仮定の集まり。仮定一つは、名前と、その定義を指す識別子（ダイジェスト）の組で表す。

例: 仮定「order_id は NULL でない」と仮定「amount は 0 以上」の二件。 -/
abbrev AssumptionSet := List (String × Digest)

/-- 意味: 証拠一件に対する判定。証明済み、条件付き、反証、不明、対象外、仮定不正、エラーの
七つのどれか一つ。

例: 検査を通った証明が、明示された仮定だけを使い、その仮定が同時に成り立ちうると確認されて
いれば「証明済み」。 -/
inductive Verdict where
  /-- 意味: 判定「証明済み」。証明が検査を通り、明示された仮定だけを使い、明示された仮定が同時に
  成り立ちうることも確認されている。 -/
  | proved
  /-- 意味: 判定「条件付き」。証明は検査を通ったが、要件に明示されていない仮定を使っている。
  明示された仮定が同時に成り立ちうることは確認されている。証明が使った仮定は、同時に成り立ち
  うると確認されているか、矛盾していると示されている（後者の証明は中身の無い証明であり、検査器が
  確かめた事実 `Observation` にその旨が残る）。どちらの場合も、明示された仮定のもとでの証明では
  ない。 -/
  | conditional
  /-- 意味: 判定「反証」。提出された反例が、明示された仮定のもとで確かに反例であると確認された。 -/
  | refuted
  /-- 意味: 判定「不明」。時間切れ、探索の打ち切り、または仮定が同時に成り立ちうることの確認が
  欠けているため、証明とも反証とも言えない。 -/
  | unknown
  /-- 意味: 判定「対象外」。形式的な意味が定められていない構文が含まれ、何も結論しない。 -/
  | unsupported
  /-- 意味: 判定「仮定不正」。明示された仮定が互いに矛盾していると示された。または、明示された
  仮定だけを使う証明について、その証明が使った仮定が互いに矛盾していると示された。明示されて
  いない仮定を使う証明の、使った仮定の矛盾は、ここには入らない（判定は「条件付き」）。 -/
  | invalidAssumptions
  /-- 意味: 判定「エラー」。証拠を作った側のツールの失敗の申告、証明の文が要件の文と違う、証明の再検査や依存の監査に
  失敗、提出された反例が確認できない、のいずれか。 -/
  | error
  deriving DecidableEq, Repr

/-- Postcondition (partial correctness) and success guarantee are judged apart.

意味: 保証の種類。「事後条件」（実行が成功したなら結果が条件を満たす）と「実行成功の保証」
（実行が必ず成功する）の二つで、別々に判定される。

例: 要件 REQ-SALES-01 の「売上金額は負にならない」は事後条件。 -/
inductive ObligationKind where
  /-- 意味: 保証の種類「事後条件」。実行が成功したとき、その結果が条件を満たすこと。 -/
  | post
  | success
  deriving DecidableEq, Repr

/-- Result of a satisfiability checker on a stored witness / refutation artifact.

意味: 仮定の集まりが同時に成り立ちうるかどうかを、保管された成果物から検査した結果。
確認済み、矛盾、未検査のどれか。

例: 仮定をすべて満たすデータの実例が提出され、検査を通れば「確認済み」。 -/
inductive SatResult where
  /-- 意味: 仮定をすべて同時に満たす実例があることが確認された。 -/
  | witnessed
  /-- 意味: 仮定が互いに矛盾している（同時には成り立たない）ことが示された。 -/
  | contradictory
  | unchecked
  deriving DecidableEq, Repr

/-- What the trusted checkers established about one attempt.

意味: 証拠一件について、信頼する検査器が確かめた事実。判定はこの事実だけから決まり、提出者の
自己申告からは決まらない。

例: 「証明であり、文は要件と一致、再検査と監査は合格、明示された仮定だけを使用、明示された仮定
は同時に成り立ちうると確認済み」という事実。 -/
inductive Observation where
  /-- 意味: 証拠は証明である。証明の文が要件の文と一致するか（`statementMatches`）、再検査と
  依存の監査に合格したか（`kernelAndAuditOk`）、明示された仮定だけを使っているか
  （`withinStated`）、明示された仮定が同時に成り立ちうるか（`statedSat`）、証明が使った仮定が
  同時に成り立ちうるか（`usedSat`）を記録する。 -/
  | proof (statementMatches : Bool) (kernelAndAuditOk : Bool) (withinStated : Bool)
      (statedSat : SatResult) (usedSat : SatResult)
  /-- 意味: 証拠は反例である。明示された仮定のもとで確かに反例だと確認できたか（`valid`）を
  記録する。 -/
  | counterexample (valid : Bool)
  /-- 意味: 証明や反例の探索が時間切れで終わった。 -/
  | timeout
  /-- 意味: 探索を尽くしたが、証明も反例も見つからなかった。 -/
  | exhausted
  /-- 意味: 証拠を作った側が、対応範囲の外にある処理を含むため証明も反例も作れなかったと申告した。 -/
  | unsupported
  /-- 意味: 証拠を作った側が、自分の探索のツールが失敗したと申告した。Flowtract 自身の検査の
  失敗ではない。 -/
  | toolFailure
  deriving DecidableEq, Repr

/-- Every assumption used by the proof is a stated one (same id and digest). -/
def withinStated (stated used : AssumptionSet) : Bool := used.all stated.contains

/-- 意味: 検査器が確かめた事実から、証拠一件への判定を決める関数。ツールの失敗は「エラー」、
形式的な意味のない構文は「対象外」、時間切れと探索の打ち切りは「不明」、確認できた反例は「反証」
（確認できなければ「エラー」）。証明は、文の不一致や再検査・監査の失敗なら「エラー」、明示された
仮定の矛盾が示されれば「仮定不正」。明示された仮定だけを使う証明は、使った仮定の矛盾が示されれば
「仮定不正」、明示された仮定が同時に成り立ちうると確認済みなら「証明済み」。明示されていない仮定を
使う証明は、明示された仮定が確認済みで、使った仮定が確認済みか矛盾と示されていれば「条件付き」。
それ以外は「不明」。

ここで言う「ツールの失敗」「対象外」は、証拠を作った側が自分の探索について申告したものである
（`Artifact.toolFailure`、`Artifact.unsupported`）。Flowtract 自身の検査の失敗は証拠としては
表されず、判定にもならない。

例: 探索が時間切れで終わった証拠の判定は「不明」であり、「反証」にはならない。明示されていない
仮定 A9 を使い、A9 を含む仮定の矛盾が示された証明の判定は「条件付き」であり、「仮定不正」には
ならない。 -/
def classify : Observation → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof sm ok w aS uS =>
    if sm = false then .error
    else if ok = false then .error
    else if aS = .contradictory then .invalidAssumptions
    else if w = true then
      (if uS = .contradictory then .invalidAssumptions
       else if aS = .witnessed then .proved else .unknown)
    else if aS = .witnessed ∧ uS ≠ .unchecked then .conditional
    else .unknown

/-- Recorded separately from the verdict. -/
def kernelChecked : Observation → Bool
  | .proof sm ok _ _ _ => sm && ok
  | _ => false

theorem classify_proved_iff (o : Observation) :
    classify o = .proved ↔
      ∃ uS, o = .proof true true true .witnessed uS ∧ uS ≠ .contradictory := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- A proof that the checkers accepted within the stated assumptions: the declared goal is
the generated one, the kernel check and the audit passed, and only stated assumptions are
used. Whether a satisfiability witness for the stated assumptions exists, and whether a
contradiction of assumptions was shown, is not read.

意味: 検査器が確かめた事実が「検査と監査を通り、明示された仮定だけを使う証明」であるかどうか。
証明の文が生成された証明目標と一致し、再検査と依存の監査に合格し、明示された仮定だけを使って
いれば真。仮定が同時に成り立ちうることの確認（充足可能性の証人）があるかどうか、仮定の矛盾が
示されているかどうかは見ない。判定「証明済み」にはこれに加えて充足可能性の確認が要る
（`classify_proved_iff`）。同じ命題に確認済みの反例もあるときに「証拠の矛盾」と数えるのは、
この性質を持つ証明である。

例: 検査と監査を通り、明示された仮定だけを使うが、仮定の充足可能性の証人が添えられていない証明は
真（判定は「不明」）。明示されていない仮定を使う証明は偽。 -/
def Observation.checkedProof : Observation → Bool
  | .proof sm ok w _ _ => sm && ok && w
  | _ => false

/-- **「検査と監査を通り、明示された仮定だけを使う証明」であるかどうかは、充足可能性の検査の結果に
依らない。**

変数:
* `sm` — 証明の文が要件の文と一致するかどうか。例: 一致していれば真
* `ok` — 証明の再検査と依存の監査に合格したかどうか。例: 合格していれば真
* `w` — 証明が明示された仮定だけを使っているかどうか。例: 明示された仮定だけなら真
* `aS` — 明示された仮定が同時に成り立ちうるかの検査結果。例: 「未検査」
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
* `aS'` — 明示された仮定についての、別の検査結果。例: 「矛盾」
* `uS'` — 証明が使った仮定についての、別の検査結果。例: 「未検査」 -/
theorem Observation.checkedProof_ignores_sat (sm ok w : Bool) (aS uS aS' uS' : SatResult) :
    (Observation.proof sm ok w aS uS).checkedProof =
      (Observation.proof sm ok w aS' uS').checkedProof := rfl

/-- **判定「証明済み」の証明は、検査と監査を通り、明示された仮定だけを使う証明である。**

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「証明であり、検査と監査に合格し、明示された仮定は確認済み」という事実 -/
theorem classify_proved_checkedProof (o : Observation) (h : classify o = .proved) :
    o.checkedProof = true := by
  obtain ⟨uS, rfl, _⟩ := (classify_proved_iff o).1 h
  rfl

/-- **検査と監査を通り、明示された仮定だけを使う証明の判定は、「証明済み」「不明」「仮定不正」の
どれかである。** 「証明済み」になるのは明示された仮定が同時に成り立ちうると確認され、矛盾が
示されていないときだけで、充足可能性の確認が無ければ「不明」、仮定の矛盾が示されていれば
「仮定不正」。

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「証明であり、検査と監査に合格し、明示された仮定だけを使い、仮定は未検査」という事実 -/
theorem checkedProof_verdict (o : Observation) (h : o.checkedProof = true) :
    classify o = .proved ∨ classify o = .unknown ∨ classify o = .invalidAssumptions := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;>
      simp_all [classify, Observation.checkedProof]
  | counterexample v => cases h
  | timeout | exhausted | unsupported | toolFailure => cases h

/-- 変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「証明であり、明示されていない仮定を使っている」という事実
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」 -/
theorem classify_conditional_iff (o : Observation) :
    classify o = .conditional ↔
      ∃ uS, o = .proof true true false .witnessed uS ∧ uS ≠ .unchecked := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- 変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「反例であり、確かに反例だと確認できた」という事実
-/
theorem classify_refuted_iff (o : Observation) :
    classify o = .refuted ↔ o = .counterexample true := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- A contradiction in the stated set, or in the set used by a proof that uses only stated
assumptions, is reported as INVALID_ASSUMPTIONS whenever the proof itself checks.

変数:
* `w` — 証明が明示された仮定だけを使っているかどうか。例: 明示された仮定だけなら真
* `aS` — 明示された仮定が同時に成り立ちうるかの検査結果。例: 「矛盾」
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
-/
theorem contradiction_invalid (w : Bool) (aS uS : SatResult)
    (h : aS = .contradictory ∨ (w = true ∧ uS = .contradictory)) :
    classify (.proof true true w aS uS) = .invalidAssumptions := by
  cases w <;> cases aS <;> cases uS <;> simp_all [classify]

/-- **仮定不正と判定されるのは、明示された仮定の矛盾が示されたとき、または明示された仮定だけを
使う証明の使った仮定の矛盾が示されたとき、かつそのときに限る**（証明は文が一致し、再検査と監査を
通っている）。仕様が明示していない仮定を使う証明について、その使った仮定の矛盾が示されただけでは、
仮定不正にはならない。

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「証明であり、明示された仮定の矛盾が示された」という事実
* `w` — 証明が明示された仮定だけを使っているかどうか。例: 明示された仮定だけなら真
* `aS` — 明示された仮定が同時に成り立ちうるかの検査結果。例: 「矛盾」
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」 -/
theorem classify_invalidAssumptions_iff (o : Observation) :
    classify o = .invalidAssumptions ↔
      ∃ w aS uS, o = .proof true true w aS uS ∧
        (aS = .contradictory ∨ (w = true ∧ uS = .contradictory)) := by
  cases o with
  | proof sm ok w aS uS =>
    constructor
    · intro h
      refine ⟨w, aS, uS, ?_, ?_⟩ <;>
        (cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp_all [classify])
    · rintro ⟨w', aS', uS', he, h⟩
      cases he
      exact contradiction_invalid _ _ _ h
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- **仕様が明示していない仮定を使う証明は、使った仮定の矛盾が示されても「条件付き」である**
（明示された仮定が同時に成り立ちうると確認されているとき）。明示されていない仮定どうしの矛盾は、
明示された仮定については何も言わないので、同じ命題のほかの証明と食い違う証拠にはならない。

変数:
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「矛盾」 -/
theorem unstated_contradiction_conditional (uS : SatResult) (h : uS ≠ .unchecked) :
    classify (.proof true true false .witnessed uS) = .conditional := by
  cases uS <;> simp_all [classify]

/-- Without a satisfiability witness for the *stated* set, never PROVED or
CONDITIONAL, even if the used set is witnessed.

変数:
* `sm` — 証明の文が要件の文と一致するかどうか。例: 一致していれば真
* `ok` — 証明の再検査と依存の監査に合格したかどうか。例: 合格していれば真
* `w` — 証明が明示された仮定だけを使っているかどうか。例: 明示されていない仮定を使っていれば偽
* `aS` — 明示された仮定が同時に成り立ちうるかの検査結果。例: 「未検査」
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
-/
theorem stated_unwitnessed_not_accepted (sm ok w : Bool) (aS uS : SatResult)
    (h : aS ≠ .witnessed) :
    classify (.proof sm ok w aS uS) ≠ .proved ∧ classify (.proof sm ok w aS uS) ≠ .conditional := by
  cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp_all [classify]

/-- Missing satisfiability evidence yields UNKNOWN, while the kernel check is
still recorded. -/
example : classify (.proof true true true .unchecked .witnessed) = .unknown ∧
    kernelChecked (.proof true true true .unchecked .witnessed) = true := by decide

/-- A failed search is never a refutation. -/
theorem search_failure_unknown : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=
  ⟨rfl, rfl⟩

example : classify (.counterexample false) = .error := rfl

/-- A proof whose statement differs from the stated one, or whose kernel re-check or audit
fails, is an error.

変数:
* `ok` — 証明の再検査と依存の監査に合格したかどうか。例: 監査に失敗していれば偽
* `w` — 証明が明示された仮定だけを使っているかどうか。例: 明示された仮定だけなら真
* `aS` — 明示された仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
-/
theorem mismatch_or_audit_failure_error (ok w : Bool) (aS uS : SatResult) :
    classify (.proof false ok w aS uS) = .error ∧ classify (.proof true false w aS uS) = .error := by
  constructor <;> simp [classify]

/-- An assumption that the specification does not state never yields PROVED.

変数:
* `sm` — 証明の文が要件の文と一致するかどうか。例: 一致していれば真
* `ok` — 証明の再検査と依存の監査に合格したかどうか。例: 合格していれば真
* `aS` — 明示された仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
-/
theorem unstated_assumption_not_proved (sm ok : Bool) (aS uS : SatResult) :
    classify (.proof sm ok false aS uS) ≠ .proved := by
  intro h
  obtain ⟨_, he, _⟩ := (classify_proved_iff _).1 h
  cases he

/-! ## The result shown to the user -/

/-- 意味: 利用者に示す結果。証明済み、未証明、反例ありの三つのどれか一つ。内部の七つの判定
（`Verdict`）を、利用者が読む三つにまとめたもの。総合評価や成熟度の点数ではない。

例: 探索が時間切れで終わった命題の結果は「未証明」であり、「反例あり」にはならない。 -/
inductive Result where
  /-- 意味: 結果「証明済み」。検査を通った証明が、明示された仮定だけを使い、その仮定が同時に
  成り立ちうることも確認されている。 -/
  | proved
  /-- 意味: 結果「未証明」。証明済みとも反例ありとも言えない。理由は `NotProvedReason` で示す。 -/
  | notProved
  /-- 意味: 結果「反例あり」。提出された反例が、明示された仮定のもとで確かに反例であると確認
  された。 -/
  | refuted
  deriving DecidableEq, Repr

/-- 意味: 結果が「未証明」である理由。証拠が出されていない、証拠どうしが食い違う、明示されて
いない仮定の使用、仮定の矛盾、不明、対応範囲外、エラー、入力が使えない、のどれか一つ。はじめの
二つは命題に出された証拠の全体について言う理由、最後の一つは証拠を見る前に決まる理由で、残りは
証拠一件への判定から決まる理由（`Verdict.reason`）である。

例: 証明は検査を通ったが、要件に書かれていない仮定「order_id は重複しない」を使っていれば
「明示されていない仮定の使用」。証明が一件も出されていなければ「証拠なし」。 -/
inductive NotProvedReason where
  /-- 意味: この命題への証拠が一件も出されていない。証明を試みて失敗したのではなく、試みが無い。 -/
  | noEvidence
  /-- 意味: 検査を通った証明がある一方で、確認済みの反例、または仮定の矛盾も出されている。検査器の
  答えどうしが食い違っているので、証明済みとも反例ありともしない。 -/
  | conflictingEvidence
  /-- 意味: 証明は検査を通ったが、仕様が明示していない仮定を使っている。条件付きの証明であり、
  無条件の証明としては示さない。使った仮定の矛盾が示されている場合も、この理由になる。 -/
  | unstatedAssumption
  /-- 意味: 明示された仮定が互いに矛盾していると示された。または、明示された仮定だけを使う証明の
  使った仮定が互いに矛盾していると示された。 -/
  | invalidAssumptions
  /-- 意味: 時間切れ、探索の打ち切り、または仮定が同時に成り立ちうることの確認が欠けている。 -/
  | unknown
  /-- 意味: 対応範囲の外にある処理が含まれ、何も結論しない。検査によって実行環境か依存閉包が
  対応範囲外と分かった場合と、証拠を作った側が「対応範囲外」と申告した場合（`Artifact.unsupported`）
  の両方がこの理由になる。前者の検証は「対応範囲外」（終了コード 4）で終わり、後者だけなら命題が
  未証明であるにとどまる。 -/
  | unsupported
  /-- 意味: 証明目標の不一致、証明の再検査や依存の監査の失敗、確認できない反例、証拠を作った側が
  申告したツールの失敗。Flowtract 自身の検査の失敗はここには入らない（それは報告を伴わない
  処理エラーとして終わる）。 -/
  | error
  /-- 意味: 証拠の中身を見る前に、検査が成り立たない。実装の版の入力が使えない（依存グラフや実行
  設定が読めない、依存閉包がコンパイル済み成果物のものと一致しない）、または命題の文が要件
  ライブラリに定義されていないか対象テーブルとその列の型に合わない。 -/
  | unusableInput
  deriving DecidableEq, Repr

/-- 意味: 内部の判定から、利用者に示す結果を決める対応。「証明済み」は証明済み、「反証」は
反例あり、それ以外の五つはすべて未証明。

例: 判定「条件付き」の結果は「未証明」。 -/
def Verdict.result : Verdict → Result
  | .proved => .proved
  | .refuted => .refuted
  | .conditional | .unknown | .unsupported | .invalidAssumptions | .error => .notProved

/-- 意味: 証拠一件への内部の判定から、未証明の理由を決める対応。結果が証明済みまたは反例ありの
判定には理由が無い。「証拠なし」「証拠の食い違い」「入力が使えない」は証拠一件からは決まらない
ので、ここには現れない（`Verdict.reason_of_evidence`）。

例: 判定「エラー」の理由は「エラー」。判定「証明済み」には理由が無い。 -/
def Verdict.reason : Verdict → Option NotProvedReason
  | .proved | .refuted => none
  | .conditional => some .unstatedAssumption
  | .invalidAssumptions => some .invalidAssumptions
  | .unknown => some .unknown
  | .unsupported => some .unsupported
  | .error => some .error

/-- **結果が「証明済み」になるのは、判定が「証明済み」のときだけである。** 条件付きの証明は
証明済みとして示されない。

変数:
* `v` — 証拠一件への内部の判定。例: 「条件付き」 -/
theorem result_proved_iff (v : Verdict) : v.result = .proved ↔ v = .proved := by
  cases v <;> simp [Verdict.result]

/-- **結果が「反例あり」になるのは、判定が「反証」のときだけである。**

変数:
* `v` — 証拠一件への内部の判定。例: 「エラー」 -/
theorem result_refuted_iff (v : Verdict) : v.result = .refuted ↔ v = .refuted := by
  cases v <;> simp [Verdict.result]

/-- **未証明の結果には必ず理由があり、理由があるのは未証明の結果だけである。**

変数:
* `v` — 証拠一件への内部の判定。例: 「不明」
* `x` — その判定に付く未証明の理由。例: 「不明」 -/
theorem reason_some_iff (v : Verdict) : (∃ x, v.reason = some x) ↔ v.result = .notProved := by
  cases v <;> simp [Verdict.result, Verdict.reason]

/-- 証拠一件への判定から決まる理由は、「証拠なし」にも「証拠の食い違い」にも「入力が使えない」
にもならない。

変数:
* `v` — 証拠一件への内部の判定。例: 「不明」 -/
theorem Verdict.reason_of_evidence (v : Verdict) :
    v.reason ≠ some .noEvidence ∧ v.reason ≠ some .conflictingEvidence ∧
      v.reason ≠ some .unusableInput := by
  cases v <;> simp [Verdict.reason]

/-- **技術的な失敗、対応範囲外、時間切れ、探索の打ち切りは、証明済みにも反例ありにもならない。**
結果は必ず「未証明」である。

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「証拠を作った側がツールの失敗を申告した」という事実 -/
theorem failure_not_decisive (o : Observation)
    (h : o = .toolFailure ∨ o = .unsupported ∨ o = .timeout ∨ o = .exhausted) :
    (classify o).result = .notProved := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- **確認できない反例は、反例ありとして示されない。**

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「反例として提出されたが確認できなかった」という事実 -/
theorem unvalidated_counterexample_not_refuted :
    (classify (.counterexample false)).result = .notProved := rfl

end Flowtract

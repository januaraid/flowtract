/-!
# Flowtract.Verdict — verdict classification
(REQ-12, REQ-13, REQ-25, REQ-28, REQ-29; I-01, Q-01, Q-02, Q-03, Q-07, Q-10; RV-03)

`classify` maps an `Observation` to a verdict. An observation is **computed by the
trusted checkers from stored artifacts** (`Flowtract.Gate.observe`), never copied from an
untrusted report (REQ-18, REQ-30, RV-02). The link between checker results and the
mathematical propositions is established in `Flowtract.Gate` (`gate_semantic_sound`).

Rules (I-01 decided; Q-01..Q-03, Q-10 per owner direction of 2026-12-09):
* tool failure → ERROR; construct without formal semantics → UNSUPPORTED;
* timeout / exhausted search → UNKNOWN (Q-02: a failed search is never a refutation);
* counterexample re-validated under the *stated* assumptions → REFUTED;
  a submitted counterexample that fails validation → ERROR (Q-02);
* proof: statement differs from the stated one → ERROR (REQ-29); the kernel re-check
  or the audit of axiom dependencies fails → ERROR (Q-01);
* the stated assumption set *or* the set the proof uses is shown contradictory →
  INVALID_ASSUMPTIONS (Q-03, RV-03);
* proof uses only stated assumptions and the **stated set** is witnessed
  satisfiable → PROVED (I-01: no data snapshot involved);
* proof uses an assumption that is not stated, and both the stated set and the used set are
  witnessed satisfiable → CONDITIONAL (Q-10);
* otherwise (a satisfiability witness is missing) → UNKNOWN (Q-10), while the fact that
  the proof was kernel-checked is recorded separately (`kernelChecked`).

Q-07: the postcondition guarantee and the success guarantee are separate obligations
(`ObligationKind`), each classified on its own.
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
  明示された仮定も、使われた仮定も、同時に成り立ちうることは確認されている。 -/
  | conditional
  /-- 意味: 判定「反証」。提出された反例が、明示された仮定のもとで確かに反例であると確認された。 -/
  | refuted
  /-- 意味: 判定「不明」。時間切れ、探索の打ち切り、または仮定が同時に成り立ちうることの確認が
  欠けているため、証明とも反証とも言えない。 -/
  | unknown
  /-- 意味: 判定「対象外」。形式的な意味が定められていない構文が含まれ、何も結論しない。 -/
  | unsupported
  /-- 意味: 判定「仮定不正」。明示された仮定、または証明が使った仮定が、互いに矛盾していると
  示された。 -/
  | invalidAssumptions
  /-- 意味: 判定「エラー」。ツールの失敗、証明の文が要件の文と違う、証明の再検査や依存の監査に
  失敗、提出された反例が確認できない、のいずれか。 -/
  | error
  deriving DecidableEq, Repr

/-- Q-07: postcondition (partial correctness) and success guarantee are judged apart.

意味: 保証の種類。「事後条件」（実行が成功したなら結果が条件を満たす）と「実行成功の保証」
（実行が必ず成功する）の二つで、別々に判定される。

例: 要件 REQ-01 の「売上金額は負にならない」は事後条件。 -/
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
  | unsupported
  | toolFailure
  deriving DecidableEq, Repr

/-- Every assumption used by the proof is a stated one (same id and digest). -/
def withinStated (stated used : AssumptionSet) : Bool := used.all stated.contains

/-- 意味: 検査器が確かめた事実から、証拠一件への判定を決める関数。ツールの失敗は「エラー」、
形式的な意味のない構文は「対象外」、時間切れと探索の打ち切りは「不明」、確認できた反例は「反証」
（確認できなければ「エラー」）。証明は、文の不一致や再検査・監査の失敗なら「エラー」、仮定の矛盾
が示されれば「仮定不正」、明示された仮定だけを使いその仮定が同時に成り立ちうると確認済みなら
「証明済み」、明示されていない仮定を使い両方の仮定が確認済みなら「条件付き」、それ以外は「不明」。

例: 探索が時間切れで終わった証拠の判定は「不明」であり、「反証」にはならない。 -/
def classify : Observation → Verdict
  | .toolFailure => .error
  | .unsupported => .unsupported
  | .timeout => .unknown
  | .exhausted => .unknown
  | .counterexample v => if v then .refuted else .error
  | .proof sm ok w aS uS =>
    if sm = false then .error
    else if ok = false then .error
    else if aS = .contradictory ∨ uS = .contradictory then .invalidAssumptions
    else if w = true then (if aS = .witnessed then .proved else .unknown)
    else if aS = .witnessed ∧ uS = .witnessed then .conditional
    else .unknown

/-- Recorded separately from the verdict (Q-10). -/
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

theorem classify_conditional_iff (o : Observation) :
    classify o = .conditional ↔ o = .proof true true false .witnessed .witnessed := by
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

/-- Q-03 / RV-03: a contradiction in the stated set or in the used set is reported as
INVALID_ASSUMPTIONS whenever the proof itself checks.

変数:
* `w` — 証明が明示された仮定だけを使っているかどうか。例: 明示されていない仮定を使っていれば偽
* `aS` — 明示された仮定が同時に成り立ちうるかの検査結果。例: 「矛盾」
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
-/
theorem contradiction_invalid (w : Bool) (aS uS : SatResult)
    (h : aS = .contradictory ∨ uS = .contradictory) :
    classify (.proof true true w aS uS) = .invalidAssumptions := by
  cases w <;> cases aS <;> cases uS <;> simp_all [classify]

/-- RV-03: without a satisfiability witness for the *stated* set, never PROVED or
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

/-- Q-10: missing satisfiability evidence yields UNKNOWN, while the kernel check is
still recorded. -/
example : classify (.proof true true true .unchecked .witnessed) = .unknown ∧
    kernelChecked (.proof true true true .unchecked .witnessed) = true := by decide

/-- Q-02 / REQ-28. -/
theorem search_failure_unknown : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=
  ⟨rfl, rfl⟩

example : classify (.counterexample false) = .error := rfl

/-- REQ-29 / Q-01.

変数:
* `ok` — 証明の再検査と依存の監査に合格したかどうか。例: 監査に失敗していれば偽
* `w` — 証明が明示された仮定だけを使っているかどうか。例: 明示された仮定だけなら真
* `aS` — 明示された仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」
-/
theorem mismatch_or_audit_failure_error (ok w : Bool) (aS uS : SatResult) :
    classify (.proof false ok w aS uS) = .error ∧ classify (.proof true false w aS uS) = .error := by
  constructor <;> simp [classify]

/-- REQ-09: an assumption that the specification does not state never yields PROVED.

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

end Flowtract

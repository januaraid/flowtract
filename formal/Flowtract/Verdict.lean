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
  against another proof of the same proposition. (The satisfiability artifacts that come
  with a proof using an unstated assumption take part in no anomaly either: the anomaly
  about assumption sets — a witness for a set and a contradiction of a set contained in
  it —, `Flowtract.SatConflict`, reads only the artifacts that come with
  a proof that passes the checks and uses only stated assumptions, `Observation.statedSat`,
  `Observation.usedSat`.)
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

/-- Two assumption lists are the same assumption set: each identity (id and digest of the
definition) of one occurs in the other. Order and repetition do not matter. This is how
assumption sets are compared wherever the question is "the same set" (`withinStated`
compares by membership in the same way); a proof goal, by contrast, is compared as written.

意味: 二つの前提の並びが、集合として同じであるかどうか。一方に現れる前提の識別（名前と定義の
識別子の組）がどれも他方に現れ、逆も成り立てば真。並び順と重複は問わない。「明示された前提だけを
使う」の判定（`withinStated`）と同じく、識別の所属で比べる。

例: 前提 A1・A2 の並びと、A2・A1・A2 の並びは同じ集合。A1 だけの並びと A1・A2 の並びは違う集合。 -/
def sameAssumptions (a b : AssumptionSet) : Bool := withinStated a b && withinStated b a

/-- 題名: 2 つの前提の並びが集合として同じであるのは、どの前提も一方に現れるとき他方にも現れるとき、かつそのときに限る

**二つの前提の並びが集合として同じであるのは、どの前提の識別も、一方に現れることと他方に
現れることが同じであるとき、かつそのときに限る。**

変数:
* `a` — 前提の並び。例: A1・A2
* `b` — もう一つの前提の並び。例: A2・A1
* `x` — 前提一件の識別。例: 名前 A1 とその定義の識別子の組 -/
theorem sameAssumptions_iff (a b : AssumptionSet) :
    sameAssumptions a b = true ↔ ∀ x, x ∈ a ↔ x ∈ b := by
  simp only [sameAssumptions, withinStated, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem]
  exact ⟨fun h x => ⟨fun hx => h.2 x hx, fun hx => h.1 x hx⟩,
    fun h => ⟨fun x hx => (h x).2 hx, fun x hx => (h x).1 hx⟩⟩

theorem sameAssumptions_refl (a : AssumptionSet) : sameAssumptions a a = true :=
  (sameAssumptions_iff a a).2 fun _ => Iff.rfl

theorem sameAssumptions_symm {a b : AssumptionSet} (h : sameAssumptions a b = true) :
    sameAssumptions b a = true :=
  (sameAssumptions_iff b a).2 fun x => ((sameAssumptions_iff a b).1 h x).symm

theorem sameAssumptions_trans {a b d : AssumptionSet} (h₁ : sameAssumptions a b = true)
    (h₂ : sameAssumptions b d = true) : sameAssumptions a d = true :=
  (sameAssumptions_iff a d).2 fun x =>
    ((sameAssumptions_iff a b).1 h₁ x).trans ((sameAssumptions_iff b d).1 h₂ x)

/-- The assumption list `a` is, as a set, contained in the assumption list `b`: every
identity (id and digest of the definition) of `a` occurs in `b`. Order and repetition do
not matter; equal sets are contained in each other.

意味: 前提の並び `a` が、集合として、前提の並び `b` に含まれるかどうか。`a` に現れる前提の識別
（名前と定義の識別子の組）がどれも `b` に現れれば真。並び順と重複は問わない。集合として同じ
並びは、互いに含まれる。

例: A1 だけの並びは、A2・A1 の並びに含まれる。A1・A3 の並びは、A1・A2 の並びに含まれない。 -/
def subAssumptions (a b : AssumptionSet) : Bool := withinStated b a

/-- 題名: 前提の並びが集合として別の並びに含まれるのは、その並びのどの前提も別の並びに現れるとき、かつそのときに限る

**前提の並び `a` が集合として `b` に含まれるのは、`a` に現れる前提の識別がどれも `b` に
現れるとき、かつそのときに限る。**

変数:
* `a` — 前提の並び。例: A1
* `b` — もう一つの前提の並び。例: A2・A1
* `x` — 前提一件の識別。例: 名前 A1 とその定義の識別子の組 -/
theorem subAssumptions_iff (a b : AssumptionSet) :
    subAssumptions a b = true ↔ ∀ x ∈ a, x ∈ b := by
  simp [subAssumptions, withinStated, List.all_eq_true]

/-- 集合として同じであるとは、互いに含まれることである。 -/
theorem sameAssumptions_iff_sub (a b : AssumptionSet) :
    sameAssumptions a b = true ↔ subAssumptions a b = true ∧ subAssumptions b a = true := by
  simp only [sameAssumptions, subAssumptions, Bool.and_eq_true]
  exact And.comm

theorem subAssumptions_trans {a b d : AssumptionSet} (h₁ : subAssumptions a b = true)
    (h₂ : subAssumptions b d = true) : subAssumptions a d = true :=
  (subAssumptions_iff a d).2 fun x hx =>
    (subAssumptions_iff b d).1 h₂ x ((subAssumptions_iff a b).1 h₁ x hx)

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

/-- 題名: 判定が証明済みになるのは、目標が一致し再検査と監査を通り、明示された前提だけを使い、その充足が確認済みで、使った前提の矛盾が示されていない証明のとき、かつそのときに限る -/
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

/-- The result of the satisfiability check of the *stated* assumptions that comes with a
proof the checkers accepted for the generated goal within the stated assumptions (statement
matches, kernel check and audit passed, only stated assumptions used: `checkedProof`). For
anything else: unchecked. This is what the anomaly about an assumption set
(`Flowtract.SatConflict`) reads. The artifact that comes with a proof using an assumption
the specification does not state is not read here (the verdict of that proof, `classify`,
is a separate matter and is unchanged: a valid contradiction of the stated set makes it
"invalid assumptions").

意味: 検査器が確かめた事実から読み取る、明示された仮定の充足可能性の検査結果。証明の文が生成
された証明目標と一致し、再検査と依存の監査に合格し、明示された仮定だけを使う証明
（`checkedProof`）に添えられた検査結果だけを読む。それ以外の証拠（文の一致しない証明、検査に
通らない証明、明示されていない仮定を使う証明、反例、時間切れなど）では「未検査」。前提の集合に
ついての検査器の答えの食い違い（`Flowtract.SatConflict`）が数えるのは、ここで読まれる結果だけで
ある。明示されていない仮定を使う証明に添えられた、明示された仮定の矛盾の証明は、ここでは読まれ
ない（その証明の判定は別であり、変わらない: 判定の定義 `classify` により「仮定不正」になる）。

例: 検査を通り、明示された仮定だけを使う証明に、明示された仮定をすべて満たす実例が添えられ、
それが検査を通れば「確認済み」。明示されていない仮定 A9 を使う証明に添えられたものは「未検査」。 -/
def Observation.statedSat : Observation → SatResult
  | .proof sm ok w aS _ => if sm && ok && w then aS else .unchecked
  | _ => .unchecked

/-- The result of the satisfiability check of the assumptions the proof *uses* that comes
with a proof the checkers accepted for the generated goal within the stated assumptions
(statement matches, kernel check and audit passed, only stated assumptions used:
`checkedProof`). For anything else: unchecked. The set such a proof uses lies within the
stated assumptions; a set that contains an assumption the specification does not state is
never read here.

意味: 検査器が確かめた事実から読み取る、証明が使った仮定の集合の充足可能性の検査結果。証明の文が
生成された証明目標と一致し、再検査と依存の監査に合格し、明示された仮定だけを使う証明
（`checkedProof`）に添えられた検査結果だけを読む。それ以外の証拠では「未検査」。したがって、
ここで読まれる結果は、明示された仮定の範囲内の集合についてのものだけである: 仕様が明示していない
仮定を含む集合についての証人や矛盾の証明は、読まれない。

例: 検査を通り、明示された仮定だけを使う証明に、その証明が使った仮定 A1 の矛盾の証明が添えられ、
それが検査を通れば「矛盾」。明示されていない仮定 A9 を使う証明に添えられたものは「未検査」。 -/
def Observation.usedSat : Observation → SatResult
  | .proof sm ok w _ uS => if sm && ok && w then uS else .unchecked
  | _ => .unchecked

/-- **充足可能性の検査結果が「未検査」でない証拠は、検査と監査を通り、明示された仮定だけを使う
証明である。** 明示されていない仮定を使う証明に添えられた証人や矛盾の証明は、読まれない。

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「検査を通った証明であり、明示された仮定は確認済み」という事実 -/
theorem Observation.sat_checkedProof (o : Observation)
    (h : o.statedSat ≠ .unchecked ∨ o.usedSat ≠ .unchecked) : o.checkedProof = true := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;>
      simp_all [Observation.statedSat, Observation.usedSat, Observation.checkedProof]
  | counterexample v => simp [Observation.statedSat, Observation.usedSat] at h
  | timeout | exhausted | unsupported | toolFailure =>
    simp [Observation.statedSat, Observation.usedSat] at h

/-- **明示されていない仮定を使う証明からは、充足可能性の検査結果は読まれない。** 添えられた証人や
矛盾の証明が検査器に有効と判定されていても、読み取る結果はどちらも「未検査」である。

変数:
* `sm` — 証明の文が要件の文と一致するかどうか。例: 一致していれば真
* `ok` — 証明の再検査と依存の監査に合格したかどうか。例: 合格していれば真
* `aS` — 明示された仮定が同時に成り立ちうるかの検査結果。例: 「矛盾」
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「確認済み」 -/
theorem Observation.unstated_sat_unchecked (sm ok : Bool) (aS uS : SatResult) :
    (Observation.proof sm ok false aS uS).statedSat = .unchecked ∧
      (Observation.proof sm ok false aS uS).usedSat = .unchecked := by
  simp [Observation.statedSat, Observation.usedSat]

/-- **充足可能性の検査結果が「未検査」でない証拠は、生成された証明目標について再検査と監査を
通った証明であり、その判定は「エラー」にも「対象外」にもならない。**

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「検査を通った証明であり、明示された仮定は確認済み」という事実 -/
theorem Observation.sat_checked (o : Observation)
    (h : o.statedSat ≠ .unchecked ∨ o.usedSat ≠ .unchecked) :
    kernelChecked o = true ∧ classify o ≠ .error ∧ classify o ≠ .unsupported := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;>
      simp_all [classify, Observation.statedSat, Observation.usedSat, kernelChecked]
  | counterexample v => simp [Observation.statedSat, Observation.usedSat] at h
  | timeout | exhausted | unsupported | toolFailure =>
    simp [Observation.statedSat, Observation.usedSat] at h

/-- 題名: 明示された前提の矛盾が示された証拠の判定は「前提の矛盾」である

**明示された仮定の矛盾が有効と判定された証拠の判定は、「仮定不正」である。** 判定の定義
（`classify`）の、この場合への特徴づけであり、定義を開けば分かる。したがって、そのような証拠が
ある命題は「証明済み」にならない。

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「検査を通った証明であり、明示された仮定の矛盾が示された」という事実 -/
theorem statedSat_contradictory_invalid (o : Observation) (h : o.statedSat = .contradictory) :
    classify o = .invalidAssumptions := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;>
      simp_all [classify, Observation.statedSat]
  | counterexample v => simp [Observation.statedSat] at h
  | timeout | exhausted | unsupported | toolFailure => simp [Observation.statedSat] at h

/-- **読み取られた充足可能性の検査結果が「矛盾」である証拠の判定は、「仮定不正」である。**
明示された仮定についての結果でも、証明が使った仮定についての結果でもよい。結果が読まれるのは、
検査と監査を通り明示された仮定だけを使う証明だけであり、そのような証明に有効な矛盾の証明が添え
られていれば、判定の定義（`classify`）により「仮定不正」になる。したがって、前提の集合についての
食い違いに「矛盾」の側として数えられる証拠がある命題は、「証明済み」にならない。

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「検査を通り明示された仮定だけを使う証明であり、使った仮定の矛盾が示された」という事実 -/
theorem sat_contradictory_invalid (o : Observation)
    (h : o.statedSat = .contradictory ∨ o.usedSat = .contradictory) :
    classify o = .invalidAssumptions := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;>
      simp_all [classify, Observation.statedSat, Observation.usedSat]
  | counterexample v => simp [Observation.statedSat, Observation.usedSat] at h
  | timeout | exhausted | unsupported | toolFailure =>
    simp [Observation.statedSat, Observation.usedSat] at h

/-- **判定「証明済み」の証拠では、明示された仮定の充足可能性は「確認済み」である。**

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「検査を通った証明であり、明示された仮定は確認済み」という事実 -/
theorem classify_proved_statedSat (o : Observation) (h : classify o = .proved) :
    o.statedSat = .witnessed := by
  obtain ⟨uS, rfl, _⟩ := (classify_proved_iff o).1 h
  rfl

/-- 題名: 判定が条件付きになるのは、目標が一致し再検査と監査を通り、明示されていない前提を使い、明示された前提の充足が確認済みで、使った前提の検査結果がある証明のとき、かつそのときに限る

変数:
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

/-- 題名: 証拠の分類が「反証」になるのは、確認できた反例であるとき、かつそのときに限る

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「反例であり、確かに反例だと確認できた」という事実
-/
theorem classify_refuted_iff (o : Observation) :
    classify o = .refuted ↔ o = .counterexample true := by
  cases o with
  | proof sm ok w aS uS =>
    cases sm <;> cases ok <;> cases w <;> cases aS <;> cases uS <;> simp [classify]
  | counterexample v => cases v <;> simp [classify]
  | timeout | exhausted | unsupported | toolFailure => simp [classify]

/-- 題名: 文が一致し検査を通った証明で、明示された前提の矛盾、または明示された前提だけを使う証明の使った前提の矛盾が示されていれば、判定は「前提の矛盾」である

A contradiction in the stated set, or in the set used by a proof that uses only stated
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

/-- 題名: 判定が「前提の矛盾」になるのは、文が一致し検査を通った証明で、明示された前提の矛盾か、明示された前提だけを使う証明の使った前提の矛盾が示されたとき、かつそのときに限る

**仮定不正と判定されるのは、明示された仮定の矛盾が示されたとき、または明示された仮定だけを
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

/-- 題名: 目標が一致し再検査と監査を通り、明示された前提が成り立ちうると確認され、明示されていない前提を使う証明は、使った前提が検査されていれば（矛盾が示されても）条件つきと判定される

**証明の文が要件の文と一致し、再検査と依存の監査を通り、明示された仮定が同時に成り立ちうると
確認された証明が、仕様が明示していない仮定を使うなら、使った仮定が検査されている限り（その矛盾が示されても）
「条件付き」である。**明示されていない仮定どうしの矛盾は、
明示された仮定については何も言わないので、同じ命題のほかの証明と食い違う証拠にはならない。
そのような証明に添えられた充足可能性の証人や矛盾の証明は、前提の集合についての検査器の答えの
食い違い（`Flowtract.SatConflict`）にも数えない（`Observation.unstated_sat_unchecked`）。

変数:
* `uS` — 証明が使った仮定が同時に成り立ちうるかの検査結果。例: 「矛盾」 -/
theorem unstated_contradiction_conditional (uS : SatResult) (h : uS ≠ .unchecked) :
    classify (.proof true true false .witnessed uS) = .conditional := by
  cases uS <;> simp_all [classify]

/-- 題名: 明示された前提が同時に成り立ちうると確認されていなければ、証明は証明済みにも条件つきにも判定されない

Without a satisfiability witness for the *stated* set, never PROVED or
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

/-- 題名: 時間切れと探索の打ち切りは、判定「不明」に分類される

A failed search is never a refutation. -/
theorem search_failure_unknown : classify .timeout = .unknown ∧ classify .exhausted = .unknown :=
  ⟨rfl, rfl⟩

example : classify (.counterexample false) = .error := rfl

/-- 題名: 申告した目標が今回の目標と一致しない証明、またはカーネルの再検査か監査に通らない証明は、判定「エラー」に分類される

A proof whose statement differs from the stated one, or whose kernel re-check or audit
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

/-- 題名: 明示されていない前提を使う証明の判定は、証明済みにならない

An assumption that the specification does not state never yields PROVED.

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
いない仮定の使用、仮定の矛盾、不明、対応範囲外、エラー、入力が使えない、出力の列が仕様と違う、のどれか一つ。はじめの
二つは命題に出された証拠の全体について言う理由、最後の二つは証拠を見る前に決まる理由で、残りは
証拠一件への判定から決まる理由（`Verdict.reason`）である。

例: 証明は検査を通ったが、要件に書かれていない仮定「order_id は重複しない」を使っていれば
「明示されていない仮定の使用」。証明が一件も出されていなければ「証拠なし」。 -/
inductive NotProvedReason where
  /-- 意味: この命題への証拠が一件も出されていない。証明を試みて失敗したのではなく、試みが無い。 -/
  | noEvidence
  /-- 意味: 検査器の答えどうしが食い違っている。同じ命題に、検査を通った証明と確認済みの反例の
  両方がある。または、この命題の証拠に添えられた充足可能性の証人が有効と判定され、その仮定の
  集合か、その部分集合（並び順と重複を除いて、含まれる集合）についての矛盾の証明も、依頼の証拠の
  どこかで（ほかの命題の証拠でもよい）有効と判定されている。または、この命題の証拠に添えられた
  矛盾の証明が有効と判定され、その仮定の集合か、それを含む集合についての証人も、依頼の証拠の
  どこかで有効と判定されている。どの場合も、数えるのは、検査と監査を通り明示された仮定だけを
  使う証明と、それに添えられた証人・矛盾の証明だけである（仕様が明示していない仮定を使う証明と、
  それに添えられたものは数えない）。検証の仕組みの技術的な異常であり、証明済みとも反例ありとも
  しない。この理由が挙がる検証は、処理エラー（終了コード 5）で終わる。仮定の矛盾だけが示されて
  いて、その集合を含む集合（同じ集合を含む）についての有効な証人がどこにも無い場合は、この理由
  ではなく「仮定の矛盾」（`invalidAssumptions`）である。 -/
  | conflictingEvidence
  /-- 意味: 証明は検査を通ったが、仕様が明示していない仮定を使っている。条件付きの証明であり、
  無条件の証明としては示さない。使った仮定の矛盾が示されている場合も、この理由になる。 -/
  | unstatedAssumption
  /-- 意味: 明示された仮定が互いに矛盾していると示された。または、明示された仮定だけを使う証明の
  使った仮定が互いに矛盾していると示された。同じ命題にほかの証明が証明済みと判定されていても、
  この証拠がある限り、命題は証明済みにならない。 -/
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
  /-- 意味: 実装の SQL の出力の列が、仕様の述べる最終テーブルの列と違う（名前か順序）。証明が足りないの
  ではなく、実装が仕様の述べる列を持っていない。受理された証明があっても、証明済みとしない。反例と、ほかの理由は、この違いがあっても変わらない。 -/
  | outputColumns
  deriving DecidableEq, Repr

/-- 意味: 内部の判定から、利用者に示す結果を決める対応。「証明済み」は証明済み、「反証」は
反例あり、それ以外の五つはすべて未証明。

例: 判定「条件付き」の結果は「未証明」。 -/
def Verdict.result : Verdict → Result
  | .proved => .proved
  | .refuted => .refuted
  | .conditional | .unknown | .unsupported | .invalidAssumptions | .error => .notProved

/-- 意味: 証拠一件への内部の判定から、未証明の理由を決める対応。結果が証明済みまたは反例ありの
判定には理由が無い。「証拠なし」「証拠の食い違い」「入力が使えない」「出力の列が仕様と違う」は証拠一件からは決まらない
ので、ここには現れない（`Verdict.reason_of_evidence`）。

例: 判定「エラー」の理由は「エラー」。判定「証明済み」には理由が無い。 -/
def Verdict.reason : Verdict → Option NotProvedReason
  | .proved | .refuted => none
  | .conditional => some .unstatedAssumption
  | .invalidAssumptions => some .invalidAssumptions
  | .unknown => some .unknown
  | .unsupported => some .unsupported
  | .error => some .error

/-- 題名: 判定から決まる結果が「証明済み」になるのは、判定が「証明済み」のとき、かつそのときに限る

**結果が「証明済み」になるのは、判定が「証明済み」のときだけである。** 条件付きの証明は
証明済みとして示されない。

変数:
* `v` — 証拠一件への内部の判定。例: 「条件付き」 -/
theorem result_proved_iff (v : Verdict) : v.result = .proved ↔ v = .proved := by
  cases v <;> simp [Verdict.result]

/-- 題名: 判定から決まる結果が「反例あり」になるのは、判定が「反証」のとき、かつそのときに限る

**結果が「反例あり」になるのは、判定が「反証」のときだけである。**

変数:
* `v` — 証拠一件への内部の判定。例: 「エラー」 -/
theorem result_refuted_iff (v : Verdict) : v.result = .refuted ↔ v = .refuted := by
  cases v <;> simp [Verdict.result]

/-- 題名: 判定に未証明の理由が付くのは、結果が「未証明」のとき、かつそのときに限る

**未証明の結果には必ず理由があり、理由があるのは未証明の結果だけである。**

変数:
* `v` — 証拠一件への内部の判定。例: 「不明」
* `x` — その判定に付く未証明の理由。例: 「不明」 -/
theorem reason_some_iff (v : Verdict) : (∃ x, v.reason = some x) ↔ v.result = .notProved := by
  cases v <;> simp [Verdict.result, Verdict.reason]

/-- 題名: 証拠 1 件の判定から決まる理由は、「証拠なし」「証拠の食い違い」「入力が使えない」「出力の列が仕様と違う」のどれでもない

証拠一件への判定から決まる理由は、「証拠なし」にも「証拠の食い違い」にも「入力が使えない」
にも「出力の列が仕様と違う」にもならない。

変数:
* `v` — 証拠一件への内部の判定。例: 「不明」 -/
theorem Verdict.reason_of_evidence (v : Verdict) :
    v.reason ≠ some .noEvidence ∧ v.reason ≠ some .conflictingEvidence ∧
      v.reason ≠ some .unusableInput ∧ v.reason ≠ some .outputColumns := by
  cases v <;> simp [Verdict.reason]

/-- 題名: ツールの失敗・対応範囲外・時間切れ・探索の打ち切りという事実は、どれも結果「未証明」に分類される

**技術的な失敗、対応範囲外、時間切れ、探索の打ち切りは、証明済みにも反例ありにもならない。**
結果は必ず「未証明」である。

変数:
* `o` — 証拠一件について検査器が確かめた事実。例: 「証拠を作った側がツールの失敗を申告した」という事実 -/
theorem failure_not_decisive (o : Observation)
    (h : o = .toolFailure ∨ o = .unsupported ∨ o = .timeout ∨ o = .exhausted) :
    (classify o).result = .notProved := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- 題名: 確認できなかった反例は「未証明」に分類され、反証にならない

**確認できない反例は、反例ありとして示されない。** 反例として提出されたが確認できなかったという
事実（`Observation.counterexample false`）の分類は、「未証明」である。 -/
theorem unvalidated_counterexample_not_refuted :
    (classify (.counterexample false)).result = .notProved := rfl

end Flowtract

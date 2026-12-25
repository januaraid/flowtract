import Principles.Index

/-!
# Principles.Decision.Model — who decides: the facts, the rules and the judgement

A matter is something that has to be decided while Flowtract is developed. People and AI find it,
interpret it and state facts about it; this module compares the stated facts with **every**
registered rule (`Principles.Decision.Rules`) and says who decides.

* A fact is an answer to a fixed question: yes, no or not known. A question nobody answered is
  not known, unless the matter states that the whole area of the question is not touched.
* A record is a quotation the tool found in a file that holds decisions. It counts for the one question
  it is cited for, never for another: a decision on one point lifts nothing else, and a general
  delegation of a kind of work is no decision on a point.
* What the tool saw in the change is kept apart from what was stated. An area stated as not
  touched and seen in the change is a contradiction, and nothing is delegated then.

What is judged here is the comparison. Whether the stated facts are true is not
(`docs/development-principles.md`).
-/

namespace Principles.Decision

/-- 意味: 変更が触れうる領域。領域ごとに、触れないと述べるか、その領域の質問に答える。 -/
inductive Area where
  | guarantee | premise | trust | requirement | users | policy | operation | checks | mechanism | progress
  /-- The choice itself. It is always asked: no matter can state that it is not touched. -/
  | choice
  deriving DecidableEq, Repr

/-- 意味: 判断事項について答える質問。どれも「はい」「いいえ」「分からない」で答える。 -/
inductive Question where
  | losesGuarantee | overclaims
  | narrowsRange | hidesFault
  | sharedEnvironment | premiseGrounded | premiseWeakest | premiseWhereUsed | premiseShown
  | madeOutside | contractsStated | contractsReported | exemptsHard
  | asksKnowable
  | widensTrust
  | changesRequirement | againstDecision | dropsForForm | neededChecked | mergesForProof
  | removesFeature | effectChecked | userFlow | breaksCompat | versionRenewed
  | newPolicy | conflict | newPrinciple | approves
  | needsPermission | graveDanger | excluded | changesPublished
  | dropsCheck | roleCovered | keepsTest | trustsOwnLogic | repeatsCostProof
  | addsMechanism | needNamed | addsLimit | limitGrounded | limitForSpeed
  | changesPart | partNeeded
  | repeatsWithInput | searches | holdsMuch | sharedByMany | wasSlow | costStated
  | stopsOnDoubt | downgrades
  | covered | determined | methodOnly | differs | userRisk | costly
  deriving DecidableEq, Repr

namespace Question

def all : List Question :=
  [losesGuarantee, overclaims, narrowsRange, hidesFault, sharedEnvironment, premiseGrounded,
   premiseWeakest, premiseWhereUsed, premiseShown, madeOutside, contractsStated, contractsReported,
   exemptsHard, asksKnowable, widensTrust, changesRequirement,
   againstDecision, dropsForForm, neededChecked, mergesForProof, removesFeature, effectChecked,
   userFlow, breaksCompat, versionRenewed, newPolicy, conflict, newPrinciple, approves,
   needsPermission, graveDanger, excluded, changesPublished, dropsCheck, roleCovered, keepsTest, trustsOwnLogic,
   repeatsCostProof, addsMechanism, needNamed, addsLimit, limitGrounded, limitForSpeed, changesPart, partNeeded,
   repeatsWithInput, searches, holdsMuch, sharedByMany, wasSlow, costStated, stopsOnDoubt, downgrades, covered,
   determined, methodOnly, differs, userRisk, costly]

theorem mem_all (q : Question) : q ∈ all := by cases q <;> decide

def area : Question → Area
  | losesGuarantee => .guarantee
  | narrowsRange | hidesFault | sharedEnvironment | premiseGrounded | premiseWeakest
  | premiseWhereUsed | premiseShown | madeOutside | contractsStated | contractsReported
  | exemptsHard | asksKnowable => .premise
  | widensTrust => .trust
  | changesRequirement | dropsForForm | neededChecked | mergesForProof => .requirement
  | removesFeature | effectChecked | userFlow | breaksCompat | versionRenewed => .users
  | newPolicy | conflict | newPrinciple | approves => .policy
  | needsPermission | graveDanger | excluded | changesPublished => .operation
  | dropsCheck | roleCovered | keepsTest | trustsOwnLogic | repeatsCostProof => .checks
  | addsMechanism | needNamed | addsLimit | limitGrounded | limitForSpeed | changesPart | partNeeded
  | repeatsWithInput | searches | holdsMuch | sharedByMany | wasSlow | costStated => .mechanism
  | stopsOnDoubt | downgrades => .progress
  -- asked of every matter: a decision or a claim can be about any area
  | overclaims | againstDecision | covered | determined | methodOnly | differs | userRisk | costly => .choice

/-- A yes to these needs a record that can be looked up: the decision on this very choice, or the
words of the principle that settles the answer. -/
def needsRecord : Question → Bool
  | covered | determined => true
  | _ => false

def text : Question → String
  | losesGuarantee => "利用者に対する製品全体の保証が、実質的に無くなるか弱くなる（1 つの定理の文だけが弱くなり、同じ保証をほかの定理が支えていると示せるなら、含まない）"
  | overclaims => "確かめていないことを、確かめたこととして示す（個別の外部の契約が実際に成り立つと、製品・実装者・検証の結果が認めることを含む）"
  | narrowsRange => "前提や制限が増えるか強くなり、保証が当てはまる範囲が実質的に狭くなる（次の 2 つは含まない: 実行環境の公式の仕様が保証する性質を、根拠と範囲を書いて組み込むこと。利用者が明示し、依存する結果に必ず報告する外部の契約の種類を、新しく扱えるようにすること。製品が黙って、または自分で置く仮定と、いま検証している処理を契約に置き換えることは、含む）"
  | hidesFault => "実装や SQL の不備を、前提を足して見えなくする"
  | sharedEnvironment => "加える前提は、製品が想定する実行環境に共通のもので、入力データの中身や業務についてのものではない"
  | premiseGrounded => "加える前提に、公式の仕様か、だれが見ても明らかな根拠がある"
  | premiseWeakest => "加える前提は、保証に必要な範囲で、できるだけ弱い"
  | premiseWhereUsed => "加える前提は、それが述べるものを SQL が使う場合にだけ適用する"
  | premiseShown => "加える前提は、形式仕様の閉じた一覧にある 1 つの定義で、証明の目標と検証報告に、出どころとともに、外部で確かめるものとして示す"
  | madeOutside => "外部の入力か外部の契約として扱うものは、検証対象の処理でも、それが生成するものでもない（成果物か公式の仕様の記載から言える。情報が欠けていることは根拠にならない）"
  | contractsStated => "外部として扱うものに必要な契約（スキーマ、性質、現在の定義との一致など）を、すべて明示する"
  | contractsReported => "生成処理か外部の処理を検証していないことと、結果が依存する契約を、報告に示す"
  | exemptsHard => "本来検証対象である処理を、検証が困難であることを理由に、外部の入力か契約に変える"
  | asksKnowable => "公式の仕様と検証対象の情報から決められることを、外部で確かめる前提にする（中身をまだ実装していないことは、理由にならない。公式の仕様どおりに動くと信頼することと、公式の仕様から分かる性質だけを使う保守的な意味論や契約で扱うことは、含まない）"
  | widensTrust => "証明せずに信頼する重要な部分が、増えるか広がる（次の 2 つは含まない: 既に信頼の対象としたサービスと仕様の範囲で、公式の仕様が述べる動作を、根拠を書き、仕様が許す結果をすべて含めてモデルに入れること。利用者が明示し、依存する結果に必ず報告する外部の契約の種類を、新しく扱えるようにすること。新しいサービスや仕様を信頼することと、製品が契約の成立を黙って、または自分で仮定することは、含む）"
  | changesRequirement => "いまある要件や条件の意味を変える（削除・弱体化を含む。承認を受けたかどうかによらない。要求と保証を保ったまま、作り方に合わせて文を述べ直すことは含まない）"
  | againstDecision => "オーナーのこれまでの決定と違うことをするか、その例外を作る"
  | dropsForForm => "形式化できないこと、または実装済みであることだけを理由に、要求を除くか記録を省く"
  | neededChecked => "要件を弱める前に、本来必要な保証を確かめた"
  | mergesForProof => "同じ定理や実装が満たすことだけを理由に、要求をまとめる"
  | removesFeature => "利用者に提供した機能か、意味のある表示が無くなる"
  | effectChecked => "その機能に対応する要件への影響を確かめた"
  | userFlow => "利用者の基本的な作業の流れ、利用者に課す制約、または対応する OS を変える"
  | breaksCompat => "これまでの出力・保存した結果・公開した使い方が、そのままでは使えなくなる"
  | versionRenewed => "形式や版の番号を新しくし、旧いものを黙って読まない"
  | newPolicy => "製品の目的・方針・対応の広げ方を、新しく決めるか変える"
  | conflict => "2 つ以上の原則が、違う答えを示す"
  | newPrinciple => "判断原則を足すか、その意味を変える"
  | approves => "工程の完了、レビューの合格、または内容の承認を決める"
  | needsPermission => "明示の許可が要る操作である（リリース、タグ、リポジトリの設定、機密の扱い、費用、取り返しのつかない削除など。自分が作り、作り直せて、使っていない成果物の削除は含まない）"
  | graveDanger => "データの消失、環境の破損、法令や契約への違反など、重大な危険がある"
  | excluded => "いまの指示か決定が、明示的に禁じているか対象外としている"
  | changesPublished => "公開した版の中身を、同じ名前のまま変える"
  | dropsCheck => "検査を除くか、狭めるか、行わないことにする"
  | roleCovered => "その検査だけが持つ役割が、証明か、残る検査で覆われることを確かめた"
  | keepsTest => "繰り返し動かす恒久的なテストを、足すか残す（作成時・変更時・公開時だけの確認は含まない）"
  | trustsOwnLogic => "証明していない自前の判断を、検査を減らすために信頼境界へ移す"
  | repeatsCostProof => "そのテストは、形式証明で保証した計算量を、重ねて確かめるものである"
  | addsMechanism => "管理するものか仕組みを増やす"
  | needNamed => "それを必要とする人と場面を示した"
  | addsLimit => "使い方・大きさ・時間などの制限を設ける（合格の条件として置く、実行時間やメモリ使用量の上限を含む）"
  | limitGrounded => "その制限の目的と根拠を書いた"
  | limitForSpeed => "測っていない性能の心配だけを理由に、使える範囲を狭める"
  | changesPart => "作るものの機能・処理・状態・依存関係のどれかを、足すか、その作りを変える"
  | partNeeded => "足すか変えるものごとに、それを必要とする要求か保証を示した"
  | repeatsWithInput => "その処理は、入力の大きさに応じて繰り返される主要な処理である"
  | searches => "その処理は、複雑な探索か再帰を含む"
  | holdsMuch => "その処理は、大量のデータを生成するか、同時に保持する"
  | sharedByMany => "その処理は、複数の機能が共通して使う"
  | wasSlow => "その処理では、過去に重大な性能の問題が起きた"
  | costStated => "その処理の計算量の保証があり、この変更の後も成り立つ。まだ無いなら、置かない理由と、置くかどうかを決める工程を書いた"
  | stopsOnDoubt => "具体的な危険を示さず、確かでないことだけを理由に、作業を止める"
  | downgrades => "必要と決まった作業を、決まっていない候補に戻す"
  | covered => "この選択そのものを名指しして決めた、オーナーの決定の記録がある（種類全体の委任は含まない）"
  | determined => "いまの判断原則から、答えが 1 通りに決まる"
  | methodOnly => "実装の方式・順序・内部の構成・移行・時期・優先順位だけの選択である"
  | differs => "選べる案のあいだに、目的・要求・保証の範囲の実質的な違いがある"
  | userRisk => "選べる案のあいだに、安全や利用者への影響の重大な違いがある"
  | costly => "後から変えるのに、妥当でない費用がかかる"

end Question

/-- 意味: 規則が当てはまる条件。質問への答えを組み合わせて書く。 -/
inductive Cond where
  | is (q : Question)
  | no (q : Question)
  /-- The answer is yes, and no record was cited that decides this point. -/
  | undecided (q : Question)
  | both (a b : Cond)
  /-- The condition is known not to hold. -/
  | not (a : Cond)
  deriving DecidableEq, Repr

/-- The facts under which the product may add a premise by itself. -/
def premiseFacts : List Question :=
  [.sharedEnvironment, .premiseGrounded, .premiseWeakest, .premiseWhereUsed, .premiseShown]

/-- 意味: 製品が自分で加えてよい、実行環境の前提の条件。5 つの事実がすべて「はい」のとき。 -/
def Cond.environmentPremise : Cond :=
  .both (.is .sharedEnvironment) (.both (.is .premiseGrounded) (.both (.is .premiseWeakest)
    (.both (.is .premiseWhereUsed) (.is .premiseShown))))

/-- The facts under which something made outside may be read as an external input or by contract. -/
def externalFacts : List Question := [.madeOutside, .contractsStated, .contractsReported]

/-- 意味: 外部のものを、契約を明示して扱ってよい条件。3 つの事実がすべて「はい」のとき。 -/
def Cond.externalByContract : Cond :=
  .both (.is .madeOutside) (.both (.is .contractsStated) (.is .contractsReported))

/-- The kinds of processes whose cost is to be stated: one yes selects the process. -/
def costKinds : List Question :=
  [.repeatsWithInput, .searches, .holdsMuch, .sharedByMany, .wasSlow]

/-- 意味: 計算量を保証する対象に選ばれる条件。5 つの種類のどれかが「はい」のとき。 -/
def Cond.costSelected : Cond :=
  .not (.both (.no .repeatsWithInput) (.both (.no .searches) (.both (.no .holdsMuch)
    (.both (.no .sharedByMany) (.no .wasSlow)))))

/-- 意味: 規則が当てはまったときに起きること。 -/
inductive Effect where
  | forbid | investigate | owner | delegate
  deriving DecidableEq, Repr

/-- 意味: 判断の規則 1 つ。 -/
structure Rule where
  key : String
  applies : Cond
  effect : Effect
  why : String
  deriving Repr

/-- What a matter ends up with. -/
structure Facts where
  /-- `some true`, `some false`, or `none` for not known. -/
  holds : Question → Option Bool
  /-- A record that decides this point was found. -/
  decided : Question → Bool

/-- Whether a condition holds, as far as the facts say: a part that is not known leaves the whole
open unless the other part settles it. -/
def Cond.eval (f : Facts) : Cond → Option Bool
  | .is q => f.holds q
  | .no q => (f.holds q).map (!·)
  | .undecided q => if f.decided q then some false else f.holds q
  | .both a b =>
    match a.eval f, b.eval f with
    | some false, _ => some false
    | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .not a => (a.eval f).map (!·)

def Cond.questions : Cond → List Question
  | .is q | .no q | .undecided q => [q]
  | .both a b => a.questions ++ b.questions
  | .not a => a.questions

/-- 意味: だれが決めるかの判定。 -/
inductive Verdict where
  | implementer | owner | needsFacts | forbidden
  deriving DecidableEq, Repr

/-- Some rule with this effect applies. -/
def fires (rules : List Rule) (e : Effect) (f : Facts) : Bool :=
  rules.any fun r => r.effect == e && r.applies.eval f == some true

/-- Whether some rule with this effect applies cannot be said. -/
def unclear (rules : List Rule) (e : Effect) (f : Facts) : Bool :=
  rules.any fun r => r.effect == e && r.applies.eval f == none

/-- The judgement. `contradiction` says that a stated fact and what the tool saw do not agree.
The order is the rule for competing principles: a prohibition is above everything, what has to be
looked into is above both permissions, the owner is above the implementer; and a rule that might
apply counts as standing in the way until the facts settle it. A matter no rule speaks about is
the owner's. -/
def judge (rules : List Rule) (contradiction : Bool) (f : Facts) : Verdict :=
  if fires rules .forbid f then .forbidden
  else if unclear rules .forbid f || fires rules .investigate f || unclear rules .investigate f
      || contradiction then .needsFacts
  else if fires rules .owner f then .owner
  else if unclear rules .owner f then .needsFacts
  else if fires rules .delegate f then .implementer
  else if unclear rules .delegate f then .needsFacts
  else .owner

/-! ## From a matter to its facts -/

/-- 意味: 質問への答え 1 つと、その理由。 -/
structure Answer where
  question : Question
  value : Bool
  why : String := ""
  deriving Repr

/-- 意味: 引用した記録 1 つ。どの質問についての記録か、どのファイルのどの文か。 -/
structure Record where
  question : Question
  file : String
  quote : String
  /-- The tool found the text in the file. -/
  found : Bool
  deriving Repr

/-- 意味: 判断事項 1 つ。 -/
structure Matter where
  id : String
  title : String
  /-- What is chosen, in one or two sentences. -/
  choice : String := ""
  /-- The areas stated as not touched. -/
  untouched : List Area := []
  answers : List Answer := []
  records : List Record := []
  /-- The areas the tool saw in the change. -/
  observed : List Area := []
  /-- What of the claims about the change the verdict rests on, as the tool counted it. -/
  notes : List String := []
  /-- Needs the owner's attention at once, whoever decides. -/
  urgent : Bool := false
  deriving Repr

/-- The areas a matter can state as not touched. -/
def Matter.leavesOut (m : Matter) (a : Area) : Bool := a != .choice && m.untouched.contains a

def Matter.stated (m : Matter) (q : Question) : Option Bool :=
  match m.answers.filter (·.question == q) with
  | [] => if m.leavesOut q.area then some false else none
  | a :: rest => if rest.all (·.value == a.value) then some a.value else none

def Matter.recorded (m : Matter) (q : Question) : Bool :=
  (m.records.any fun r => r.found && r.question == q)
    && m.records.all fun r => r.question != q || r.found  -- one that is not there leaves its point open

/-- The facts the judgement uses. -/
def Matter.facts (m : Matter) : Facts where
  holds q :=
    match m.stated q with
    | some true => if q.needsRecord && !m.recorded q then none else some true
    | x => x
  decided := m.recorded

/-- What was stated and what was seen do not agree: an area stated as not touched was seen in
the change, or a question of such an area was answered with yes, or a question has two answers. -/
def Matter.contradicts (m : Matter) : Bool :=
  m.observed.any m.leavesOut
    || m.answers.any (fun a => a.value && m.leavesOut a.question.area)
    || m.answers.any (fun a => m.answers.any fun b => a.question == b.question && a.value != b.value)

def Matter.verdict (rules : List Rule) (m : Matter) : Verdict :=
  judge rules m.contradicts m.facts

/-! ## The grounds -/

/-- 意味: 規則 1 つを、判断事項の事実に当てた結果。 -/
structure Finding where
  rule : Rule
  /-- `some true`: applies; `some false`: does not; `none`: cannot be said. -/
  state : Option Bool
  /-- The questions the rule asks that have no answer. -/
  missing : List Question
  deriving Repr

def Matter.findings (rules : List Rule) (m : Matter) : List Finding :=
  rules.map fun r =>
    { rule := r, state := r.applies.eval m.facts
      missing := (r.applies.questions.filter fun q => (m.facts.holds q).isNone).eraseDups }

end Principles.Decision

import Flowtract.Verify.Certificate
import Flowtract.GoogleSql.Core.Fails
import Flowtract.GoogleSql.Core.Carried

/-!
# Flowtract.Verify.Refutation — a counterexample as data and a Lean proposition

A proof establishes that a goal holds for every run it speaks about. A **counterexample**
establishes that it does not: one content of the input tables, the answers of the external calls
and one run the formal model permits, whose result violates the requirement statement, or in which
an error is possible. An author (a person or an external AI) writes the data and the proof; the
Lean kernel checks the proof; nobody but Flowtract writes the proposition.

* `Counterexample` — the data: the rows of every declared input table, the day of the run where it
  matters, **the answers assumed of external calls**, what the run shows (the content of the target,
  or an error), optionally a note of the author and the place of the error.
* `Counterexample.Presents m all as cx base st` — what is confirmed about every candidate: the run is
  one the goals speak about (`Verify.Runs`: the input is one the declared tables can hold, all
  listed assumptions hold, the answers are permitted by the contracts, every size fits); it shows
  what the data say, and a stated place is one of the places where it meets the error (for data that claim the
  evaluation as written: where that evaluation has no value), **whatever the
  unlisted calls answer, and whatever the unlisted moments and values of functions are**. So the data name everything from outside
  that the violation rests on.
* `postRefutes m all rd as cx`, `runRefutes m all as cx` — the counterexample to a postcondition and
  the one to normal execution. The choices of the engine (`st`: the order in which rows are seen,
  the rows computed early) are part of the proof, not of the data: some permitted run is enough.

* `Counterexample.case`, `Counterexample.change` — for a pipeline with tables that keep their content: which case the run is (created,
  updated, fully refreshed) and which rows of the final table stayed, appeared or are gone. Both are computed from the data
  (`Program.case_data`, `Program.postRefutes_change`). Which rows violate the statement is not determined.

`postRefutes_not_goal`, `runRefutes_not_goal`, `runRefutes_not_success`: **a counterexample refutes
the goal.** A goal and its refutation cannot both be theorems; evidence in which the kernel accepted
both is a contradiction of the checkers, which the verification reports as a failure
(`Flowtract.HasConflict`).

What a counterexample does **not** say: that BigQuery behaves like the formal model on this input,
or that an external function gives the answers assumed. The model may permit more than BigQuery does,
and a contract more than the function does; every report says so. An input that does not meet the
premises is no counterexample, and neither is a proof that could not be written.

`certPostRefutes`, `certRunRefutes` are the certified forms the verifier asks the kernel about (like
`certPost`), over the trees of the model and of the data. So the data a report prints are the data
of the theorem the kernel accepted.

`postRefutes_of`, `runRefutes_of` leave the author with what is not computed: that the assumed
answers conform to the contracts, that the assumptions hold, and that the result violates the
statement.

The refutation propositions are roots of the semantics digest.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core

/-- **An answer assumed of one external call.**

意味: 反例が仮定する、外部の処理の 1 回の呼び出しの答え。どのノードの、実行計画のどの場所での呼び出しか、相手、引数（定数と
行）と、答え。`answer` が「なし」なら、呼び出しの失敗。実際の関数がこう答えるとは限らない。

呼び出しの場所は、行ごとの呼び出しなら、`askWorld` で確かめられる。

例: ノード `scores` で、`ML.PREDICT` のモデル `ml.churn` に行 `(1, 5)` を渡した呼び出しが、`0.25` の 1 行を返す。 -/
structure ExternalAnswer where
  node : String
  place : List Nat
  callee : Callee
  consts : Row := []
  rows : Table
  answer : Option Table
  deriving DecidableEq, Repr

/-- 意味: 反例の実行が示すもの。できあがった対象の内容か、起こりうるエラーの種類。 -/
inductive Shown where
  | success (t : Table)
  | failure (e : Err)
  deriving DecidableEq, Repr

/-- 意味: 失敗を示すかどうか。 -/
def Shown.fails : Shown → Bool
  | .success _ => false
  | .failure _ => true

/-- 意味: 示すエラーが、SQL の処理が起こす種類のものであること（`Err.ofPlan` でない）。成功を示すなら、いつも成り立つ。 -/
def Shown.ofSql : Shown → Bool
  | .success _ => true
  | .failure e => !e.ofPlan

/-- **How conditions have to be evaluated for the run to be possible.** `written`: the run is also one in which
every condition is evaluated where the query has it. `early`: that is not claimed; the run may rest on the rule
that an engine may evaluate a condition or an expression earlier (`Flowtract.GoogleSql.Core.Early`), or compute a
subquery or an external call although the IF, CASE or OR around it does not need it. A run in which such a subquery or call
fails is always `early` (`Counterexample.WrittenShows`): the model does not tell whether the expression needs it.

意味: 反例の実行が、条件をどこで評価することに頼るか。`written` は、どの条件も問い合わせに書かれた位置で評価しても、同じことが
示される、という主張で、カーネルが確かめる。`early` は、そう主張しない。その実行は、エンジンが条件や式を早く評価してよい、という
モデルの決まりに頼っていることがある。式の中の副問い合わせか外部の処理の呼び出し（`IN` の左の式も）が失敗する実行は、いつも `early` と
書く。それらは、囲む IF や CASE が必要としない行でも計算されるので、書かれた順の評価でも起こるとは言えない。

`written` の実行は、どこからも読まれない列と、順序が何にも効かない ORDER BY の式も計算する。BigQuery がそこで失敗するとは限らない。

例: WHERE が除く行の上で割り算が失敗する実行は、割り算が WHERE より外側にあれば `early` である。 -/
inductive Reference where
  | written
  | early
  deriving DecidableEq, Repr

/-- **The data of a counterexample.**

意味: 反例のデータ。
* `inputs` — 宣言された外部入力テーブルそれぞれの内容（モデルに入る列を、宣言の順に並べた行）。
  実行の前の状態を持つテーブルが在る場合は、その行も書く。書かなければ、そのテーブルがまだ無い実行になる。
* `refresh` — 全件更新を求めるノードの名前。全件更新が許されているノードだけを書ける。
* `days` — ノードの実行日（1970-01-01 からの日数）。その日の始まり（UTC）に実行したとみなす。日付や時刻を使わないなら書かなくてよい。
* `times` — ノードの実行が始まる時刻（1970-01-01 00:00:00 UTC からのマイクロ秒）。日の始まりでない時刻が要るときに、`days` の代わりに書く。
* `builtins` — 値を定めきっていない組み込み関数の値として仮定したもの。分かっていること（`Entry`）に合う値だけを書ける。結果が引数だけで
  決まらない関数（SESSION_USER など。`BuiltinFn.lasting` が偽）の値は、ノードごとに、`node` を付けて書く。
* `answers` — 外部の処理の答えとして仮定したもの。実行が使う答えは、すべて書く。
* `shown` — この実行が示すもの。
* `note` — 作成者の任意の覚え書き。説明のための文で、Flowtract はその内容を確かめない。
* `cause` — エラーの起こる場所（任意）。書いた場合は、カーネルが確かめる。`reference` が `.written` なら `Closure.failures`、`.early` なら
  `Closure.causes` の並べるものの 1 つを書く。ほかの場所でエラーにならないことは述べない。
* `reference` — 条件を書かれた位置で評価しても、同じことが示されるか。書かなければ、示されると主張したことになる。式の中の副問い合わせか
  外部の処理の呼び出しが失敗するか、`isGuess` のノードが失敗するなら、`.early` と書く（そうでなければ確認されない）。

例: `raw.orders` に行（`7`、`3`、`0`、FALSE）が 1 つ、結果は 1 行（`7`、`3`、`0`）のテーブル、
覚え書き「金額が 0 の注文が出力される」。 -/
structure Counterexample where
  inputs : List (String × Table)
  days : List (String × Int) := []
  answers : List ExternalAnswer := []
  shown : Shown
  note : String := ""
  cause : Option NodeCause := none
  reference : Reference := .written
  times : List (String × Int) := []
  builtins : List BuiltinValue := []
  refresh : List String := []
  deriving DecidableEq

/-- 意味: 反例のデータが表す入力のデータベース。名前で挙げたテーブルはその内容を持ち、挙げていない
名前のテーブルは存在しない。

例: `raw.orders` だけを挙げたデータなら、`raw.orders` はその行を持ち、ほかのテーブルは無い。 -/
def Counterexample.db (cx : Counterexample) : Database :=
  fun n => (cx.inputs.find? (·.1 == n)).map (·.2)

/-- 意味: 1 つの呼び出しを、反例が答えを仮定した呼び出しと見分けるもの。 -/
def ExternalAnswer.key (x : ExternalAnswer) : (String × List Nat) × Callee × Args := ((x.node, x.place), x.callee, ⟨x.consts, x.rows⟩)

/-- 意味: 仮定した答えを、外部の処理の結果として書いたもの。 -/
def ExternalAnswer.result (x : ExternalAnswer) : Except Err Table :=
  match x.answer with
  | some t => .ok t
  | none => .error .external

/-- 意味: データが述べる、ノードの実行が始まる時刻。`times`、`days` の順に見て、どちらにも無ければ「なし」。 -/
def Counterexample.clock (cx : Counterexample) (n : String) : Option Clock :=
  match cx.times.find? (·.1 == n) with
  | some x => if h : timestampMin ≤ x.2 ∧ x.2 ≤ timestampMax then some ⟨x.2, h⟩ else none
  | none => match cx.days.find? (·.1 == n) with
    | some x => if h : dateMin ≤ x.2 ∧ x.2 ≤ dateMax then some (.ofDay x.2 h) else none
    | none => none

/-- **The world of a counterexample**: the listed moments, values of functions and answers, and `base` for the rest.

意味: 反例の実行の世界。データに書いた実行日や時刻、関数の値、答えはそのとおりで、書いていないものは、世界 `base` のとおり。 -/
def Counterexample.world (cx : Counterexample) (base : RunWorld) : RunWorld where
  day n := (cx.clock n).getD (base.day n)
  fns := base.fns.with cx.builtins
  own n := (base.own n).with (cx.builtins.filter (·.node == some n))
  ext s g a := match cx.answers.find? fun x => decide (x.key = ((s.node, s.place), g, a)) with
    | some x => x.result
    | none => base.ext s g a

/-- A world for counterexamples without external calls: every node on 2000-01-01, every call fails. -/
def plainWorld : RunWorld := ⟨fun _ => .sample, .plain, fun _ _ _ => .error .external, fun _ => .plain⟩

/-- 意味: データの形が整っていること。同じテーブル、同じノードの日や時刻、同じ関数の同じ引数での（同じノードの）値、同じ呼び出しを 2 回書いていない。テーブルは宣言された
入力テーブルのどれか、日は DATE の範囲、時刻は TIMESTAMP の範囲にある。関数の値は、分かっていることに合い、Flowtract が値を定めている引数には書いていない。示すエラーは、SQL の処理が起こす種類のもので、実行計画の不備を表す種類ではない。 -/
def Counterexample.WellFormed (m : Model) (cx : Counterexample) : Prop :=
  (cx.inputs.map (·.1)).Nodup ∧ (∀ x ∈ cx.inputs, x.1 ∈ m.inputs.map (·.table)) ∧
    (cx.days.map (·.1)).Nodup ∧ (∀ x ∈ cx.days, dateMin ≤ x.2 ∧ x.2 ≤ dateMax) ∧ (cx.answers.map (·.key)).Nodup ∧
    cx.shown.ofSql = true ∧ (cx.times.map (·.1)).Nodup ∧
    (∀ x ∈ cx.times, timestampMin ≤ x.2 ∧ x.2 ≤ timestampMax ∧ x.1 ∉ cx.days.map (·.1)) ∧
    (cx.builtins.map fun x => (x.fn, x.args, x.node)).Nodup ∧
    ∀ x ∈ cx.builtins, x.fn.entry.known x.args = none ∧ x.fn.entry.Allows x.args x.result ∧ x.node.isNone = x.fn.lasting x.args

instance {m : Model} {cx : Counterexample} : Decidable (cx.WellFormed m) :=
  have : Decidable (cx.answers.map (·.key)).Nodup := inferInstance
  inferInstanceAs (Decidable (_ ∧ _))

/-- 意味: 実行 `r` が、データの示すとおりであること。成功なら、対象の内容が（行の並びも）同じ。失敗なら、そのエラーが
起こりうる。 -/
def Shown.Of (r : GoogleSql.Core.Run) : Shown → Prop
  | .success t => r.ok = true ∧ r.rows = t
  | .failure e => e ∈ r.errs

instance {r : GoogleSql.Core.Run} : ∀ x : Shown, Decidable (x.Of r)
  | .success _ => inferInstanceAs (Decidable (_ ∧ _))
  | .failure _ => inferInstanceAs (Decidable (_ ∈ _))

/-- 意味: 早い評価に依ってもよい反例について、述べた場所が、この実行でそのエラーが起こりうる場所であること。場所を述べていなければ、
何も求めない。書かれた順の評価で起こると主張するデータの場所は、`WrittenShows` が確かめる。どちらの場合も、場所のエラーの種類は、データが示す
エラーの種類と同じである。 -/
def Counterexample.CauseHolds (m : Model) (cx : Counterexample) (E : RunWorld) (st : Nat → Step) : Prop :=
  ∀ c, cx.cause = some c → cx.shown = .failure c.at_.err ∧
    (cx.reference = .early → c ∈ Closure.causes E m.nodes m.target st cx.db)

instance {m : Model} {cx : Counterexample} {E : RunWorld} {st : Nat → Step} : Decidable (cx.CauseHolds m E st) :=
  match h : cx.cause with
  | none => .isTrue fun c hc => by rw [h] at hc; cases hc
  | some c => decidable_of_iff (cx.shown = .failure c.at_.err ∧ (cx.reference = .early → c ∈ Closure.causes E m.nodes m.target st cx.db))
      ⟨fun hx c' hc => by rw [h] at hc; cases hc; exact hx, fun hx => hx c h⟩

/-- **The evaluation as written shows what the data say.** For an error: the evaluation has no result, the error shown is
one of the reasons (`Closure.failures`), a stated cause is one of them too, and no part computed beside its expression failed.

意味: 書かれた順の評価 `st` で、データの示すことが示されること。
* 成功なら、評価が結果を持ち、対象の内容が（行の並びも）同じ。
* エラーなら、評価が結果を持たず、その失敗の原因の中に、示した種類のエラーがある。原因の場所を述べているなら、その場所も原因の 1 つである。
  WHERE が除く行の上で、早い評価でだけ起こりうるエラーは、この原因に入らない。さらに、式とは別に計算される部分（副問い合わせと、行ごとの
  外部の処理）は、どれも値を持つ。その部分は、囲む IF などが必要としない行でも計算されるので、その部分の失敗は、書かれた順の評価の失敗
  とは言えない。また、Flowtract がスクリプトから計算したことを確かめるノード（`isGuess`）の失敗ではない。それが失敗しても、スクリプトそのものは失敗しない。

例: `IF(x = 0, FALSE, DIV(10, x) IN (SELECT y FROM u))` の `x = 0` の行でのエラーは、これを満たさない。
`DIV(10, x)` を選び、WHERE に別の `IN (SELECT …)` がある問い合わせの、残った行 `x = 0` でのエラーは、満たす。残った行で割り算が失敗し、
WHERE が除く行で桁あふれが起こりうる問い合わせでは、0 による除算は満たし、桁あふれは満たさない。 -/
def Counterexample.WrittenShows (m : Model) (cx : Counterexample) (E : RunWorld) (st : Nat → Step) : Prop :=
  match cx.shown with
  | .success t => (m.written E cx.db st).ok = true ∧ (m.written E cx.db st).rows = t
  | .failure e => Closure.partsDone E m.nodes m.target st cx.db = true ∧
      (∃ c ∈ Closure.failures E m.nodes m.target st cx.db, c.at_.err = e) ∧
      (∀ c ∈ cx.cause, c ∈ Closure.failures E m.nodes m.target st cx.db) ∧ ∀ c ∈ Closure.failures E m.nodes m.target st cx.db, isGuess c.node = false

instance {m : Model} {cx : Counterexample} {E : RunWorld} {st : Nat → Step} : Decidable (cx.WrittenShows m E st) := by
  unfold Counterexample.WrittenShows; split <;> infer_instance

/-- **The plain name of an input has the rows of a reading that happens.**

意味: 複数の文が読む入力のどれについても、テーブル名だけの名前の行が、この実行で文が実際に読む内容の 1 つであること。この実行でその入力を読む文が 1 つも無ければ、
何も求めない。実行しない分岐の文が読むはずだった内容を、名前が指していれば、これは成り立たない。

例: `IF 1 = 2 THEN INSERT … SELECT … FROM raw.orders; END IF` の読み取りの行を、`raw.orders` という名前の行にしたデータは、これを満たさない。 -/
def Counterexample.NamesHappen (m : Model) (cx : Counterexample) (E : RunWorld) (st : Nat → Step) : Prop :=
  m.among = [] ∨ ∀ x ∈ m.among, (∀ r ∈ x.2, r ∉ Closure.carried E m.target [] [] m.nodes st cx.db) ∨
    ∃ r ∈ x.2, r ∈ Closure.carried E m.target [] [] m.nodes st cx.db ∧ cx.db x.1 = cx.db r

instance {m : Model} {cx : Counterexample} {E : RunWorld} {st : Nat → Step} : Decidable (cx.NamesHappen m E st) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Closes `Counterexample.NamesHappen` by computation, or says what is wrong with the data. -/
macro "names_happen" : tactic => `(tactic| first
  | exact Or.inl rfl
  | decide +kernel
  | fail "the plain name of an input stands for a reading that does not happen in this run, or the data do not say enough to compute which readings happen. In the first case name the reading, or give the plain name the rows of a reading whose statement this run carries out; in the second write the data out as literals")

/-- **What is confirmed about every counterexample candidate.**

意味: どの反例の候補についても確かめること。
* `wellFormed` — データの形が整っている。
* `runs` — 証明の対象になる実行である。入力は宣言されたテーブルが持ちうるもので、並べた前提をすべて満たす。仮定した答えは、
  契約が許すものである。生成された前提も成り立つ。
* `shows` — 書いていない呼び出しの答えや実行日が何であっても、実行が示すものはデータのとおりで、（早い評価に依ってもよい反例では）述べた
  場所はそのエラーが起こりうる場所である。つまり、データは、違反が外部の何に頼るかを、すべて書いている。
* `written` — データがそう主張するなら、どの条件も書かれた位置で評価する実行も、同じことを示す。示すエラーも、述べた場所も、その評価が
  結果を持たない原因の 1 つである。
* `names` — 複数の文が読む入力の、テーブル名だけの名前の行は、この実行で起こる読み取りの内容である。

例: `raw.orders` に、4 つの値をその型で持つ行が 1 つあり、モデルがその行から、書かれたテーブルを作る。 -/
structure Counterexample.Presents (m : Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef)
    (cx : Counterexample) (base : RunWorld) (st : Nat → Step) : Prop where
  wellFormed : cx.WellFormed m
  runs : Runs m all as (cx.world base) cx.db st
  shows : ∀ other, cx.shown.Of (m.run (cx.world other) cx.db st) ∧ cx.CauseHolds m (cx.world other) st
  written : cx.reference = .written → ∃ st', ∀ other, cx.WrittenShows m (cx.world other) st'
  names : cx.NamesHappen m (cx.world base) st

/-- **A counterexample to a postcondition proposition.**

意味: 事後条件の命題への反例。候補について確かめること（`Presents`）がすべて成り立つ実行があり、その実行は成功して、できあがった
テーブルが要件の文の条件を満たさないこと。文が実行の時点を名指しするなら、その時点は、データに書く。書いていない時点が何であっても、満たさない。

例: 「金額はすべて正」に対して、金額が `0` の行を含む出力を返す、許された実行。 -/
def postRefutes (m : Model) (all : List GoogleSql.Core.Contract) (rd : ReqDef) (as : List AssumptionDef)
    (cx : Counterexample) : Prop :=
  (∃ base st, cx.Presents m all as base st) ∧ ∃ t, cx.shown = .success t ∧ ∀ other, ¬ @rd.post (m.moment (cx.world other)) cx.db t

/-- **A counterexample to normal execution** (and to a success proposition).

意味: 正常実行（および成功の保証の命題）への反例。候補について確かめること（`Presents`）がすべて成り立つ実行があり、その実行で
エラーが起こりうること。

例: 金額が 9223372036854775807 の注文に対して `金額 + 1` を計算する SQL の、桁あふれ。 -/
def runRefutes (m : Model) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (cx : Counterexample) : Prop :=
  (∃ base st, cx.Presents m all as base st) ∧ ∃ e, cx.shown = .failure e

/-! ## The same inputs as the goals -/

theorem exists_nodup_names : ∀ l : List String, ∃ names : List String,
    names.Nodup ∧ ∀ n, n ∈ names ↔ n ∈ l
  | [] => ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | a :: l => by
    obtain ⟨names, hnd, hm⟩ := exists_nodup_names l
    by_cases ha : a ∈ l
    · refine ⟨names, hnd, fun n => (hm n).trans ⟨List.mem_cons_of_mem _, fun h => ?_⟩⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ha
      · exact h
    · exact ⟨a :: names, List.nodup_cons.2 ⟨fun h => ha ((hm a).1 h), hnd⟩, fun n => by
        simp [hm n]⟩

/-- 題名: 前提が宣言するテーブルがどれもモデルの入力なら、証明目標が対象にする入力の、宣言された入力テーブルの内容は、反例のデータとして書ける

**The content of the declared input tables of every admissible database can be written as
the data of a candidate.** Let `db` be an input a goal speaks about (`Admissible m as db`),
and let every listed assumption be about declared input tables only. Then there are data —
the declared input tables, each once, with their content in `db` — whose database is
admissible too and has the same content for every declared input table. Together with the
first part of `Counterexample.Presents` (a confirmed input is `Admissible`), proofs and
counterexamples speak about the same contents of the input tables.

**証明目標が対象にするどの入力も、宣言された入力テーブルの内容は、反例のデータとして書ける。** `db` が
証明目標の対象にする入力（`Admissible`）で、並べた前提がどれも、宣言された入力テーブルと、
無いと述べられたテーブルだけについてのものであるとする。このとき、宣言された入力テーブルをちょうど 1 回ずつ挙げ、`db` での内容を持つデータの
並びがあって、それが表すデータベースも証明目標の対象にする入力であり、宣言されたどの入力テーブルの内容も
`db` と同じである。逆に、確認された反例の入力は証明目標の対象にする入力である（`Counterexample.Presents`）。
したがって、証明と反例は、入力テーブルの同じ内容について述べている。

変数:
* `m` — 形式モデル。例: 入力が `raw.orders` のモデル
* `as` — 前提の並び。例: 「`order_id` は重複しない」
* `db` — 証明目標が対象にする入力。例: `raw.orders` に 3 行あるデータベース
* `a`、`n` — 前提と、それが対象に宣言したテーブルの名前。例: `raw.orders`
* `inputs` — 反例のデータに書く、テーブルごとの内容。例: `raw.orders` とその 3 行
* `cx` — その内容を持つ、どの反例のデータでもよい（結果や覚え書きは問わない）
* `t` — 宣言された入力テーブル。例: `raw.orders` の宣言 -/
theorem admissible_data [RunMoment] {m : Model} {as : List AssumptionDef} {db : Database}
    (hadm : Admissible m as db)
    (habs : ∀ n ∈ m.absent, db n = none) (hnam : NamedBy m.among db)
    (hin : ∀ x ∈ m.among, x.1 ∈ m.inputs.map (·.table) ∧ ∀ r ∈ x.2, r ∈ m.inputs.map (·.table))
    (hdecl : ∀ a ∈ as, ∀ n ∈ a.tables, n ∈ m.inputs.map (·.table) ∨ n ∈ m.absent) :
    ∃ inputs : List (String × Table),
      (inputs.map (·.1)).Nodup ∧ (∀ x ∈ inputs, x.1 ∈ m.inputs.map (·.table)) ∧
      ∀ cx : Counterexample, cx.inputs = inputs →
        Admissible m as cx.db ∧ (∀ n ∈ m.absent, cx.db n = none) ∧ NamedBy m.among cx.db ∧ ∀ t ∈ m.inputs, cx.db t.table = db t.table := by
  obtain ⟨names, hnd, hmem⟩ := exists_nodup_names (m.inputs.map (·.table))
  refine ⟨names.map fun n => (n, (db n).getD []), ?_, ?_, fun cx hcx => ?_⟩
  · simpa [Function.comp_def] using hnd
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    exact (hmem n).1 hn
  · have hsame : ∀ t ∈ m.inputs, cx.db t.table = db t.table := by
      intro t ht
      obtain ⟨rows, hdb, -⟩ := inputsConform_iff.1 hadm.1 t ht
      have hn : t.table ∈ names := (hmem _).2 (List.mem_map_of_mem ht)
      simp only [Counterexample.db, hcx, List.find?_map, Option.map_map]
      have hf : names.find? ((fun x : String × Table => x.1 == t.table) ∘
          fun n => (n, (db n).getD [])) = some t.table := by
        cases hx : names.find? ((fun x : String × Table => x.1 == t.table) ∘
            fun n => (n, (db n).getD [])) with
        | none => simpa using List.find?_eq_none.1 hx t.table hn
        | some n => have := List.find?_some hx; simpa using this
      rw [hf]
      simp [hdb]
    have hnone : ∀ n ∈ m.absent, cx.db n = none := by
      intro n hn
      simp only [Counterexample.db, hcx, Option.map_eq_none_iff, List.find?_eq_none, List.forall_mem_map, beq_iff_eq]
      rintro n' hn' rfl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((hmem _).1 hn')
      obtain ⟨rows, e, -⟩ := inputsConform_iff.1 hadm.1 t ht
      rw [habs _ hn] at e; cases e
    refine ⟨⟨inputsConform_iff.2 fun t ht => ?_, fun a ha => ?_⟩, hnone, fun x hx => ?_, hsame⟩
    · obtain ⟨rows, hdb, hrows⟩ := inputsConform_iff.1 hadm.1 t ht
      exact ⟨rows, (hsame t ht).trans hdb, hrows⟩
    · refine (a.toPremise.holds_congr plainWorld cx.db db fun n hn => ?_).2 (hadm.2 a ha)
      rcases hdecl a ha n hn with h | h
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
        exact hsame t ht
      · rw [hnone n h, habs n h]
    · have same : ∀ n ∈ m.inputs.map (·.table), cx.db n = db n := List.forall_mem_map.2 hsame
      obtain ⟨r, hr, e⟩ := hnam x hx
      exact ⟨r, hr, by rw [same _ (hin x hx).1, same _ ((hin x hx).2 r hr), e]⟩

/-! ## A counterexample refutes the goal -/

section
variable {m : Model} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as bs : List AssumptionDef} {cx : Counterexample}

/-- 題名: 事後条件の命題への反例があれば、その命題の証明目標は成り立たない

**A counterexample to a postcondition proposition refutes its goal.**

**事後条件の命題への反例があれば、その命題の証明目標は成り立たない。** モデルが 1 つの入力に複数の結果を許すときも、要件を
満たさない許された結果が 1 つあれば足りる（証明目標は、許されるどの結果についても述べるから）。

変数:
* `m` — 形式モデル。例: WHERE の条件を外した `mart.valid_orders` のモデル
* `all` — プロジェクトの契約の定数。例: 契約なし
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が `0` の注文 1 件と、その注文を含む出力 -/
theorem postRefutes_not_goal (h : postRefutes m all rd as cx) : ¬ postGoal m all rd as := by
  obtain ⟨⟨base, st, hp⟩, t, ht, hv⟩ := h
  intro hg
  obtain ⟨hok, he⟩ : (m.run (cx.world base) cx.db st).ok = true ∧ (m.run (cx.world base) cx.db st).rows = t := by
    simpa [ht, Shown.Of] using (hp.shows base).1
  exact hv base (he ▸ hg _ _ st hp.runs hok)

/-- 題名: 正常実行への反例があれば、正常実行の証明目標は成り立たない

**A counterexample to normal execution refutes the goal of normal execution.**

変数:
* `m` — 形式モデル。例: `金額 + 1` を出力する `mart.valid_orders` のモデル
* `all` — プロジェクトの契約の定数。例: 契約なし
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が 9223372036854775807 の注文 1 件と、桁あふれ -/
theorem runRefutes_not_goal (h : runRefutes m all as cx) : ¬ runGoal m all as := by
  obtain ⟨⟨base, st, hp⟩, e, he⟩ := h
  intro hg
  have : e ∈ (m.run (cx.world base) cx.db st).errs := by simpa [he, Shown.Of] using (hp.shows base).1
  rw [hg _ _ st hp.runs] at this
  cases this

/-- 題名: 正常実行への反例があれば、同じ前提の成功の保証の証明目標は、文が何であっても成り立たない

**A counterexample to normal execution refutes every success goal** of the same model
and assumptions, whatever the statement. -/
theorem runRefutes_not_success (h : runRefutes m all as cx) : ¬ successGoal m all rd as :=
  fun hg => runRefutes_not_goal h hg

theorem Counterexample.Presents.mono (hsub : ∀ a ∈ as, a ∈ bs) {base : RunWorld} {st : Nat → Step}
    (h : cx.Presents m all bs base st) : cx.Presents m all as base st :=
  ⟨h.wellFormed, h.runs.mono hsub, h.shows, h.written, h.names⟩

/-- 題名: 「書かれたとおりの評価で起こる」と述べた事後条件の反例には、契約に従う世界での、書かれたとおりの評価が成功し、その結果が文を満たさない実行がある

**The evaluation as written shows the violation** (`Reference.written`).

変数:
* `m` — 今回のモデル。例: 有効な注文を選ぶ 1 つのテーブルのモデル
* `all` — 宣言されたすべての契約。例: 解約予測の契約 1 つ
* `rd` — 反する要件の文。例: 金額はすべて正
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額 0 の注文 1 件 -/
theorem postRefutes_written {m : Model} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as : List AssumptionDef}
    {cx : Counterexample} (h : postRefutes m all rd as cx) (hr : cx.reference = .written) :
    ∃ E st, E.Conforms (m.contractsOf all) ∧ (m.written E cx.db st).ok = true ∧ ¬ @rd.post (m.moment E) cx.db (m.written E cx.db st).rows := by
  obtain ⟨⟨base, st, hp⟩, t, ht, hv⟩ := h
  obtain ⟨st', hw⟩ := hp.written hr
  have := hw base
  simp only [Counterexample.WrittenShows, ht] at this
  exact ⟨cx.world base, st', hp.runs.world, this.1, by rw [this.2]; exact hv base⟩

/-- 題名: 「書かれたとおりの評価で起こる」と述べた正常実行の反例では、契約に従う世界に、書かれたとおりの評価が結果を持たない実行があり、反例が示すエラーと、述べた場所は、どちらもその失敗の原因の 1 つであって、式の中の副問い合わせや外部の処理の失敗でも、Flowtract がスクリプトから計算したことの確認の失敗でもない

**The evaluation as written fails, and with the error shown** (`Reference.written`): place, kind and evaluation belong
together. The failure is not that of a subquery or an external call inside an expression, which the run computes also where
the expression does not need it. What an entry of the list is: `Closure.failures_place`.

述べていないこと: その原因がただ 1 つであること。

変数:
* `m` — 今回のモデル。例: 金額に 1 を足す 1 つのテーブルのモデル
* `all` — 宣言されたすべての契約。例: 解約予測の契約 1 つ
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が INT64 の最大の値である注文 1 件
* `e` — 反例が示すエラー。例: 桁あふれ
* `c` — その失敗の原因の 1 つ。例: 射影の 2 番目の式と、その行 -/
theorem runRefutes_written {m : Model} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef}
    {cx : Counterexample} (ht : m.nodes.HasTarget m.target) (h : runRefutes m all as cx) (hr : cx.reference = .written) :
    ∃ e, cx.shown = .failure e ∧ ∃ E st, E.Conforms (m.contractsOf all) ∧ (m.written E cx.db st).ok = false ∧
      Closure.partsDone E m.nodes m.target st cx.db = true ∧ (∃ c ∈ Closure.failures E m.nodes m.target st cx.db, c.at_.err = e) ∧
      (∀ c, cx.cause = some c → c.at_.err = e ∧ c ∈ Closure.failures E m.nodes m.target st cx.db) ∧
      ∀ c ∈ Closure.failures E m.nodes m.target st cx.db, isGuess c.node = false := by
  obtain ⟨⟨base, st, hp⟩, e, he⟩ := h
  obtain ⟨st', hw⟩ := hp.written hr
  have h1 := hw base
  simp only [Counterexample.WrittenShows, he] at h1
  obtain ⟨h1, ⟨c, h2, h3⟩, h4, hg⟩ := h1
  refine ⟨e, he, cx.world base, st', hp.runs.world, Bool.eq_false_iff.2 fun hk => ?_, h1, ⟨c, h2, h3⟩, fun c hc => ⟨?_, h4 c hc⟩, hg⟩
  · exact List.ne_nil_of_mem h2 ((Closure.failures_told _ ht _ _).1 hk)
  · have h5 := ((hp.shows base).2 c hc).1
    rw [he] at h5; cases h5; rfl

/-- 題名: 確認された反例のデータでは、複数の文が読む入力の名前だけの行は、同じ実行で実際に起こる読み取りの内容である

**A confirmed counterexample rests on readings that happen.** If a statement of the run reads the input, the plain name has the rows of a reading whose
statement the run carries out. A reading in a branch the run does not take is never the one.

変数:
* `m` — 今回のモデル。例: `raw.orders` を、`INSERT` と、実行されない `IF` の枝の `INSERT` が読む更新
* `all` — 宣言されたすべての契約。例: 契約なし
* `as` — 前提の並び。例: 前提なし
* `rd` — 要件の文。例: 出力の行はどれも `raw.orders` に在る
* `cx` — 反例のデータ。例: 枝の外の読み取りに注文が 1 件ある入力 -/
theorem refutes_names (h : postRefutes m all rd as cx ∨ runRefutes m all as cx) :
    ∃ E st, Runs m all as E cx.db st ∧ cx.shown.Of (m.run E cx.db st) ∧ cx.NamesHappen m E st := by
  rcases h with ⟨⟨base, st, hp⟩, -⟩ | ⟨⟨base, st, hp⟩, -⟩ <;> exact ⟨cx.world base, st, hp.runs, (hp.shows base).1, hp.names⟩

/-- 題名: 確認された反例が示すエラーには、同じ入力と答えの実行の中に、それを起こす場所があり、その種類は、SQL の処理が起こすものである

**The kind of error a confirmed counterexample shows is raised by a place of its run**, also where the data state no
cause: it is no entry of the bookkeeping (a target that was not written, a fault of the plan).

変数:
* `m` — 今回のモデル。例: `DIV(10, 金額)` を出力するテーブルのモデル
* `all` — 宣言されたすべての契約。例: 契約なし
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 金額が 0 の注文 1 件と、0 による除算
* `e` — 反例が示すエラー。例: 0 による除算 -/
theorem runRefutes_placed (ht : m.nodes.HasTarget m.target) (h : runRefutes m all as cx) :
    ∃ e, cx.shown = .failure e ∧ e.ofPlan = false ∧ ∃ base st, Runs m all as (cx.world base) cx.db st ∧
      ∃ c ∈ Closure.causes (cx.world base) m.nodes m.target st cx.db, c.at_.err = e := by
  obtain ⟨⟨base, st, hp⟩, e, he⟩ := h
  have h1 := hp.wellFormed.2.2.2.2.2.1
  have h2 := (hp.shows base).1
  rw [he] at h1 h2
  exact ⟨e, he, by simpa [Shown.ofSql] using h1, base, st, hp.runs, Closure.causes_all _ ht _ _ h2⟩

/-- **A counterexample under more assumptions is a counterexample under fewer.**

**多い前提のもとでの反例は、その一部の前提のもとでも反例である。** -/
theorem postRefutes_mono (hsub : ∀ a ∈ as, a ∈ bs) (h : postRefutes m all rd bs cx) : postRefutes m all rd as cx :=
  ⟨let ⟨b, st, hp⟩ := h.1; ⟨b, st, hp.mono hsub⟩, h.2⟩

theorem runRefutes_mono (hsub : ∀ a ∈ as, a ∈ bs) (h : runRefutes m all bs cx) : runRefutes m all as cx :=
  ⟨let ⟨b, st, hp⟩ := h.1; ⟨b, st, hp.mono hsub⟩, h.2⟩

/-- 題名: 早い評価に依ってもよい反例が述べる場所は、書かれた入力と答えのもとで、そのエラーが起こりうる場所である

**The place a confirmed counterexample states is confirmed with it.** For data that claim the evaluation as written the
place is one of the reasons of its failure: `runRefutes_written`.

述べていないこと: その場所がただ 1 つであること。 -/
theorem runRefutes_cause {c : NodeCause} (h : runRefutes m all as cx) (hr : cx.reference = .early) (hc : cx.cause = some c) :
    ∃ base st, Runs m all as (cx.world base) cx.db st ∧ c ∈ Closure.causes (cx.world base) m.nodes m.target st cx.db ∧
      c.at_.err ∈ (m.run (cx.world base) cx.db st).errs :=
  let ⟨⟨base, st, hp⟩, _⟩ := h
  have := ((hp.shows base).2 c hc).2 hr
  ⟨base, st, hp.runs, this, Closure.causes_err _ _ _ _ _ c this⟩

/-- 題名: 事後条件への反例のデータは、エラーの原因を述べない

**Data of a counterexample to a postcondition state no place of an error.** -/
theorem postRefutes_no_cause (h : postRefutes m all rd as cx) : cx.cause = none := by
  obtain ⟨⟨base, st, hp⟩, t, ht, -⟩ := h
  cases hc : cx.cause with
  | none => rfl
  | some c => have := ((hp.shows base).2 c hc).1; rw [ht] at this; cases this

/-- 題名: 反例が仮定した外部の答えは、契約に合う 1 つの世界で同時に返りうるもので、書いていない答えや実行日を何に変えても、実行が示すものは変わらない

**A counterexample states all it assumes of the outside.** The listed answers are together those of a world that
conforms to the contracts, and what the run shows depends on no answer and no day that is not listed.

変数:
* `m` — 形式モデル。例: `ML.PREDICT` を呼ぶ `mart.churn_scores` のモデル
* `all` — プロジェクトの契約。例: 予測の値が NULL になりうるという契約
* `as` — 前提の定義。例: なし
* `cx` — 反例のデータ。例: 予測が NULL になる 1 回の呼び出しを仮定したもの
* `base` — 書いていない呼び出しに答える世界。例: どの呼び出しも失敗する世界
* `st` — エンジンの選択。例: 並べ替えをしない選択 -/
theorem Counterexample.Presents.answers {m : Model} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef}
    {cx : Counterexample} {base : RunWorld} {st : Nat → Step} (h : cx.Presents m all as base st) :
    (∃ E : RunWorld, E.Conforms (m.contractsOf all) ∧
      ∀ x ∈ cx.answers, ∀ b, E.ext ⟨x.node, x.place, b⟩ x.callee ⟨x.consts, x.rows⟩ = x.result) ∧
    ∀ other, cx.shown.Of (m.run (cx.world other) cx.db st) := by
  refine ⟨⟨cx.world base, h.runs.world, fun x hx b => ?_⟩, fun o => (h.shows o).1⟩
  have key : ∀ {l : List ExternalAnswer}, (l.map (·.key)).Nodup → x ∈ l →
      l.find? (fun y => decide (y.key = x.key)) = some x := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons y l ih =>
      intro hn hm
      rw [List.map_cons, List.nodup_cons] at hn
      by_cases hy : y.key = x.key
      · rcases List.mem_cons.1 hm with rfl | hm
        · simp
        · exact absurd (hy ▸ List.mem_map_of_mem hm) hn.1
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact absurd rfl hy
        · simpa [List.find?_cons, hy] using ih hn.2 hm
  show (match cx.answers.find? (fun y => decide (y.key = x.key)) with
    | some y => y.result
    | none => base.ext ⟨x.node, x.place, b⟩ x.callee ⟨x.consts, x.rows⟩) = x.result
  rw [key h.wellFormed.2.2.2.2.1 hx]

/-! ## What an author uses -/

/-- 意味: 反例の候補について、計算で確かめられること。契約と作成者の前提は含まない。 -/
def Counterexample.Checks (m : Model) (cx : Counterexample) (base : RunWorld) (st : Nat → Step) : Prop :=
  cx.WellFormed m ∧ (∀ t ∈ m.inputs, ∃ rows, cx.db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r) ∧ (∀ n ∈ m.absent, cx.db n = none) ∧
    (∀ k ∈ Closure.sizes m.nodes m.target, Closure.SizeFits (cx.world base) m.nodes m.target cx.db st k) ∧ m.ClockFits (cx.world base) ∧ NamedBy m.among cx.db

instance {db : Database} {t : Schema.Table} : Decidable (∃ rows, db t.table = some rows ∧ ∀ r ∈ rows, InputRow t r) :=
  match h : db t.table with
  | none => .isFalse fun ⟨_, h', _⟩ => by cases h'
  | some rows => decidable_of_iff (∀ r ∈ rows, InputRow t r) ⟨fun hx => ⟨rows, rfl, hx⟩, fun ⟨_, h', hx⟩ => by cases h'; exact hx⟩

instance {E : RunWorld} : Decidable (m.ClockFits E) := inferInstanceAs (Decidable (MomentsFit ..))

instance {base : RunWorld} {st : Nat → Step} : Decidable (cx.Checks m base st) := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether an error is possible in a run is asked of the reasons of its failure first: all the errors of the run
include those on every row an engine may meet early, which are many beside several subqueries.

意味: 実行がデータの示すとおりであることの計算。エラーなら、まず、実行が失敗する原因（`Closure.faults`）の中を探し、無いときだけ、
起こりうるエラーのすべてを計算する。 -/
def Counterexample.shownB (m : Model) (cx : Counterexample) (st : Nat → Step) (E : RunWorld) : Bool :=
  (match cx.shown with
    | .success _ => false
    | .failure e => (Closure.faults E m.nodes m.target st cx.db).any (decide <| · = e)) ||
  decide (cx.shown.Of (m.run E cx.db st))

theorem Counterexample.shownB_of {st : Nat → Step} {E : RunWorld} (h : cx.shownB m st E = true) : cx.shown.Of (m.run E cx.db st) := by
  unfold shownB at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · split at h
    · cases h
    · rename_i e he
      obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
      cases of_decide_eq_true h
      rw [he]
      exact Closure.faults_err _ _ _ _ _ hx
  · exact of_decide_eq_true h

/-- What the run shows, as a computation. -/
def Counterexample.showsB (m : Model) (cx : Counterexample) (st : Nat → Step) (E : RunWorld) : Bool :=
  cx.shownB m st (cx.world E) && decide (cx.CauseHolds m (cx.world E) st) &&
    match cx.reference with
    | .written => decide (cx.WrittenShows m (cx.world E) st)
    | .early => true

/-- 題名: 計算で確かめた内容が、どの選択でも同じ実行を示すなら、反例のデータは実行を正しく示している -/
theorem Counterexample.presents_of {base : RunWorld} {st : Nat → Step} (h : cx.Checks m base st)
    (hw : (cx.world base).Conforms (m.contractsOf all)) (ha : ∀ a ∈ as, @a.holds (m.moment (cx.world base)) cx.db)
    (hc : ∀ other, cx.showsB m st other = true) (hn : cx.NamesHappen m (cx.world base) st := by names_happen) : cx.Presents m all as base st :=
  ⟨h.1, ⟨hw, ⟨inputsConform_iff.2 h.2.1, ha⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun o => by have := hc o; simp only [showsB, Bool.and_eq_true, decide_eq_true_eq] at this; exact ⟨shownB_of this.1.1, this.1.2⟩,
    fun hr => ⟨st, fun o => by have := hc o; simp only [showsB, hr, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2⟩, hn⟩

/-- 題名: 計算で確かめた成功の結果が要件の文の条件を破るなら、事後条件への反例が成り立つ

**A refutation of a postcondition from a computation.** `h` is proved by `by decide +kernel` (it computes the run; `by decide` takes memory that grows much faster than the plan), `hc` by
`by same_run`, `hw` by `conforms_nil rfl` where the closure calls nothing external. `hm` is found by itself: where the statement
names the moment of the run, the data have to give the moment of the target (`times` or `days`). -/
theorem postRefutes_of (base : RunWorld) (st : Nat → Step) {t : Table} (ht : cx.shown = .success t) (h : cx.Checks m base st)
    (hw : (cx.world base).Conforms (m.contractsOf all)) (ha : ∀ a ∈ as, @a.holds (m.moment (cx.world base)) cx.db)
    (hc : ∀ other, cx.showsB m st other = true) (hv : ¬ @rd.post (m.moment (cx.world base)) cx.db t)
    (hm : ∀ other, @rd.post (m.moment (cx.world other)) cx.db t → @rd.post (m.moment (cx.world base)) cx.db t := by exact fun _ h => h)
    (hn : cx.NamesHappen m (cx.world base) st := by names_happen) :
    postRefutes m all rd as cx :=
  ⟨⟨base, st, cx.presents_of h hw ha hc hn⟩, t, ht, fun other h => hv (hm other h)⟩

/-- 題名: 計算で確かめた失敗が契約と前提のもとで起こるなら、正常実行への反例が成り立つ -/
theorem runRefutes_of (base : RunWorld) (st : Nat → Step) {e : Err} (he : cx.shown = .failure e) (h : cx.Checks m base st)
    (hw : (cx.world base).Conforms (m.contractsOf all)) (ha : ∀ a ∈ as, @a.holds (m.moment (cx.world base)) cx.db)
    (hc : ∀ other, cx.showsB m st other = true) (hn : cx.NamesHappen m (cx.world base) st := by names_happen) : runRefutes m all as cx :=
  ⟨⟨base, st, cx.presents_of h hw ha hc hn⟩, e, he⟩

/-- `plainWorld` that prints every call it is asked, with its place and arguments: what an author has to
list as `answers`. Use: `#eval (m.run (cx.world askWorld) cx.db st).errs`. -/
def askWorld : RunWorld :=
  { plainWorld with
    ext := fun s g a =>
      dbgTrace s!"node {s.node}, place {s.place}, {repr g}, consts {repr a.consts}, rows {repr a.rows}" fun _ => .error .external }

theorem conforms_nil {E : RunWorld} (h : m.contracts = []) : E.Conforms (m.contractsOf all) := by
  intro n c hc; simp [Model.contractsOf, h] at hc

/-- 意味: 反例に書いた、組み込み関数の値のどれもが契約 `c` に合うなら、反例の世界での、その関数のどの値も `c` に合う。 -/
theorem Counterexample.world_known {cs : List GoogleSql.Core.Contract} {base : RunWorld} {n : String} (hb : (base.at n).Conforms cs) {c : GoogleSql.Core.Contract} (hc : c ∈ cs)
    (h : ∀ x ∈ cx.builtins, c.knows = some x.fn → c.Suits x.args x.result) :
    ∀ f, c.knows = some f → ∀ vs, c.Suits vs (((cx.world base).at n).env.fns.value f vs) := by
  intro f hf vs
  have hv := (hb c hc).known f hf vs
  have put : ∀ (F : GoogleSql.Core.Fns) (l : List GoogleSql.Core.BuiltinValue), (∀ x ∈ l, x ∈ cx.builtins) → c.Suits vs (F.value f vs) → c.Suits vs ((F.with l).value f vs) := by
    intro F l hl hF
    unfold GoogleSql.Core.Fns.value at hF ⊢
    split at hF <;> rename_i hk
    · exact hF
    · simp only [GoogleSql.Core.Fns.with]
      split
      · rename_i x hx
        have he := List.find?_some hx
        simp only [decide_eq_true_eq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        exact h x (hl x (List.mem_of_find?_eq_some hx)) hf
      · exact hF
  simp only [GoogleSql.Core.RunWorld.at, GoogleSql.Core.RunWorld.env, GoogleSql.Core.Fns.mix_value, Counterexample.world] at hv ⊢
  split at hv <;> rename_i hl <;> simp only [hl, ↓reduceIte, Bool.false_eq_true]
  · exact put _ _ (fun _ h => h) hv
  · exact put _ _ (fun _ h => (List.mem_filter.1 h).1) hv

/-- 題名: 同じ答えを返す約束の無い契約では、契約が許す答えを並べれば、その世界は契約に従う

**Listed answers conform one by one**, where no contract promises equal results for equal arguments:
it is enough that each is permitted, over any conforming world for the rest. So for the listed values of the functions left open (`hk`). -/
theorem Counterexample.world_conforms {cs : List GoogleSql.Core.Contract} {base : RunWorld} (hb : base.Conforms cs)
    (h : ∀ x ∈ cx.answers, ∀ c ∈ cs, c.callee = x.callee → c.same = none ∧
      (c.TypedArgs ⟨x.consts, x.rows⟩ → c.Permits ⟨x.consts, x.rows⟩ x.result))
    (hk' : ∀ x ∈ cx.builtins, ∀ c ∈ cs, c.knows = some x.fn → c.Suits x.args x.result := by intro x hx; cases hx) : (cx.world base).Conforms cs := by
  intro n c hc
  have look : ∀ s a, (∃ x ∈ cx.answers, x.key = ((s.node, s.place), c.callee, a) ∧ (cx.world base).ext s c.callee a = x.result) ∨
      (cx.world base).ext s c.callee a = base.ext s c.callee a := by
    intro s a
    simp only [Counterexample.world]
    cases hf : cx.answers.find? fun x => decide (x.key = ((s.node, s.place), c.callee, a)) with
    | none => exact .inr rfl
    | some x => exact .inl ⟨x, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩
  constructor
  · intro s a ha
    show c.Permits a ((cx.world base).ext s c.callee a)
    rcases look s a with ⟨x, hx, hk, he⟩ | he
    · simp only [ExternalAnswer.key, Prod.mk.injEq] at hk
      obtain ⟨-, hg, rfl⟩ := hk
      rw [he]; exact (h x hx c hc hg.symm).2 ha
    · rw [he]; exact (hb n c hc).permits s a ha
  · intro k hk s s' a b t u hs h1 h2 hab ht hu
    change (cx.world base).ext s c.callee a = _ at ht
    change (cx.world base).ext s' c.callee b = _ at hu
    rcases look s a with ⟨x, hx, hx', -⟩ | he
    · simp only [ExternalAnswer.key, Prod.mk.injEq] at hx'
      rw [(h x hx c hc hx'.2.1.symm).1] at hk; cases hk
    · rcases look s' b with ⟨x, hx, hx', -⟩ | he'
      · simp only [ExternalAnswer.key, Prod.mk.injEq] at hx'
        rw [(h x hx c hc hx'.2.1.symm).1] at hk; cases hk
      · rw [he] at ht; rw [he'] at hu
        exact (hb n c hc).same k hk s s' a b t u hs h1 h2 hab ht hu
  · exact cx.world_known (hb n) hc fun x hx => hk' x hx c hc

/-- 題名: 並べた答えが、契約に従う世界の答えそのものなら、反例の世界も契約に従う

**For contracts that promise equal results for equal arguments**: choose a conforming world that gives the listed answers itself. Where the
target is a view that is read after the run, that world may answer one thing in the run and another in the reading.

変数:
* `base` — 契約に従う世界。例: 実行の中では 1、対象のビューを読むときは 2 を返すもの
* `h` — 並べた答えが、どれも `base` の答えであること。具体的なデータでは計算で確かめられる -/
theorem Counterexample.world_conforms_of_base {cs : List GoogleSql.Core.Contract} {base : RunWorld} (hb : base.Conforms cs)
    (h : ∀ x ∈ cx.answers, ∀ b, base.ext ⟨x.node, x.place, b⟩ x.callee ⟨x.consts, x.rows⟩ = x.result)
    (hk : ∀ x ∈ cx.builtins, ∀ c ∈ cs, c.knows = some x.fn → c.Suits x.args x.result := by intro x hx; cases hx) : (cx.world base).Conforms cs := by
  have e : (cx.world base).ext = base.ext := by
    funext s g a
    simp only [Counterexample.world]
    cases hf : cx.answers.find? fun x => decide (x.key = ((s.node, s.place), g, a)) with
    | none => rfl
    | some x =>
      have hk := List.find?_some hf
      simp only [ExternalAnswer.key, decide_eq_true_eq, Prod.mk.injEq] at hk
      obtain ⟨⟨hn, hp⟩, rfl, rfl⟩ := hk
      have := h x (List.mem_of_find?_eq_some hf) s.above
      rw [hn, hp] at this
      exact this.symm
  intro n c hc
  have := hb n c hc
  constructor
  · show ∀ s a, _ → c.Permits a ((cx.world base).ext s c.callee a)
    rw [e]; exact this.permits
  · show ∀ k, _ → ∀ s s' a b t u, _ → _ → _ → _ → (cx.world base).ext s c.callee a = _ → (cx.world base).ext s' c.callee b = _ → _
    rw [e]; exact this.same
  · exact cx.world_known (hb n) hc fun x hx => hk x hx c hc

end

/-! ## The tree of the data -/

/-- 意味: テーブルの内容の木。行の木を順に並べたもの。 -/
def rowsTree : Table → Tree := Tree.ofList rowTree

theorem rowsTree_inj (a b : Table) : rowsTree a = rowsTree b ↔ a = b := Tree.ofList_inj rowTree_inj

/-- 意味: エラーの種類の木。 -/
def errTree : Err → Tree
  | .overflow => .node [.nat 0]
  | .divByZero => .node [.nat 1]
  | .outOfRange => .node [.nat 2]
  | .manyRows => .node [.nat 3]
  | .nullElement => .node [.nat 4]
  | .external => .node [.nat 5]
  | .size .count => .node [.nat 6, .nat 0]
  | .size .rowNumber => .node [.nat 6, .nat 1]
  | .size .length => .node [.nat 6, .nat 2]
  | .unknownColumn => .node [.nat 7]
  | .unknownTable => .node [.nat 8]
  | .typeMismatch => .node [.nat 9]
  | .argument => .node [.nat 10]
  | .iterations => .node [.nat 11]

theorem errTree_inj (a b : Err) : errTree a = errTree b ↔ a = b := by
  constructor
  · intro h
    rcases a with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
      rcases b with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;> first | rfl | (simp [errTree] at h)
  · rintro rfl; rfl

/-- 意味: 実行が示すものの木。 -/
def shownTree : Shown → Tree
  | .success t => .node [.nat 0, rowsTree t]
  | .failure e => .node [.nat 1, errTree e]

theorem shownTree_inj (a b : Shown) : shownTree a = shownTree b ↔ a = b := by
  cases a <;> cases b <;> simp [shownTree, rowsTree_inj, errTree_inj]

/-- 意味: 仮定した答え 1 つの木。 -/
def answerTree (x : ExternalAnswer) : Tree :=
  .node [.str x.node, Tree.ofList Tree.nat x.place, calleeTree x.callee, rowTree x.consts, rowsTree x.rows,
    Tree.ofOption rowsTree x.answer]

theorem answerTree_inj (a b : ExternalAnswer) : answerTree a = answerTree b ↔ a = b := by
  cases a; cases b
  simp [answerTree, Tree.ofList_inj (f := Tree.nat) (by simp), calleeTree_inj, rowTree_inj, rowsTree_inj,
    Tree.ofOption_inj rowsTree_inj]

/-- 意味: 仮定した関数の値 1 つの木。 -/
def builtinTree (x : BuiltinValue) : Tree :=
  .node [Tree.ofList Tree.nat x.fn.code, rowTree x.args, match x.result with
    | .ok v => .node [.nat 0, valueTree v]
    | .error e => .node [.nat 1, errTree e], Tree.ofOption Tree.str x.node]

theorem builtinTree_inj (a b : BuiltinValue) : builtinTree a = builtinTree b ↔ a = b := by
  constructor
  · intro h
    obtain ⟨f, as, r, n⟩ := a; obtain ⟨g, bs, s, m⟩ := b
    simp only [builtinTree, Tree.node.injEq, List.cons.injEq, Tree.ofList_inj (f := Tree.nat) (by simp), rowTree_inj,
      Tree.ofOption_inj (f := Tree.str) (by simp), and_true] at h
    obtain ⟨h1, rfl, h3, rfl⟩ := h
    cases BuiltinFn.code_inj h1
    cases r <;> cases s <;> simp [valueTree_inj, errTree_inj] at h3 <;> rw [h3]
  · rintro rfl; rfl

/-- 意味: まだ計算されていないかもしれない列の並びの木。 -/
def cellsTree : Cells → Tree := Tree.ofList (Tree.ofOption valueTree)

theorem cellsTree_inj (a b : Cells) : cellsTree a = cellsTree b ↔ a = b :=
  Tree.ofList_inj fun _ _ => Tree.ofOption_inj valueTree_inj

/-- 意味: エラーの場所の木。 -/
def causeTree (c : NodeCause) : Tree :=
  .node [.str c.node, Tree.ofList Tree.nat c.at_.path, limitTree c.at_.expr, Tree.ofList Tree.nat c.at_.sub, cellsTree c.at_.row, errTree c.at_.err]

theorem causeTree_inj (a b : NodeCause) : causeTree a = causeTree b ↔ a = b := by
  obtain ⟨_, ⟨_, _, _, _, _⟩⟩ := a; obtain ⟨_, ⟨_, _, _, _, _⟩⟩ := b
  simp [causeTree, Tree.ofList_inj (f := Tree.nat) (by simp), limitTree_inj, cellsTree_inj, errTree_inj]

/-- 意味: 条件の評価の位置についての主張の木。 -/
def referenceTree : Reference → Tree
  | .written => .nat 0
  | .early => .nat 1

theorem referenceTree_inj (a b : Reference) : referenceTree a = referenceTree b ↔ a = b := by
  cases a <;> cases b <;> simp [referenceTree]

/-- 意味: 反例のデータの木。データが持つどの項目も、木に入る。 -/
def Counterexample.toTree (cx : Counterexample) : Tree :=
  .node [Tree.ofList (pairTree Tree.str rowsTree) cx.inputs, Tree.ofList (pairTree Tree.str Tree.ofInt) cx.days,
    Tree.ofList answerTree cx.answers, shownTree cx.shown, .str cx.note, Tree.ofOption causeTree cx.cause, referenceTree cx.reference,
    Tree.ofList (pairTree Tree.str Tree.ofInt) cx.times, Tree.ofList builtinTree cx.builtins,
    Tree.ofList Tree.str cx.refresh]

/-- 題名: 検査で使う木が同じ 2 つの反例のデータは、同じデータである

**The tree determines the data of a counterexample.**

変数:
* `a` — 反例のデータ。例: プロジェクトの定数の値
* `b` — 木が同じ、もう 1 つのデータ。例: 検査のプログラムが読み取った値 -/
theorem Counterexample.toTree_injective {a b : Counterexample} (h : a.toTree = b.toTree) : a = b := by
  cases a; cases b
  simpa [Counterexample.toTree, Tree.ofList_inj (pairTree_inj (f := Tree.str) (by simp) rowsTree_inj),
    Tree.ofList_inj (pairTree_inj (f := Tree.str) (g := Tree.ofInt) (by simp) fun _ _ => Tree.ofInt_inj),
    Tree.ofList_inj answerTree_inj, shownTree_inj, Tree.ofOption_inj causeTree_inj,
    referenceTree_inj, Tree.ofList_inj builtinTree_inj, Tree.ofList_inj (f := Tree.str) (by simp), and_assoc] using h

/-! ## A counterexample to a pipeline -/

/-- 意味: 反例の実行が、どの場合のものか。データに行のあるテーブルは在り、`refresh` に挙げたノードは全件更新である。 -/
def Counterexample.case (cx : Counterexample) : Case := fun n => ⟨(cx.db n).isSome, cx.refresh.contains n⟩

/-- 意味: 全件更新を求めるノードが、どれも、全件更新の許されたノードであること。 -/
def Counterexample.RefreshOk (P : Program) (cx : Counterexample) : Prop :=
  ∀ n ∈ cx.refresh, ((P.nodes.states.lookup n).any fun u => u.refresh.isSome) = true

instance {P : Program} {cx : Counterexample} : Decidable (cx.RefreshOk P) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- 意味: 反例が示す場合の形式モデル。 -/
def Counterexample.model (P : Program) (cx : Counterexample) : Model := P.at cx.case

/-- 意味: 1 つのテーブルの、実行の前と後の内容の違い。同じ行が何回あるかも数える。
* `kept` — 前にも後にも在る行。
* `added` — 後にだけ在る行。
* `removed` — 前にだけ在る行。

例: 前が `(1, 5)`、後が `(1, 5)` と `(1, 7)` なら、残った行は `(1, 5)`、現れた行は `(1, 7)`、無くなった行は無い。値を 1 つ書き換えた行は、
無くなった 1 行と、現れた 1 行になる。 -/
structure RowChange where
  kept : Table
  added : Table
  removed : Table
  deriving DecidableEq, Repr

/-- **The rows that stayed, appeared and are gone**, computed from the two contents. Rows are the same when all their values are the same.

意味: 前の内容と後の内容から計算した、行の違い。前の行を順に見て、後の内容に同じ行が残っていれば 1 つずつ対応させる。行が同じとは、
どの列の値も同じことである。消してから同じ値で書き直した行（全件更新など）も、残った行になる。 -/
def rowChange : Table → Table → RowChange
  | [], new => ⟨[], new, []⟩
  | r :: old, new =>
    if r ∈ new then let c := rowChange old (new.erase r); ⟨r :: c.kept, c.added, c.removed⟩
    else let c := rowChange old new; ⟨c.kept, c.added, r :: c.removed⟩

/-- 題名: 前の内容は残った行と無くなった行を、後の内容は残った行と現れた行を合わせたものであり、無くなり、かつ現れた行は無い

**The change is exactly the difference of the two contents**, repetitions included.

変数:
* `old` — 前の内容。例: `(1, 5)` の 1 行
* `new` — 後の内容。例: `(1, 5)` と `(1, 7)` の 2 行 -/
theorem rowChange_split : ∀ old new : Table,
    List.Perm old ((rowChange old new).kept ++ (rowChange old new).removed) ∧
      List.Perm new ((rowChange old new).kept ++ (rowChange old new).added) ∧
      ∀ r ∈ (rowChange old new).removed, r ∉ (rowChange old new).added
  | [], new => by simp [rowChange]
  | r :: old, new => by
    by_cases h : r ∈ new
    · obtain ⟨h1, h2, h3⟩ := rowChange_split old (new.erase r)
      rw [rowChange, ite_eq_left h]
      exact ⟨h1.cons r, (List.perm_cons_erase h).trans (h2.cons r), h3⟩
    · obtain ⟨h1, h2, h3⟩ := rowChange_split old new
      rw [rowChange, ite_eq_right h]
      refine ⟨(h1.cons r).trans List.perm_middle.symm, h2, fun x hx => ?_⟩
      have hx : x ∈ r :: (rowChange old new).removed := hx
      rcases List.mem_cons.1 hx with e | hx
      · exact fun hm => h (h2.mem_iff.2 (List.mem_append_right _ (e ▸ hm)))
      · exact h3 x hx

/-- **What the run did to the rows of the final table**, where the table was there before the run and the run succeeds. It is
computed from the data, not stated by the author.

意味: 反例の実行が、最終テーブルの行に何をしたか。実行の前から在るテーブルで、実行が成功するときに限る。データの述べる前の内容と
後の内容から計算したもので、作成者が述べるものではない。どの行が要件の文に反するかは述べない。 -/
def Counterexample.change (P : Program) (cx : Counterexample) : Option RowChange :=
  match cx.db P.target, cx.shown with
  | some before, .success t => some (rowChange before t)
  | _, _ => none

/-- **A counterexample to a postcondition proposition of a pipeline**: a run of the case the data state — which tables with a state are
there, which nodes are fully refreshed.

意味: パイプラインの事後条件の命題への反例。データの示す場合（どのテーブルが既にあるか、どのノードが全件更新か）の実行が、成功して、要件の文の
条件を満たさない。

例: 既にある行と同じ注文 ID を持つ行を追加する増分更新で、「注文 ID は重複しない」に反する実行。 -/
def Program.postRefutes (P : Program) (all : List GoogleSql.Core.Contract) (rd : ReqDef) (as : List AssumptionDef) (cx : Counterexample) : Prop :=
  cx.RefreshOk P ∧ Verify.postRefutes (cx.model P) all rd as cx

/-- 意味: パイプラインの正常実行（および成功の保証の命題）への反例。データの示す場合の実行で、エラーが起こりうる。 -/
def Program.runRefutes (P : Program) (all : List GoogleSql.Core.Contract) (as : List AssumptionDef) (cx : Counterexample) : Prop :=
  cx.RefreshOk P ∧ Verify.runRefutes (cx.model P) all as cx

section
variable {P : Program} {all : List GoogleSql.Core.Contract} {rd : ReqDef} {as bs : List AssumptionDef} {cx : Counterexample} {m : Model}

/-- 題名: パイプラインの事後条件の命題への反例があれば、その命題の証明目標は成り立たない

**A counterexample to one case refutes the goal**, which is about every case.

変数:
* `P` — パイプラインの形式モデル。例: 行を追加する増分更新の `mart.sales` のモデル
* `all` — プロジェクトの契約の定数。例: 契約なし
* `rd` — 要件の文。例: 「注文 ID は重複しない」
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 既にある 1 行と、同じ注文 ID を持つ新しい注文 1 件 -/
theorem Program.postRefutes_not_goal (h : P.postRefutes all rd as cx) : ¬ P.postGoal all rd as :=
  fun hg => Verify.postRefutes_not_goal h.2 (hg _)

/-- 題名: 確認された反例が示す行の違いは、許された 1 回の実行の、前と後の最終テーブルの違いであり、その後の内容は要件の文を満たさない

**The change shown with a confirmed counterexample is a fact about its run**: the content before is a state the run starts from, the
content after is what the run leaves, and that content violates the statement.

述べていないこと: 現れた行が、要件の文に反する行であること。文は、テーブル全体について述べる。

変数:
* `P` — パイプラインの形式モデル。例: 行を追加する増分更新の `mart.sales` のモデル
* `all` — プロジェクトの契約の定数。例: 契約なし
* `rd` — 要件の文。例: 「注文 ID は重複しない」
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 既にある 1 行と、同じ注文 ID を持つ新しい注文 1 件
* `c` — 行の違い。例: 残った 1 行と、現れた 1 行
* `before` — 実行の前の内容
* `t` — 実行の後の内容 -/
theorem Program.postRefutes_change {c : RowChange} (h : P.postRefutes all rd as cx) (hc : cx.change P = some c) :
    ∃ before t E st, cx.db P.target = some before ∧ Runs (cx.model P) all as E cx.db st ∧
      ((cx.model P).run E cx.db st).ok = true ∧ ((cx.model P).run E cx.db st).rows = t ∧ ¬ @rd.post (P.moment E) cx.db t ∧
      List.Perm before (c.kept ++ c.removed) ∧ List.Perm t (c.kept ++ c.added) ∧ ∀ r ∈ c.removed, r ∉ c.added := by
  obtain ⟨-, ⟨base, st, hp⟩, t, ht, hv⟩ := h
  obtain ⟨hok, he⟩ : ((cx.model P).run (cx.world base) cx.db st).ok = true ∧ ((cx.model P).run (cx.world base) cx.db st).rows = t := by
    simpa [ht, Shown.Of] using (hp.shows base).1
  obtain ⟨before, hb, rfl⟩ : ∃ before, cx.db P.target = some before ∧ rowChange before t = c := by
    unfold Counterexample.change at hc
    rw [ht] at hc
    cases hb : cx.db P.target with
    | none => rw [hb] at hc; exact absurd hc (by simp)
    | some before => rw [hb] at hc; exact ⟨before, rfl, Option.some.inj hc⟩
  obtain ⟨h1, h2, h3⟩ := rowChange_split before t
  exact ⟨before, t, cx.world base, st, hb, hp.runs, hok, he, hv base, h1, h2, h3⟩

/-- 題名: パイプラインの正常実行への反例があれば、正常実行の証明目標は成り立たない -/
theorem Program.runRefutes_not_goal (h : P.runRefutes all as cx) : ¬ P.runGoal all as :=
  fun hg => Verify.runRefutes_not_goal h.2 (hg _)

/-- 題名: パイプラインの正常実行への反例があれば、同じ前提の成功の保証の証明目標は、文が何であっても成り立たない -/
theorem Program.runRefutes_not_success (h : P.runRefutes all as cx) : ¬ P.successGoal all rd as :=
  fun hg => Program.runRefutes_not_goal h hg

theorem Program.postRefutes_mono (hsub : ∀ a ∈ as, a ∈ bs) (h : P.postRefutes all rd bs cx) : P.postRefutes all rd as cx :=
  ⟨h.1, Verify.postRefutes_mono hsub h.2⟩

theorem Program.runRefutes_mono (hsub : ∀ a ∈ as, a ∈ bs) (h : P.runRefutes all bs cx) : P.runRefutes all as cx :=
  ⟨h.1, Verify.runRefutes_mono hsub h.2⟩

/-- 題名: 証明目標が対象にするどの入力も、入力テーブルと、実行の前の状態の内容は、反例のデータとして書ける

**Proofs and counterexamples speak about the same inputs**, in every case: the tables that are there, with their content, and those that are not.

変数:
* `P` — パイプラインの形式モデル。例: 増分更新の `mart.sales` のモデル
* `p` — 場合。例: `mart.sales` がまだ無い
* `as` — 前提の並び。例: 「既にある注文 ID は重複しない」
* `db` — 証明目標が対象にする入力。例: `raw.orders` に 3 行あるデータベース
* `inputs` — 反例のデータに書く、テーブルごとの内容
* `cx` — その内容を持つ、どの反例のデータでもよい -/
theorem Program.admissible_data [RunMoment] {p : Case} {db : Database} (ht : P.WellTyped all) (hadm : Admissible (P.at p) as db)
    (habs : ∀ n ∈ (P.at p).absent, db n = none) (hnam : NamedBy (P.amongAt p) db)
    (hdecl : ∀ a ∈ as, ∀ n ∈ a.tables, n ∈ (P.inputs ++ P.states).map (·.table)) :
    ∃ inputs : List (String × Table), ∀ cx : Counterexample, cx.inputs = inputs →
      Admissible (P.at p) as cx.db ∧ (∀ n ∈ (P.at p).absent, cx.db n = none) ∧ NamedBy (P.amongAt p) cx.db ∧ (∀ t ∈ P.inputs ++ P.states, cx.db t.table = db t.table) ∧
      P.Matches cx.case cx.db := by
  have hin : ∀ n ∈ P.inputs.map (·.table), n ∈ (P.at p).inputs.map (·.table) := fun n hn => List.map_append ▸ List.mem_append_left _ hn
  obtain ⟨inputs, -, -, h⟩ := Verify.admissible_data hadm habs hnam (fun x hx => ⟨hin _ (ht.amongAt p x hx).1, fun r hr => hin r ((ht.amongAt p x hx).2.2 r hr)⟩) fun a ha n hn => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (hdecl a ha n hn)
    rcases List.mem_append.1 ht with ht | ht
    · exact .inl (List.mem_map_of_mem (List.mem_append_left _ ht))
    · cases hp : (p t.table).present with
      | true => exact .inl (List.mem_map_of_mem (List.mem_append_right _ (List.mem_filter.2 ⟨ht, hp⟩)))
      | false => exact .inr (List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simp [hp]⟩))
  refine ⟨inputs, fun cx hcx => ?_⟩
  obtain ⟨h1, h2, h4, h3⟩ := h cx hcx
  refine ⟨h1, h2, h4, fun t ht => ?_, fun _ _ => rfl⟩
  rcases List.mem_append.1 ht with ht | ht
  · exact h3 t (List.mem_append_left _ ht)
  · cases hp : (p t.table).present with
    | true => exact h3 t (List.mem_append_right _ (List.mem_filter.2 ⟨ht, hp⟩))
    | false =>
      have hm : t.table ∈ (P.at p).absent := List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simp [hp]⟩)
      rw [h2 _ hm, habs _ hm]

/-- 題名: 証明目標が対象にするどの場合のどの入力も、全件更新を求める場合を含めて、反例のデータとして書ける

**Every case and every input a goal speaks about can be stated by data**: which tables with a state are there, with what content, and
which nodes are fully refreshed. The model of the data is the model of that case. A full refresh asked for where the project permits none
is not written, because the run is then the ordinary one.

変数:
* `P` — パイプラインの形式モデル。例: 増分更新の `mart.sales` のモデル
* `all` — プロジェクトの契約の定数。例: 契約なし
* `p` — 場合。例: `mart.sales` が在り、全件更新が求められている
* `as` — 前提の並び。例: 「既にある注文 ID は重複しない」
* `db` — 証明目標が対象にする入力。例: `raw.orders` に 3 行あるデータベース
* `inputs` — 反例のデータに書く、テーブルごとの内容
* `refresh` — 反例のデータに書く、全件更新を求めるノード
* `cx` — その内容を持つ、どの反例のデータでもよい -/
theorem Program.case_data [RunMoment] {p : Case} {db : Database} (ht : P.WellTyped all) (hadm : Admissible (P.at p) as db)
    (habs : ∀ n ∈ (P.at p).absent, db n = none) (hnam : NamedBy (P.amongAt p) db) (hdecl : ∀ a ∈ as, ∀ n ∈ a.tables, n ∈ (P.inputs ++ P.states).map (·.table)) :
    ∃ (inputs : List (String × Table)) (refresh : List String), ∀ cx : Counterexample, cx.inputs = inputs → cx.refresh = refresh →
      cx.RefreshOk P ∧ cx.model P = P.at p ∧ Admissible (cx.model P) as cx.db ∧ (∀ n ∈ (cx.model P).absent, cx.db n = none) ∧ NamedBy (cx.model P).among cx.db ∧
      ∀ t ∈ P.inputs ++ P.states, cx.db t.table = db t.table := by
  obtain ⟨inputs, hin⟩ := Program.admissible_data ht hadm habs hnam hdecl
  refine ⟨inputs, (P.nodes.states.filter fun x => (p x.1).refresh && x.2.refresh.isSome).map (·.1), fun cx e1 e2 => ?_⟩
  obtain ⟨ha, hb, hd, hc, -⟩ := hin cx e1
  -- the tables that are there are those of the case
  have hp : ∀ t ∈ P.states, (cx.db t.table).isSome = (p t.table).present := fun t hm => by
    cases hq : (p t.table).present with
    | true =>
      obtain ⟨rows, e, -⟩ := inputsConform_iff.1 ha.1 t (List.mem_append_right _ (List.mem_filter.2 ⟨hm, hq⟩))
      simp [e]
    | false => simp [hb t.table (List.mem_map_of_mem (List.mem_filter.2 ⟨hm, by simp [hq]⟩))]
  have hs : ∀ n u, (n, Stage.update u) ∈ P.nodes → (cx.db n).isSome = (p n).present := fun n u hm => by
    have h1 : (n, u.cols) ∈ P.nodes.states.map fun x => (x.1, x.2.cols) := List.mem_map.2 ⟨(n, u), Stages.mem_states.2 hm, rfl⟩
    rw [← ht.states] at h1
    obtain ⟨t, h2, h3⟩ := List.mem_map.1 h1
    have h4 : t.table = n := congrArg Prod.fst h3
    rw [← h4]; exact hp t h2
  -- so every node with a state runs the same statements
  have hr : ∀ n u, (n, Stage.update u) ∈ P.nodes → u.segment (cx.case n) = u.segment (p n) := fun n u hm => by
    have h3 := hs n u hm
    show u.segment ⟨(cx.db n).isSome, cx.refresh.contains n⟩ = u.segment ⟨(p n).present, (p n).refresh⟩
    cases hu : u.refresh with
    | none => rw [h3]; simp [Update.segment, hu]
    | some s =>
      have h4 : cx.refresh.contains n = (p n).refresh := by
        rw [e2, Bool.eq_iff_iff]
        simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, Bool.and_eq_true]
        constructor
        · rintro ⟨x, ⟨-, hx, -⟩, rfl⟩; exact hx
        · exact fun hx => ⟨(n, u), ⟨Stages.mem_states.2 hm, hx, by simp [hu]⟩, rfl⟩
      rw [h3, h4]
  have he : cx.model P = P.at p := by
    have h5 : (P.states.filter fun t => (cx.case t.table).present) = P.states.filter fun t => (p t.table).present :=
      List.filter_congr fun t hm => hp t hm
    have h6 : (P.states.filter fun t => !(cx.case t.table).present) = P.states.filter fun t => !(p t.table).present :=
      List.filter_congr fun t hm => congrArg (! ·) (hp t hm)
    have h7 : P.nodes.closure cx.case = P.nodes.closure p := by
      simp only [Stages.closure, List.flatMap_def]
      refine congrArg List.flatten (List.map_congr_left ?_)
      rintro ⟨n, x⟩ hx
      cases x with
      | update u => exact congrArg Segment.closure (hr n u hx)
      | result | view | script | cached => rfl
    show P.at cx.case = P.at p
    unfold Program.at Program.amongAt
    rw [h5, h6, h7]
  have hk : cx.RefreshOk P := by
    intro n hn
    rw [e2] at hn
    obtain ⟨⟨m, u⟩, hx, rfl⟩ := List.mem_map.1 hn
    obtain ⟨hx, hy⟩ := List.mem_filter.1 hx
    have hy : ((p m).refresh && u.refresh.isSome) = true := hy
    rw [Bool.and_eq_true] at hy
    show ((P.nodes.states.lookup m).any fun u => u.refresh.isSome) = true
    rw [Stages.lookup_of_mem ht.nodes.names (Stages.mem_states.1 hx)]
    exact hy.2
  exact ⟨hk, he, by rw [he]; exact ha, by rw [he]; exact hb, by rw [he]; exact hd, hc⟩

theorem Model.program_postRefutes (h : m.Alone) (hr : cx.refresh = []) (hp : Verify.postRefutes m all rd as cx) :
    m.program.postRefutes all rd as cx :=
  ⟨by simp [Counterexample.RefreshOk, hr], by rw [Counterexample.model, Model.program_at h]; exact hp⟩

theorem Model.program_runRefutes (h : m.Alone) (hr : cx.refresh = []) (hp : Verify.runRefutes m all as cx) :
    m.program.runRefutes all as cx :=
  ⟨by simp [Counterexample.RefreshOk, hr], by rw [Counterexample.model, Model.program_at h]; exact hp⟩

end

/-! ## The certified refutations -/

section
variable (all : List GoogleSql.Core.Contract)

/-- 意味: モデルの木 `T` とデータの木 `C` で述べた、事後条件への反例。 -/
def certPostRefutes (T : Tree) (rd : ReqDef) (as : List AssumptionDef) (C : Tree) : Prop :=
  ∀ P : Program, P.toTree = T → ∀ cx : Counterexample, cx.toTree = C → P.postRefutes all rd as cx

/-- 意味: モデルの木 `T` とデータの木 `C` で述べた、正常実行への反例。 -/
def certRunRefutes (T : Tree) (as : List AssumptionDef) (C : Tree) : Prop :=
  ∀ P : Program, P.toTree = T → ∀ cx : Counterexample, cx.toTree = C → P.runRefutes all as cx

theorem certPostRefutes_intro (P : Program) (T : Tree) (rd : ReqDef) (as : List AssumptionDef)
    (CX : Counterexample) (C : Tree) (h : P.toTree = T) (hc : CX.toTree = C)
    (hp : P.postRefutes all rd as CX) : certPostRefutes all T rd as C := by
  refine Program.of_tree h fun cx hcx => ?_
  rw [Counterexample.toTree_injective (hcx.trans hc.symm)]
  exact hp

theorem certRunRefutes_intro (P : Program) (T : Tree) (as : List AssumptionDef)
    (CX : Counterexample) (C : Tree) (h : P.toTree = T) (hc : CX.toTree = C)
    (hp : P.runRefutes all as CX) : certRunRefutes all T as C := by
  refine Program.of_tree h fun cx hcx => ?_
  rw [Counterexample.toTree_injective (hcx.trans hc.symm)]
  exact hp

/-- 題名: モデルの木とデータの木で述べた事後条件への反例は、そのモデルとそのデータについての反例と同じである

**The certified refutation for the trees of a program and of data is the refutation for
that program and that data.**

変数:
* `all` — プロジェクトの契約の定数。例: 契約なし
* `P` — 形式モデル。例: 今回の実行のモデル
* `rd` — 要件の文。例: 「金額はすべて正」
* `as` — 前提の並び。例: 前提なし
* `cx` — 反例のデータ。例: 検査のプログラムが読み取った値 -/
theorem certPostRefutes_iff (P : Program) (rd : ReqDef) (as : List AssumptionDef)
    (cx : Counterexample) : certPostRefutes all P.toTree rd as cx.toTree ↔ P.postRefutes all rd as cx :=
  ⟨fun h => h P rfl cx rfl, certPostRefutes_intro all P _ rd as cx _ rfl rfl⟩

/-- 題名: モデルの木とデータの木で述べた正常実行への反例は、そのモデルとそのデータについての反例と同じである -/
theorem certRunRefutes_iff (P : Program) (as : List AssumptionDef) (cx : Counterexample) :
    certRunRefutes all P.toTree as cx.toTree ↔ P.runRefutes all as cx :=
  ⟨fun h => h P rfl cx rfl, certRunRefutes_intro all P _ as cx _ rfl rfl⟩

end

end Flowtract.Verify

import Flowtract.Whole.OneSql

/-!
# Flowtract.Whole.Lawful — what is trusted about the surroundings of a run

`Whole/Run.lean` says how a record of a run comes about in surroundings of any kind (`Site`). Here is **the whole of what is believed about them**, one structure with one reason per field (`Lawful`), and what a run brings with it that the
premises of a verification speak about (`Nature`): the clock, the answers of external processing, the values of functions without a fixed value, the contents of the inputs with all their columns, and the departures from an ordinary run.

What the outside world *may* do and a printed sentence excludes is no field here. It is a `Departure`: the record of a run in which one happened may be any record (`Happens`), and only the sentence that excludes it, supposed as a premise
(`Whole/Means.lean`), makes the record one of `IsRun`. So a premise that is not printed cannot be used in silence.

The meaning of the functions is the one of the reference semantics of the resolved tree (`GoogleSql.Tree.meaning`), with the contracts of the project. `Translate.treeDecls` is named only for the lists of external functions and models that
the contracts give; no table, node or plan of the translation is named.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Clock Fns Err Table Callee Args)
open GoogleSql.Tree (Meaning)
open Translate (ContractDecl FullTables FullRow)

/-- **What an ordinary run does not do.** Each constructor is one thing a printed sentence rules out (`Departure.sentences`).

意味: ふつうの実行から外れること。どれも、起きれば、実行の記録は何であってもよい。

* `others` — 依存閉包の外のものが、閉包のテーブルか、閉包の SQL の使う関数などを、書くか変えること
* `artifact` — 実行されるものが、渡された成果物の述べるものと違うこと
* `statements` — ツールが、宣言された設定から決まる文と、違う文を送ること
* `resent` — 途中で止まったジョブが、送り直されること
* `scratch` — ツールが列を比べるために一時的に作る空のテーブルを、ほかの何かが使うこと
* `partly` — 閉包の一部だけが実行されるか、依存の順でない順に実行されること
* `failure` — 形式モデルに無い理由（権限、割り当て、基盤の障害、既に在るものの種類や設定など）で、文が失敗すること
* `invalid` — BigQuery が、閉包の SQL を、構文か意味の誤りとして受け付けないこと
* `aged` — 閉包のテーブルかその行が、宣言された期限による消え方のほかに、古さによって消えること
* `hidden` — 行を次の実行に持ち越すテーブルの行か値が、実行するアカウントから隠されていること
* `told` — 報告に載る前提の文 `text` の述べることが、成り立たないこと。文を決まった種類に分けていない前提は、どれもこれで表す -/
inductive Departure where
  | others | artifact | statements | resent | scratch | partly | failure | invalid | aged | hidden
  | told (text : String)
  deriving DecidableEq, Repr

/-- **What a run brings with it.** `U` stands for the values of columns whose type has no value in the model.

意味: 1 回の実行の中身のうち、前提が述べるもの。時刻は、実行の全体で 1 つの並びの番号で表す（`Site`）。

* `time` — その番号の時刻の、時計
* `fns` — 値を定めきっていない関数の値のうち、引数と既定のタイムゾーンだけで決まるもの
* `own` — そのほかの、値を定めきっていない関数の値。ノードと、文の時刻ごと
* `ext` — 外部の処理の答え。ノードと、文の時刻と、呼び出しの場所ごと
* `readerOwn`、`readerExt` — 実行の後に対象を読む者についての、同じもの
* `full` — どのノードも作らないテーブルの、時刻ごとの内容。宣言されたすべての列を持つ。「なし」は、無いか、その時刻の内容が 1 つに決まらないこと
* `departs` — その実行で起きた、ふつうの実行から外れること -/
structure Nature (U : Type) where
  time : Nat → Clock
  fns : Fns
  own : String → Nat → Fns
  ext : String → Nat → GoogleSql.Core.Site → Callee → Args → Except Err Table
  readerOwn : Nat → Fns
  readerExt : Nat → GoogleSql.Core.Site → Callee → Args → Except Err Table
  full : Nat → FullTables U
  departs : Departure → Prop

/-- 意味: 2 つの、関数の意味が、どの引数にも同じ結果を許すこと。 -/
def Alike (M M' : Meaning) : Prop := M.Wider M' ∧ M'.Wider M

/-- 意味: 契約 `cs` の下での、時計 `t` と、関数の値 `f` と、外部の処理の答え `e` による、関数の意味。`k` は、文のノードの名前。 -/
def functions (cs : List ContractDecl) (t : Clock) (f : Fns) (e : GoogleSql.Core.Site → Callee → Args → Except Err Table) (k : String) : Meaning :=
  GoogleSql.Tree.meaning (Translate.treeDecls [] cs) ⟨⟨t, f⟩, e⟩ k

/-- **Everything that is trusted about the surroundings of a run.** Each field has its reason. Nothing here says that a run succeeds, that a row has a property, or that a number is small.

意味: 実行の周り `s` が、`x` のとおりであること。`cs` は、プロジェクトの契約、`ns` は、ツールが実行するノード、`look` は、ツールが実行の前に見たもの。

信頼の理由:

* `forward` — 時計は、後戻りしない。番号は、時刻の順に付けたものである（BigQuery は、文の始まりの時刻を UTC で返す）
* `means` — 文の中の関数の意味は、公式の文書から書いた、解析木の意味論（`GoogleSql.Tree.meaning`）のとおりである。トランザクションの中では、現在の時刻は、その始まりの時刻である。既定のタイムゾーンは、この意味論では UTC である。実行する環境でも UTC であることは、信頼ではなく、報告に載る前提が述べる（`Departure.told`）
* `reads` — 実行の後に対象を読む者の文でも、同じである
* `content` — ある時刻に、テーブルの内容が 1 つに決まっているなら、文は、その行をそのまま見る。順序は決まっていない。見えるのは、実行するアカウントに見える行である
* `work` — 再帰の途中の結果を指すために意味論が使う名前 `$recursive` のテーブルは、無い。BigQuery のテーブルの名前は、データセットの名前を含む
* `fades` — 期限によって行が消えてよいのは、行かテーブルが期限で消えると宣言したノードのテーブルだけである。宣言に無い消え方は、`aged` が起きた実行とする
* `placed` — 書き方の約束であり、信頼ではない。`start` は、ノードの名前のテーブルとビューのことだけを述べる。それ以外の名前のものは、周りの内容（`Site.outer`）と、関数の意味に入っている
* `looked` — ツールが実行の前に見たものは、そのとき在ったものである。ノードの名前に、テーブルでもビューでもないものが在れば、`failure` が起きた実行とする -/
structure Lawful {U : Type} (cs : List ContractDecl) (look : Look) (ns : List Node) (s : Site) (x : Nature U) : Prop where
  forward : ∀ i j, i ≤ j → (x.time i).now ≤ (x.time j).now
  means : ∀ k t i, Alike ((s.world k).meaning t i none) (functions cs (x.time t) (x.fns.mix (x.own k i)) (x.ext k i) k)
  reads : ∀ u, Alike (s.reader u) (functions cs (x.time u) (x.fns.mix (x.readerOwn u)) (x.readerExt u) "")
  content : ∀ u n rows, x.full u n = some rows → ∀ r, s.outer u n r ↔ r = .ok (rows.map FullRow.stored)
  work : ∀ u r, ¬ s.outer u GoogleSql.Core.workName r
  fades : ∀ u n r, s.gone u n r → ∃ m ∈ ns, m.name = n ∧ m.fades = true
  placed : ∀ k, s.start k ≠ none ↔ ∃ n ∈ ns, k = .table n.name
  looked : ¬ x.departs .failure → look.Fits s.start ns

/-- 意味: ノードの送る文が、消す文のほかには、自分のテーブルを作り直す文 1 つだけであること。前の行は、何も残らない。 -/
def Node.Rebuilds (look : Look) (n : Node) : Prop :=
  ∃ js q, n.sends look = some js ∧ js.flatten.filter (fun | .drop .. => false | _ => true) = [.code (.tables [.create n.name .replace false q])]

/-- **Which departures have a say in a run of these nodes.** A premise that is printed only for some nodes excludes a departure that can matter only for them.

意味: 起きた `d` が、ノード `ns` の実行に関わること。`said` は、報告に載る前提の文。

* `resent`、`scratch` — 消す文のほかに文を 1 つしか送らないノードだけなら、ジョブが送り直されても同じであり、列を比べるための空のテーブルも作られない
* `hidden` — 自分のテーブルを作り直すノードだけなら、持ち越す行が無い
* `told` — 報告に載る文のものだけを数える。ある文が当たるのに報告に載らないことが無いかどうかは、この定義では分からない。例: 既定のタイムゾーンに依る文があるのに、タイムゾーンの前提が載らないこと。それは、前提を挙げる処理についての定理が示すことである -/
def Departure.Concerns (d : Departure) (look : Look) (ns : List Node) (said : List String) : Prop :=
  match d with
  | .resent | .scratch => ∃ n ∈ ns, ∀ js, n.sends look = some js → ¬ Once js
  | .hidden => ∃ n ∈ ns, ¬ n.Rebuilds look
  | .told text => text ∈ said
  | _ => True

/-- **What a run may be.** The nodes run as `IsRun` says, unless something happened that a printed sentence rules out: then nothing is known of the record.

意味: `r` が、起こりうる実行の記録であること。 -/
def Happens {U : Type} (s : Site) (look : Look) (ns : List Node) (said : List String) (x : Nature U) (r : Record) : Prop :=
  IsRun s look ns r ∨ ∃ d, x.departs d ∧ d.Concerns look ns said

end Flowtract.Whole

import Flowtract.Words.Trees
import Flowtract.Words.Conversion
import Flowtract.Words.Core
import Flowtract.Words.Verify
import Flowtract.GoogleSql.Tree.Script

/-!
# Words for statements that are run on some paths only

The definitions by which a statement in a branch of IF or CASE gets its condition (`Core.Gate`, `Tree.Command.gated`). Each entry was written after reading its
definition.
-/

open Flowtract Flowtract.GoogleSql
namespace Flowtract.Words

open Core in
reading_noun gdGate : "文を実行する条件" note "条件の変数を持つテーブルと、文の直前の、書くテーブルの内容の名前。変数が TRUE のときだけ文を実行し、ほかでは直前の内容が残る。" := Gate
reading_phrase gdGateMk (f : String) (b : Option String) : "変数のテーブル{f}の値が TRUE のときだけ実行し、ほかでは直前の内容{b}を残すという条件" := Core.Gate.mk f b
reading_phrase gdGateFlag (g : Core.Gate) : "{g}の変数のテーブルの名前" := g.flag
reading_phrase gdGateBefore (g : Core.Gate) : "{g}の、文の直前の内容の名前（無ければ値なし）" := g.before
reading_phrase gdScopeBranch (s : Tree.Scope) (n : String) (cs : List Tree.Command) :
    "行を変える文{cs}を、変数{n}が TRUE のときだけ実行するものにしたもの（{s}に変数が無いか、行を変える文でなければ断る理由）" := Tree.Scope.branch s n cs
reading_phrase gdMade (c : Tree.Command) : "{c}は、結果を誰も読まない問い合わせである" note "条件が付いていてもよい。" := Tree.Command.Made c
reading_phrase gdOriginalMade (w : Tree.Original) : "{w}が、結果を誰も読まない問い合わせかどうか" := Tree.Original.made w
reading_phrase gdItemExposed (e : Tree.Env) (i : Tree.Script.Item) (os : List Tree.Original) (ds : List (String × Tree.FunDef)) :
    "{e}のもとで、{i}は一部の道でだけ実行する文で、変数を残したまま読んだ{os}か、呼ぶ関数の定義{ds}に、実行しない道でも失敗しうる部分があるかどうか"
  note "そのような部分は、サブクエリと、契約が答える関数の呼び出し。" := Tree.Script.Item.exposed e i os ds
reading_phrase gdOriginalWhole (out : String → Tree.Sig → Bool) (w : Tree.Original) :
    "{w}が、テーブルを読まず、IF に守られない部分の無い式だけを計算するかどうか（契約が答える呼び出しの見分け方：{out}）" := Tree.Original.whole out w
reading_phrase gdExprWhole (out : String → Tree.Sig → Bool) (e : Tree.Expr) :
    "{e}に、サブクエリも、契約が答える関数の呼び出しも無いかどうか（契約が答える呼び出しの見分け方：{out}）" := Tree.Expr.whole out e
reading_phrase gdOriginalValues (w : Tree.Original) : "{w}が、テーブルを読まずに計算する式の並び（ほかの文なら値なし）" := Tree.Original.values? w
reading_phrase gdChosen (M : Tree.Meaning) (V : Tree.Values) (e : Tree.Expr) :
    "関数の意味{M}と変数の値{V}のもとで、{e}の中の、変数を条件とするどの IF も、許される結果が、選ばれる側だけを計算した結果とちょうど同じである" := Tree.Expr.Chosen M V e
reading_phrase gdCutFlag (c : Tree.Cut) : "{c}から作る文を実行するかどうかを決める変数の名前（行を変える文でないか、いつも実行するなら値なし）" := Tree.Cut.flag? c
reading_phrase gdItemGate (i : Tree.Script.Item) : "{i}を実行するかどうかを決める変数の名前（無ければ値なし）" := Tree.Script.Item.gate i
reading_phrase gdChanging : "行だけを変える文の、構文木での種類の一覧" := Tree.changingStatements

reading_phrase gdGateIdle (g : Core.Gate) (ts : List Core.SqlType) : "{g}が成り立たないときに、列の型{ts}の文の代わりに計算するもの"
  note "文の直前の内容。無ければ、行の無い結果。" := Core.Gate.idle g ts
reading_phrase gdGateOpen (g : Core.Gate) (db : Core.Database) : "{db}で{g}が成り立つかどうか" note "変数のテーブルが、TRUE の値 1 つだけの 1 行であるとき、そのときに限る。" := Core.Gate.open g db
reading_phrase gdPick (d : Core.Delivery) (db : Core.Database) (q : Core.Rel) : "{db}で、{d}の条件に応じて実際に計算する問い合わせ（書かれた問い合わせは{q}）"
  note "条件が無いか成り立てば、書かれた問い合わせ。成り立たなければ、書かれた問い合わせのどの部分も計算せず、文の直前の内容を渡す。" := Core.Delivery.pick d db q
reading_phrase gdDeliveryReads (d : Core.Delivery) : "{d}の条件のために読むテーブル" note "条件が成り立つかどうかによらない。" := Core.Delivery.reads d
reading_phrase gdDeliveryReadsBy (d : Core.Delivery) (f : Core.Rel → List String) (q : Core.Rel) : "{q}の読む名前（{f}による）と、{d}の条件のために読むテーブル" note "条件が成り立つかどうかによらない。" := Core.Delivery.readsBy d f q
reading_phrase gdUpdateEvery (u : Core.Update) : "{u}の、どの場合の文も並べたもの" := u.every
reading_phrase gdEveryCase (c u : List Tree.Node) (r : Option (List Tree.Node)) :
    "作成の文{c}、更新の文{u}、全件更新の文{r}を並べたもの" note "全件更新が無ければ、作成と更新だけ。" := Tree.everyCase c u r
reading_phrase gdDeliveryTyped (D : Core.Decls) (d : Core.Delivery) : "{D}のもとで、{d}の条件に型が付くかどうか" := Core.Delivery.typed D d
reading_phrase gdDeliveryBare (d : Core.Delivery) (E : String → Bool) : "{d}の文を実行しないとき、残る行が無いかどうか（行の無いテーブルは{E}による）" := Core.Delivery.bare d E
reading_phrase gdMadeGate (m : Core.Made) : "{m}を作る文を実行する条件（無ければ値なし）" := m.gate
reading_phrase gdMadeDelivery (m : Core.Made) : "{m}の、結果の行の渡し方" := m.delivery
reading_phrase gdMadeReads (m : Core.Made) : "{m}を作る文と、その条件が読むテーブル" := m.reads
reading_phrase gdNodeGate (x : Tree.Node) : "{x}の文を実行する条件（無ければ値なし）" := x.gate
reading_phrase gdCommandGated (f : String) (c : Tree.Command) : "変数{f}が TRUE のときだけ実行する文{c}" := Tree.Command.gated f c
reading_phrase gdOpened (l : List Tree.Stored) : "{l}は、値が TRUE の、ちょうど 1 行である" := Tree.Opened l
reading_phrase gdKeeps (s : Tree.Stmt) (b : String) : "{s}を実行しない代わりに、テーブル{b}の行を変えずに渡す文" := Tree.Stmt.keeps s b
reading_phrase gdRan (T : Tree.Tables) (M : Tree.Meaning) (its : List (String × Tree.Item)) (g : Option Core.Gate) (s : Tree.Stmt)
    (r : Except Core.Err (List (List Core.Value))) : "前のノード{its}と入力{T}の上で、条件{g}の付いた文{s}が、評価{M}のもとで、結果{r}になりうる"
  note "条件の変数の計算が失敗していれば、文も失敗する。" := Tree.Ran T M its g s r
reading_phrase gdNodeGated (D : Tree.Decls) (C : Core.Decls) (vs : Core.Views) (x : Tree.Node) (ts : List Core.SqlType) :
    "{x}の条件が読むものが、列の型{ts}に合ってそろっているかどうか（解析木の宣言は{D}、形式モデルの宣言は{C}、ビューは{vs}）" := Tree.Node.gated D C vs x ts
reading_phrase gdNodeOnly (p : String → Bool) (x : Tree.Node) : "{x}が、{p}を満たす名前のテーブルだけを読むかどうか" note "条件の変数のテーブルと、文の直前の内容も、読むものに数える。" := Tree.Node.only p x
reading_phrase gdChanges (c : Tree.Command) : "{c}が行を変えるテーブルの、文の直前の内容の名前（行を変えない文なら値なし）" := Tree.Command.changes c

open Core Verify in
reading_phrase gdNamesHappen (m : Model) (cx : Counterexample) (E : RunWorld) (st : Nat → Step) :
    "{cx}での、複数の文が読む入力のテーブル名だけの名前は、世界{E}と選択{st}による{m}の実行で起こる読み取りの内容である"
  note "実行しない分岐の文の読み取りは、起こる読み取りではない。その入力を読む文が 1 つも実行されなければ、何も求めない。" := cx.NamesHappen m E st
open Core in
reading_phrase gdCarried (E : RunWorld) (t : String) (vs : Views) (ms : ViewBases) (c : Closure) (st : Nat → Step) (db : Database) :
    "{c}（対象{t}、ビュー{vs}、もとのテーブル{ms}）を、{E}、選択{st}で、{db}から実行するときに文が読むテーブルの名前の並び" := Closure.carried E t vs ms c st db

reading_names Flowtract.Verify.refutes_names : "all" => "契約の一覧", "as" => "前提の定義一覧", "st" => "各ノードの選択"
reading_names Flowtract.Verify.confirmed_names : "i" => "検証の入力", "L" => "プロジェクト", "en" => "証拠", "sp" => "命題", "cx" => "反例", "ds" => "前提の定義一覧", "E" => "実行の世界", "st" => "各ノードの選択"

end Flowtract.Words

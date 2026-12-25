import Flowtract.Words.Trees
import Flowtract.Words.Conversion
import Flowtract.Words.Core
import Flowtract.Words.Verify
import Flowtract.GoogleSql.Tree.Script

/-!
# Words for statements that are run on some paths only

The definitions by which a statement in a branch of IF or CASE gets its condition (`Tree.Dml.under`). Each entry was written after reading its
definition.
-/

open Flowtract Flowtract.GoogleSql
namespace Flowtract.Words

reading_noun gdFlag : "文を実行するかどうかを決める変数" note "変数のテーブルの名前と、その列。" := Tree.Flag
reading_phrase gdFlagAt (f : Tree.Flag) (b : Tree.ColId) : "{f}の列に、番号{b}を付けたもの" := Tree.Flag.at f b
reading_phrase gdFlagRead (f : Tree.Flag) (b : Tree.ColId) : "{f}の値を読む式（使う列の番号：{b}）" := Tree.Flag.read f b
reading_phrase gdScanUnder (s : Tree.Scan) (b : Tree.ColId) (f : Tree.Flag) : "{f}が TRUE のときだけ{s}の行を渡し、その値を番号{b}の列に付ける走査" := Tree.Scan.under s b f
reading_phrase gdExprUnder (g e : Tree.Expr) : "{g}が TRUE のときだけ{e}を計算し、ほかでは NULL になる式" note "列と定数は、そのまま。" := Tree.Expr.under g e
reading_phrase gdExprUnderFn (g : Tree.Expr) : "式を、{g}が TRUE のときだけ計算するものにする処理" := Tree.Expr.under g
reading_phrase gdClauseUnder (g r : Tree.Expr) (c : Tree.Clause) : "{g}が TRUE のときだけ当てはまるようにした{c}（ソースの行を持たない句では、{r}が TRUE のとき）" := Tree.Clause.under g r c
reading_phrase gdClauseUnderFn (g r : Tree.Expr) : "句を、{g}が TRUE のときだけ当てはまるものにする処理（ソースの行を持たない句では、{r}が TRUE のとき）" := Tree.Clause.under g r
reading_phrase gdMergeUnder (t : Tree.Target) (f : Tree.Flag) (s : Tree.Scan) (on : Tree.Expr) (cs : List Tree.Clause) :
    "{f}が TRUE のときだけ、{t}に{s}を条件{on}と句{cs}で併合する MERGE" := Tree.mergeUnder t f s on cs
reading_phrase gdUpdateClause (t : Tree.Target) (sets : List (Option Tree.Expr)) : "{t}の行に新しい値{sets}を書く、MERGE の句" note "新しい値の無い列は、元の値のまま。" := Tree.updateClause t sets
reading_phrase gdDmlUnder (t : Tree.Target) (f : Tree.Flag) (d : Tree.Dml) : "{f}が TRUE のときだけ{t}の行を変えるようにした{d}" := Tree.Dml.under t f d
reading_phrase gdScopeBranch (s : Tree.Scope) (n : String) (cs : List Tree.Command) :
    "行を変える文{cs}に、変数{n}が TRUE のときだけ実行するという条件を添えたもの（{s}に変数が無いか、行を変える文でなければ断る理由）" := Tree.Scope.branch s n cs
reading_phrase gdDmlJoined (t : Tree.Target) (d : Tree.Dml) : "{d}が{t}の UPDATE なら、1 行だけのソースとの MERGE に直したもの（ほかの文は、そのまま）" := Tree.Dml.joined t d
reading_phrase gdOriginalGated (w : Tree.Original) : "{w}が一部の道でだけ行を変える文なら、条件を付ける用意をしたもの（行が来ないときの結果が分からない問い合わせがあれば、断る理由）" := Tree.Original.gated w
reading_phrase gdOriginalBranch (f : Tree.Flag) (t : Tree.Target) (d : Tree.Dml) : "{f}が TRUE のときだけ{t}の行を変える{d}" := Tree.Original.branch f t d
reading_phrase gdFlagOnly (f : Tree.Flag) (b : Tree.ColId) (s : Tree.Scan) : "{f}が TRUE のときだけ{s}の行をそのまま渡す走査（使う列の番号：{b}）" := Tree.Flag.only f b s
reading_phrase gdScanAlone (s : Tree.Scan) : "{s}が、入力に行が無くても行を作る走査かどうか" note "FROM の無い SELECT と、GROUP BY の無い集約。" := Tree.Scan.alone s
reading_phrase gdFlagShut (f : Tree.Flag) (b : Tree.ColId) : "行の生まれるすべての所で、{f}が TRUE のときだけ行を渡すようにする置き換え方（使う列の番号：{b}）" := Tree.Flag.shut f b
reading_phrase gdDmlGated (t : Tree.Target) (f : Tree.Flag) (d : Tree.Dml) : "{t}の行を変える{d}に、{f}が TRUE のときだけという条件を、行の生まれる所と文の両方に付けたもの" := Tree.Dml.gated t f d
reading_phrase gdCountable (c : Option Tree.Expr) : "LIMIT か OFFSET の数{c}が、無いか、0 以上の定数であるかどうか" := Tree.countable c
reading_phrase gdAggStarts (q : Tree.Fn → Tree.Ty → Bool) (a : Tree.Agg) : "集計{a}が、行の無いときにも値を持つと分かるかどうか（行の無いときに値を持つ関数と型：{q}）" := Tree.Agg.starts q a
reading_phrase gdScanShuts (p : Tree.Head → String → String → List Nat → Bool) (q : Tree.Fn → Tree.Ty → Bool) (ns : List String) (s : Tree.Scan) :
    "行の生まれる所のどこからも行が来なければ、{s}がエラーにならずに 0 行になると分かるかどうか（読めるテーブルの走査：{p}、行の無いときに値を持つ関数と型：{q}、見えている WITH の名前：{ns}）"
  := Tree.Scan.shuts p q ns s
reading_phrase gdSidesShut (p : Tree.Head → String → String → List Nat → Bool) (q : Tree.Fn → Tree.Ty → Bool) (ns : List String) (ss : List (Tree.Scan × List Tree.Col)) :
    "行の生まれる所のどこからも行が来なければ、集合演算の入力{ss}がどれも 0 行になると分かるかどうか（読めるテーブルの走査：{p}、行の無いときに値を持つ関数と型：{q}、見えている WITH の名前：{ns}）"
  := Tree.Scan.sidesShut p q ns ss
reading_phrase gdEntriesShut (p : Tree.Head → String → String → List Nat → Bool) (q : Tree.Fn → Tree.Ty → Bool) (ns : List String) (es : List (String × Tree.Scan)) :
    "行の生まれる所のどこからも行が来なければ、WITH の問い合わせ{es}がどれも 0 行になると分かるかどうか（読めるテーブルの走査：{p}、行の無いときに値を持つ関数と型：{q}、前から見えている名前：{ns}）"
  := Tree.Scan.entriesShut p q ns es
reading_phrase gdDmlShuts (p : Tree.Head → String → String → List Nat → Bool) (q : Tree.Fn → Tree.Ty → Bool) (d : Tree.Dml) :
    "行の生まれる所のどこからも行が来なければ、{d}のソースがエラーにならずに 0 行になると分かるかどうか（読めるテーブルの走査：{p}、行の無いときに値を持つ関数と型：{q}）" := Tree.Dml.shuts p q d
reading_phrase gdRowless (M : Tree.Meaning) (x : Tree.Ctx) (ns : List String) : "名前{ns}のどれも、{x}で見える WITH の問い合わせで、0 行の結果が許される（{M}のもとで）" := Tree.Rowless M x ns
reading_phrase gdClosed (M : Tree.Meaning) (T : Tree.Tables) (f : Tree.Flag) (v : Core.Value) (p : Tree.Head → String → String → List Nat → Bool) (q : Tree.Fn → Tree.Ty → Bool) :
    "{T}で{f}の値{v}が TRUE でなく、{p}の走査のどれもがテーブルを読め、{q}の集約関数のどれもが、行の無いときに値を持つ（{M}のもとで）" := Tree.Flag.Closed M T f v p q
reading_phrase gdDmlNothing : "行を 1 つも変えない文" := Tree.Dml.nothing
reading_phrase gdDmlFits (t : Tree.Target) (d : Tree.Dml) : "{t}の行を変える{d}が UPDATE でなく、その式が、文の列だけを読むかどうか" := Tree.Dml.fits t d
reading_phrase gdDmlOpens (t : Tree.Target) (f : Tree.Flag) (d : Tree.Dml) :
    "{t}の行を変える{d}に{f}の条件を付けても、付ける前に許される結果がすべて許されると、文の形から分かるかどうか" := Tree.Dml.opens t f d
reading_phrase gdStartsAgg (f : Tree.Fn) (t : Tree.Ty) : "結果の型が{t}の{f}が、意味を定めた集約関数で、行の無いときにエラーでない値を持つと、計算で確かめられるかどうか" := Tree.startsAgg f t
reading_phrase gdAggFnStarts (a : Core.AggFn) : "{a}が、外部の処理でなく、行の無いときにエラーでない値を持つと、計算で確かめられるかどうか" := Core.AggFn.starts a
reading_phrase gdNoWorld : "外部の処理の答えを持たない世界" := Tree.noWorld
reading_phrase gdMade (c : Tree.Command) : "{c}は、書き直しが加えた問い合わせか、分岐の条件を付けた文である" := Tree.Command.Made c
reading_phrase gdDeclared (D : Tree.Decls) (f : Tree.Flag) : "{f}は分岐の変数で、そのテーブルは、{D}で、BOOL の列 1 つのテーブルである" := Tree.Flag.Declared D f
reading_phrase gdKnown (n : String) (r : Core.Rel) : "{r}は、変数のテーブル{n}の値が TRUE のときだけ行を通す所だと分かる" := Tree.Known n r
reading_phrase gdUnprotectedOutside (m : Proto.Msg) : "解析器の答え{m}の走査の外に、問い合わせを含む式か、組み込みでない関数の呼び出しがあるかどうか" := Tree.unprotectedOutside m
reading_phrase gdItemExposed (i : Tree.Script.Item) (m : Proto.Msg) : "{i}は一部の道でだけ実行する文で、解析器の答え{m}に、実行しない道でも計算されうる式があるかどうか" := Tree.Script.Item.exposed i m
reading_phrase gdCutFlag (c : Tree.Cut) : "{c}から作る文を実行するかどうかを決める変数の名前（文字列に条件を書き入れた文と、いつも実行する文では値なし）" := Tree.Cut.flag? c
reading_phrase gdItemGate (i : Tree.Script.Item) : "{i}を実行するかどうかを決める変数の名前（無ければ値なし）" := Tree.Script.Item.gate i
reading_phrase gdChanging : "行だけを変え、条件を後から付けられる文の、構文木での種類の一覧" := Tree.changingStatements

open Core Verify in
reading_phrase gdModelTaken (m : Model) (E : RunWorld) (st : Nat → Step) (db : Database) :
    "{m}から、世界{E}、選択{st}、入力{db}での実行で通らない分岐の文が読むソースを除いたもの" := m.taken E st db
open Core Verify in
reading_phrase gdTakenShows (m : Model) (cx : Counterexample) (E : RunWorld) (st : Nat → Step) :
    "世界{E}と選択{st}による{m}の実行は、通らない分岐の文が読むソースを計算しなくても、{cx}の示すことを示す"
  note "述べた原因の場所と、書かれた位置で評価しても同じだという主張も、その実行で成り立つこと。" := cx.TakenShows m E st
open Core in
reading_phrase gdClosureTaken (E : RunWorld) (c : Closure) (st : Nat → Step) (db : Database) :
    "{c}から、{E}、選択{st}、入力{db}での実行で通らない分岐の文が読むソースを除いたもの" note "スクリプトの IF や CASE の分岐の変数が TRUE でないとき、その分岐の文のソースを、空の表に置き換える。" := Closure.taken E c st db
open Core in
reading_phrase gdClosureTakenNodes (E : RunWorld) (vs : Views) (c : Closure) (st : Nat → Step) (db : Database) :
    "{c}を、{E}、ビュー{vs}、選択{st}で、{db}から順に実行するとき、通らない分岐の文が読むソースを除いたもの" := Closure.takenNodes E vs c st db
reading_phrase gdRelTaken (db : Core.Database) (q : Core.Rel) : "{q}から、{db}の変数によれば通らない分岐の文が読むソースを除いたもの" := Core.Rel.taken db q
reading_phrase gdClosureBranched (c : Core.Closure) : "{c}に、スクリプトの IF や CASE の分岐の文があるかどうか" := Core.Closure.branched c
reading_phrase gdRelBranched (q : Core.Rel) : "{q}に、分岐の変数が TRUE のときだけ行を通す所があるかどうか" := Core.Rel.branched q
reading_phrase gdBranchFlag (p : Core.Expr) (q : Core.Rel) : "条件{p}が、{q}の行を、分岐の変数が TRUE のときだけ通すなら、その変数のテーブルの名前（そうでなければ値なし）" := Core.branchFlag? p q
reading_phrase gdIsBranchFlag (n : String) : "{n}が、分岐の変数のテーブルの名前かどうか" := Core.isBranchFlag n
reading_phrase gdBranchClosed (db : Core.Database) (n : String) : "{db}で、変数のテーブル{n}の値が TRUE でないかどうか" := Core.branchClosed db n
reading_phrase gdBelow (node n : String) : "{node}の版での、テーブルか変数{n}の名前" := Tree.below node n
reading_phrase gdNameBytes (n : String) : "{n}のバイトの値の並び" := Core.nameBytes n
reading_phrase gdAfterBytes (p l : List Nat) : "{l}が{p}で始まるなら、その残り（始まらなければ値なし）" := Core.afterBytes? p l
reading_phrase gdAfterDigits (l : List Nat) : "{l}が数字のバイト 1 つ以上で始まるなら、数字が終わった後の残り（始まらなければ値なし）" := Core.afterDigits? l
reading_phrase gdFlagReadRel (q : Core.Rel) : "{q}が分岐の変数の値を読むだけなら、その変数のテーブルの名前（そうでなければ値なし）" := Core.flagRead? q

open Core Verify in
reading_phrase gdNamesHappen (m : Model) (cx : Counterexample) (E : RunWorld) (st : Nat → Step) :
    "{cx}での、複数の文が読む入力のテーブル名だけの名前は、世界{E}と選択{st}による{m}の実行で起こる読み取りの内容である"
  note "実行しない分岐の文の読み取りは、起こる読み取りではない。その入力を読む文が 1 つも実行されなければ、何も求めない。" := cx.NamesHappen m E st
open Core in
reading_phrase gdCarried (E : RunWorld) (t : String) (vs : Views) (ms : ViewBases) (c : Closure) (st : Nat → Step) (db : Database) :
    "{c}（対象{t}、ビュー{vs}、もとのテーブル{ms}）を、{E}、選択{st}で、{db}から実行するときに文が読むテーブルの名前と、その文を実行することが確かかどうかの並び" := Closure.carried E t vs ms c st db

reading_names Flowtract.Verify.refutes_names : "all" => "契約の一覧", "as" => "前提の定義一覧", "st" => "各ノードの選択"
reading_names Flowtract.Verify.runRefutes_taken : "all" => "契約の一覧", "as" => "前提の定義一覧", "st" => "各ノードの選択"

end Flowtract.Words

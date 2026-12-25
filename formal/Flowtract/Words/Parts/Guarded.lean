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
reading_phrase gdGated (s : Tree.Scope) (n : String) (cs : List Tree.Command) :
    "行を変える文{cs}を、変数{n}が TRUE のときだけ実行するようにしたもの（{s}に変数が無いか、行を変える文でなければ断る理由）" := Tree.Scope.gated s n cs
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
reading_phrase gdNameBytes (n : String) : "{n}のバイトの値の並び" := Core.nameBytes n
reading_phrase gdBytesIn (p l : List Nat) : "{p}が{l}の途中のどこかに続けて現れるかどうか" := Core.bytesIn p l

reading_names Flowtract.Verify.runRefutes_taken : "all" => "契約の一覧", "as" => "前提の定義一覧", "st" => "各ノードの選択"

end Flowtract.Words

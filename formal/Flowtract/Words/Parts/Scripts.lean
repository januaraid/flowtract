import Flowtract.Words.Parts.ScriptItems
import Flowtract.Words.Parts.ScriptRead
import Flowtract.GoogleSql.Tree.Script.Loops
import Flowtract.Verify.InputPremises

/-!
# Flowtract.Words.Parts.Scripts — words for texts, procedures, transactions and outside processing in a script

One statement of a script that is written as several ones (`GoogleSql.Tree.Script.Items`), and the text of an EXECUTE IMMEDIATE
(`GoogleSql.Tree.Script.Dynamic`). Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_noun scServed : "契約が宣言した効果"
  note "スクリプトの外の処理の効果と、それを述べる契約の関数の名前、入力の列の名前、入力のテーブルごとの列の数、結果の列の名前。" := Tree.Served
reading_phrase scServedEffect (s : Tree.Served) : "{s}が契約に書く効果" := s.effect
reading_noun scCutting : "切り出しの途中の状態" note "宣言された変数、値の分かっている文字列の変数、手続きの呼び出しの前の状態。" := Tree.Cutting
reading_noun scProcedure : "スクリプトが作る手続き" := Tree.Procedure
reading_noun scAround : "文の周り" note "スクリプトが作る手続きの全部と、いま本体を読んでいる手続き。" := Tree.Around
reading_phrase scEffectPieces (d : List Tree.Served) (st : Tree.Cutting) (w s : String) (as : List String) (v : Nat → Option String) (all : Option (List String)) (k : Nat) :
    "中身の分からない処理{s}（文の種類：{w}、引数の式：{as}、結果の入る変数：{v}、INTO の変数：{all}、文の始まり：{k}、状態：{st}）を、宣言{d}によって書き直した結果"
  := Tree.effectPieces d st w s as v all k
reading_phrase scTransactions (t : String) (b : Bool) (cs : List Tree.Cut) :
    "スクリプト{t}の文{cs}のトランザクションを調べた結果（並びの前に始まっているか：{b}）" := Tree.transactions t b cs
reading_phrase scClosed (b : Bool) (bs : List Bool) :
    "始まりを真、終わりを偽とした並び{bs}は、交互で、終わりで閉じている（並びの前に始まっているか：{b}）" := Tree.Closed b bs
reading_phrase scBegins : "文からトランザクションの始まりか終わりかを取り出す関数（どちらでもなければ値なし）" := Tree.Cut.begins?
reading_phrase scHiding (s : Tree.Scope) (ns : List String) : "{s}から変数{ns}を除いたもの" := s.hiding ns
reading_phrase scFill (ps : List (Option String × String)) (a : Tree.Dynamic.At) (n : Nat) (ts : List Lex.Piece) :
    "部分の並び{ts}のパラメーターを、値{ps}の変数で置き換えた文字の並び（{a}から、{n}番目の ? から数え、置き換えられなければ値なし）" := Tree.Dynamic.fill ps a n ts
reading_phrase scPlain : "パラメーターの印の後ではない所" := Tree.Dynamic.At.plain
reading_phrase scLex (cs : List Char) : "部分に切った{cs}" := Lex.lex cs

reading_names Flowtract.GoogleSql.Tree.undeclared_refused : "served" => "宣言一覧", "st" => "途中の状態", "what" => "文の種類", "statement" => "処理名",
  "args" => "引数の式", "v" => "結果用の変数", "all" => "全部の変数", "start" => "文の始まり"
reading_names Flowtract.GoogleSql.Tree.transactions_closed : "sql" => "スクリプト", "cs" => "文の並び", "inside" => "開始済みか"
reading_names Flowtract.GoogleSql.Tree.hidden_unseen : "s" => "見えるもの", "names" => "隠した名前", "n" => "変数の名前"
reading_names Flowtract.GoogleSql.Tree.Dynamic.fill_nil : "s" => "実行する文字列", "r" => "置き換えた後の文字"

/-! ## Loops (`GoogleSql.Tree.Script.Loops`) -/

reading_noun lpProg (α : Type) : "{α}を文とする、繰り返しのあるスクリプト" note "文、分岐、ハンドラー、FOR、条件で抜ける繰り返しから成る。" := Tree.Control.Prog α
reading_noun lpLoop (α : Type) : "{α}を文とする、繰り返しの検査" note "条件、条件がどちらのときに抜けるか、抜けるときの文、続けるときの文の場所。" := Tree.Control.Loop α
reading_phrase lpEnds {α σ : Type} (W : Tree.Control.World α σ) (p : Tree.Control.Prog α) (s : σ) (o : Tree.Control.Out σ) :
    "{W}のもとで、繰り返しのあるスクリプト{p}を状態{s}から実行して、{o}になりうる" := p.Ends W s o
reading_phrase lpOver {α σ : Type} (W : Tree.Control.World α σ) (p : Tree.Control.Prog α) (s : σ) :
    "{W}のもとで、{p}を状態{s}から実行して、どこかの繰り返しが、見込みの回数を超えて続きうる"
  note "終わらない実行があれば、これが成り立つ。" := p.Over W s
reading_phrase lpUnroll {α : Type} (p : Tree.Control.Prog α) : "{p}の繰り返しを、見込みの回数だけ並べて書いたスクリプト"
  note "条件で抜ける繰り返しでは、見込みより早く抜けることと、見込みを超えて続くことを、失敗として書く。" := p.unroll
reading_phrase lpClosed {α : Type} (p : Tree.Control.Prog α) :
    "{p}のどのハンドラーも、決して成功して終わらないか、条件で抜ける繰り返しと関わらないかどうか"
  note "関わらないとは、ブロックの中にもハンドラーの中にも、条件で抜ける繰り返しが無いこと。" := p.closed
reading_phrase lpLoose {α : Type} (p : Tree.Control.Prog α) : "{p}に、条件で抜ける繰り返しがあるかどうか" := p.loose
reading_phrase lpRepeats {α : Type} (p : Tree.Control.Prog α) : "{p}に、繰り返しがあるかどうか" := p.repeats
reading_phrase lpSize {α : Type} (p : Tree.Control.Prog α) : "{p}の繰り返しを並べて書いたときの、文と条件の数" := p.size
reading_phrase lpGoes {α σ : Type} (W : Tree.Control.World α σ) (d : Tree.Control.Loop α) (A B : σ → Tree.Control.Out σ → Prop) (n : Nat) (s t : σ) :
    "{W}のもとで、検査{d}の繰り返しが、状態{s}から、抜けずに{n}回終えて状態{t}になりうる（検査の前の文の結果：{A}、後の文の結果：{B}）" := d.Goes W A B n s t
reading_phrase lpStops {α σ : Type} (W : Tree.Control.World α σ) (d : Tree.Control.Loop α) (A B : σ → Tree.Control.Out σ → Prop) (s : σ) (o : Tree.Control.Out σ) :
    "{W}のもとで、検査{d}の繰り返しが、状態{s}から始めた 1 回の中で、{o}で終わりうる（検査の前の文の結果：{A}、後の文の結果：{B}）" := d.Stops W A B s o

reading_names Flowtract.GoogleSql.Tree.Control.unroll_ok : "W" => "文の働き", "p" => "スクリプト", "s" => "始まりの状態"
reading_names Flowtract.GoogleSql.Tree.Control.unroll_exact : "W" => "文の働き", "p" => "スクリプト", "s" => "始まりの状態", "o" => "結果"
reading_names Flowtract.GoogleSql.Tree.Control.loops_ok : "W" => "文の働き", "p" => "スクリプト", "ops" => "文の並び", "n" => "フラグの番号", "s" => "始まりの状態", "f" => "始まりのフラグの値"

/-! ## Names as they are written (`GoogleSql.Tree.Named`) -/

reading_phrase nmTables (m : Proto.Msg) : "{m}の中の、テーブルを名前で挙げる所の一覧（どの深さにあるものも含む）"
  note "読むテーブルも、行を変える文が書くテーブルも、CREATE TABLE LIKE の元のテーブルも含む。" := Tree.tablesOf m
reading_phrase nmTable (c : Proto.Msg) : "{c}で、解析器が見つけたテーブルの名前（読めなければ値なし）" := Tree.tableNamed c
reading_phrase nmText (sql : String) (c : Proto.Msg) : "SQL：{sql}の中の{c}の場所に書かれた、テーブルの名前（場所が分からなければ値なし）"
  note "引用符と空白は除く。大文字と小文字は書かれたままである。" := Tree.tableWritten sql c
reading_phrase nmTableNamed (sql : String) (c : Proto.Msg) : "SQL：{sql}の中の{c}の場所には、解析器が見つけたテーブルの名前が、大文字と小文字まで同じに書かれている"
  note "前までの実行が残した内容の名前（p.d.t (before) の形）では、もとのテーブルの名前でもよい。"
  := Tree.TableNamed sql c
reading_phrase nmLike (t : String) : "新しいテーブルの名前に続く文字{t}から読んだ、LIKE の元のテーブルの名前（無ければ値なし）" := Tree.likeSource t
reading_phrase nmAsWritten (sql : String) (m : Proto.Msg) : "答え{m}の挙げるどのテーブルの名前も、文{sql}に、大文字と小文字まで同じに書かれている"
  := Translate.AsWritten sql m
reading_phrase nmDeskAsWritten (t : Translate.Desk) (ts : List String) :
    "{t}で、ジョブの文字列{ts}のどの文にも解析器の答えがあり、答えの挙げるどのテーブルの名前も、文に、大文字と小文字まで同じに書かれている"
  note "EXECUTE IMMEDIATE の文字列、手続きの本体、繰り返しの中の文も含む。" := t.AsWritten ts
reading_phrase nmAnswered (ds : Proto.Descriptors) (rs : List Translate.Response) (r : Translate.Request) (m : Proto.Msg) :
    "答え{rs}の中に、要求{r}への答えがあり、{ds}で復号した内容は{m}である" := Translate.Answered ds rs r m
reading_phrase nmItems (d : List Tree.Served) (w : Tree.JobTexts) (t : String) (m : Proto.Msg) : "ジョブの文字列{t}（もとの文字列：{w}）を、構文木の答え{m}と契約の効果{d}によって文に切ったもの（切れなければ断る理由）"
  := Tree.Script.items d w t m
reading_noun nmJobTexts : "ジョブのもとの文字列" note "ジョブの始めから並ぶものと、終わりまで並ぶものの、バイト数と呼び名、その間にあるものの呼び名。文の場所を書くためだけに使う。" := Tree.JobTexts
reading_phrase nmDeskJoined (t : Translate.Desk) (j : Nat) : "{t}の、{j}番目のジョブのもとの文字列" := t.joined j
reading_phrase nmHas (n : Adapter.RawNode) (p : Adapter.RunPath) : "{n}に、{p}の実行がある"
  note "作成は、どのノードにもある。増分更新は、更新の宣言があるとき、全件更新は、その宣言が許すときである。" := Translate.Has n p

reading_names Flowtract.GoogleSql.Tree.read_tables : "sql" => "解析したSQL", "m" => "解析器の答え", "c" => "テーブルの場所"
reading_names Flowtract.GoogleSql.Tree.item_tables : "s" => "見えるもの", "it" => "文", "m" => "解析器の答え", "c" => "テーブルの場所"
reading_names Flowtract.Translate.step_names_written : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告",
  "ds" => "記述子", "cs" => "契約の一覧", "raw" => "成果物のノード", "sql" => "解析するSQL", "tables" => "宣言した表", "columns" => "作成後の列",
  "r" => "要求", "m" => "解析器の答え", "path" => "実行の種類", "texts" => "送る文字列", "key" => "実行の種類の名前"
reading_names Flowtract.GoogleSql.Core.Stages.state_kept : "es" => "ノードの並び", "p" => "場合", "a" => "先のノード", "b" => "残りのノード",
  "x" => "状態のあるノード", "E" => "実行の世界", "vs" => "前のビュー", "st" => "ノード別の選択", "db" => "実行前のデータ"

/-! ## Statements that are passed over (`GoogleSql.Tree.Script.Passed`) -/

reading_noun psSightPermissions : "表の読み手に見える行と値を変える権限の一覧" := Tree.sightPermissions
reading_noun psPlainRoles : "GRANT で与えてよい、BigQuery が定めた役割の一覧" := Tree.plainRoles
reading_phrase psRoleChar (c : Char) : "文字{c}が、役割の名前に使ってよい文字かどうか" := Tree.roleChar c
reading_phrase psIsRoleName (r : String) : "{r}が、役割の名前の形かどうか" := Tree.isRoleName r
reading_phrase psRoleNameReason (r : String) : "{r}が役割の名前の形でないことを述べる理由（形が正しければ値なし）" := Tree.roleNameReason r
reading_phrase psIsOwnRole (r : String) : "役割の名前{r}が、組織かプロジェクトが定義した役割のものかどうか" := Tree.isOwnRole r
reading_noun psGrantKinds : "GRANT の文書が挙げる、対象の種類の一覧" := Tree.grantKinds
reading_noun psRoleTable : "GRANT で与えてよい、BigQuery が定めた役割と、それを与えられる対象の種類の一覧" := Tree.roleTable
reading_phrase psGrantRefusal (k : String) (rs : List String) : "種類{k}の対象に役割{rs}を与えることを断る理由と、代わりに受け付けるもの（断らなければ値なし）" := Tree.grantRefusal k rs
reading_phrase psShownString (a : Bool) (s : String) : "文字列{s}を引用符で囲んだもの（縮めずに書くか：{a}）" := Tree.shownString a s
reading_phrase psGrantNotes (p : Option String) (rs : List String) (w : Bool → List String) (o : String) : "場所{p}で、対象{o}について、役割{rs}を{w}が書く相手に与えることについて、外部で確認する文の一覧" := Tree.grantNotes p rs w o
reading_phrase psRolesNotes (rs : List String) : "{rs}のうち、組織かプロジェクトが定義した役割について、外部で確認する文の一覧" := Tree.rolesNotes rs
reading_phrase psIsPassed (t : String) : "文についての前提の文{t}が、読み飛ばした文か、読まなかった部分についてのものかどうか" := Tree.isPassed t
reading_phrase psPassing (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (cs : List (Option (Tree.Meaning × Tree.Command))) (r : Tree.State × Option Err) :
    "状態{st}から、読み飛ばした文も含む文の並び{cs}を順に実行した結果として、{r}が許される（前に在るテーブル：{E}、その内容：{S}）"
  note "読み飛ばした文は「値なし」と書く。何も変えずに終わるか、モデルの外の理由で失敗して、そこで終わる。" := Tree.Script.Passing E S st cs r
reading_phrase psScriptEv (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (cs : List (Tree.Meaning × Tree.Command)) (r : Tree.State × Option Err) :
    "状態{st}から、文の並び{cs}を順に実行した結果として、{r}が許される（前に在るテーブル：{E}、その内容：{S}）"
  note "結果は、終わった後の状態と、エラーで終わったときのエラー。" := Tree.Script.Ev E S st cs r
reading_phrase psPassedJson (p : String × String) : "読み飛ばした文{p}のJSON" := Verify.passedJson p
reading_phrase psRunJson (i : Verify.Input) (r : ObligationRow) : "{i}の報告にある、正常実行の結果{r}のJSON" := Verify.normalExecutionJson i r

reading_names Flowtract.GoogleSql.Tree.passOver_noted : "s" => "文の前の範囲", "s'" => "文の後の範囲", "what" => "文の種類", "name" => "対象", "notes" => "文の前提",
  "kind" => "対象の種類", "quiet" => "欠けてよいか", "cs" => "残る文"
reading_names Flowtract.GoogleSql.Tree.Script.Passing.done_exact : "E" => "前の有無", "S" => "前の内容", "st" => "始めの状態", "st'" => "終わりの状態", "cs" => "文の並び"
reading_names Flowtract.GoogleSql.Tree.Script.Passing.failed_prefix : "E" => "前の有無", "S" => "前の内容", "st" => "始めの状態", "st'" => "失敗の状態",
  "cs" => "文の並び", "e" => "エラー", "before" => "先の文", "failed" => "失敗した文", "after" => "残りの文", "M" => "関数の意味", "c" => "文"
reading_phrase psPassedNote (w n e : String) : "文{w}（対象：{n}、変えるもの：{e}）が成功することを外部で確認する文" := Tree.passedNote w n e
reading_noun psOptionEffect : "設定だけの文が変えるもの" := Tree.optionEffect
reading_noun psGrantEffect : "権限を与える文が変えるもの" := Tree.grantEffect
reading_noun psFadeEnding : "分割の期限を設定する文についての前提の文の終わり" := Tree.fadeEnding
reading_phrase psFadeNote (w n : String) : "文{w}（対象：{n}）が分割の期限を設定することについて、外部で確認する文" := Tree.fadeNote w n
reading_phrase psHistoryNote (n : String) : "変更の履歴を残すテーブル{n}について、外部で確認する文" := Tree.historyNote n
reading_phrase psHistoryNotes (n : String) (os : List Tree.RawOption) : "テーブル{n}の設定{os}が変更の履歴を残すときに、外部で確認する文の一覧（残さなければ空）" := Tree.historyNotes n os
reading_phrase psKeptText (a : Bool) (k : Tree.Kept) : "式{k}を書いたもの（全部を書くか：{a}、知っている種類の定数でなければ、書かないことの印）" := Tree.keptText a k
reading_phrase psIsNull (k : Tree.Kept) : "式{k}が NULL の定数であるかどうか" := k.isNull
reading_noun psClearEffect : "分割の期限を NULL にする文が変えるもの" := Tree.clearEffect
reading_phrase psAbsentNote (w n : String) : "対象{n}が無く、IF EXISTS と書かれているので何もしない文{w}について、外部で確認する文" := Tree.absentNote w n
reading_phrase psIdleNote (s : Tree.Scope) (p : Option String) (n : String) (as : List Tree.RawAction) : "{s}のもとで、文を何も残さない ALTER TABLE（場所：{p}、対象：{n}、操作：{as}）について、外部で確認する文" := s.idleNote p n as
reading_phrase psClipped (a : Bool) (n : Nat) (s : String) : "{s}を、長ければ始めの{n}文字に縮めたもの（縮めないか：{a}）" := Tree.clipped a n s
reading_phrase psBriefly (a : Bool) (xs : List String) : "{xs}を並べて書いたもの（全部を書くか：{a}、そうでなく 6 つより多ければ、残りの数を添える）" := Tree.briefly a xs
reading_phrase psUnsaid (a : Bool) : "書かないものがあることの印（付けるか：{a}）" := Tree.unsaid a
reading_phrase psShortly (p : Option String) (f : Bool → String) : "{f}が書く、文が言うことを短く書いたもの（省いたときに添える、文の場所：{p}）" := Tree.shortly p f
reading_phrase psItemPlace (i : Tree.Script.Item) : "文{i}の場所を書いたもの" note "成果物が与える文字列のどれかの中の、行と、行の中の文字の位置。" := i.place
reading_phrase psOptionText (a : Bool) (o : Tree.RawOption) : "{o}を、名前と値で書いたもの（全部を書くか：{a}）" := Tree.optionText a o
reading_phrase psOptionsText (a : Bool) (os : List Tree.RawOption) : "設定{os}を、OPTIONS として書いたもの（全部を書くか：{a}）" := Tree.optionsText a os
reading_phrase psColumnText (b : Bool) (a : Tree.RawAction) : "列を変える操作{a}を、列の名前とともに書いたもの（全部を書くか：{b}、設定だけの操作では値なし）" := a.columnText b
reading_phrase psPlaceOf (w : Tree.JobTexts) (s : String) (p : Nat) : "文字列{s}のバイト{p}の場所（もとの文字列{w}の 1 つの中で数えたもの）" := Tree.lineSpot w s p
reading_phrase psActionOptionText (b : Bool) (k : Tree.RawOption → Bool) (a : Tree.RawAction) : "操作{a}が付ける設定のうち、{k}のものを書いたもの（全部を書くか：{b}、無ければ値なし）" := a.optionText b k
reading_phrase psAlterText (p : Option String) (as : List Tree.RawAction) : "場所{p}の、操作{as}を持つ ALTER TABLE が言うこと" := Tree.alterText p as
reading_phrase psLimitsNote (p n : String) (as : List Tree.RawAction) : "列の名前も型も値も変えない ALTER TABLE（場所：{p}、対象：{n}、操作：{as}）について、外部で確認する文" := Tree.limitsNote p n as
reading_phrase psOptionNotes (g : Bool) (p : Option String) (k n : String) (as : List Tree.RawAction) : "{k}（場所：{p}、対象：{n}、操作：{as}、IF EXISTS と書かれ、対象を在るものとして扱わないこと：{g}）が付ける設定について、外部で確認する文の一覧" := Tree.optionNotes g p k n as
reading_phrase psShortenedAt (p : Option String) : "何かを省いたことと、文の場所{p}（分かっているとき）を書いた文" := Tree.shortenedAt p
reading_phrase psLacks (s : Tree.Scope) (n : String) : "{s}のもとで、{n}が、消してあるか、前の実行のものかもしれない対象で、在るとは扱わないこと" := s.lacks n
reading_phrase psGrantObject (g : Tree.RawGrant) : "{g}の対象の種類と名前" := Tree.grantObject g
reading_phrase psPassedNotes (z : Tree.Scope) (p : Option String) (s : Tree.RawStmt) : "{z}のもとで、場所{p}の{s}か、その一部を読み飛ばすことについて、外部で確認する文の一覧" := s.passedNotes z p
reading_phrase psSilentNotes (z : Tree.Scope) (p : Option String) (s : Tree.RawStmt) : "{z}のもとで、場所{p}の{s}が実行する文を何も残さないときに、それについて外部で確認する文の一覧" := s.silentNotes z p
reading_phrase psToConfirm (t : String) : "記録{t}が、文ごとの前提として挙げるものかどうか" := Tree.toConfirm t
reading_names Flowtract.GoogleSql.Tree.shortly_whole : "place" => "文の場所", "text" => "書き方"
reading_names Flowtract.GoogleSql.Tree.commands_passed : "place" => "文の場所", "s" => "文の前の範囲", "s'" => "文の後の範囲", "joined" => "変数の表", "st" => "読んだ文", "cs" => "モデルの文", "t" => "前提の文"
reading_noun psAlterEffect : "列の名前も型も値も変えないALTERが変えるもの" := Tree.alterEffect
reading_phrase psDescribedNotes (p : Option String) (c : Tree.RawTable) : "場所{p}の文が作る新しいテーブル{c}に付けた説明と札について、外部で確認する前提の文の一覧（無ければ空）" := Tree.describedNotes p c
reading_names Flowtract.GoogleSql.Tree.item_passed : "env" => "読み取りの環境", "s" => "文の前の範囲", "s'" => "直した後の範囲", "it" => "文", "ddl" => "DDLか", "m" => "解析器の答え",
  "r" => "読んだ結果", "st" => "読んだ文", "joined" => "変数の表", "cs" => "直した並び", "t" => "前提の文"
reading_phrase psSent (d : String → Translate.Desk) (o : Tree.Surroundings) (n : Adapter.RawNode) (p : String) (s : Tree.Scope) (ts : List String) :
    "{n}は、実行の種類{p}で、{s}の見えるところから、ジョブの文字列{ts}を送る（読み取りの材料：{d}、前からあって書いてよいほかのテーブル：{o}）"
  note "実行の種類には、作成、更新、全件更新がある。更新は、作成が残すテーブルが在るところから始まる。" := Translate.Sent d o n p s ts
reading_noun psReadItem : "スクリプトの中で読んだ文" note "文の前に見えるもの、文、解析器の答え、文がすることと文の後に見えるものの組。" := Translate.ReadItem
reading_phrase psReadItemDoes (z : Translate.ReadItem) : "{z}がすることと、その文の後に見えるものの組" := z.does
reading_phrase psJobIn (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (ts : List String) (z : Translate.ReadItem) :
    "{z}は、{t}で、{s}の見えるところからジョブの文字列{ts}を順に読むときに読む文の 1 つである（最初のジョブの番号：{j}）"
  note "読み飛ばした文と、文字列として実行する文も含む。" := Translate.JobIn t j s ts z
reading_names Flowtract.Translate.step_passed : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告",
  "ds" => "記述子", "cs" => "契約の一覧", "raw" => "成果物のノード", "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列",
  "commands" => "読んだ文の並び", "s" => "終わりの範囲", "z" => "読んだ文", "t" => "前提の文"
reading_phrase psSending (d : String → Translate.Desk) (o : Tree.Surroundings) (n : Adapter.RawNode) : "{n}は、作成のスクリプトを送り、増分更新のノードなら、更新のスクリプトも送る（読み取りの材料：{d}、前からあって書いてよいほかのテーブル：{o}）"
  := Translate.Sending d o n
reading_phrase psSpoken (e : Tree.Env) (z : Translate.ReadItem) (told : String → Prop) :
    "{z}は、黙って読み飛ばされていない（読み取りの環境：{e}、伝えてある文：{told}）"
  note "実行する文を何も残さない文は、関数の定義か、その文が言うことと対象を挙げる文が伝えてある。文の一部を読み飛ばすこと、読まなかった部分、1 回も繰り返さない FOR、トランザクションがあることも、伝えてある。" := Translate.Spoken e z told
reading_names Flowtract.Translate.step_silent : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告",
  "ds" => "記述子", "cs" => "契約の一覧", "raw" => "成果物のノード", "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列",
  "z" => "読んだ文", "t" => "前提の文"
reading_names Flowtract.Verify.passed_beside_run : "i" => "検証の入力", "row" => "正常実行の結果", "l" => "読み飛ばした文の一覧", "p" => "文"

end Flowtract.Words

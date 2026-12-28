import Flowtract.GoogleSql.Tree.Say.ItemDoes
import Flowtract.GoogleSql.Tree.Say.Makes
import Flowtract.GoogleSql.Tree.WindowsValued
import Flowtract.GoogleSql.Tree.Say.Meant
import Flowtract.GoogleSql.Tree.Say.Alters
import Flowtract.GoogleSql.Tree.Say.Assigns
import Flowtract.GoogleSql.Tree.Say.Limits
import Flowtract.GoogleSql.Tree.Say.Stands
import Flowtract.Words.Parts.Keyed

/-! # Flowtract.Words.Parts.Change — words for what a statement changes, by the answer for it -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase chSaysChange (env : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) (q : Tree.RawStmt) :
    "解析器の答え{m}が、文{it}として、公式の名前で{q}を言う（見えるものは{s}、木の外に尋ねることは{env}）"
  note "比べる答えは、関数の本体、変数のテーブル、スクリプトの決めたタイムゾーンを書き入れた後のもの。" := Tree.Change.SaysChange env s it m q
reading_phrase chSaysCopy (env : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) (D : Tree.Kept → Tree.Default → Prop) (q : Tree.RawStmt) :
    "解析器の答え{m}が、文{it}として、公式の名前で{q}を言う（既定の値の写しの意味：{D}、見えるものは{s}、木の外に尋ねることは{env}）"
  note "比べる答えは、関数の本体、変数のテーブル、スクリプトの決めたタイムゾーンを書き入れた後のもの。" := Tree.Change.SaysCopy env s it m D q
reading_phrase chTable (r : Tree.RawStmt) : "{r}が行を変えるテーブル（行を変える文でなければ、値なし）" := Tree.Change.table? r
reading_phrase chOfTable (r : Tree.RawTarget) (x : Tree.ScopeTable) (t : Tree.Target) : "文に書かれたテーブル{r}が、見えるテーブル{x}のすべての列を宣言の順に持ち、変えるテーブル{t}がそれである" := Tree.Change.OfTable r x t
reading_phrase chGates (s : Tree.Scope) (it : Tree.Script.Item) : "文{it}に付いた条件の変数のテーブル（見えるもの：{s}）" note "条件が無ければ、空。" := Tree.Change.gates s it
reading_phrase chDefaultIs (t : Tree.Target) (ds : List Tree.Default) (c : Tree.Col) (e : Tree.Expr) :
    "{t}の、列ごとの既定の値について分かっていること{ds}のもとで、文が値を与えない列{c}に、式{e}の値が書かれる" := Tree.Change.DefaultIs t ds c e
reading_phrase chDoes (t : Tree.Target) (d : Tree.Col → Tree.Expr → Prop) (vs : List (Tree.Col × String)) (r : Tree.RawStmt) (c : Tree.Dml) :
    "{r}が、{t}の行を、変更{c}のとおりに変える（文が値を与えない列に書かれる式：{d}、読む変数：{vs}）"
  note "列と値の対応、MERGE の句の当たる行、書かれていない条件の意味を、公式の文書から述べたもの。" := Tree.Change.Does t d vs r c
reading_phrase chPartsValued (gs : List Tree.WinGroup) (l : List Tree.Asn) : "窓関数{gs}の区画の列で、組を表す文字列に置き換えるものに、{l}のどの行も値を持つ" := Tree.PartsValued gs l
reading_phrase chMaking (s : Tree.Scope) (r : Tree.RawStmt) : "{r}が、CREATE TABLE、DROP TABLE、ASSERT のどれかである（見えるもの：{s}）"
  note "前から在るテーブルを作る CREATE TABLE IF NOT EXISTS で、必ず何もしないと分かっているものと、前までの実行が残した内容を読むテーブルを最初の実行のために作るものは除く。" := Tree.Change.Making s r
reading_phrase chMakes (k : String → Option Tree.Change.Held) (l : String) (r : Tree.RawStmt) (cs : List Tree.Command) (x : Option Tree.Change.Held) :
    "{r}が、コマンドの並び{cs}のとおりのことをし、その後に在るテーブルの列と制限が{x}である（文の前のテーブルの列と制限：{k}、ASSERT の確かめる値に付ける名前：{l}）"
  note "テーブルの名前、列、NOT NULL と長さと桁数、どの列にどの値が入るかを、解析器の項目の説明から述べたもの。テーブルを作らない文では、値なし。" := Tree.Change.Makes k l r cs x
reading_phrase chHeldBy (s : Tree.Scope) : "テーブルごとの、列と制限として分かっているもの（見えるもの：{s}）" := Tree.Change.heldBy s
reading_phrase chOwnMeaning (env : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) :
    "既定の値の写しに、文{it}の答え{m}を読む定義が与える意味（見えるものは{s}、木の外に尋ねることは{env}）" := Tree.Change.ownMeaning env s it m
reading_phrase chLeaves (s : Tree.Scope) (r : Tree.RawStmt) (x : Option Tree.Change.Held) :
    "{r}が CREATE TABLE なら、そのテーブルの列と制限が、文の後に見えるもの{s}では{x}である" note "ほかの文では、値なし。" := Tree.Change.Leaves s r x
reading_phrase chAsks (c : Tree.Command) : "コマンド{c}が、何も書かず、作らず、消さない" note "確かめるもの（ASSERT）か、結果を誰も読まない問い合わせ。" := Tree.Change.Asks c

/-! ## A query without the scans the reader wrote -/

reading_phrase chMeant (M : Tree.Meaning) (ts : Tree.Tables) (s : Tree.Stmt) (r : Except Err (List (List Value))) :
    "{M}のもとで、テーブルの内容が{ts}のとき、{s}を、読み取りが書き直した走査を使わずに述べた意味で実行した結果として{r}が許される"
  note "GROUP BY、集合演算、PIVOT、区画、GROUPING SETS、条件の付いた UNNEST、WITH 式を、どこにあっても、書かれたとおりの形の意味で読む。" := Tree.Meant.Stmt.Ev M ts s r
reading_phrase chOriginal (s : Tree.Scan) : "{s}の中の、計算し直しうる項目のある結合の書き直しを、すべて戻したもの" := s.original

/-! ## ALTER TABLE, DECLARE, SET and what a CREATE TABLE leaves -/

reading_phrase chAlter (as : List Tree.RawAction) (t : Tree.ScopeTable) (cs : List Tree.Command) (x : Tree.ScopeTable) :
    "テーブル{t}への操作の並び{as}が、コマンドの並び{cs}のとおりのことをし、その後のテーブルが{x}である"
  note "列を加えるか、消すか、名前か型を変える文では、後の列と、書かれた文の残しうる内容。NOT NULL と既定の値だけを変える文では、後の制限と既定の値で、コマンドは無い。" := Tree.Change.Alter as t cs x
reading_phrase chSeenAs (t x : Tree.ScopeTable) : "後の文に見えるテーブル{x}の列と制限が、{t}のとおりで、既定の値は、同じか、分からないものになっている" := Tree.Change.SeenAs t x
reading_phrase chValuesOf (k : Tree.ItemKind) (ns : List String) (q p : Tree.Stmt) : "種類が{k}の文が、変数{ns}に入れる値を尋ねる問い合わせが、答えの問い合わせ{q}から作った{p}である"
  note "INTO と SET では、書かれた式を確かめるためだけに加えた最後の列を除く。複数の変数に入れる SET では、1 つの STRUCT の値を、欄ごとの列に分ける。" := Tree.Change.ValuesOf k ns q p
reading_phrase chShorn (n : Nat) (q p : Tree.Stmt) : "{p}が、{q}の、値の列{n}個の後に加えた列を除いたものである" note "加えた列が無ければ、同じもの。" := Tree.Change.Shorn n q p
reading_phrase chLaid (q : Tree.Stmt) : "{q}が 1 行を作る選択なら、その列の番号がすべて違い、どの型も値の意味を持つ" := Tree.Change.Laid q
reading_phrase chFills (q : Tree.Stmt) (ns : List String) (ts : List Tree.Ty) (a : Tree.Assign) : "{a}が、変数のテーブル{ns}に、{q}の列の値を、型{ts}にして入れる"
  note "問い合わせか変換が失敗しうるなら、失敗しうる。" := Tree.Change.Fills q ns ts a
reading_phrase chJoined (b a vs : List Tree.ScopeVar) : "後に見える変数{a}が、宣言した変数{vs}と、前に見えた変数{b}のうち、宣言し直していないものである" := Tree.Change.Joined b a vs
reading_phrase chDeclares (q : Tree.Stmt) (v : Tree.ScopeVar) (o : String × Tree.Col) (a : Tree.Assign) : "{a}が、{q}の列{o}の値だけを計算して、その型の変数{v}に入れる" := Tree.Change.Declares q v o a
reading_phrase chGuarded (s : Tree.Scope) (a : Tree.Assign) (f : Option String) (os : List Tree.Original) : "宣言の代入{a}の文が{os}である（条件の変数：{f}、見えるもの：{s}）"
  note "IF の中では、条件が TRUE でない実行でも変数があるように、先に NULL を入れる。もう宣言してある変数なら、条件が TRUE のときだけ入れる。" := Tree.Change.Guarded s a f os
reading_phrase chBare (s : Tree.Scope) (f : Option String) (a : Tree.Assign) (os : List Tree.Original) : "値を書かない宣言の代入{a}の文が{os}である（条件の変数：{f}、見えるもの：{s}）" := Tree.Change.Bare s f a os
reading_phrase chLimitSaid (e : Option Bool) (t : Tree.Ty) (n : Option Tree.RawNote) (l : Tree.Limit) : "型{t}の列の印{n}が、制限{l}を言う（テーブルの既定の丸め方：{e}）"
  note "NOT NULL、長さ、桁数、丸め方と、配列の要素か STRUCT の欄の中のそれら。" := Tree.Change.LimitSaid e t n l
reading_phrase chDefaultSaid (v : Option (Tree.Fn → Bool)) (m : Proto.Msg) (k : Tree.Kept) (e : Tree.Expr) : "答えの既定の値{m}が、写し{k}を持ち、式{e}を意味する（値の変わりうる関数：{v}）"
  note "現在の時刻は、行が書かれる時点の、その型のどれでもありうる値。" := Tree.Change.DefaultSaid v m k e
reading_phrase chAgainExpr (v : Option (Tree.Fn → Bool)) : "読んだ式の中の、計算し直しうる項目のある結合を書き直す規則（値の変わりうる関数：{v}）" := Tree.againExprRule v
reading_phrase chBehind (s : Tree.Scope) (c : Tree.RawTable) (x : Tree.Scope) : "{c}の後に見えるもの{x}で、作ったテーブルの既定の値、分割、クラスタ化、絞り込みの必須化、期限が、文と、元のテーブルの言うとおりである（文の前に見えるもの：{s}）"
  note "IF NOT EXISTS の文で前からあるテーブルは、変わらない。" := Tree.Change.Behind s c x
reading_phrase chLaterSeen (t x : Tree.ScopeTable) : "{x}が{t}と同じか、既定の値のうち、既定のタイムゾーンによりうるものを、分からないものにしたものである" := Tree.Change.LaterSeen t x

end Flowtract.Words

import Flowtract.GoogleSql.Tree.Say.ItemDoes
import Flowtract.GoogleSql.Tree.Say.Makes
import Flowtract.GoogleSql.Tree.WindowsValued
import Flowtract.GoogleSql.Tree.Say.Meant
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
  note "前から在るテーブルを作る CREATE TABLE IF NOT EXISTS で、必ず何もしないと分かっているものは除く。" := Tree.Change.Making s r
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

end Flowtract.Words

import Flowtract.GoogleSql.Tree.Script.Handed
import Flowtract.Words.Trees
import Flowtract.Words.Conversion
import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Words for reading the statements of a script

What a statement of a script sees, the analyzer's answer for one statement as it was read, and the way from there to the
statements of the model (`GoogleSql.Tree.Script.Read`). Each entry was written after reading its definition. The rules of the
single messages and of their fields, and the functions that build one message, have no words: no proposition of a requirement
leads a reader to them.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words


/-! ## Flowtract/GoogleSql/Tree/Script/Read.lean -/

/-! ### What is visible -/

reading_noun srdScopeTable : "書き込み可能なテーブルの記録" note "スクリプトの文が書いてよいテーブルの、名前、列、列ごとの制限と既定の値、スクリプトの中で作られたかどうか。" := Tree.ScopeTable
reading_phrase srdScopeTableName (t : Tree.ScopeTable) : "{t}にあるテーブルの名前" := t.name
reading_phrase srdScopeTableCols (t : Tree.ScopeTable) : "{t}の列名と型の並び" := t.cols
reading_phrase srdScopeTableLimits (t : Tree.ScopeTable) : "{t}の列ごとの制限" note "NULL を受け付けるか、文字列やバイト列の長さの上限。" := t.limits
reading_phrase srdScopeTableMade (t : Tree.ScopeTable) : "{t}のテーブルがスクリプトの中で作られたかどうか" := t.made
reading_phrase srdScopeTableDefaults (t : Tree.ScopeTable) : "{t}の列ごとの既定の値" note "並びに無い列の既定の値は、分からない。" := t.defaults
reading_phrase srdScopeTableMk (n : String) (cs : List (String × Tree.Ty)) (ls : List Tree.Limit) (b : Bool) (ds : List Tree.Default) (e f : Option Bool) (x : Bool) (sp : Tree.SplitForm) (st : Bool) (dr : Option (List String)) (hd : Option (String × List Tree.Kept)) :
    "名前：{n}、列：{cs}、列ごとの制限：{ls}、スクリプトの中で作られたか：{b}、列ごとの既定の値：{ds}、書かれた既定の丸め方が偶数の側へのものか：{e}、パーティションの条件を求める設定か（引き継ぎ、分からなければ値なし）：{f}、期限があるか：{x}、分割とクラスタ化：{sp}、それがどの実行でも同じか：{st}、制限の元になった、前から在る対象の制限（無ければ値なし）：{dr}、既定の値の式を引き継いだ元と、その式（無ければ値なし）：{hd}からなる書き込み可能なテーブルの記録" := Tree.ScopeTable.mk n cs ls b ds e f x sp st dr hd
reading_phrase srdScopeTableHanded (t : Tree.ScopeTable) : "{t}が LIKE、COPY、CLONE で既定の値の式を引き継いだときの、その元の名前と、引き継いだ式" := t.handed
reading_phrase srdScopeTableHands (t : Tree.ScopeTable) : "{t}を LIKE、COPY、CLONE の元にすると新しいテーブルが引き継ぐ、既定の値の式と、元の名前（式が無ければ値なし）" := t.hands
reading_phrase srdLent (t : Tree.ScopeTable) (cs : List String) : "{t}の列{cs}のうち、引き継いだ既定の値を、いまも持つもの" := t.lent cs
reading_phrase srdDefaulted (r : Tree.RawStmt) (t : Tree.Target) : "文{r}が、{t}の既定の値を使う列の名前の一覧" := Tree.RawStmt.defaulted t r
reading_phrase srdWrote (r : Tree.RawStmt) : "文{r}が行を書くテーブル（INSERT、UPDATE、MERGE のほかでは値なし）" := r.wrote
reading_phrase srdLentNote (n o : String) (cs : List String) : "テーブル{n}の列{cs}の既定の値が、元の{o}から引き継いだものであることを、外部で確認するという前提の文" := Tree.lentNote n o cs
reading_phrase srdRounds (l : Tree.Limit) : "制限{l}が、書かれた値を桁数に丸めうること" := l.rounds
reading_phrase srdDigitsNotes (n o : String) (cs : List (String × Tree.Limit)) : "テーブル{n}の列{cs}のうち、{o}から桁数の指定を引き継ぐものについて、外部で確認するという前提の文" := Tree.digitsNotes n o cs
reading_phrase srdScopeTableDrawn (t : Tree.ScopeTable) : "{t}の制限が、前から在る対象のものに基づくとき、作成の文がそこに残した制限の一覧" := t.drawn
reading_noun srdSplitForm : "分割とクラスタ化" note "書かれた分割の式とクラスタ化の列、および、書かれていないものを引き継いだ、スクリプトの外のテーブルの名前。" := Tree.SplitForm
reading_phrase srdScopeTableForm (t : Tree.ScopeTable) : "{t}のテーブルの分割とクラスタ化" note "分からないか、実行ごとに違いうるなら、値なし。スクリプトの外のテーブルから引き継いだものは、元の名前で表す。" := t.form
reading_phrase srdScopeTableSplit (t : Tree.ScopeTable) : "{t}のテーブルの、分割の式とクラスタ化の列" note "分からないか、スクリプトの外のテーブルから引き継いだなら、値なし。" := t.split
reading_phrase srdSteady (c : Tree.RawTable) : "{c}に書かれた分割とクラスタ化が、変数も現在の時刻も使わないかどうか" := c.steady
reading_phrase srdOptioned (t : Tree.ScopeTable) (os : List Tree.RawOption) (sp : Tree.SplitForm × Bool) : "{t}に、文に書かれた設定{os}と、分割とクラスタ化{sp}（どの実行でも同じかの印とともに）を合わせたもの" := t.optioned os sp
reading_phrase srdSplitOf (c : Tree.RawTable) : "{c}に書かれた、分割の式とクラスタ化の列" := Tree.splitOf c
reading_phrase srdRawTableName (c : Tree.RawTable) : "{c}が作るテーブルの名前" := c.name
reading_phrase srdRawTableMode (c : Tree.RawTable) : "{c}の、OR REPLACE と IF NOT EXISTS の有無を表す語" := c.mode
reading_phrase srdRawTableCopies (c : Tree.RawTable) : "{c}に、LIKE、COPY、CLONE の元が書かれているか" := c.copies
reading_phrase srdSplitAfter (c : Tree.RawTable) (t : Tree.ScopeTable) : "{c}が、{t}を LIKE、COPY、CLONE の元にして作るテーブルの、分割とクラスタ化" note "書かれていない方は、元から引き継ぐ。元が書かれていなければ、文に書かれたもの。実行ごとに違いうるなら、値なし。" := c.splitAfter t
reading_phrase srdLaidAfter (c : Tree.RawTable) (t : Tree.ScopeTable) : "{c}が、{t}を LIKE、COPY、CLONE の元にして作るテーブルの、分割とクラスタ化のうち分かっているものと、どの実行でも同じかどうか" := c.laidAfter t
reading_phrase srdLaid (t : Tree.ScopeTable) : "{t}のテーブルの、分割とクラスタ化のうち分かっているものと、引き継いだ元" := t.laid
reading_phrase srdLaidSteady (t : Tree.ScopeTable) : "{t}のテーブルの分割とクラスタ化が、どの実行でも同じかどうか" := t.steady
reading_noun srdNeed : "元のテーブルの分割とクラスタ化に求めること" note "LIKE、COPY、CLONE で引き継ぐテーブルに、後の文があるために求めること。ある列が使われていないことか、分割されていること。" := Tree.Need
reading_phrase srdNeedFree (c : String) (b : Bool) : "列{c}が、分割にもクラスタ化にも使われていないこと（別の型にするだけなので分割だけを見るか：{b}）" := Tree.Need.free c b
reading_phrase srdNeedSplit (b : Bool) : "分割されていること（日付か時刻での分割に限るか：{b}）" := Tree.Need.split b
reading_phrase srdIsRange (k : Tree.Kept) : "分割の式{k}が、整数の範囲で分けるものかどうか" := k.isRange
reading_phrase srdNeeding (s : Tree.Scope) (f t : Bool) (l : Tree.SplitForm) : "{s}に、文の付ける設定（絞り込みの必須化：{f}、分割の期限：{t}）のために、分割とクラスタ化{l}を引き継いだ元のテーブルに求めることを加えたもの" := s.needing f t l
reading_phrase srdExpiryReasons (w : String) (t : Bool) (l : Tree.SplitForm) : "{w}の文が分割の期限を書くとき（書くか：{t}）、分割とクラスタ化{l}のテーブルにそれを付けることを断る理由の一覧" := Tree.expiryReasons w t l
reading_phrase srdSplitReasons (os : List Tree.RawOption) (l : Tree.SplitForm) : "分割とクラスタ化{l}のテーブルに、パーティションの条件を求める設定か分割の期限{os}を付けることを断る理由の一覧" := Tree.splitReasons os l
reading_phrase srdUsedIn (w : List Tree.Kept × List Tree.Kept) (n : String) (b : Bool) : "分割とクラスタ化の式{w}に列{n}が使われていて、その列を変えられないかどうか（別の型にするだけなので分割だけを見るか：{b}）" := Tree.usedIn w n b
reading_phrase srdTouches (t : Tree.ScopeTable) (a : Tree.RawAction) : "操作{a}が、{t}の列を消すか、名前を変えるか、別の型にするとき、その列と、別の型にするだけかどうか" note "ほかの操作では値なし。" := t.touches a
reading_phrase srdBorrowed (t : Tree.ScopeTable) (l : List Tree.RawAction) : "{t}がスクリプトの外から引き継いだ分割とクラスタ化について、列を変える操作{l}のために、後で確かめるもの" := t.borrowed l
reading_phrase srdRoundingTail (n : String) : "テーブル{n}の列の丸め方を外部で確かめる文の、列の名前の後" := Tree.roundingTail n
reading_phrase srdHolds (t : Tree.ScopeTable) (a : Tree.RawAction) : "操作{a}が消すか、名前を変えるか、別の型にする列で、{t}の分割かクラスタ化に使われていると分かるもの" note "無ければ値なし。" := t.holds a
reading_phrase srdKeepsSplit (t : Tree.ScopeTable) (l : List Tree.RawAction) : "操作{l}が、{t}の分割かクラスタ化に使われた列を変えないことの検査" := t.keepsSplit l
reading_phrase srdNamesIn (m : Proto.Msg) : "{m}の中に書かれた、列などの名前" := Tree.namesIn m
reading_phrase srdFilterWritten (os : List Tree.RawOption) : "設定{os}に書かれた、パーティションの列での絞り込みを求めるか" note "書かれていなければ値なし。" := Tree.filterWritten os
reading_phrase srdBegan (s : Tree.Scope) (n : String) (os : List Tree.RawOption) : "{s}で、設定{os}のテーブル{n}を作り始めるときに見えるもの" := s.began n os
reading_phrase srdReplaces (s : Tree.Scope) (a : Bool) (n : String) (w : Option Tree.SplitForm) : "{s}にあるテーブル{n}を、分割とクラスタ化が{w}のテーブルに置き換えられることの検査（同じことを求める文か：{a}）" := s.replaces a n w
reading_phrase srdReplacing (s : Tree.Scope) (a : Bool) (b : Bool) (n : String) (w : Option Tree.SplitForm) : "{s}に、文が、始まるときに在るかもしれないテーブル{n}に求める、分割とクラスタ化{w}を加えたもの（同じことを求める文か：{a}、一時テーブルか：{b}）"
  note "一時テーブルと、スクリプトが作ったか消したテーブルについては、加えない。" := s.replacing a b n w
reading_phrase srdScopeReplaced (s : Tree.Scope) : "{s}の、始まるときに在るかもしれないまま CREATE OR REPLACE TABLE で置き換えるテーブルと、文が求める分割とクラスタ化の一覧" := s.replaced
reading_phrase srdCreateTemp (x : String) : "語{x}が表す、一時テーブルかどうか" note "知らない語なら断る理由。" := Tree.createTemp x
reading_phrase srdCreateMode (x : String) : "語{x}が表す、テーブルの作り方" note "知らない語なら断る理由。" := Tree.createMode x
reading_phrase srdUnnumbered (m : Proto.Msg) : "{m}から、列の番号とテーブルの名前を除いたもの" := Tree.unnumbered m
reading_phrase srdSplitReason (t : Tree.ScopeTable) (w : Option Tree.SplitForm) : "{t}を、分割とクラスタ化が{w}であるテーブルで置き換えることを断る理由" note "同じだと分かっていれば値なし。" := Tree.splitReason t w
reading_phrase srdScopeTableEven (t : Tree.ScopeTable) : "{t}に書かれた既定の丸め方が、ちょうど中間の値を偶数の側へ丸めるものかどうか" note "書かれていなければ値なし。" := t.even
reading_phrase srdScopeTableFiltered (t : Tree.ScopeTable) : "{t}のテーブルが、パーティションの条件を求める設定を持つかどうか（引き継いで、分からなければ、値なし）" := t.filtered
reading_phrase srdScopeTableExpires (t : Tree.ScopeTable) : "{t}のテーブルが、期限を付けて作られたかどうか" := t.expires
reading_phrase srdFilterNote (n : String) : "テーブル{n}がパーティションの条件を求めることについて、外部で確認する文章" := Tree.filterNote n
reading_phrase srdSetsExpiry (os : List Tree.RawOption) : "新しいテーブルのオプション{os}に、期限があるかどうか" := Tree.setsExpiry os
reading_noun srdDefault : "列の既定の値" note "文が値を与えない列に入る値について、分かっていること。" := Tree.Default
reading_phrase srdDefaultNone : "既定の値が無いこと" note "NULL が入る。" := Tree.Default.none
reading_phrase srdDefaultExpr (k : Tree.Kept) (e : Tree.Expr) : "既定の値の式{e}（書かれた式の写し：{k}）" := Tree.Default.expr k e
reading_phrase srdDefaultUnknown (w : String) : "分からない既定の値（理由：{w}）" := Tree.Default.unknown w
reading_phrase srdDefaultKeptBy (a b : Tree.Default) : "{a}について分かっていることが、{b}でも同じかどうか" note "前のものが分からないなら、いつも真。式は、書かれたとおりに比べる。" := a.keptBy b
reading_phrase srdInitial (t : Tree.ScopeTable) (i : Nat) : "{t}の、位置 {i}（先頭が位置 0）の列の既定の値" := t.initial i
reading_phrase srdDifference (a b : Tree.ScopeTable) : "{a}で分かっている既定の値が{b}で違う、最初の列の名前（無ければ値なし）" note "2 つのテーブルの列が違うときは、比べずに値なし。" := a.difference b
reading_phrase srdScopeTableLimited (t : Tree.ScopeTable) : "{t}の、制限のある列の名前とその制限の並び" note "制限の無い列は含まない。" := t.limited
reading_phrase srdLimitTexts (t : Tree.ScopeTable) : "{t}の、制限のある列を、制限とともに書いた文字列の一覧" := t.limitTexts
reading_phrase srdMakes (c : Tree.Command) : "文{c}が作るテーブルの名前と、列名と型の並びの組（テーブルを作らない文なら値なし）" := c.makes?
reading_phrase srdColumnsWithin (types : Bool) (a b : List (String × Tree.Ty)) : "{a}のどの列も、同じ名前の列として{b}に在るかどうか（型も比べるか：{types}）"
  note "名前は、大文字と小文字を区別する。" := Tree.columnsWithin types a b
reading_phrase srdSameColumns (types : Bool) (a b : List (String × Tree.Ty)) : "{a}と{b}の列が、互いに過不足なく同じかどうか（型も比べるか：{types}）"
  note "名前は、大文字と小文字を区別する。順序は比べない。" := Tree.sameColumns types a b
reading_noun srdScopeVar : "スクリプトの変数" note "DECLARE で宣言した変数。値は、1 行 1 列のテーブルとして持つ。" := Tree.ScopeVar
reading_phrase srdScopeVarName (v : Tree.ScopeVar) : "{v}の書かれた名前" := v.name
reading_phrase srdScopeVarType (v : Tree.ScopeVar) : "{v}の、宣言か最初の値から決まった型" := v.type
reading_phrase srdScopeVarTable (v : Tree.ScopeVar) : "{v}の値を持つテーブルの名前" := v.table
reading_phrase srdScopeVarMk (n : String) (t : Tree.Ty) (s : String) : "名前：{n}、型：{t}、値を持つテーブル：{s}からなるスクリプトの変数" := Tree.ScopeVar.mk n t s
reading_noun srdScope : "文から見える範囲" note "スクリプトのある文の前に、書いてよいテーブル、消したテーブル、変数、関数、ジョブの番号と、モデルの外で確認すること。" := Tree.Scope
reading_phrase srdScopeTarget (s : Tree.Scope) : "{s}の対象テーブルの名前" := s.target
reading_phrase srdScopeTables (s : Tree.Scope) : "{s}の書き込み可能なテーブルの一覧" note "いまあるものだけ。最初は、対象が既にあるときの対象と、前後の文が書く、前からあるほかのテーブル。" := s.tables
reading_phrase srdScopeDropped (s : Tree.Scope) : "{s}にある、スクリプトが消したテーブルの名前の一覧" := s.dropped
reading_phrase srdScopeVars (s : Tree.Scope) : "{s}の変数の一覧" := s.vars
reading_phrase srdScopeFuns (s : Tree.Scope) : "{s}のスクリプトの関数の一覧" := s.funs
reading_phrase srdScopeJob (s : Tree.Scope) : "{s}のジョブの番号" := s.job
reading_phrase srdScopeNotes (s : Tree.Scope) : "{s}の外部で確認する事項" note "行も列も変えないので読み飛ばした文が成功することなど。" := s.notes
reading_phrase srdScopeCopied (s : Tree.Scope) : "{s}の、LIKE、COPY、CLONE の元になった、スクリプトの外のテーブルの名前の一覧" := s.copied
reading_phrase srdScopeUnsettled (s : Tree.Scope) : "{s}の、契約の効果で置き換えた処理のうち、いまのジョブの最後の SET @@time_zone の後のものの名前の一覧" := s.unsettled
reading_phrase srdScopeMk (t : String) (ts : List Tree.ScopeTable) (ds : List String) (vs : List Tree.ScopeVar) (fs : List Tree.ScopeFun) (gs : List String) (j : Nat) (ns es cs : List String) (w : Option (List Tree.NowKind)) (un : Option (List Tree.Saved)) (fd : List String) (z : Option Tree.ZoneSet) (us : List String) (co : List (String × String × Option Tree.BodyNames)) (as : List Tree.Taken) (ks : List (String × String)) (rp : List (String × Option Tree.SplitForm)) (aw : Option Tree.RoundRow) (ps an ut : List String) (te : List Tree.ScopeTemplate) (kf : List (String × Tree.KeyFact)) :
    "対象：{t}、書き込み可能なテーブル：{ts}、消したテーブル：{ds}、変数：{vs}、スクリプトの関数：{fs}、これまでに作られた関数の名前：{gs}、ジョブの番号：{j}、外部で確認する事項：{ns}、前のジョブとともに消えた一時テーブル：{es}、写しの元になった外のテーブル：{cs}、開いているトランザクションで使った時刻の種類：{w}、ROLLBACK が元に戻すテーブル：{un}、文が分割の期限を設定したテーブル：{fd}、スクリプトが決めた既定のタイムゾーン：{z}、UTC で計算した定数の残る関数：{us}、作られた関数とその文と本体の名前：{co}、引き継ぐものがスクリプトから分からない写しの元：{as}、GRANT と ALTER の対象と種類：{ks}、始まるときに在るかもしれないまま置き換えるテーブル：{rp}、次の文が変数に入れる FOR の行：{aw}、これまでに作られた手続きの名前：{ps}、契約の効果で置き換えた処理の名前：{an}、そのうち既定のタイムゾーンを変えたかもしれないもの：{ut}、解析器が本体を展開する関数：{te}、主キーと外部キーについて分かっていること：{kf}からなる、文から見える範囲"
  := Tree.Scope.mk t ts ds vs fs gs j ns es cs w un fd z us co as ks rp aw ps an ut te kf
reading_phrase srdScopeCodes (s : Tree.Scope) : "{s}の、作られた関数の名前と、それを作った文と、本体に書かれた名前の一覧" := s.codes
reading_phrase srdItemTable (n : String) : "本体を読まない表関数{n}を作る文という種類" := Tree.ItemKind.tableFunction n
reading_phrase srdScopeKeys (s : Tree.Scope) : "{s}の、主キーと外部キーについて分かっていることの一覧" := s.keys
reading_noun srKeyFact : "テーブルのキーについて分かること" := Tree.KeyFact
reading_phrase srKeyFresh : "新しく作られ、キーは無い" := Tree.KeyFact.fresh
reading_phrase srKeyUnsure : "前から在ったかもしれず、キーは分からない" := Tree.KeyFact.unsure
reading_phrase srKeyTook (t : String) : "テーブル{t}をもとに LIKE、COPY、CLONE で作られ、キーを引き継ぐ" := Tree.KeyFact.took t
reading_phrase srForeignFault (n t : String) : "テーブル{n}の外部キーが、名前だけを見てテーブル{t}を指せない理由（指せれば値なし）" := Tree.foreignFault? n t
reading_phrase srKeyKnown (k : Option String) (cs : Option (List String)) : "キー{k}（値なしは主キー）の列：{cs}（値なしは、そのキーが無い）" := Tree.KeyFact.key k cs
reading_phrase srKeyRefers (t : String) (ps : List Int) (ts : List (Option Core.SqlType)) (cs : Option (List (String × Option Core.SqlType))) : "型が{ts}の列の外部キーが、テーブル{t}（列：{cs}）の番号{ps}の列を指す" := Tree.KeyFact.refers t ps ts cs
reading_phrase srKeyTouched (c : String) (ks : List (Option String)) : "前の実行のキーが残りうるときに、列{c}を変えた（無いと分かっていたキー：{ks}）" := Tree.KeyFact.touched c ks
reading_phrase srHasKey (t : String) (k : Option String) (l : List (String × Tree.KeyFact)) : "{l}から分かる、テーブル{t}にキー{k}（値なしは主キー）が在るかどうか（分からなければ値なし）" := Tree.hasKey? t k l
reading_phrase srKnowsKeys (t : String) (l : List (String × Tree.KeyFact)) : "{l}から、テーブル{t}のキーがすべて分かるかどうか" := Tree.knowsKeys t l
reading_noun srRawKey : "宣言されたキーの写し" := Tree.RawKey
reading_phrase srActAddKey (q : Option Bool) (k : Tree.RawKey) (t : Option Tree.RawLike) : "キー{k}の宣言を加える操作（IF NOT EXISTS：{q}、テーブル：{t}）" := Tree.RawAction.addKey q k t
reading_phrase srActDropKey (q : Option Bool) (n : Option String) : "キー{n}（値なしは主キー）の宣言を消す操作（IF EXISTS：{q}）" := Tree.RawAction.dropKey q n
reading_phrase srActIsKey (a : Tree.RawAction) : "{a}が、キーの宣言についての操作かどうか" := a.keys
reading_phrase srActKeyText (b : Bool) (a : Tree.RawAction) : "キーの宣言についての操作{a}を書いたもの（全部を書くか：{b}、ほかの操作では値なし）" := a.keyText b
reading_phrase srConstraintNotes (n : String) (as : List Tree.RawAction) : "{as}がテーブル{n}に加えるキーについて、外で確かめることの文の一覧" := Tree.constraintNotes n as
reading_phrase srKeyColumns (k : Tree.RawKey) : "{k}の列の名前" := k.columns
reading_phrase srKeyPlain (k : Tree.RawKey) : "{k}が、強制しないと書かれただけのキーかどうか" := k.plain
reading_phrase srKeyStep (n : String) (cs : List (String × Option Core.SqlType)) (f : String → Option (List (String × Option Core.SqlType))) (l : List (String × Tree.KeyFact)) (a : Tree.RawAction) :
    "操作{a}の後で、テーブル{n}（列：{cs}）のキーについて分かっていること（前：{l}、見えるテーブルの列：{f}）" := Tree.keyStep n cs f l a
reading_phrase srKeyColumnFault (cs : List (String × Option Core.SqlType)) (ks : List String) : "列が{cs}のテーブルで、列の並び{ks}をキーにできない理由（できれば値なし）" := Tree.keyColumnFault? cs ks
reading_phrase srRekeyed (s : Tree.Scope) (v g : Bool) (n : String) (as : List Tree.RawAction) : "{s}のもとで、操作{as}の後に、{n}のキーについて分かっていること（ビューか：{v}、無いと分かっているか：{g}）" := s.rekeyed v g n as
reading_noun srKeyMark : "宣言されたキーを確かめるノードの名前の終わり" := Tree.keyMark
reading_noun srKeyColumnName : "宣言されたキーを確かめる条件の値の、列の名前" := Tree.keyColumn
reading_phrase srNoneBreaks (q : Tree.Scan) : "問い合わせ{q}に行が無いことを確かめる文" := Tree.noneBreaks q
reading_phrase srColumnsFrom (b : Nat) (cs : List (String × Option Tree.Ty)) : "列{cs}のうち値の意味を持つものの、番号と、番号に{b}を足した識別子の列" := Tree.columnsFrom b cs
reading_phrase srRefBreaks (t : String) (cs : List (String × Option Tree.Ty)) (ks : List Nat) (p : String) (ds : List (String × Option Tree.Ty)) (ps : List Nat) :
    "列が{cs}のテーブル{t}の行のうち、番号が{ks}の列の値が、列が{ds}のテーブル{p}のどの行の番号{ps}の列にも無いものの問い合わせ" := Tree.refBreaks t cs ks p ds ps
reading_phrase srColumnsSeen (s : Tree.Scope) (n : String) : "{s}から見えるテーブル{n}の列（見えなければ値なし）" := s.columns? n
reading_phrase srScopeSeen (s : Tree.Scope) : "{s}の、宣言された依存先のテーブルとその列" := s.seen
reading_phrase srScopeGiven (s : Tree.Scope) : "{s}の、契約の述べる処理が書き、代わりの文をまだ読んでいないテーブル" := s.given
reading_phrase srScopeWrote (s : Tree.Scope) : "{s}の、契約の述べる同じ処理が書き、代わりの文をもう読んだテーブル" := s.wrote
reading_phrase srHasColumns (t : Tree.ScopeTable) (ks : List String) : "テーブル{t}に、名前が{ks}の列がすべて在るかどうか" := t.hasColumns ks
reading_phrase srLastChecks (s : Tree.Scope) (l : List (String × TableKey)) : "{s}で、ほかの要素が宣言するキー{l}を最後に確かめる文の一覧" := s.lastChecks l
reading_phrase srScopeOwed (s : Tree.Scope) : "{s}の、ツールが設定から対象に書く外部キー" := s.owed
reading_noun srSurroundings : "文が、対象のほかのテーブルについて見るもの" := Tree.Surroundings
reading_phrase srSurroundingsMk (w : List Tree.ScopeTable) (s : List (String × List (String × Option Tree.Ty))) (o : List (List String × String × List Int × List (Option Core.SqlType) × Option (List (String × Option Core.SqlType)))) (k : List (String × TableKey)) (l : List String) (b : List Tree.Opening) (y : List (String × TableKey)) (r : Bool) :
    "書いてよい前からあるテーブル：{w}、依存先の列：{s}、ツールが設定から書く外部キー：{o}、前から在るかもしれないキー：{k}、必ず在るほかのノードのテーブル：{l}、前までの実行が残した内容を読むテーブル：{b}、文のどの間にも現れうるキー：{y}、複製のジョブが対象の分割を置き換えるか：{r}" := Tree.Surroundings.mk w s o k l b y r
reading_phrase srSurroundingsReplacing (x : Tree.Surroundings) : "{x}で、複製のジョブが、前から在る対象の分割を置き換えるかどうか" := x.replacing
reading_phrase srSurroundingsWrites (x : Tree.Surroundings) : "{x}の、文が書いてよい前からあるテーブル" := x.writes
reading_phrase srSurroundingsSeen (x : Tree.Surroundings) : "{x}の、依存先のテーブルとその列" := x.seen
reading_phrase srSurroundingsKnown (x : Tree.Surroundings) : "{x}の、最初の文の前から在るかもしれないキーとそのテーブル" := x.known
reading_phrase srScopeKnown (s : Tree.Scope) : "{s}の、最初の文の前から在るかもしれないキーとそのテーブル" := s.known
reading_phrase srKeysOf (known : List (String × TableKey)) (ends : Bool) (t : String) (gone : List (Option String)) (over : List String) (l : List (String × Tree.KeyFact)) :
    "{l}から分かる、テーブル{t}に在りうるキー（前からのもの：{known}、消したキー：{gone}、作り直したテーブル：{over}、作り直しで外部キーがなくなるとする：{ends}）" := Tree.keysOf known ends t gone over l
reading_phrase srSurroundingsOwed (x : Tree.Surroundings) : "{x}の、ツールが設定から書く外部キー" := x.owed
reading_phrase srKeyBreaks (t : String) (cs : List (String × Option Tree.Ty)) (ks : List Nat) : "列が{cs}のテーブル{t}の、番号が{ks}の列が主キーでないことを示す行の問い合わせ" := Tree.keyBreaks t cs ks
reading_phrase srKeyChecks (s s' : Tree.Scope) (cs : List Tree.Command) : "{s}から{s'}への文{cs}の後に、宣言されたキーを確かめる文の一覧" := s.keyChecks s' cs
reading_phrase srMadeKeys (s : Tree.Scope) (c : Tree.RawTable) : "{s}のもとで、CREATE TABLE の文{c}の後に、キーについて分かっていること" := s.madeKeys c
reading_phrase srdScopeTemplates (s : Tree.Scope) : "{s}の、解析器が本体を展開するスクリプトの関数の一覧" := s.templates
reading_phrase srdScopeReadables (s : Tree.Scope) : "{s}の、本体を読む関数の一覧" note "呼び出しを仕様の規則で置き換える関数と、解析器が本体を展開する関数。" := s.readables
reading_phrase srdScopeCallable (s : Tree.Scope) : "{s}の、本体を読む関数の名前の一覧" := s.callable
reading_phrase srdScopeStart (t : String) (o : Option Tree.ScopeTable) (r : Tree.Surroundings) :
    "対象が{t}のスクリプトの、最初の文から見える範囲（既にある対象について分かっていること：{o}、ほかのテーブル：{r}）" := Tree.Scope.start t o r
reading_phrase srThereNotes (t : Tree.ScopeTable) : "前からあって文が書いてよいほかのテーブル{t}について、外で確かめることの文の一覧" := t.thereNotes
reading_phrase srColumnsText (cs : List (String × Tree.Ty)) : "列{cs}の名前と型を並べた文字列" := Tree.columnsText cs
reading_phrase srUnlikeNotes (s : Tree.Scope) (c : Tree.Command) : "{s}で前から在るとしたテーブルを、文{c}が、宣言と違う列で作ることについての記録" := s.unlikeNotes c
reading_phrase srdNextJob (s : Tree.Scope) : "{s}のジョブが終わり、次のジョブの最初の文から見える範囲" note "変数、一時的な関数、一時テーブルは無くなり、ほかのテーブルと関数は残る。" := s.nextJob
reading_phrase srdTableOf (s : Tree.Scope) (n : String) : "{s}にある、名前{n}の書き込み可能なテーブル（無ければ値なし）" := s.table? n
reading_phrase srdVarOf (s : Tree.Scope) (n : String) : "{s}にある、名前{n}の変数（無ければ値なし）" note "大文字と小文字は区別しない。" := s.var? n
reading_phrase srdVarTable (s : Tree.Scope) (n : String) : "{s}のジョブで、変数{n}の値を持たせるテーブルの名前" note "@ で始まり、ジョブの番号を含む。実際のテーブルの名前とは重ならない。" := s.varTable n
reading_phrase srdWithTable (s : Tree.Scope) (t : Tree.ScopeTable) : "{s}に、作られた{t}を加えたもの" note "同じ名前の古い記録は置き換え、消したテーブルの一覧からもその名前を除く。" := s.withTable t
reading_phrase srdWithout (s : Tree.Scope) (n : String) : "{s}から、消されたテーブル{n}を除いたもの" note "消したテーブルの一覧に、その名前を加える。" := s.without n
reading_phrase srdScopeNames (s : Tree.Scope) (b : String) : "{s}の対象について、スクリプトの前に分かっていること（対象の前の内容を持つテーブル：{b}）" := s.names b

/-! ### The request for a statement -/

reading_phrase srdKinds : "スクリプトの解析で許す文の種類の一覧" := Tree.scriptKinds
reading_phrase srdSettings (c : Analyzer.Settings) : "{c}の、許す文の種類だけをスクリプト用に替えた解析の設定" := Tree.scriptSettings c
reading_phrase srdAddField (f : String) (vs : List Proto.Val) (fs : List (String × List Proto.Val)) : "メッセージの項目の並び{fs}の、項目{f}の値の後ろに{vs}を加えたもの"
  note "その項目が無ければ、最後に作る。加える値も無ければ、元のまま。" := Tree.addField f vs fs
reading_phrase srdCatalogWith (f : String) (t : Proto.Msg) (p : List String) (c : Proto.Msg) : "カタログ{c}の中の、場所{p}の項目{f}に{t}を加えたもの" note "その場所のカタログが無ければ作る。" := Tree.catalogWith f t p c
reading_phrase srdCatalog (s : Tree.Scope) (c : Proto.Msg) : "カタログ{c}に、{s}のテーブルと変数とスクリプトの関数を加えたもの" := s.catalog c
reading_phrase srdExtend (s : Tree.Scope) (m : Proto.Msg) : "解析の要求{m}のカタログに、{s}のテーブルと変数とスクリプトの関数を加えた要求" := s.extend m

/-! ### Variables are tables -/

reading_phrase srdConstantOf (s : Tree.Scope) (m : Proto.Msg) : "解析器の答えの式{m}が読む、{s}の変数（変数を読む式でなければ値なし）" := s.constant? m
reading_phrase srdVarCol (v : Tree.ScopeVar) (i : Nat) : "{v}の値を持つテーブルの、番号{i}を付けた列" := v.col i
reading_phrase srdVarSubquery (v : Tree.ScopeVar) (i : Nat) : "{v}の値を、その値を持つテーブルから番号{i}の列として読む副問い合わせ" := v.subquery i
reading_phrase srdReadsOf (s : Tree.Scope) (vs : List Proto.Val) : "{s}の変数のうち、{vs}が副問い合わせの外で読むもの" := s.readsOf vs
reading_phrase srdLoad (s : Tree.Scope) (vs : List Proto.Val) : "{vs}の中の、{s}の変数を読む所と副問い合わせの数" note "走査の中にあるものは数えない。同じ変数でも、読む所ごとに数える。" := s.load vs
reading_phrase srdColumnsOf (n : Nat) (m : Proto.Msg) : "解析器の答えの走査{m}が渡す列を、答えに書かれたまま並べたもの（中をたどる深さの上限：{n}）" note "上限までに列の一覧に着かなければ空。" := Tree.columnsOf n m
reading_phrase srdAddVariables (m : Proto.Msg) (vs : List (Tree.ScopeVar × Nat)) (n : Nat) : "解析器の答えの走査{m}の行に、変数{vs}の値を 1 つずつ、別の射影で足したもの（副問い合わせの列に使う最初の番号：{n}）"
  note "走査の行は変わらず、列だけが増える。結合を使わないので、行が落ちることがない。" := Tree.addVariables m vs n
reading_phrase srdRowFields (t : String) : "解析器での種類が{t}の走査の、行ごとに計算する式の項目の名前と、変数のテーブルを結合する入力の項目の名前（定めていなければ値なし）"
  note "定めてあるのは、絞り込み、射影、集計、結合。結合では、左の入力に結合する。" := Tree.rowFields t
reading_phrase srdRefsIn (s : Tree.Scope) (f : String × List Proto.Val → Bool) (n : Nat) (fs : List (String × List Proto.Val)) :
    "項目{fs}のうち{f}が真を返すものの中の、{s}の変数を読む式を、変数のテーブルの列を読む式に置き換えたものと、読む変数とその列の番号（最初に使う番号：{n}）"
  note "走査の中にある式は置き換えない。" := s.refsIn f n fs
reading_phrase srdJoinReads (s : Tree.Scope) (n : Nat) (m : Proto.Msg) :
    "走査{m}の式が{s}の変数を並べて読むとき、変数の値を走査の入力の行に足したものと、次に使う列の番号（最初に使う番号：{n}）"
  note "結合の条件では変数を 1 か所でも読むとき、ほかの式では変数を 2 か所以上で読むか副問い合わせと並べて読むときに足す。同じ変数を 2 か所で読むときも含む。それ以外は元のまま。" := s.addReads n m
reading_phrase srdOwnRow (s : Tree.Scope) (f : Bool) (n : Nat) (m : Proto.Msg) :
    "式{m}が{s}の変数を 2 か所以上で読むか、副問い合わせと並べて読むとき、その式を 1 行の副問い合わせに包んだもの（STRUCT のフィールドの式ごとに包むか：{f}、出力の列の番号：{n}、そうでなければ値なし）" note "式の値は変わらない。式の型が答えから分からないときも、値なし。" := s.ownRow f n m
reading_phrase srdOwnRows (s : Tree.Scope) (f : Bool) (n : Nat) (m : Proto.Msg) :
    "FROM の無い SELECT か ASSERT の文{m}で、{s}の変数を並べて読む式を 1 行の副問い合わせに包んだものと、次に使う列の番号（STRUCT のフィールドの式ごとに包むか：{f}、最初に使う番号：{n}）" note "包むのは、変数を 2 か所以上で読むか、副問い合わせと並べて読む式。ほかの文は元のまま。" := s.ownRows f n m
reading_phrase srdStmtFields (m : Proto.Msg) : "文{m}の項目が、テーブルの行ごとに計算する式の項目かどうかを答える関数"
  note "MERGE では、テーブルとソースの行の組ごとの条件。INSERT では、VALUES の行。そのほかの種類の文には、当たる項目が無い。" := Tree.stmtFields m
reading_phrase srdStmtFieldsAt (m : Proto.Msg) (x : String × List Proto.Val) : "文{m}の項目{x}が、テーブルの行ごとに計算する式の項目かどうか" := Tree.stmtFields m x
reading_phrase srdWithoutConstants (s : Tree.Scope) (b f : Bool) (m : Proto.Msg) :
    "文{m}の、{s}の変数を読む式を、変数のテーブルを読む式に置き換えたものと、文のソースの行に値を足す変数のテーブルの列と名前（項目を 1 つずつ書き直すか：{b}、STRUCT のフィールドの式ごとに包むか：{f}）" note "どの変数のテーブルもちょうど 1 行なので、式の値は変わらない。" := s.withoutConstants b f m
reading_phrase srdReadable (s : Tree.Scope) (b f : Bool) (m : Proto.Msg) :
    "解析器の答え{m}の、{s}のスクリプトの関数の呼び出しを関数の本体に、変数を読む式を変数のテーブルを読む式に置き換えたものと、文のソースの行に値を足す変数のテーブルの列と名前（項目を 1 つずつ書き直すか：{b}、STRUCT のフィールドの式ごとに包むか：{f}）" := s.readable b f m

/-! ### An answer as it was read -/

reading_noun srdRawTarget : "書き込み先の写し" note "解析器の答えのまま写したもの。走査が渡す列、テーブル名、列の位置、別名。" := Tree.RawTarget
reading_noun srdRawClause : "MERGE の句の写し" note "解析器の答えのまま写したもの。行の対応の区分、条件、操作、INSERT の列と新しい行の値、UPDATE の列と値。" := Tree.RawClause
reading_noun srdRawValue : "列に書く値の写し" note "DEFAULT（列の型を伴う）か、式。" := Tree.RawValue
reading_phrase srdValueType (v : Tree.RawValue) : "列に書く値{v}の型" := Tree.valueType v
reading_noun srdRawDefault : "既定の値の写し" note "書かれたものの写しと、読み取った既定の値。" := Tree.RawDefault
reading_noun srdRawLike : "LIKE の元のテーブルの写し" note "名前、カタログでの番号、完全な名前。LIKE が無ければ、どれも書かれていない。" := Tree.RawLike
reading_phrase srdLikeName (l : Option Tree.RawLike) : "{l}が表す LIKE の元のテーブルの名前（LIKE が無ければ値なし、答えが整合しなければ断る理由）" := Tree.likeName l
reading_noun srdRawOption : "OPTIONS の設定の写し" note "解析器の答えのまま写したもの。設定の名前と、書かれた値の式。" := Tree.RawOption
reading_noun srdRawAction : "ALTER の操作の写し" note "設定、または、列を加える、消す、名前や型や既定の値を変える、NOT NULL を外す操作。" := Tree.RawAction
reading_phrase srdActOptions (os : List Tree.RawOption) : "設定{os}を付ける操作" := Tree.RawAction.options os
reading_phrase srdActColumnOptions (q : Option Bool) (c : String) (os : List Tree.RawOption) : "列{c}に設定{os}を付ける操作（IF EXISTS：{q}）" := Tree.RawAction.columnOptions q c os
reading_phrase srdActAdd (q : Option Bool) (c : Tree.RawColumn) : "列{c}を加える操作（IF NOT EXISTS：{q}）" := Tree.RawAction.add q c
reading_phrase srdActDrop (q : Option Bool) (c : String) : "列{c}を消す操作（IF EXISTS：{q}）" := Tree.RawAction.drop q c
reading_phrase srdActRename (q : Option Bool) (c n : String) : "列{c}の名前を{n}に変える操作（IF EXISTS：{q}）" := Tree.RawAction.rename q c n
reading_phrase srdActRetype (q : Option Bool) (c : String) (t : Tree.Ty) (p : Option Tree.RawParameters) (n : Option (Option Bool × Option Tree.RawParameters)) :
    "列{c}の型を{t}に変える操作（長さ：{p}、型とともに書かれた指定：{n}、IF EXISTS：{q}）" := Tree.RawAction.retype q c t p n
reading_phrase srdActDropRequired (q : Option Bool) (c : String) : "列{c}の NOT NULL を外す操作（IF EXISTS：{q}）" := Tree.RawAction.dropRequired q c
reading_phrase srdActSetDefault (q : Option Bool) (c : String) (d : Tree.RawDefault) : "列{c}の既定の値を{d}にする操作（IF EXISTS：{q}）" := Tree.RawAction.setDefault q c d
reading_phrase srdActDropDefault (q : Option Bool) (c : String) : "列{c}の既定の値を消す操作（IF EXISTS：{q}）" := Tree.RawAction.dropDefault q c
reading_noun srdRawAlter : "ALTER の内容の写し" note "対象の名前、操作の一覧、IF EXISTS の指定。" := Tree.RawAlter
reading_noun srdRawGrant : "GRANT か REVOKE の内容の写し" note "権限の一覧、対象の種類、対象の名前、相手の一覧。" := Tree.RawGrant
reading_noun srdRawParameters : "列の型に添えた数の写し" note "STRING(L) と BYTES(L) の L、NUMERIC(P, S) と BIGNUMERIC(P, S) の P と S。書かれていなければ値なし。" := Tree.RawParameters
reading_noun srdRawColumn : "新しいテーブルの列の写し" note "列名、型、NOT NULL と長さの指定、列の番号、既定の値。" := Tree.RawColumn
reading_noun srdRawCreate : "CREATE TABLE の問い合わせ以外の写し" note "テーブルの名前、一時テーブルかどうか、同じ名前のテーブルがあるときの働き、OPTIONS、列、LIKE の元のテーブル、主キー。" := Tree.RawCreate
reading_noun srdRawTable : "CREATE TABLE の写し" note "テーブルの宣言、CLONE と COPY の元、分割と並び替えの指定、AS の後の問い合わせ（書かれていなければ値なし）。" := Tree.RawTable
reading_noun srdRawFunction : "CREATE FUNCTION の写し" note "名前、一時関数かどうか、戻り値の型、引数の名前、シグネチャ、言語、本体など。" := Tree.RawFunction
reading_noun srdRawStmt : "スクリプトの文の写し" note "解析器の答えを読んで、そのまま写した文。文の意味に使わない項目も残す。" := Tree.RawStmt
reading_phrase srdRawQuery (q : Tree.Stmt) : "問い合わせの文{q}の写し" := Tree.RawStmt.query q
reading_phrase srdRawInsert (t : Tree.RawTarget) (m : String) (cs : List Tree.Col) (q : Option Tree.Scan) (os : List Tree.Col) (rs : List (List Tree.RawValue)) (as : List String) :
    "{t}への INSERT の写し（重複の扱い：{m}、列：{cs}、問い合わせ：{q}、問い合わせの出力の列：{os}、VALUES の行：{rs}、列の読み書きの記録：{as}）" := Tree.RawStmt.insert t m cs q os rs as
reading_phrase srdRawUpdate (t : Tree.RawTarget) (as : List String) (c : Tree.Expr) (us : List (Tree.Expr × Tree.RawValue)) (q : Option Tree.Scan) :
    "{t}の UPDATE の写し（列の読み書きの記録：{as}、WHERE の条件：{c}、列と新しい値：{us}、FROM：{q}）" := Tree.RawStmt.update t as c us q
reading_phrase srdRawDelete (t : Tree.RawTarget) (as : List String) (c : Tree.Expr) : "{t}からの DELETE の写し（列の読み書きの記録：{as}、WHERE の条件：{c}）" := Tree.RawStmt.delete t as c
reading_phrase srdRawMerge (t : Tree.RawTarget) (as : List String) (q : Tree.Scan) (c : Tree.Expr) (ws : List Tree.RawClause) :
    "{t}への MERGE の写し（列の読み書きの記録：{as}、ソース：{q}、ON の条件：{c}、句：{ws}）" := Tree.RawStmt.merge t as q c ws
reading_phrase srdRawTruncate (t : Tree.RawTarget) : "{t}の TRUNCATE の写し" := Tree.RawStmt.truncate t
reading_phrase srdRawStmtCreate (c : Tree.RawTable) : "テーブルを作る文の写し（{c}）" := Tree.RawStmt.create c
reading_phrase srdRawStmtFunction (f : Tree.RawFunction) : "関数を作る文の写し（{f}）" := Tree.RawStmt.function f
reading_phrase srdRawDrop (o : String) (b : Option Bool) (p : List String) (m : Option Unit) : "種類{o}の対象{p}を消す DROP の写し（IF EXISTS：{b}、消し方の指定：{m}）" := Tree.RawStmt.drop o b p m
reading_phrase srdRawAssert (e : Tree.Expr) (d : Option String) : "条件{e}の ASSERT の写し（説明：{d}）" := Tree.RawStmt.assert e d
reading_phrase srdRawAccess (b : Bool) (g : Tree.RawGrant) : "権限の文の写し（REVOKE か：{b}、内容：{g}）" note "REVOKE でなければ GRANT。" := Tree.RawStmt.access b g
reading_phrase srdRawStmtAlter (b : Bool) (a : Tree.RawAlter) : "ALTER の文の写し（ビューか：{b}、内容：{a}）" note "ビューでなければテーブル。" := Tree.RawStmt.alter b a
reading_phrase srdRawOptions (p : List String) (os : List Tree.RawOption) (b : Option Bool) :
    "テーブル{p}に設定{os}を付ける ALTER TABLE SET OPTIONS の写し（IF EXISTS：{b}）" := Tree.RawStmt.options p os b
reading_phrase srdRawRule (e : Tree.Env) : "{e}のもとで、スクリプトの文についての解析器の答えを、読み、書き戻す規則" := Tree.rawRule e
reading_phrase srdRawRuleParse (e : Tree.Env) (m : Proto.Msg) : "{e}のもとで、解析器の答え{m}をスクリプトの文として写した結果（文の写しか、断る理由）" := (Tree.rawRule e).parse m
reading_phrase srdRawRuleWrite (e : Tree.Env) (r : Tree.RawStmt) : "{e}のもとで、スクリプトの文の写し{r}を、解析器の答えの形に書き戻したもの" := (Tree.rawRule e).write r
reading_phrase srdRawTag (r : Tree.RawStmt) : "{r}の種類を表す、解析器の答えの項目の名前" := Tree.rawTag r
reading_phrase srdItemRaw (e : Tree.Env) (s : Tree.Scope) (i : Tree.Script.Item) (m : Proto.Msg) :
    "{e}と{s}のもとで、文{i}についての解析器の答え{m}を写した結果（文の写しと、ソースの行に値を足す変数のテーブルか、断る理由）" := Tree.Script.Item.raw e s i m

/-! ### From the answer to the statements of the model -/

reading_phrase srdNotCovered {α : Type} (w f e : String) : "{w}の{f}が対応範囲の外だという断り（受け付けるもの：{e}）" := (Tree.notCovered w f e : Tree.V α)
reading_phrase srdPathName (ps : List String) : "名前の部分{ps}を、点でつないだ 1 つの名前" := Tree.pathName ps
reading_phrase srdTargetOf (s : Tree.Scope) (t : Tree.RawTarget) : "{t}を{s}のテーブルと照合した結果（文が変えるテーブルと、それについて分かっていることか、断る理由）"
  note "文の中の列が、テーブルのすべての列で、宣言の順に並んでいることを確かめる。" := s.targetOf t
reading_phrase srdNullOf (t : Tree.Ty) : "型{t}の列に書く NULL の定数" := Tree.nullOf t
reading_phrase srdTrueExpr : "常に TRUE の条件" := Tree.trueExpr
reading_phrase srdNewRow (t : Tree.Target) (vs : List (Tree.Col × Tree.Expr)) (f : Tree.Col → Tree.Expr) :
    "{t}の列の順に、組{vs}に値のある列にはその式を、ほかの列には{f}が与える式を置いた、新しい行" := Tree.newRow t vs f
reading_phrase srdDefaultAt (t : Tree.Target) (ds : List Tree.Default) (c : Tree.Col) : "{t}の列{c}の既定の値（列の順の既定の値：{ds}）" := Tree.defaultAt t ds c
reading_phrase srdDefaultValue (t : Tree.Target) (ds : List Tree.Default) (c : Tree.Col) :
    "値を与えられない{t}の列{c}に書く式（列の順の既定の値：{ds}、分からなければ断る理由）" note "既定の値が無ければ NULL。" := Tree.defaultValue t ds c
reading_phrase srdGivenValue (t : Tree.Target) (ds : List Tree.Default) (c : Tree.Col) (v : Tree.RawValue) :
    "{t}の列{c}に{v}を書くときの式（列の順の既定の値：{ds}、受け付けなければ断る理由）" := Tree.givenValue t ds c v
reading_phrase srdLeftToDefault (t : Tree.Target) (cs : List Tree.Col) (rs : List (List Tree.RawValue)) :
    "{t}の列{cs}に行{rs}を入れる INSERT が、既定の値を使う列の名前の一覧" := Tree.leftToDefault t cs rs
reading_phrase srdAssignedDefault (us : List (Tree.Expr × Tree.RawValue)) : "UPDATE の項目{us}のうち、DEFAULT と書かれた列の名前の一覧" := Tree.assignedDefault us
reading_phrase srdTrusted (s : Tree.Scope) (t : Tree.ScopeTable) (cs : List String) : "既定の値を使う{t}の列{cs}のうち、{s}で前提に挙げるもの"
  note "対象のほかのテーブルでは、既定の値が無いとした列だけ。" := s.trusted t cs
reading_phrase srdRelies (s : Tree.Scope) (t : Tree.ScopeTable) (cs : List String) : "{s}に、{t}の列{cs}の既定の値が作成の文のとおりであることを、外部で確認する事項として加えたもの"
  note "スクリプトの中で作られたテーブルでは、LIKE、COPY、CLONE で引き継いだ既定の値を使うときだけ、引き継ぐことを加える。" := s.relies t cs
reading_phrase srdRowOf (t : Tree.Target) (ds : List Tree.Default) (cs : List Tree.Col) (vs : List Tree.RawValue) :
    "{t}の列{cs}に値{vs}を入れる INSERT の、すべての列の式（列の順の既定の値：{ds}、受け付けなければ断る理由）"
  note "書かれていない列と DEFAULT と書かれた列には、既定の値を置く。それが分からなければ断る。" := Tree.Scope.rowOf t ds cs vs
reading_phrase srdSetsOf (t : Tree.Target) (ds : List Tree.Default) (us : List (Tree.Expr × Tree.RawValue)) :
    "UPDATE の項目{us}を、{t}の列と新しい値の組にした結果（列の順の既定の値：{ds}、受け付けなければ断る理由）"
  note "STRUCT のフィールドだけの更新、同じ列の 2 度の更新、型の合わない値は断る。" := Tree.setsOf t ds us
reading_phrase srdSourceWith (k : Nat) (q : Tree.Scan) (vs : List (Tree.Col × String)) : "{q}の行に、変数のテーブル{vs}の値を 1 つずつ足したもの（副問い合わせの列の番号のずれ：{k}）"
  note "変数のテーブルはちょうど 1 行なので、元の行は変わらない。" := Tree.sourceWith k q vs
reading_phrase srdClauseOf (t : Tree.Target) (ds : List Tree.Default) (c : Tree.RawClause) :
    "{t}への{c}を、モデルの MERGE の句にした結果（列の順の既定の値：{ds}、受け付けなければ断る理由）" := Tree.Scope.clauseOf t ds c
reading_phrase srdHarmlessOptions : "新しいテーブルに書かれていても、行と列に関わらない設定の名前の一覧" := Tree.harmlessOptions
reading_phrase srdHoursFromNow (m : Proto.Msg) : "式{m}が、現在の時刻に、定数の 1 時間か 1 日以上を足す TIMESTAMP_ADD かどうか" := Tree.hoursFromNow m
reading_phrase srdTwiceReasons (m : Proto.Msg) : "解析した文{m}の OPTIONS に、同じ設定が 2 度書かれているときの、断る理由の一覧" := Tree.twiceReasons m
reading_phrase srdPartitionReasons (m : Proto.Msg) : "解析した文{m}がテーブルを作り、その分割の式が BigQuery の文書にある形でないときの、断る理由の一覧" := Tree.partitionReasons m
reading_phrase srdConstantNull (m : Proto.Msg) : "解析した式{m}が、NULL の定数かどうか" := Tree.constantNull m
reading_phrase srdOptionReasons (os : List Tree.RawOption) : "新しいテーブルの設定{os}を断る理由の一覧"
  note "いまから 1 時間か 1 日以上後の有効期限も受け付ける。" := Tree.optionReasons os
reading_phrase srdExpiresPartitions (o : Tree.RawOption) : "{o}が、分割の期限の設定かどうか" := Tree.expiresPartitions o
reading_phrase srdAgesPartitions (os : List Tree.RawOption) : "設定{os}が、NULL でない分割の期限を付けるかどうか" := Tree.agesPartitions os
reading_phrase srdLaidOf (s : Tree.Scope) (n : String) : "{s}から見える{n}の、分割とクラスタ化のうち分かっているもの" note "見えなければ、どちらも無いとする。" := s.laidOf n
reading_phrase srdModeNote (n : String) (b : Bool) : "前からあるテーブル{n}の既定の丸め方が、作成の文の書くもの（偶数への丸めか：{b}）と同じであるという前提の文" := Tree.modeNote n b
reading_phrase srdFades (s : Tree.Scope) (n : String) (os : List Tree.RawOption) : "文が、テーブル{n}に{os}を設定した後の、{s}（分割の期限があれば、それを書き加える）" := s.fades n os
reading_phrase srdSplitColumn (t : Tree.ScopeTable) : "{t}を作る文に書かれた、分割の列の名前（分からなければ値なし）" := t.splitColumn
reading_phrase srdDemandFault (s : Tree.Scope) (cs : List Tree.Command) : "{s}のもとで、文{cs}のどれかが、絞り込みを要求すると分かっているテーブルを、BigQuery が断るとみなす形で読むか変えるときの、断る理由（無ければ値なし）" := s.demandFault? cs
reading_noun srdFilterAdvice : "絞り込みを要求するテーブルを読むか変える文の、直し方の文" := Tree.filterAdvice
reading_phrase srdSetOptions (s : Tree.Scope) (p : Option String) (w : Bool) (n : String) (os : List Tree.RawAction) (q : Bool) :
    "{s}のもとで、設定だけを変える操作{os}を持つ、テーブルかビュー{n}の ALTER を読んだ、モデルの文の並びと、次の文から見える範囲（場所：{p}、ビューかどうか：{w}、IF EXISTS の有無：{q}、受け付けなければ断る理由）"
  note "分割の期限は、スクリプトが作ったテーブルについてだけ受け付ける。" := s.setOptions p w n os q
reading_phrase srdColumnLimit (e : Option Bool) (c : Tree.RawColumn) : "{c}の NOT NULL と長さと桁数と丸め方の指定から決まる、列に書ける値の制限（受け付けなければ断る理由、テーブルの既定の丸め方が偶数の側へのものか：{e}）" := Tree.columnLimit e c
reading_phrase srdCreateOf (s : Tree.Scope) (c : Tree.RawTable) : "{s}のもとで、{c}から作るモデルの文の並びと、次の文から見える範囲（受け付けなければ断る理由）"
  note "制限のある列を持つ CREATE TABLE AS は、空のテーブルを作る文と、行を加える文の 2 つになる。COPY と CLONE は、元のテーブルのすべての列を読む問い合わせから作る。" := s.createOf c
reading_phrase srdNamedKinds (s : Tree.Scope) : "{s}のうち、GRANT と ALTER の、対象の名前と、文に書かれた種類の並び" := s.kinds
reading_phrase srdAssumed (s : Tree.Scope) : "{s}のうち、引き継ぐものがスクリプトから分からない、LIKE、COPY、CLONE の元のテーブル" := s.assumed
reading_phrase srdInherited (s : Tree.Scope) (w n o : String) (cs : List (String × Tree.Ty)) (os : List Tree.RawOption) :
    "{s}のもとで、{w}が列{cs}のテーブル{o}から作るテーブル{n}について分かっていることと、次の文から見える範囲（文に書かれた設定：{os}、受け付けなければ断る理由）"
  note "元のテーブルがスクリプトの外にあるときは、NOT NULL、長さ、既定の値を無いものとして読み、元の名前を残す。無いことは、パイプラインの全体を読んだ後に確かめる。" := s.inherited w n o cs os
reading_phrase srdIsJavaScript (l : String) : "関数の言語の名前{l}が JavaScript を指すかどうか" := Tree.isJavaScript l
reading_phrase srdParameterTypes (m : Proto.Msg) : "シグネチャ{m}の引数の型の並び（型の無い引数があれば値なし）" := Tree.parameterTypes? m
reading_phrase srdCoded (e : Tree.Env) (n : String) (r : Tree.RawStmt) : "ノード{n}の文の写し{r}で、JavaScript の一時的な関数の本体を、{e}にある契約の相手の呼び出しに置き換えたもの"
  note "契約の無い関数を作る文と、ほかの文は、そのまま残る。" := r.coded e n
reading_phrase srdRefused (r : Tree.V (List Tree.Command × Tree.Scope)) : "{r}が、受け付けられないこと" := Tree.Refused r
reading_phrase srdFunctionOf (s : Tree.Scope) (f : Tree.RawFunction) : "{s}のもとで、{f}が作るスクリプトの関数を加えた、次の文から見える範囲（受け付けなければ断る理由）"
  note "文の並びも返すが、いつも空である。受け付けるのは、SQL で書かれ（JavaScript のものは、契約による読み替えの後の形で）、本体に問い合わせの無い一時関数と、名前が project.dataset.name で OR REPLACE の付いた、ジョブの後にも残る関数だけ。残る関数の本体が読めなければ、外部の処理として契約を求める。" := s.functionOf f
reading_phrase srdDescribingOptions : "ALTER で変えても、行にも列にも後の結果にも関わらない設定の名前の一覧" := Tree.describingOptions
reading_phrase srdConstantFits (n : String) (v : Proto.Msg) : "式{v}が、設定{n}の受け付ける種類の値を書いた定数かどうか" := Tree.constantFits n v
reading_phrase srdWrittenType (n : Nat) (m : Proto.Msg) : "解析した式{m}の型（読めなければ、なし、深さは{n}まで）" := Tree.writtenType? n m
reading_phrase srdAsks (m : Proto.Msg) : "解析した式{m}の中に、問い合わせが書かれているかどうか" := Tree.asks m
reading_phrase srdAsksF (fs : List (String × List Proto.Val)) : "項目の一覧{fs}の中に、問い合わせが書かれているかどうか" := Tree.asksF fs
reading_phrase srdAsksV (vs : List Proto.Val) : "値の一覧{vs}の中に、問い合わせが書かれているかどうか" := Tree.asksV vs
reading_phrase srdComputedFits (n : String) (v : Tree.Kept) : "式{v}の値が、説明か札の設定{n}の受け付ける型かどうか" := Tree.computedFits n v
reading_phrase srdValueReason (n : String) (v : Tree.Kept) (c : Bool) : "設定{n}に書かれた値{v}を断る理由（受け付けるなら、なし）、列の設定かどうかは{c}" := Tree.valueReason n v c
reading_phrase srdLayoutReasons (c : Tree.RawTable) : "新しいテーブル{c}の分割とクラスタ化を、列の型と数から断る理由の一覧" := Tree.layoutReasons c
reading_noun srdRawPrimary : "主キーの写し" note "列の番号、設定、NOT ENFORCED の印、名前、列の名前。" := Tree.RawPrimary
reading_phrase srdKeyReasons (c : Tree.RawTable) : "新しいテーブル{c}の主キーを断る理由の一覧" := Tree.keyReasons c
reading_phrase srdPartitionForm (m : Proto.Msg) : "分割の式{m}が、BigQuery の文書にある形で、列の型もそのとおりであるかどうか" := Tree.partitionForm m
reading_phrase srdNamedType (m : Proto.Msg) : "式{m}が列の名前一つなら、その列の型（そうでなければ値なし）" := Tree.namedType? m
reading_phrase srdClusterable (t : Tree.Ty) : "型{t}の列でクラスタ化できるかどうか" := Tree.clusterable t
reading_phrase srdKeyUsable : "キーの列に使えるものを言う文" := Tree.keyUsable
reading_phrase srdRequiredArray (k : Nat) (t : Tree.Ty) (n : Tree.RawNote) : "型{t}に付いた印{n}のどこかで、ARRAY の列か欄に NOT NULL が付いているかどうか（深さ{k}まで）" := Tree.requiredArray k t n
reading_phrase srdRangeReasons (c : Tree.RawTable) : "新しいテーブル{c}の、分割とクラスタ化の式を断る理由の一覧" := Tree.rangeReasons c
reading_phrase srdKeptIsConstant (k : Tree.Kept) : "{k}が定数の式かどうか" := k.isConstant
reading_phrase srdColumnOptions : "行にも列の値にも関わらない設定のうち、列に付けられるものの名前の一覧" := Tree.columnOptions
reading_phrase srdColumnOptionReasons (os : List Tree.RawOption) : "列に付ける設定{os}を断る理由の一覧" := Tree.columnOptionReasons os
reading_phrase srdActionColumnReasons (a : Tree.RawAction) : "操作{a}が列に付ける設定を断る理由の一覧" := a.columnReasons
reading_phrase srdAlterReasons (t : Bool) (os : List Tree.RawOption) : "ALTER の設定{os}を断る理由の一覧（テーブルに付く設定かどうか：{t}）" := Tree.alterReasons t os
reading_noun srdValueSource : "ALTER の後の列の値の由来" := Tree.ValueSource
reading_phrase srdSourceKept (i : Nat) : "前の行の、位置 {i}（先頭が位置 0）の列の値" := Tree.ValueSource.kept i
reading_phrase srdSourceCast (i : Nat) : "前の行の、位置 {i}（先頭が位置 0）の列の値を、新しい型に変えたもの" := Tree.ValueSource.cast i
reading_phrase srdSourceFresh : "新しい列の NULL" := Tree.ValueSource.fresh
reading_noun srdAltered : "ALTER の途中か後の列" note "名前、型、制限、既定の値と、値の由来。" := Tree.AlteredColumn
reading_phrase srdAlteredName (c : Tree.AlteredColumn) : "{c}の名前" := c.name
reading_phrase srdAlteredType (c : Tree.AlteredColumn) : "{c}の型" := c.type
reading_phrase srdAlteredLimit (c : Tree.AlteredColumn) : "{c}の制限" := c.limit
reading_phrase srdAlteredInitial (c : Tree.AlteredColumn) : "{c}の既定の値" := c.initial
reading_phrase srdAlteredSource (c : Tree.AlteredColumn) : "{c}の値の由来" := c.source
reading_phrase srdAlteredMk (n : String) (t : Tree.Ty) (l : Tree.Limit) (d : Tree.Default) (o : Tree.ValueSource) :
    "名前：{n}、型：{t}、制限：{l}、既定の値：{d}、値の由来：{o}からなる、ALTER の途中か後の列" := Tree.AlteredColumn.mk n t l d o
reading_phrase srdTableAltered (t : Tree.ScopeTable) : "{t}の、ALTER の前の列の一覧" := t.altered
reading_phrase srdOnColumn (q : Option Bool) (n : String) (cs : List Tree.AlteredColumn) (f : Tree.AlteredColumn → Tree.V Tree.AlteredColumn) :
    "列{cs}のうち名前が{n}の列だけを{f}で変えた結果（IF EXISTS：{q}、受け付けなければ断る理由）" note "名前は、大文字と小文字を区別しない。" := Tree.onColumn q n cs f
reading_phrase srdWidening : "SET DATA TYPE で変えられる、別の型の組の一覧" := Tree.widening
reading_phrase srdRetyped (c : Tree.AlteredColumn) (t : Tree.Ty) (n : Option Nat) : "{c}の型を{t}、長さの上限を{n}に変えた列（受け付けなければ断る理由）" := c.retyped t n
reading_phrase srdAlterStep (e : Option Bool) (x : List Tree.AlteredColumn × List String) (a : Tree.RawAction) :
    "列と、文がここまでに消した列の名前の組{x}に、{a}を当てはめた結果（受け付けなければ断る理由、テーブルの既定の丸め方が偶数の側へのものか：{e}）" := Tree.alterStep e x a
reading_phrase srdTableCol (t : Tree.ScopeTable) (i : Nat) : "{t}を読む走査の、位置 {i}（先頭が位置 0）の列" := t.col i
reading_phrase srdTableScan (t : Tree.ScopeTable) : "{t}のすべての列を読む走査" := t.scan
reading_phrase srdAlteredValue (t : Tree.ScopeTable) (c : Tree.AlteredColumn) : "{t}の前の行から{c}の値を計算する式" := c.value t
reading_phrase srdParts (t : Tree.ScopeTable) (cs : List Tree.AlteredColumn) : "{t}を列{cs}に変えるときの、新しい列とその値の式の並び" := t.parts cs
reading_phrase srdRemake (t : Tree.ScopeTable) (cs : List Tree.AlteredColumn) : "{t}の前の内容から、列{cs}に変えた後の内容を作る問い合わせ" note "前の行ごとに、ちょうど 1 行を渡す。" := t.remake cs
reading_phrase srdAlterNote (w n : String) (b k : Bool) : "テーブル{n}の、列を変える文{w}が成功することを、外部で確認する文章（列の型を変えるか：{b}、分割とクラスタ化が分かっているか：{k}）" := Tree.alterNote w n b k
reading_phrase srdHasColumnOf (t : Tree.ScopeTable) (a : Tree.RawAction) : "操作{a}が設定を付ける列が、{t}に在ることの検査" := t.hasColumnOf a
reading_phrase srdIsRename (a : Tree.RawAction) : "{a}が、列の名前を変える操作かどうか" := a.isRename
reading_phrase srdOnlyOptions (a : Tree.RawAction) : "{a}が設定だけを変えるときの、その設定（ほかの操作なら値なし）" := a.only?
reading_phrase srdAlterOf (s : Tree.Scope) (p n : String) (q : Bool) (as : List Tree.RawAction) :
    "{s}のもとで、テーブル{n}に列の操作{as}を順に行う ALTER TABLE から作るモデルの文の並びと、次の文から見える範囲（場所：{p}、IF EXISTS：{q}、受け付けなければ断る理由）"
  note "列か値が変わるなら、テーブルを、いまの内容から作った内容で置き換える文 1 つになる。変わらなければ、文は無い。" := s.alterOf p n q as
reading_phrase srdPassOver (s : Tree.Scope) (w n : String) (f : List String) (t : String) (q : Bool) :
    "{s}のもとで、{n}についての行も列も変えない文{w}を読み飛ばした結果（その文についての前提：{f}、文に書かれた対象の種類：{t}、IF EXISTS か：{q}、受け付けなければ断る理由）"
  note "文の並びは空になり、その文が成功することを、外部で確認する事項に加える。無いと分かっているテーブルについての文は、IF EXISTS が無ければ断る。" := s.passOver w n f t q
reading_phrase srdCommands (s : Tree.Scope) (p : Option String) (vs : List (Tree.Col × String)) (r : Tree.RawStmt) :
    "{s}のもとで、場所{p}の{r}から作るモデルの文の並びと、次の文から見える範囲（ソースの行に値を足す変数のテーブル：{vs}、受け付けなければ断る理由）"
  note "FROM のある UPDATE と、変数のテーブルを結合する UPDATE と DELETE は、同じ行を変える MERGE になる。" := Tree.RawStmt.commands s p vs r

/-! ### DECLARE and SET -/

reading_phrase srdOneRow (s : Tree.Scope) (q : Tree.Scan) : "{q}がいつもちょうど 1 行を渡すと、{s}の変数と走査の形から分かるかどうか"
  note "FROM の無いもの、GROUP BY の無い集計と、それらに変数のテーブルを結合したものや、それらから式を計算したもの。" := s.oneRow q
reading_phrase srdLayered (q : Tree.Scan) (cs : List (Tree.Col × Tree.Expr)) : "{q}の行ごとに、式{cs}を 1 つずつ別の段で計算する走査" note "渡す列は、計算した列だけ。元の走査の列は渡さない。式が無ければ、元の走査のまま。" := Tree.layered q cs
reading_phrase srdStructFields (e : Tree.Expr) : "STRUCT を並べて書いた式か定数{e}の、フィールドごとの式（ほかの形なら値なし）" := Tree.structFields e

reading_phrase srdOneStruct (s : Tree.Scope) (e : Tree.Expr) : "{s}のもとで、{e}がいつもちょうど 1 行を渡す SELECT AS STRUCT のサブクエリかどうか" := s.oneStruct e
reading_phrase srdFieldsQuery (s : Tree.Scope) (q : Tree.Stmt) : "{s}のもとで、STRUCT を 1 つ返す{q}を、そのフィールドを 1 列ずつ返す問い合わせに直した結果（受け付けなければ断る理由）"
  note "SET (a, b) = 式 のためのもの。式が NULL の STRUCT になりうるときは断る。" := s.fieldsQuery q
reading_phrase srdAssignOf (bs ns : List String) (ts : List Tree.Ty) (q : Tree.Stmt) : "{q}の値を、変数{ns}のテーブル{bs}に順に入れる文（変数の型：{ts}）" := Tree.assignOf bs ns ts q
reading_phrase srdSetOf (s : Tree.Scope) (b : Bool) (ns : List String) (q : Tree.Stmt) :
    "{s}のもとで、変数{ns}に{q}の値を入れるモデルの文と、次の文から見える範囲（宣言か：{b}、受け付けなければ断る理由）"
  note "変数と値の数が同じであることを確かめる。宣言なら変数を加える。宣言でなければ、値を変数の型に変える。暗黙の変換の無い型は断る。" := s.setOf b ns q
reading_phrase srdAsQuery (r : Tree.RawStmt) : "{r}が問い合わせなら、その解析木（ほかの文なら断る理由）" := r.asQuery
reading_phrase srdItemRead (e : Tree.Env) (s : Tree.Scope) (i : Tree.Script.Item) (m : Proto.Msg) :
    "{e}と{s}のもとで、文{i}を解析器の答え{m}から読んだ結果（モデルの文の並びと、次の文から見える範囲か、断る理由）" := Tree.Script.Item.read e s i m

end Flowtract.Words

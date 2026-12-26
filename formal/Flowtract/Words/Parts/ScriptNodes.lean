import Flowtract.Words.Trees
import Flowtract.GoogleSql.Tree.Script.Updates

/-!
# Words for the statements of a script and their nodes

The statements that change tables (`GoogleSql.Tree.Script.Syntax`), what they do (`Script.Sem`), the queries they are translated
to (`Script.Translate`), the change of the names a query reads (`Script.Rename`) and the usual updates (`Script.Updates`).
Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words


/-! ## Script/Rename.lean — the names of the tables a query reads -/

reading_noun scriptSwap : "走査の置き換え方" note "テーブルを読む走査のそれぞれの代わりに、どの走査を置くか。渡す列は変わらない。テーブルを読まずに行を作る走査の代わりに置くものも決める。" := Tree.Swap
reading_phrase scriptSwapNames (f : String → String) : "テーブルの名前の付け替え{f}" := Tree.Swap.names f
reading_phrase scriptSwapScan (σ : Tree.Swap) (h : Tree.Head) (n a : String) (is : List Nat) :
    "{σ}で、テーブル{n}（別名{a}）の位置{is}の列を読んで{h}を渡す走査の代わりに置く走査" := σ.scan h n a is
reading_phrase scriptExprRename (σ : Tree.Swap) (e : Tree.Expr) : "解析木の式{e}の副問い合わせの、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.Expr.rename σ e
reading_phrase scriptExprRenames (σ : Tree.Swap) (es : List Tree.Expr) : "解析木の式の並び{es}の副問い合わせの、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.Expr.renames σ es
reading_phrase scriptAggRename (σ : Tree.Swap) (a : Tree.Agg) : "集計{a}の引数の、テーブルを読む走査を、{σ}で置き換えたもの"
  note "置き換えるのは、引数の中の副問い合わせの走査。上限の式は、定数としてしか意味を持たないので、そのまま残す。" := Tree.Agg.rename σ a
reading_phrase scriptAggRenames (σ : Tree.Swap) (as : List Tree.Agg) : "集計の並び{as}の引数の、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.Agg.renames σ as
reading_phrase scriptWinRename (σ : Tree.Swap) (w : Tree.Win) : "窓関数の計算{w}の引数の、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.Win.rename σ w
reading_phrase scriptWinGroupRename (σ : Tree.Swap) (g : Tree.WinGroup) : "区画と順序が同じ窓関数の組{g}の引数の、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.WinGroup.rename σ g
reading_phrase scriptWinGroupWins (σ : Tree.Swap) (ws : List (Tree.Col × Tree.Win)) : "列と窓関数の対の並び{ws}の引数の、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.WinGroup.wins σ ws
reading_phrase scriptWinGroupRenames (σ : Tree.Swap) (gs : List Tree.WinGroup) : "窓関数の組の並び{gs}の引数の、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.WinGroup.renames σ gs
reading_phrase scriptFlatRename (σ : Tree.Swap) (w : List (Tree.Col × Bool) × List Tree.OrderItem × Tree.Col × Tree.Win) :
    "区画、順序、列、窓関数の組{w}の、窓関数の引数の、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.flatRename (σ := σ) w
reading_phrase scriptTvfArgRenames (σ : Tree.Swap) (as : List Tree.TvfArg) : "テーブル関数の引数の並び{as}の、テーブルを読む走査を、{σ}で置き換えたもの"
  note "モデルは変えない。" := Tree.TvfArg.renames σ as
reading_phrase scriptScanRename (σ : Tree.Swap) (s : Tree.Scan) : "走査{s}の、テーブルを読む走査を、{σ}で置き換えたもの"
  note "式の中の副問い合わせの走査も置き換える。WITH で付けた名前の走査は変えない。" := Tree.Scan.rename σ s
reading_phrase scriptExprColumns (σ : Tree.Swap) (cs : List (Tree.Col × Tree.Expr)) : "列と式の対の並び{cs}の式の、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.Expr.columns σ cs
reading_phrase scriptAggColumns (σ : Tree.Swap) (cs : List (Tree.Col × Tree.Agg)) : "列と集計の対の並び{cs}の引数の、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.Agg.columns σ cs
reading_phrase scriptScanSides (σ : Tree.Swap) (ss : List (Tree.Scan × List Tree.Col)) : "集合演算の入力の並び{ss}の、テーブルを読む走査を、{σ}で置き換えたもの" := Tree.Scan.sides σ ss
reading_phrase scriptScanEntries (σ : Tree.Swap) (es : List (String × Tree.Scan)) : "WITH の問い合わせの並び{es}の、テーブルを読む走査を、{σ}で置き換えたもの"
  note "WITH で付けた名前の走査は変えない。" := Tree.Scan.entries σ es

reading_phrase scriptExprOnly (p : String → Bool) (e : Tree.Expr) : "解析木の式{e}の副問い合わせが読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.Expr.only p e
reading_phrase scriptExprOnlys (p : String → Bool) (es : List Tree.Expr) : "解析木の式の並び{es}の副問い合わせが読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.Expr.onlys p es
reading_phrase scriptAggOnly (p : String → Bool) (a : Tree.Agg) : "集計{a}の引数が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.Agg.only p a
reading_phrase scriptAggOnlys (p : String → Bool) (as : List Tree.Agg) : "集計の並び{as}の引数が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.Agg.onlys p as
reading_phrase scriptWinOnly (p : String → Bool) (w : Tree.Win) : "窓関数の計算{w}の引数が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.Win.only p w
reading_phrase scriptWinGroupOnly (p : String → Bool) (g : Tree.WinGroup) : "区画と順序が同じ窓関数の組{g}の引数が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.WinGroup.only p g
reading_phrase scriptWinGroupWinsOnly (p : String → Bool) (ws : List (Tree.Col × Tree.Win)) : "列と窓関数の対の並び{ws}の引数が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.WinGroup.winsOnly p ws
reading_phrase scriptWinGroupOnlys (p : String → Bool) (gs : List Tree.WinGroup) : "窓関数の組の並び{gs}の引数が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.WinGroup.onlys p gs
reading_phrase scriptTvfArgOnlys (p : String → Bool) (as : List Tree.TvfArg) : "テーブル関数の引数の並び{as}が読むテーブルの名前が、どれも条件{p}を満たすかどうか"
  note "モデルの名前は調べない。" := Tree.TvfArg.onlys p as
reading_phrase scriptScanOnly (p : String → Bool) (s : Tree.Scan) : "走査{s}が読むテーブルの名前が、どれも条件{p}を満たすかどうか"
  note "式の中の副問い合わせが読む名前も調べる。WITH で付けた名前は調べない。" := Tree.Scan.only p s
reading_phrase scriptExprColumnsOnly (p : String → Bool) (cs : List (Tree.Col × Tree.Expr)) : "列と式の対の並び{cs}の式が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.Expr.columnsOnly p cs
reading_phrase scriptAggColumnsOnly (p : String → Bool) (cs : List (Tree.Col × Tree.Agg)) : "列と集計の対の並び{cs}の引数が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.Agg.columnsOnly p cs
reading_phrase scriptScanSidesOnly (p : String → Bool) (ss : List (Tree.Scan × List Tree.Col)) : "集合演算の入力の並び{ss}が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.Scan.sidesOnly p ss
reading_phrase scriptScanEntriesOnly (p : String → Bool) (es : List (String × Tree.Scan)) : "WITH の問い合わせの並び{es}が読むテーブルの名前が、どれも条件{p}を満たすかどうか" := Tree.Scan.entriesOnly p es

reading_phrase scriptCtxRenamed (M : Tree.Meaning) (p : String → Bool) (σ : Tree.Swap) (x y : Tree.Ctx) :
    "条件{p}を満たす名前について、{x}でテーブルを読む走査の結果は、{y}でも、{σ}で置き換えた走査に許される（{M}のもとで）"
  note "WITH で名付けた問い合わせも、同じように対応する。" := Tree.Ctx.Renamed M p σ x y

/-! ## Script/Syntax.lean — the statements -/

reading_noun scriptLimit : "書き込みの制限" note "列に書き込める値の制限。NULL を受け付けるかどうか（REQUIRED）と、STRING(L)・BYTES(L) の長さの上限。" := Tree.Limit
reading_phrase scriptLimitRequired (l : Tree.Limit) : "{l}の REQUIRED の指定" := l.required
reading_phrase scriptLimitLength (l : Tree.Limit) : "{l}の長さの上限" note "STRING(L) や BYTES(L) の L。書かれていなければ値なし。" := l.length
reading_phrase scriptLimitMk (r : Bool) (n : Option Nat) (d : Option (Int × Option Int)) (e : Option Bool) (i : Option Core.Conv) (u : List String) :
    "REQUIRED の指定：{r}、長さの上限：{n}、丸める桁数：{d}、書かれた丸め方が偶数の側へのものか：{e}、列の中の制限：{i}、丸め方の書かれていない所：{u}からなる書き込みの制限" := Tree.Limit.mk r n d e i u
reading_phrase scriptLimitInside (l : Tree.Limit) : "{l}の、列の中の制限" note "配列の要素や STRUCT の項目に書かれた長さ、桁数、NOT NULL。書かれていなければ値なし。" := l.inside
reading_phrase scriptLimitUnsaid (l : Tree.Limit) : "{l}のうち、列の中で丸め方の書かれていない所" note "桁数の指定があり、丸め方が項目にもテーブルにも書かれていない、列の中の場所。" := l.unsaid
reading_phrase scriptLimitEven (l : Tree.Limit) : "{l}に書かれた丸め方が、ちょうど中間の値を偶数の側へ丸めるものかどうか" note "列にもテーブルにも書かれていなければ値なし。" := l.even
reading_phrase scriptLimitDigits (l : Tree.Limit) : "{l}の丸める桁数" note "NUMERIC(P, S) や BIGNUMERIC(P, S) の P と S。書かれていなければ値なし。" := l.digits
reading_noun scriptTarget : "書き込み先" note "文が変えるテーブル。名前と、文の中での列（宣言の全列を宣言の順に持つ）と、列ごとの書き込みの制限。" := Tree.Target
reading_phrase scriptTargetName (t : Tree.Target) : "{t}のテーブルの名前" := t.name
reading_phrase scriptTargetCols (t : Tree.Target) : "{t}の宣言された列" := t.cols
reading_phrase scriptTargetLimits (t : Tree.Target) : "{t}の各列の制限" note "列と同じ順に並ぶ。書かれていない列には制限が無い。" := t.limits
reading_phrase scriptTargetMk (n : String) (cs : List Tree.Col) (ls : List Tree.Limit) : "名前：{n}、列：{cs}、列ごとの制限：{ls}からなる書き込み先" := Tree.Target.mk n cs ls
reading_phrase scriptTargetIds (t : Tree.Target) : "{t}の宣言された列の番号" := t.ids
reading_phrase scriptTargetScan (t : Tree.Target) : "{t}の全行を、宣言の全列とともに読む走査" := t.scan
reading_noun scriptSide : "結合の行の種類" note "MERGE の結合の結果の行が、対応する組か、片方だけの行か。" := Tree.Side
reading_noun scriptSideBoth : "MATCHED の行" note "テーブルの行と、条件が TRUE になるソースの行との組。" := Tree.Side.both
reading_noun scriptSideTarget : "NOT MATCHED BY SOURCE の行" note "対応するソースの行が無い、テーブルの行。" := Tree.Side.target
reading_noun scriptSideSource : "NOT MATCHED BY TARGET の行" note "対応するテーブルの行が無い、ソースの行。" := Tree.Side.source
reading_noun scriptClause : "MERGEの句" note "WHEN の句 1 つ。どの種類の行のための句か、AND で加えた条件、行の新しい値の式。" := Tree.Clause
reading_phrase scriptClauseSide (c : Tree.Clause) : "{c}の相手の行の種類" := c.side
reading_phrase scriptClauseCond (c : Tree.Clause) : "{c}の当てはまる条件" note "この式が TRUE の行に、句が当てはまる。条件を書かない句では、定数 TRUE。" := c.cond
reading_phrase scriptClauseAct (c : Tree.Clause) : "{c}の新しい行の式" note "UPDATE と INSERT では、列ごとに 1 つの式。DELETE では値なし。" := c.act
reading_phrase scriptClauseMk (s : Tree.Side) (e : Tree.Expr) (a : Option (List Tree.Expr)) : "{s}のうち{e}が TRUE のものに当てはまり、新しい行の式が{a}である MERGE の句"
  note "新しい行の式が値なしなら DELETE。" := Tree.Clause.mk s e a
reading_noun scriptDml : "行を変える文" note "INSERT、UPDATE、DELETE、TRUNCATE、MERGE のどれか。" := Tree.Dml
reading_phrase scriptDmlInsert (ss : List (Tree.Scan × List Tree.Expr)) : "{ss}から作る行を加える文（INSERT）" note "行のもとになる走査と、その行ごとの、列の値の式との組が並ぶ。" := Tree.Dml.insert ss
reading_phrase scriptDmlUpdate (c : Tree.Expr) (es : List (Option Tree.Expr)) : "条件{c}が TRUE の行の列を、式{es}の値に変える文（UPDATE）" note "式は列ごとに並ぶ。変えない列では値なし。" := Tree.Dml.update c es
reading_phrase scriptDmlDelete (c : Tree.Expr) : "条件{c}が TRUE の行を除く文（DELETE）" := Tree.Dml.delete c
reading_noun scriptDmlTruncate : "全行を除く文（TRUNCATE）" := Tree.Dml.truncate
reading_phrase scriptDmlMerge (s : Tree.Scan) (e : Tree.Expr) (cs : List Tree.Clause) : "ソース{s}と条件{e}で結合し、行ごとに、句{cs}のうち最初に当てはまるものを行う文（MERGE）" := Tree.Dml.merge s e cs
reading_noun scriptCreateMode : "同名テーブルの扱い" note "同じ名前のテーブルが既にあるときの、CREATE TABLE の働き。" := Tree.CreateMode
reading_noun scriptCreateNew : "既にあればエラー" note "OR REPLACE も IF NOT EXISTS も付かない CREATE TABLE。" := Tree.CreateMode.new
reading_noun scriptCreateReplace : "既にあれば置き換え（OR REPLACE）" := Tree.CreateMode.replace
reading_noun scriptCreateKeep : "既にあればそのまま残す（IF NOT EXISTS）" := Tree.CreateMode.keep
reading_noun scriptCommand : "スクリプトの文" note "行を変える文、テーブルの作成と削除、変数の設定、ASSERT、問い合わせのどれか 1 つ。" := Tree.Command
reading_phrase scriptCommandDml (t : Tree.Target) (d : Tree.Dml) : "{t}に対する{d}" := Tree.Command.dml t d
reading_phrase scriptCommandCreate (n : String) (m : Tree.CreateMode) (b : Bool) (q : Tree.Stmt) : "{q}の結果からテーブル{n}を作る文（同名のテーブルの扱い：{m}、一時テーブルか：{b}）" := Tree.Command.create n m b q
reading_phrase scriptCommandEmpty (n : String) (m : Tree.CreateMode) (b : Bool) (cs : List Tree.Col) : "列{cs}を持つ空のテーブル{n}を作る文（同名のテーブルの扱い：{m}、一時テーブルか：{b}）" := Tree.Command.empty n m b cs
reading_phrase scriptCommandDrop (n : String) (b : Bool) : "テーブル{n}を消す文（IF EXISTS の指定：{b}）" := Tree.Command.drop n b
reading_phrase scriptCommandSet (ns : List String) (q : Tree.Stmt) : "変数{ns}に、{q}が返す 1 行の値を順に入れる文" note "SET と DECLARE。" := Tree.Command.set ns q
reading_phrase scriptCommandAssert (q : Tree.Stmt) : "{q}が返す値が TRUE であることを確かめる文（ASSERT）" note "FALSE か NULL ならエラー。" := Tree.Command.assert q
reading_phrase scriptCommandQuery (b : Bool) (q : Tree.Stmt) : "{q}を実行して結果を捨てる文（次の文の一部である計算か：{b}）" note "結果は誰も読まないが、エラーにはなりうる。次の文の一部である計算は、次の文と同じ時点の内容を読む。" := Tree.Command.query b q
reading_phrase scriptCommandWrites (c : Tree.Command) : "{c}が内容を書くテーブルと変数の名前の並び" note "テーブルを消す文は含めず、名前は並ばない。" := c.writes

/-! ## Script/Sem.lean — one statement that changes rows -/

reading_phrase scriptLimitFits (l : Tree.Limit) (v : Value) : "値{v}が、{l}に合うかどうか" note "NULL は、REQUIRED でなければ合う。長さは、STRING では文字の数、BYTES ではバイトの数。長さの上限がある列では、そのほかの型の値は合わない。" := l.fits v
reading_phrase scriptFitsAll (ls : List Tree.Limit) (vs : List Value) : "行{vs}の値が、どれも同じ位置の列の制限{ls}に合うかどうか" note "制限が書かれていない位置の値は、いつも合う。" := Tree.fitsAll ls vs
reading_phrase scriptAddedEv (M : Tree.Meaning) (x : Tree.Ctx) (ss : List (Tree.Scan × List Tree.Expr)) (r : Except Err (List (List Value))) :
    "{M}と{x}のもとで、INSERT の行のもと{ss}から作る行として、{r}が許される" := Tree.Added.Ev M x ss r
reading_phrase scriptNewValue (M : Tree.Meaning) (x : Tree.Ctx) (r : Tree.Asn) (v : Value) (c : Tree.Col × Option Tree.Expr) (w : Value) :
    "{M}と{x}のもとで、UPDATE の条件の値が{v}である{r}の、列と新しい値の式との組{c}について、文の後の値として{w}が許される"
  note "条件が TRUE で、列に新しい値の式があれば、その式の値。そのほかは、元の値。" := Tree.NewValue M x r v c w
reading_phrase scriptSource (M : Tree.Meaning) (x : Tree.Ctx) (s : Tree.Scan) (ss : List Tree.Asn) :
    "{M}と{x}のもとで、MERGE のソース{s}の行として、{ss}が許される" note "行は、走査が渡す列だけを持つ。" := Tree.Source M x s ss
reading_phrase scriptJoined (ι : Type) : "MERGE の結合の結果の行（もとになったテーブルの行の番号の型：{ι}）" := Tree.Joined ι
reading_noun scriptJoinedNat : "結合の行" note "MERGE の結合の結果の 1 行。もとになったテーブルの行の番号、行の種類、両方の列の値。相手の無い側の列は NULL。" := Tree.Joined Nat
reading_phrase scriptJoinedTarget {ι : Type} (j : Tree.Joined ι) : "{j}のもとになったテーブルの行の番号" note "ソースだけの行では値なし。" := j.target
reading_phrase scriptJoinedSide {ι : Type} (j : Tree.Joined ι) : "{j}の MERGE での種類" := j.side
reading_phrase scriptJoinedRow {ι : Type} (j : Tree.Joined ι) : "{j}の両側の列の値" note "相手の無い側の列は NULL。" := j.row
reading_phrase scriptJoinedMk {ι : Type} (i : Option ι) (s : Tree.Side) (r : Tree.Asn) : "もとの行の番号：{i}、種類：{s}、列の値：{r}からなる結合の行" := Tree.Joined.mk i s r
reading_phrase scriptJoinedRelabel {ι κ : Type} (f : ι → κ) (j : Tree.Joined ι) : "{j}の、もとになったテーブルの行の番号だけを、{f}で付け替えたもの" := Tree.Joined.relabel f j
reading_phrase scriptJoinedRows {ι : Type} (t s : Tree.Head) (ts : List (Tree.Asn × ι)) (ss : List Tree.Asn) (hs : List (List Bool)) :
    "番号付きのテーブルの行{ts}（列：{t}）とソースの行{ss}（列：{s}）を、対応の表{hs}で結合した結果の行の並び"
  note "対応の表は、テーブルの行ごとに、ソースの各行との条件が TRUE かどうかを持つ。相手の無い行も、両側とも残る。" := Tree.joined t s ts ss hs
reading_phrase scriptNumbered (cs : List Tree.Clause) : "句の並び{cs}に、1 からの番号を付けたもの" := Tree.numbered cs
reading_phrase scriptClausesFor (s : Tree.Side) (cs : List Tree.Clause) : "句の並び{cs}のうち{s}のための句を、全体での番号とともに並べたもの" note "番号は、全部の句に 1 から付けたもの。" := Tree.clausesFor s cs
reading_phrase scriptChosenEv (M : Tree.Meaning) (x : Tree.Ctx) (r : Tree.Asn) (cs : List (Nat × Tree.Clause)) (n : Except Err Nat) :
    "{M}と{x}のもとで、番号付きの句{cs}のうち{r}に最初に当てはまるものの番号として、{n}が許される"
  note "当てはまる句が無ければ 0。当てはまった句より後の条件は計算しない。" := Tree.Chosen.Ev M x r cs n
reading_phrase scriptWritten (cs : List Tree.Clause) (n : Nat) : "句の並び{cs}の{n}番目の句が書く行の式（行を書く句でなければ値なし）" note "番号は 1 から数える。0 は、当てはまる句が無いことを表す。" := Tree.written cs n
reading_phrase scriptWrote (M : Tree.Meaning) (x : Tree.Ctx) (cs : List Tree.Clause) (r : Tree.Asn) (n : Nat) (v : Option (List Value)) :
    "{M}と{x}のもとで、{r}に句の並び{cs}の{n}番目が当てはまるとき、書く行として{v}が許される"
  note "番号は 1 から数え、0 は当てはまる句が無いことを表す。DELETE の句と番号 0 では、書く行は値なし。" := Tree.Wrote M x cs r n v
reading_phrase scriptTwice {ι : Type} [DecidableEq ι] (js : List (Tree.Joined ι)) (ns : List Nat) :
    "結合の結果{js}と、行ごとの当てはまる句の番号{ns}では、更新か削除を受けるテーブルの行の 1 つが、ソースの 2 行以上に対応する"
  note "MERGE の実行時エラーになる場合。" := Tree.Twice js ns
reading_phrase scriptUntouched {ι : Type} [DecidableEq ι] (ts : List (Tree.Asn × ι)) (js : List (Tree.Joined ι)) (ns : List Nat) :
    "番号付きのテーブルの行{ts}のうち、結合の結果{js}と行ごとの句の番号{ns}で、句の当てはまる組を持たない行" note "MERGE の後も、そのまま残る行。" := Tree.untouched ts js ns
reading_phrase scriptClauseValues (c : Tree.Clause) : "{c}が書く値の式の並び（DELETE の句では空）" := c.values
reading_phrase scriptDmlEv (M : Tree.Meaning) (x : Tree.Ctx) (t : Tree.Target) (d : Tree.Dml) (r : Except Err (List (List Value))) :
    "{M}と{x}のもとで、{t}に対する{d}の後の行として、{r}が許される"
  note "列の型で書き込む前の行。行の順序は問わない。" := Tree.Dml.Ev M x t d r

/-! ## Script/Sem.lean — results that are written -/

reading_phrase scriptWriteAll (ts : List SqlType) (rs : List (List Value)) : "行{rs}を、列の型が{ts}のテーブルに書き込んだもの（書き込めない行があれば値なし）"
  note "NULL の配列は空の配列になる。NULL の要素を持つ配列は書き込めない。" := Tree.writeAll ts rs
reading_phrase scriptStored (ts : List SqlType) (rs : List (List Value)) : "行{rs}を、列の型が{ts}のテーブルに書き込んだ結果（書き込めない行があればエラー）" := Tree.stored ts rs
reading_phrase scriptPut (ts : List SqlType) (E : Except Err (List (List Value)) → Prop) (r : Except Err (List (List Value))) :
    "{E}が許す結果を、列の型が{ts}のテーブルに書き込んだものとして、{r}が許される" note "もとの処理がエラーなら、そのエラー。" := Tree.Put ts E r
reading_phrase scriptTargetTypes (t : Tree.Target) : "{t}の宣言された列の型" note "値の意味を定めた型だけを並べる。" := t.types
reading_phrase scriptDmlPut (M : Tree.Meaning) (x : Tree.Ctx) (t : Tree.Target) (d : Tree.Dml) (r : Except Err (List (List Value))) :
    "{M}と{x}のもとで、{t}に対する{d}の後の行を列の型で書き込んだものとして、{r}が許される" := Tree.Dml.Put M x t d r

/-! ## Script/Sem.lean — a script -/

reading_noun scriptState : "スクリプトの状態" note "スクリプトがここまでに書いたテーブルと変数の、名前と内容。新しい順に並ぶ。消したテーブルの内容は値なし。" := Tree.State
reading_phrase scriptStateTables (T : Tree.Tables) (st : Tree.State) : "スクリプトの前の内容が{T}、状態が{st}のときに読めるテーブルの内容"
  note "スクリプトが書いた名前は、書いた内容を読む。消した名前を読むとエラー。そのほかの名前は、スクリプトの前の内容を読む。" := Tree.State.tables T st
reading_phrase scriptStateHas (E : String → Option Bool) (st : Tree.State) (n : String) (b : Bool) :
    "状態{st}でテーブル{n}があるかどうか（前からあるかの情報：{E}、一時テーブルか：{b}、分からなければ値なし）"
  note "スクリプトが作ったか消した名前は、状態で決まる。そのほかは前からあるかの情報で決まり、それも無ければ、一時テーブルは無いものとする。" := Tree.State.has E st n b
reading_phrase scriptCommandEv (M : Tree.Meaning) (T : Tree.Tables) (c : Tree.Command) (r : Except Err (List (List (List Value)))) :
    "{M}のもとで{T}を読むとき、{c}が書く内容として、{r}が許される" note "内容は、文が書くテーブルと変数の順に並ぶ。エラーのこともある。テーブルを消す文は内容を書かないので、許されるものが無い。" := Tree.Command.Ev M T c r
reading_phrase scriptCommandRuns (E : String → Option Bool) (st : Tree.State) (c : Tree.Command) : "状態{st}で、{c}が内容を書く動作をしうる（前からあるかの情報：{E}）"
  note "CREATE TABLE では、OR REPLACE が付くか、同名のテーブルがあると分かっていないとき。テーブルを消す文では成り立たない。そのほかの文では、いつも成り立つ。" := Tree.Command.runs E st c
reading_phrase scriptCommandCreates (c : Tree.Command) : "{c}が作るテーブルの名前、同名のテーブルの扱い、一時テーブルかどうかの組（CREATE TABLE の文だけが持つ）" := c.creates
reading_phrase scriptStepEv (M : Tree.Meaning) (E : String → Option Bool) (T : Tree.Tables) (st : Tree.State) (c : Tree.Command) (r : Except Err Tree.State) :
    "{M}のもとで、スクリプトの前の内容が{T}、状態が{st}のとき、{c}の後の状態として、{r}が許される（前からあるかの情報：{E}）"
  note "テーブルがあるかどうか分からないときは、どちらの場合の結果も許される。" := Tree.Step.Ev M E T st c r
reading_phrase scriptScriptEv (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (cs : List (Tree.Meaning × Tree.Command)) (r : Tree.State × Option Err) :
    "スクリプトの前の内容が{S}、状態が{st}のとき、文の並び{cs}を順に実行した結果として、後の状態と終わらせたエラーの組{r}が許される（前からあるかの情報：{E}）"
  note "文には、それぞれが使う関数の意味が付いている。エラーになった文は何も変えず、そこでスクリプトが終わる。その前の文がしたことは残る。" := Tree.Script.Ev E S st cs r

/-! ## Script/Simple.lean — what is asked of the table -/

reading_phrase scriptAllKept (cs : List Tree.Col) : "列{cs}は、どれも値の意味を定めた型の列である" := Tree.AllKept cs
reading_phrase scriptTargetSoundProp (t : Tree.Target) : "{t}は、文を翻訳できる形のテーブルである"
  note "列はどれも値の意味を定めた型を持ち、列の番号に重複が無く、長さの上限は INT64 に収まる。" := t.Sound
reading_phrase scriptTagged (cs : List Tree.Col) (v : Tree.Col) (q : Tree.Asn × Value) : "行と条件の値の組{q}から作る、列{cs}と、条件の値を入れた{v}だけを持つ行" := Tree.tagged cs v q

/-! ## Script/Steps.lean — the nodes of a statement and what they permit -/

reading_phrase scriptExtra (new vers : List String) (rs : List (List (List Value))) (extra : List (String × Tree.Item)) :
    "書き足した{extra}は、どれも{new}にある名前のテーブルで、名前{vers}は順に内容{rs}を持つ" := Tree.Extra new vers rs extra
reading_phrase scriptCarries (T : Tree.Tables) (M : String → Tree.Meaning) (its : List (String × Tree.Item)) (ns : List Tree.Node) (vers : List String)
    (E : Except Err (List (List (List Value))) → Prop) :
    "入力{T}とノードごとの意味{M}で、{its}の後に{ns}を実行すると、名前{vers}の内容として{E}の許すものがちょうど許され、エラーになりうるのも同じ場合である"
  note "エラーの種類は問わない。" := Tree.Carries T M its ns vers E
reading_phrase scriptFits (ts : List SqlType) (C : Except Err (List Tree.Stored) → Prop) :
    "{C}が許す内容の行は、どれも、列の型が{ts}のテーブルにもう一度書き込んでも変わらない" note "NULL の配列や、NULL の要素を持つ配列を含まないこと。" := Tree.Fits ts C
reading_phrase scriptValueAt (vs : Row) (k : Nat) : "1 行の補助のテーブルの行{vs}の、位置{k}の値（その位置が無ければ NULL）" note "位置は 0 から数える。" := Tree.valueAt vs k

/-! ## Script/Translate.lean — parts of the queries -/

reading_noun buildBoolT : "翻訳が使う BOOL 型" := Tree.Build.boolT
reading_noun buildIntT : "翻訳が使う INT64 型" := Tree.Build.intT
reading_phrase buildNew (i : Tree.ColId) (n : String) (t : Tree.Ty) : "番号{i}、名前{n}、型{t}の、翻訳が加える列" := Tree.Build.new i n t
reading_phrase buildHd (cs : List Tree.Col) : "{cs}を、行の順序を保って渡す走査の列" := Tree.Build.hd cs
reading_phrase buildFn (n : String) : "解析器での名前だけを{n}と定めた関数" note "シグネチャは空で、SAFE は付かない。" := Tree.Build.fn n
reading_noun buildYes : "定数 TRUE の式" := Tree.Build.yes
reading_noun buildNo : "定数 FALSE の式" := Tree.Build.no
reading_phrase buildNum (n : Nat) : "定数の整数{n}の式" := Tree.Build.num n
reading_phrase buildNullOf (c : Tree.Col) : "{c}と同じ型の NULL の式" := Tree.Build.nullOf c
reading_phrase buildAt (c : Tree.Col) : "いまの行の{c}を読む式" := Tree.Build.at_ c
reading_phrase buildOut (c : Tree.Col) : "外側の行の{c}を読む式" := Tree.Build.out c
reading_phrase buildIf (t : Tree.Ty) (c a b : Tree.Expr) : "型{t}の IF の式（条件：{c}、TRUE のとき：{a}、そのほか：{b}）" := Tree.Build.ifE t c a b
reading_phrase buildCase (t : Tree.Ty) (x : Tree.Expr) (ws : List (Tree.Expr × Tree.Expr)) (d : Tree.Expr) : "型{t}の CASE の式（比べる値：{x}、WHEN と THEN の組：{ws}、ELSE：{d}）"
  note "WHEN が 1 つも無ければ、ELSE の式そのもの。" := Tree.Build.caseE t x ws d
reading_phrase scriptScanPlus (s : Tree.Scan) (cs : List (Tree.Col × Tree.Expr)) : "{s}の行に、計算した列{cs}を足す走査" := s.plus cs
reading_phrase scriptUnionOf (cs : List Tree.Col) (ss : List (Tree.Scan × List Tree.Col)) : "{ss}の行をつなげて列{cs}で渡す走査（UNION ALL）" := Tree.unionOf cs ss
reading_phrase scriptUnfit : "値が列の制限に合わないことを述べる文字列" := Tree.unfit
reading_phrase scriptFailIf (c : Tree.Col) : "{c}が TRUE の行でエラーになり、そのほかの行では NULL になる式"
  note "`ERROR` の呼び出しで、エラーにする。" := Tree.failIf c
reading_phrase scriptTooLong (c : Tree.Col) (r : Tree.Expr) (n : Option Nat) : "{c}の値が長さの上限{n}を超えれば TRUE、そのほかでは{r}になる式" note "上限が無ければ、後の式そのもの。" := Tree.tooLong c r n
reading_phrase scriptMisfit (cs : List (Tree.Col × Tree.Limit)) : "列と制限の組{cs}のどれかで、値が制限に反すれば TRUE になる式" := Tree.misfit cs
reading_phrase scriptScanGives (W : List (String × Nat)) (s : Tree.Scan) : "{s}の結果のどの行にも値があると、走査の形だけから分かる列の番号（WITH で見えている問い合わせの、列の数：{W}）" := s.gives W
reading_phrase scriptSingled (cs : List Tree.Col) : "{cs}から、番号の重なる 2 つ目以降を除いた列" := Tree.singled cs
reading_phrase scriptScanSettled (s : Tree.Scan) (is : List Tree.ColId) : "{s}の結果の行だけを、番号{is}の列で渡す走査"
  note "行を足さない再帰で包む。上の式が、結果に残らない行で先に計算されることはない。どの行にもその列の値があると分からないときは、もとの走査のまま。" := s.settled is
reading_phrase scriptScanAsIs (s : Tree.Scan) (is : List Tree.ColId) : "{s}のままの走査（上で読む列の番号：{is}）" := s.asIs is
reading_phrase scriptExprAsRead (e : Tree.Expr) : "{e}が、列か定数そのものか" := e.asRead
reading_phrase scriptLimitDirect (l : Tree.Limit) (e : Tree.Expr) : "{e}が、列か定数か、それを制限{l}の型に合わせるだけの変換か" := l.direct e
reading_phrase scriptTargetStores (t : Tree.Target) (es : List Tree.Expr) : "{t}に書くときの変換があり、書く式{es}がどれもその変換のほかに計算をしないか" := t.stores es
reading_phrase scriptScanLimited (f : Tree.Scan → List Tree.ColId → Tree.Scan) (s : Tree.Scan) (b : Tree.ColId) (w : Tree.Expr) (vs : List Tree.Col) (ls : List Tree.Limit) :
    "{s}の行を渡し、{w}が TRUE の行の列{vs}に制限{ls}に反する値があればエラーになる走査（使ってよい列番号：{b}、制限を調べる行の渡し方：{f}）" note "どの列にも制限が無ければ、もとの走査のまま。" := s.limited f b w vs ls
reading_phrase scriptFresh (b : Tree.ColId) (cs : List Tree.Col) : "{cs}と同じ名前と型の、番号が{b}から続く新しい列" := Tree.fresh b cs
reading_phrase scriptStmtOf (cs : List Tree.Col) (s : Tree.Scan) : "{s}の列{cs}を、その名前で出力する問い合わせ" := Tree.stmtOf cs s

/-! ## Script/Translate.lean — INSERT, UPDATE, DELETE and TRUNCATE -/

reading_phrase scriptInsertScan (f : Tree.Scan → List Tree.ColId → Tree.Scan) (b : Tree.ColId) (t : Tree.Target) (ss : List (Tree.Scan × List Tree.Expr)) :
    "{t}に、{ss}から作る行を加えた後の行を計算する走査（使ってよい列番号：{b}、制限を調べる行の渡し方：{f}）" note "加える行の値が列の制限に反すればエラーになる。" := Tree.insertScan f b t ss
reading_phrase scriptSetExpr (v : Tree.Col) (c : Tree.Col × Option Tree.Expr) : "列と新しい値の式との組{c}について、{v}が TRUE なら新しい値、そのほかでは元の値になる式"
  note "新しい値の式が値なしなら、いつも元の値。" := Tree.setExpr v c
reading_phrase scriptUpdateScan (f : Tree.Scan → List Tree.ColId → Tree.Scan) (b : Tree.ColId) (t : Tree.Target) (c : Tree.Expr) (es : List (Option Tree.Expr)) :
    "{t}で、条件{c}が TRUE の行の列を式{es}の値に変えた後の行を計算する走査（使ってよい列番号：{b}、制限を調べる行の渡し方：{f}）" note "変えた行の値が列の制限に反すればエラーになる。" := Tree.updateScan f b t c es
reading_phrase scriptDeleteScan (b : Tree.ColId) (t : Tree.Target) (c : Tree.Expr) : "{t}から、条件{c}が TRUE の行を除いた後の行を計算する走査（使ってよい列番号：{b}）" := Tree.deleteScan b t c
reading_phrase scriptNoRows (cs : List Tree.Col) : "列{cs}を持つ、0 行の走査" := Tree.noRows cs

/-! ## Script/Translate.lean — MERGE -/

reading_phrase scriptChain (cs : List (Nat × Tree.Clause)) : "番号付きの句{cs}のうち最初に当てはまるものの番号を求める式" note "当てはまる句が無ければ 0。" := Tree.chain cs
reading_phrase scriptWriters (cs : List Tree.Clause) : "句の並び{cs}のうち行を書く句の、番号と値の式の組の並び" note "DELETE の句を除く。番号は、全部の句に 1 から付けたもの。" := Tree.writers cs
reading_noun scriptMergeCols : "MERGEの作業列" note "MERGE を問い合わせに直すときに加える列の一式。" := Tree.MergeCols
reading_phrase scriptMergeColsRow (k : Tree.MergeCols) : "{k}の行番号の列" note "テーブルの行に 1 から付けた番号。" := k.row
reading_phrase scriptMergeColsInTable (k : Tree.MergeCols) : "{k}のテーブル側の目印の列" note "結合の行が、テーブルの行からできていれば TRUE、そのほかでは NULL。" := k.inTable
reading_phrase scriptMergeColsInSource (k : Tree.MergeCols) : "{k}のソース側の目印の列" note "結合の行が、ソースの行からできていれば TRUE、そのほかでは NULL。" := k.inSource
reading_phrase scriptMergeColsAct (k : Tree.MergeCols) : "{k}の句番号の列" note "結合の行に当てはまる句の番号。無ければ 0。" := k.act
reading_phrase scriptMergeColsVals (k : Tree.MergeCols) : "{k}の新しい値の列" := k.vals
reading_phrase scriptMergeColsOther (k : Tree.MergeCols) : "{k}の照合用の行番号の列" note "結合の結果をもう一度読むときの、行番号の列。" := k.other
reading_phrase scriptMergeColsOtherAct (k : Tree.MergeCols) : "{k}の照合用の句番号の列" note "結合の結果をもう一度読むときの、句番号の列。" := k.otherAct
reading_phrase scriptMergeColsFlag (k : Tree.MergeCols) : "{k}の変更の目印の列" note "テーブルの行を、どれかの句が更新するか削除するなら TRUE。" := k.flag
reading_phrase scriptMergeColsNext (k : Tree.MergeCols) : "{k}の次に使える列番号" := k.next
reading_phrase scriptMergeColsMk (a b c d : Tree.Col) (vs : List Tree.Col) (e f g : Tree.Col) (n : Tree.ColId) :
    "行番号：{a}、テーブル側の目印：{b}、ソース側の目印：{c}、句番号：{d}、新しい値：{vs}、照合用の行番号：{e}、照合用の句番号：{f}、変更の目印：{g}、次に使える列番号：{n}からなる作業列"
  := Tree.MergeCols.mk a b c d vs e f g n
reading_phrase scriptMergeColsOf (b : Tree.ColId) (t : Tree.Target) : "{t}の MERGE のために、番号{b}から順に作る作業列" := Tree.mergeCols b t
reading_phrase scriptOldRows (k : Tree.MergeCols) (t : Tree.Target) (n : String) : "{t}の行に{k}の番号を付けたノード{n}を読む走査" := Tree.oldRows k t n
reading_phrase scriptNumberScan (k : Tree.MergeCols) (t : Tree.Target) : "{t}の行に、{k}のうちの行番号の列で 1 からの番号を付ける走査" := Tree.numberScan k t
reading_phrase scriptValueExpr (k : Tree.MergeCols) (cs : List Tree.Clause) (c : Tree.Col × Nat) : "句の並び{cs}と{k}で、列とその位置の組{c}の新しい値を求める式"
  note "行を書く句が当てはまらない行では NULL。" := Tree.valueExpr k cs c
reading_phrase scriptJoinScan (k : Tree.MergeCols) (t : Tree.Target) (n : String) (s : Tree.Scan) (e : Tree.Expr) :
    "ノード{n}にある番号付きの{t}の行と、ソース{s}の行を、条件{e}で結合し、相手の無い行も残す走査（作業列：{k}）" note "FULL JOIN。" := Tree.joinScan k t n s e
reading_phrase scriptActExpr (k : Tree.MergeCols) (cs : List Tree.Clause) : "{k}の目印から行の種類を決め、句の並び{cs}のうち最初に当てはまるものの番号を求める式" note "当てはまる句が無ければ 0。" := Tree.actExpr k cs
reading_phrase scriptWritesExpr (k : Tree.MergeCols) (cs : List Tree.Clause) : "{k}の句番号が、句の並び{cs}の中の行を書く句を指せば TRUE、そのほかでは FALSE になる式" := Tree.writesExpr k cs
reading_phrase scriptActScan (f : Tree.Scan → List Tree.ColId → Tree.Scan) (k : Tree.MergeCols) (t : Tree.Target) (n : String) (s : Tree.Scan) (e : Tree.Expr) (cs : List Tree.Clause) :
    "ノード{n}にある番号付きの{t}の行と、ソース{s}の行の、条件{e}での結合の行ごとに、句の並び{cs}のうち当てはまる句の番号と新しい値を求める走査（作業列：{k}、制限を調べる行の渡し方：{f}）"
  note "書く値が列の制限に反すればエラーになる。" := Tree.actScan f k t n s e cs
reading_phrase scriptKeptScan (k : Tree.MergeCols) (t : Tree.Target) (n a : String) :
    "ノード{n}にある番号付きの{t}の行から、ノード{a}で句の当てはまる行を除いた走査（作業列：{k}）" note "MERGE の後もそのまま残る行。" := Tree.keptScan k t n a
reading_phrase scriptWrittenScan (k : Tree.MergeCols) (t : Tree.Target) (a : String) (cs : List Tree.Clause) :
    "ノード{a}から、句の並び{cs}が{t}に書く行を取り出す走査（作業列：{k}）" note "書かれるテーブルの行に、結合の結果の行が 2 つ以上あれば、エラーになることがある。そのうち 2 つ以上に句が当てはまれば、必ずエラーになる。" := Tree.writtenScan k t a cs
reading_phrase scriptSeveralRows (k : Tree.MergeCols) (a : String) :
    "いまの行に句が当てはまり、そのテーブルの行に、ノード{a}の行が 2 つ以上あれば、エラーになる式（作業列：{k}）" := Tree.severalRows k a
reading_phrase scriptSeveralActs (k : Tree.MergeCols) (a : String) :
    "いまの行のテーブルの行に、句が当てはまるノード{a}の行が 2 つ以上あれば、エラーになる式（作業列：{k}）" := Tree.severalActs k a
reading_phrase scriptMergeScan (k : Tree.MergeCols) (t : Tree.Target) (n a : String) (cs : List Tree.Clause) :
    "句の並び{cs}の MERGE の後の{t}の行を、番号付きの行のノード{n}と結合の結果のノード{a}から計算する走査（作業列：{k}）" := Tree.mergeScan k t n a cs

/-! ## Script/Translate.lean — what is checked, and the nodes -/

reading_phrase scriptAbove (is : List Tree.ColId) : "列番号{is}のどれよりも大きい番号" := Tree.above is
reading_phrase scriptDmlIds (t : Tree.Target) (d : Tree.Dml) : "{t}に対する{d}で既に使われている列番号の並び" note "書き込み先の列と、INSERT と MERGE の行のもとになる走査の列の番号。" := Tree.Dml.ids t d
reading_phrase scriptExprWithin (is : List Tree.ColId) (e : Tree.Expr) : "解析木の式{e}がいまの行から読む列の番号が、どれも{is}にあるかどうか" note "外側の行から読む列は調べない。副問い合わせに渡す列は調べる。" := e.within is
reading_phrase scriptTargetSound (t : Tree.Target) : "{t}が、文を翻訳できる形のテーブルかどうか"
  note "列はどれも値の意味を定めた型を持ち、列の番号に重複が無く、長さの上限は INT64 に収まる。" := t.sound
reading_phrase scriptDmlSound (t : Tree.Target) (d : Tree.Dml) : "{t}に対する{d}が、問い合わせに直せる形かどうか"
  note "INSERT、UPDATE、MERGE の新しい行の式は、列ごとに 1 つずつ並ぶ。UPDATE と DELETE の式は書き込み先の列だけを、MERGE の式は書き込み先とソースの列だけを読む。UPDATE は少なくとも 1 つの列を変える。MERGE では、書き込み先とソースの列の番号が重ならず、ソースだけの行に DELETE を行わない。INSERT の式が読む列は、ここでは調べない。" := Tree.Dml.sound t d
reading_phrase scriptDmlNodes (n : String) (t : Tree.Target) (d : Tree.Dml) : "{t}に対する{d}を直した、最後のノードの名前が{n}である、解析木のノードの並び"
  note "最後のノードが、文の後のテーブルの行を持つ。MERGE は 3 つ、そのほかの文は 1 つのノードになる。" := d.nodes n t

/-! ## Script/Updates.lean — the usual updates -/

reading_phrase scriptUpsert (u i : List Tree.Expr) : "対応する行を式{u}の値に更新し、ソースだけの行からは式{i}の値の行を加える、MERGE の句の並び" := Tree.upsert u i
reading_phrase scriptUpsertClause (s : Tree.Side) : "更新と追加の MERGE で、{s}に当てはまる句の番号"
  note "対応する組では 1（更新）、ソースだけの行では 2（追加）、テーブルだけの行では 0（当てはまる句が無い）。" := Tree.upsertClause s
reading_phrase scriptMatchesOf (s : Tree.Head) (ss : List Tree.Asn) (a : (Tree.Asn × Nat) × List Bool) :
    "番号付きのテーブルの行と対応の組{a}について、ソースの行{ss}（列：{s}）との結合でできる行の並び"
  note "対応は、ソースの各行との条件が TRUE かどうか。対応するソースの行が無ければ、ソース側の列が NULL の 1 行。" := Tree.matchesOf s ss a
reading_phrase scriptUpsertWrites (M : Tree.Meaning) (x : Tree.Ctx) (u i : List Tree.Expr) (j : Tree.Joined Nat) (v : Option (List Value)) :
    "{M}と{x}のもとで、更新の式{u}と追加の式{i}を持つ MERGE が{j}について書く行として、{v}が許される"
  note "対応する組では更新の式の値、ソースだけの行では追加の式の値。テーブルだけの行では、書く行は値なし。" := Tree.Writes M x u i j v
reading_phrase scriptLeftOver (t : Tree.Target) (A : List ((Tree.Asn × Nat) × List Bool)) :
    "番号付きのテーブルの行と対応の組の並び{A}のうち、対応するソースの行を持たない行の、{t}の列の値" := Tree.leftOver t A
reading_phrase scriptUpserted (M : Tree.Meaning) (x : Tree.Ctx) (t : Tree.Target) (ss : List Tree.Asn) (u : List Tree.Expr) (r : Tree.Asn) (bs : List Bool) (v : List Value) :
    "{M}と{x}のもとで、{t}の{r}のソースの行{ss}との対応が{bs}のとき、式{u}で更新する MERGE の後の値として、{v}が許される"
  note "対応するソースの行が無ければ元の値、1 つなら更新の式の値。2 つ以上なら、どの値も許されない。" := Tree.Upserted M x t ss u r bs v
reading_phrase scriptUnmatched (ss : List Tree.Asn) (hs : List (List Bool)) : "ソースの行{ss}のうち、対応の表{hs}で、対応するテーブルの行を持たないもの"
  note "対応の表は、テーブルの行ごとに、ソースの各行との条件が TRUE かどうかを持つ。" := Tree.unmatched ss hs
reading_phrase scriptCommandRewrites (n : String) (c : Tree.Command) : "{c}は、テーブル{n}をいつも書き換える文である"
  note "そのテーブルに対する INSERT、UPDATE、DELETE、MERGE、TRUNCATE か、問い合わせの結果から作る CREATE OR REPLACE TABLE。列だけを書いて空のテーブルを作る文は含めない。" := Tree.Command.rewrites n c

end Flowtract.Words

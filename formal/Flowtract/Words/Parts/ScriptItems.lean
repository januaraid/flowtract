import Flowtract.Words.Trees
import Flowtract.Words.Conversion
import Flowtract.GoogleSql.Tree.Script

/-!
# Words for the statements of a script

How the text of a script is cut into statements, how the calls of its temporary functions are replaced, and how its statements
become nodes (`GoogleSql.Tree.Script`). Each entry was written after reading its definition. Definitions that occur only in the
proofs about MERGE (`Joined`, `Last`, most of `Limits`, `Merged` and `MergeSteps`) have no entry.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words


/-! ## Script.Inline — replacing parts of an answer -/

reading_phrase sxSwap (stop : Proto.Msg → Bool) (f : Nat → Proto.Msg → Option Proto.Msg) (m : Proto.Msg) (n : Nat) :
    "{m}の中を外側から見て、{f}が答えを返すメッセージをその答えに置き換えたものと、次に使う列番号（最初の列番号：{n}、中を見ないメッセージの条件：{stop}）"
  note "置き換えるたびに、列番号を 1 つ使う。" := Tree.swap stop f m n
reading_phrase sxSwapV (stop : Proto.Msg → Bool) (f : Nat → Proto.Msg → Option Proto.Msg) (vs : List Proto.Val) (n : Nat) :
    "値の並び{vs}の中を外側から見て、{f}が答えを返すメッセージをその答えに置き換えたものと、次に使う列番号（最初の列番号：{n}、中を見ないメッセージの条件：{stop}）"
  := Tree.swapV stop f vs n
reading_phrase sxLastColumn (m : Proto.Msg) : "{m}の中に現れる最大の列番号（列番号が現れなければ 0）" := Tree.lastColumn m
reading_phrase sxTally (stop f : Proto.Msg → Bool) (m : Proto.Msg) : "{m}とその中にある、条件{f}に合うメッセージの数（中を数えないメッセージの条件：{stop}）" := Tree.tally stop f m
reading_phrase sxTallyF (stop f : Proto.Msg → Bool) (fs : List (String × List Proto.Val)) :
    "フィールドの並び{fs}の中にある、条件{f}に合うメッセージの数（中を数えないメッセージの条件：{stop}）" := Tree.tallyF stop f fs
reading_phrase sxTallyV (stop f : Proto.Msg → Bool) (vs : List Proto.Val) :
    "値の並び{vs}の中にある、条件{f}に合うメッセージの数（中を数えないメッセージの条件：{stop}）" := Tree.tallyV stop f vs
reading_phrase sxRebuild (σ : Type) (f : σ → Proto.Msg → Proto.Msg × σ) (m : Proto.Msg) (n : σ) :
    "{m}の中のメッセージを、内側から順に{f}で書き換えたものと、その関数が最後に渡したもの（最初に渡すもの：{n}、その型：{σ}）" := Tree.rebuild f m n
reading_phrase sxIsScan (m : Proto.Msg) : "{m}が、解析器の答えの中の走査かどうか" := Tree.isScan m
reading_phrase sxIsScanFn : "解析器の答えの中の走査かどうかを判定する関数" := Tree.isScan
reading_phrase sxTypeOf (n : Nat) (m : Proto.Msg) : "解析器の答えに書かれた、式{m}の型（たどる深さの上限：{n}、見つからなければ値なし）" := Tree.typeOf n m
reading_phrase sxScanMsg (arm type : String) (cols : List Proto.Val) (fs : List (String × List Proto.Val)) :
    "解析器の答えの形で書いた、種別{arm}の走査（メッセージ型：{type}、渡す列：{cols}、ほかのフィールド：{fs}）" := Tree.scanMsg arm type cols fs
reading_phrase sxSingleRow : "解析器の答えの形で書いた、列の無い 1 行だけを渡す走査" := Tree.singleRowMsg
reading_phrase sxColumnMsg (n : Nat) (type : Proto.Msg) : "解析器の答えの形で書いた、番号{n}、型{type}の計算結果の列" := Tree.columnMsg n type
reading_phrase sxValueOf (n : Nat) (type e : Proto.Msg) (params : List Proto.Val) (input : Proto.Msg) :
    "解析器の答えの形で書いた、{input}の行で式{e}を計算して 1 つの値を返す副問い合わせ（出力の列番号：{n}、型：{type}、外側から渡す列：{params}）" := Tree.valueOf n type e params input

/-! ## Script.Inline — temporary functions -/

reading_phrase sxSameName (a b : String) : "名前{a}と{b}が、大文字と小文字の違いを除いて一致するかどうか" := Tree.sameName a b
reading_noun sxScopeTemplate : "解析器が本体を展開する関数" note "ANY TYPE の引数を持つか、本体に問い合わせのある関数。名前、引数の名前と型、結果の型、書かれた本体の文字列を持つ。" := Tree.ScopeTemplate
reading_phrase sxReadItem (env : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) : "答え{m}から読んだ文{it}（解析木の外に尋ねること：{env}、文の前に見えるもの：{s}）"
  note "解析器が本体を展開する関数を呼びうる文では、展開した本体を、書かれた本体の文字列と照らして確かめる。" := Translate.readItem env s it m
reading_noun sxScopeFun : "スクリプトが作った関数"
  note "CREATE TEMP FUNCTION か CREATE OR REPLACE FUNCTION で作った関数。名前、引数の名前と型、結果の型、本体の式を持つ。本体の中で呼ぶ、先に作られた関数は、すでに置き換えてある。" := Tree.ScopeFun
reading_phrase sxScopeFunName (f : Tree.ScopeFun) : "{f}に付けた名前" := f.name
reading_phrase sxScopeFunParams (f : Tree.ScopeFun) : "{f}の引数の名前と型の並び" := f.params
reading_phrase sxScopeFunType (f : Tree.ScopeFun) : "{f}が返す値の型" := f.type
reading_phrase sxScopeFunBody (f : Tree.ScopeFun) : "{f}の本体の式" := f.body
reading_phrase sxScopeFunMk (n : String) (ps : List (String × Tree.Ty)) (t : Tree.Ty) (b : Proto.Msg) :
    "名前：{n}、引数：{ps}、結果の型：{t}、本体：{b}からなる、スクリプトが作った関数" := Tree.ScopeFun.mk n ps t b
reading_phrase sxScriptGroup : "スクリプトが作った関数を解析器に登録するときのグループ名" := Tree.scriptGroup
reading_phrase sxLastingParts (n : String) : "関数の名前{n}の、プロジェクトとデータセットと名前の 3 つの部分（ジョブとともに無くなる関数の名前では値なし）" := Tree.lastingParts? n
reading_phrase sxCallIn (fs : List Tree.ScopeFun) (m : Proto.Msg) : "式{m}が、{fs}のどれかを呼び出す、置き換えのできる形の式であるときの、その関数と引数（そうでなければ値なし）"
  note "SAFE. やヒントの付いた呼び出しと、引数の数か型が関数と合わない呼び出しでは、値なしになる。" := Tree.callIn? fs m
reading_phrase sxIsStill (m : Proto.Msg) : "式{m}が、列、定数、変数、関数の引数のどれか 1 つを読むだけのものかどうか"
  note "このような式は、計算しても失敗せず、いつも同じ値になる。" := Tree.isStill m
reading_phrase sxIsStillFn : "列、定数、変数、関数の引数のどれか 1 つを読むだけの式かどうかを判定する関数" := Tree.isStill
reading_phrase sxQueryFree (m : Proto.Msg) : "式{m}が、問い合わせを含まないかどうか" := Tree.queryFree m
reading_phrase sxQueryFreeFn : "問い合わせを含まない式かどうかを判定する関数" := Tree.queryFree
reading_phrase sxWithArguments (args : List (String × Proto.Msg)) (b : Proto.Msg) : "関数の本体{b}の、引数を読む所を、{args}にある同じ名前の式に置き換えたもの" := Tree.withArguments args b
reading_phrase sxMovedId (k : Nat) (i : Int) : "列の番号{i}を{k}だけ進めたもの" note "負の数は列の番号ではないので、そのまま残す。" := Tree.movedId k i
reading_phrase sxShifted (k : Nat) (m : Proto.Msg) : "{m}の中の列の番号を、すべて{k}だけ進めたもの" := Tree.shifted k m
reading_phrase sxShiftedF (k : Nat) (fs : List (String × List Proto.Val)) : "メッセージの項目の並び{fs}の中の列の番号を、すべて{k}だけ進めたもの" := Tree.shiftedF k fs
reading_phrase sxShiftedV (k : Nat) (id : Bool) (vs : List Proto.Val) : "{vs}の中の列の番号を、すべて{k}だけ進めたもの（列の番号の項目か：{id}）" := Tree.shiftedV k id vs
reading_phrase sxIdsIn (m : Proto.Msg) : "{m}の中の列の番号の一覧" := Tree.idsIn m
reading_phrase sxIdsInF (fs : List (String × List Proto.Val)) : "メッセージの項目の並び{fs}の中の列の番号の一覧" := Tree.idsInF fs
reading_phrase sxIdsInV (id : Bool) (vs : List Proto.Val) : "{vs}の中の列の番号の一覧（列の番号の項目か：{id}）" := Tree.idsInV id vs
reading_phrase sxArgumentColumn (n : Nat) (name : String) (type : Proto.Msg) :
    "解析器の答えの形で書いた、番号{n}の、計算してから渡す引数{name}の列（型：{type}）" note "本体を囲む WITH の式の変数になる。" := Tree.argumentColumn n name type
reading_phrase sxColumnRead (col type : Proto.Msg) : "解析器の答えの形で書いた、同じ行の列{col}を読む式（型：{type}）" := Tree.columnRead col type
reading_phrase sxWithMsg (type : Proto.Msg) (vars : List (Proto.Msg × Proto.Msg)) (e : Proto.Msg) :
    "解析器の答えの形で書いた、変数{vars}を順に計算してから{e}を計算する WITH の式（型：{type}）" := Tree.withMsg type vars e
reading_noun sxPlaced : "場所の決まった引数" note "関数の引数の名前、渡された式、計算してから渡すときの列、型。" := Tree.Placed
reading_phrase sxPlacedMk (n : String) (a c t : Proto.Msg) : "引数の名前：{n}、渡された式：{a}、計算するときの列：{c}、型：{t}からなる、場所の決まった引数" := Tree.Placed.mk n a c t
reading_phrase sxPlacedName (p : Tree.Placed) : "{p}の引数の名前" := p.name
reading_phrase sxPlacedArg (p : Tree.Placed) : "{p}の渡された式" := p.arg
reading_phrase sxPlacedCol (p : Tree.Placed) : "{p}の計算するときの列" := p.col
reading_phrase sxPlacedType (p : Tree.Placed) : "置いた引数{p}の型" := p.type
reading_phrase sxInlineCall (fs : List Tree.ScopeFun) (n : Nat) (m : Proto.Msg) :
    "{m}が関数{fs}の置き換えのできる呼び出しなら本体の式に置き換えたものと、次に使う列番号（最初の列番号：{n}）"
  note "計算の要る引数は、本体を囲む WITH の式の変数になり、1 回だけ計算される。そのエラーは残る。本体の列には、先に新しい番号を付ける。置き換えのできない呼び出しと、ほかの式は、そのまま残る。" := Tree.inlineCall fs n m
reading_phrase sxInlineCallFn (fs : List Tree.ScopeFun) : "関数{fs}の呼び出し 1 つを、本体の式に置き換える処理" := Tree.inlineCall fs
reading_phrase sxInlined (fs : List Tree.ScopeFun) (m : Proto.Msg) : "解析器の答え{m}の中の、関数{fs}の呼び出しを、内側から順に本体の式に置き換えたもの"
  note "計算の要る引数は、本体を囲む WITH の式の変数になり、1 回だけ計算される。SAFE. やヒントの付いた呼び出しなど、置き換えのできないものは、そのまま残る。" := Tree.inlined fs m

/-! ## Script.Items — cutting a script into statements -/

reading_phrase sxPlainStatements : "書かれたまま解析器に渡す文の、構文木での種類の一覧" := Tree.plainStatements
reading_noun sxPart : "スクリプトの部分" note "文、条件、または文の並びの、種類と、文字列の中での場所。" := Tree.Part
reading_phrase sxStatementFlow (n : Nat) (w : Tree.Around) (last : Bool) (m : Proto.Msg) :
    "構文木の文{m}を、分岐とハンドラーと繰り返しのあるスクリプトとして読んだ結果（開く深さの上限：{n}、繰り返しとハンドラーの外か：{last}、周り：{w}、扱わない文があれば断る理由）" := Tree.statementFlow n w last m
reading_phrase sxReturnsIn (p : Tree.Control.Prog Tree.Part) : "文の並び{p}に、繰り返しの外の RETURN があるかどうか" := Tree.returnsIn p
reading_phrase sxQuitsIn (p : Tree.Control.Prog Tree.Part) : "文の並び{p}が、後ろの文に決して進まない（RETURN か RAISE に着く）と、形から分かるかどうか" := Tree.quitsIn p
reading_phrase sxOnward (place : Tree.Part) (q p : Tree.Control.Prog Tree.Part) : "途中に RETURN のある並び{p}の後に、{q}（場所：{place}）を、RETURN で終わらない側に続けたもの（続けられる形でなければ、値が無い）" := Tree.onward place q p
reading_phrase sxScriptFlow (m : Proto.Msg) : "スクリプトの構文木{m}の表す、分岐とハンドラーと繰り返しのあるスクリプト（扱わない文があれば断る理由）" := Tree.scriptFlow m
reading_phrase sxCutsOf (o : Tree.Control.Op Tree.Part) : "並びの文{o}のために切り出すものの並び（作れなければ断る理由）" := Tree.cutsOf o
reading_noun sxCut : "切り出すもの" note "スクリプトの文字列から切り出す場所、そこから作る文の種類、その文を実行するかどうかを決めるフラグ。" := Tree.Cut
reading_phrase sxCutAllowed (c : Tree.Cut) : "{c}が、その場所で扱える文かどうかを確かめた結果（扱えなければ断る理由）" := c.allowed
reading_phrase sxCutItem (sql whole : String) (known : Tree.Declared) (c : Tree.Cut) :
    "スクリプト{sql}の{c}から作る文の種類、解析器に渡す文字列、文の後に宣言されている変数の組（書かれた文：{whole}、文の前に宣言されている変数：{known}、扱わない文なら断る理由）" := c.item sql whole known
reading_phrase sxStructureWords : "スクリプトの構造を書く語のうち、どの文にも条件にも含まれないものの一覧" note "BEGIN、END、IF、THEN、ELSE、CASE、EXCEPTION、WHEN、ERROR、LOOP、WHILE、DO、REPEAT、FOR。" := Tree.structureWords
reading_phrase sxSilent (cs : List Char) : "文字の並び{cs}が、空白、注釈、セミコロン、構造を書く語だけから成るかどうか" := Tree.silent cs
reading_phrase sxOpenName (k : Nat) : "番号{k}のフラグの値を持つ変数の名前" := Tree.openName k
reading_phrase sxCaseName (n : Nat) : "場所{n}から始まる CASE の式の値を持つ変数の名前" := Tree.caseName n
reading_phrase sxSkippedNote : "失敗する実行だけが通る部分を読まなかったことを述べる文" := Tree.skippedNote
reading_phrase sxUnturnedNote : "1 回も繰り返さない FOR の中の文を読まなかったことを述べる文" := Tree.unturnedNote
reading_phrase sxHidesFlag (m : Proto.Msg) : "解析器の答え{m}の中に、条件の値を持つ変数と紛れる名前の列か、STRUCT のフィールドがあるかどうか" := Tree.hidesFlag m
reading_phrase sxConditionText (sql : String) (x : Option Nat) (v : Nat × Nat) :
    "スクリプト{sql}の場所{v}に書かれた条件の SQL の式（比べる CASE の式の始まりの場所：{x}、場所が文字列の外なら断る理由）"
  note "比べる CASE の式があれば、その値を持つ変数と、書かれた式を = で比べる。" := Tree.conditionText sql x v
reading_phrase sxWithOwn (known : Tree.Declared) (n : String) (t : Option String) :
    "宣言されている変数{known}に、Flowtract が作る変数{n}（型：{t}）を加えたもの（同じ名前があれば断る理由）" := known.withOwn n t
reading_noun sxDuty : "切り出す場所から作る文の種類" := Tree.Duty
reading_phrase sxClosing (d : Tree.Duty) (cs : List Char) : "文字の並び{cs}を、条件に属する先頭の空白と閉じ括弧と、残りに分けた組（作る文の種類：{d}）"
  note "条件でなければ、先頭の部分は空。" := Tree.closing d cs

/-! ### Script.Control — branches and handlers -/

reading_noun ctFlow (α : Type) : "{α}を文とする、分岐とハンドラーのあるスクリプト" := Tree.Control.Flow α
reading_noun ctOp (α : Type) : "フラグの付いた{α}" note "分岐の無い並びの文 1 つ。フラグが立っていなければ、何もしない。" := Tree.Control.Op α
reading_noun ctFlags : "フラグの値" note "番号ごとに、立っているかどうか。" := Tree.Control.Flags
reading_noun ctOut (σ : Type) : "状態が{σ}である実行の終わり方" := Tree.Control.Out σ
reading_noun ctWorld (α σ : Type) : "{α}と条件が状態{σ}にすること" note "文ごとの、ありうる結果と、条件ごとの、ありうる値。結果の無い状態があってもよい。" := Tree.Control.World α σ
reading_phrase ctOn {σ : Type} (s : σ) : "状態{s}での成功" := Tree.Control.Out.on s
reading_phrase ctFail {σ : Type} (s : σ) : "状態{s}での失敗" := Tree.Control.Out.fail s
reading_phrase ctEnds {α σ : Type} (W : Tree.Control.World α σ) (p : Tree.Control.Flow α) (s : σ) (o : Tree.Control.Out σ) :
    "{W}のもとで、スクリプト{p}を状態{s}から実行して、{o}になりうる" := p.Ends W s o
reading_phrase ctFails {α : Type} (p : Tree.Control.Flow α) : "スクリプト{p}のどの道も RAISE に行き着くことが、形から分かるかどうか" := p.fails
reading_phrase ctFlat {α : Type} (p : Tree.Control.Flow α) (g : Option Nat) (k : Nat) :
    "スクリプト{p}を分岐の無い文の並びにしたものと、次に使えるフラグの番号（全体に付けるフラグ：{g}、最初に使える番号：{k}、作れなければ断る理由）" := p.flat g k
reading_phrase ctRun {α σ : Type} (W : Tree.Control.World α σ) (ops : List (Tree.Control.Op α)) (x : σ × Tree.Control.Flags) (o : Option (σ × Tree.Control.Flags)) :
    "{W}のもとで、フラグの付いた文の並び{ops}を、状態とフラグの組{x}から実行した結果が{o}でありうる"
  note "結果の値なしは、失敗を表す。" := Tree.Control.Op.Run W ops x o
reading_phrase sxTakeBytes (n : Nat) (cs : List Char) : "文字の並び{cs}を、先頭の{n}バイトと残りに分けた組（長さが足りないか、文字の途中になれば値なし）" := Tree.takeBytes n cs
reading_phrase sxChangesScope (it : Tree.Script.Item) : "スクリプトの文{it}の後に、見えるテーブル、変数、関数のどれかが変わりうるかどうか"
  note "CREATE、DROP、ALTER などの DDL の文と、DECLARE で真になる。" := it.changesScope
reading_phrase sxVariableKey (n : String) : "変数の名前{n}を小文字にそろえたもの" note "変数の名前は、大文字と小文字を区別しない。" := Tree.variableKey n
reading_phrase sxVariableKeyFn : "変数の名前を小文字にそろえる関数" := Tree.variableKey
reading_phrase sxValueText (t : Option String) (e : String) : "変数に入れる値を計算する、式{e}を型{t}に CAST する SQL の文字列（型が値なしなら、式を括弧で囲むだけ）" := Tree.valueText t e
reading_phrase sxItemOf (sql whole : String) (known : Tree.Declared) (s : Tree.Shape) :
    "スクリプト{sql}の文{whole}（構文木での種類：{s}）の、種類、解析器に渡す文字列、文の後に宣言されている変数の組（文の前に宣言されている変数：{known}、扱わない文なら断る理由）" := Tree.itemOf sql whole known s
reading_phrase sxCutItems (d : List Tree.Served) (w : Tree.JobTexts) (sql : String) (l : Bool) (st : Tree.Cutting) (pos : Nat) (cs : List Char) (ps : List Tree.Cut) :
    "スクリプト{sql}（もとの文字列：{w}）の先頭{pos}バイトより後ろの部分{cs}から、並び{ps}のとおりに切り出した文と条件の並び（途中の状態：{st}、契約が宣言した効果：{d}、繰り返しがあるか：{l}、切り出せなければ断る理由）"
  note "その前後と間に、空白、注釈、セミコロン、構造を書く語（BEGIN、END、IF、THEN、ELSE、CASE、EXCEPTION、WHEN、ERROR、LOOP、WHILE、DO、REPEAT、FOR）のほかの文字があれば、断る。" := Tree.cutItems d w sql l st pos cs ps

/-! ## Script.Limits — the functions the translation of a script adds -/

reading_phrase sxLengthOf (v : Value) : "値{v}に対する LENGTH の結果"
  note "NULL なら NULL、STRING なら文字数、BYTES ならバイト数（INT64 の範囲を超えればエラー）、ほかの型の値なら型の誤りのエラー。" := Tree.lengthOf v
reading_phrase sxHelpers (M : Tree.Meaning) : "{M}では、スクリプトの翻訳が書き加える関数が、GoogleSQL の意味を持つ"
  note "ROW_NUMBER、IS NULL、LENGTH、整数の大小の比較が GoogleSQL のとおりの結果を返すことと、IS NULL、LENGTH、大小の比較、IF、値を比べる形の CASE が外部の処理の呼び出しでないこと、関数の呼び出しの一部だけが失敗する動きが無いこと、RAND() < 0.5 が、TRUE にも FALSE にもなりうること。" := Tree.Helpers M

/-! ## Script.Local — the columns an expression reads -/

reading_phrase sxReadsAll (es : List Tree.Expr) : "解析木の式の並び{es}が、いまの行から読む列の番号の一覧" note "副問い合わせに渡す列を含み、外側の問い合わせの列は含まない。" := Tree.Expr.readsAll es

/-! ## Script.MergeSteps — a table that can be written again -/

reading_phrase sxSettled (M : Tree.Meaning) (x : Tree.Ctx) (t : Tree.Target) : "{M}と{x}のもとで、{t}から読むどの行も、列の型でもう一度書き込んで値が変わらない"
  note "書き込むときに、NULL の配列は空の配列になる。書き込まれた行は、もう一度書き込んでも変わらない。" := t.Settled M x

/-! ## Script.Moved — statements over tables with other names -/

reading_phrase sxStmtRename (f : Tree.Swap) (s : Tree.Stmt) : "問い合わせ文{s}の、テーブルを読む走査を、{f}で置き換えたもの" := Tree.Stmt.rename f s
reading_phrase sxSameTables (p : String → Bool) (f : String → String) (T U : Tree.Tables) :
    "条件{p}に合うどの名前のテーブルも、{T}での内容が、名前を{f}で付け替えた{U}での内容と同じである" := Tree.SameTables p f T U
reading_phrase sxClauseRename (f : Tree.Swap) (c : Tree.Clause) : "MERGE の句{c}の式の、テーブルを読む走査を、{f}で置き換えたもの" := Tree.Clause.rename f c
reading_phrase sxTargetRename (f : String → String) (t : Tree.Target) : "{t}の、テーブルの名前だけを、{f}で付け替えたもの" := Tree.Target.rename f t
reading_phrase sxDmlRename (f : Tree.Swap) (d : Tree.Dml) : "行を変える文{d}の式と走査の、テーブルを読む走査を、{f}で置き換えたもの" := Tree.Dml.rename f d

/-! ## Script.Nodes — the nodes of a script -/

reading_phrase sxCommandRename (f : String → String) (c : Tree.Command) : "スクリプトの文{c}が読むテーブルの名前を、{f}で付け替えたもの"
  note "INSERT、UPDATE、DELETE、MERGE、TRUNCATE では、行を変えるテーブルの名前も付け替える。CREATE で作るテーブルと変数の名前は変えない。" := Tree.Command.rename f c
reading_noun sxGuessed : "Flowtract がスクリプトから計算したことを確かめる ASSERT に付ける説明" := Tree.guessed
reading_noun sxGuessNote : "Flowtract がスクリプトから計算したことを確かめる ASSERT の、説明の文" := Tree.guessNote
reading_noun sxGuessColumn : "Flowtract がスクリプトから計算したことを確かめる条件の値の、列の名前" := Tree.guessColumn
reading_phrase sxCheckName (h c : String) : "ノード{h}の列{c}の条件の値を確かめるノードの名前" := Tree.checkName h c
reading_noun sxUntrue : "TRUE でない条件のエラーに添える文字列の定数" := Tree.untrue
reading_phrase sxCheckStmt (h : String) (c : Tree.Col) : "1 行のテーブル{h}の列{c}が TRUE でなければエラーになる問い合わせ文"
  note "ASSERT の文を、パイプラインのノードにするときに使う。条件の値は、先にテーブル{h}に入れてある。FALSE でも NULL でもエラーになる。" := Tree.checkStmt h c
reading_phrase sxCheckNode (h : String) (c : String × Tree.Col) : "ノード{h}に入れた条件の値を、その列{c}で確かめるノード" note "TRUE でなければエラーになる。" := Tree.checkNode h c
reading_phrase sxNth (h : String) (p : (String × String × Tree.Col) × Nat) : "テーブル{h}から、{p}が示す 1 列を取り出すノード"
  note "組は、ノードの名前、出力の列名、列、テーブルでの列の位置（0 から数える）。複数の変数に一度に値を入れる文で、変数ごとに 1 つ作る。" := Tree.nth h p
reading_phrase sxNoScript {α : Type} (what found expected : String) : "スクリプトの{what}を断るという答え（見つかったもの：{found}、受け付けるもの：{expected}）" := (Tree.noScript what found expected : Tree.V α)

end Flowtract.Words

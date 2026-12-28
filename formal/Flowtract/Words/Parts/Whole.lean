import Flowtract.Words.Parts.Rewrites
import Flowtract.GoogleSql.Tree.Script.Followed
import Flowtract.GoogleSql.Tree.Script.Listed
import Flowtract.GoogleSql.Tree.Script.Marked

/-!
# Flowtract.Words.Parts.Whole — words for a whole script with branches, and for the rounds of a FOR

Human names for the definitions in the propositions about what a script with branches and the list of statements written for it can do (`Script.Followed`), and about the rows that
the rounds of a FOR take (`Script.Listed`), written after reading each definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## A whole script -/

reading_noun whParts (α : Type) : "{α}ごとの、読んだ文と条件" note "使う関数の意味、読める変数、文、条件の式。" := Tree.Parts α
reading_phrase whRead {α : Type} (R : Tree.Parts α) (a : α) : "{R}で、{a}を読んである" note "必ず失敗する分岐の中のように、実行しない部分は読まない。" := R.read a
reading_phrase whMeaning {α : Type} (R : Tree.Parts α) (a : α) : "{R}での、{a}の関数の意味" := R.meaning a
reading_phrase whVars {α : Type} (R : Tree.Parts α) (a : α) : "{R}での、{a}が読める変数" := R.vars a
reading_phrase whStmt {α : Type} (R : Tree.Parts α) (a : α) : "{R}での、文{a}を読んだもの" := R.stmt a
reading_phrase whCond {α : Type} (R : Tree.Parts α) (a : α) : "{R}での、条件{a}の式" := R.cond a
reading_phrase whDoes {α : Type} (R : Tree.Parts α) (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (G : Tree.Meaning → String → List Value → Prop) (W : Tree.Control.World α Tree.State) :
    "{W}がすることは、{R}で読んだ部分については、その文と式に許されることと、文と条件のそれぞれの始まる前に{G}の許す行が消えることに限る（前からあるか：{E}、前の内容：{S}）" := R.Does E S G W
reading_noun whPlace : "並びの途中で分かっていること" note "値の入った条件の変数、値を持つ変数、条件の下で宣言する変数のうち、もう値が入っているかもしれないもの、テーブルについて分かっていること。" := Tree.Place
reading_phrase whFlags (p : Tree.Place) : "{p}のうち、値の入った条件の変数の番号" := p.flags
reading_phrase whPlaceVars (p : Tree.Place) : "{p}のうち、値を持つ変数" := p.vars
reading_phrase whTables (p : Tree.Place) : "{p}のうち、テーブルについて分かっていること" := p.tables
reading_noun whKnownTables : "テーブルについて分かっていること" note "在って行の型が合うテーブルと、無いテーブルの名前。" := Tree.KnownTables
reading_phrase whKnownHold (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (k : Tree.KnownTables) :
    "{st}で、テーブルが{k}のとおりである（前からあるか：{E}、前の内容：{S}）" note "在るとしたテーブルの行は、もう一度書き込んでも変わらない。無いとしたテーブルは、文が消したか、前から無く、まだ作っていない。" := k.Hold E S st
reading_phrase whReady (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (st : Tree.State) (t : Tree.Target) :
    "{st}で、テーブル{t}があり、その行をもう一度書き込んでも変わらない（前からあるか：{E}、前の内容：{S}）" := t.Ready E S st
reading_phrase whAll {α : Type} (R : Tree.Parts α) (n : Nat → String) (P : String → Bool) (p : Tree.Place) (ops : List (Tree.Control.Op α))
    (ws : List (Tree.Meaning × Tree.VarTypes × Tree.Original)) (q : Tree.Place) :
    "{ws}は、並び{ops}の要素のために書いた文を、順に読んだものである（書かれた文と条件：{R}、条件の変数の名前：{n}、加えた変数の名前か：{P}、始まり：{p}、終わり：{q}）"
  note "条件の無い文は書かれたまま。条件の下の文は、書かれた文に、条件の変数を付けたもの。ほかは、条件を確かめる文、失敗する文、条件を変数に入れる文、変数に先に NULL を入れておく文。" := Tree.Control.Op.All R n P p ops ws q
reading_phrase whMore (P : String → Bool) (E : String → Option Bool) (S : Tree.Meaning → Tree.Tables) (s t : Tree.State) :
    "{t}は、{s}に、名前が{P}に当たる変数と、前からある内容のままのテーブルを加えただけのものである（前からあるか：{E}、前の内容：{S}）" := s.More P E S t
reading_phrase whSettled (τ : Tree.VarTypes) (st : Tree.State) : "{st}で、{τ}のどの変数も、もう一度書き込んでも変わらない値を持つ" := st.Settled τ

reading_names Flowtract.GoogleSql.Tree.written_permits : "α" => "文の名前", "R" => "書かれた内容", "E" => "前からあるか", "S" => "前の内容", "G" => "消えていてよい行", "W" => "実行の動作", "P" => "加えた変数の名前か",
  "name" => "条件の変数の名前", "r" => "分岐のあるスクリプト", "ops" => "書き直した並び", "k" => "条件の変数の数", "ws" => "書いた文の並び", "p" => "始まりの知識", "q" => "終わりの知識",
  "s" => "始まりの状態", "i" => "番号", "j" => "別の番号", "n" => "変数", "t" => "終わりの状態", "t'" => "並びの終わりの状態", "e" => "エラー"

/-! ## The rounds of a FOR -/

reading_phrase whListed (k n : Nat) : "{n}回繰り返す FOR の、{k}回目（先頭が 0）の前に読む問い合わせという種類" := Tree.ItemKind.listed k n
reading_phrase whDeclare (ns : List String) (b : Bool) : "変数{ns}の宣言という種類（DEFAULT があるか：{b}）" := Tree.ItemKind.declare ns b
reading_phrase whRefill (cs : List String) : "契約の述べる処理が行だけを変えるテーブルの行を、書かれた INSERT の行（結果の列：{cs}）に入れ替える文という種類" := Tree.ItemKind.refill cs
reading_phrase whFits (ns : List String) : "2 つ以上の変数{ns}への INTO の問い合わせの、列の型を確かめる文という種類" := Tree.ItemKind.fits ns
reading_phrase whSameTypes (s : Tree.Scope) (ns : List String) (q : Tree.Stmt) : "{q}の列が、数も型も、{s}での変数{ns}と同じかどうか" := s.sameTypes ns q
reading_phrase whItemKind (it : Tree.Script.Item) : "{it}の種類" := it.kind
reading_phrase whBlank (k : Tree.ItemKind) : "{k}が、DEFAULT の無い DECLARE であるかどうか" := k.blank
reading_phrase whOutputTypes (m : Proto.Msg) : "解析器の答え{m}の、出力の列の名前と型の並び（無ければ値なし）" := Tree.outputColumns? m
reading_phrase whSteps (env : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) (read : Proto.Msg → Tree.V (Tree.RawStmt × List (Tree.Col × String))) :
    "文{it}を、解析器の答え{m}から、読み方{read}で読んだ、することの並びと、その後に見えるもの（文の前に見えるもの：{s}、環境：{env}、読めなければ断る理由）" := it.steps env s m read
reading_phrase whAsserted (c : Tree.Command) : "文{c}が ASSERT なら、その問い合わせ" := c.asserted
reading_names Flowtract.GoogleSql.Tree.steps_keyed : "may" => "書いてよいテーブル", "others" => "ほかのテーブルの最後の版", "target" => "対象のテーブル", "final" => "最後の版の名前", "i" => "最初の文の番号",
  "s" => "文の並びの前の状態", "s'" => "文の並びの後の状態", "cs" => "文の並び", "ns" => "作ったノード", "ms" => "計算のノードの名前", "x" => "ノード", "c" => "文", "q" => "問い合わせ", "σ" => "名前の付け替え"
reading_names Flowtract.GoogleSql.Tree.commands_unkeyed : "s" => "文の前の範囲", "place" => "文の場所", "joined" => "変数の表", "st" => "著者の文", "r" => "読んだ結果", "c" => "文"
reading_names Flowtract.GoogleSql.Tree.steps_blank : "env" => "読み取りの環境", "s" => "見えるもの", "it" => "文", "m" => "解析器の答え", "m'" => "別の答え", "read" => "読み方",
  "read'" => "別の読み方"
reading_phrase whRow (x : String) (fs : List (String × Option (Nat × Nat) × Tree.Cell)) (q : Nat × Nat) (k n : Nat) :
    "{n}回繰り返す FOR の{k}回目（先頭が 0）に、変数{x}へ、{fs}の定数を並べた STRUCT を入れる文という形（問い合わせの場所：{q}）" := Tree.Shape.row x fs q k n
reading_noun whCell : "FOR の行の値" note "書かれた定数の場所か、GENERATE_ARRAY の要素の整数。" := Tree.Cell
reading_phrase whCellAt (p : Nat × Nat) : "場所{p}に書かれた定数" := Tree.Cell.at_ p
reading_phrase whCellNumber (i : Int) : "GENERATE_ARRAY の要素の整数{i}" := Tree.Cell.number i
reading_phrase whCellNull (t : String) : "型{t}の NULL" := Tree.Cell.null t
reading_phrase whUnturned (x : String) (q : Nat × Nat) : "変数{x}の、1 回も繰り返さない FOR という形（問い合わせの場所：{q}）" := Tree.Shape.unturned x q
reading_phrase whGenerates (M : Tree.Meaning) : "{M}で、GENERATE_ARRAY（整数の引数）と、要素を並べた配列が、GoogleSQL の意味を持つこと" := Tree.Generates M
reading_phrase whMakeArrayName : "要素を並べた配列の、解析器での名前" := Tree.makeArrayName
reading_phrase whGenerateName : "GENERATE_ARRAY の、解析器での名前" := Tree.generateName
reading_names Flowtract.GoogleSql.Tree.generates_meaning : "D" => "宣言", "w" => "世界", "n" => "ノードの名前", "e" => "外部の処理"
reading_phrase whPieces (d : List Tree.Served) (sql w : String) (st : Tree.Cutting) (c : Tree.Cut) :
    "スクリプト{sql}から切り出す{c}の、解析器に渡す文と、並べて渡す文と、後の{st}（宣言：{d}、文字列：{w}、書けなければ断る理由）" := c.pieces d sql w st
reading_phrase whTextAt (sql : String) (p : Nat × Nat) : "{sql}の、場所{p}の文字列（場所が正しくなければ値なし）" := Tree.textAt sql p

reading_names Flowtract.GoogleSql.Tree.row_pieces : "served" => "宣言一覧", "sql" => "スクリプト", "whole" => "書かれた文字列", "st" => "途中の状態", "c" => "切り出すもの", "r" => "書いた文", "name" => "変数の名前",
  "fields" => "項目の場所", "q" => "問い合わせの場所", "k" => "回の番号", "n" => "回数", "p" => "並べて渡す文"
reading_names Flowtract.GoogleSql.Tree.for_round : "M" => "関数の意味", "T" => "テーブルの内容", "env" => "読み取りの環境", "s" => "見えるもの", "it" => "問い合わせの文", "it'" => "後の文", "m" => "解析器の答え",
  "m'" => "後の文の答え", "x" => "読んだ結果", "y" => "後の文の結果", "k" => "回の番号", "n" => "回数", "q" => "問い合わせ", "joined" => "足す変数のテーブル", "rows" => "行の並び", "row" => "その回の行",
  "res" => "結果", "K" => "返す行", "o" => "変数の残る文", "ds" => "呼び出しの定義", "a" => "代入の文", "fs" => "項目の並び"
reading_names Flowtract.GoogleSql.Tree.unturned_pieces : "served" => "宣言一覧", "sql" => "スクリプト", "whole" => "書かれた文字列", "st" => "途中の状態", "c" => "切り出すもの", "r" => "書いた文",
  "name" => "変数の名前", "q" => "問い合わせの場所"
reading_names Flowtract.GoogleSql.Tree.for_unturned : "M" => "関数の意味", "T" => "テーブルの内容", "env" => "読み取りの環境", "s" => "見えるもの", "it" => "問い合わせの文", "m" => "解析器の答え",
  "x" => "読んだ結果", "k" => "回の番号", "q" => "問い合わせ", "joined" => "足す変数のテーブル", "res" => "結果"

end Flowtract.Words

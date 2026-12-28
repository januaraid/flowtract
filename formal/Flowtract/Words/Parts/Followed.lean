import Flowtract.GoogleSql.Tree.Script.CopiesBack
import Flowtract.Words.Parts.Scripts
import Flowtract.Words.Parts.Zone
import Flowtract.Words.Parts.Cases
import Flowtract.Words.Parts.Knowable
import Flowtract.Words.EngineArtifact
import Flowtract.Translate.Followed

/-!
# Flowtract.Words.Parts.Followed — words for what holds of the texts a delivered translation was read from

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## The way there (`Translate.Followed`) -/

reading_phrase flEveryNode (sha : ByteArray → String) (i : Translate.StepInput) (d : Translate.Delivered)
    (P : Proto.Descriptors → List Translate.ContractDecl → Adapter.RawNode → Prop) :
    "{i}から渡された{d}の、どのノードについても、もとになった成果物のノードが、次を満たす：{P}（SHA-256 は{sha}で求める）"
  note "ノードは、読み取りの報告にある、同じ名前のもの。" := Translate.EveryNode sha i d P
reading_phrase flOfScripts (i : Translate.StepInput) (d : Translate.Delivered) (P : Translate.Desk → Tree.Scope → List String → Prop) :
    "クエリのほかにも SQL を送るなら、作成、更新、全件更新で送るどのスクリプトも、次を満たすという条件：{P}（{i}と{d}の、答えと宣言で読む）"
  note "作成のスクリプトは必ず送り、増分更新のノードは更新のスクリプトも送る。どれも最後まで読んである。依存先のテーブルの宣言は、渡されたそのノードを読んだときのもの。クエリの結果を書くだけのノードについては、何も述べない。" := Translate.OfScripts i d P
reading_phrase flScripted (i : Translate.StepInput) (d : Translate.Delivered) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl) (raw : Adapter.RawNode) (ts : List Schema.Table) :
    "{ts}は、{i}から渡された{d}の、{raw}と同じ名前のノードを読んだときに宣言した依存先のテーブルであり、そのノードの送るどのスクリプトも、それを宣言して最後まで読んである（契約：{cs}、メッセージの型の表：{ds}）"
  note "渡されたノードの処理は、その宣言で読んだ答えから来たものである。作成のスクリプトは必ず送り、増分更新のノードは更新のスクリプトも送る。" := Translate.Scripted i d ds cs raw ts
reading_phrase flOfTexts (Q : List Tree.Served → Tree.JobTexts → String → Proto.Msg → List Tree.Script.Item → Prop) :
    "どのジョブの文字列も、解析器の答えから文の並びに切ってあり、その並びが次を満たすという条件：{Q}" := Translate.OfTexts Q
reading_phrase flOfStatements (Q : Translate.Desk → Translate.ReadItem → Prop) : "読んだどの文も、次を満たすという条件：{Q}" := Translate.OfStatements Q
reading_phrase flReadWith (i : Translate.StepInput) (d : Translate.Delivered) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl) (raw : Adapter.RawNode) (ts : List Schema.Table) :
    "{ts}は、{i}から渡された{d}の、{raw}と同じ名前のノードを読んだときに宣言した依存先のテーブルである（契約：{cs}、メッセージの型の表：{ds}）"
  note "どの表の列も、渡されたスキーマの宣言か、それより前のノードの処理が作る列である。渡されたそのノードの処理は、その宣言で読んだ答えから来たものである。" := Translate.ReadWith i d ds cs raw ts
reading_phrase flOfQuery (i : Translate.StepInput) (d : Translate.Delivered) (Q : Adapter.RawNode → String → Proto.Msg → Prop) :
    "送るのがクエリだけなら、{d}のそのノードを読んだときに宣言した依存先のテーブルのもとで、それが{i}の解析器の答えで読んであり、文字列と答えが次を満たすという条件：{Q}"
  note "プログラムが作るテーブルでは、契約から書いた問い合わせについて述べる。" := Translate.OfQuery i d Q
reading_phrase flFinished (ds : Proto.Descriptors) (rs : List Translate.Response) (f : Translate.Fixed) (d : Translate.Delivered) (done : List Translate.Done) :
    "{done}は、{d}を渡した実行の、読み終えたノードの並びである（決まっているもの：{f}、解析器の答え：{rs}、メッセージの型の表：{ds}）"
  note "ノードどうしを比べる検査を通っている。どれも成果物のノードを読んだもので、前提が、渡されたものに載っている。" := Translate.Finished ds rs f d done
reading_phrase flExternalTexts : "プログラムが作るテーブルについて、外部で確認する文の一覧" := Translate.externalTexts

reading_phrase flReadItemBefore (z : Translate.ReadItem) : "{z}の前に見えるもの" := z.before
reading_phrase flReadItemItem (z : Translate.ReadItem) : "{z}の、解析器に渡した文" note "解析器が本体を展開する関数を呼びうる文では、書かれた文の後に、その本体の文字列を続けたもの。" := z.item
reading_phrase flReadItemWritten (z : Translate.ReadItem) : "{z}の、書かれた文" := z.written
reading_phrase flReadItemAnswer (z : Translate.ReadItem) : "{z}についての解析器の答え" := z.answer

/-! ## Statements of a script (`GoogleSql.Tree.Script.Items`, `Functions`) -/

reading_noun flTransactionsEnd : "トランザクションの始まりと終わりが、切り出した並びに交互に現れ、どれも並びの中で終わること" := Tree.TransactionsEnd
reading_noun flLoopsWritten : "文の並びが、繰り返しを計算した回数だけ書き並べたものから作ってあり、書き並べたものが失敗しえず、結果の無い文にも行き着かないなら、繰り返しのあるスクリプトも、その回数を超えて続かず、書き並べたものも成功する状態で成功すること"
  := Tree.LoopsWritten
reading_noun flEffectsDeclared : "スクリプトの作らない手続きの呼び出しは、契約が宣言した効果に置き換えてあり、EXECUTE IMMEDIATE は、計算した文字列と同じことを確かめる ASSERT とその文字列から書いた文か、契約が宣言した効果に置き換えてあること"
  := Tree.EffectsDeclared
reading_phrase flDeclares (d : List Tree.Served) (its : List Tree.Script.Item) (w s : String) (es : List String) (v : Nat → Option String) (all : Option (List String)) :
    "{its}は、{w}の処理{s}（引数の式：{es}、結果の入る変数：{v}、INTO の変数：{all}）の代わりに、{d}の契約が宣言した効果を置いたものである"
  note "引数の値を変数に入れる文と、宣言されたテーブルと、結果の場所の変数のどれにも、その引数で契約の関数を呼んだ結果を入れる文がある。テーブルも結果も挙げない契約は、ASSERT で呼ぶ。宣言されたテーブルと変数をちょうど挙げて、宣言が効果の全部であることを確かめる前提もある。" := Tree.Declares d its w s es v all
reading_phrase flMade (d : List Tree.Served) (w : Tree.JobTexts) (sql : String) (m : Proto.Msg) (its : List Tree.Script.Item) (p : Tree.Control.Prog Tree.Part)
    (ops : List (Tree.Control.Op Tree.Part)) (cs : List Tree.Cut) :
    "スクリプト{sql}（構文木：{m}、もとの文字列：{w}、宣言：{d}）から作った{its}の、途中のものは、回数を書き入れた{p}、書き並べた{ops}、切り出した{cs}である" := Tree.Script.Made d w sql m its p ops cs
reading_phrase flReads (sql : String) (c : Tree.Cut) (t : String) : "{c}の、スクリプト{sql}に書かれたままの文字列は{t}である" := Tree.Cut.Reads sql c t
reading_phrase flAround (o : Tree.Surroundings) (n : Adapter.RawNode) (p : String) (s : Tree.Scope) (ts : List String) : "{p}の実行で送る文字列{ts}は、{n}のジョブを順に並べ、書かれた SQL を、書かれたとおり、テーブルに書く文の前か後か、別のジョブに置いたものである（最初の文の前に見えるもの：{s}、そのうち文が書いてよいほかのテーブル：{o}）"
  note "テーブルに書く文は、ノードの宣言から書いたものである。更新の文は、最初の文の前に見える自分のテーブルの、列の名前で書いてある。空白だけのものは除いてある。" := Translate.SentAround o n p s ts
reading_phrase flKeepsSplit (s s' : Tree.Scope) (st : Tree.RawStmt) : "{s}の後に{s'}を残す{st}が、在るテーブルの分割とクラスタ化を変えない"
  note "置き換える、CLONE でない CREATE OR REPLACE TABLE では、分割とクラスタ化が分かっていて同じである。ALTER TABLE は、それに使われていると分かる列に触れない。" := Tree.KeepsSplit s s' st
reading_phrase flTemporary (m : Proto.Msg) : "答え{m}が一時的な関数を作るものかどうか" := Translate.forThisJob m
reading_phrase flChecked (E : Tree.Env) (z : Translate.ReadItem) : "{z}は、変換が文ごとに行う検査を通っている（読み取りの環境：{E}）"
  note "変数を読む所と関数の呼び出しだけを書き直したこと、次の文の一部で終わらないこと、Flowtract が自分で使う名前と紛れる列が無いこと、残る関数の本体が一時的な関数を呼ばないこと。" := Translate.CheckedItem E z
reading_phrase flNamesKind (E : Tree.Env) (k o : String → Option String) (z : Translate.ReadItem) :
    "{z}が対象の種類を書く文（DROP、GRANT、ALTER や、ビュー、外部テーブル、モデルを作る文など）なら、対象の分かる種類（{k}）と、文に書かれた種類が同じであり、モデルの文なら、{o}が、同じ名前のほかのものを挙げない（読み取りの環境：{E}）" := Translate.NamesKind E k o z
reading_phrase flDropOn (o : String) (q : Bool) (k : Option String) : "{o}を消す文（IF EXISTS：{q}）の後に、その名前で在るもの（前に在るものの種類：{k}）" note "値なしは、文が失敗すること。" := Translate.dropOn o q k
reading_phrase flPlaced (m : List (List String)) (job : List Adapter.Piece) (ts : List (List String)) :
    "ジョブ{job}の本体の場所に文{m}を入れると、前と後の SQL の間にそれを置いた{ts}になる" note "本体の文が無いジョブは、書かれた SQL だけの、1 つのジョブのままである。" := Adapter.Piece.Placed m job ts
reading_phrase flMadeBy (t : Translate.Desk) (z : Translate.ReadItem) (g : Tree.ScopeFun ⊕ Tree.ScopeTemplate) : "{g}は、{t}で読んだ{z}が作る関数で、名前、引数の名前、結果の型、本体は、その文にあるものである"
  := Translate.MadeBy t z g
reading_phrase flDefines (f : Tree.RawFunction) (g : Tree.ScopeFun ⊕ Tree.ScopeTemplate) : "{g}の名前、引数の名前、結果の型、本体は、{f}にあるものである" := Tree.Defines f g

reading_phrase flCovers (cs : List Char) (its : List Tree.Script.Item) : "文の並び{its}の書かれたままの文字列は、{cs}を順に覆い、その外にあるのは、空白、注釈、セミコロン、スクリプトの構造を書く語だけである"
  := Tree.Covers cs its

/-! ## Default values -/

reading_phrase flReadDefault (e : Tree.Rule Proto.Msg Tree.Expr) (m : Proto.Msg) : "規則{e}で、テーブルを定義する文の{m}を読んだ、列の既定の値"
  note "読めないものは、理由とともに、分からない値とする。" := Tree.readDefault e m
reading_phrase flAtWriting (e : Tree.Rule Proto.Msg Tree.Expr) (m : Proto.Msg) : "式{m}の、現在の時刻の呼び出しを、行が書かれる時点の、分からない値に置き換えたもの（読む規則：{e}）" := Tree.atWriting e m
reading_phrase flNowKinds (m : Proto.Msg) : "{m}の中の、現在の時刻を使う所の種類の一覧" := Tree.nowKinds m

reading_phrase flStructDepends (sql : String) (m : Proto.Msg) : "SQL：{sql}についての答え{m}に、STRUCT(…) の中の、値が既定のタイムゾーンによりうる定数があるかどうか" := Tree.structDepends sql m

/-! ## Texts around the query -/

reading_phrase flHooksSent (c : Adapter.Dbt.Context) (key : String) (e : Adapter.Json) (sent : List String) :
    "{sent}は、dbt のモデル{e}の、名前{key}のフックのうち dbt が実行するものの SQL の、空白だけのものを除くすべてを、書かれた順に並べたものである（文脈は{c}）"
  note "SQL の中のテーブルを指す語は、名前に置き換えてある。" := Adapter.Dbt.HooksSent c key e sent

/-! ## The entries of the artifact -/

reading_phrase flEntry (i : Adapter.ReadInput) (n : Adapter.RawNode) : "{n}を読み取った要素が、{i}の成果物にあり、その要素に、読み取りの規則が挙げる、対応範囲外の理由は 1 つも無い"
  note "前までの実行が残した内容を表すノードは、要素からではなく、作者の宣言から作ったものである。名前、種別、SQL、宣言された更新と送るジョブは、その要素から作ったものである。送るジョブの前に、呼ぶ関数を定義するほかのノードの SQL を加えることがある。前後の文がほかのテーブルを書くビューでは、ビューと、その文だけを持つノードとの、どちらか一方である。" := Adapter.EntrySettled i n
reading_phrase flDataformAlone (t : Adapter.Json) : "Dataform のテーブル{t}の設定のうち、ツールが文にそのまま書き入れる文字列は、どれも、書き入れる場所を終わらせない"
  note "更新の宣言の文字列、分割の式、クラスタ化の列、additionalOptions の値について言う。" := Adapter.Dataform.TextsAlone t
reading_phrase flDbtAlone (e : Adapter.Json) : "dbt の要素{e}の設定のうち、dbt が文にそのまま書き入れる文字列は、どれも、書き入れる場所を終わらせない"
  note "更新の宣言の文字列、強制する契約の列の名前と型、OPTIONS に書かれる設定について言う。" := Adapter.Dbt.TextsAlone e
reading_phrase flDbtFunctionAlone (e : Adapter.Json) : "dbt の関数の要素{e}の、引数の名前と型、結果の型、本体は、どれも、書き入れる場所を終わらせない" := Adapter.Dbt.FunctionTextsAlone e
reading_phrase flSettled (i : Adapter.ReadInput) (n : Adapter.RawNode) : "{n}を読み取った要素が、{i}の成果物にあり、その設定のうち、ツールが文にそのまま書き入れる文字列は、どれも、書き入れる場所を終わらせない"
  note "前までの実行が残した内容を表すノードは、作者の宣言から作ったもので、設定を持たない。Dataform の操作では、要素があることだけを言う。操作は、書かれた SQL のほかに何も送らない。" := Adapter.TextsSettled i n

/-! ## Names in the theorems -/

reading_names Flowtract.Adapter.Dbt.hooks_kept : "ctx" => "読み取りの文脈", "inc" => "増分実行のコンパイル結果", "fr" => "全件更新のコンパイル結果", "e" => "モデルの要素", "path" => "実行の種類",
  "before" => "前のフック", "job" => "本体のジョブ", "after" => "後のフック"
reading_names Flowtract.Adapter.jobs_earlier : "n" => "ノード", "t" => "書き込み先", "path" => "実行の種類", "js" => "送るスクリプト", "rest" => "本体から後のスクリプト"
reading_names Flowtract.Adapter.jobs_texts : "n" => "ノード", "t" => "書き込み先", "path" => "実行の種類", "js" => "送るスクリプト", "main" => "書き込む文", "job" => "書かれたジョブ"
reading_names Flowtract.Translate.step_split : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "t" => "読み取りの材料", "z" => "読んだ文", "ddl" => "定義の文かどうか",
  "st" => "書かれた文", "joined" => "結合の列"
reading_names Flowtract.Translate.step_reads : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "t" => "読み取りの材料", "z" => "読んだ文"
reading_names Flowtract.Translate.step_items_checked : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "t" => "読み取りの材料", "z" => "読んだ文"
reading_names Flowtract.Translate.step_around : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "tables" => "宣言した表", "path" => "実行の種類",
  "before" => "初めの範囲", "texts" => "送る文字列", "commands" => "読んだ文の並び", "s" => "終わりの範囲"
reading_names Flowtract.Translate.step_transactions : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_effects : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_loops : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.step_called : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "before" => "初めの範囲", "texts" => "送る文字列",
  "t" => "読み取りの材料", "z" => "読んだ文", "z'" => "関数の定義文", "g" => "呼べる関数"
reading_names Flowtract.Translate.step_unnoted : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "sql" => "ノードのSQL", "m" => "解析器の答え", "c" => "式", "l" => "定数"
reading_names Flowtract.Translate.step_unnoted_scripts : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "z" => "読んだ文", "l" => "定数"
reading_names Flowtract.Translate.step_settled : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "z" => "読んだ文", "l" => "定数", "c" => "式"
reading_names Flowtract.Translate.step_external : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "ds" => "記述子", "cs" => "契約の一覧", "raw" => "成果物のノード",
  "c" => "このテーブルの契約", "sql" => "書いた問い合わせ", "tables" => "宣言した表", "r" => "要求", "m" => "解析器の答え", "t" => "前提の文"
reading_names Flowtract.Translate.step_taken : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "写すノード", "x" => "元のテーブル", "e'" => "ほかのノード", "t" => "元の宣言", "n" => "新しいテーブルの名前"
reading_names Flowtract.Translate.step_merge_named : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "x" => "送る側のノード", "t" => "変えられるテーブルの宣言", "a" => "調べる組", "u" => "変えるテーブル", "s" => "ソース", "on" => "ONの条件", "cs" => "句の並び", "c" => "句", "ts" => "前提の並べるテーブル",
  "y" => "ビューの読み手", "ks" => "ありうる分割の列名", "k" => "絞られる列名", "v" => "テーブルの列"
reading_names Flowtract.Translate.step_filter : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノード", "a" => "読むノードの名前", "t" => "絞り込み必須のテーブルの名前", "r" => "絞り込み必須のテーブルのノード", "c" => "分割の列", "s" => "足した文字列", "x" => "読むノード", "v" => "文の記録", "p" => "前の文字列", "q" => "後ろの文字列", "n" => "変換したノード"
reading_names Flowtract.Translate.step_merge_filtered : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "要求の付いたノード", "x" => "送る側のノード", "a" => "調べる組", "u" => "変えるテーブル", "s" => "ソース", "on" => "ONの条件", "cs" => "句の並び", "c" => "句", "v" => "テーブルの列", "w" => "行の条件", "sets" => "新しい値"
reading_names Flowtract.GoogleSql.Tree.Dml.unfiltered_clauses : "t" => "変えるテーブル", "key" => "分割の列名", "s" => "ソース", "on" => "ONの条件", "cs" => "句の並び", "c" => "句", "n" => "ソースの読むテーブル"
reading_names Flowtract.GoogleSql.Tree.Dml.filters_clauses : "vs" => "ビューの列の一覧", "t" => "変えるテーブル", "key" => "分割の列名", "s" => "ソース", "on" => "ONの条件", "cs" => "句の並び", "c" => "句", "k" => "テーブルの列"
reading_names Flowtract.Translate.step_open_inputs : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "x" => "読むノード", "t" => "読むテーブルの宣言", "ts" => "前提の並べるテーブル", "bs" => "前提の挙げる列", "y" => "ビューの読み手", "a" => "調べる組",
  "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列", "z" => "読んだ文", "c" => "絞られた列か文", "n" => "書かれた名前", "u" => "見えるテーブル", "sql" => "解析するSQL", "stmt" => "答えの文"
reading_names Flowtract.Translate.open_through_view : "done" => "読み終えたノードの並び", "a" => "前のノード", "y" => "ビューの読み手", "b" => "後のノード", "v" => "ビュー", "t" => "入力テーブルの宣言"
reading_names Flowtract.GoogleSql.Tree.item_object : "env" => "読み取りの環境", "s" => "文の前の範囲", "it" => "スクリプトの文", "ddl" => "定義の文かどうか", "m" => "解析器の答え", "r" => "読んだ結果",
  "st" => "書かれた文", "joined" => "結合の列", "x" => "呼ばれた対象"
reading_names Flowtract.Translate.step_replaced : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "求めるノード", "e'" => "残すノード", "r" => "求めるもの", "t" => "残るテーブル"
reading_names Flowtract.Translate.step_alone : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告",
  "n" => "変換したノード", "raw" => "読み取ったノード", "w" => "ほかのテーブル", "x" => "要素", "y" => "ほかの要素", "l" => "書かれた句", "l'" => "ほかの要素の句"
reading_names Flowtract.Adapter.Writer.writes_named : "x" => "要素", "text" => "SQLの文字列", "a" => "前の語の並び", "path" => "名前の語の並び", "b" => "後の語の並び", "w" => "テーブル"
reading_names Flowtract.Translate.step_steady : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "n" => "変換したノード", "raw" => "成果物のノード", "w" => "ほかのテーブル"
reading_noun fwSteady : "書いたノードのほかに誰も書かないことが前提になっているテーブル" := Translate.Delivered.steady
reading_names Flowtract.Translate.step_said : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "読み終えたノード", "w" => "ほかのテーブル"
reading_names Flowtract.GoogleSql.Tree.onCopies_untouched : "ws" => "ほかの者も書くテーブル", "cs" => "読んだ文の並び", "part" => "途中の計算", "c" => "替えた後の文", "t" => "変える先のテーブル", "w" => "テーブル"
reading_phrase fwNoCopy (ws : List String) (n : String) : "名前{n}が、{ws}のどのテーブルの写しの名前でもないかどうか" := Tree.noCopy ws n
reading_phrase fwOnShared (c : Tree.Command) (E : String → Option Bool) (ws : List String) : "{c}は、{ws}のテーブルについて、写しの名前を使わず、消さず、書くなら、その行を変えるか、すでに在るときに作り直さない文である（スクリプトの前にテーブルが在るか：{E}）"
  note "行を変える対象は、列の重ならないテーブルである。" := c.OnShared E ws
reading_phrase fwHeldBy (ts : List Core.SqlType) (C : Except Core.Err (List Tree.Stored) → Prop) (rows : List (List Core.Value)) : "内容{C}は、行{rows}の 1 つだけで、どの行も、列の型{ts}のテーブルに書き込んだとおりの値を持つ" := Tree.HeldBy ts C rows
reading_phrase fwEvAt (E : String → Option Bool) (st : Tree.State) (l : List (Tree.Tables × Tree.Meaning × Tree.Command)) (r : Tree.State × Option Core.Err) :
    "{st}から、文の並び{l}を順に行うとき、結果{r}が許される（スクリプトの前にテーブルが在るか：{E}）" note "文のそれぞれが、自分の時点の、スクリプトの外のテーブルの内容と、関数の意味を持つ。" := Tree.Script.EvAt E st l r
reading_phrase fwBeside (E : String → Option Bool) (ws : List String) (st : Tree.State) (l : List (Tree.Tables × Tree.Meaning × Tree.Command)) (r : Tree.State × Option Core.Err) :
    "ほかの者も{ws}のテーブルを書く間に、{st}から、文の並び{l}を順に行うとき、結果{r}が許される（スクリプトの前にテーブルが在るか：{E}）"
  note "ほかの者も書くテーブルの行を変えた文の結果は、後の文に渡らない。次の文は、自分の時点に在る内容を見つける。" := Tree.Script.Beside E ws st l r
reading_phrase fwBehind (ws : List String) (cs : List Tree.Command) (l l0 : List (Tree.Tables × Tree.Meaning × Tree.Command)) :
    "{l0}は、文{cs}を、書いた並び{l}の時点に置いたもので、SQL の文のそれぞれが、{ws}のテーブルの 1 つの内容を見つける" note "ほかの者も書くテーブルの内容は、書いた並びのどれかの文が見つけるもので、行の順だけが違ってよい。" := Tree.Behind ws cs l l0
reading_phrase fwSameBut (ws : List String) (s t : Tree.State) : "{s}と{t}は、{ws}のテーブルの写しのほかでは同じである" := Tree.SameBut ws s t
reading_names Flowtract.GoogleSql.Tree.onCopies_back : "E" => "前からの有無", "ws" => "ほかの者も書くテーブル", "cs" => "読んだ文の並び", "l" => "書いた文の並び", "w" => "テーブル", "y" => "書いた文", "c" => "読んだ文", "u" => "変える先のテーブル", "rows" => "行の並び",
  "st" => "初めの状態", "res" => "結果", "l0" => "読んだ文の実行", "s" => "読んだ文の後の状態"
reading_names Flowtract.GoogleSql.Tree.Command.copy_ev : "M" => "関数の意味", "w" => "テーブル", "T" => "文の前の内容", "T'" => "写しのある内容", "c" => "文", "res" => "結果", "r" => "内容", "n" => "ほかの名前"
reading_names Flowtract.Translate.step_asked : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "求めるノード", "tables" => "宣言した表", "path" => "実行の種類", "before" => "最初の範囲", "texts" => "ジョブの文字列", "z" => "読んだ文", "ddl" => "作成か削除の文か", "c" => "作成の文", "joined" => "足す変数のテーブル", "t" => "新しいテーブル"
reading_names Flowtract.Translate.step_answered : "sha" => "ハッシュ関数", "i" => "渡したもの", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "変換", "f" => "固定の内容", "ds" => "記述子", "done" => "読み終えたノード", "e" => "定義するノード", "g" => "定義される名前", "p" => "契約の名前の既定のプロジェクト", "q" => "定義の既定のプロジェクト", "b" => "場合", "x" => "形式モデルのノード", "r" => "問い合わせの計画", "c" => "呼ぶ外部の処理", "e'" => "置き換えた処理のあるノード", "n" => "置き換えた処理の名前"
reading_names Flowtract.Translate.step_references : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "外部キーのあるノード", "r" => "外部キー", "cols" => "指すテーブルの列", "e'" => "指すテーブルの作り手", "p" => "知られた主キー"
reading_names Flowtract.Translate.step_kinds : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "読み終えたノード", "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列", "z" => "読んだ文"
reading_names Flowtract.Translate.step_drops : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "読み終えたノード", "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列", "z" => "読んだ文", "ddl" => "DDLか", "object" => "書かれた種類",
  "quiet" => "IF_EXISTSか", "name" => "消す名前", "mode" => "消し方", "joined" => "変数の表", "k" => "在るものの種類"
reading_names Flowtract.Translate.step_models_told : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "読み終えたノード", "tables" => "宣言した表", "path" => "実行の種類", "before" => "初めの範囲", "texts" => "送る文字列", "z" => "読んだ文", "ddl" => "DDLか", "st" => "文の写し", "joined" => "変数の表",
  "x" => "モデルの言及"
reading_phrase fwFreed (k : Tree.ObjectKind) (n : String) (q : Bool) : "種類が{k}の{n}を消す文（IF EXISTS：{q}）の、形式モデルの文" := k.freed n q
reading_phrase fwStatementModels (st : Tree.RawStmt) : "{st}が作るか消すモデルの名前と、変えるか書き出すモデルの名前の一覧"
  note "作るか消すものには真、在るものとして変えるか書き出すものには偽が付く。" := st.models
reading_names Flowtract.GoogleSql.Tree.default_written : "e" => "読む規則", "m" => "解析器の答え", "k" => "書かれた式の写し", "v" => "読んだ式", "x" => "書かれた式"
reading_names Flowtract.GoogleSql.Tree.items_cover : "served" => "宣言一覧", "w" => "元の文字列", "sql" => "スクリプト", "m" => "構文木", "its" => "文の並び"

reading_phrase flSpares (r : Tree.RawStmt) (x : String × Option Tree.SplitForm) : "文{r}が、{x}の名前のテーブルを必ず作るものではない" := Tree.Spares r x
reading_phrase flFromSource (s : Tree.Scope) (c : Tree.RawTable) (t : Tree.ScopeTable) : "{t}が、作成の文{c}の LIKE、COPY、CLONE の元から、{s}で引き継ぐもののとおりである" note "元が見えていればそのテーブルのもの、見えなければ元の名前だけ、元が無ければ何も無い。" := Tree.FromSource s c t
reading_phrase flScopeForms (s : Tree.Scope) : "{s}に見えるテーブルの名前と、分かっている分割とクラスタ化の一覧" := s.forms
reading_phrase flMakesForm (s : Tree.Scope) (c : Tree.RawTable) (x : String × Option Tree.SplitForm) : "{x}が、{s}で作成の文{c}の作るテーブルの、名前と、書かれたか引き継いだ分割とクラスタ化である" := Tree.MakesForm s c x
reading_phrase flMadeForm (t : Translate.Desk) (z : Translate.ReadItem) (x : String × Option Tree.SplitForm) : "{x}が、読んだ文{z}の作るテーブルの、名前と、分割とクラスタ化である（読み取りの材料：{t}）" := Translate.MadeForm t z x
reading_phrase flFormStated (d : String → Translate.Desk) (r : Tree.Surroundings) (n : Adapter.RawNode) (p : String) (b : Tree.Scope) (ts : List String) (x : String × Option Tree.SplitForm) :
    "テーブルの名前と分割とクラスタ化の組{x}が、{n}の{p}のスクリプト{ts}か、更新の前のテーブルでは作成のスクリプトの、テーブルを作る文の言うものであるか、前後の文が書くほかのテーブルについて、分かっていることが無いというものである（読み取りの材料：{d}、前からあって書いてよいほかのテーブル：{r}、最初の範囲：{b}）" := Translate.FormStated d r n p b ts x
reading_names Flowtract.Translate.step_needs : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "f" => "決まっているもの", "ds" => "記述子", "done" => "読み終えたノードの並び",
  "e" => "写すノード", "x" => "元のテーブル", "n" => "求める事項", "y" => "たどった先", "e'" => "ほかのノード", "timed" => "日付分割か"
reading_names Flowtract.Translate.step_forms : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "ds" => "記述子", "cs" => "契約の全体", "raw" => "成果物のノード",
  "tables" => "宣言した表", "path" => "実行の種類", "before" => "最初の範囲", "texts" => "ジョブの文字列", "z" => "読んだ文", "y" => "見えるテーブル", "commands" => "文の並び", "s" => "最後の範囲"
reading_names Flowtract.GoogleSql.Tree.item_forms : "env" => "読み取りの環境", "s" => "文の前の範囲", "it" => "スクリプトの文", "m" => "解析器の答え", "r" => "読んだ結果",
  "y" => "見えるテーブル", "ddl" => "作成か削除の文か", "st" => "書かれた文", "c" => "作成の文", "joined" => "足す変数のテーブル"
reading_names Flowtract.Translate.step_entries : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "raw" => "成果物のノード"
reading_names Flowtract.Translate.step_texts : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "raw" => "成果物のノード"

reading_names Flowtract.Translate.case_generates : "d" => "変換", "cs" => "契約一覧", "p" => "テーブルの場合分け", "E" => "実行の環境", "n" => "ノードの名前"

end Flowtract.Words

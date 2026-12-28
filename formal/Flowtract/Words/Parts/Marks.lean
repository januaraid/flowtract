import Flowtract.Words.Parts.Scripts
import Flowtract.Words.Parts.Meta
import Flowtract.Translate.Phases
import Flowtract.GoogleSql.Tree.Written

/-!
# Flowtract.Words.Parts.Marks — words for what stands where in a statement

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql
namespace Flowtract.Words

/-! ## The syntax tree beside an answer (`GoogleSql.Tree.Marks`, `GoogleSql.Analyzer.Paired`) -/

reading_phrase mkWithin (x m : Proto.Msg) : "{x}は、{m}自身か、その中のどこかの深さにあるメッセージである" := Tree.Within x m
reading_phrase mkSubs (m : Proto.Msg) : "{m}自身と、その中のどの深さにあるものも含めた、すべてのメッセージ" := Tree.subs m
reading_noun mkKind : "構文木の節の種類" := Tree.NodeKind
reading_phrase mkTable : "テーブルの名前を書く所を持つ節" := Tree.NodeKind.table
reading_phrase mkCall : "関数か表関数の呼び出し" := Tree.NodeKind.call
reading_phrase mkLiteral : "書かれた値" := Tree.NodeKind.literal
reading_phrase mkConversion : "型を書いて値を変換する節" := Tree.NodeKind.conversion
reading_phrase mkCarrier : "中の値をそのまま渡す節" := Tree.NodeKind.carrier
reading_phrase mkOther : "名前も値も変換も持たないと分かっている節" := Tree.NodeKind.other
reading_phrase mkUnknown : "知らない種類の節" := Tree.NodeKind.unknown
reading_phrase mkNodeKind (m : Proto.Msg) : "構文木の節{m}の種類" := Tree.nodeKind m
reading_phrase mkSyntaxOf (m : Proto.Msg) : "答え{m}に添えた、同じ文字列の構文木（無ければ値なし）" := Tree.syntaxOf m
reading_phrase mkWithSyntax (m s : Proto.Msg) : "答え{m}に構文木{s}を添えたもの" := Tree.withSyntax m s
reading_phrase mkMarks (m : Proto.Msg) : "答え{m}に添えた構文木の、名前、呼び出し、書かれた値、変換と、知らない節の一覧" := Tree.marks m
reading_phrase mkNodePlace (m : Proto.Msg) : "構文木の節{m}の、文の中での場所（分からなければ値なし）" := Tree.nodePlace m
reading_phrase mkGives (m : Proto.Msg) : "節{m}が、書かれた値か、計算をせずに書かれた値を渡す節であるかどうか" := Tree.givesLiteral m
reading_phrase mkConversions (m : Proto.Msg) : "答え{m}の文の、書かれた値を変換しうる節の場所の一覧"
  note "型の変換、型を書いた値、型を書いた STRUCT と ARRAY のうち、値が関数や列の計算を経ていないもの。知らない種類の節も数える。" := Tree.conversions m
reading_phrase mkUnpack (p : ByteArray) : "{p}を、対になった 2 つのバイト列に分けたもの（分けられなければ値なし）" := Analyzer.unpack p
reading_phrase mkPack (a b : ByteArray) : "{a}と{b}を対にした 1 つのバイト列" := Analyzer.pack a b
reading_phrase mkDecode (ds : Proto.Descriptors) (e : GoogleSql.Analyzer.Entry) (p : ByteArray) : "入口{e}の答え{p}を、{ds}で読んだ結果（メッセージか、読めない理由）"
  note "文の解析の答えには、同じ文字列の構文木を添える。" := e.decode ds p

/-! ## Constants (`GoogleSql.Tree.Written`) -/

reading_phrase mkWell (s : List Char) : "文字の並び{s}は、正しい書き方である"
  note "引用符と注釈が閉じていて、FORMAT と AT TIME ZONE が無く、どの文字列の中身も、決まった形の日付や時刻か、その範囲か、空か、英字で始まるものである。続けて書いた文字列は無い。" := Tree.WellWritten s
reading_phrase mkCastTexts (sql : String) (m : Proto.Msg) : "文{sql}の答え{m}について、書かれた値を変換しうる所の文字列の一覧（変換が無ければ文の全体、場所が文に合わないものは値なし）" := Tree.castTexts sql m
reading_phrase mkUndated (l : Proto.Msg) : "定数{l}の型に、日付も時刻も入らないかどうか" := Tree.undatedLiteral l
reading_phrase mkNull (l : Proto.Msg) : "定数{l}が NULL であるかどうか" := Tree.nullLiteral l

/-! ## Names -/

reading_phrase mkNamesWritten (m : Proto.Msg) : "答え{m}の文に書かれたテーブルの名前は、どれも正しい書き方である"
  note "構文木に知らない種類の節が無く、書かれたどの名前も、答えが述べるどのテーブルとも、大文字と小文字だけの違いではない。" := Tree.NamesWritten m
reading_phrase mkFound (sql : String) (m c : Proto.Msg) : "解析器は、答え{m}の{c}のテーブルを、文{sql}のその所にある名前で見つけている（大文字と小文字は問わない）" := Tree.FoundByName sql m c
reading_noun mkSpellingWord : "契約の相手の名前の書き方" := Tree.Spelling
reading_phrase mkCalledName (c : Proto.Msg) : "答えが述べる、呼び出し{c}の関数の名前とシグネチャの番号" := Tree.calledName c
reading_phrase mkSpellingFn (p : Tree.Spellings) (n : String) (k : Int) : "{p}で、答えの中の名前{n}と番号{k}の関数の、宣言した書き方（宣言していなければ値なし）" := p.fn n k
reading_phrase mkModelsOf (p : Tree.Spellings) (c : Proto.Msg) : "{p}で、呼び出し{c}に渡すモデルの、宣言した名前" := Tree.modelsOf p c
reading_phrase mkWrittenCalls (m : Proto.Msg) : "答え{m}の文に書かれた呼び出しのすべて" := Tree.writtenCalls m
reading_phrase mkCallStands (sql : String) (cs : List Tree.WrittenCall) (c : Proto.Msg) (s : Tree.Spelling) (ms : List String) :
    "書かれた呼び出しが{cs}である文{sql}に、答えの呼び出し{c}が、名前{s}とモデル{ms}で書かれている"
  note "解析器が場所を述べるなら、その場所に 1 つあり、同じ名前と読みうるほかの呼び出しは、その場所の外か、その呼び出しの引数の中にある。場所を述べないなら、同じ名前と読みうる呼び出しは、どれもこの書き方である。" := Tree.CallStands sql cs c s ms
reading_phrase mkTableReasons (sql : String) (m : Proto.Msg) : "文{sql}を、答え{m}の挙げるテーブルの名前の書き方のために断る理由" := Tree.tableReasons sql m
reading_phrase mkConstantReasons (sql : String) (m : Proto.Msg) : "文{sql}を、答え{m}の中の定数の書き方のために断る理由" := Tree.constantReasons sql m
reading_phrase mkConverted (p : Tree.Spellings) (m : Proto.Msg) : "{p}のもとで、答え{m}を、型の違う契約がある引数を変換したかもしれないために断る理由" := Tree.convertedReasons p m

reading_names Flowtract.GoogleSql.Tree.marks_all : "m" => "解析器の答え", "s" => "構文木", "x" => "節"
reading_names Flowtract.GoogleSql.Tree.conversions_unknown : "m" => "解析器の答え", "s" => "構文木", "x" => "節"
reading_names Flowtract.GoogleSql.Tree.conversions_all : "m" => "解析器の答え", "s" => "構文木", "x" => "節"
reading_names Flowtract.GoogleSql.Tree.tables_iff : "sql" => "解析したSQL", "m" => "解析器の答え", "c" => "テーブルの場所"
reading_names Flowtract.GoogleSql.Tree.tables_complete : "sql" => "解析したSQL", "m" => "解析器の答え", "c" => "テーブルの場所"
reading_names Flowtract.GoogleSql.Tree.names_complete : "sql" => "解析したSQL", "m" => "解析器の答え", "c" => "呼び出し", "s" => "構文木か書き方", "x" => "節", "n" => "関数の名前", "k" => "シグネチャの番号"
reading_names Flowtract.GoogleSql.Tree.constants_iff : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "定数"
reading_names Flowtract.GoogleSql.Tree.constants_complete : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "定数", "p" => "場所", "t" => "文字列", "s" => "変換の文字列"
reading_names Flowtract.GoogleSql.Analyzer.decode_paired : "ds" => "記述子", "p" => "答えのバイト列", "x" => "読んだ答え", "a" => "解析の答えのバイト列", "s" => "構文木のバイト列", "m" => "解析の答え",
  "t" => "構文木"

end Flowtract.Words

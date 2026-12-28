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
reading_phrase mkOther : "そのほかの、知っている節" := Tree.NodeKind.other
reading_phrase mkUnknown : "知らない種類の節" note "記述子に無い種類の節と、名前、型、文字列を持ちうる項目のうち、何を持つかが決めてないものを、実際に持つ節。" := Tree.NodeKind.unknown
reading_phrase mkNodeKind (m : Proto.Msg) : "構文木の節{m}の種類" := Tree.nodeKind m
reading_phrase mkWithSyntax (m s : Proto.Msg) : "答え{m}に、構文木{s}について検査が見るものを添えたもの" := Tree.withSyntax m s
reading_noun mkMarksKind : "構文木について検査が見るもの" := Tree.SyntaxMarks
reading_phrase mkMarks (m : Proto.Msg) : "答え{m}に添えた、構文木について検査が見るもの" := Tree.marks m
reading_phrase mkMarksOf (s : Proto.Msg) : "構文木{s}について検査が見るもの（テーブルの名前、呼び出し、知らない種類の節、書かれた値を変換しうる節）" := Tree.marksOf s
reading_phrase mkMarksUnknown (k : Tree.SyntaxMarks) : "{k}のうち、知らない種類の節の種類と場所" := k.unknown
reading_phrase mkMarksConversions (k : Tree.SyntaxMarks) : "{k}のうち、書かれた値を変換しうる節の場所" := k.conversions
reading_phrase mkMarksTables (k : Tree.SyntaxMarks) : "{k}のうち、書かれたテーブルの名前" := k.tables
reading_phrase mkNodes (s : Proto.Msg) : "構文木{s}の、名前、呼び出し、書かれた値、変換と、知らない種類の節の一覧" := Tree.syntaxNodes s
reading_phrase mkSyntaxKinds (ds : Proto.Descriptors) : "記述子{ds}にある、構文木の節の種類のすべてと、それぞれの、名前、型、文字列を持ちうる項目" := ds.syntaxKinds
reading_phrase mkPinnedKinds : "固定した解析器の、構文木の節の種類のすべてと、それぞれの、名前、型、文字列を持ちうる項目" := Analyzer.pinnedKinds
reading_phrase mkIsSyntax (t : String) : "型の名前{t}が、構文木の節のものであるかどうか" := Analyzer.isSyntax t
reading_phrase mkHoldsContent (t : String) (f : Proto.FieldDesc) : "型{t}の節の項目{f}が、名前、型、文字列を持ちうるかどうか" := Analyzer.holdsContent t f
reading_noun mkHolds : "項目が持つもの" := Tree.FieldUse
reading_phrase mkSettled (k f : String) : "種類{k}の節の項目{f}が何を持つか（決めてなければ値なし）" := Tree.fieldUse k f
reading_phrase mkFieldKey (t : String) : "型の名前{t}の節の種類の名前" := Tree.fieldKey t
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

reading_phrase mkTableSpot (s : Proto.Msg) (v : Proto.Val) : "構文木{s}の、知っている種類の節の、テーブルの名前の所に、{v}が書かれている" := Tree.TableSpot s v
reading_phrase mkNameIn (v : Proto.Val) : "項目の値{v}に書かれた名前と場所" := Tree.nameIn v

reading_phrase mkNamesWritten (sql : String) (s m : Proto.Msg) : "構文木{s}を持つ文{sql}の答え{m}で、テーブルの名前が正しく書かれている"
  note "答えが挙げるどのテーブルについても、答えの述べる場所の中に（CREATE TABLE … LIKE の元では、文の全体に）、知らない種類の節が無く、テーブルの名前の所に、答えの述べる名前が書かれている。そこのテーブルの名前の所のほかの名前は、どれも、それと大文字と小文字だけの違いではない。" := Tree.NamesWritten sql s m
reading_noun mkSpellingWord : "契約の相手の名前の書き方" := Tree.Spelling
reading_phrase mkCalledName (c : Proto.Msg) : "答えが述べる、呼び出し{c}の関数の名前とシグネチャの番号" := Tree.calledName c
reading_phrase mkSpellingFn (p : Tree.Spellings) (n : String) (k : Int) : "{p}で、答えの中の名前{n}と番号{k}の関数の、宣言した書き方（宣言していなければ値なし）" := p.fn n k
reading_phrase mkModelsOf (p : Tree.Spellings) (c : Proto.Msg) : "{p}で、呼び出し{c}に渡すモデルの、宣言した名前" := Tree.modelsOf p c
reading_phrase mkWrittenCalls (m : Proto.Msg) : "答え{m}の文に書かれた呼び出しのすべて" := Tree.writtenCalls m
reading_phrase mkCallStands (sql : String) (t : Proto.Msg) (c : Proto.Msg) (s : Tree.Spelling) (ms : List String) :
    "構文木{t}を持つ文{sql}に、答えの呼び出し{c}が、名前{s}とモデル{ms}で書かれている"
  note "解析器が場所を述べるなら、その場所に、知らない種類の節は無く、この呼び出しが 1 つあり、同じ名前と読みうるほかの呼び出しは、その場所の外か、その呼び出しの引数の中にある。場所を述べないなら、文のどこにも、知らない種類の節は無く、同じ名前と読みうる呼び出しは、どれもこの書き方である。" := Tree.CallStands sql t c s ms
reading_phrase mkTableReasons (sql : String) (m : Proto.Msg) : "文{sql}を、答え{m}の挙げるテーブルの名前の書き方のために断る理由" := Tree.tableReasons sql m
reading_phrase mkConstantReasons (sql : String) (m : Proto.Msg) : "文{sql}を、答え{m}の中の定数の書き方のために断る理由" := Tree.constantReasons sql m
reading_phrase mkConverted (p : Tree.Spellings) (m : Proto.Msg) : "{p}のもとで、答え{m}を、型の違う契約がある引数を変換したかもしれないために断る理由" := Tree.convertedReasons p m

reading_names Flowtract.GoogleSql.Tree.nodes_all : "s" => "構文木", "x" => "節"
reading_names Flowtract.GoogleSql.Tree.marks_withSyntax : "m" => "解析器の答え", "s" => "構文木"
reading_names Flowtract.GoogleSql.Tree.content_settled : "ds" => "記述子", "d" => "節の型", "f" => "項目", "m" => "節", "h" => "持つもの"
reading_names Flowtract.GoogleSql.Tree.unknown_all : "s" => "構文木", "x" => "節"
reading_names Flowtract.GoogleSql.Tree.tables_found : "s" => "構文木", "x" => "節", "w" => "名前", "v" => "項目の値"
reading_names Flowtract.GoogleSql.Tree.conversions_unknown : "s" => "構文木", "x" => "節"
reading_names Flowtract.GoogleSql.Tree.conversions_all : "s" => "構文木", "x" => "節"
reading_names Flowtract.GoogleSql.Tree.tables_iff : "sql" => "解析したSQL", "m" => "解析器の答え", "c" => "テーブルの場所"
reading_names Flowtract.GoogleSql.Tree.tables_complete : "sql" => "解析したSQL", "m" => "解析器の答え", "s" => "構文木"
reading_names Flowtract.GoogleSql.Tree.names_complete : "sql" => "解析したSQL", "m" => "解析器の答え", "t" => "構文木", "c" => "呼び出し", "s" => "書き方", "x" => "節", "n" => "関数の名前", "k" => "シグネチャの番号"
reading_names Flowtract.GoogleSql.Tree.constants_iff : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "定数"
reading_names Flowtract.GoogleSql.Tree.constants_complete : "sql" => "解析したSQL", "m" => "解析器の答え", "l" => "定数", "p" => "場所", "t" => "文字列", "s" => "変換の文字列"
reading_names Flowtract.GoogleSql.Analyzer.decode_paired : "ds" => "記述子", "p" => "答えのバイト列", "x" => "読んだ答え", "a" => "解析の答えのバイト列", "s" => "構文木のバイト列", "m" => "解析の答え",
  "t" => "構文木"

end Flowtract.Words

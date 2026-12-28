import Flowtract.Words.Conversion
import Flowtract.Words.Assess
import Flowtract.Words.Parts.ScriptRead
import Flowtract.Translate.Render
import Flowtract.Translate.MadeApart

/-!
# Words for the choice of a contract, and for `ML.DISTANCE`

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_noun ctFixedValue : "契約の決める値" note "真偽値、整数、文字列のどれか。NULL は書けない。" := FixedValue
reading_noun ctFixed : "定数の引数についての契約の決まり" note "どの引数の、どの項目の値が何であるか。" := Fixed
reading_phrase ctContractFixed (c : Core.Contract) : "{c}が決めている、定数の引数の値の一覧" := c.fixed
reading_phrase ctFixedMet (x : Fixed) (ts : List SqlType) (vs : Row) : "型{ts}の定数の引数の値{vs}が、{x}のとおりかどうか"
  note "NULL の引数は、どの値とも合わない。" := Fixed.met x ts vs
reading_phrase ctMeets (c : Core.Contract) (vs : Row) : "定数の引数の値{vs}が、{c}の決めている値のとおりかどうか" := Contract.meets c vs
reading_phrase ctConstTypes (g : Tree.Sig) : "解析器の答えたシグネチャ{g}の、定数の引数の型の一覧" := Tree.constTypes g
reading_phrase ctTypesFit (c : Core.Contract) (g : Tree.Sig) (vs : Row) :
    "シグネチャ{g}で値{vs}を渡した定数の引数の型が、{c}の述べるとおりかどうか"
  note "STRUCT の項目の名前と順序も比べる。NULL とだけ書いた引数は、どの型とも合う。" := Tree.typesFit c g vs
reading_phrase ctTakes (e : Tree.Extern) (n : String) (g : Tree.Sig) (m : Option String) (rs : List Tree.Kept) (vs : Row) :
    "解析器が名前{n}とシグネチャ{g}で答え、モデルが{m}、渡した引数の形が{rs}、定数が{vs}である表関数の呼び出しが、{e}の契約の述べる呼び出しかどうか" :=
  Tree.Extern.takes e n g m rs vs

reading_phrase ctHeaded (w : List Char) (xs : List String) (c : List Char) : "{xs}のそれぞれを語{w}の後に書いた行を、{c}の前に置いたもの" := Tree.headed w xs c
reading_phrase ctCodeKey (ps ns : List String) (c : List Char) : "ファイル{ps}を読み込み、引数の名前が{ns}のコード{c}の、契約の目印" := Tree.codeKey ps ns c
reading_phrase ctCodeKeyOf (ns : List String) (os : List Tree.RawOption) (c : String) : "引数の名前{ns}、項目の一覧{os}、コード{c}から決まる、契約の目印（決まらなければ値なし）" := Tree.codeKey? ns os c
reading_phrase ctKeyed (ps ns : List String) (c : List Char) : "ファイルの場所{ps}と引数の名前{ns}に改行が無く、コード{c}が、library か parameter の語と空白で始まらない" := Tree.Keyed ps ns c
reading_phrase ctLoads (d : Translate.ContractDecl) : "{d}の相手が、ファイルを読み込む JavaScript の一時的な関数かどうか" := d.loads
reading_noun ctNamedAsk : "契約が名前だけに結び付くことの確認" := Translate.namedAsk
reading_noun ctDefinedAsk : "関数を作る文が同じまま、関数のすることが変わりうることの確認" := Translate.definedAsk
reading_phrase ctByName (c : Translate.ContractDecl) : "{c}が、関数か手続きの名前だけに結び付くこと" := c.byName
reading_noun ctLibraryAsk : "関数が読み込むファイルの内容が変わらないことの確認" := Translate.libraryAsk

reading_names Flowtract.GoogleSql.Tree.codeKey_inj : "ps" => "前者のファイル", "qs" => "後者のファイル", "ns" => "前者の引数の名前", "ms" => "後者の引数の名前", "c" => "前者のコード", "d" => "後者のコード"
reading_names Flowtract.GoogleSql.Tree.Decls.tvf_only : "D" => "宣言の全体", "name" => "答えの関数名", "sig" => "答えのシグネチャ", "model" => "渡したモデル",
  "resolved" => "渡した表の形", "vs" => "定数の値", "c" => "見つかった契約", "e" => "登録", "e'" => "ほかの登録"
reading_names Flowtract.GoogleSql.Tree.Decls.tvf_added : "D" => "加える前の宣言", "a" => "前の登録", "b" => "後の登録", "e" => "加える登録",
  "name" => "答えの関数名", "sig" => "答えのシグネチャ", "model" => "渡したモデル", "resolved" => "渡した表の形", "vs" => "定数の値"

reading_phrase ctMade (d : Translate.ContractDecl) : "{d}が、プロジェクトの宣言ではなく、Flowtract が呼び出しの形から作ったものかどうか" := d.made
reading_phrase ctBuiltin (d : Translate.ContractDecl) : "{d}のデータに、参照文書が VECTOR_SEARCH の結果の行について述べることだけを加えた契約"
  note "呼び出しは失敗しうる。最も近い行であること、行数の下限、距離の値、同じ結果を返すことは、述べない。" := d.builtin
reading_phrase ctOf (d : Translate.ContractDecl) (all : List Core.Contract) : "プロジェクトの契約{all}と、道具の作る契約とのうち、{d}が指すもの（無ければ値なし）" := d.of? all
reading_noun ctSearched : "VECTOR_SEARCH の呼び出しの形" note "2 つの表の列の名前と型、渡した定数の引数の型と名前。値は含まない。" := Translate.Searched
reading_phrase ctSearchedContract (s : Translate.Searched) (i : Nat) : "{s}から作った、番号{i}の契約のデータ" := s.contract i
reading_phrase ctWithSearches (cs : List Translate.ContractDecl) (made : List Translate.Searched) :
    "プロジェクトの契約{cs}に、呼び出しの形{made}から作った契約を加えたもの" note "プロジェクトが VECTOR_SEARCH の契約を述べていれば、加えない。" := Translate.withSearches cs made
reading_noun ctVectorSearch : "VECTOR_SEARCH" := Translate.vectorSearch
reading_phrase ctTopK (os : List String) (vs : Row) : "名前が{os}、値が{vs}の定数の引数から決まる、検索の 1 行に対する行数の上限（述べなければ値なし）"
  note "top_k を渡さなければ 10、1 以上の定数なら、その値。" := topKOf os vs
reading_phrase ctSearchedClause (w : List Nat) (os : List String) (a : Args) (t : Table) :
    "結果{t}の行が、引数{a}について、参照文書の述べるとおりである（表の列の数は{w}、定数の引数の名前は{os}）"
  note "どの行も、検索の行と探される行の組であり、検索の 1 行に対しては、多くても top_k 行である。" := Clause.searched w os a t
reading_phrase ctSearchedValueClause (w : List Nat) (os : List String) (a : Args) (t : Table) :
    "結果{t}の行が、引数{a}について、検索の行を 1 つの値で渡す検索の参照文書の述べるとおりである（表の列の数は{w}、定数の引数の名前は{os}）"
  note "どの行も、探される表の行であり、結果の全体は、多くても top_k 行である。" := Clause.searchedValue w os a t
reading_phrase ctShapeAsk (c : Translate.ContractDecl) : "BigQuery の文書から取った、{c}の性質についての確認" := Translate.shapeAsk c
reading_names Flowtract.GoogleSql.Core.searched_value_rows : "ts" => "探される表の型", "B" => "探される表", "options" => "引数の名前", "a" => "引数",
  "t" => "結果", "k" => "上限", "y" => "探される行", "r" => "結果の行"
reading_phrase ctMadeAsk (c : String) : "BigQuery の文書から取った、{c}の性質についての確認" := Translate.madeAsk c

reading_names Flowtract.Translate.withSearches_only : "cs" => "プロジェクトの契約", "made" => "呼び出しの形", "c" => "使う契約", "x" => "述べられた契約", "s" => "その形", "i" => "その番号"
reading_names Flowtract.Translate.ContractDecl.builtin_realizable : "d" => "作った契約のデータ"
reading_names Flowtract.GoogleSql.Core.searched_rows : "ts" => "探される表の型", "us" => "検索の表の型", "B" => "探される表", "Q" => "検索の表", "options" => "引数の名前", "a" => "引数",
  "t" => "結果", "k" => "上限", "x" => "検索の行", "y" => "探される行", "r" => "結果の行"
reading_names Flowtract.Translate.made_one : "sha" => "SHA-256の計算", "i" => "変換の入力", "cs" => "使う契約", "e" => "前の対応", "e'" => "後の対応", "name" => "答えの関数名", "sig" => "答えのシグネチャ",
  "model" => "渡したモデル", "rs" => "渡した表の形", "vs" => "定数の値", "x" => "述べられた契約"
reading_phrase ctExternExact (e : Tree.Extern) : "{e}の契約が、1 つの呼び出しの形から作ったもので、その形とまったく同じ呼び出しにだけ使われるかどうか" := e.exact
reading_phrase ctColumnsFit (c : Core.Contract) (rs : List Tree.Kept) : "渡した引数の形{rs}の中の、表の列の型が、{c}の述べるとおりかどうか"
  note "行ごとの関数では、契約が名前を挙げた列だけを比べる。" := Tree.columnsFit c rs

end Flowtract.Words

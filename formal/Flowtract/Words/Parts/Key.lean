import Flowtract.Words.Parts.Followed
import Flowtract.Words.Parts.ScriptRead
import Flowtract.Translate.KeysTold

/-!
# Flowtract.Words.Parts.Key — words for the keys that a table is declared to have

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## What a key says of rows, and the check -/

reading_phrase kyKeyStands (ks : List Nat) (rows : List Tree.Stored) : "行{rows}の、番号が{ks}の列が、主キーである" note "どの行でも値があって NULL でなく、どの列も `=` で等しい 2 行が無い。" := Tree.KeyStands ks rows
reading_phrase kyRefStands (ks ps : List Nat) (rows prows : List Tree.Stored) : "行{rows}の、番号が{ks}の列が、行{prows}の、番号が{ps}の列を指す外部キーである"
  note "外部キーの列のどれかが NULL の行は、指す行が無くてもよい。" := Tree.RefStands ks ps rows prows
reading_phrase kyCheckMeant (M : Tree.Meaning) : "{M}で、確認の文が使う `=`、NOT、IS NULL が、GoogleSQL の意味だけを持つ" := Tree.CheckMeant M
reading_phrase kyKeyKept (k : TableKey) (cols : List (String × Option Tree.Ty)) (rows : List Tree.Stored) (other : String → List (String × Option Tree.Ty) → List Tree.Stored → Prop) :
    "列が{cols}のテーブルの行{rows}が、宣言されたキー{k}を守る（指すテーブルの列と行は{other}）" note "行が無ければ、守っている。" := Tree.KeyKept k cols rows other
reading_phrase kyKeyCheck (s : Tree.Scope) (t : Tree.ScopeTable) (k : TableKey) : "{s}で、テーブル{t}の行がキー{k}を守ることを確かめる文（指すテーブルが見えなければ値なし）" := s.keyCheck t k
reading_phrase kyFirstChecks (s : Tree.Scope) (changed : List String) : "{s}で、{changed}のどれかを指す外部キーを、最初の文の前に確かめる文の一覧" := s.firstChecks changed
reading_phrase kyPending (s : Tree.Scope) (t : Tree.ScopeTable) (k : TableKey) : "{s}が、契約の述べる 1 つの処理の途中で、テーブル{t}のキー{k}をまだ確かめていないかどうか" := s.pending t k

/-! ## Between two statements -/

reading_phrase kyContent (T0 : String → List Tree.Stored) (st : Tree.State) (n : String) : "状態{st}での、テーブル{n}の行（書いていなければ、スクリプトの前の行{T0}）" := st.content T0 n
reading_phrase kySteady (S : Tree.Meaning → Tree.Tables) (T0 : String → List Tree.Stored) (n : String) : "スクリプトの前の内容{S}で、どの文がテーブル{n}を読んでも、行が{T0}のとおりである" := Tree.Steady S T0 n
reading_phrase kyKeepsKey (T0 : String → List Tree.Stored) (s : Tree.Scope) (t : Tree.ScopeTable) (k : TableKey) (st : Tree.State) :
    "状態{st}で、{s}に見えるテーブル{t}の行が、キー{k}を守る（スクリプトの前の行は{T0}）" := Tree.KeepsKey T0 s t k st
reading_phrase kyFirm (S : Tree.Meaning → Tree.Tables) (T0 : String → List Tree.Stored) (gone : List String) (k : TableKey) :
    "キー{k}の指すテーブルの行は、どの文が読んでも同じで、期限で消えない（スクリプトの前の内容は{S}、行は{T0}、行が消えうるテーブルは{gone}）" := Tree.Firm S T0 gone k
reading_phrase kyKeysStand (S : Tree.Meaning → Tree.Tables) (T0 : String → List Tree.Stored) (gone : List String) (s : Tree.Scope) (st : Tree.State) :
    "状態{st}で、{s}に見えるどのテーブルに在るかもしれないどのキーも、いまの行が守る（スクリプトの前の内容は{S}、行は{T0}、行が消えうるテーブルは{gone}）"
  note "確認を作れないキー、契約の述べる処理の途中にあるキー、指すテーブルの行が期限で消えうるキー、前の行が読む時によって違いうるテーブルのキーは除く。" := Tree.KeysStand S T0 gone s st
reading_phrase kyKeepsKeys (before : Tree.Scope) (cs : List Tree.Command) (after : Tree.Scope) :
    "{before}で在りうるキーを行が守っていて、文{cs}がエラーなく終われば、{after}で在りうるキーを行が守る" := Translate.KeepsKeys before cs after
reading_phrase kyKeysBetween (t : Translate.Desk) (before : Tree.Scope) (texts : List String) :
    "ジョブの文字列{texts}の、どの文の前でも後でも、そこで在りうるどのキーも行が守る（{t}で読み、最初に見えるものは{before}）"
  note "最初の文の前に在ったキーは、そのとき守られていたとする。最後の文の後には、確認を作れないキーは無い。" := Translate.KeysBetween t before texts

/-! ## Across the nodes -/

reading_phrase kyOnlyOutside (ds : List Translate.Done) (t : String) : "ノード{ds}のうちテーブル{t}を作るものは、どれも、契約の述べるプログラムである" note "作るノードが無いときも含む。" := Translate.OnlyOutside ds t
reading_phrase kyMakes (d : Translate.Done) (t : String) : "ノード{d}がテーブル{t}を作るかどうか" := d.makes t
reading_phrase kyAsks (d : Translate.Done) (t : String) (k : TableKey) : "ノード{d}が、どの実行でも、残すテーブル{t}の行がキー{k}を守ることを確かめるかどうか" := d.asks t k
reading_phrase kyBarsKey (d : Translate.Done) (t : String) (k : TableKey) : "ノード{d}の作るテーブル{t}に、キー{k}が在りえないかどうか" note "ビューか、キーの列がそろっていないテーブル。" := d.barsKey t k
reading_phrase kyOutsideKeys (ds : List Translate.Done) : "依存閉包の外の要素が、ノード{ds}の読むか作るテーブルに宣言するキーの一覧" note "要素、テーブル、キーの組。" := Translate.outsideKeys ds
reading_phrase kyStrayKeys (c : Bool) (ds : List Translate.Done) : "依存閉包の外の要素が宣言するキーの一覧（テーブルを作るノードが確かめるものかどうかは{c}、ノードは{ds}）"
  note "前提を挙げるノード、要素、テーブル、キーの組。" := Translate.strayKeys c ds
reading_phrase kyRefersTo (d : Translate.Done) : "ノード{d}の文と強制される契約の外部キーの、宣言するもの、指すテーブル、参照先の列の一覧" := d.refersTo
reading_phrase kyKeyKeptBy (ds : List Translate.Done) (t : String) : "ノード{ds}のどれかが、どの実行でもテーブル{t}に主キーを残すと分かるかどうか" := Translate.keyKept ds t
reading_phrase kyPrimaryAsked (ds : List Translate.Done) (t : String) (cs : List String) : "ノード{ds}のうちテーブル{t}を作るどれもが、列{cs}の主キーを行が守ることを確かめるかどうか" := Translate.primaryAsked ds t cs
reading_phrase kyThere (d : Translate.Done) : "ノード{d}の文が書くテーブルのうち、最初の文の前から在りうるものの一覧" := d.there
reading_phrase kyKeysLeft (ds : List Translate.Done) (t : String) : "ノード{ds}のどれかの文が、テーブル{t}に残すと分かるキーの一覧" := Translate.keysLeft ds t
reading_phrase kyTookKeys (sure : Bool) (ks : List (String × Tree.KeyFact)) : "{ks}のうち、LIKE、COPY、CLONE の元のキーを知る必要があるテーブルと、元のテーブルの一覧（主キーも確かかどうかは{sure}）" := Tree.tookKeys sure ks

/-! ## Names -/

reading_names Flowtract.GoogleSql.Tree.declared_key_asked : "M" => "関数の意味", "T" => "読むテーブルの内容", "s" => "確認の所の範囲", "t" => "キーのあるテーブル", "k" => "宣言されたキー", "c" => "置く確認", "content" => "テーブルの行", "rs" => "文の結果"
reading_names Flowtract.GoogleSql.Tree.first_keys : "S" => "スクリプト前の内容", "T0" => "スクリプト前の行", "E" => "テーブルの有無", "st" => "確認前の状態", "st'" => "確認後の状態", "s" => "最初の範囲", "gone" => "期限つきテーブル",
  "changed" => "変わったテーブル", "xs" => "最初の確認の並び"
reading_names Flowtract.GoogleSql.Tree.last_keys : "S" => "スクリプト前の内容", "T0" => "スクリプト前の行", "E" => "テーブルの有無", "st" => "確認前の状態", "st'" => "確認後の状態", "s" => "最後の範囲", "gone" => "期限つきテーブル",
  "late" => "ほかの要素のキー", "xs" => "最後の確認の並び"
reading_names Flowtract.GoogleSql.Tree.keys_lost : "S" => "スクリプト前の内容", "T0" => "スクリプト前の行", "st" => "消える前の状態", "st'" => "消えた後の状態", "s" => "見える範囲", "gone" => "期限つきテーブル"
reading_names Flowtract.Translate.step_keys : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換"
reading_names Flowtract.Translate.step_told : "sha" => "SHA-256の計算", "i" => "シェルの入力", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "d" => "渡された変換", "f" => "固定したもの", "ds" => "記述子", "done" => "読み終えたノード"

end Flowtract.Words

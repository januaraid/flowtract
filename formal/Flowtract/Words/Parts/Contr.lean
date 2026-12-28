import Flowtract.Words.Conversion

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

reading_names Flowtract.GoogleSql.Tree.Decls.tvf_only : "D" => "宣言の全体", "name" => "答えの関数名", "sig" => "答えのシグネチャ", "model" => "渡したモデル",
  "resolved" => "渡した表の形", "vs" => "定数の値", "c" => "見つかった契約", "e" => "登録", "e'" => "ほかの登録"
reading_names Flowtract.GoogleSql.Tree.Decls.tvf_added : "D" => "加える前の宣言", "a" => "前の登録", "b" => "後の登録", "e" => "加える登録",
  "name" => "答えの関数名", "sig" => "答えのシグネチャ", "model" => "渡したモデル", "resolved" => "渡した表の形", "vs" => "定数の値"

end Flowtract.Words

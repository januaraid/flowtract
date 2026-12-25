import Flowtract.Words.Parts.Funcs
import Flowtract.Words.Conversion

/-! # Flowtract.Words.Parts.Fix1 — words for values that differ from node to node, and for the functions no contract may be about -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase fxOwnAt (w : RunWorld) (n : String) : "{w}での、値を定めきっていない組み込み関数のうち、結果が引数だけで決まらないものの、ノード{n}での値" := w.own n
reading_phrase fxOwn (w : RunWorld) : "{w}での、値を定めきっていない組み込み関数のうち、結果が引数だけで決まらないものの、ノードごとの値" := w.own
reading_phrase fxLasting (f : BuiltinFn) (vs : List Value) : "引数{vs}に対する{f}の結果は、引数だけで決まる"
  note "同じ引数なら、誰がいつ実行しても同じ結果になること。SESSION_USER や、名前で指定したタイムゾーンを使う変換では、そうではない。" := f.lasting vs
reading_phrase fxFnsValue (g : Fns) (f : BuiltinFn) (vs : List Value) : "{g}での、引数{vs}に対する{f}の結果" := g.value f vs
reading_phrase fxMix (a b : Fns) : "結果が引数だけで決まる関数では{a}、そうでない関数では{b}に従う、組み込み関数の値" := a.mix b
reading_phrase fxWithOwn (w : RunWorld) (n : String) (g : Fns) : "ノード{n}で、結果が引数だけで決まらない関数の値を{g}に替えた{w}" := w.withOwn n g
reading_phrase fxValueNode (x : BuiltinValue) : "{x}が述べるノード（どのノードでも同じ値なら値なし）" := x.node
reading_phrase fxHasMeaning (n : String) : "答えの名前{n}の関数の少なくとも一部の呼び出しに、Flowtract が契約なしで意味を与えているかどうか" := Tree.hasMeaning n
reading_phrase fxMeant (f : Tree.Fn) : "変換は、契約の結び付かない{f}の呼び出しに意味を与える"
  note "行ごとの式、集約関数、窓関数のどれかに変換できるか、意味のある別の書き方に読み替えられること。" := Tree.Fn.Meant f
reading_phrase fxApart (c : Core.Contract) (n : String) : "{c}から、1 回の実行の全体についての約束のうち、実行の後に読むノード{n}に及ぶ部分を除いたもの" := c.apart n
reading_phrase fxSameApart (k : Core.Same) (n : String) : "{k}から、実行の後に読むノード{n}に及ぶ部分を除いたもの" := k.apart n
reading_phrase fxSameDeclared (k : Core.Same) : "{k}を、プロジェクトが宣言したとおりに戻したもの" := k.declared
reading_phrase fxReader (d : Translate.Delivered) : "{d}の対象が、パイプラインのテーブルを読む論理ビューかマテリアライズドビューなら、その名前（そうでなければ値なし）" := d.reader
reading_phrase fxGoalContracts (d : Translate.Delivered) : "{d}の閉包が呼ぶ相手の契約のデータを、証明目標に置く形にしたもの" := d.goalContracts
reading_phrase fxDeclApart (r : Option String) (c : Translate.ContractDecl) : "契約のデータ{c}を、実行の後に読むノードが{r}である証明目標に置く形にしたもの" := c.apart r
reading_phrase fxSeen (d : Translate.ContractDecl) (x : Core.Contract) : "契約{x}を、データ{d}のとおりに、証明目標に置く形にしたもの" := d.seen x
reading_noun fxTypedAll : "引数の型から意味を定める関数の名前の一覧" := Tree.typedAll

reading_names Flowtract.GoogleSql.Core.RunWorld.own_free : "cs" => "契約の一覧", "n" => "対象ノード", "F" => "置換後の関数の値", "m" => "ほかのノード", "f" => "関数", "vs" => "引数"
reading_names Flowtract.GoogleSql.Core.RunWorld.reading_free : "R" => "読む時点の世界", "cs" => "契約の一覧", "n" => "実行後のノード", "s" => "呼び出しの場所"
reading_names Flowtract.Translate.Delivered.reader_contracts : "all" => "契約の定数", "n" => "対象のビュー", "c" => "証明目標の契約", "x" => "プロジェクトの契約"
reading_names Flowtract.Verify.Counterexample.world_conforms_of_base : "cs" => "契約の一覧", "x" => "仮定した答え"
reading_names Flowtract.GoogleSql.Core.RunWorld.shared : "n" => "一つ目のノード", "m" => "二つ目のノード", "f" => "関数", "vs" => "引数"
reading_names Flowtract.Translate.meant_no_contract : "tables" => "宣言されたテーブル", "cs" => "契約の一覧", "f" => "呼び出された関数"
reading_names Flowtract.GoogleSql.Tree.Fn.Meant.known : "f" => "呼び出された関数"

end Flowtract.Words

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
reading_noun fxTypedAll : "引数の型から意味を定める関数の名前の一覧" := Tree.typedAll

reading_names Flowtract.GoogleSql.Core.RunWorld.own_free : "cs" => "契約の一覧", "n" => "対象ノード", "F" => "置換後の関数の値", "m" => "ほかのノード", "f" => "関数", "vs" => "引数"
reading_names Flowtract.GoogleSql.Core.RunWorld.shared : "n" => "一つ目のノード", "m" => "二つ目のノード", "f" => "関数", "vs" => "引数"
reading_names Flowtract.Translate.meant_no_contract : "tables" => "宣言されたテーブル", "cs" => "契約の一覧", "f" => "呼び出された関数"
reading_names Flowtract.GoogleSql.Tree.Fn.Meant.known : "f" => "呼び出された関数"

end Flowtract.Words

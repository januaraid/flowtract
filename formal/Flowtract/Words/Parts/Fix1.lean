import Flowtract.GoogleSql.Core.Cases.KnownFunction
import Flowtract.Words.Parts.Funcs
import Flowtract.Words.Conversion

/-! # Flowtract.Words.Parts.Fix1 — words for values that differ from node to node, and for the functions no contract may be about -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

reading_phrase fxOwnAt (w : RunWorld) (n : String) : "{w}での、値を定めきっていない組み込み関数のうち、結果が引数だけで決まらないものの、ノード{n}での値" := w.own n
reading_phrase fxOwn (w : RunWorld) : "{w}での、値を定めきっていない組み込み関数のうち、結果が引数だけで決まらないものの、ノードごとの値" := w.own
reading_phrase fxLasting (f : BuiltinFn) (vs : List Value) : "引数{vs}に対する{f}の結果は、引数だけで決まる"
  note "同じ引数なら、誰がいつ実行しても同じ結果になること。SESSION_USER や、名前で指定したタイムゾーンを使う変換では、そうではない。" := f.lasting vs
reading_noun fxRest : "関数の結果が、引数のほかに依るもの"
  note "実行の時点、既定のタイムゾーン、名前で指定したタイムゾーンの規則、実行する人、Cloud KMS の鍵、BigQuery の版、文書が定めていないこと、のどれか。" := Rest
reading_phrase fxRestZone : "既定のタイムゾーン" := Rest.defaultZone
reading_phrase fxRests (f : BuiltinFn) (vs : List Value) : "引数{vs}に対する{f}の結果が、引数のほかに依るものの一覧" := f.rests vs
reading_phrase fxVaries (f : BuiltinFn) : "{f}の結果が引数のほかに依りうるもののうち、ノードごとに違いうるものの一覧" := f.varies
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
reading_names Flowtract.Translate.Delivered.reader_contracts : "all" => "契約の定数", "n" => "対象のビュー", "c" => "証明目標の契約", "x" => "プロジェクトか道具の契約", "y" => "道具の作った契約のデータ"
reading_names Flowtract.Verify.Counterexample.world_conforms_of_base : "cs" => "契約の一覧", "x" => "仮定した答え"
reading_names Flowtract.GoogleSql.Core.RunWorld.shared : "n" => "一つ目のノード", "m" => "二つ目のノード", "f" => "関数", "vs" => "引数"
reading_names Flowtract.GoogleSql.Core.BuiltinFn.lasting_iff : "f" => "関数", "vs" => "引数", "r" => "依るもの"
reading_names Flowtract.Translate.meant_no_contract : "tables" => "宣言されたテーブル", "cs" => "契約の一覧", "f" => "呼び出された関数"
reading_names Flowtract.GoogleSql.Tree.Fn.Meant.known : "f" => "呼び出された関数"

reading_phrase fxKnows (c : Core.Contract) : "契約{c}の相手である、性質だけが分かっている組み込み関数（相手が外部の処理なら値なし）" := c.knows
reading_phrase fxSuits (c : Core.Contract) (vs : Row) (r : Except Err Value) : "引数{vs}に対する結果{r}が、契約{c}に合う"
  note "契約の引数の型に合わない引数については、何も述べない。" := c.Suits vs r
reading_phrase fxAnswered (r : Except Err Value) : "値か失敗{r}を、契約の述べる形（1 行 1 列の表か、失敗）にしたもの" := answered r
reading_phrase fxCalled (cs : List Core.Contract) (qs : List Rel) : "計画{qs}のどれかが使う、契約{cs}の相手と外部の処理の一覧" := called cs qs
reading_phrase fxKnownFn (c : Translate.ContractDecl) : "契約のデータ{c}の相手である、性質だけが分かっている組み込み関数（そうでなければ値なし）" := Translate.knownFn? c
reading_phrase fxWithKnown (cs : List Translate.ContractDecl) : "契約のデータ{cs}に、相手である、性質だけが分かっている組み込み関数を書き加え、SAFE. を付けた呼び出しの契約を加えたもの" := Translate.withKnown cs
reading_phrase fxGuardedCallee (f : Callee) : "SAFE. を付けた{f}" := f.guarded
reading_phrase fxGuardedAnswer (o : Except Err Table) : "{o}の失敗を、値が NULL の 1 行 1 列に替えたもの" := Answer.guarded o
reading_phrase fxGuardedContract (c : Core.Contract) : "{c}から作った、SAFE. を付けた呼び出しの契約" := c.guarded
reading_phrase fxGuardedDecl (c : Translate.ContractDecl) : "{c}が、SAFE. を付けた呼び出しのために作ったものであること" := c.guarded
reading_phrase fxOwnAnswered (fn : String) : "GoogleSQL の関数{fn}の、解析器での名前" := Translate.ownAnswered fn
reading_noun fxGuardedAsk : "SAFE. を付けた呼び出しのために作った契約について、確認すること" := Translate.guardedAsk
reading_names Flowtract.GoogleSql.Core.Contract.guarded_permits : "c" => "関数の契約", "ps" => "引数の型", "t" => "結果の型", "a" => "引数", "o" => "元の答え", "o'" => "SAFE付きの答え"
reading_names Flowtract.GoogleSql.Core.Contract.guarded_answers : "c" => "関数の契約", "w" => "世界", "s" => "呼び出しの場所", "a" => "引数", "t" => "結果"
reading_names Flowtract.GoogleSql.Core.Contract.guarded_realizable : "c" => "関数の契約", "ps" => "引数の型", "t" => "結果の型"
reading_names Flowtract.Translate.safe_callee : "cs" => "契約の一覧", "D" => "変換の宣言", "f" => "呼ばれた関数", "g" => "呼び出しの相手", "d" => "契約の1つ"
reading_phrase fxNoCapitals (w : RunWorld) (db : Database) (t : Table) : "{w}と入力{db}について、{t}のどの行も 2 つの値を持ち、どちらの文字列にも A から Z の大文字が無い" := Cases.KnownFunction.NoCapitals w db t
reading_noun fxKnownDecls : "国名の列だけを持つ顧客テーブルと、LOWER の契約" := Cases.KnownFunction.decls
reading_noun fxKnownNodes : "国名を LOWER と SAFE.LOWER で小文字にした表だけのパイプライン" := Cases.KnownFunction.nodes
reading_names Flowtract.GoogleSql.Core.Fns.exists_suiting : "F" => "元の関数の値", "cs" => "契約の一覧", "c" => "契約の1つ", "f" => "契約の相手の関数", "vs" => "引数", "G" => "契約適合の関数値"
reading_names Flowtract.GoogleSql.Core.Contract.Holds.value : "w" => "世界", "c" => "契約", "f" => "契約の相手の関数", "ps" => "引数の型", "u" => "結果の型", "vs" => "引数"

end Flowtract.Words

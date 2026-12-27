import Flowtract.Words.Parts.Connected
import Flowtract.Words.Parts.Added
import Flowtract.Adapter.Usable

/-!
# Flowtract.Words.Parts.Usable — words for what a reading without defects says of the compile results

Each entry was written after reading its definition.
-/

open Flowtract
namespace Flowtract.Words

/-! ## Compile results that can be used -/

reading_phrase usFromUsable (i : Adapter.ReadInput) (r : Adapter.Reading) : "{r}は、{i}の成果物のうちの、使えるコンパイル結果から作ったものである"
  note "Dataform の 1 つの文書か、dbt の 1 つから 3 つのコンパイル結果。" := Adapter.FromUsable i r
reading_phrase usDbt (c : Adapter.Dbt.Compiled) (i f : Option Adapter.Dbt.Compiled) :
    "dbt のコンパイル結果（作成の状態：{c}、増分の状態：{i}、全件更新：{f}）は、どれも役割に合った 1 回の dbt compile の結果で、同じプロジェクトの別々の実行のものである" := Adapter.Dbt.Usable c i f
reading_phrase usSound (x : Adapter.Dbt.Compiled) (refresh : Bool) (m rr : Adapter.Json) :
    "{x}のマニフェストは{m}、実行記録は{rr}で、1 回の dbt compile の結果であり、組み込みのマクロが見分けられる（全件更新のものか：{refresh}）" := Adapter.Dbt.Compiled.Sound x refresh m rr
reading_phrase usOneCompile (refresh : Bool) (m rr : Adapter.Json) :
    "マニフェスト{m}と実行記録{rr}は、成功した 1 回の dbt compile のもので、SQL を変えうる引数を付けていない（全件更新のものか：{refresh}）" := Adapter.Dbt.OneCompile refresh m rr
reading_phrase usSameProject (m rr m' rr' : Adapter.Json) :
    "2 つのコンパイル結果（マニフェスト{m}と実行記録{rr}、マニフェスト{m'}と実行記録{rr'}）は、同じプロジェクトの、同じ設定での、別々の実行のものである" := Adapter.Dbt.SameProject m rr m' rr'
reading_phrase usBuiltins (m : Adapter.Json) : "マニフェスト{m}で、読み取りの頼る組み込みのマクロが見分けられる" := Adapter.Dbt.BuiltinsKnown m
reading_phrase usWithin (a b : Adapter.Json) : "マニフェスト{a}のどの要素にも、マニフェスト{b}に、同じ識別名の、同じ内容の要素がある" := Adapter.Dbt.Within a b
reading_phrase usDataform (j : Adapter.Json) : "Dataform のコンパイル結果{j}に誤りの報告は無く、アクションと依存先の名前は、どれもプロジェクトから書いてある" := Adapter.Dataform.Usable j
reading_phrase usNamed (a : Adapter.Json) : "アクション{a}の名前は、プロジェクトから書いてある" := Adapter.Dataform.Named a
reading_phrase usReadInputMk (o : String) (os : List (String × String)) (as : List Adapter.ArtifactIn) : "操作：{o}、オプション：{os}、成果物：{as}の、read の入力" := Adapter.ReadInput.mk o os as

reading_names Flowtract.Adapter.Dbt.read_usable : "c" => "作成の状態のコンパイル結果", "i" => "増分の状態のコンパイル結果", "f" => "全件更新のコンパイル結果", "x" => "コンパイル結果",
  "m" => "マニフェスト", "rr" => "実行記録"
reading_names Flowtract.Adapter.delivered_usable : "rep" => "読み取りの報告"
reading_names Flowtract.Translate.step_compile_results : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告"

end Flowtract.Words

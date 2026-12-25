import Flowtract.Words.Parts.Syntax
import Flowtract.Words.Parts.ScriptRead
import Flowtract.Words.EngineArtifact
import Flowtract.Words.Conversion
import Flowtract.GoogleSql.Tree.Script.Rounding

/-!
# Words for what is decided from the artifact instead of being asked for (`Tree.roundingNotes_iff`, `Translate.step_layout`, `Translate.step_collation`)

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql
namespace Flowtract.Words

reading_noun knLayoutColumn : "句が挙げる列" note "テーブルを作る文の、分割かクラスタ化の句が挙げる列の名前と、その句が受け付ける型。" := Adapter.LayoutColumn
reading_phrase knLayoutName (c : Adapter.LayoutColumn) : "{c}の名前" := c.name
reading_phrase knLayoutTypes (c : Adapter.LayoutColumn) : "{c}に句が受け付ける型の名前の一覧" := c.types
reading_phrase knLayoutMk (n : String) (ts : List String) : "名前：{n}、受け付ける型：{ts}からなる、句が挙げる列" := Adapter.LayoutColumn.mk n ts
reading_phrase knCarries (c : Adapter.LayoutColumn) (d : String × Core.SqlType) : "出力の列{d}が、句が挙げる列{c}と同じ名前で、句の受け付ける型を持つかどうか"
  note "名前は、大文字と小文字を区別しない。" := Translate.carries c d
reading_noun knClusterTypes : "クラスタ化の句が受け付ける型の名前の一覧" := Adapter.clusterTypes
reading_phrase knClusterColumns (ts : List String) : "クラスタ化の句に書かれる文字列{ts}が挙げる列の一覧" := Adapter.clusterColumns ts
reading_phrase knPartitionTypes (s : String) : "分割の式{s}が、列に受け付ける型の名前の一覧" := Adapter.Dataform.partitionTypes s
reading_phrase knDbtLayout (e : Adapter.Json) : "dbt のモデル{e}のテーブルを作る文の、分割とクラスタ化の句が挙げる列の一覧" := Adapter.Dbt.layoutOf e
reading_phrase knHasText (t : Core.SqlType) : "型{t}が、STRING か、STRING を要素か項目に持つ型かどうか" := t.hasText
reading_phrase knAnyText (fs : List (String × Core.SqlType)) : "項目{fs}のどれかの型が、STRING を持つかどうか" := Translate.anyText fs
reading_noun knCollationPremise : "テーブルを作るデータセットに既定の照合順序が無いという前提の文" := Translate.defaultCollationPremise
reading_phrase knToEven (t : Tree.Ty) (e : Tree.Expr) (s : Int) : "{e}の値を、型{t}のまま、小数点以下 {s} 桁に、ちょうど中間なら偶数の側へ丸める式" := Tree.roundedToEven t e s
reading_phrase knRoundingWritten (m : Proto.Msg) : "設定の値{m}に定数で書かれた丸め方が、ROUND_HALF_EVEN かどうか" note "公式文書が挙げる 2 つのどちらでもなければ値なし。" := Tree.roundingWritten m
reading_phrase knRoundingOf (n : String) (os : List Tree.RawOption) : "設定の並び{os}で、名前が{n}のものに書かれた丸め方が、ROUND_HALF_EVEN かどうか" note "書かれていなければ値なし。" := Tree.roundingOf n os
reading_phrase knColumnReasons (c : Tree.RawColumn) : "新しい列{c}の設定を断る理由の一覧" := Tree.columnReasons c

end Flowtract.Words

import Flowtract.Words.Parts.Connected
import Flowtract.Translate.Copied

/-!
# Flowtract.Words.Parts.Copied — words for what a copied table takes over

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_phrase cpLikeWritten (l : Option Tree.RawLike) : "LIKE{l}に書かれた、元のテーブルの名前（LIKE が無ければ値なし）" := Tree.likeWritten l
reading_phrase cpSource (c : Tree.RawTable) : "{c}に、LIKE、COPY、CLONE の元として書かれたテーブルの名前（どれも無ければ値なし）" := c.source?
reading_phrase cpNothing (n : Adapter.RawNode) (ts : List Schema.Table) (m : String) : "{n}のスクリプトがテーブル{m}を LIKE、COPY、CLONE の元にしても、宣言{ts}から分かるかぎり、新しいテーブルが引き継ぐ期限も制限も無い"
  note "元が自分のテーブルでも、宣言されたテーブルでも、行は期限で消えない。宣言された列は、NOT NULL でなく、NOT NULL の項目を含まず、長さも桁の指定も持たない。" := Translate.HandsOverNothing n ts m
reading_phrase cpPasses (n : Adapter.RawNode) (ts : List Schema.Table) (o : Option Tree.ScopeTable) (s : Tree.Scope) :
    "{n}のスクリプトの後に見える{s}が、最後の確認を通っている（依存先の宣言：{ts}、比べる相手のテーブル：{o}）"
  note "確認するのは、読み取りが見つけていない関数、分割の期限の設定、LIKE、COPY、CLONE の元、列の既定の値。" := Translate.Passes n ts o s
reading_phrase cpAllPass (d : String → Translate.Desk) (o : List Tree.ScopeTable) (n : Adapter.RawNode) (ts : List Schema.Table) :
    "{n}が送るどのスクリプトも、読み終えてあり、最後の確認を通っている（読み取りの材料：{d}、依存先の宣言：{ts}、前からあって文が書いてよいほかのテーブル：{o}）" := Translate.AllPass d o n ts

reading_names Flowtract.GoogleSql.Tree.item_source : "env" => "読み取りの環境", "s" => "文の前の範囲", "it" => "文", "ddl" => "作成か削除の文かどうか", "m" => "解析器の答え", "r" => "読んだ結果",
  "c" => "作成の文", "joined" => "結合する変数のテーブル", "n" => "元のテーブルの名前"
reading_names Flowtract.Translate.step_copied : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "ds" => "記述子", "cs" => "契約の全体", "raw" => "成果物のノード",
  "tables" => "宣言した表", "path" => "実行の種類", "before" => "最初の範囲", "texts" => "ジョブの文字列", "z" => "読んだ文", "ddl" => "作成か削除の文かどうか", "c" => "作成の文",
  "joined" => "結合する変数のテーブル", "source" => "元のテーブルの名前"
reading_names Flowtract.Translate.step_defaults : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "ds" => "記述子", "cs" => "契約の全体", "raw" => "成果物のノード",
  "tables" => "宣言した表", "path" => "実行の種類", "before" => "最初の範囲", "texts" => "ジョブの文字列", "commands" => "文の並び", "s" => "最後の範囲", "own" => "更新の前のテーブル",
  "again" => "更新のジョブの文字列", "after" => "スクリプトの後のテーブル", "k" => "列の番号"

end Flowtract.Words

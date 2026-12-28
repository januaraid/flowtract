import Flowtract.Words.Parts.Connected
import Flowtract.Translate.Start

/-!
# Flowtract.Words.Parts.Start — words for the table from which an update starts

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

reading_names Flowtract.Translate.step_update_start : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "記述子",
  "cs" => "契約の全体", "n" => "変換したノード", "raw" => "成果物のノード", "c" => "作成の文の並び", "u" => "更新の文の並び", "refresh" => "全件更新の文の並び", "rebuild" => "在るテーブルの全件更新の文の並び",
  "fading" => "期限つきのテーブル", "tables" => "宣言した表", "own" => "作成の後のテーブル", "creation" => "作成のジョブの文字列",
  "texts" => "更新のジョブの文字列", "s1" => "作成の後の範囲", "s2" => "更新の後の範囲", "y" => "最後の版の文", "x0" => "初回の読みの文", "s0" => "初回の読みの範囲"

end Flowtract.Words

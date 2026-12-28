import Flowtract.Words.Parts.Connected
import Flowtract.Translate.Moments

/-!
# Flowtract.Words.Parts.Clocks — words for the clock that a transaction uses

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## One clock in a transaction -/

reading_phrase ckClocks (s : Tree.Scope) (m : Proto.Msg) : "{m}の文が使う、現在の時刻の種類の一覧（文の前に見えるもの：{s}）" note "文から呼ぶ、スクリプトの関数の本体の中のものも入る。" := s.clocks m
reading_phrase ckItemClocks (z : Translate.ReadItem) : "{z}が使う、現在の時刻の種類の一覧" := z.clocks
reading_phrase ckOneClock (zs : List Translate.ReadItem) : "{zs}の、トランザクションの始まりから終わりまでの間の、どの 2 つの文も、同じ種類の現在の時刻しか使わない" := Translate.OneClock zs
reading_phrase ckOnlyAllowed (zs : List Translate.ReadItem) : "{zs}の、トランザクションの始まりから終わりまでの間の、どの文も、トランザクションの中で実行できる種類の文である" := Translate.OnlyAllowed zs
reading_phrase ckForeseen (z : Translate.ReadItem) : "{z}が、関数か手続きを作るなら、スクリプトから切り出したときに、そのような文だと分かっている" note "EXECUTE IMMEDIATE の文字列は、そのような文として切り出さない。" := Translate.Foreseen z
reading_phrase ckOneJob (t : Translate.Desk) (j : Nat) (s : Tree.Scope) (texts : List String) (zs : List Translate.ReadItem) :
    "{zs}は、番号{j}からのジョブ{texts}のうちの 1 つの、すべての文を、書かれた順に読んだものである（最初の文の前に見えるもの：{s}、読み取りに渡すもの：{t}）" := Translate.OneJob t j s texts zs
reading_phrase ckOpened (done : List Translate.Done) (cs : List Tree.Converted) (k : Nat) :
    "ノードの並び{done}と変換の並び{cs}の位置{k}がビューなら、その名前と、読むビューを開いた問い合わせの計画（ビューでなければ値なし）" note "期限で行が消えることを書き加える前の計画。" := Translate.openedView? done cs k
reading_phrase ckAtMoment : "関数の値が、実行の時刻によりうるかどうかの判定" := Translate.atMoment
reading_phrase ckAtMomentOf (f : Core.Fn) : "{f}の値が、実行の時刻によりうるかどうか" := Translate.atMoment f
reading_phrase ckClockFault (done : List Translate.Done) (cs : List Tree.Converted) : "{done}（変換：{cs}）を、トランザクションを開くスクリプトが時刻を使うビューを読むために断る理由（断らなければ値なし）"
  := Translate.clockFault? done cs

reading_names Flowtract.Translate.step_one_clock : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "t" => "読み取りの材料", "before" => "初めの範囲",
  "texts" => "送る文字列", "zs" => "読んだ文の並び"
reading_names Flowtract.Translate.step_only_allowed : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "t" => "読み取りの材料", "before" => "初めの範囲",
  "texts" => "送る文字列", "zs" => "読んだ文の並び"
reading_names Flowtract.Translate.step_foreseen : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか"
reading_names Flowtract.Translate.clockFault?_none : "done" => "読み終えたノードの並び", "cs" => "変換の並び", "e" => "読み終えたノード", "k" => "位置", "v" => "ビュー"
reading_names Flowtract.Translate.step_clock_views : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "記述子",
  "cs" => "契約の一覧", "done" => "読み終えたノードの並び", "xs" => "変換の並び", "n" => "渡されたノード", "raw" => "成果物のノード", "t" => "読み取りの材料", "before" => "初めの範囲",
  "texts" => "送る文字列", "z" => "読んだ文", "b" => "始める文かどうか", "u" => "戻すテーブル", "k" => "位置", "v" => "ビュー"

end Flowtract.Words

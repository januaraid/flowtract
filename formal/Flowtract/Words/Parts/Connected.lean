import Flowtract.Words.Parts.Followed
import Flowtract.Translate.Connected

/-!
# Flowtract.Words.Parts.Connected — words for what the checks between nodes give to a delivered translation

Each entry was written after reading its definition.
-/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core
namespace Flowtract.Words

/-! ## Views and the time zone of the statement that reads them -/

reading_phrase cnShown (n : Translate.CoreNode) : "{n}は、論理ビューかマテリアライズドビューである" := n.Shown
reading_phrase cnComputes (d : Translate.Delivered) (t : String) (v : Translate.CoreNode) :
    "{d}で、{t}という名前のものを読む文が、ビュー{v}を計算する"
  note "名前がビューのものなら、それ自身と、それが読むビューと、そのまた先のビューを計算する。" := Translate.Computes d t v
reading_phrase cnUnzoned (s : Tree.Scope) (sql : String) (m : Proto.Msg) : "文{sql}（答え：{m}）に、既定のタイムゾーンによりうるものは無い（文の前に見えるもの：{s}）"
  note "SET @@time_zone が無いものとして見る。関数を作る文については、何も述べない。" := Translate.Unzoned s sql m
reading_phrase cnZoneFree (i : Translate.StepInput) (d : Translate.Delivered) (ds : Proto.Descriptors) (cs : List Translate.ContractDecl) (raw : Adapter.RawNode) :
    "{raw}の SQL に、既定のタイムゾーンによりうるものは無い（{i}と{d}の、答えと宣言で読む、契約：{cs}、メッセージの型の表：{ds}）"
  note "SET @@time_zone が無いものとして見る。関数を作る文については、何も述べない。" := Translate.ZoneFree i d ds cs raw
reading_phrase cnZoneAsked : "既定のタイムゾーンによりうる文が、SET @@time_zone の後で動くことの記録" := Tree.zoneAsked
reading_phrase cnUnderZone (t : String) : "{t}を、SET @@time_zone の後の文が読むか書くことの記録" := Tree.underZone t
reading_phrase cnViewsNoting (ps : List String) (done : List Translate.Done) : "{done}のうち、{ps}のどれかを前提に持つビューと、そのビューを読むビューの、名前の一覧"
  := Translate.viewsNoting ps done
reading_phrase cnZoneFault (done : List Translate.Done) : "{done}を、ビューが既定のタイムゾーンによりうるために断る理由（断らなければ値なし）" := Translate.zoneFault? done
reading_phrase cnDoneNotes (d : Translate.Done) : "{d}の記録の一覧" := d.notes
reading_phrase cnDoneRaw (d : Translate.Done) : "{d}のもとの、成果物のノード" := d.raw

reading_names Flowtract.Translate.zoneFault?_none : "done" => "読み終えたノードの並び", "e" => "読み終えたノード", "v" => "ビューの名前"
reading_names Flowtract.Translate.step_zone_views : "sha" => "SHA-256の計算", "format" => "出力の形式", "toFile" => "ファイルへ書くかどうか", "rep" => "読み取りの報告", "ds" => "記述子",
  "cs" => "契約の一覧", "raw" => "成果物のノード", "z" => "読んだ文", "c" => "テーブルの場所", "t" => "読むものの名前", "v" => "計算するビュー"

end Flowtract.Words

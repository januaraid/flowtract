import Flowtract.Words.Parts.ScriptRead

/-! # Flowtract.Words.Parts.Zone — words for time zones by name and for `@@time_zone` in a script -/

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core

namespace Flowtract.Words

/-! ## Clocks of the named zones -/

reading_noun znRules : "時計の進み方" note "UTC との差が、いつ、何分に変わるか。述べる期間の始まりと終わりを持つ。" := ClockRules
reading_phrase znRuled (r : ClockRules) : "時計が{r}に従うタイムゾーン" := Core.Zone.ruled r
reading_phrase znStart (r : ClockRules) : "{r}の述べる期間の始まり（1970-01-01 0 時からの分の数）" := r.start
reading_phrase znStop (r : ClockRules) : "{r}の述べる期間の終わり（1970-01-01 0 時からの分の数）" := r.stop
reading_phrase znFirst (r : ClockRules) : "{r}の述べる期間の始まりでの、分で数えた UTC との差" := r.first
reading_phrase znChanges (r : ClockRules) : "{r}の、変わり目の時刻と、その後の差の並び" := r.changes
reading_phrase znMinutes (r : ClockRules) (t : Int) : "{r}での、時刻{t}の、分で数えた UTC との差（述べる期間の外なら値なし）" := r.minutes t
reading_phrase znRulesToUtc (r : ClockRules) (l : Int) : "{r}での日付と時刻{l}が表す時刻（分からなければ値なし）"
  note "2 度ある日付と時刻は、先のほう。時計が飛ばす日付と時刻は、1 時間後を指す時刻。" := r.toUtc l
reading_phrase znSpaced (a m : Int) (cs : List (Int × Int)) : "差{m}から始まる変わり目{cs}が、時刻{a}より後に、2 日以上あけて並び、どの差も 15 時間以内かどうか" := ClockRules.spaced a m cs
reading_phrase znIsZoneName (z : String) : "{z}が、タイムゾーンの名前であることの確かな文字列かどうか" note "+09:00 のような差は、名前ではない。" := isZoneName z
reading_noun znFactTimestampIn : "タイムゾーンを書いていてもよい文字列の、時点への変換（TIMESTAMP）" note "2 番目の引数は、文字列にタイムゾーンが無いときに使うもの。" := TimeFact.timestampIn
reading_noun znFactZoneName : "タイムゾーンの名前の検査（SET @@time_zone）" note "名前ならそのまま返し、名前でなければエラーになる。" := TimeFact.zoneName

/-! ## What depends on the default -/

reading_phrase znCastStamped (c : Proto.Msg) : "型の変換{c}の、前か後の型に TIMESTAMP があるかどうか" note "TIMESTAMP から TIMESTAMP への変換は数えない。" := Tree.castStamped c
reading_phrase znCastDepends (c : Proto.Msg) : "型の変換{c}の結果が、既定のタイムゾーンによりうるかどうか" := Tree.castDepends c
reading_phrase znReadsZone (m : Proto.Msg) : "{m}のどこかで @@time_zone を読むかどうか" := Tree.readsZone m
reading_phrase znCodeDepends (m : Proto.Msg) : "{m}の、定数のほかのところが、既定のタイムゾーンによりうるかどうか" := Tree.codeDepends m

/-! ## `@@time_zone` in a script -/

reading_phrase znSystemVariables : "解析器に知らせるシステム変数の項目（@@time_zone だけ）" := Analyzer.systemVariables

reading_noun znZoneSet : "スクリプトが決めた、既定のタイムゾーン" note "SQL に書かれた名前か、実行のときに変数が持つ値。" := Tree.ZoneSet
reading_phrase znNamed (z : String) : "名前{z}で決めたタイムゾーン" := Tree.ZoneSet.named z
reading_noun znHeld : "変数 @@time_zone の値が示すタイムゾーン" note "SET の式が定数でないとき。名前は、SQL からは分からない。" := Tree.ZoneSet.held
reading_phrase znSetMsg (z : Tree.ZoneSet) : "{z}を表す式の、解析器の答えの形" := z.msg
reading_phrase znScopeZone (s : Tree.Scope) : "{s}の、スクリプトが決めた既定のタイムゾーン（決めていなければ値なし）" := s.zone
reading_phrase znScopeFolded (s : Tree.Scope) : "{s}の関数のうち、UTC で計算した定数が本体に残るものの名前の一覧" := s.folded
reading_phrase znStated (T : String → List Nat) (sql : String) (b : Bool) (m : Proto.Msg) : "SQL：{sql}についての答え{m}の、値の確かでない日時の定数と、過去の版の時点の定数を、元の文字列の変換に戻したもの（タイムゾーンの書かれていないものも戻すか：{b}、値の意味を持たない列の位置：{T}）"
  note "値の意味を持たない列の型は、値の意味を持たない型に書き直す。CREATE TABLE の PARTITION BY の式には、UTC を書き入れる。分割は、既定のタイムゾーンによらず、UTC で決まる。" := Tree.stated T sql b m
reading_phrase znOriginIn (z : Proto.Msg) : "タイムゾーン{z}での 1950-01-01 の始まり" := Tree.originIn z
reading_phrase znInZone (z m : Proto.Msg) : "{m}の、タイムゾーンを書いていないところに{z}を書き入れたもの"
  note "既定のタイムゾーンに従う関数の呼び出しと型の変換には、それを最後の引数か AT TIME ZONE として加え、@@time_zone は、それに置き換える。列の既定の値と設定（OPTIONS）は、そのまま。" := Tree.inZone z m
reading_phrase znCallIn (z c : Proto.Msg) : "関数の呼び出し{c}が既定のタイムゾーンに従うなら、{z}を最後の引数に加えたもの（従わなければ、そのまま）" := Tree.callIn z c
reading_phrase znNowOnly (m : Proto.Msg) : "{m}から、列の既定の値と設定（OPTIONS）を除いたもの" := Tree.nowOnly m

reading_phrase znDefaultUnzoned (d : Tree.Default) : "{d}を、既定のタイムゾーンによりうるなら分からないものとしたもの" := d.unzoned
reading_phrase znMayMove (d : Tree.Default) : "{d}が、既定のタイムゾーンによりうるかどうか" := d.mayMove
reading_phrase znTakes (env : Tree.Env) (s : Tree.Scope) (it : Tree.Script.Item) (m : Proto.Msg) : "{s}のもとで、答えが{m}の文{it}が使う、列の既定の値の一覧（読み取りが尋ねること：{env}）"
  note "INSERT が値を与えない列と、DEFAULT と書かれた列のもの。" := it.takes env s m
reading_phrase znKeptNote (p : Option String) (w : List String) : "処理{w}が既定のタイムゾーンを変えないことを、{p}の文のために確かめる前提" := Tree.zoneKeptNote p w
reading_phrase znWithoutOptions (m : Proto.Msg) : "{m}から、設定（OPTIONS）だけを除いたもの" := Tree.withoutOptions m
reading_phrase znIsBuiltIn (c : Proto.Msg) : "{c}が、組み込みの関数の呼び出しかどうか" := Tree.isBuiltIn c
reading_phrase znMakesFunction (m : Proto.Msg) : "{m}が、関数を作る文かどうか" := Tree.makesFunction m
reading_phrase znPlaced (s : Tree.Scope) (sql : String) (m : Proto.Msg) : "{s}のもとで、SQL：{sql}についての答え{m}の、値の確かでない日時の定数を、元の文字列の変換に戻したもの" := s.placed sql m
reading_phrase znZoned (s : Tree.Scope) (m : Proto.Msg) : "{m}の関数の呼び出しを本体に置き換え、{s}の決めた既定のタイムゾーンがあれば、書き入れたもの" := s.zoned m
reading_phrase znDatetimeNotes (sql : String) (m : Proto.Msg) : "SQL：{sql}についての答え{m}に、文字列で書いた DATETIME があるときの、それについての前提の文" := Tree.datetimeNotes sql m
reading_phrase znEnvironment (s : Tree.Scope) (sql : String) (m : Proto.Msg) : "{s}のもとで、SQL：{sql}についての答え{m}のために、実行環境について確認する前提の文" := s.environment sql m

end Flowtract.Words

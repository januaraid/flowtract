/-!
# Flowtract.GoogleSql.Added — the declarations Flowtract adds to a script

An artifact does not say everything a statement depends on: whether two NULL keys of dbt are equal, which window a batch has, the id of a
run. Flowtract writes a variable with any value for it (`Flowtract.Adapter`, which builds the scripts). The texts stand here, because the
reading of a script has to know them (`Script.Item.added`) and imports nothing outside this area.
-/

namespace Flowtract.Adapter

/-- Whether two NULL keys are equal, where the artifact does not say it.

意味: 文字列で書かれた dbt のキーで、NULL どうしを等しいとみなすかどうかを表す変数の名前。dbt の設定
（`enable_truthy_nulls_equals_macro`）で決まり、成果物に書かれていない。Flowtract は、値の分からない変数として文に書くので、
検証はどちらの設定についても行われる。dbt が送る文に、この変数は無い。 -/
def nullsFlag : String := "flowtract_nulls_match"

/-- 意味: `nullsFlag` の宣言。値は `rand()` から作るので、TRUE も FALSE も許される。 -/
def nullsFlagDeclaration : String := "declare " ++ nullsFlag ++ " bool default (rand() < 0.5)"

/-- 意味: バッチの始まりの時刻を決める、0001-01-01 からの時間数の変数の名前。Flowtract が加える変数で、dbt が送る文には無い。 -/
def batchHour : String := "flowtract_batch_hour"

/-- 意味: バッチの期間の始まり（含む）を表す変数の名前。dbt は、この位置に時刻の文字列を書く。 -/
def batchStart : String := "flowtract_batch_start"

/-- 意味: バッチの期間の終わり（含まない）を表す変数の名前。dbt は、この位置に時刻の文字列を書く。 -/
def batchEnd : String := "flowtract_batch_end"

/-- 意味: dbt の `invocation_id`（実行ごとに新しい UUID）を表す変数の名前。dbt は、この位置に値を書く。 -/
def runId : String := "flowtract_invocation_id"

/-- 意味: `runId` の宣言。UUID の形のどの文字列でもありうる。 -/
def runIdDeclaration : String := "declare " ++ runId ++ " string default (generate_uuid())"

/-- 意味: Flowtract が、値の分からないものを表すために文に加える変数の名前。テーブルの列が同じ名前を持つと、列のほうが読まれる。 -/
def addedVariables : List String := [nullsFlag, batchHour, batchStart, batchEnd, runId]

/-- The window of one batch of dbt, as variables of the script. Which windows a run has is decided when it runs, so the
window is any one: the hour is a new value of seven hexadecimal digits (every number below 16 ^ 7 can be drawn,
`Translate.every_hour_reached`), the start is cut to the size of the batch in UTC, as dbt does. The last
window dbt makes can be empty (start = end), so that is drawn too; one whose end lies before its start selects no row either. A start at or
after 9999-01-01 is not represented. The declarations are not sent by dbt, so they must not bring a failure or a premise of their own: `safe_cast`,
`ifnull` and the two bounds make them succeed for every value of the hour, without an argument about the text of a UUID, and the zone is written, so that
nothing is supposed about the default time zone.

意味: バッチ一つの期間を、値の分からない変数として宣言する文。始まりは、UTC で大きさ `size` に切りそろえた、どの時刻でもありうる
（0001-01-01 から 9998 年の終わりまで）。終わりは、その次の区切りか、始まりと同じ時刻（空の期間）。どの期間を実行するかは、実行のとき
に決まり、成果物に書かれていないので、どの期間についても検証する。

例: 大きさが `day` なら、始まりは 2024-05-01 00:00:00、終わりは 2024-05-02 00:00:00 でありうる。 -/
def windowDeclarations (size : String) : List String :=
  let next :=
    if size = "month" then "timestamp_trunc(timestamp_add(" ++ batchStart ++ ", interval 31 day), month, 'UTC')"
    else if size = "year" then "timestamp_trunc(timestamp_add(" ++ batchStart ++ ", interval 366 day), year, 'UTC')"
    else "timestamp_add(" ++ batchStart ++ ", interval 1 " ++ size ++ ")"
  [ "declare " ++ batchHour ++ " int64 default (ifnull(safe_cast(concat('0x', substr(generate_uuid(), 1, 7)) as int64), 0))",
    "declare " ++ batchStart ++ " timestamp default (timestamp_trunc(timestamp_seconds(if(" ++ batchHour ++ " >= 0 and " ++ batchHour ++
      " < 87640656, " ++ batchHour ++ ", 0) * 3600 - 62135596800), " ++ size ++ ", 'UTC'))",
    "declare " ++ batchEnd ++ " timestamp default (if(rand() < 0.5, " ++ batchStart ++ ", " ++ next ++ "))" ]

/-- 意味: Flowtract が、値の分からないものを表すために加える宣言の文のすべて。dbt が送る文には無い。 -/
def addedDeclarations : List String := nullsFlagDeclaration :: runIdDeclaration :: ["hour", "day", "month", "year"].flatMap windowDeclarations

end Flowtract.Adapter

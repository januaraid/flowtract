/-!
# Flowtract.GoogleSql.Settings — what BigQuery accepts in a label and as a range of partitions

One rule for the settings of a tool (`Flowtract.Adapter`) and for the statements an author writes (`Tree.Scope`), which reach BigQuery alike.
-/

namespace Flowtract.GoogleSql

/-- The requirements for labels in the documentation of BigQuery (docs/labels-intro, read 2026-12-26): at most 63 characters; lowercase letters, digits, `_`,
`-` and international characters; a key is not empty and begins with a lowercase or an international letter. Which characters outside ASCII are no letters
the page does not say, so all of them are accepted here. Tried on BigQuery with 14 statements `CREATE TABLE … OPTIONS (labels = …)` on that day: all agreed.

意味: 文字列 `s` が、BigQuery の文書がラベルの値（`key` が真なら、ラベルのキー）に許すものであること。例: `sales_team`、値だけなら `1` と空の文字列も。`Sales Team` は違う。 -/
def labelText (key : Bool) (s : String) : Bool :=
  s.length ≤ 63 && s.toList.all (fun c => 127 < c.val || c.isLower || c.isDigit || c == '_' || c == '-') &&
    (!key || s.toList.head?.any fun c => decide (127 < c.val) || c.isLower)

/-- 意味: BigQuery が許さないラベルについての報告が述べる、ラベルの決まり（`labelText`）。 -/
def labelRule : String :=
  "a key and a value have at most 63 characters, lowercase letters, digits, _ and - or characters outside ASCII, and a key begins with a letter"

/-- BigQuery refused `kms_key_name = 'abc'` and named the form `projects/…/cryptoKeys/…` (2026-12-26).

意味: 文字列 `s` が、暗号鍵の名前の形であること。`projects/` で始まり、`cryptoKeys` の後に名前が続く。 -/
def keyText (s : String) : Bool :=
  let parts := s.splitOn "/"
  parts.head? == some "projects" && ((parts.dropWhile (· != "cryptoKeys")).drop 1).head?.any (· != "") && parts.all (· != "")

/-- 意味: 主キーか外部キーの宣言を加えることについての、外部で確認する前提の文。 -/
def keysText : String :=
  "BigQuery does not check the keys that a statement declares, and may rely on them when it plans a query; by its documentation a query over data that violate them may return incorrect results. Flowtract concludes nothing from them, no uniqueness either. \
      Confirm outside, or state it as a requirement and prove it, that the rows of the table never violate them: the values of a primary key are unique and not NULL, and those of a foreign key occur in the table it refers to, in columns that are the primary key there."

/-- 意味: 設定 `name` に、Flowtract が計算しない値 `value` が書かれているとき、外で確認する事実の文。 -/
def computedOption (name value : String) : String :=
  "The value of the option " ++ name ++ " is " ++ value ++ ", which BigQuery computes when the statement runs. Confirm outside that this ends without an error and gives a value that the option takes; otherwise the statement fails."

/-- The quotas of BigQuery: 16,384 characters for a table, 1,024 for a column.

意味: 文字列 `s` が、BigQuery が説明に許す長さを超えること。`column` は、列の説明であること。 -/
def descriptionTooLong (column : Bool) (s : String) : Bool := decide ((if column then 1024 else 16384) < s.length)

/-- 意味: 一つのテーブルが持てる、分割の数の上限（BigQuery）。 -/
def partitionLimit : Int := 10000

/-- `RANGE_BUCKET(c, GENERATE_ARRAY(start, stop, step))`: a range begins at every `step` from `start` on, below `stop`.

意味: 整数の範囲による分割の、始まり `start`、終わり `stop`、幅 `step` を、BigQuery がどの実行でも受け付けないなら、その理由。 -/
def rangeProblem (start stop step : Int) : Option String :=
  if step ≤ 0 then some "the interval is not greater than 0"
  else if stop ≤ start then some "the end is not greater than the start"
  else if partitionLimit < (stop - start + step - 1) / step then some "more ranges than the 10,000 partitions a table can have"
  else if start < -2 ^ 63 ∨ 2 ^ 63 ≤ stop then some "a number outside INT64"
  else none

end Flowtract.GoogleSql

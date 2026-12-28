/-!
# Flowtract.GoogleSql.Settings — what BigQuery accepts in a label and as a range of partitions

One rule for the settings of a tool (`Flowtract.Adapter`) and for the statements an author writes (`Tree.Scope`), which reach BigQuery alike.
-/

namespace Flowtract.GoogleSql

/-- 意味: テーブルに宣言されたキー。`name` は、主キーなら「なし」、外部キーならその名前（小文字にそろえる。無ければ空の文字列）。`columns` はキーの列、`refers` は、外部キーの指すテーブルと、その列の名前。 -/
structure TableKey where
  name : Option String
  columns : List String
  refers : Option (String × List String) := none
  deriving DecidableEq, Repr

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

/-- The form in the documentation of BigQuery (docs/customer-managed-encryption). BigQuery refused `kms_key_name = 'abc'` and a name without a location or without a key ring,
and takes a version of a key (2026-12-26).

意味: 文字列 `s` が、暗号鍵の名前の形 `projects/P/locations/L/keyRings/R/cryptoKeys/K` であること。後に `/cryptoKeyVersions/V` が続いてもよい。どの名前も空でない。 -/
def keyText (s : String) : Bool :=
  match s.splitOn "/" with
  | ["projects", p, "locations", l, "keyRings", r, "cryptoKeys", k] => [p, l, r, k].all (· != "")
  | ["projects", p, "locations", l, "keyRings", r, "cryptoKeys", k, "cryptoKeyVersions", v] => [p, l, r, k, v].all (· != "")
  | _ => false

/-- The documentation of the tags (Resource Manager, "Creating and managing tags") excludes these characters from the short name of a key and of a value.

意味: 文字列 `s` が、タグのキーか値の短い名前であること。空でなく、引用符、`\`、`/`、制御文字を含まない。 -/
def tagText (s : String) : Bool := s != "" && s.toList.all fun c => c != '\'' && c != '"' && c != '\\' && c != '/' && decide (32 ≤ c.val) && c.val != 127

/-- BigQuery refused `tags = [('env', 'prod')]` with "Invalid tagKey" (2026-12-26). The documentation (docs/tags) names the key by the organization or the project it belongs to.

意味: 文字列 `s` が、タグのキーの名前の形であること。組織かプロジェクトと、キーの名前を、`/` でつないだもの。例: `shop-project/env`。 -/
def tagKeyText (s : String) : Bool :=
  match s.splitOn "/" with
  | [parent, key] => tagText parent && tagText key
  | _ => false

/-- The last moment of a TIMESTAMP is the end of the year 9999. A run is taken to begin from 2000 on and before 2100 (`Clock.InService`), so there is a length that fits from every
such moment, one that fits from none, and lengths between the two. BigQuery took 69,000,000 hours and refused 100,000,000 (2026-12-26).

意味: 実行の時点に `seconds` 秒を足した時刻を、テーブルの期限にできるかどうか。0 秒ではテーブルがすぐに消え、長すぎれば足し算が失敗する。実行の時点によって変わる長さでは「なし」。 -/
def expiryFits (seconds : Nat) : Option Bool :=
  if seconds = 0 then some false
  else if seconds ≤ 253402300799 - 4102444800 then some true
  else if 253402300799 - 946684800 < seconds then some false
  else none

/-- 意味: 外部キーの指すテーブル `to` に、その列の主キーがあるという、外部で確認する前提の文。`key` は、外部キーの列か、それを宣言する文。`columns` は、参照先の列。分からなければ空。
`asked` は、パイプラインが `to` を作り、その行が主キーを守ることをモデルの中で確かめること。そのときは、行については何も確認しない。 -/
def foreignText (key to : String) (columns : List String) (asked : Bool) : String :=
  "The foreign key " ++ key ++ " refers to the table " ++ to ++ ". Confirm outside that this table is there whenever the key is declared, and has " ++
    (if columns.isEmpty then "a primary key on exactly the columns the foreign key names" else "the primary key (" ++ ", ".intercalate columns ++ ")") ++
    ", of the same types; otherwise BigQuery refuses the statement, and the run fails." ++
    if asked then " That the rows of " ++ to ++ " satisfy this primary key is checked in the run and is no premise."
    else " Confirm too that the rows of " ++ to ++ " satisfy that primary key, unique and not NULL: BigQuery may rely on both keys together when a query joins the tables."

/-- 意味: キー `k` を、文の中で示す形。 -/
def TableKey.shown (k : TableKey) : String :=
  match k.refers with
  | none => "the primary key (" ++ ", ".intercalate k.columns ++ ")"
  | some (p, ps) => "the foreign key (" ++ ", ".intercalate k.columns ++ ") to " ++ p ++ " (" ++ ", ".intercalate ps ++ ")"

/-- 意味: 実行の前の行を持ち越すテーブル `t` に、どれかの文がキーを宣言するとき、その行についての、外部で確認する前提の文。 -/
def earlierText (t : String) : String :=
  "The table " ++ t ++ " can have rows from before the run, and a statement or a contract of the project declares a key on it. Flowtract checks the key after the statements of this run that add rows to it or change them, over all rows of the table, a foreign key also before the first statement, a primary key before it where another entry of the project writes the table too, and does not take it that the earlier rows satisfy it: what a proof needs of them is an assumption that the specification states. \
      Confirm outside that the rows the table has before the run were left by runs of these statements, with these keys declared, and that nothing else wrote it; this is about rows from before the key was declared too. Otherwise a statement that reads the table before the first check may find other rows than Flowtract computes, because BigQuery may rely on the key."

/-- 意味: パイプラインが読むだけのテーブル `t` の外部キー `k` の指す、やはり読むだけのテーブル `p` の行が、期限で消えうるときの、外部で確認する前提の文。 -/
def agedText (t : String) (k : TableKey) (p : String) : String :=
  "The table " ++ t ++ " can have " ++ k.shown ++ ", and rows of " ++ p ++ " go when they reach an expiration that is declared for it. No SQL of the pipeline writes either table. BigQuery may take a row of " ++ p ++ " that has gone to be there still, because it relies on the key. \
      Confirm outside that no row of " ++ p ++ " to which a row of " ++ t ++ " refers reaches its expiration before or while the pipeline runs."

/-- 意味: パイプラインの書くテーブルのキーを、読む前に確かめたと言えない原因。

* `both` — ノード `node` が、キーのテーブルと、行が期限で消えうる参照先の、両方を書く
* `unasked` — キーのテーブルを最後に書いたノード `node` が、どの実行でも終わりにキーを確かめる、とは言えない
* `later` — キーのテーブルが最後に書かれた後で、ノード `node` が参照先を書く
* `unwritten` — 読むノードより前のどのノードも、キーのテーブルを書かず、読むノードも確かめない
* `shared` — ノード `node` の前後の文が書くキーのテーブルを、プロジェクトのほかの要素も書く -/
inductive LooseCause where
  | both (node : String)
  | unasked (node : String)
  | later (node : String)
  | unwritten
  | shared (node : String)
  deriving DecidableEq, Repr

/-- The cause that applies, and only the ways out that remove it. Dropping the key removes every one.

意味: パイプラインの書くテーブル `t` のキー `k` を、読む前に確かめたと言えないために、変換を断る文。原因 `cause` と、それに効く直し方だけを挙げる。 -/
def looseText (t : String) (k : TableKey) (cause : LooseCause) : String :=
  let parent := match k.refers with
    | some r => r.1
    | none => ""
  let why := match cause with
    | .both n => (n ++ " writes both " ++ t ++ " and " ++ parent ++ ", whose rows expire",
        ", or the expiration of " ++ parent ++ ", or write the two tables in nodes of their own, " ++ parent ++ " first")
    | .unasked n => (n ++ ", the last node that writes " ++ t ++ " before, does not check the key at the end of every run",
        ", or declare the key in every run of " ++ n ++ ", after its other statements (ALTER TABLE with " ++ (if parent.isEmpty then "DROP PRIMARY KEY IF EXISTS and ADD PRIMARY KEY" else "ADD CONSTRAINT IF NOT EXISTS, or DROP CONSTRAINT IF EXISTS and ADD CONSTRAINT") ++ ")")
    | .later n => (n ++ " writes " ++ parent ++ " after the last node that writes " ++ t, ", or let the last node that writes " ++ t ++ " depend on " ++ n ++ ", so that it runs after it")
    | .unwritten => ("no node before this one writes " ++ t ++ ", and this node does not check the key itself",
        ", or, if a node of the project makes " ++ t ++ ", let this node depend on it; if none does, read " ++ (if parent.isEmpty then t else "both tables") ++ " by name, in a table or an operation that writes " ++ (if parent.isEmpty then "it not" else "neither"))
    | .shared n => ("statements beside " ++ n ++ " write " ++ t ++ ", and another entry of the project writes it too", ", or let one entry alone write " ++ t)
  "this node reads or writes the rows of " ++ t ++ (if parent.isEmpty then "" else " and of " ++ parent) ++ "; " ++ t ++ " can have " ++ k.shown ++
    ", BigQuery may rely on it, and it is not shown that the rows satisfy it when they are read: " ++ why.1 ++
    ". To go on, drop the declared key (BigQuery does not enforce it)" ++ why.2 ++ ". This is a limit of Flowtract for now"

/-- BigQuery was seen (2026-12-26) to have no foreign key any more after CREATE OR REPLACE TABLE or DROP TABLE of the table it refers to, and after DROP PRIMARY KEY there, also where the
key was declared again. The documentation says only that a foreign key refers to a primary key.

意味: テーブル `t` の外部キーが指すテーブル `p` を、文が作り直すか消すか、その主キーを消すとき、外部キーもなくなるという、外部で確認する前提の文。 -/
def endedText (t p : String) : String :=
  "The table " ++ t ++ " has a foreign key to " ++ p ++ ", and a statement of the run replaces or drops " ++ p ++ ", or drops its primary key. Flowtract takes it that the foreign key ends there: until a statement declares it again, the rows of " ++ t ++ " are not checked against the new " ++ p ++ ". \
      BigQuery was seen to remove the foreign key then, but its documentation says only that a foreign key refers to a primary key. Confirm outside that " ++ t ++ " has no foreign key to " ++ p ++ " at that point; if it can have one, drop it in the statements (DROP CONSTRAINT) or declare it again."

/-- That the rows satisfy a key is asked of what the pipeline writes, so the premise is only that there is no other key.

意味: 前からあるテーブルに、プロジェクトの SQL から見えないキーが無いという、外部で確認する前提の文の、確認する事。 -/
def unseenKeysFact : String := "The table has no primary key and no foreign key but those that the SQL and the settings of the project show."

/-- 意味: `unseenKeysFact` の、続きの説明。 -/
def unseenKeysMore : String :=
  "Such a key can be left by an earlier version of the code, by a statement outside the project, or by one whose text is computed in the run. Flowtract checks the keys that it finds in the SQL and the settings of the project, after the statements that add or change rows; one that it does not find is not checked. BigQuery does not check a key, but may rely on it and then return other rows. If the table has such a key, drop it, or declare it in a statement of the project with a constant text."

/-- 意味: 依存閉包の外の要素 `entry` が、テーブル `t` にキー `k` を宣言し、Flowtract がそれを確かめないことについての、外部で確認する前提の文。パイプラインの SQL が作らないテーブルについてだけ挙げる（`Translate.strayKeys`）。 -/
def strayText (entry t : String) (k : TableKey) : String :=
  "The entry " ++ entry ++ " of the project, which is outside the dependency closure, declares on the table " ++ t ++ " " ++ k.shown ++
    ", and Flowtract does not check the rows of the table against it. Confirm outside that they satisfy it whenever a statement of the closure or a later reader reads the table, or that the table does not have the key then." ++
    " BigQuery does not check a declared key, but may rely on it and then return other rows."

/-- 意味: 依存閉包の外の要素 `entry` がテーブル `t` に宣言するキー `k` を、実行の中で確かめることについての文。確かめる理由が、依存閉包の外にあるので、挙げる。 -/
def askedText (entry t : String) (k : TableKey) : String :=
  "The entry " ++ entry ++ " of the project, which is outside the dependency closure, declares on the table " ++ t ++ " " ++ k.shown ++
    ", and Flowtract therefore checks the rows of the table against it in the run (the nodes whose names end in #keyed). A key that the entry drops again, or declares only in a procedure, is taken as declared. If the table never has the key, the check asks more than is needed; confirm outside that it is meant."

/-- 意味: 要素の文について、読み切れないか、変換が考えに入れないこと。

* `text` — すること全体か、関わるテーブルが分からないか、データセットの既定の期限を変えること。まとめて挙げる（`unreadListText`）
* `hidden` — 実行するものが、成果物に無いこと。まとめて挙げる
* `key` — 一時テーブルかもしれない名前のテーブルに、キーを宣言すること
* `taken` — キーの見えない元からテーブルを作り、キーを引き継ぐこと
* `expiry` — テーブルの行か、テーブルやビューの期限を決めること
* `filter` — テーブルを読むクエリに、分割の列での絞り込みを求めること
* `stale` — 古い行が返りうるようにすること
* `withheld` — 行か列の値を、権限の無い読み手に隠すこと -/
inductive Unread where
  | text
  | hidden
  | key
  | taken
  | expiry
  | filter
  | stale
  | withheld
  deriving DecidableEq, Repr

/-- 意味: 要素の名前の一覧の示し方。3 つまでは名前で、それより多ければ数と、`always`（いつも名前を挙げるもの）で示す。`cut`（文が縮めてある）なら、1 つは名前を挙げる。 -/
def entriesShown (cut : Bool) (entries always : List String) : String :=
  let always := if cut && always.isEmpty then entries.take 1 else always
  if entries.length ≤ 3 then ", ".intercalate entries else
    toString entries.length ++ " entries" ++ if always.isEmpty then "" else ", among them " ++ ", ".intercalate always

/-- 意味: 確かめられていないキーの害。 -/
def reliedText : String := " BigQuery does not check a declared key, but may rely on it and then return other rows."

/-- 意味: 依存閉包の外の要素の、すること全体が分からないものについての、外部で確認する前提の文。1 つにまとめる。`statements` は、文と、それを持つ要素の示し方。`hidden` は、実行するものが成果物に無い理由（`Adapter.Writer.unseen`）と、その要素のすべて。 -/
def unreadListText (statements : List (String × String)) (hidden : List (String × List String)) : String :=
  "Entries of the project outside the dependency closure may declare a key, make a table that takes over keys, or change what a reader of a table gets (when rows expire, a partition filter that every query needs, older rows, rows or values kept from a reader), by what Flowtract does not know completely or does not take into account: " ++
    "; ".intercalate (statements.map (fun x => "`" ++ x.1 ++ "` (in " ++ x.2 ++ ")") ++ hidden.map fun x => "what those run that " ++ x.1 ++ ": " ++ ", ".intercalate x.2) ++
    ". Confirm outside that none of them does this to a table that the closure makes: a key there is checked only where Flowtract can read its declaration. Confirm of a table that the closure only reads that none of them does this either, or that its rows satisfy the key whenever they are read, none of them expires, and every reader of the closure gets all of them as they are." ++ reliedText

/-- 意味: 依存閉包の外の要素の文 `statement` を、変換が考えに入れないことについての、外部で確認する前提の文。`entries` は、要素の示し方、`tables` は、関わるテーブル。 -/
def unreadText (entries : String) (u : Unread) (statement : String) (tables : List String) : String :=
  let on := ", ".intercalate tables
  "Outside the dependency closure, the project contains the statement `" ++ statement ++ "` (in " ++ entries ++ "), " ++
  match u with
  | .expiry => "which sets when " ++ on ++ " or rows of it expire. Flowtract computes the closure without this setting. Confirm outside that no row of the table that a run or a later reader needs reaches this expiration; otherwise state the expiration in the settings of the table."
  | .filter => "which demands of every query of " ++ on ++ " a filter on the partitioning column, and a statement without one fails. Flowtract computes the closure without this setting. Confirm outside that every statement of a run, and every later reader, that reads or changes the table has such a filter; otherwise state the demand in the settings of the table, or drop it."
  | .stale => "which lets a reading of " ++ on ++ " return older rows than those of its query or its last statement. Flowtract computes the closure without this setting. Confirm outside that no reading by a run or a later reader returns older rows; otherwise state the setting in the settings of the table or view."
  | .withheld => "which keeps rows or values of " ++ on ++ " from readers without a permission: such a reader gets fewer rows or masked values, in general without an error. Flowtract computes the closure as if every reader got all rows and values. Confirm outside that the accounts that run the closure do, and tell later readers for whom the verified requirements do not hold."
  | .taken => "which makes " ++ on ++ " from a table, or from an earlier state of it, whose keys the SQL of the project does not show, and hands these keys on. Confirm outside that there are none; where the closure only reads " ++ on ++ ", it is enough that its rows satisfy them whenever they are read." ++ reliedText
  | _ => "which declares a key on, or hands keys on to, " ++ on ++ " or a temporary table of the same name; Flowtract does not decide which. Confirm outside that it is the temporary table; where the closure only reads " ++ on ++ ", it is enough that its rows satisfy the key whenever they are read." ++ reliedText

/-- BigQuery gives the new table the primary key and the foreign keys of the source, for LIKE, COPY and CLONE (observed 2026-12-26).

意味: LIKE、COPY、CLONE で作ったテーブル `name` が、元のテーブル `source` の主キーと外部キーを引き継ぐことについての、外部で確認する前提の文。`apart` は、2 つのテーブルのプロジェクトが違うこと。`moved` は、後の文が消すか、名前か型を変える、新しいテーブルの列。 -/
def tookText (name source : String) (apart : Bool) (moved : List String) : String :=
  "The table " ++ name ++ " is made from " ++ source ++ " with LIKE, COPY or CLONE, and takes over the primary key and the foreign keys of " ++ source ++ ", if there are any. Flowtract checks the rows of " ++ name ++ " against those keys of " ++ source ++ " that it finds in the SQL and the settings of the project. Confirm outside that " ++ source ++ " has no other primary key and no other foreign key; if it has one, drop it from the new table (DROP PRIMARY KEY IF EXISTS, DROP CONSTRAINT IF EXISTS), or declare it on " ++ source ++ " in a statement of the project with a constant text." ++ reliedText ++
    (if apart then " Confirm outside too that " ++ source ++ " has no foreign key: the new table is in another project, and BigQuery has no foreign key to a table of another project." else "") ++
    if moved.isEmpty then "" else " Confirm outside too that none of these columns is one of such a key: " ++ ", ".intercalate moved ++ ". A later statement drops, renames or converts them, which BigQuery refuses for a column of a key."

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

import Flowtract.Translate.CopyCuts
import Flowtract.Translate.SpanCheck
import Flowtract.Translate.Step
import Flowtract.GoogleSql.Tree.Forms

/-!
# Flowtract.Translate.OwnForms — the statements Flowtract writes, read by the reader, pass Flowtract's own checks

Some checks recognise the form of statements that Flowtract wrote itself: `swapOf` and `copyForm?` for the replacement of partitions, `Batch.draws` for the time span of a batch, `handsOver` for
the rows a program gets, `Script.Item.aimed` and `Original.round` for conditions and FOR. A project whose statements they do not recognise ends with a failure or a refusal although nothing is wrong with it.
What they look at is what the reader makes of the statements, so a change of the reader (say of the value a variable holds) can make them blind. Here the reader itself runs while this file is
compiled, on the answers of the analyzer for these statements, for every type and unit of a partition and every size of a batch, and the checks are asked. If one of them does not recognise its
statements, this file does not compile.

The texts are compared with those that are written, so that a change of a text is noticed here as well. That the analyzer answers these texts with these trees is trusted: the trees were
written by hand, without the places and names it adds. Nothing of the product uses this file.
-/

namespace Flowtract.Translate.OwnForms

open GoogleSql GoogleSql.Tree
open GoogleSql.Tree.Forms (hd int)
open Proto (Msg)

/-- 意味: 名前 `n` の組み込みの関数で、型 `ts` の引数を取り、型 `r` の値を返すもの。 -/
def builtin (n : String) (ts : List Ty) (r : Ty) : GoogleSql.Tree.Fn := Forms.typedFn n ts r

/-- 意味: 分割の宣言 1 つと、分割の列の型と、列から分割の値を作る式と、その式の型。 -/
structure Kind where
  spec : Adapter.PartitionSpec
  type : Ty
  cut : GoogleSql.Tree.Expr → GoogleSql.Tree.Expr
  value : Ty

/-- 意味: 日時の部分の型。 -/
def unitTy : Ty := .enum "googlesql.functions.DateTimestampPart" "googlesql/public/functions/datetime.proto"

/-- 意味: 型 `type` の列を `unit` ごとに分ける宣言。 -/
def timed (type unit : String) : Kind :=
  let t : Ty := .simple (String.ofList (type.toList.map Char.toUpper))
  let p : Adapter.PartitionSpec := { field := "at", dataType := type, granularity := unit }
  ⟨p, t, fun e => .call (builtin (cutName p) (if p.truncated then [t, unitTy] else [t]) t) t
    (e :: if p.truncated then ((partitionPart unit).map fun u => Expr.lit unitTy (.enum u.num) false 0).toList else []), t⟩

/-- 意味: 整数の列を、`start` から `step` ずつに分ける宣言。 -/
def ranged (start step : Int) : Kind :=
  let minus := builtin "$subtract" [int, int] int
  ⟨{ field := "at", dataType := "int64", range := some (toString start, "1000", toString step) }, int, fun e =>
    if step = 1 then e else .call minus int [e, .call (builtin "mod" [int, int] int) int [.call minus int [e, .lit int (.int start) false 0], .lit int (.int step) false 0]], int⟩

/-- 意味: 受け付ける時刻の分割。 -/
def times : List Kind := (["timestamp", "datetime"].flatMap fun t => ["hour", "day", "month", "year"].map (timed t)) ++ ["day", "month", "year"].map (timed "date")

/-- 意味: 検査にかける分割のすべて。 -/
def kinds : List Kind := times ++ [ranged 0 10, ranged 5 7, ranged 0 1]

/-! ## The texts -/

/-- 意味: 書かれる文。`copied` は `copy_partitions`、`w` と `w'` は分割の値の式。 -/
def written (type w w' : String) (first : Option String) : List String :=
  ["declare dbt_partitions_for_replacement array<" ++ type ++ ">"] ++
  (match first with
    | some f => ["assert not exists (\n  select 1 from `p`.`d`.`t__dbt_tmp` where at is null or at < " ++ f ++ "\n)"]
    | none => []) ++
  ["set (dbt_partitions_for_replacement) = (\n  select as struct\n    array_agg(distinct " ++ w ++ " IGNORE NULLS)\n  from `p`.`d`.`t__dbt_tmp`\n)",
   "merge into `p`.`d`.`t` as DBT_INTERNAL_DEST\nusing (\nselect * from `p`.`d`.`t__dbt_tmp`\n) as DBT_INTERNAL_SOURCE\non FALSE\nwhen not matched by source\n and " ++ w' ++
     " in unnest(dbt_partitions_for_replacement)\n then delete\nwhen not matched then insert\n  (`id`, `at`)\nvalues\n  (`id`, `at`)",
   "drop table if exists `p`.`d`.`t__dbt_tmp`"]

/-- 意味: dbt の更新の文のうち、最後のジョブのもの。中間テーブルを作るジョブは、前に別に送られる。 -/
def sent (k : Kind) (copied : Bool) : Option (List String) :=
  ((({ method := .overwriteDynamic k.spec, partition := some k.spec, compared := true, copied := copied } : Adapter.DbtUpdate).jobs
    { table := "`p`.`d`.`t`", temp := "`p`.`d`.`t__dbt_tmp`", columns := ["id", "at"] } "select 1").getLast?)

#guard sent (timed "timestamp" "month") false = some (written "timestamp" "timestamp_trunc(at, month)" "timestamp_trunc(DBT_INTERNAL_DEST.at, month)" none)
#guard sent (timed "date" "day") true = some (written "date" "date(at)" "date(DBT_INTERNAL_DEST.at)" (some "date '1000-01-01'"))
#guard sent (timed "datetime" "hour") true = some (written "datetime" "datetime_trunc(at, hour)" "datetime_trunc(DBT_INTERNAL_DEST.at, hour)" (some "datetime '1000-01-01'"))
#guard sent (timed "timestamp" "day") true =
  some (written "timestamp" "timestamp_trunc(at, day)" "timestamp_trunc(DBT_INTERNAL_DEST.at, day)" (some "timestamp '1000-01-01 00:00:00+00'"))
#guard sent (ranged 0 10) false = some (written "int64" "(at - MOD(at - 0, 10))" "(DBT_INTERNAL_DEST.at - MOD(DBT_INTERNAL_DEST.at - 0, 10))" none)
#guard sent (ranged 0 1) false = some (written "int64" "at" "DBT_INTERNAL_DEST.at" none)

/-! ## The answers of the analyzer for them -/

def temp : String := "p.d.t__dbt_tmp"
def target : String := "p.d.t"
def held : String := "dbt_partitions_for_replacement"
def bool : Ty := .simple "BOOL"
def env : GoogleSql.Tree.Env := ({ tables := fun _ => none } : GoogleSql.Tree.Decls).env

/-- 意味: 変数を読む式。解析器の答えでは、変数は定数の節になる（`answer`）。 -/
def var (t : Ty) (name : String := held) : GoogleSql.Tree.Expr := .call ⟨variablePrefix ++ name, ⟨[], ⟨"ARG_KIND_EXPR_FIXED", some t, 1, none⟩, 0, none⟩, false⟩ t []

/-- 意味: `var` の答えであること。 -/
def isVar (name : String) : Msg → Bool
  | .mk _ [("resolved_function_call_base_node", [.msg (.mk _ [(_, [.msg c])])])] =>
    (match ((oneMsg c "parent").bind (oneMsg · "function")).bind (·.get? "name") with | some [.str n] => n == variablePrefix ++ name | _ => false)
  | _ => false

/-- 意味: 文 `r` の、解析器の答え。変数は、型 `t` の定数の節。 -/
def answer (t : Ty) (r : RawStmt) (name : String := held) : Msg :=
  let c := exprMsg "resolved_constant_node" (.mk "googlesql.ResolvedConstantProto"
    [("parent", [.msg (typedMsg (ty.write t))]), ("constant", [.msg (.mk "googlesql.ConstantRefProto" [("name", [.str name])])])])
  (swap (fun _ => false) (fun _ y => if isVar name y then some c else none) ((rawRule env.withVariables).write r) 0).1

def cols (k : Kind) (i : Nat) (n : String) : List Col := [⟨i, n, "id", int⟩, ⟨i + 1, n, "at", k.type⟩]
def scan (k : Kind) (i : Nat) : GoogleSql.Tree.Scan := .table (hd (cols k i temp)) temp "" [0, 1]
def list (k : Kind) : Ty := .array k.value

/-- 意味: `declare … array<…>` のために解析する `SELECT (CAST(NULL AS …))`。 -/
def declared (k : Kind) : RawStmt :=
  let c : Col := ⟨1, "$query", "$col1", list k⟩
  .query ⟨[("$col1", c)], .project (hd [c]) [(c, .lit (list k) .null true 0)] (.singleRow (hd [])), false⟩

/-- 意味: `assert not exists (…)`。`first` は、日付の最初のもの。 -/
def asserted (k : Kind) (first : Lit) : RawStmt :=
  let at' : Col := ⟨2, temp, "at", k.type⟩
  let one : Col := ⟨3, "$expr_subquery", "$col1", int⟩
  .assert (.call (builtin "$not" [bool] bool) bool [.subquery bool "EXISTS" [] none
    (.project (hd [one]) [(one, .lit int (.int 1) false 0)] (.filter (hd (cols k 1 temp)) (scan k 1)
      (.call (builtin "$or" [bool, bool] bool) bool
        [.call (builtin "$is_null" [k.type] bool) bool [.col at' false], .call (builtin "$less" [k.type, k.type] bool) bool [.col at' false, .lit k.type first false 0]])))]) none

/-- 意味: `set (…) = (select as struct array_agg(distinct … IGNORE NULLS) from …)`。 -/
def collected (k : Kind) : RawStmt :=
  let s : Ty := .struct [("", list k)]
  let days : Col := ⟨3, "$aggregate", "$agg1", list k⟩
  let made : Col := ⟨4, "$make_struct", "$struct", s⟩
  let out : Col := ⟨5, "$query", "$col1", s⟩
  .query ⟨[("$col1", out)], .project (hd [out]) [(out, .subquery s "SCALAR" [] none (.project (hd [made]) [(made, .makeStruct s [.col days false])]
    (.project (hd [days]) [] (.aggregate (hd [days]) (scan k 1) []
      [(days, .mk (builtin "array_agg" [k.type] (list k)) (list k) [k.cut (.col ⟨2, temp, "at", k.type⟩ false)] true "IGNORE_NULLS" none [] none)]))))] (.singleRow (hd [])), false⟩

/-- 意味: `merge into … on FALSE when not matched by source and … in unnest(…) then delete when not matched then insert …`。`more` は、消す条件に続く条件。 -/
def merged (k : Kind) (name : String := held) (more : List GoogleSql.Tree.Expr := []) : RawStmt :=
  let d := cols k 1 target
  let s := cols k 3 temp
  let asked : GoogleSql.Tree.Expr := .call (builtin "$in_array" [k.value, list k] bool) bool [k.cut (.col ⟨2, target, "at", k.type⟩ false), var (list k) name]
  .merge (hd d, target, [0, 1], "DBT_INTERNAL_DEST", (), ()) ["READ", "READ_WRITE"] (.project (hd s) [] (scan k 3)) (.lit bool (.bool false) false 0)
    [("NOT_MATCHED_BY_SOURCE", some (if more.isEmpty then asked else .call (builtin "$and" (List.replicate (more.length + 1) bool) bool) bool (asked :: more)), "DELETE", [], none, []),
     ("NOT_MATCHED_BY_TARGET", none, "INSERT", d, some (s.map fun c => .inr (.col c false)), [])]

/-! ## Reading them -/

def item (k : ItemKind) (sql : String) : Script.Item := ⟨k, sql, sql, [], none, none, none, false, none⟩

/-- 意味: ジョブの始まりに在るテーブル。 -/
def start (k : Kind) : Scope :=
  let t (n : String) (made : Bool) : ScopeTable := { name := n, cols := [("id", int), ("at", k.type)], limits := [{}, {}], made }
  { target, tables := [t target false, t temp true] }

/-- 意味: 答えを、読み手で順に読んだもの。読めなければ「なし」。 -/
def readAll : List (Script.Item × Msg) → Scope → Option (List Command)
  | [], _ => some []
  | (i, m) :: r, s => match i.effect env.withVariables s m with
    | .ok (cs, s) => (readAll r s).map (cs ++ ·)
    | .error _ => none

/-- 意味: 分割 `k` を置き換えるジョブを読んだ文の並び。`first` があれば、`copy_partitions` のときのもの。 -/
def commands (k : Kind) (first : Option Lit) : Option (List Command) :=
  readAll ([(item (.declare [held] false) "SELECT CAST(NULL AS ARRAY)", answer (list k) (declared k))] ++
    (first.map fun f => (item (.statement false) "ASSERT", answer (list k) (asserted k f))).toList ++
    [(item (.fields [held]) "SELECT", answer (list k) (collected k)), (item (.statement false) "MERGE", answer (list k) (merged k)),
     (item (.statement true) "DROP", (rawRule env.withVariables).write (.drop "TABLE" (some true) ["p", "d", "t__dbt_tmp"] none))]) (start k)

/-- 意味: 中間テーブルを作る文。 -/
def made (k : Kind) : Command :=
  let c := cols k 1 "src"
  .create temp .replace false ⟨[("id", ⟨1, "src", "id", int⟩), ("at", ⟨2, "src", "at", k.type⟩)], .table (hd c) "src" "" [0, 1], false⟩

/-- 意味: 分割の置き換えの検査（`swapOf`）が、文を認めること。 -/
def swaps (k : Kind) (first : Option Lit) : Bool := (commands k first).any fun cs => (swapOf target ["id", "at"] ⟨k.spec.field, slicingOf k.spec, false, false⟩ (made k :: cs)).isSome

/-- 意味: `copy_partitions` の文の検査（`copyForm?`）が、文を認めること。 -/
def copies (k : Kind) (first : Lit) : Bool := (commands k (some first)).any fun cs => (copyForm? env target temp cs).isSome

#guard kinds.all fun k => swaps k none

/-! ## The list of partitions a dbt model names -/

/-- 意味: 分割の一覧を書いた `insert_overwrite` の文。`list` は、一覧の式。 -/
def listed (k : Kind) (list : List String) : List (List String) :=
  ({ method := .overwriteStatic k.spec list, partition := some k.spec } : Adapter.DbtUpdate).jobs
    { table := "`p`.`d`.`t`", temp := "`p`.`d`.`t__dbt_tmp`", columns := ["id", "at"] } "select 1"

#guard listed (timed "date" "month") ["date '2024-01-01'", "current_date()"] = [["merge into `p`.`d`.`t` as DBT_INTERNAL_DEST\nusing (\nselect 1\n) as DBT_INTERNAL_SOURCE\non FALSE\nwhen not matched by source\n and \
  date_trunc(dbt_internal_dest.at, month) in (\ndate '2024-01-01', current_date()\n)\n then delete\nwhen not matched then insert\n  (`id`, `at`)\nvalues\n  (`id`, `at`)"]]

/-- 意味: その MERGE への答えを読んだもの。`asked` は、分割の値の式から、消す条件を作る。 -/
def namedBy (k : Kind) (asked : GoogleSql.Tree.Expr → GoogleSql.Tree.Expr) : Option (List Command) :=
  let d := cols k 1 target
  let s := cols k 3 temp
  let m : RawStmt := .merge (hd d, target, [0, 1], "DBT_INTERNAL_DEST", (), ()) ["READ", "READ_WRITE"] (.project (hd s) [] (scan k 3)) (.lit bool (.bool false) false 0)
    [("NOT_MATCHED_BY_SOURCE", some (asked (k.cut (.col ⟨2, target, "at", k.type⟩ false))), "DELETE", [], none, []), ("NOT_MATCHED_BY_TARGET", none, "INSERT", d, some (s.map fun c => .inr (.col c false)), [])]
  readAll [(item (.statement false) "MERGE", (rawRule env.withVariables).write m)] (start k)

/-- 意味: 一覧の検査（`namesRight`）が文を認め、一覧の式を `n` 個読むこと（`n` が「なし」なら、読まないこと）。 -/
def names (k : Kind) (n : Option Nat) (asked : GoogleSql.Tree.Expr → GoogleSql.Tree.Expr) : Bool :=
  (namedBy k asked).any fun cs => namesRight target ["id", "at"] ⟨k.spec.field, slicingOf k.spec, false, true⟩ cs &&
    cs.any fun | .dml _ (.merge _ _ (⟨.target, c, none⟩ :: _)) => decide (c.inList?.map (·.length) = n) | _ => false

-- a list of values, and a list whose type makes the partition be compared in another type
#guard kinds.all fun k => names k (some 2) fun p => .call (builtin "$in" [k.value, k.value, k.value] bool) bool [p, .lit k.value .null false 0, .lit k.value .null false 0]
#guard names (timed "date" "day") none fun p => .call (builtin "$in" [.simple "DATETIME", .simple "DATETIME"] bool) bool [.cast (.simple "DATETIME") p false, .lit (.simple "DATETIME") .null false 0]

/-! ## Checks of `copy_partitions` -/

#guard times.all fun k => swaps k (some .null) && copies k .null

/-! ## The replacement of partitions by Dataform

The array of the partitions is `ARRAY(SELECT DISTINCT … WHERE … IS NOT NULL)`, and the expression is the one the project wrote, in every form `partitionForms` lists. -/

/-- 意味: `partitionBy` に書ける分割の式のすべてと、その式の木。列は `at`。 -/
def byText : List (String × Kind) := partitionForms.rule.flatMap fun f => f.types.flatMap fun t =>
  let T : Ty := .simple t
  let spec : Adapter.PartitionSpec := { field := "at", dataType := t }
  let fn (n : String) := String.ofList (n.toList.map Char.toLower)
  match f.fn, f.arg with
  | none, _ => [("at", ⟨spec, T, id, T⟩)]
  | some n, .alone => [(n ++ "(at)", ⟨spec, T, fun e => .call (builtin (fn n) [T] (.simple "DATE")) (.simple "DATE") [e], .simple "DATE"⟩)]
  | some n, .unit us => us.map fun u =>
    (n ++ "(at, " ++ u.name ++ ")", ⟨spec, T, fun e => .call (builtin (fn n) [T, unitTy] T) T [e, .lit unitTy (.enum (unitPart u).num) false 0], T⟩)
  | some n, .range => [("0, 1000, 10", [0, 1000, 10]), ("-10, 1000", [-10, 1000])].map fun (x, is) =>
    (n ++ "(at, GENERATE_ARRAY(" ++ x ++ "))", ⟨spec, T, fun e => .call (builtin (fn n) [T, .array T] T) T
      [e, .call (builtin "generate_array" (is.map fun _ => T) (.array T)) (.array T) (is.map fun i => .lit T (.int i) false 0)], T⟩)

def heldByDataform : String := "dataform_partitions_for_replacement"

/-- 意味: `declare … default (array(select distinct … from … where … is not null))`。列だけの式では、計算する列は無い。 -/
def distinct (k : Kind) (name : String) : RawStmt :=
  let at' : Col := ⟨2, temp, "at", k.type⟩
  let y : Col := ⟨3, "$distinct", "$col1", k.value⟩
  let c : Col := ⟨4, "$distinct", "$col1", k.value⟩
  let out : Col := ⟨5, "$query", "$col1", list k⟩
  let e := k.cut (.col at' false)
  let rows : GoogleSql.Tree.Scan := .filter (hd (cols k 1 temp)) (scan k 1) (.call (builtin "$not" [bool] bool) bool [.call (builtin "$is_null" [k.value] bool) bool [e]])
  let own := if name == "at" then GoogleSql.Tree.Scan.aggregate (hd [c]) rows [(c, e)] []
    else .aggregate (hd [c]) (.project (hd (cols k 1 temp ++ [y])) [(y, e)] rows) [(c, .col y false)] []
  .query ⟨[("$col1", out)], .project (hd [out]) [(out, .subquery (list k) "ARRAY" [] none own)] (.singleRow (hd [])), false⟩

/-- 意味: Dataform が分割を置き換えるスクリプトを読んだ文の並び。 -/
def commandsOfDataform (x : String × Kind) (more : List GoogleSql.Tree.Expr) : Option (List Command) :=
  readAll [(item (.declare [heldByDataform] true) "SELECT", answer (list x.2) (distinct x.2 x.1) heldByDataform),
    (item (.statement false) "MERGE", answer (list x.2) (merged x.2 heldByDataform more) heldByDataform)] (start x.2)

/-- 意味: 分割の式 `by_` を書いた Dataform のテーブルの更新。 -/
def replaced (by_ : String) (more : Option String) : Adapter.DataformUpdate := { method := .overwrite by_, partitionFilter := more }

/-- 意味: Dataform の置き換えの検査が、文を認めること。`more` は、消す行を絞る条件と、その木。 -/
def swapsOfDataform (x : String × Kind) (more : Option (String × GoogleSql.Tree.Expr)) : Bool :=
  (commandsOfDataform x (more.map (·.2)).toList).any fun cs =>
    (replacingOf (.dataform (replaced x.1 (more.map (·.1))))).any fun p => p.narrowed == more.isSome && (swapOf target ["id", "at"] p (made x.2 :: cs)).isSome

#guard ((replaced "DATE(at)" none).statements { table := "`p`.`d`.`t`", temp := "`p`.`d`.`t__dbt_tmp`", columns := ["id", "at"] } "select 1") =
  ["CREATE OR REPLACE TEMP TABLE `p`.`d`.`t__dbt_tmp` AS (\n  select 1\n)",
   "BEGIN\n  DECLARE dataform_partitions_for_replacement DEFAULT (\n    ARRAY(\n      SELECT DISTINCT DATE(at)\n      FROM `p`.`d`.`t__dbt_tmp`\n      WHERE DATE(at) IS NOT NULL\n    )\n  );\n\n" ++
     "  MERGE `p`.`d`.`t` DATAFORM_DEST\n  USING `p`.`d`.`t__dbt_tmp` DATAFORM_SOURCE\n  ON FALSE\n  WHEN NOT MATCHED BY SOURCE AND DATE(at) IN UNNEST(dataform_partitions_for_replacement)\n  THEN\n    DELETE\n" ++
     "  WHEN NOT MATCHED BY TARGET THEN\n    INSERT (`id`,`at`) VALUES (`id`,`at`);\nEND",
   "DROP TABLE IF EXISTS `p`.`d`.`t__dbt_tmp`"]
#guard !byText.isEmpty && byText.all fun x => swapsOfDataform x none && swapsOfDataform x (some ("at IS NOT NULL", .call (builtin "$not" [bool] bool) bool [.call (builtin "$is_null" [x.2.type] bool) bool [.col ⟨2, target, "at", x.2.type⟩ false]]))

/-! ## The time span of a batch -/

def str : Ty := .simple "STRING"
def flt : Ty := .simple "DOUBLE"
def ts : Ty := .simple "TIMESTAMP"
def number (n : Int) : GoogleSql.Tree.Expr := .lit int (.int n) false 0
def text (s : String) : GoogleSql.Tree.Expr := .lit str (.string s) false 0
def unit (p : GoogleSql.Core.TimePart) : GoogleSql.Tree.Expr := .lit unitTy (.enum p.num) false 0

/-- 意味: 変数 `n` を読む式。 -/
def reads (n : String) (t : Ty) : GoogleSql.Tree.Expr := .call ⟨variablePrefix ++ n, ⟨[], ⟨"ARG_KIND_EXPR_FIXED", some t, 1, none⟩, 0, none⟩, false⟩ t []

def hourOf : GoogleSql.Tree.Expr :=
  .call (builtin "ifnull" [int, int] int) int [.cast int (.call (builtin "concat" [str, str] str) str [text "0x",
    .call (builtin "substr" [str, int, int] str) str [.call (builtin "generate_uuid" [] str) str [], number 1, number 7]]) true, number 0]

def startOf (p : GoogleSql.Core.TimePart) : GoogleSql.Tree.Expr :=
  let h := reads Adapter.batchHour int
  .call (builtin "timestamp_trunc" [ts, unitTy, str] ts) ts [.call (builtin "timestamp_seconds" [int] ts) ts
    [.call (builtin "$subtract" [int, int] int) int [.call (builtin "$multiply" [int, int] int) int
      [.call (builtin "if" [bool, int, int] int) int
        [.call (builtin "$and" [bool, bool] bool) bool [.call (builtin "$greater_or_equal" [int, int] bool) bool [h, number 0], .call (builtin "$less" [int, int] bool) bool [h, number 87640656]],
          h, number 0], number 3600], number 62135596800]], unit p, text "UTC"]

def nextOf (p : GoogleSql.Core.TimePart) : GoogleSql.Tree.Expr :=
  let b := reads Adapter.batchStart ts
  let add (n : Int) (q : GoogleSql.Core.TimePart) : GoogleSql.Tree.Expr := .call (builtin "timestamp_add" [ts, int, unitTy] ts) ts [b, number n, unit q]
  let cut (e : GoogleSql.Tree.Expr) : GoogleSql.Tree.Expr := .call (builtin "timestamp_trunc" [ts, unitTy, str] ts) ts [e, unit p, text "UTC"]
  match p with
  | .month => cut (add 31 .day)
  | .year => cut (add 366 .day)
  | p => add 1 p

def endOf (p : GoogleSql.Core.TimePart) : GoogleSql.Tree.Expr :=
  .call (builtin "if" [bool, ts, ts] ts) ts [.call (builtin "$less" [flt, flt] bool) bool [.call (builtin "rand" [] flt) flt [], .lit flt (.double 4602678819172646912) false 0],
    reads Adapter.batchStart ts, nextOf p]

/-- 意味: 式の答えの中の、変数を読む呼び出しを、定数の節に替えたもの。 -/
def withVars (vs : List (String × Ty)) (m : Msg) : Msg :=
  let c (n : String) (t : Ty) := exprMsg "resolved_constant_node" (.mk "googlesql.ResolvedConstantProto"
    [("parent", [.msg (typedMsg (ty.write t))]), ("constant", [.msg (.mk "googlesql.ConstantRefProto" [("name", [.str n])])])])
  let name? : Msg → Option String
    | .mk _ [("resolved_function_call_base_node", [.msg (.mk _ [(_, [.msg c])])])] =>
      (match ((oneMsg c "parent").bind (oneMsg · "function")).bind (·.get? "name") with
        | some [.str n] => if variablePrefix.toList.isPrefixOf n.toList then some (String.ofList (n.toList.drop variablePrefix.length)) else none
        | _ => none)
    | _ => none
  (swap (fun _ => false) (fun _ y => (name? y).bind fun n => (vs.lookup n).map (c n)) m 0).1

/-- 意味: `declare n t default (e)` のために解析する `SELECT CAST((e) AS t), (e)` の答え。 -/
def drawn (n : String) (t : Ty) (e : GoogleSql.Tree.Expr) : Script.Item × Msg :=
  let a : Col := ⟨1, "$query", "$col1", t⟩
  let b : Col := ⟨2, "$query", "$col2", t⟩
  (item (.declare [n] true) "SELECT", withVars [(Adapter.batchHour, int), (Adapter.batchStart, ts)]
    ((rawRule env.withVariables).write (.query ⟨[("$col1", a), ("$col2", b)], .project (hd [a, b]) [(a, e), (b, e)] (.singleRow (hd [])), false⟩)))

/-- 意味: 変数のテーブルの列。 -/
def held? (n : String) : Option Layout :=
  [(Adapter.batchHour, .int64), (Adapter.batchStart, .timestamp)].findSome? fun (v, t) =>
    if GoogleSql.Core.Batch.holds v n then some ⟨[variableKey v], [t], [some 0]⟩ else none

/-- 意味: 期間を引く宣言を読んで変換した計画の並び。 -/
def drawnPlans (p : GoogleSql.Core.TimePart) : Option GoogleSql.Core.Segment := do
  let cs ← readAll [drawn Adapter.batchHour int hourOf, drawn Adapter.batchStart ts (startOf p), drawn Adapter.batchEnd ts (endOf p)] { target, tables := [] }
  cs.mapM fun
    | .set [v] q => match q.conv { tables := held? } with
      | .ok (cols, r) => some (v, ⟨r, cols.map (·.2), none⟩)
      | .error _ => none
    | _ => none

#guard ["hour", "day", "month", "year"].map Adapter.windowDeclarations =
  let hour := "declare flowtract_batch_hour int64 default (ifnull(safe_cast(concat('0x', substr(generate_uuid(), 1, 7)) as int64), 0))"
  let start (p : String) := "declare flowtract_batch_start timestamp default (timestamp_trunc(timestamp_seconds(if(flowtract_batch_hour >= 0 and flowtract_batch_hour < 87640656, " ++
    "flowtract_batch_hour, 0) * 3600 - 62135596800), " ++ p ++ ", 'UTC'))"
  let stop (e : String) := "declare flowtract_batch_end timestamp default (if(rand() < 0.5, flowtract_batch_start, " ++ e ++ "))"
  [[hour, start "hour", stop "timestamp_add(flowtract_batch_start, interval 1 hour)"], [hour, start "day", stop "timestamp_add(flowtract_batch_start, interval 1 day)"],
   [hour, start "month", stop "timestamp_trunc(timestamp_add(flowtract_batch_start, interval 31 day), month, 'UTC')"],
   [hour, start "year", stop "timestamp_trunc(timestamp_add(flowtract_batch_start, interval 366 day), year, 'UTC')"]]
#guard GoogleSql.Core.Batch.sizes.all fun p => (drawnPlans p).any (GoogleSql.Core.Batch.draws Adapter.batchStart Adapter.batchEnd p)

/-! ## The rows handed to a program -/

def orders : Schema.Table := ⟨"p.d.orders", [{ name := "id", type := .int64 }, { name := "note", type := .string }], .never⟩
def users : Schema.Table := ⟨"p.d.users", [{ name := "id", type := .int64 }], .never⟩

/-- 意味: `p.d.py` を作るプログラムの契約。入力は、依存先の名前と、挙げた列。 -/
def program (inputs : List (String × GoogleSql.Core.SqlType)) : ContractDecl :=
  { index := 0, callee := nodeCallee "p.d.py", form := .table (.string :: inputs.map (·.2)) [("n", .int64)], inputs := "source" :: inputs.map (·.1), consts := [], rows := {}, same := none, digest := "" }

def node (deps : List String) : Adapter.RawNode :=
  { name := "p.d.py", aliases := [], kind := .table, compiledSql := none, declaredDeps := deps, external := some "def model(dbt, session): ...", runs := .always [[.main]] }

/-- 意味: 契約から書いた問い合わせの、解析器の答え。`input` は、渡す表の走査と列。渡す列は、契約の入力の列の名前を持つ。 -/
def called (c : ContractDecl) (input : GoogleSql.Tree.Scan × List Col) : Option RawStmt :=
  match externs [c] with
  | [e] =>
    let out : Col := ⟨100, e.name, "n", int⟩
    let column (n : String) (t : Ty) : Proto.Val := .msg (.mk "googlesql.TVFRelationColumnProto" [("name", [.str n]), ("type", [.msg (ty.write t)])])
    let resolved : Kept := ⟨.mk "googlesql.TVFArgumentProto" [("relation_argument", [.msg (.mk "googlesql.TVFRelationProto" [("column", (c.inputs.zip input.2).map fun x => column x.1 x.2.type)])])]⟩
    some (.query ⟨[("n", out)], .tvf (hd [out]) e.name "" [resolved] [("n", int)] [.relation input.1 input.2] [0] ⟨[], ⟨"ARG_TYPE_RELATION", none, 1, none⟩, e.context.getD 0, none⟩, false⟩)
  | _ => none

/-- 意味: 依存先 `t` の行を、入力の列にそろえた部分。`cells` は、列の式。 -/
def part (i : Nat) (t : Schema.Table) (names : List (String × Ty)) (cells : List Col → List GoogleSql.Tree.Expr) (at' : List Nat) : GoogleSql.Tree.Scan × List Col :=
  let own : List Col := at'.zipIdx.map fun (k, j) => ⟨i + j, t.table, ((t.columns[k]?).map (·.name)).getD "", ((t.columns[k]?).map fun c => if c.type = .int64 then int else str).getD int⟩
  let made : List Col := names.zipIdx.map fun ((n, u), j) => ⟨i + 10 + j, "$query", n, u⟩
  -- The analyzer computes no column anew that is one already.
  let es := made.zip (cells own)
  let shown := es.map fun (c, e) => match e with | .col d false => d | _ => c
  (.project (hd shown) (es.filter fun x => !(x.2 matches .col _ false)) (.table (hd own) t.table "" at'), shown)

def null (t : Ty) : GoogleSql.Tree.Expr := .lit t .null true 0

/-- 意味: 2 つの依存先を合わせた表。 -/
def bothParts : GoogleSql.Tree.Scan × List Col :=
  let ns := [("source", str), ("orders__id", int), ("users__id", int)]
  let a := part 1 orders ns (fun own => [text "p.d.orders", .col own[0]! false, null int]) [0]
  let b := part 30 users ns (fun own => [text "p.d.users", null int, .col own[0]! false]) [0]
  let all : List Col := ns.zipIdx.map fun ((n, t), j) => ⟨60 + j, "$union_all", n, t⟩
  (.setOp (hd all) "UNION_ALL" [a, b], all)

/-- 意味: 依存先が無いときの、行の無い表。 -/
def noPart : GoogleSql.Tree.Scan × List Col :=
  let c : Col := ⟨1, "$query", "source", str⟩
  (.limit (hd [c]) (.project (hd [c]) [(c, text "")] (.singleRow (hd []))) (number 0) none, [c])

/-- 意味: 検査が、契約から書いた問い合わせを認めること。 -/
def hand (c : ContractDecl) (tables : List Schema.Table) (input : GoogleSql.Tree.Scan × List Col) : Bool :=
  let D := treeDecls tables [c]
  match called c input with
  | some (.query q) =>
    let m := (answerRule D.env).write q
    match completed D.env (unplaced m) ((answerRule D.env).parse (unplaced m)) with
    | .ok s => (s.conv D).toOption.isSome && handsOver [c] (node (tables.map (·.table))) tables id false s s
    | .error _ => false
  | _ => false

def two := program [("orders__id", .int64), ("users__id", .int64)]
def one := program [("orders__id", .int64)]

#guard (standIn two ["p.d.orders", "p.d.users"] "p.d.py").toOption =
  some ("select * from `node:p.d.py`((select 'p.d.orders' as `source`, `id` as `orders__id`, cast(null as INT64) as `users__id` from `p.d.orders` union all " ++
    "select 'p.d.users' as `source`, cast(null as INT64) as `orders__id`, `id` as `users__id` from `p.d.users`))")
#guard (standIn one ["p.d.orders"] "p.d.py").toOption = some "select * from `node:p.d.py`((select 'p.d.orders' as `source`, `id` as `orders__id` from `p.d.orders`))"
#guard (standIn (program []) [] "p.d.py").toOption = some "select * from `node:p.d.py`((select '' as `source` limit 0))"
#guard (standIn (program [("日別-注文 1__id", .int64)]) ["p.d.日別-注文 1"] "p.d.py 2-x").toOption =
  some "select * from `node:p.d.py 2-x`((select 'p.d.日別-注文 1' as `source`, `id` as `日別-注文 1__id` from `p.d.日別-注文 1`))"
#guard hand two [orders, users] bothParts
#guard hand one [orders] (part 1 orders [("source", str), ("orders__id", int)] (fun own => [text "p.d.orders", .col own[0]! false]) [0])
#guard hand (program []) [] noPart

/-! ## The statements for a condition

`ASSERT … IS TRUE` before a branch that fails, `ASSERT FALSE` for RAISE, two variables for the two branches of a condition (`Cut.item`), and the row of a round of FOR. The reader refuses a
script whose statements of these kinds do not have the shape of their use (`Script.Item.aimed`, `Script.Item.follows`). -/

/-- 意味: `SELECT e` の答え。 -/
def selected (t : Ty) (e : GoogleSql.Tree.Expr) : RawStmt :=
  let c : Col := ⟨1, "$query", "$col1", t⟩
  .query ⟨[("$col1", c)], .project (hd [c]) [(c, e)] (.singleRow (hd [])), false⟩

/-- 意味: 役目 `a` のために書いた、種類 `k` の文 `r` を、変数 `yes` がある所で読むと、役目のとおりの形であること。 -/
def aims (a : Aim) (k : ItemKind) (r : RawStmt) : Bool :=
  let it : Script.Item := { item k "SELECT" with aim := some a }
  let s : Scope := { target, tables := [], vars := [⟨"yes", bool, "@0:yes"⟩] }
  match it.original env.withVariables s (withVars [("yes", bool)] ((rawRule env.withVariables).write r)) with
  | .ok (os, _) => it.aimed s os
  | .error _ => false

/-- 意味: `(1 < 2) IS TRUE`。 -/
def isTrue : GoogleSql.Tree.Expr := .call (builtin "$is_true" [bool] bool) bool [.call (builtin "$less" [int, int] bool) bool [number 1, number 2]]
def negated (e : GoogleSql.Tree.Expr) : GoogleSql.Tree.Expr := .call (builtin "$not" [bool] bool) bool [e]

#guard aims (.ask true) (.statement false) (.assert isTrue none)
#guard aims (.ask false) (.statement false) (.assert (negated isTrue) none)
#guard aims .raise (.statement false) (.assert (.lit bool (.bool false) false 0) none)
#guard aims .flag (.declare ["no"] true) (selected bool isTrue)
#guard aims (.otherwise "yes") (.declare ["no"] true) (selected bool (negated (reads "yes" bool)))

/-- 意味: FOR の行を変数に入れる文を読んだもの。 -/
def round? : Option RoundRow :=
  let t : Ty := .struct [("n", int), ("name", str)]
  match (item (.declare ["row"] true) "SELECT").original env.withVariables { target, tables := [] } ((rawRule env.withVariables).write (selected t (.makeStruct t [number 1, text "a"]))) with
  | .ok ([o], _) => o.round
  | _ => none

#guard round?.any fun r => r.map (·.1) == ["n", "name"]

end Flowtract.Translate.OwnForms

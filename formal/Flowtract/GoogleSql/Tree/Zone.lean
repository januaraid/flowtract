import Flowtract.GoogleSql.Tree.Named
import Flowtract.Ask
import Flowtract.GoogleSql.Tree.Table

/-!
# Flowtract.GoogleSql.Tree.Zone — does a statement depend on the default time zone?

A project or an organization can set a default time zone (documentation: "Data definition language", option `default_time_zone`).
Functions, casts and constants that name no time zone then use it; without such a setting every script starts with UTC (documentation:
"System variables", `@@time_zone`). The formal model and the constants the analyzer computes use UTC there.
That nothing outside sets another default is an outside premise (`zonePremise`). A zone that the SQL names is no premise, and neither is one that the
script sets itself with `SET @@time_zone` (`Script.Zoned`). The premise is shown when the analyzer's answer for a statement has

* a function call with a TIMESTAMP among its arguments or as its result, or one of `CURRENT_DATE`, `CURRENT_DATETIME` and
  `CURRENT_TIME`, unless the call names a zone or the function is known not to use one (`zoneFree`);
* a cast with a TIMESTAMP in it, or one of a text with FORMAT that takes a missing year or month from the current date;
* a read of `@@time_zone`;
* a constant that may have been computed from a text without a zone (`textDepends`, and for constants inside `STRUCT(…)` `structDepends`).

Where these tests find nothing, a statement can still get a sentence, `stampPremise`: that the tests on constants and casts overlook nothing is not proved. Only where every TIMESTAMP of a statement is a constant whose text names its offset or zone, and nothing converts one, there is none (`writesStamp`); that the value of such a
text is the same whatever the default is, is proved (`zoneNamed_same`).

The test may answer "depends" where nothing does: a function for which `zoneGrounds` states no reason counts as dependent. That the reasons are right is a
matter of review, not of proof.

The expression of `PARTITION BY` in CREATE TABLE asks for no premise: partitions go by UTC whatever the default is, and `Script.Zoned` writes that zone in before anything is asked
(`partitionZone`, with the ground).

A DATETIME has no time zone. The page on the default configuration nevertheless names queries with a DATETIME written as text, and `PARSE_DATETIME`, as affected by the
option of a project or an organization, without saying how. `SET @@time_zone` was observed to change nothing there. So the option has a premise of its own
(`datetimePremise`), for every statement with a DATETIME in it, and a `SET` needs nothing.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: `zonePremise` が、外部で確認するよう求めること。 -/
def zoneAsks : List Ask :=
  [
    { en := "Neither the project the statements run in nor its organization has the option default_time_zone with another zone than UTC."
      ja := "文を実行するプロジェクトにも、その組織にも、オプション default_time_zone で UTC のほかのタイムゾーンが設定されていない。" },
    { en := "The tool that sends the statements sets no other default time zone for the job or the session."
      ja := "文を送るツールは、ジョブやセッションに、別の既定のタイムゾーンを設定していない。"
      more := "The SQL uses a TIMESTAMP or the current date or time without naming a time zone, and no SET @@time_zone stands before it in the same script; BigQuery then uses the default, which is UTC unless it is set outside the SQL."
      moreJa := "SQL には、タイムゾーンを書かずに TIMESTAMP か今の日付や時刻を使うところがあり、同じスクリプトのその前に SET @@time_zone は無い。BigQuery はそこで既定を使い、SQL の外で設定しなければ、既定は UTC である。形式モデルも、解析のときに計算された定数も、UTC を使っている。" } ]

/-- 意味: 既定のタイムゾーンについて、外部で確認する前提の文。 -/
def zonePremise : String := Ask.full zoneAsks

/-- 意味: `stampPremise` が、外部で確認するよう求めること。 -/
def stampAsks : List Ask :=
  [
    { en := "Neither the project the statements run in nor its organization has the option default_time_zone with another zone than UTC."
      ja := "文を実行するプロジェクトにも、その組織にも、オプション default_time_zone で UTC のほかのタイムゾーンが設定されていない。" },
    { en := "The tool that sends the statements sets no other default time zone for the job or the session."
      ja := "文を送るツールは、ジョブやセッションに、別の既定のタイムゾーンを設定していない。"
      more := "This matters only if some TIMESTAMP in the SQL is written, or converted, without its time zone. Flowtract found no place where the time zone is missing, except possibly in the body of a function; that it overlooks none is not proved."
      moreJa := "これが結果に関わるのは、SQL に、タイムゾーンを書かずに TIMESTAMP を書くか変換するところがあるときだけである。Flowtract は、関数の本体の中を除いて、タイムゾーンの欠けたところを見つけなかったが、見落としが無いことは証明していない。" } ]

/-- The tests that say of a constant or a cast that its zone is written (`literalDepends`, `castDepends`, `structDepends`) are not proved against the meaning of the statement. So where a statement has such a place at all and they find nothing, the setting is still named, with this sentence.

意味: TIMESTAMP を定数で書くか変換する文で、タイムゾーンの書かれていないところが見つからないときに、既定のタイムゾーンについて、外部で確認する前提の文。 -/
def stampPremise : String := Ask.full stampAsks

/-- The stronger and the weaker sentence. What reacts to a statement whose value may depend on the default time zone reacts to both.

意味: 既定のタイムゾーンが UTC であることを、外部で確認する前提の文。 -/
def zonePremises : List String := [zonePremise, stampPremise]

/-- 意味: `datetimePremise` が、外部で確認するよう求めること。 -/
def datetimeAsks : List Ask :=
  [
    { en := "Neither the project the statements run in nor its organization has the option default_time_zone with another zone than UTC."
      ja := "文を実行するプロジェクトにも、その組織にも、オプション default_time_zone で UTC のほかのタイムゾーンが設定されていない。"
      more := "This matters only if the SQL writes a DATETIME as text: a DATETIME literal, a text converted to a DATETIME, or PARSE_DATETIME. The formal model reads it as it is written; the documentation of BigQuery on the default configuration names such queries as affected by this option, without saying how. The sentence stands for every SQL with a DATETIME in it."
      moreJa := "これが結果に関わるのは、SQL が DATETIME を文字列で書いているとき（DATETIME の定数、文字列から DATETIME への変換、PARSE_DATETIME のどれか）だけである。形式モデルは、書かれたとおりに読む。既定の構成についての BigQuery の文書は、こうした問い合わせがこのオプションの影響を受けると述べるが、どう変わるかは述べていない。この文は、DATETIME のあるどの SQL にも付ける。" } ]

/-- 意味: 文字列で書いた DATETIME について、外部で確認する前提の文。 -/
def datetimePremise : String := Ask.full datetimeAsks

/-- The premises that concern the whole environment. They are shown once and not per node.

意味: ノードごとではなく、実行環境の全体について 1 回だけ述べる前提の文。 -/
def environmentPremises : List String := [zonePremise, stampPremise, datetimePremise]

mutual
/-- 意味: 答えの中の、どの深さにあるものも含めた、すべての型の変換。 -/
def castsOf : Msg → List Msg
  | .mk t fs => (if t = "googlesql.ResolvedCastProto" then [.mk t fs] else []) ++ castsOfF fs
def castsOfF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => castsOfV vs ++ castsOfF rest
def castsOfV : List Val → List Msg
  | [] => []
  | .msg m :: vs => castsOf m ++ castsOfV vs
  | _ :: vs => castsOfV vs
end

/-- 意味: 答えの一部の、どこかの型に TIMESTAMP があること。 -/
def hasTimestamp (m : Msg) : Bool := (enumsIn m).any (· ∈ ["TYPE_TIMESTAMP", "TYPE_TIMESTAMP_PICOS"])

/-- The type of an expression, as the answer writes it. -/
def typeOf : Nat → Msg → Option Msg
  | 0, _ => none
  | fuel + 1, m =>
    if m.type = "googlesql.ResolvedExprProto" then oneMsg m "type"
    else match oneMsg m "parent", m with
      | some p, _ => typeOf fuel p
      | none, .mk _ [(_, [.msg x])] => typeOf fuel x
      | none, _ => none

/-- 意味: 型の変換の、変換の前か後の型に TIMESTAMP があること。TIMESTAMP から TIMESTAMP への変換は数えない。型が読めなければ、中のどこかに TIMESTAMP があること。 -/
def castStamped (c : Msg) : Bool :=
  match (oneMsg c "parent").bind (oneMsg · "type"), (oneMsg c "expr").bind (typeOf 8) with
  | some t, some u => (hasTimestamp t || hasTimestamp u) && !(enumsIn t == ["TYPE_TIMESTAMP"] && enumsIn u == ["TYPE_TIMESTAMP"])
  | _, _ => hasTimestamp c

/-- **Why the default time zone does not enter a function of TIMESTAMP values.** A function without a reason here counts as dependent.

意味: TIMESTAMP を扱う関数の結果が、既定のタイムゾーンによらない理由。

* `sameMoment` — 時点を比べるか、並べるか、数えるか、そのまま渡すだけである
* `fromEpoch` — 1970-01-01 00:00:00 UTC からの長さと時点とを直すだけか、今の時点を返す
* `fixedLength` — 決まった長さを足し引きする。TIMESTAMP の関数の DAY は、いつも 24 時間である
* `writtenInUtc` — いつも UTC で書く（公式文書「JSON encodings」。`FORMAT` は公式の実装 public/types/simple_type.cc）
* `fails` — 値を返さない
* `given n` — 省くと既定のタイムゾーンによる引数があり、引数が `n` 個以上なら、それが書かれている -/
inductive ZoneGround where
  | sameMoment
  | fromEpoch
  | fixedLength
  | writtenInUtc
  | fails
  | given (n : Nat)
  deriving DecidableEq, Repr

/-- 意味: 理由が、引数が `k` 個の呼び出しに当てはまること。 -/
def ZoneGround.holds (k : Nat) : ZoneGround → Bool
  | .given n => decide (n ≤ k)
  | _ => true

/-- `TIMESTAMP_BUCKET` counts from 1950-01-01 00:00:00 in the default time zone if no origin is given. The documentation gives this default ("If this argument isn't set, `1950-01-01 00:00:00` is used by default")
and names no time zone for it; that it is the default time zone was observed and is so in `reference_impl/function.cc`.

意味: 起点を省くと、既定のタイムゾーンでの 1950-01-01 の始まりから区切る関数。 -/
def bucketName : String := "GoogleSQL:timestamp_bucket"

/-- 意味: TIMESTAMP を扱うが、既定のタイムゾーンによらない関数と、その理由と、根拠。 -/
def zoneGrounds : List (Grounded (ZoneGround × List String)) :=
  let named (ns : List String) := ns.map ("GoogleSQL:" ++ ·)
  [{ rule := (.sameMoment, named ["$equal", "$not_equal", "$less", "$less_or_equal", "$greater", "$greater_or_equal", "$between", "$in", "$in_array", "$is_null",
      "$is_distinct_from", "$is_not_distinct_from", "$case_no_value", "$case_with_value", "$make_array", "if", "ifnull", "nullif", "coalesce",
      "count", "min", "max", "any_value", "max_by", "min_by", "array_agg", "least", "greatest", "lag", "lead", "first_value", "last_value", "nth_value",
      "array_concat_agg", "array_first", "array_last", "array_slice", "approx_count_distinct", "approx_quantiles", "approx_top_count", "percentile_disc",
      "range_bucket", "array_length", "array_concat", "array_reverse", "$array_at_offset", "$array_at_ordinal", "$safe_array_at_offset",
      "$safe_array_at_ordinal", "range", "range_contains", "range_overlaps", "range_intersect", "range_start", "range_end", "range_is_start_unbounded",
      "range_is_end_unbounded"]),
      grounds := [.states "data-types#timestamp_type (an absolute point in time, independent of any time zone)"] },
    { rule := (.fromEpoch, named ["unix_seconds", "unix_millis", "unix_micros", "timestamp_seconds", "timestamp_millis", "timestamp_micros", "current_timestamp"]),
      grounds := [.states "timestamp_functions#unix_seconds", .states "timestamp_functions#timestamp_seconds", .states "timestamp_functions#current_timestamp"] },
    { rule := (.fixedLength, named ["timestamp_add", "timestamp_sub", "timestamp_diff", "generate_timestamp_array", "generate_range_array"]),
      grounds := [.states "timestamp_functions#timestamp_add (no time zone; DAY is 24 hours)", .states "timestamp_functions#timestamp_diff"] },
    { rule := (.writtenInUtc, named ["to_json", "to_json_string", "json_object", "json_array", "format"]),
      grounds := [.states "json_functions#json_encodings", .source "public/types/simple_type.cc"] },
    { rule := (.fails, named ["error"]),
      grounds := [.states "debugging_functions#error"] },
    { rule := (.given 3, named ["timestamp_bucket"]),
      grounds := [.source "reference_impl/function.cc", .seen "TIMESTAMP_BUCKET without an origin depends on the default zone"] }]

/-- 意味: 関数 `n` の、引数が `k` 個の呼び出しに、既定のタイムゾーンによらない理由が述べてあること。 -/
def zoneFree (n : String) (k : Nat) : Bool := zoneGrounds.any fun g => g.rule.1.holds k && g.rule.2.contains n

/-- 意味: 今の日付や時刻を、タイムゾーンに従って返す関数。引数の型に TIMESTAMP は現れない。 -/
def zonedNow : List String := ["GoogleSQL:current_date", "GoogleSQL:current_datetime", "GoogleSQL:current_time"]

/-- What the reading writes for `CAST(text AS TIMESTAMP)` and `TIMESTAMP(text)` in a zone that the script set. A user cannot write this name.

意味: 文字列を TIMESTAMP として読む関数の、モデルでの名前。2 番目の引数は、文字列にタイムゾーンが書かれていないときのタイムゾーン。 -/
def zonedText : String := "GoogleSQL:$timestamp_in"

/-- The functions of which the last argument is a time zone if there are at least so many arguments; the part of a date counts as one.

意味: タイムゾーンを最後の引数に取れる関数と、タイムゾーンがあるときの引数の数。 -/
def zoneForms : List (String × Nat) :=
  [("GoogleSQL:current_date", 1), ("GoogleSQL:current_datetime", 1), ("GoogleSQL:current_time", 1), ("GoogleSQL:date", 2),
    ("GoogleSQL:datetime", 2), ("GoogleSQL:time", 2), ("GoogleSQL:timestamp", 2), ("GoogleSQL:string", 2),
    ("GoogleSQL:$extract_date", 2), ("GoogleSQL:$extract_time", 2), ("GoogleSQL:$extract_datetime", 2), ("GoogleSQL:$extract", 3),
    ("GoogleSQL:timestamp_trunc", 3), ("GoogleSQL:date_trunc", 3), ("GoogleSQL:datetime_trunc", 3), ("GoogleSQL:format_date", 3), ("GoogleSQL:format_datetime", 3), ("GoogleSQL:format_timestamp", 3),
    ("GoogleSQL:parse_timestamp", 3), (zonedText, 2)]

/-- An argument that a call leaves out stays in the signature of the answer, with the number of occurrences 0: `DATE(ts)` has a second
argument of type STRING there. It must not count, or the call would seem to name a zone.

意味: シグネチャの引数 `a` が、呼び出しに実際に書かれていること。 -/
def isGiven (a : Msg) : Bool :=
  match a.get? "num_occurrences" with
  | some [.int n] => decide (1 ≤ n)
  | _ => false

/-- 意味: 呼び出しに実際に書かれた引数の型の並び。省かれた引数は数えない。 -/
def argumentTypes (c : Msg) : List Msg :=
  (((oneMsg c "signature").bind (·.get? "argument")).getD []).filterMap fun
    | .msg a => if isGiven a then oneMsg a "type" else none
    | _ => none

/-- 意味: 関数 `n` の、引数の型が `ts` の呼び出しが、タイムゾーンを引数に持つこと。 -/
def namesZone (n : String) (ts : List Msg) : Bool :=
  match zoneForms.lookup n, ts.getLast? with
  | some k, some t => decide (k ≤ ts.length) && enumsIn t == ["TYPE_STRING"]
  | _, _ => false

/-- 意味: TIMESTAMP の値だけを取る `TIMESTAMP(…)` の呼び出し。値はそのままで、タイムゾーンによらない。 -/
def keepsStamp (n : String) (ts : List Msg) : Bool :=
  n == "GoogleSQL:timestamp" && ts.length == 1 && ts.all fun t => enumsIn t == ["TYPE_TIMESTAMP"]

/-- 意味: 呼び出しの結果が、既定のタイムゾーンによりうること。名前の読めない呼び出しは、TIMESTAMP があれば、よりうるものとする。 -/
def callDepends (c : Msg) : Bool :=
  let stamped := (oneMsg c "signature").any hasTimestamp
  match calledName c with
  | some (n, _) => (zonedNow.contains n || (stamped && !zoneFree n (argumentTypes c).length)) && !namesZone n (argumentTypes c) &&
      !keepsStamp n (argumentTypes c)
  | none => stamped

/-- 意味: 日付で始まる文字列が、日付の後ろで、UTC との差か UTC か、ほかのタイムゾーンを名指していること。日付は 10 文字以内なので、その後ろだけを見る。 -/
def endsInZone (body : List Char) : Bool :=
  body.head?.any Char.isDigit && ((body.drop 10).any (· ∈ ['+', '-', 'Z', 'z', 'U', 'u']) || (Core.namedText (String.ofList body)).any fun x => Core.isZone x.2)

/-- **A cast that no other type can hide in.** `CAST(TIMESTAMP '…+00' AS TIMESTAMP)` is what Flowtract itself asks for the value of a variable. With these words alone there are only
texts, TIMESTAMP values and arrays of them, so the default could enter only where a text is read, and every text is looked at by itself. Any other word (DATE, DATETIME, STRING, a
function) can stand for a value that has lost its zone.

意味: 字句 `ts` にある語が、`TIMESTAMP`、`ARRAY` と、型の変換を書く語だけであること。 -/
def stampWords (ts : List Token) : Bool := ts.all fun
  | .word w => ["TIMESTAMP", "ARRAY", "CAST", "SAFE_CAST", "AS"].contains w
  | _ => true

/-- **May a constant written as `t` depend on the default time zone?** `stamped`: a TIMESTAMP occurs in its type. If it does, every text in
quotes has to end in a zone, and a cast is written with no other type than TIMESTAMP (`stampWords`). If it does not, a TIMESTAMP may still have been on the way to the value.

意味: `t` と書かれた定数の値が、既定のタイムゾーンによりうること。 -/
def textDepends (stamped : Bool) (t : String) : Bool :=
  match tokens t.toList with
  | none => true
  | some ts =>
    if stamped then ts.any fun
      | .quoted b => !endsInZone b
      | .word w => (w == "CAST" || w == "SAFE_CAST") && !stampWords ts
      | .sign _ => false
    else ts.contains (.word "TIMESTAMP")

/-- 意味: 定数 `l` に、型が書かれていること。 -/
def explicitType (l : Msg) : Bool := decide (l.get? "has_explicit_type" = some [.bool true])

/-- 意味: 答えの中の定数 `l` の値が、既定のタイムゾーンによりうること。型の書かれた定数に場所が無ければ、どこに書かれたものか分からないので、文の全体を見る。 -/
def literalDepends (sql : String) (l : Msg) : Bool :=
  let stamped := ((oneMsg l "value").bind (oneMsg · "type")).any hasTimestamp
  match (placeOf l).bind (textAt sql) with
  | some t => textDepends stamped t
  | none => stamped || (explicitType l && textDepends false sql)

/-- **A constant inside `STRUCT(…)` can have gone through a type that neither its own type nor its place shows.** The analyzer computes a cast of the
STRUCT field by field and keeps the place of the text that was written first: `CAST(CAST(STRUCT('2020-01-01' AS a, x AS b) AS STRUCT<a TIMESTAMP, b INT64>)
AS STRUCT<a STRING, b INT64>)` has a constant of the type STRING at the place of `'2020-01-01'`.

意味: `STRUCT(…)` の中に型の書かれた定数があって、文 `sql` に STRUCT の型と TIMESTAMP の語が書かれていること。そのような定数の値は、既定のタイムゾーンによりうる。 -/
def structDepends (sql : String) (m : Msg) : Bool :=
  !(typedInStruct m).isEmpty && (namesStruct sql.toList && textDepends false sql)

/-- 意味: 答え `m` の中の定数のどれかの値が、既定のタイムゾーンによりうること。 -/
def constantsDepend (sql : String) (m : Msg) : Bool := (literals m).any (literalDepends sql) || structDepends sql m

/-- 題名: 既定のタイムゾーンによりうる定数が無いのは、どの定数も、`STRUCT(…)` の中の定数も、それに当たらないときである

変数:
* `sql` — 解析した文
* `m` — 解析器の答え -/
theorem constantsDepend_none {sql : String} {m : Msg} (h : constantsDepend sql m = false) :
    (∀ l ∈ literals m, literalDepends sql l = false) ∧ structDepends sql m = false := by
  unfold constantsDepend at h
  simpa only [Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] using h

/-- `CAST(text AS DATE FORMAT 'DD')` takes the year and the month from the moment of the query. No zone is counted for it: the model gives such a
cast any value its facts permit, in every statement anew (`Core.CastFormat.rests`), so nothing that is proved uses the default.

意味: 型の変換の結果が、既定のタイムゾーンによりうること。TIMESTAMP があって、`AT TIME ZONE` が無いこと。 -/
def castDepends (c : Msg) : Bool := (oneMsg c "time_zone").isNone && castStamped c

mutual
/-- 意味: 答えのどこかで、`@@time_zone` を読むこと。 -/
def readsZone : Msg → Bool
  | .mk t fs => t = "googlesql.ResolvedSystemVariableProto" || readsZoneF fs
def readsZoneF : List (String × List Val) → Bool
  | [] => false
  | (_, vs) :: rest => readsZoneV vs || readsZoneF rest
def readsZoneV : List Val → Bool
  | [] => false
  | .msg m :: vs => readsZone m || readsZoneV vs
  | _ :: vs => readsZoneV vs
end

/-- 意味: 文の答えの、定数のほかのところが、既定のタイムゾーンによりうること。 -/
def codeDepends (m : Msg) : Bool := (callsOf m).any callDepends || (castsOf m).any castDepends || readsZone m

/-- 意味: 文字列 `b` が、日付と時刻のほかに、UTC との差か、タイムゾーンの名前まで書いてあって、時刻として読めること。 -/
def zoneNamed (b : List Char) : Bool :=
  (match Core.readDatetime b with | .fails => true | _ => false) &&
    ((match Core.readTimestamp b with | .value _ => true | _ => false) || (Core.namedText (String.ofList b)).any fun x => Core.isZone x.2)

/-- **A text that names its offset or zone is the same moment under every default.** `timestampIn` is the reading of a text in a given default zone.

題名: UTC との差かタイムゾーンの名前まで書いてある文字列は、どの既定のタイムゾーンで読んでも、同じ時刻になるか、同じく失敗しうる

変数:
* `b` — 書かれた文字列。例: 2026-01-01 00:00:00+09
* `z`、`z'` — 2 つのタイムゾーン -/
theorem zoneNamed_same {b : List Char} (h : zoneNamed b = true) {z z' : String} (hz : Core.isZone z = true) (hz' : Core.isZone z' = true) :
    Core.TimeFact.answer .timestampIn [.str (String.ofList b), .str z] = Core.TimeFact.answer .timestampIn [.str (String.ofList b), .str z'] ∧
      Core.TimeFact.fails .timestampIn [some (.str (String.ofList b)), some (.str z)] = Core.TimeFact.fails .timestampIn [some (.str (String.ofList b)), some (.str z')] := by
  have h1 : Core.readDatetime b = .fails := by
    unfold zoneNamed at h
    split at h
    · assumption
    · cases h
  constructor
  · simp only [Core.TimeFact.answer, String.toList_ofList, h1]
  · simp only [Core.TimeFact.fails, String.toList_ofList, h1, hz, hz']

/-- 意味: 字句の並びに、タイムゾーンまで書いた定数の始まりでも、変数や列の既定の値の前の型でもない、TIMESTAMP の語があること。`last` は、直前の語が AS であること。 -/
def looseStamp (last : Bool) : List Token → Bool
  | .word "TIMESTAMP" :: .quoted b :: ts => !zoneNamed b || looseStamp false ts
  | .word "TIMESTAMP" :: .word "DEFAULT" :: ts => last || looseStamp false ts
  | t :: ts => t == .word "TIMESTAMP" || looseStamp (t == .word "AS") ts
  | [] => false

/-- **The expression of a value for a TIMESTAMP variable.** Flowtract writes `SELECT CAST(e AS TIMESTAMP), (e)` for it (`Script.valueText`, `measuredText`). Nothing reads the outer cast but the column itself, so the answer shows whatever it does: as a cast, or as a constant of the
type TIMESTAMP. Its word says nothing more, and only the words of `e` are asked.

意味: 字句の並び `ts` が、式 1 つを TIMESTAMP に変換した列と、同じ式の列だけを選ぶ文なら、その式の字句。ほかの文では、`ts` のまま。 -/
def assignedValue (ts : List Token) : List Token :=
  let e := (ts.drop 3).take ((ts.length - 9) / 2)
  if ts = [.word "SELECT", .word "CAST", .sign '('] ++ e ++ [.word "AS", .word "TIMESTAMP", .sign ')', .sign ',', .sign '('] ++ e ++ [.sign ')'] then e else ts

/-- 意味: 型に TIMESTAMP のある定数 `l` が、NULL か、タイムゾーンまで書いた文字列 1 つで書かれていること。 -/
def stampNamed (sql : String) (l : Msg) : Bool :=
  nullLiteral l || match (placeOf l).bind (textAt sql) |>.bind (tokens ·.toList) with
    | some [.quoted b] | some [.word "TIMESTAMP", .quoted b] => zoneNamed b
    | _ => false

/-- **Every way in which a time zone could be left out of a TIMESTAMP that is written or converted**, except a constant that is written as one text with its offset or zone: a cast with a TIMESTAMP anywhere in it, a constant with a TIMESTAMP in its type, or the word TIMESTAMP in the text, without which no constant has gone
through a TIMESTAMP (or a text that cannot be taken apart). The word before `DEFAULT` is the type of a variable or a column; a constant there has the type itself.

意味: 文に、TIMESTAMP の型の変換か、タイムゾーンまで書いた文字列 1 つではない TIMESTAMP の定数か、そのような定数の始まりでない TIMESTAMP の語があること。変数に入れる値を計算する文では、語は、書かれた式にあるものだけを見る。 -/
def writesStamp (sql : String) (m : Msg) : Bool :=
  (castsOf m).any hasTimestamp || (literals m).any (fun l => hasTimestamp l && !stampNamed sql l) || ((tokens sql.toList).map fun ts => looseStamp false (assignedValue ts)).getD true

example : ["ts < TIMESTAMP '2024-01-31 00:00:00+09'", "SELECT TIMESTAMP '2024-01-31 00:00:00 UTC'", "DECLARE x TIMESTAMP DEFAULT f()"].all (fun s => ((tokens s.toList).map (looseStamp false)) == some false) ∧
    ["TIMESTAMP '2024-01-31'", "TIMESTAMP ''", "TIMESTAMP '2024-01-31 00:00:0\\x30'", "CAST('2024-01-31' AS TIMESTAMP)", "CAST('2024-01-31' AS TIMESTAMP) default", "TIMESTAMP(x)"].all
      (fun s => ((tokens s.toList).map (looseStamp false)) == some true) := by
  decide +kernel

example : [("SELECT CAST((SELECT MAX(ts) FROM t) AS TIMESTAMP), ((SELECT MAX(ts) FROM t))", false), ("SELECT CAST(TIMESTAMP(d) AS TIMESTAMP), (TIMESTAMP(d))", true), ("SELECT CAST(a AS TIMESTAMP), (b)", true)].all
    (fun s => ((tokens s.1.toList).map fun ts => looseStamp false (assignedValue ts)) == some s.2) := by
  decide +kernel

/-- 意味: 文のどこかに DATETIME があること。答えのどこかの型か、文に書かれた語による。引用符か注釈の閉じていない文では、あるものとする。 -/
def writesDatetime (sql : String) (m : Msg) : Bool :=
  (enumsIn m).contains "TYPE_DATETIME" || (tokens sql.toList).elim true (·.contains (.word "DATETIME"))

/-- 意味: 文 1 つのために、文字列で書いた DATETIME について確認する前提の文。 -/
def datetimeNotes (sql : String) (m : Msg) : List String := if writesDatetime sql m then [datetimePremise] else []

/-! ## Keys of Cloud KMS under `SAFE.`

`SAFE.` gives NULL for the errors that come from the value of the arguments; internal and system errors may still occur (documentation:
"Function calls", "SAFE. prefix"). A missing permission for a key of Cloud KMS, or a key that is disabled or destroyed, is no value of an
argument, and the page does not say which of the two it counts as. Without `SAFE.` the model permits these failures anyway. -/

/-- 意味: `keyPremise` が、外部で確認するよう求めること。 -/
def keyAsks : List Ask :=
  [
    { en := "While the statements run, each key of Cloud KMS that the SQL uses is there and enabled, Cloud KMS answers, and whoever runs the statements may use the key."
      ja := "文の実行中、SQL が使う Cloud KMS の鍵が、どれも存在して有効であり、Cloud KMS が応答し、文を実行する利用者がその鍵を使える。"
      more := "This matters only for a call under the prefix SAFE. that uses a key of Cloud KMS: the prefix turns only errors of the argument values into NULL, so the statement can still fail there, which the formal model does not show. The sentence stands for every SQL that calls a function which can use such a key."
      moreJa := "これが関わるのは、`SAFE.` を付けて Cloud KMS の鍵を使う呼び出しだけである。`SAFE.` が NULL に変えるのは、引数の値によるエラーだけなので、そこでも文は失敗することがあり、形式モデルはそれを表していない。この文は、そうした鍵を使いうる関数を呼ぶどの SQL にも付ける。" } ]

/-- 意味: Cloud KMS の鍵を使いうる関数の呼び出しのために、外部で確認する前提の文。 -/
def keyPremise : String := Ask.full keyAsks

/-- 意味: 解析器での名前 `n` の関数の結果が、引数の値によっては、Cloud KMS の鍵にもよること。モデルの関数が述べる（`BuiltinFn.restsOn`）。 -/
def restsOnKeys (n : String) : Bool :=
  ops.any fun x => x.1.1 == n && match x.2 with
    | .fn (.builtin f) | .safe (.builtin f) => f.restsOn.any (·.1 == .keys)
    | _ => false

/-- Neither the prefix nor the arguments are looked at: a call of such a function counts whether or not it is written under `SAFE.`, and whether or not its key is one of Cloud KMS.

意味: 呼び出しが、Cloud KMS の鍵を使いうる関数のものであること。名前の読めない呼び出しも、使いうるものとする。 -/
def usesKey (c : Msg) : Bool := (calledName c).elim true fun n => restsOnKeys n.1

-- The functions that always use a key, and those that take a STRUCT of `KEYS.KEYSET_CHAIN` in the place of a keyset.
#guard ["keys.new_wrapped_keyset", "keys.rewrap_keyset", "keys.rotate_wrapped_keyset", "keys.keyset_chain", "aead.encrypt", "aead.decrypt_string", "aead.decrypt_bytes", "deterministic_encrypt",
  "deterministic_decrypt_string", "deterministic_decrypt_bytes", "fpe_encrypt", "fpe_decrypt"].all fun n => restsOnKeys ("GoogleSQL:" ++ n)

/-- 意味: 文 1 つのために、Cloud KMS の鍵について確認する前提の文。 -/
def keyNotes (m : Msg) : List String := if (callsOf m).any usesKey then [keyPremise] else []

/-- **What has to be confirmed of the environment for one statement.** `m` is the analyzer's answer for `sql`, with the places.

意味: 文 1 つのために、実行環境について確認する前提の文。 -/
def environmentNotes (sql : String) (m : Msg) : List String :=
  (if codeDepends m || constantsDepend sql m then [zonePremise] else if writesStamp sql m then [stampPremise] else []) ++ datetimeNotes sql m ++ keyNotes m

/-- 題名: 既定のタイムゾーンの前提が挙がらない文では、どの関数の呼び出しも、型の変換も、定数も、既定のタイムゾーンによりうるものに当たらない

変数:
* `sql` — 解析した文
* `m` — 解析器の答え -/
theorem unnoted {sql : String} {m : Msg} (h : zonePremise ∉ environmentNotes sql m) :
    (∀ c ∈ callsOf m, callDepends c = false) ∧ (∀ c ∈ castsOf m, castDepends c = false) ∧ readsZone m = false ∧
      (∀ l ∈ literals m, literalDepends sql l = false) ∧ structDepends sql m = false := by
  have h : (codeDepends m || constantsDepend sql m) = false := by
    cases hc : codeDepends m || constantsDepend sql m with
    | false => rfl
    | true => unfold environmentNotes at h; rw [hc] at h; exact absurd (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl))) h
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
  unfold codeDepends at h1
  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2, constantsDepend_none h2⟩

/-- 題名: 既定のタイムゾーンの前提がどちらも挙がらない文には、TIMESTAMP のある型の変換が、変数に入れる値を変数の型に合わせるもののほかには無く、TIMESTAMP の定数も TIMESTAMP の語も、タイムゾーンまで書いた文字列 1 つの定数のものだけである

変数:
* `sql` — 解析した文
* `m` — 解析器の答え -/
theorem unstamped {sql : String} {m : Msg} (h : zonePremise ∉ environmentNotes sql m) (hs : stampPremise ∉ environmentNotes sql m) : writesStamp sql m = false := by
  cases hc : codeDepends m || constantsDepend sql m with
  | true => unfold environmentNotes at h; rw [hc] at h; exact absurd (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl))) h
  | false =>
    cases hw : writesStamp sql m with
    | false => rfl
    | true => unfold environmentNotes at hs; rw [hc, hw] at hs; exact absurd (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl))) hs

/-! ## Cases -/

example : zoneFree bucketName 2 = false ∧ zoneFree bucketName 3 = true ∧ zoneFree "GoogleSQL:date" 1 = false ∧ zoneFree "GoogleSQL:$equal" 2 = true := by decide +kernel

example : ["TIMESTAMP '2024-01-31 00:00:00+09'", "TIMESTAMP '2024-01-31 00:00:00 UTC'", "'2024-01-31T00:00:00Z'"].all (!textDepends true ·) ∧
    ["TIMESTAMP '2024-01-31'", "'2024-01-31 00:00:00'", "DATE '2024-01-31'", "[TIMESTAMP '2024-01-31 00:00:00+00', '2024-02-01']"].all
      (textDepends true) := by
  decide +kernel

example : ["TIMESTAMP '2024-01-31 00:00:00 America/New_York'", "'2045-01-31 00:00:00 Europe/Paris'"].all (!textDepends true ·) ∧
    textDepends true "'2024-01-31 00:00:00 Asia/Nowhere'" = true := by decide +kernel

example : textDepends false "DATE '2024-01-31'" = false ∧ textDepends false "CAST(TIMESTAMP '2024-01-31 00:00:00+00' AS STRING)" = true := by
  decide +kernel

-- the value of a variable is asked for with a CAST
example : ["CAST(TIMESTAMP '2024-01-31 00:00:00+00' AS TIMESTAMP)", "CAST(CAST('2024-01-31 00:00:00Z' AS TIMESTAMP) AS TIMESTAMP)",
      "CAST([TIMESTAMP '2024-01-31 00:00:00+00'] AS ARRAY<TIMESTAMP>)"].all (!textDepends true ·) ∧
    ["CAST(TIMESTAMP '2024-01-31 00:00:00' AS TIMESTAMP)", "CAST(CAST(TIMESTAMP '2024-01-31 00:00:00+00' AS DATE) AS TIMESTAMP)",
      "CAST(CAST('2024-01-31 00:00:00+00' AS TIMESTAMP) AS DATETIME)", "CAST([TIMESTAMP '2024-01-31 00:00:00+00', '2024-02-01'] AS ARRAY<TIMESTAMP>)"].all
      (textDepends true) := by decide +kernel

/-! `DATE_TRUNC` and `DATETIME_TRUNC` take a time zone behind a TIMESTAMP only; of a DATE or a DATETIME there is no TIMESTAMP in the signature, so nothing depends on the default. -/

example : ["date_trunc", "datetime_trunc", "timestamp_trunc"].all (fun n => zoneForms.lookup ("GoogleSQL:" ++ n) == some 3) = true := by decide +kernel

end Flowtract.GoogleSql.Tree

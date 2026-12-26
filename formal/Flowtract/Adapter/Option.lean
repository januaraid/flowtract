import Flowtract.Adapter.Policy
import Flowtract.GoogleSql.Core.Lib.Cast.Read
/-!
# Flowtract.Adapter.Option — values of options, and ranges of whole numbers

A tool writes a value into `OPTIONS` or into `PARTITION BY` as the author wrote it. `optionValue` asks whether the text is one value; here it is asked
whether it is a value that the option takes. `description: orders of the shop`, without quotation marks inside the text, is no text in the statement, and BigQuery
refuses the statement at every run. The types are those of the option lists in the reference of the data definition language; an option set to NULL is ignored there.
-/

namespace Flowtract.Adapter

open GoogleSql
open GoogleSql.Lex hiding Piece

/-- The value an option takes.

意味: `OPTIONS` の設定が受け付ける値の種類。 -/
inductive OptionKind where
  /-- 意味: 引用符で囲んだ文字列。 -/
  | text
  /-- 意味: `TRUE` か `FALSE`。 -/
  | truth
  /-- 意味: 0 より大きい数。 -/
  | positive
  /-- 意味: 暗号鍵の名前を引用符で囲んだもの。 -/
  | key
  /-- 意味: キーと値の組の一覧。どれも引用符で囲む。 -/
  | labels
  /-- 意味: 時刻。`TIMESTAMP '…'` か、いまからの時間。 -/
  | instant
  /-- 意味: 時間の長さ。`INTERVAL …`。 -/
  | interval
  deriving DecidableEq, Repr

/-- 意味: 種類の値の書き方。断る理由に書く。 -/
def OptionKind.form : OptionKind → String
  | .text => "a text in quotation marks of its own, such as 'orders'"
  | .truth => "true or false, without quotation marks"
  | .positive => "a number greater than 0, written with digits, without quotation marks"
  | .key => "the name of a key in quotation marks, such as 'projects/p/locations/l/keyRings/r/cryptoKeys/k'"
  | .labels => "a list of pairs of texts, such as [('team', 'sales')], in which no key stands twice and every key and value is one that BigQuery allows: " ++ labelRule ++ "; at most 64 pairs"
  | .instant => "a time, such as TIMESTAMP '2030-01-01 00:00:00 UTC' or TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL 30 DAY)"
  | .interval => "a length of time, such as INTERVAL 4 HOUR or INTERVAL '4:0:0' HOUR TO SECOND"

/-- 意味: 部分を、読む形を決めるための語にしたもの。語は大文字に、文字列は `'` にする。文字列の前に `b` が付いた BYTES は `b'`。 -/
def optionWord (p : Lex.Piece) : String :=
  match p.kind with
  | .text => if p.before.any fun c => c == 'b' || c == 'B' then "b'" else "'"
  | .word => p.upper
  | _ => String.ofList p.chars

/-- 意味: 語が、数字だけからなり、0 でないこと。 -/
def countWord (s : String) : Bool := s.toList.all Char.isDigit && s.toList.any fun c => c.isDigit && c != '0'

/-- 意味: 数字と 1 つまでの `.` だけからなり、0 より大きい数を表すこと。例: `0.5`。`0` と `-1` は違う。 -/
def positiveText (s : String) : Bool :=
  let cs := ((s.toList.dropWhile isBlank).reverse.dropWhile isBlank).reverse
  cs.all (fun c => c.isDigit || c == '.') && (cs.filter (· == '.')).length ≤ 1 && cs.any fun c => c.isDigit && c != '0'

/-- 意味: `INTERVAL` に書ける、時間の部分の名前。 -/
def intervalParts : List String := ["YEAR", "QUARTER", "MONTH", "WEEK", "DAY", "HOUR", "MINUTE", "SECOND"]

/-- 意味: `[` の後の部分が、キーと値の組を `,` で並べて `]` で閉じたものなら、その組。そうでなければ「なし」。`\` で始まる書き方のある文字列は読まない。 -/
def labelPairs : List Lex.Piece → Option (List (String × String))
  | o :: k :: c :: v :: e :: d :: rest =>
    if o.is '(' && optionWord k == "'" && c.is ',' && optionWord v == "'" && e.is ')' && !(k.body ++ v.body).contains '\\' then
      let pair := (String.ofList k.body, String.ofList v.body)
      if d.is ']' && rest.isEmpty then some [pair] else if d.is ',' then (labelPairs rest).map (pair :: ·) else none
    else none
  | _ => none

/-- The reserved keywords of GoogleSQL: the 97 words of docs/lexical.md of the pinned source.

意味: 引用符を付けずに名前として書けない語。 -/
def reservedWords : List String :=
  ["ALL", "AND", "ANY", "ARRAY", "AS", "ASC", "ASSERT_ROWS_MODIFIED", "AT", "BETWEEN", "BY", "CASE", "CAST", "COLLATE", "CONTAINS", "CREATE", "CROSS", "CUBE",
    "CURRENT", "DEFAULT", "DEFINE", "DESC", "DISTINCT", "ELSE", "END", "ENUM", "ESCAPE", "EXCEPT", "EXCLUDE", "EXISTS", "EXTRACT", "FALSE", "FETCH", "FOLLOWING",
    "FOR", "FROM", "FULL", "GRAPH_TABLE", "GROUP", "GROUPING", "GROUPS", "HASH", "HAVING", "IF", "IGNORE", "IN", "INNER", "INTERSECT", "INTERVAL", "INTO", "IS", "JOIN",
    "LATERAL", "LEFT", "LIKE", "LIMIT", "LOOKUP", "MERGE", "NATURAL", "NEW", "NO", "NOT", "NULL", "NULLS", "OF", "ON", "OR", "ORDER", "OUTER", "OVER",
    "PARTITION", "PRECEDING", "PROTO", "QUALIFY", "RANGE", "RECURSIVE", "RESPECT", "RIGHT", "ROLLUP", "ROWS", "SELECT", "SET", "SOME", "STRUCT", "TABLESAMPLE",
    "THEN", "TO", "TREAT", "TRUE", "UNBOUNDED", "UNION", "UNNEST", "USING", "WHEN", "WHERE", "WINDOW", "WITH", "WITHIN"]

/-- BigQuery accepts `OPTIONS(description=orders)` and `OPTIONS(friendly_name=orders)` (tried once each, 2026-12-26).

意味: 文字列が、引用符の無い 1 つの名前だけであること。予約された語と、数字で始まるものは違う。例: `orders`。 -/
def bareName (s : String) : Bool :=
  match solid (lex s.toList) with
  | [p] => p.kind == .word && p.chars.head?.any (fun c => c.isAlpha || c == '_') && !reservedWords.contains p.upper
  | _ => false

/-- 意味: 引用符の無い名前を書いてよい設定。 -/
def bareNamed : List String := ["description", "friendly_name"]

/-- 意味: 時間の長さの文字列で、続けて書く 2 つの部分の間の文字。年から秒までの順。 -/
def intervalBreaks : List (String × Char) := [("YEAR", '-'), ("MONTH", ' '), ("DAY", ' '), ("HOUR", ':'), ("MINUTE", ':'), ("SECOND", '.')]

/-- 意味: 文字列 `s` が、数字の並びを、文字 `breaks` でこの順に区切ったものであること。`dot` なら、最後の並びに小数点があってもよい。 -/
def splitDigits (dot : Bool) : List Char → List Char → Bool
  | [], s => s.any Char.isDigit && s.all (fun c => c.isDigit || dot && c == '.') && decide ((s.filter (· == '.')).length ≤ 1)
  | b :: bs, s => (s.head?.any Char.isDigit) && (s.dropWhile Char.isDigit).head? == some b && splitDigits dot bs ((s.dropWhile Char.isDigit).drop 1)

/-- 意味: 文字列 `s` が、部分 `u` から `v` までの時間の長さを書いたものであること。例: `HOUR` から `SECOND` までの `4:0:0`。負の長さは違う。 -/
def intervalText (u v : String) (s : List Char) : Bool :=
  let names := intervalBreaks.map (·.1)
  let i := names.idxOf u
  let j := names.idxOf v
  decide (i < j) && decide (j < names.length) && splitDigits (v == "SECOND") (((intervalBreaks.drop i).take (j - i)).map (·.2)) s

/-- 意味: 部分の並びに、関数などの呼び出しか、`\\` で始まる書き方を含む文字列があること。その値は、ここでは計算しない。 -/
def isComputed (ps : List Lex.Piece) : Bool :=
  ps.any (fun p => p.kind == .text && p.body.contains '\\') || (ps.zip (ps.drop 1)).any fun p => p.1.kind == .word && p.2.is '('

/-- 意味: 一つの値として読める文字列 `s` が、種類 `k` の値かどうか。値を計算しないと分からないもの（関数の呼び出しなど）では「なし」。NULL は、どの種類でもよい。BigQuery は、その設定を無視する。 -/
def OptionKind.takes (k : OptionKind) (s : String) : Option Bool :=
  let ps := solid (lex s.toList)
  let ws := ps.map optionWord
  let other : Option Bool := if isComputed ps then none else some false
  let written := (ps.find? (·.kind == .text)).map (·.body)
  if ws == ["NULL"] then some true else match k with
  | .text => if ws == ["'"] then some true else other
  | .truth => if ws == ["TRUE"] || ws == ["FALSE"] then some true else other
  | .positive => if positiveText s then some true else other
  | .key => if ws == ["'"] && !isComputed ps then some (written.any fun t => keyText (String.ofList t)) else other
  | .labels => if ws == ["[", "]"] then some true else match ps with
    | o :: rest => if o.is '[' then match labelPairs rest with
        | some l => some (decide (l.length ≤ 64) && decide (l.map (·.1)).Nodup && l.all fun p => labelText true p.1 && labelText false p.2)
        | none => other
      else other
    | [] => other
  | .instant =>
    if ws == ["TIMESTAMP", "'"] || ws == ["TIMESTAMP", "(", "'", ")"] then
      if written.any (·.contains '\\') then none else some (written.any fun t => match GoogleSql.Core.readTimestamp t with | .fails => false | _ => true)
    else match ws with
      | ["TIMESTAMP_ADD", "(", "CURRENT_TIMESTAMP", "(", ")", ",", "INTERVAL", n, u, ")"]
      | ["TIMESTAMP_ADD", "(", "CURRENT_TIMESTAMP", ",", "INTERVAL", n, u, ")"] =>
        if n.toList.all Char.isDigit then if !countWord n then some false else if ["DAY", "HOUR", "MINUTE", "SECOND"].contains u then some true else none else none
      | _ => other
  | .interval => match ws with
    | ["INTERVAL", n, u] => if n.toList.all Char.isDigit && intervalParts.contains u then some true else other
    | ["INTERVAL", "'", u, "TO", v] => if isComputed ps then none else some (written.any (intervalText u v))
    | _ => other

/-- 意味: 設定の名前と、それが受け付ける値の種類の表。 -/
def optionKinds : List (String × OptionKind) :=
  [ ("description", .text), ("friendly_name", .text), ("kms_key_name", .key), ("default_rounding_mode", .text),
    ("labels", .labels), ("enable_change_history", .truth), ("require_partition_filter", .truth),
    ("enable_refresh", .truth), ("allow_non_incremental_definition", .truth),
    ("partition_expiration_days", .positive), ("refresh_interval_minutes", .positive),
    ("expiration_timestamp", .instant), ("max_staleness", .interval) ]

/-- 意味: 設定 `name` の値として書かれた、一つの値として読める文字列 `s` が、その設定が受け付ける種類の値かどうか。計算しないと分からなければ「なし」。`bareNamed` の設定では、引用符の無い 1 つの名前でもよい。表に無い名前では「はい」。 -/
def optionTakes (name s : String) : Option Bool :=
  if bareNamed.contains name && bareName s then some true else match optionKinds.lookup name with
    | some k => k.takes s
    | none => some true

/-- 意味: 設定 `name` の値として書かれた文字列 `s` が、一つの値として読めて（`optionValue`）、その設定が受け付けない値だと分かるもの（`optionTakes`）でないこと。 -/
def optionFits (name s : String) : Bool := optionValue s && optionTakes name s != some false

/-- 意味: 設定 `name` の値 `s` を計算しないとき（`optionTakes` が「なし」）、外で確認する事実の文。`loc` は、書かれた設定の名前。 -/
def computedPremises (loc name s : String) : List (String × String) :=
  if optionValue s && (optionTakes name s).isNone then [(loc, computedOption name (Json.quote s))] else []

#guard [("description", "'orders'"), ("description", " \"a b\" "), ("friendly_name", "r'''x'''"), ("labels", "[('team', \"sales\"), ('a', '')]"), ("labels", "[]"),
  ("enable_change_history", "True"), ("partition_expiration_days", "0.5"), ("description", "null"), ("description", "orders"), ("friendly_name", " orders "), ("expiration_timestamp", "TIMESTAMP '2030-01-01 00:00:00 UTC'"),
  ("expiration_timestamp", "timestamp_add(current_timestamp(), interval 30 day)"), ("max_staleness", "INTERVAL \"4:0:0\" HOUR TO SECOND"),
  ("max_staleness", "INTERVAL '0-0 0 4:0:0' YEAR TO SECOND"), ("max_staleness", "INTERVAL 15 MINUTE"), ("max_staleness", "INTERVAL 1 WEEK"), ("max_staleness", "INTERVAL '1-2 3 4' YEAR TO HOUR"),
  ("kms_key_name", "'projects/p/locations/l/keyRings/r/cryptoKeys/k'")].all fun x => optionFits x.1 x.2 && (computedPremises "" x.1 x.2).isEmpty
#guard [("description", "CONCAT('a', 'b')"), ("labels", "[STRUCT('a' AS key, 'b' AS value)]"), ("expiration_timestamp", "TIMESTAMP('2030-01-01', 'UTC')"),
  ("labels", "[('a', '\\x62')]"), ("max_staleness", "INTERVAL '\\x34' HOUR TO SECOND")].all fun x => optionFits x.1 x.2 && !(computedPremises "" x.1 x.2).isEmpty
#guard ![("description", "orders of the shop"), ("description", "select"), ("description", "true"), ("kms_key_name", "orders"), ("description", "5"), ("description", "b'x'"), ("description", "'a' 'b'"), ("friendly_name", "My table"), ("labels", "5"), ("labels", "[(\"A B\",\"x\")]"),
  ("labels", "[('a', 1)]"), ("labels", "[('a', 'b'),]"), ("enable_change_history", "\"maybe\""), ("enable_change_history", "'true'"), ("kms_key_name", "5"),
  ("expiration_timestamp", "tomorrow"), ("expiration_timestamp", "TIMESTAMP 'tomorrow'"), ("partition_expiration_days", "-1"), ("partition_expiration_days", "0"),
  ("partition_expiration_days", "'30'"), ("max_staleness", "INTERVAL 'x' HOUR TO SECOND"), ("max_staleness", "15"), ("max_staleness", "INTERVAL '4:0:0' YEAR TO MONTH"), ("max_staleness", "INTERVAL '4' SECOND TO YEAR"), ("max_staleness", "INTERVAL '-4:0:0' HOUR TO SECOND"),
  ("labels", "[('a', 'b'), ('a', 'c')]"), ("kms_key_name", "'abc'"), ("expiration_timestamp", "TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL 0 HOUR)")].any fun x => optionFits x.1 x.2

/-- 題名: 設定が受け付ける値として読んだ文字列は、書き入れる場所を終わらせない

変数:
* `name` — 設定の名前。例: `description`
* `s` — 書かれた文字列。例: `'orders'` -/
theorem option_fits_alone {name s : String} (h : optionFits name s = true) : standsAlone s = true :=
  accepted_texts_alone (.inl (Bool.and_eq_true_iff.1 h).1)

/-! ## Ranges of whole numbers -/

/-- 意味: `rangeProblem` を、書かれた数の文字列について調べたもの。整数でないものも挙げる。 -/
def rangeTextProblem (start stop step : String) : Option String :=
  match start.toInt?, stop.toInt?, step.toInt? with
  | some a, some b, some i => rangeProblem a b i
  | _, _, _ => some "the start, the end and the interval are not whole numbers"

#guard rangeTextProblem "0" "100" "10" == none && rangeTextProblem "-5" "9995" "1" == none && ([("0", "100", "0"), ("0", "100", "-1"), ("5", "5", "1"), ("0", "10001", "1"),
  ("0", "100", "1.5")].all fun (a, b, c) => (rangeTextProblem a b c).isSome)

end Flowtract.Adapter

import Flowtract.Assess.Feature

/-!
# Flowtract.Assess.Tokens — what the text of a statement shows without an analysis

When a statement cannot be analysed — a schema is missing, the analyzer rejects it — its text
still shows a part of what it uses. This file reads the words of the text: it leaves out
comments, string literals and quoted names, and recognises functions by the parenthesis
behind their name and constructs by their keywords.

**This is weaker than an analysis, and every use says so** (`Basis.text` of
`Flowtract.Assess.Diagnosis`). It knows no types and no implicit conversions; a join written with
a comma, the operators `+`, `=`, `<` and the like, and the kind of a subquery are not
reported; a name that happens to be written like a function call can be taken for one. That
nothing was found in a text never means that the statement is supported, and no verdict
"within the range" rests on it (`Flowtract.Assess.inRange_iff`).
-/

namespace Flowtract.Assess

/-- 意味: SQL の字面の 1 語。語（大文字にしたもの）、引用された名前、文字列、数、記号のどれか。
引用された名前・文字列・数は、中身を持たない。 -/
inductive Tok where
  | word (s : String)
  | quoted
  | text
  | number
  | sym (c : Char)
  deriving DecidableEq, Repr

namespace Tokens

/-- 意味: 部分の並びを、語に分けたもの。`number` は、数を読んでいる途中であること。数は、すぐ後ろの英数字と `.` を含む。 -/
def lex : (number : Bool) → List GoogleSql.Lex.Piece → List Tok
  | _, [] => []
  | number, p :: ps =>
    match p.kind with
    | .blank | .comment | .broken => lex false ps
    | .word =>
      if number then lex true ps
      else if p.chars.head?.any Char.isDigit then .number :: lex true ps
      else .word (Feature.upper (String.ofList p.chars)) :: lex false ps
    | .text => .text :: lex false ps
    | .name => .quoted :: lex false ps
    | .sign => if number && p.is '.' then lex true ps else .sym (p.chars.headD ' ') :: lex false ps

/-- 意味: SQL の語の並び。 -/
def of (sql : String) : List Tok := lex false (GoogleSql.Lex.lex sql.toList)

/-- 意味: 括弧が続いても関数の呼び出しではない語。 -/
def notCalls : List String :=
  ["ALL", "AND", "ANY", "AS", "BETWEEN", "BY", "CASE", "CUBE", "DISTINCT", "ELSE", "EXCEPT", "EXISTS", "FROM",
    "GROUPS", "HAVING", "IN", "INNER", "INTERSECT", "INTO", "IS", "JOIN", "LEFT", "LIKE", "LIMIT", "NOT",
    "OFFSET", "ON", "OR", "ORDINAL", "OVER", "PARTITION", "PIVOT", "QUALIFY", "REPLACE_COLUMNS", "RETURN", "ROLLUP",
    "ROWS", "SELECT", "SETS", "SOME", "STRUCT", "TABLESAMPLE", "THEN", "UNION", "UNNEST", "UNPIVOT", "USING",
    "VALUES", "WHEN", "WHERE", "WINDOW", "WITH", "CAST", "SAFE_CAST", "INTERVAL", "TABLE", "MODEL", "SET",
    "PERCENT", "BEGIN", "END", "IF_NOT_EXISTS", "OPTIONS",
    "SYSTEM", "BERNOULLI", "RESERVOIR", "NUMERIC", "DECIMAL", "BIGNUMERIC", "BIGDECIMAL", "BYTES", "SAFE_OFFSET", "SAFE_ORDINAL",
    "LATERAL", "MATCH_RECOGNIZE", "PATTERN", "AGGREGATE", "EXTEND", "ASSERT", "CORRESPONDING", "OVERLAPS", "KEY", "FOR", "FILTER"]

private def construct (w : String) : Feature := Feature.ofArm w

/-- 意味: 語 `w` と、その次の語 `next` から分かる構文。無ければ空。 -/
def keyword (w : String) (next : Option Tok) : List Feature :=
  let next? (l : List String) : Bool := match next with
    | some (.word n) => l.contains n
    | _ => false
  match w with
  | "JOIN" => [construct "join_scan"]
  | "UNION" | "INTERSECT" => [construct "set_operation_scan"]
  | "EXCEPT" => if next? ["ALL", "DISTINCT"] then [construct "set_operation_scan"] else []
  | "GROUP" => if next? ["BY"] then [construct "aggregate_scan"] else []
  | "SELECT" => if next? ["DISTINCT"] then [construct "aggregate_scan"] else []
  | "HAVING" => [construct "having"]
  | "OVER" => [construct "analytic_scan"]
  | "QUALIFY" => [construct "qualify"]
  | "WITH" => if next? ["OFFSET"] then [] else [construct "with_scan"]
  | "RECURSIVE" => [construct "recursive_scan"]
  | "ORDER" => if next? ["BY"] then [construct "order_by_scan"] else []
  | "LIMIT" => [construct "limit_offset_scan"]
  | "UNNEST" => [construct "array_scan"]
  | "PIVOT" => [construct "pivot_scan"]
  | "UNPIVOT" => [construct "unpivot_scan"]
  | "TABLESAMPLE" => [construct "sample_scan"]
  | "CAST" | "SAFE_CAST" => [construct "cast"]
  | "EXISTS" => [construct "subquery_expr"]
  | "STRUCT" => [construct "make_struct"]
  | "SYSTEM_TIME" => [construct "for_system_time_expr"]
  | "DECLARE" | "BEGIN" | "CALL" | "EXECUTE" => [construct "script"]
  | "FUNCTION" => [construct "create_function"]
  | "_PARTITIONTIME" | "_PARTITIONDATE" | "_TABLE_SUFFIX" | "_FILE_NAME" => [construct "pseudo_column"]
  | "CASE" => [Feature.ofAnalyzerFunction
      (if next? ["WHEN"] then "GoogleSQL:$case_no_value" else "GoogleSQL:$case_with_value")]
  | "LIKE" => [Feature.ofAnalyzerFunction "GoogleSQL:$like"]
  | "BETWEEN" => [Feature.ofAnalyzerFunction "GoogleSQL:$between"]
  | "IN" => [Feature.ofAnalyzerFunction "GoogleSQL:$in"]
  | "INTERVAL" => [Feature.ofAnalyzerFunction "GoogleSQL:$interval"]
  | _ => []

/-- 意味: 語をたどるあいだの状態。`path` は直前まで続いている `.` でつながった名前（後ろの部分が先。
引用された部分は「なし」）、`dot` は直前の語が `.` か、`casts` は開いている括弧ごとに、それが型の
変換の括弧かどうか、`target` は次の語が変換先の型か、`found` は見つけたもの（後のものが先）。 -/
structure Scan where
  path : List (Option String) := []
  dot : Bool := false
  casts : List Bool := []
  target : Bool := false
  found : List Feature := []

/-- 意味: 括弧の前の名前から分かる関数。名前の全部が引用されていない語なら、その名前で引く。引用され
た部分があれば、利用者が定義した関数とする。 -/
def called : List (Option String) → List Feature
  | [] => []
  | [some w] => if notCalls.contains w then [] else [Feature.ofSqlFunction w]
  | path => if path.all Option.isSome then
      [Feature.ofSqlFunction (".".intercalate (path.reverse.filterMap id))]
    else [.userFunction]

/-- 意味: 名前の一部になる語 1 つで状態を進める。 -/
def Scan.name (s : Scan) (part : Option String) : Scan :=
  { s with path := if s.dot then part :: s.path else [part], dot := false, target := false }

/-- 意味: 語の並びから、使われているものを集める。 -/
def collect : List Tok → Scan → List Feature
  | [], s => s.found.reverse
  | .sym '.' :: ts, s => collect ts { s with dot := !s.path.isEmpty }
  | .sym '(' :: ts, s =>
    collect ts
      { path := [], casts := (s.path == [some "CAST"] || s.path == [some "SAFE_CAST"]) :: s.casts
        found := called s.path ++ s.found }
  | .sym ')' :: ts, s => collect ts { casts := s.casts.tail, found := s.found }
  | .sym c :: ts, s =>
    collect ts
      { casts := s.casts
        found := if c == '|' && ts.head? == some (.sym '>') then construct "pipe_syntax" :: s.found else s.found }
  | .word w :: ts, s =>
    -- a word behind a point is a part of a name and no keyword
    if s.dot then collect ts (s.name (some w))
    else if s.target then collect ts { casts := s.casts, found := Feature.ofType w :: s.found }
    else
      let s' := s.name (some w)
      collect ts
        { s' with found := (keyword w ts.head?).reverse ++ s.found
                  target := w == "AS" && s.casts.head? == some true }
  | .quoted :: ts, s => collect ts (s.name none)
  | .text :: ts, s => collect ts { casts := s.casts, found := s.found }
  | .number :: ts, s => collect ts { casts := s.casts, found := s.found }

/-- 意味: SQL の字面から分かる、使われている関数・構文・型。重複は除く。解析ではないので、もれと
取り違えがありうる（冒頭の説明）。

例: `SELECT a, COUNT(*) FROM t JOIN u USING (id) GROUP BY a` では、`COUNT`、結合、集計。 -/
def features (sql : String) : List Feature := (collect (of sql) {}).eraseDups

end Tokens

/-- 題名: 例: 文字列・コメント・引用された名前の中身は拾わず、関数・構文・変換先の型を拾う -/
example : (Tokens.features
    "SELECT a, COUNT(*), CAST(b AS NUMERIC(10, 2)), ML.PREDICT(MODEL `p.d.m`), p.d.fn(1), `x.y.z`(2) -- UPPER(z)
     FROM `p.d.t` t LEFT JOIN u USING (id) WHERE c = 'GROUP BY (LOWER(x))' GROUP BY a").map Feature.name =
    ["function COUNT", "construct cast", "type NUMERIC", "function ML.PREDICT", "function defined by a user",
      "construct join_scan", "construct aggregate_scan"] := by
  decide +kernel

end Flowtract.Assess

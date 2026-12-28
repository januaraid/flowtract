import Flowtract.GoogleSql.Core.Contract
import Flowtract.GoogleSql.Tree.Constant
import Flowtract.GoogleSql.Ground

/-!
# Flowtract.GoogleSql.Tree.Template — the text of a contract to begin with

A contract a user has to write states first what a call looks like: the function, the types of the arguments, the columns of the result. Much of this
stands in the SQL, and for some functions the official reference page states the columns. This module writes that part as Lean source.

* What is not known is a **place to fill in**, `‹…›`, which is no Lean: the text does not compile before somebody has filled every place.
* Nothing the text leaves out is stated. It says of no value that it is not NULL, of no call that it succeeds, and nothing about the number of rows: such a promise needs a ground
  that is in no SQL, so the author adds it, or leaves it out.
* A text is no contract. A contract is what the project declares.
-/

namespace Flowtract.GoogleSql.Tree.Template

open Flowtract.GoogleSql.Core

mutual
/-- 意味: 型を Lean のソースにしたもの。 -/
def typeText : SqlType → String
  | .bool => ".bool"
  | .int64 => ".int64"
  | .float64 => ".float64"
  | .string => ".string"
  | .date => ".date"
  | .timestamp => ".timestamp"
  | .json => ".json"
  | .numeric => ".numeric"
  | .bignumeric => ".bignumeric"
  | .bytes => ".bytes"
  | .time => ".time"
  | .datetime => ".datetime"
  | .interval => ".interval"
  | .geography => ".geography"
  | .range r => "(.range " ++ (match r with | .date => ".date" | .datetime => ".datetime" | .timestamp => ".timestamp") ++ ")"
  | .array a => "(.array " ++ typeText a ++ ")"
  | .struct fs => "(.struct [" ++ ", ".intercalate (fieldTexts fs) ++ "])"
def fieldTexts : List (String × SqlType) → List String
  | [] => []
  | (n, t) :: fs => ("(" ++ n.quote ++ ", " ++ typeText t ++ ")") :: fieldTexts fs
end

/-- 意味: 利用者が埋める所。Lean の書き方ではないので、埋めるまでコンパイルできない。 -/
def hole (what : String) : String := "‹" ++ what ++ "›"

def typeOr (what : String) : Option SqlType → String
  | some t => typeText t
  | none => hole ("type of " ++ what)

def listText (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

/-- 意味: 契約の書き出し。`parts` は、項目の名前と中身。中身が空の並びの項目は書かない。 -/
def contractText (fn : String) (model : Option String) (variant : String) (parts : List (String × String)) : String :=
  "\n".intercalate ("def ‹a name› : Flowtract.GoogleSql.Core.Contract where" ::
    ("  callee := { fn := " ++ fn.quote ++ (match model with | some m => ", model := some " ++ m.quote | none => "") ++
      (if variant = "" then "" else ", variant := " ++ variant.quote) ++ " }") ::
    (parts.filter (·.2 != "[]")).map fun p => "  " ++ p.1 ++ " := " ++ p.2)

/-- 意味: 式の中で呼ぶ関数の契約の書き出し。`names` は引数の名前（無ければ空文字列）。 -/
def scalarText (fn variant form : String) (names : List String) (types : List (Option SqlType)) (result : Option SqlType) : String :=
  contractText fn none variant
    [("form", form ++ " " ++ listText (types.zipIdx.map fun (t, i) => typeOr ("argument " ++ toString (i + 1)) t) ++ " " ++ typeOr "the result" result),
     ("inputs", if names.all (· = "") then "[]" else listText (names.map String.quote))]

/-! ## Table functions, from the words of the SQL -/

/-- 意味: 定数として書かれた字句の型と、真偽値ならその値。分からなければ「なし」。 -/
def constantOf : List Token → Option (SqlType × Option Bool)
  | [.word "TRUE"] => some (.bool, some true)
  | [.word "FALSE"] => some (.bool, some false)
  | [.quoted _] => some (.string, none)
  | .sign '-' :: ts => number ts
  | ts => number ts
where
  digits (w : String) : Bool := w != "" && w.toList.all Char.isDigit
  number : List Token → Option (SqlType × Option Bool)
    | [.word w] => if digits w then some (.int64, none) else none
    | [.word a, .sign '.', .word b] => if digits a && digits b then some (.float64, none) else none
    | [.sign '.', .word b] | [.word b, .sign '.'] => if digits b then some (.float64, none) else none
    | _ => none

/-- 意味: `STRUCT(値 AS 名前, …)` の項目 1 つ。 -/
def fieldOf (written : String → String) (ts : List Token) : String × Option (SqlType × Option Bool) :=
  match ts.reverse with
  | .word n :: .word "AS" :: rest => (written n, constantOf rest.reverse)
  | _ => ("", constantOf ts)

/-- 意味: 定数の引数 1 つ。型を書いたもの、項目の名前と真偽値、項目ごとの、設定を見分ける短い語。 -/
structure Constant where
  type : String
  fields : List (String × Option Bool)
  said : List String

/-- 意味: 定数の引数の字句から分かること。`cut` は、括弧の中を一番外側のコンマで分ける。 -/
def constant (written : String → String) (cut : List Token → List (List Token)) (place : String) : List Token → Constant
  | .word "STRUCT" :: .sign '(' :: ts =>
    let fs := (cut ts).map (fieldOf written)
    ⟨"(.struct " ++ listText (fs.map fun f => "(" ++ f.1.quote ++ ", " ++ typeOr f.1 (f.2.map (·.1)) ++ ")") ++ ")", fs.map fun f => (f.1.toLower, f.2.bind (·.2)),
      fs.map fun f => f.1 ++ match f.2 with | some (_, some b) => if b then " TRUE" else " FALSE" | some (t, none) => " " ++ t.text | none => ""⟩
  | ts => ⟨typeOr place ((constantOf ts).map (·.1)), [], []⟩

/-- The new columns, as the official reference pages state them (read on 2026-12-28).

意味: 行ごとの表関数が足す列。設定の項目 `settings` の名前と真偽値から決まる。公式の頁から決まらない所は、埋める所にする。ほかの関数では「なし」。 -/
def newColumnsRule : Grounded (String → List (String × Option Bool) → Option (List String)) where
  grounds := [.states "bigqueryml-syntax-generate-text#output", .states "bigqueryml-syntax-generate-embedding#output"]
  rule fn settings :=
    let column (n : String) (t : SqlType) := "(" ++ n.quote ++ ", " ++ typeText t ++ ")"
    -- left out: the default of the page; given and not a constant: not known
    let on (f : String) (default : Bool) : Option Bool := match settings.find? (·.1 = f) with
      | some x => x.2
      | none => some default
    if fn = "ML.GENERATE_TEXT" then some <|
      match on "flatten_json_output" false with
      | some false => [column "ml_generate_text_result" .json, column "ml_generate_text_status" .string]
      | some true => [column "ml_generate_text_llm_result" .string] ++
          (if settings.any (·.1 = "safety_settings") then [column "ml_generate_text_rai_result" .string] else []) ++
          (match on "ground_with_google_search" false with
            | some true => [column "ml_generate_text_grounding_result" .string]
            | some false => []
            | none => [hole "with ground_with_google_search TRUE: (\"ml_generate_text_grounding_result\", .string)"]) ++
          [column "ml_generate_text_status" .string]
      | none => [hole "the columns depend on the value of flatten_json_output"]
    else if fn = "ML.GENERATE_EMBEDDING" then some <|
      match on "flatten_json_output" true with
      | some false => [column "ml_generate_embedding_result" .json, column "ml_generate_embedding_status" .string]
      | some true => [column "ml_generate_embedding_result" (.array .float64),
          hole ("for a remote model, by its kind: text embedding and gemini-embedding-2: (\"ml_generate_embedding_statistics\", .json), (\"ml_generate_embedding_status\", .string); " ++
            "open models: (\"ml_generate_embedding_status\", .string); multimodalembedding@001: (\"ml_generate_embedding_status\", .string), and for images and videos also " ++
            "(\"ml_generate_embedding_start_sec\", .int64), (\"ml_generate_embedding_end_sec\", .int64); for PCA and autoencoders nothing, or (\"trial_id\", .int64) after hyperparameter tuning")]
      | none => [hole "the columns depend on the value of flatten_json_output"]
    else if fn = "ML.PREDICT" then some [hole "the columns the model adds"]
    else none

/-- 意味: `newColumnsRule` の述べる列。 -/
def newColumns : String → List (String × Option Bool) → Option (List String) := newColumnsRule.rule

/-- 意味: 関数が読む、入力の列の名前と、その根拠。 -/
def readColumnRule : Grounded (String → Option String) where
  rule fn := if fn = "ML.GENERATE_TEXT" then some "prompt" else if fn = "ML.GENERATE_EMBEDDING" then some "content" else none
  grounds := [.states "bigqueryml-syntax-generate-text#arguments", .states "bigqueryml-syntax-generate-embedding#arguments"]

/-- 意味: 関数が読む、入力の列の名前。 -/
def readColumn : String → Option String := readColumnRule.rule

/-- 意味: `VECTOR_SEARCH` の定数の引数と、その根拠。最初の `column_to_search` は、必ず、2 つの表の間に名前を付けずに渡す。検索の行を 1 つの値で渡す書き方の引数は、`valueOptionsRule`。 -/
def vectorOptionsRule : Grounded (List String) where
  rule := ["column_to_search", "query_column_to_search", "top_k", "distance_type", "options"]
  grounds := [.states "search_functions#vector_search"]

/-- 意味: `VECTOR_SEARCH` の定数の引数。 -/
def vectorOptions : List String := vectorOptionsRule.rule

/-- 意味: `VECTOR_SEARCH` で、検索の表の代わりに、検索の行を 1 つの値で渡す引数の名前。 -/
def queryValue : String := "query_value"

/-- 意味: 検索の行を 1 つの値（`query_value`）で渡す `VECTOR_SEARCH` の定数の引数と、その根拠。文字列でも探す検索の引数（`lexical_search_columns`、`lexical_search_query_value`）は、含まない。 -/
def valueOptionsRule : Grounded (List String) where
  rule := ["column_to_search", queryValue, "top_k", "distance_type", "options"]
  grounds := [.states "search_functions#vector_search"]

/-- 意味: 検索の行を 1 つの値で渡す `VECTOR_SEARCH` の定数の引数。 -/
def valueOptions : List String := valueOptionsRule.rule

/-- 意味: 定数の引数を、契約に書く順に並べたもの。`VECTOR_SEARCH` では、名前の無いものにも位置から名前を付け、参照文書の順にする。 -/
def ordered (fn : String) (consts : List (String × List Token)) : List (String × List Token) :=
  if fn = "VECTOR_SEARCH" then
    let all := if consts.any (·.1 = queryValue) then valueOptions else vectorOptions
    let named := (consts.zip (all ++ consts.map (·.1))).map fun (c, n) => if c.1 = "" then (n, c.2) else c
    all.flatMap (fun n => named.filter (·.1 = n)) ++ named.filter fun c => !all.contains c.1
  else consts

/-- 意味: 表関数の呼び出しの契約の書き出し。

* `fn` — 関数の名前
* `model` — 渡すモデル
* `tables` — 渡す表の数
* `consts` — 定数の引数の、名前（無ければ空文字列）と字句
* `written` — 大文字にした名前を、SQL に書かれたとおりに戻すもの -/
def tableText (written : String → String) (cut : List Token → List (List Token)) (fn : String) (model : Option String) (tables : Nat) (consts : List (String × List Token)) : String :=
  let consts := ordered fn consts
  let cs := consts.zipIdx.map fun (c, i) => constant written cut (if c.1 = "" then "constant argument " ++ toString (i + 1) else c.1) c.2
  let settings := cs.flatMap (·.fields)
  let read := match readColumn fn with
    | some c => (typeText .string, listText [c.quote])
    | none => (hole "types of the columns the function reads", listText [hole "their names"])
  let columns (i : Nat) := "[" ++ hole ("types of all columns of table " ++ toString (i + 1)) ++ "]"
  let form := match newColumns fn settings with
    | some new => ".rowwise " ++ listText [read.1] ++ " " ++ listText new
    | none =>
      if fn = "VECTOR_SEARCH" ∧ consts.any (·.1 = queryValue) then ".tables " ++ listText [columns 0] ++
        " [(\"base\", .struct [" ++ hole "names and types of all columns of table 1" ++ "]), (\"distance\", .float64)]"
      else if fn = "VECTOR_SEARCH" then ".tables " ++ listText [columns 0, columns 1] ++
        " [(\"query\", .struct [" ++ hole "names and types of all columns of table 2" ++ "]), (\"base\", .struct [" ++ hole "names and types of all columns of table 1" ++ "]), (\"distance\", .float64)]"
      else (if tables = 1 then ".table " ++ columns 0 else ".tables " ++ listText ((List.range tables).map columns)) ++ " [" ++ hole "names and types of all columns of the result" ++ "]"
  let deciding := if fn = "ML.GENERATE_TEXT" then ["flatten_json_output", "ground_with_google_search"] else if fn = "ML.GENERATE_EMBEDDING" then ["flatten_json_output"] else []
  let fixed := cs.zipIdx.flatMap fun (c, i) => (c.fields.filter (deciding.contains ·.1)).map fun f =>
    "⟨" ++ toString i ++ ", " ++ f.1.quote ++ ", " ++ (match f.2 with | some b => ".bool " ++ toString b | none => hole ("value of " ++ f.1)) ++ "⟩"
  -- tells the contracts of calls with other settings apart
  let variant := ", ".intercalate (cs.flatMap (·.said))
  contractText fn model variant
    [("form", form),
     ("inputs", if (newColumns fn settings).isSome then read.2 else if tables = 0 then "[]" else listText [hole "names of these columns, in the same order"]),
     ("consts", listText (cs.map (·.type))),
     ("options", if consts.all (·.1 = "") then "[]" else listText (consts.map (·.1.quote))),
     ("fixed", listText fixed)]

end Flowtract.GoogleSql.Tree.Template

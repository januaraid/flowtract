import Flowtract.Adapter.Read
import Flowtract.GoogleSql.Analyzer.Request
import Flowtract.GoogleSql.Resolved.Convert
import Flowtract.Schema.Import
import Flowtract.Old.Pipeline

/-!
# Flowtract.Translate.Model — the result of a translation and how it is written

A translation (`Flowtract.Translate.step`) ends, when it succeeds, with a `Translation`:
the target, its dependency closure in dependency order, for every node of the closure the
query of the formal model (`Flowtract.GoogleSql.Query`) with its output columns and the tables
it reads, the declared schemas of the external input tables, and the identification of
everything that took part. This file defines that value and the two forms in which it is
written:

* `Translation.toJson` — the document `flowtract-translate-output/2`;
* `Translation.render` — Lean source: the same model as declarations of a Lean module that
  imports the formal package (`--format lean`).

Both are computed from the `Translation` alone; the text is determined by it. Every
document says in its first statement that **no verification was performed or
established** (`verificationState`, `deliveredMessage`): a translation is a conversion of
SQL into the formal model, not a result about a requirement.

That the rendered Lean source elaborates to the model it was rendered from is not
proved; it is checked by building the rendering of the fixture. The rendered module
states the trust boundary of the translation (`trustStatements`) in its header comment and
carries the identification of what took part as a definition (`Translated.identity`), so
that a later step can read it from the compiled module and need not parse a comment.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (Json)
open Flowtract.GoogleSql (SqlType Value Query)

/-- 意味: 変換の答えの形式の名前。 -/
def outputFormat : String := "flowtract-translate-output/2"

/-- 意味: 変換の答えが、検証について述べること。決まった語 `none`: 検証は行っておらず、成立も
していない。 -/
def verificationState : String := "none"

/-- 意味: 解析器とのやりとり 1 回の識別。要求の識別名、入口、要求のバイト列の SHA-256、答えの
バイト列の SHA-256。 -/
structure Exchange where
  id : String
  entry : String
  requestSha256 : String
  responseSha256 : String
  deriving DecidableEq, Repr

/-- 意味: 変換したノード 1 つ。名前、コンパイル済みの定義の識別値、種別（成果物に書かれた語と、
論理ビューかどうか）、変換したクエリ、出力の列（名前と型、出力の順）、クエリが読むテーブルの名前。
加えて、変換のもとになったもの: 解析器の答えを読んだ解決済みの文と、その文を解析器に渡したときの
テーブルの宣言（宣言された入力と、それより前のノードの導出した列）。この 2 つは答えの文書には
書かず、変換の答えが意味保存の定理の前提を満たすこと（`Flowtract.Translate.step_translated`）を
述べるために持つ。 -/
structure NodeOut where
  name : String
  definitionDigest : String
  kind : String
  /-- Whether the node is a logical view: it holds its query and is evaluated when it is
  read (`Old.Pipeline.ClosureNode.view`). Otherwise the node is a table. -/
  view : Bool
  query : Query
  columns : List GoogleSql.Resolved.DerivedColumn
  reads : List String
  /-- The resolved statement the query was converted from (`GoogleSql.Resolved.read` of the decoded
  answer of the analyzer). Not written into the answer. -/
  stmt : GoogleSql.Resolved.QueryStmt
  /-- The tables the statement was analysed and converted against. Not written into the
  answer. -/
  tables : List Schema.Table
  deriving DecidableEq

/-- 意味: 変換に使った解析器とランタイムの識別（シェルが報告し、固定した値と一致したもの）。
`moduleSha256` は、実行ファイルに埋め込まれた機械語のもとになった WebAssembly のモジュールの
SHA-256 で、実行ファイルのビルドが、コンパイルしたそのバイト列から計算して記録した値である
（モジュールそのものは実行ファイルに入っていないので、実行時に計算し直す値ではない）。`machine` は、
その機械語がどの計算機のために作られたか。 -/
structure Bundle where
  /-- SHA-256 of the WebAssembly module the embedded machine code was compiled from, as the
  build of the executable recorded it. -/
  moduleSha256 : String
  descriptorSha256 : String
  identity : String
  abiVersion : Nat
  runtime : GoogleSql.Analyzer.Runtime
  /-- For which architecture, and with which CPU features, the embedded machine code was
  compiled. Judged by `Translate.step`; not written into the answer, which is the same on
  every machine. -/
  machine : GoogleSql.Analyzer.Machine
  deriving DecidableEq, Repr

/-- 意味: 成功した変換の結果。対象、依存の順に並べた依存閉包、ノードごとの形式モデルのクエリ、
閉包が読む外部入力テーブルの宣言されたスキーマ、解析器・設定・スキーマ・やりとりの識別、読み取りの
警告と外部の前提。検証結果ではない。 -/
structure Translation where
  framework : String
  target : String
  /-- The closure in dependency order (dependencies first). -/
  order : List String
  nodes : List NodeOut
  /-- The declared schemas of the external input tables the closure reads. -/
  sources : List Schema.Table
  bundle : Bundle
  settings : GoogleSql.Analyzer.Settings
  schemasSha256 : String
  /-- The artifact files that were read: option, file name, SHA-256. -/
  artifacts : List (String × String × String)
  exchanges : List Exchange
  /-- The warnings of the reading (code, subject, what to confirm). -/
  warnings : List Adapter.Warning
  /-- The outside premises of the reading (`Adapter.outsidePremises`). -/
  readingPremises : List String
  /-- Nodes outside the closure that are not supported nodes and were not analysed. -/
  notAnalysed : List (String × String × String)

/-- **The formal model a translation delivers**: the nodes of the closure in dependency
order, each a table (created by replacement with the result of its query) or a logical
view (its query, evaluated when it is read) — the argument of `Old.Pipeline.closureSem`.

意味: 変換が渡す形式モデル。依存の順に並べた閉包のノードで、それぞれ、テーブル（クエリの結果による
全件置換）か、論理ビュー（クエリの定義。参照されたときに評価される）である。 -/
def Translation.model (t : Translation) : List (String × Old.Pipeline.ClosureNode Query) :=
  t.nodes.map fun n =>
    (n.name, if n.view then .view n.query else .table (Old.Pipeline.NodeProgram.table n.query))

/-! ## Fixed texts -/

/-- **The first statement of every answer of a successful translation.** It begins with
the statement that the translation succeeded and that no verification was performed or
established.

意味: 成功した変換の答えの、最初の文。変換が成功したこと、検証は行っておらず成立もしていない
ことから始まる。 -/
def deliveredMessage (t : Translation) : String :=
  "TRANSLATION SUCCEEDED; NO VERIFICATION WAS PERFORMED OR ESTABLISHED. The compiled SQL of " ++
    t.target ++ " and of its dependency closure (" ++ toString t.nodes.length ++
    " node(s), " ++ toString t.sources.length ++
    " external input table(s)) was converted into the formal model. " ++
    "No proof goal was generated and no proof was checked. The schemas of the external input tables are the ones declared in Lean; that the real tables have them is an outside premise (outsidePremises). " ++
    "Exit code 0 of translate is not a verification result."

/-- What a translation rests on and cannot establish; stated in every answer. Each
statement says what is proved (with the name of the theorem) and what is trusted.

意味: 変換が拠って立ち、変換自身では確かめられないこと（信頼境界）。どの答えにも書く。各文は、
証明されていること（定理の名前つき）と、信頼していることを分けて述べる。 -/
def trustStatements : List String :=
  [ "The analyzer is a WebAssembly module that the Flowtract project builds from the published GoogleSQL source (identity.analyzer); it is not a product or a guarantee of the authors of GoogleSQL. That it resolves a statement as BigQuery does is assumed, not proved. An answer is matched with its request by the identifier of the request only: the answer repeats neither the SQL text nor the catalog. What is checked of its content: the tables the resolved statement scans are the tables the other entry point of the analyzer listed for the node, and every scanned column agrees with the catalog of the request. That the shell sent the bytes of each request and returned the bytes of the module's answer, the WebAssembly runtime and the operating system are trusted.",
    "The answer of the analyzer is decoded with the descriptor set of that build (Flowtract.Proto.decode) and read by rules that can be written back (Flowtract.GoogleSql.Resolved.read). Proved: the bytes are an encoding of the decoded message, and two inputs decoded to the same message carry the same content (Flowtract.Proto.decode_faithful); an accepted answer is exactly what the rules write back from what they read, an answer with any other field or value is refused, and two answers read as the same statement differ only in a fixed list of ignorable information (Flowtract.GoogleSql.Resolved.read_written, read_refuses_unwritten, read_determines). Trusted: that the specification of the encoding these theorems use is the protocol-buffer encoding, that the descriptor set describes the messages of the module, and the reason given for each kind of ignorable information (the list is in Flowtract.GoogleSql.Resolved.Read).",
    "The conversion of the resolved statement into the query of the formal model keeps the meaning (theorem Flowtract.GoogleSql.Resolved.convert_preserves) with respect to the meaning the specification gives to the resolved statement (Flowtract.GoogleSql.Resolved.sem). That this meaning is the meaning of GoogleSQL and of BigQuery is assumed, not proved; the pair of function name and signature number of the analyzer is read as the registered function of that name and signature (one entry per pair, proved: Flowtract.GoogleSql.Resolved.Examples.builtins_injective, Flowtract.GoogleSql.Resolved.builtinName_of_builtin), and that this is the function BigQuery runs is part of the same assumption.",
    "Only the query of each node was translated. That the framework creates the table of a node by replacing it with the result of that query, and a logical view with the query of its node, is the premise of the standard update statements (outsidePremises); the statements the framework sends are in no compiled artifact.",
    "Tables and logical views are different in the model (Flowtract.Old.Pipeline.closureSem): a table holds the result of its query from the moment its node is run; a logical view holds its query, nothing is evaluated when its node is run, and a node that reads the view evaluates the query of the view at that moment. A view target is translated only when every node of its closure is a view; what is said of it is said of its evaluation on the inputs of any moment of reference. Only a view whose query cannot fail (the exact fragment, Flowtract.Old.Pipeline.exactOut) is translated. Assumed, not proved, about how BigQuery evaluates a reader of such a view: it runs one statement with the query of the view in the place of the view; a successful run returns the rows of the query of the view followed by the reader (observed in a finite number of cases); and the run may fail when an expression of the reader fails on a row of the view with no filter of a view applied, also on a row the filter of the view drops, because the expressions of the one statement may be evaluated in any order (the model permits that failure: Flowtract.Old.Pipeline.withViews, Flowtract.Old.Pipeline.inlined_permitted), and in no other case. The resolved-statement side of Flowtract.Translate.step_sound treats views by the same definition, so that theorem does not check this assumption. A view whose query may fail, a view target whose closure contains a table, and a materialized view are refused.",
    "The schema of the table of a node of the closure is not declared: it is derived from the node's own translation (the names and types of its output columns, in output order, every column NULLABLE) and given to the analyzer for the statements of the later nodes. That the framework and BigQuery create the table with exactly these columns in this order is assumed, not proved.",
    "The composition over several nodes is proved for what this command delivers: every delivered translation satisfies the premises of the closure theorem, and each of its statements is the reading of the decoded answer this call was handed for the node (Flowtract.Translate.step_translated); so, on every database that conforms to the declared schemas, running the resolved statements in dependency order (a statement that creates a view evaluates nothing; a reader evaluates the view) permits exactly the outcomes of the delivered model (Flowtract.Translate.step_sound). These are statements about one call of the translation step; that the shell hands the same answers to every call of one run is trusted. That the framework and BigQuery run the statements of a closure in this way is assumed, not proved.",
    "The analyzer module is not compiled when this program starts. Its machine code was compiled from the module when the executable of Flowtract was built, by the compiler of the WebAssembly runtime, for the base instruction set of the architecture of the executable without any optional CPU feature, and is embedded in the executable (identity.analyzer.runtime.machineCode); the program loads only that embedded code, keeps no cache of compiled code and takes compiled code from no file, option, environment variable or network. The product is built without a WebAssembly compiler; that is a property of the build, looked at by a search of the executables for the names of the compiler, not proved and not checked at run time. Trusted, not proved and not checked at run time: that the embedded machine code is the correct compilation of the module (the compiler ran at build time, and its output is native code the program trusts as it trusts its own); that the SHA-256 reported for the module (identity.analyzer.moduleSha256) is the one of the bytes that were compiled (the build computes it from the bytes it compiles; the module itself is not in the executable and is not hashed at run time); that what the compiler recorded in the code about its own settings is true of the instructions; and the build that produced the executable. Checked by the runtime when the code is loaded: that the code records the same major version of the runtime (the runtime compares the major version only: that the compiler and the runtime that loads the code are the same exact release rests on the exact version requirements, the lock file and the build script of the build, not on a check at run time), the architecture and operating system of this program, and the fuel accounting, the WebAssembly features and the memory layout of the engine that runs it; and that the code is recorded as using no optional CPU feature the runtime asks the processor about (the runtime would accept the AArch64 settings sign_return_address, sign_return_address_all, sign_return_address_with_bkey and use_bti without asking). Checked by the program itself before it hands the code to the runtime, and by the build, from the record the compiler wrote into the code: that NaN canonicalization is recorded as on (the runtime does not compare that setting) and that every setting of the architecture, the four named ones included, is recorded as off; what the program reports about NaN canonicalization and CPU features to this translation step is read from that record, not from a constant. Code that fails one of these checks is not run. Not checked at run time: the bytes of the machine code themselves. Their SHA-256 is in no answer of this command, because it differs by target; the operation build-record of the executable prints it, computed from the bytes in the executable, and no expected value per target is pinned. That the answers of the analyzer do not depend on the architecture, on the operating system or on the settings of the compiler is not proved.",
    "The declared schemas of the external input tables (identity.schemasSha256) are read, as literals and without evaluating code of the project, from Lean modules that Flowtract had lake compile in this run: from a copy of the sources of the project and of the packages it names by a local path, taken when the run began and read a second time for comparison, in a build area of its own inside the project (.flowtract); nothing that the user or an earlier run compiled of them is used. The packages the project requires at a fixed revision are used as lake finds them, and so is the formal package of Flowtract, which, when the project names it by a local path, must consist of the compiled modules the tool was built with. Compiling runs lake, the Lean compiler and code of the project (its lakefile, and macros, elaborators and commands of its source files) with the rights of the caller, without a sandbox. Trusted, not proved: lake and the Lean compiler, that is, that the compiled modules are the compilation of the copied sources; the copying and its comparison; the packages at a fixed revision as they are found; the loading of the compiled modules and the reading of the declaration from them. The translation step itself is handed the declared schemas as a document and recomputes their digest; it does not see how they were obtained." ]

/-- **The outside premise that the compiled SQL can be run**: that the compiled SQL of the
closure is valid in the BigQuery environment in which the pipeline runs (syntax and
analysis) is confirmed outside. Stated in every answer of a translation and in every
verification report.

意味: コンパイル済み SQL が、パイプラインを実行する BigQuery の環境で（構文上・意味解析上）有効で
あることは、外部で確認する前提である、という文。変換のどの答えにも、検証のどの報告にも書く。 -/
def sqlValidityStatement : String :=
  "The compiled SQL of every node of the closure is valid in the BigQuery environment in which the pipeline runs (it parses and is analysed without error there). Flowtract ran nothing on BigQuery; that the analyzer module accepted the SQL is not that confirmation. Errors that depend on the input data are not part of this premise: they are part of the formal model."

/-- What the mode REQUIRED of the declared columns means for the proofs, in words; empty for
a table without such a column in the value model.

意味: 宣言のモード REQUIRED が証明の前提になっている列（値のモデルに残る列）を挙げ、実際のテーブルの列が
そのモードを持つことを外部で確認する必要があることを述べた文。そのような列が無ければ空。 -/
def requiredStatement (t : Schema.Table) : String :=
  let names := t.requiredNames
  if names.isEmpty then "" else
    " That " ++ ", ".intercalate names ++
      (if names.length == 1 then " holds" else " hold") ++
      " no NULL is a premise of every proof goal Flowtract generates from this model, taken from the declared mode REQUIRED: confirm that the column of the real table has the mode REQUIRED (an enforced constraint of BigQuery; PRIMARY KEY and other constraints that are not enforced are not such a premise)."

/-- The premise stated for one external input table.

意味: 外部入力テーブル 1 つについての、外部で確認する前提の文。 -/
def inputSchemaStatement (t : Schema.Table) : String :=
  "The table " ++ t.table ++
    " of the environment in which the pipeline runs has exactly the columns listed here, in this order, with these types and modes." ++ requiredStatement t ++
    " If the real table declares constraints BigQuery does not enforce (PRIMARY KEY, FOREIGN KEY), its data do not violate them: by the documentation of BigQuery a query over data that violate them may return incorrect results, which is outside the formal model." ++
    " Flowtract read no real table: the schema is the one declared in Lean."

/-- Why a declared column is not part of the model table.

意味: 宣言された列が、値のモデルのテーブルに入らない理由。 -/
def droppedReason (c : Schema.Column) : String :=
  if c.collation.isSome then "a column with a collation has no value semantics"
  else if c.mode = .repeated then "a REPEATED column has no value semantics"
  else "the type " ++ c.type.name ++ " has no value semantics"

/-! ## JSON -/

/-- 意味: 文字列を、JSON の文字列として書いたもの。引用符、逆斜線、制御文字（U+0000〜U+001F）を
すべてエスケープする。 -/
def quote (s : String) : String :=
  let hex (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  "\"" ++ String.join (s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c = '\n' then "\\n"
    else if c = '\r' then "\\r" else if c = '\t' then "\\t"
    else if c.toNat < 32 then
      "\\u00" ++ String.singleton (hex (c.toNat / 16)) ++ String.singleton (hex (c.toNat % 16))
    else String.singleton c) ++ "\""

mutual
/-- 意味: JSON の値を、1 行の文字として書いたもの。オブジェクトの項目は与えられた順。 -/
def renderJson : Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num t => t
  | .str s => quote s
  | .arr xs => "[" ++ renderItems xs ++ "]"
  | .obj fs => "{" ++ renderFields fs ++ "}"
def renderItems : List Json → String
  | [] => ""
  | [x] => renderJson x
  | x :: y :: xs => renderJson x ++ "," ++ renderItems (y :: xs)
def renderFields : List (String × Json) → String
  | [] => ""
  | [(k, v)] => quote k ++ ":" ++ renderJson v
  | (k, v) :: y :: xs => quote k ++ ":" ++ renderJson v ++ "," ++ renderFields (y :: xs)
end

/-! The same text with an accumulator: what is run. Written as above, every element copies the text
of all that follow it, which takes the time of the square of the length for a long document. -/

mutual
def renderTo (acc : String) : Json → String
  | .null => acc ++ "null"
  | .bool b => acc ++ if b then "true" else "false"
  | .num t => acc ++ t
  | .str s => acc ++ quote s
  | .arr xs => renderItemsTo (acc ++ "[") xs ++ "]"
  | .obj fs => renderFieldsTo (acc ++ "{") fs ++ "}"
def renderItemsTo (acc : String) : List Json → String
  | [] => acc
  | [x] => renderTo acc x
  | x :: y :: xs => renderItemsTo (renderTo acc x ++ ",") (y :: xs)
def renderFieldsTo (acc : String) : List (String × Json) → String
  | [] => acc
  | [(k, v)] => renderTo (acc ++ quote k ++ ":") v
  | (k, v) :: y :: xs => renderFieldsTo (renderTo (acc ++ quote k ++ ":") v ++ ",") (y :: xs)
end

mutual
theorem renderTo_eq (acc : String) : ∀ j : Json, renderTo acc j = acc ++ renderJson j
  | .null => by simp [renderTo, renderJson]
  | .bool b => by simp [renderTo, renderJson]
  | .num t => by simp [renderTo, renderJson]
  | .str s => by simp [renderTo, renderJson]
  | .arr xs => by simp [renderTo, renderJson, renderItemsTo_eq _ xs, String.append_assoc]
  | .obj fs => by simp [renderTo, renderJson, renderFieldsTo_eq _ fs, String.append_assoc]
theorem renderItemsTo_eq (acc : String) : ∀ xs : List Json, renderItemsTo acc xs = acc ++ renderItems xs
  | [] => by simp [renderItemsTo, renderItems]
  | [x] => by simp [renderItemsTo, renderItems, renderTo_eq acc x]
  | x :: y :: xs => by
    simp [renderItemsTo, renderItems, renderTo_eq acc x, renderItemsTo_eq _ (y :: xs), String.append_assoc]
theorem renderFieldsTo_eq (acc : String) :
    ∀ fs : List (String × Json), renderFieldsTo acc fs = acc ++ renderFields fs
  | [] => by simp [renderFieldsTo, renderFields]
  | [(k, v)] => by simp [renderFieldsTo, renderFields, renderTo_eq _ v, String.append_assoc]
  | (k, v) :: y :: xs => by
    simp [renderFieldsTo, renderFields, renderTo_eq _ v, renderFieldsTo_eq _ (y :: xs), String.append_assoc]
end

def renderFast (j : Json) : String := renderTo "" j

/-- 題名: 実行される高速な JSON の書き出しは、定義どおりの書き出しと等しい -/
@[csimp] theorem renderJson_eq_fast : @renderJson = @renderFast := by
  funext j; simp [renderFast, renderTo_eq]

def strs (xs : List String) : Json := .arr (xs.map Json.str)

def nat (n : Nat) : Json := .num (toString n)

/-- The name of a value type. -/
def typeName : SqlType → String
  | .bool => "BOOL"
  | .int64 => "INT64"

/-- A value as JSON: `null`, a boolean, or an INT64 value written as a text of decimal
digits (with a minus sign where needed). An INT64 value is never written as a JSON number:
a reader that takes JSON numbers for floating point loses digits beyond 2^53. The type of
the value is written beside it (the member `type` of a literal).

意味: 値を JSON で書いたもの。NULL は `null`、BOOL は真偽値、INT64 は 10 進の数字の文字列（負なら先頭に
`-`）。INT64 の値を JSON の数としては書かない（JSON の数を浮動小数点として読む利用者が、2^53 を超える桁を
失うため）。値の型は、その隣（定数の `type`）に書く。

例: `.lit .int64 (some (.int 0))` の値は `"0"`。 -/
def valueJson : Value → Json
  | none => .null
  | some (.bool b) => .bool b
  | some (.int i) => .str (toString i)

mutual
/-- 意味: 形式モデルの式を、JSON の値として書いたもの。列の参照は位置、定数は型と値、関数の
呼び出しは関数の名前・`SAFE.` かどうか・シグネチャ・引数。 -/
def exprJson : GoogleSql.Expr → Json
  | .col i => .obj [("kind", .str "column"), ("position", nat i)]
  | .lit t v => .obj [("kind", .str "literal"), ("type", .str (typeName t)), ("value", valueJson v)]
  | .call f sig args =>
    .obj [("kind", .str "call"), ("function", .str f.id), ("safe", .bool f.safe),
      ("parameterTypes", strs (sig.params.map typeName)), ("resultType", .str (typeName sig.ret)),
      ("arguments", .arr (exprsJson args))]
def exprsJson : List GoogleSql.Expr → List Json
  | [] => []
  | e :: es => exprJson e :: exprsJson es
end

/-- 意味: 形式モデルのクエリを、JSON の値として書いたもの。 -/
def queryJson (q : Query) : Json :=
  .obj [("source", .str q.source), ("select", .arr (exprsJson q.select)),
    ("filter", exprJson q.filter), ("orderBy", .arr (exprsJson q.orderBy)),
    ("limit", match q.limit with
      | some n => nat n
      | none => .null)]

def nodeJson (n : NodeOut) : Json :=
  .obj [("name", .str n.name), ("kind", .str n.kind),
    ("definitionDigest", .str n.definitionDigest),
    ("columns", .arr (n.columns.map fun c =>
      .obj [("name", .str c.name), ("type", .str (typeName c.type))])),
    ("reads", strs n.reads),
    ("query", queryJson n.query)]

/-- The columns of a declared table with their positions, as the model keeps or drops
them. -/
def sourceJson (t : Schema.Table) : Json :=
  let indexed := t.columns.zipIdx
  .obj [("table", .str t.table),
    ("columns", .arr (t.columns.map Schema.Column.toJson)),
    ("model", .arr (indexed.filterMap fun (c, i) =>
      match t.modelPos i with
      | some (p, s) =>
        some (.obj [("position", nat p), ("declaredPosition", nat i), ("name", .str c.name),
          ("type", .str (typeName s)), ("mode", .str c.mode.name)])
      | none => none)),
    ("dropped", .arr (indexed.filterMap fun (c, i) =>
      match t.modelPos i with
      | some _ => none
      | none =>
        some (.obj [("declaredPosition", nat i), ("name", .str c.name),
          ("type", .str c.type.name), ("reason", .str (droppedReason c))])))]

def runtimeJson (r : GoogleSql.Analyzer.Runtime) : Json :=
  .obj [("name", .str r.name), ("version", .str r.version), ("maxWasmStack", nat r.maxWasmStack),
    ("memoryLimit", nat r.memoryLimit), ("fuel", nat r.fuel),
    ("freshInstancePerCall", .bool r.freshInstancePerCall), ("machineCode", .str r.machineCode),
    ("nanCanonicalization", .bool r.nanCanonicalization)]

def settingsJson (s : GoogleSql.Analyzer.Settings) : Json :=
  .obj [("productMode", .str s.productMode), ("statementKinds", strs s.statementKinds),
    ("defaultTimeZone", .str s.defaultTimeZone), ("errorMessageMode", .str s.errorMessageMode),
    ("pruneUnusedColumns", .bool s.pruneUnusedColumns),
    ("preserveColumnAliases", .bool s.preserveColumnAliases),
    ("languageFeatures", strs s.features)]

/-- 意味: 成功した変換の答え（`flowtract-translate-output/2`）。項目は決まった順に書く。 -/
def Translation.toJson (t : Translation) : Json :=
  .obj [("schema", .str outputFormat),
    ("outcome", .str "delivered"),
    ("exit", nat 0),
    ("message", .str (deliveredMessage t)),
    ("verification", .str verificationState),
    ("framework", .str t.framework),
    ("target", .str t.target),
    ("order", strs t.order),
    ("nodes", .arr (t.nodes.map nodeJson)),
    ("sources", .arr (t.sources.map sourceJson)),
    ("identity", .obj
      [("analyzer", .obj
        [("moduleSha256", .str t.bundle.moduleSha256),
         ("descriptorSha256", .str t.bundle.descriptorSha256),
         ("abiVersion", nat t.bundle.abiVersion),
         ("identity", .str t.bundle.identity),
         ("runtime", runtimeJson t.bundle.runtime),
         ("settings", settingsJson t.settings)]),
       ("schemasSha256", .str t.schemasSha256),
       ("artifacts", .arr (t.artifacts.map fun a =>
         .obj [("option", .str a.1), ("name", .str a.2.1), ("sha256", .str a.2.2)])),
       ("requests", .arr (t.exchanges.map fun x =>
         .obj [("id", .str x.id), ("entry", .str x.entry), ("requestSha256", .str x.requestSha256),
           ("responseSha256", .str x.responseSha256)]))]),
    ("outsidePremises", .arr
      (t.readingPremises.map (fun p => .obj [("kind", .str "statement"), ("text", .str p)]) ++
        [.obj [("kind", .str "sqlValidity"), ("text", .str sqlValidityStatement)]] ++
        t.sources.map fun s =>
          .obj [("kind", .str "inputSchema"), ("table", .str s.table),
            ("columns", .arr (s.columns.map Schema.Column.toJson)),
            ("text", .str (inputSchemaStatement s))])),
    ("trustBoundary", strs trustStatements),
    ("warnings", .arr (t.warnings.map fun w =>
      .obj [("code", .str w.code), ("subject", .str w.subject), ("confirm", .str w.confirm)])),
    ("notAnalysed", .arr (t.notAnalysed.map fun f =>
      .obj [("node", .str f.1), ("feature", .str f.2.1), ("declared", .str f.2.2)]))]

/-! ## Lean source -/

open Flowtract.Schema (leanStr)

def typeLean : SqlType → String
  | .bool => ".bool"
  | .int64 => ".int64"

def valueLean : Value → String
  | none => "Value.null"
  | some (.bool b) => "(Value.bool " ++ (if b then "true" else "false") ++ ")"
  | some (.int i) => "(Value.int (" ++ toString i ++ "))"

mutual
/-- 意味: 形式モデルの式を、Lean の式として書いたもの。 -/
def exprLean : GoogleSql.Expr → String
  | .col i => "(.col " ++ toString i ++ ")"
  | .lit t v => "(.lit " ++ typeLean t ++ " " ++ valueLean v ++ ")"
  | .call f sig args =>
    "(.call ⟨" ++ leanStr f.id ++ ", " ++ (if f.safe then "true" else "false") ++ "⟩ ⟨[" ++
      ", ".intercalate (sig.params.map typeLean) ++ "], " ++ typeLean sig.ret ++ "⟩ [" ++
      exprsLean args ++ "])"
def exprsLean : List GoogleSql.Expr → String
  | [] => ""
  | [e] => exprLean e
  | e :: f :: es => exprLean e ++ ", " ++ exprsLean (f :: es)
end

/-- 意味: 形式モデルのクエリを、Lean の構造体の式として書いたもの。 -/
def queryLean (q : Query) : String :=
  "{ source := " ++ leanStr q.source ++ "\n        select := [" ++ exprsLean q.select ++
    "]\n        filter := " ++ exprLean q.filter ++
    (if q.orderBy.isEmpty then "" else "\n        orderBy := [" ++ exprsLean q.orderBy ++ "]") ++
    (match q.limit with
      | some n => "\n        limit := some " ++ toString n
      | none => "") ++ " }"

/-- A text inside a Lean comment: the comment delimiters cannot occur in it. -/
def commentSafe (s : String) : String :=
  String.ofList (s.toList.map fun c => if c = '-' || c = '/' then ' ' else c)

/-- 意味: 成功した変換の結果を、形式パッケージを読み込む Lean のモジュールのソースとして書いたもの。
対象の名前、外部入力テーブルの宣言、依存の順に並べたノードとその形式モデルのクエリ、出力の列の
名前、変換に関わったものの識別（定義 `identity`）を、名前空間 `Translated` の定義として書く。冒頭の
注記は、検証を行っていないことと、変換が拠って立つ信頼境界（`trustStatements`）を述べる。 -/
def Translation.render (t : Translation) : String :=
  "import Flowtract.Old.Pipeline\nimport Flowtract.Schema\n\n" ++
  "/-!\nWritten by `flowtract translate`. NO VERIFICATION WAS PERFORMED OR ESTABLISHED.\n\n" ++
  "The formal model of the compiled SQL of the target below and of its dependency closure:\n" ++
  "one query (`Flowtract.GoogleSql.Query`) per node, in dependency order, each node a table or a\n" ++
  "logical view (`Flowtract.Old.Pipeline.ClosureNode`), and the declared schemas of the external\n" ++
  "input tables. A column of a query is a position in the model table of its\n" ++
  "source (`Flowtract.Schema.Table.modelSchema`). This file states no requirement and proves\n" ++
  "nothing. What took part in the translation is identified by the definitions at the end\n" ++
  "(`identity`).\n\n" ++
  "What this translation rests on and cannot establish:\n\n" ++
  String.join (trustStatements.map fun x => "* " ++ commentSafe x ++ "\n") ++
  "* " ++ commentSafe "The schemas of the external input tables are the ones declared in Lean (`inputs`); that the real tables have them is an outside premise." ++ "\n" ++
  "-/\n\n" ++
  "namespace Translated\n\nopen Flowtract Flowtract.GoogleSql\n\n" ++
  "/-- The target of the translation. -/\ndef target : String := " ++ leanStr t.target ++ "\n\n" ++
  "/-- The declared schemas of the external input tables the closure reads. -/\n" ++
  "def inputs : List Schema.Table := [" ++
  (if t.sources.isEmpty then "" else "\n" ++ ",\n".intercalate (t.sources.map Schema.Table.lean)) ++
  " ]\n\n" ++
  "/-- The nodes of the closure in dependency order, each with its query: a table (replaced\n" ++
  "by the result of the query when the node is run) or a logical view (the query, evaluated\n" ++
  "when the view is read). The argument of `Old.Pipeline.closureSem`. -/\n" ++
  "def nodes : List (String × Old.Pipeline.ClosureNode Query) := [" ++
  (if t.nodes.isEmpty then "" else "\n" ++ ",\n".intercalate (t.nodes.map fun n =>
    "  (" ++ leanStr n.name ++ ",\n    " ++
      (if n.view then "Old.Pipeline.ClosureNode.view"
        else "Old.Pipeline.ClosureNode.table <| Old.Pipeline.NodeProgram.table") ++
      "\n      " ++ queryLean n.query ++ ")")) ++
  " ]\n\n" ++
  "/-- The output column names of every node, in output order. -/\n" ++
  "def columnNames : List (String × List String) := [" ++
  (if t.nodes.isEmpty then "" else "\n" ++ ",\n".intercalate (t.nodes.map fun n =>
    "  (" ++ leanStr n.name ++ ", [" ++ ", ".intercalate (n.columns.map (leanStr ·.name)) ++ "])")) ++
  " ]\n\n" ++
  "/-- What took part in the translation, by content (SHA-256 in lower-case hexadecimal):\n" ++
  "the analyzer module, its descriptor set and its identity text, the declared schemas, the\n" ++
  "artifact files that were read (option, name, digest), the compiled definition of every\n" ++
  "node (name, digest) and every exchange with the analyzer (request, entry point, digest of\n" ++
  "the request, digest of the answer). -/\n" ++
  "structure Identity where\n" ++
  "  analyzerModuleSha256 : String\n  descriptorSha256 : String\n  analyzerIdentity : String\n" ++
  "  analyzerAbiVersion : Nat\n  schemasSha256 : String\n" ++
  "  artifacts : List (String × String × String)\n  definitions : List (String × String)\n" ++
  "  requests : List (String × String × String × String)\n\n" ++
  "/-- The identification of this translation. -/\n" ++
  "def identity : Identity :=\n" ++
  "  { analyzerModuleSha256 := " ++ leanStr t.bundle.moduleSha256 ++ "\n" ++
  "    descriptorSha256 := " ++ leanStr t.bundle.descriptorSha256 ++ "\n" ++
  "    analyzerIdentity := " ++ leanStr t.bundle.identity ++ "\n" ++
  "    analyzerAbiVersion := " ++ toString t.bundle.abiVersion ++ "\n" ++
  "    schemasSha256 := " ++ leanStr t.schemasSha256 ++ "\n" ++
  "    artifacts := [" ++ ", ".intercalate (t.artifacts.map fun a =>
    "(" ++ leanStr a.1 ++ ", " ++ leanStr a.2.1 ++ ", " ++ leanStr a.2.2 ++ ")") ++ "]\n" ++
  "    definitions := [" ++ ", ".intercalate (t.nodes.map fun n =>
    "(" ++ leanStr n.name ++ ", " ++ leanStr n.definitionDigest ++ ")") ++ "]\n" ++
  "    requests := [" ++ ", ".intercalate (t.exchanges.map fun x =>
    "(" ++ leanStr x.id ++ ", " ++ leanStr x.entry ++ ", " ++ leanStr x.requestSha256 ++ ", " ++
      leanStr x.responseSha256 ++ ")") ++ "] }\n\nend Translated\n"

end Flowtract.Translate

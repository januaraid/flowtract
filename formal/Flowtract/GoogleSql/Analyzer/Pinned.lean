/-!
# Flowtract.GoogleSql.Analyzer.Pinned — the one analyzer build and its settings

Flowtract analyses GoogleSQL with **one** build of the GoogleSQL analyzer: a WebAssembly
module that this project builds from the official GoogleSQL source (directory `analyzer/`
of the repository), together with the descriptor set of the protocol buffers that module
speaks. This file is the **only place** that says which build that is and with which
settings it is asked. A translation is made only with exactly this build, runtime and
settings (`Flowtract.Translate.step` compares what the shell reports with the values
here and ends with a failure of the tool, exit code 5, on any difference).

What is here:

* `pinned` — the SHA-256 of the module and of the descriptor set, the version of the
  module interface, and the identity text the module itself returns (`ft_identity`): the
  GoogleSQL tag and commit, the digests of the patches, of the bridge sources and of the
  embedded time-zone data. **To move to another build, change `pinned` and nothing
  else**; everything below it is independent of the build as long as the enum names of
  the settings exist in the new descriptor set (a name that does not exist makes every
  request unencodable: failure, exit code 5).
* `pinnedRuntime` — the WebAssembly runtime and the limits under which the module runs,
  and how the machine code that runs is made: compiled from the module when the
  executable is built and embedded in it (`precompiledEmbedded`), never compiled when the
  program starts and never read from a file.
* `pinnedMachines` — for which architectures that machine code may be compiled, and which
  CPU features beyond the base instruction set of the architecture it may use (none).
* `settings` — the settings of every request: product mode, the language features as an
  explicit list of names, the statement kinds, and the analyzer options that are set
  explicitly because their defaults differ between the C++ and the protocol-buffer side.

These values are content of the formal specification: they are in the closure of
`Flowtract.Translate.step`, so a change of any of them changes the semantics digest
(`Flowtract.SemanticsDigest`) once that digest is computed.

What this file does **not** say: that the module is correct, that it is what Google
ships, or that it analyses as BigQuery does. It is our own build of the published source;
its correctness is a trust boundary (`Flowtract.TrustBoundary`).
-/

namespace Flowtract.GoogleSql.Analyzer

/-- 意味: 解析器のビルド 1 つの識別。モジュール（WebAssembly）の SHA-256、記述子集合の SHA-256、
モジュールのインターフェースの版、モジュール自身が答える識別の文（GoogleSQL のタグとコミット、
パッチ・ブリッジ・タイムゾーンデータの識別値など）。 -/
structure Pinned where
  moduleSha256 : String
  descriptorSha256 : String
  abiVersion : Nat
  /-- The text `ft_identity` returns, verbatim. -/
  identity : String
  deriving DecidableEq, Repr

/-- The lines of the identity text of the pinned build (`ft_identity`), in order. -/
def pinnedIdentityLines : List String :=
  ["flowtract_analyzer_abi=2",
   "googlesql_tag=2026.12.2",
   "googlesql_commit=2222014a4f44d99f2e2029f7fc315329ba451efd",
   "patches_sha256=f7954b7f4a4924bfe81b9d4849e2b5c873096ab5d6805733cd059f510f8f0ef2",
   "bridge_sources_sha256=9a778402ade6844060b2cda08e5c05b653939f7c78e02e309f074000d8480e1b",
   "tzdata_version=2026f",
   "tzdata_source_sha256=01b4a91cec5167ed48c11e8ab78f2048cead78ce94b0cafcad0ae8c5a3044d3d",
   "tzcode_source_sha256=5a18da01393679ef2559214dc687563f7f3d05691f6f58b7fbc0166f3e796cd6",
   "tzdata_content_sha256=035a798fa3e27bb770b385b24385dfe1db8cec943664454847a60f797320ccc2",
   "tzdata_zone_count=598",
   "emsdk_version=7.0.5",
   "target=wasm32-emscripten",
   "fold_literal_cast=true",
   "builtin_default_timezone=America/Los_Angeles"]

/-- **The pinned analyzer build.** The only place where its digests are written.

意味: Flowtract が使う、ただ 1 つの解析器のビルド。識別値を書くのはここだけである。 -/
def pinned : Pinned :=
  { moduleSha256 := "30f618f40096d3839104fb9cecd6858acf3e04883d8cb0f519a4ddf8341ab01b"
    descriptorSha256 := "80ced3f9ea0c45175f785d9e356fa305e4c65d8264d5229e3c6b5c312b53b724"
    abiVersion := 2
    identity := String.join (pinnedIdentityLines.map (· ++ "\n")) }

/-- 意味: モジュールを実行する WebAssembly ランタイムと、その設定。ランタイムの名前と版、スタックの
上限（バイト）、メモリの上限（バイト）、1 回の呼び出しの燃料の上限、呼び出しごとに新しい
インスタンスを作ること、実行する機械語の作り方（`machineCode`）、NaN を正規化すること。 -/
structure Runtime where
  name : String
  version : String
  maxWasmStack : Nat
  memoryLimit : Nat
  fuel : Nat
  freshInstancePerCall : Bool
  /-- How the machine code that runs was made, as the shell reports it (a fixed word). -/
  machineCode : String
  nanCanonicalization : Bool
  deriving DecidableEq, Repr

/-- **The one way the machine code of the analyzer is made**: the WebAssembly module is
compiled to machine code *when the executable of Flowtract is built*, by the compiler of
the pinned runtime, for the architecture and operating system of that executable, and the
result is embedded in the executable. At run time only that embedded code is loaded.
The program does not compile the module when it starts, keeps no cache of compiled code
in the environment of the user, and takes compiled code from no file, option, environment
variable or network.

This is the word the shell reports for that scheme; it is what the shell is built to do,
not something measured at run time (the trust statement is in `Flowtract.TrustBoundary`).

意味: 解析器の機械語の、ただ 1 つの作り方を表す語。WebAssembly のモジュールは、Flowtract の
実行ファイルをビルドするときに、固定したランタイムのコンパイラで機械語にコンパイルされ、その結果が
実行ファイルに埋め込まれる。実行時には、その埋め込まれた機械語だけを読み込む。起動のたびに
コンパイルすることはなく、利用者の環境にコンパイル結果のキャッシュを置くこともなく、ファイル、
オプション、環境変数、ネットワークからコンパイル済みのコードを受け取ることもない。 -/
def precompiledEmbedded : String := "precompiled-embedded"

/-- 意味: 埋め込まれた機械語が、どの計算機のために作られたか。アーキテクチャの名前と、その
アーキテクチャの基本の命令セットのほかに機械語が使ってよい CPU の機能の一覧。 -/
structure Machine where
  /-- The architecture the machine code was compiled for (`x86_64`, `aarch64`). -/
  architecture : String
  /-- The CPU features beyond the base instruction set of the architecture that the
  machine code may use: the settings of the architecture that the compiler recorded as
  on in the code, as the shell read them there. -/
  cpuFeatures : List String
  deriving DecidableEq, Repr

/-- **The pinned machines.** The machine code of the analyzer is compiled for the base
instruction set of its architecture only: x86-64 as every x86-64 processor has it (with
SSE2, which the architecture includes), AArch64 as every ARMv8-A processor has it. No
optional CPU feature is used on either (no SSE3 to SSE4.2, AVX, FMA, BMI, POPCNT or LZCNT;
no LSE, pointer authentication or other extension), so that the code does not depend on
the processor of the machine that built the executable, and runs on every processor the
operating systems Flowtract supports run on. An executable whose machine code was
compiled for another architecture, or to use any optional feature, is not the pinned one.

The list names architectures, not operating systems: the same baseline holds on every
operating system of an architecture.

意味: 固定した計算機の種類。解析器の機械語は、アーキテクチャの基本の命令セットだけを使うように
コンパイルする（x86-64 は SSE2 まで、AArch64 は ARMv8-A の基本）。CPU の追加の機能は、どちらでも
1 つも使わない。したがって、機械語は、実行ファイルをビルドした計算機の CPU に依らない。 -/
def pinnedMachines : List Machine :=
  [ { architecture := "x86_64", cpuFeatures := [] },
    { architecture := "aarch64", cpuFeatures := [] } ]

/-- **The pinned runtime settings.**

* Stack 8 MiB: with the runtime's default (512 KiB) a sum of 300 terms already ends in a
  trap; with 8 MiB a sum of 3,000 terms is analysed (measured on one machine, x86-64
  Windows; the depth a stack size allows is not the same on every architecture, so a deeply
  nested statement can be analysed on one machine and end in a trap — exit code 5, never
  a wrong answer — on another).
* Memory 1 GiB: the measured peak was about 100 MB (the module itself declares a maximum
  of 2 GiB).
* Fuel 100,000,000,000 units per call: an ordinary call used 20 to 160 million units, a
  statement with 10,000 select columns 22.8 thousand million. Fuel, not time, limits a
  call, so that the limit does not depend on the speed of the machine.
* A fresh instance per call and NaN canonicalization: no state is carried from one
  statement to the next, and no machine-dependent NaN bit pattern can reach an answer.
* Machine code compiled when the executable is built and embedded in it
  (`precompiledEmbedded`): the only native code of the module that is ever loaded is the
  code the build of the executable itself produced. Until E4.5 the module was compiled at
  every start of the program (about three seconds and about 0.9 GiB of memory on one
  machine); the limits and every other setting are unchanged by that.

意味: 固定したランタイムの設定。スタック 8 MiB、メモリ 1 GiB、1 回の呼び出しの燃料 1000 億単位、
呼び出しごとに新しいインスタンス、機械語は実行ファイルのビルドのときにコンパイルして埋め込んだもの、
NaN の正規化あり。値の根拠は上のとおり（1 台の計算機での測定であり、保証ではない）。 -/
def pinnedRuntime : Runtime :=
  { name := "wasmtime"
    version := "51.0.1"
    maxWasmStack := 8388608
    memoryLimit := 1073741824
    fuel := 100000000000
    freshInstancePerCall := true
    machineCode := precompiledEmbedded
    nanCanonicalization := true }

/-- 意味: 解析器への要求の設定。製品モード、有効にする言語機能（名前の一覧）、引用符なしでは名前として使えない語、受け付ける文の種類、
既定のタイムゾーン、誤りの文の形式、使わない列を落とすかどうか、列の別名を保つかどうか。どれも
要求に明示して書く（既定値に頼らない）。 -/
structure Settings where
  productMode : String
  features : List String
  reservedKeywords : List String
  statementKinds : List String
  defaultTimeZone : String
  errorMessageMode : String
  pruneUnusedColumns : Bool
  preserveColumnAliases : Bool
  deriving DecidableEq, Repr

/-- The language features that are enabled, by their names in `googlesql.LanguageFeature`.
The list is the one the investigation of the analyzer and its self-test used
(`analyzer/selftest/selftest.json`, there as enum numbers), written out, without one: 260 features. Left out is
`FEATURE_ENFORCE_MICROS_MODE_IN_INTERVAL_TYPE`, with which the analyzer refuses more than six digits after the point of a second where it reads an INTERVAL, as a
literal (`resolver_expr.cc`) or by a CAST (`cast.cc`), its only two uses; BigQuery reads and keeps seven to nine digits (observed December 2026). It is
a setting of the analyzer, not a statement about BigQuery: which features BigQuery has
enabled is not published as such a list, and the agreement of this setting with BigQuery is
part of the trust boundary. A feature being enabled never makes a construct verifiable:
what the analyzer accepts and the conversion has no rule for is refused. -/
def languageFeatures : List String :=
  [
    "FEATURE_ANALYTIC_FUNCTIONS", "FEATURE_TABLESAMPLE", "FEATURE_TIMESTAMP_NANOS",
    "FEATURE_TIMESTAMP_PICOS", "FEATURE_PARSE_TIMESTAMP_WITH_PRECISION_AND_TIMEZONE",
    "FEATURE_HINTS_WITH_IMPLICIT_TRUE", "FEATURE_DML_UPDATE_WITH_JOIN",
    "FEATURE_TABLE_VALUED_FUNCTIONS", "FEATURE_CREATE_AGGREGATE_FUNCTION",
    "FEATURE_CREATE_TABLE_FUNCTION", "FEATURE_GROUP_BY_ROLLUP", "FEATURE_TEMPLATE_FUNCTIONS",
    "FEATURE_CREATE_TABLE_PARTITION_BY", "FEATURE_CREATE_TABLE_CLUSTER_BY",
    "FEATURE_NUMERIC_TYPE", "FEATURE_CREATE_TABLE_NOT_NULL",
    "FEATURE_CREATE_TABLE_FIELD_ANNOTATIONS", "FEATURE_CREATE_TABLE_AS_SELECT_COLUMN_LIST",
    "FEATURE_TABLESAMPLE_FROM_TABLE_VALUED_FUNCTIONS", "FEATURE_ENCRYPTION",
    "FEATURE_ANONYMIZATION_CASE_INSENSITIVE_OPTIONS", "FEATURE_VECTOR_SEARCH_TVF",
    "FEATURE_AGGREGATION_THRESHOLD", "FEATURE_GEOGRAPHY",
    "FEATURE_STRATIFIED_RESERVOIR_TABLESAMPLE", "FEATURE_FOREIGN_KEYS",
    "FEATURE_BETWEEN_UINT64_INT64", "FEATURE_CHECK_CONSTRAINT",
    "FEATURE_PARAMETERS_IN_GRANTEE_LIST", "FEATURE_NAMED_ARGUMENTS",
    "FEATURE_ALLOW_LEGACY_ROW_ACCESS_POLICY_SYNTAX",
    "FEATURE_CREATE_MATERIALIZED_VIEW_PARTITION_BY",
    "FEATURE_CREATE_MATERIALIZED_VIEW_CLUSTER_BY",
    "FEATURE_CREATE_EXTERNAL_TABLE_WITH_TABLE_ELEMENT_LIST", "FEATURE_UNENFORCED_PRIMARY_KEYS",
    "FEATURE_BIGNUMERIC_TYPE", "FEATURE_EXTENDED_TYPES", "FEATURE_JSON_TYPE",
    "FEATURE_ENABLE_CONSTANT_EXPRESSION_IN_JSON_PATH", "FEATURE_JSON_ARRAY_FUNCTIONS",
    "FEATURE_JSON_VALUE_EXTRACTION_FUNCTIONS", "FEATURE_JSON_LAX_VALUE_EXTRACTION_FUNCTIONS",
    "FEATURE_JSON_CONSTRUCTOR_FUNCTIONS", "FEATURE_JSON_MUTATOR_FUNCTIONS",
    "FEATURE_JSON_QUERY_LAX", "FEATURE_JSON_CONTAINS_FUNCTION", "FEATURE_JSON_KEYS_FUNCTION",
    "FEATURE_JSON_FLATTEN_FUNCTION", "FEATURE_INTERVAL_TYPE", "FEATURE_EXTRACT_ONEOF_CASE",
    "FEATURE_TOKENIZED_SEARCH", "FEATURE_PARAMETERIZED_TYPES", "FEATURE_CREATE_TABLE_LIKE",
    "FEATURE_CREATE_VIEW_WITH_COLUMN_LIST", "FEATURE_ALTER_VIEWS_ALTER_COLUMN_SET_OPTIONS",
    "FEATURE_CREATE_SNAPSHOT_TABLE", "FEATURE_FUNCTION_ARGUMENTS_WITH_DEFAULTS",
    "FEATURE_CREATE_EXTERNAL_TABLE_WITH_CONNECTION", "FEATURE_CREATE_TABLE_COPY",
    "FEATURE_ALTER_TABLE_RENAME_COLUMN", "FEATURE_ALTER_COLUMN_SET_DATA_TYPE", "FEATURE_CREATE_TABLE_CLONE",
    "FEATURE_ALLOW_MISSING_PATH_EXPRESSION_IN_ALTER_DDL",
    "FEATURE_TIME_BUCKET_FUNCTIONS", "FEATURE_RANGE_TYPE", "FEATURE_ROUND_WITH_ROUNDING_MODE",
    "FEATURE_CBRT_FUNCTIONS", "FEATURE_CREATE_TABLE_WITH_CONNECTION",
    "FEATURE_CREATE_MATERIALIZED_VIEW_AS_REPLICA_OF", "FEATURE_PIPES",
    "FEATURE_PIPE_STATIC_DESCRIBE", "FEATURE_PIPE_ASSERT", "FEATURE_PIPE_IF", "FEATURE_PIPE_FORK",
    "FEATURE_PIPE_TEE", "FEATURE_PIPE_WITH", "FEATURE_PIPE_EXPORT_DATA",
    "FEATURE_PIPE_CREATE_TABLE", "FEATURE_PIPE_INSERT", "FEATURE_PIPE_FINISH",
    "FEATURE_GENERATED_BY_DEFAULT",
    "FEATURE_ALTER_COLUMN_DROP_GENERATED", "FEATURE_ALTER_COLUMN_SET_GENERATED_AS_IDENTITY",
    "FEATURE_IDENTITY_COLUMNS", "FEATURE_EXTERNAL_SCHEMA_DDL",
    "FEATURE_TEMPLATED_SQL_FUNCTION_RESOLVE_WITH_TYPED_ARGS", "FEATURE_JSON_SUBFIELDS_WITH_SET",
    "FEATURE_JSON_TYPE_COMPARISON", "FEATURE_CAST_TO_JSON_TYPE",
    "FEATURE_JSON_TYPE_COMPARISON_COERCION", "FEATURE_TIMESTAMP_FROM_UNIX_FUNCTIONS_WITH_UINT64",
    "FEATURE_PROCEDURES_IN_MODULES", "FEATURE_TOP_LEVEL_TABLE_STATEMENTS",
    "FEATURE_ENABLE_ALTER_TABLE_ADD_COLUMN_GENERATED_EXPR", "FEATURE_VIEWS_IN_MODULES",
    "FEATURE_FPE_NEW_KEYSET", "FEATURE_JSON_EXISTS_FUNCTIONS", "FEATURE_BIT_CAST_BYTES_FUNCTIONS",
    "FEATURE_CAST_OPERATORS", "FEATURE_JSONPATH_WILDCARDS_AND_DESCENDANT",
    "FEATURE_ORDER_BY_COLLATE", "FEATURE_WITH_ON_SUBQUERY", "FEATURE_SELECT_STAR_EXCEPT_REPLACE",
    "FEATURE_ORDER_BY_IN_AGGREGATE", "FEATURE_CAST_DIFFERENT_ARRAY_TYPES",
    "FEATURE_ARRAY_EQUALITY", "FEATURE_LIMIT_IN_AGGREGATE", "FEATURE_HAVING_IN_AGGREGATE",
    "FEATURE_NULL_HANDLING_MODIFIER_IN_ANALYTIC", "FEATURE_NULL_HANDLING_MODIFIER_IN_AGGREGATE",
    "FEATURE_FOR_SYSTEM_TIME_AS_OF", "FEATURE_CIVIL_TIME", "FEATURE_SAFE_FUNCTION_CALL",
    "FEATURE_GROUP_BY_STRUCT", "FEATURE_PROTO_EXTENSIONS_WITH_NEW", "FEATURE_GROUP_BY_ARRAY",
    "FEATURE_PROTO_EXTENSIONS_WITH_SET", "FEATURE_CORRELATED_REFS_IN_NESTED_DML",
    "FEATURE_WEEK_WITH_WEEKDAY", "FEATURE_ARRAY_ELEMENTS_WITH_SET",
    "FEATURE_NESTED_UPDATE_DELETE_WITH_OFFSET", "FEATURE_GENERATED_COLUMNS",
    "FEATURE_PROTO_DEFAULT_IF_NULL", "FEATURE_EXTRACT_FROM_PROTO", "FEATURE_ARRAY_ORDERING",
    "FEATURE_OMIT_INSERT_COLUMN_LIST", "FEATURE_IGNORE_PROTO3_USE_DEFAULTS",
    "FEATURE_REPLACE_FIELDS", "FEATURE_NULLS_FIRST_LAST_IN_ORDER_BY",
    "FEATURE_ALLOW_DASHES_IN_TABLE_NAME", "FEATURE_CONCAT_MIXED_TYPES", "FEATURE_WITH_RECURSIVE",
    "FEATURE_PROTO_MAPS", "FEATURE_ENUM_VALUE_DESCRIPTOR_PROTO", "FEATURE_DECIMAL_ALIAS",
    "FEATURE_UNNEST_AND_FLATTEN_ARRAYS", "FEATURE_ALLOW_CONSECUTIVE_ON",
    "FEATURE_ALLOW_REGEXP_EXTRACT_OPTIONALS", "FEATURE_DATE_TIME_CONSTRUCTORS",
    "FEATURE_DATE_ARITHMETICS", "FEATURE_ADDITIONAL_STRING_FUNCTIONS",
    "FEATURE_EXTENDED_DATE_TIME_SIGNATURES", "FEATURE_EXTENDED_GEOGRAPHY_PARSERS",
    "FEATURE_INLINE_LAMBDA_ARGUMENT", "FEATURE_PIVOT", "FEATURE_ANNOTATION_FRAMEWORK",
    "FEATURE_IS_DISTINCT", "FEATURE_FORMAT_IN_CAST", "FEATURE_UNPIVOT", "FEATURE_DML_RETURNING",
    "FEATURE_FILTER_FIELDS", "FEATURE_QUALIFY", "FEATURE_REPEAT", "FEATURE_COLUMN_DEFAULT_VALUE",
    "FEATURE_FOR_IN", "FEATURE_KLL_WEIGHTS", "FEATURE_LIKE_ANY_SOME_ALL", "FEATURE_CASE_STMT",
    "FEATURE_ALLOW_SLASH_PATHS", "FEATURE_TYPEOF_FUNCTION", "FEATURE_SCRIPT_LABEL",
    "FEATURE_REMOTE_FUNCTION", "FEATURE_ANY_STRING_TEMPLATED_ARGUMENT",
    "FEATURE_ARRAY_GREATEST_LEAST", "FEATURE_BRACED_PROTO_CONSTRUCTORS",
    "FEATURE_WITH_EXPRESSION", "FEATURE_BARE_ARRAY_ACCESS", "FEATURE_ARRAY_AGGREGATION_FUNCTIONS",
    "FEATURE_ARRAY_FIND_FUNCTIONS", "FEATURE_SAFE_FUNCTION_CALL_WITH_LAMBDA_ARGS",
    "FEATURE_SQL_GRAPH", "FEATURE_SQL_GRAPH_ADVANCED_QUERY",
    "FEATURE_SQL_GRAPH_EXPOSE_GRAPH_ELEMENT", "FEATURE_SQL_GRAPH_BOUNDED_PATH_QUANTIFICATION",
    "FEATURE_SQL_GRAPH_UNBOUNDED_PATH_QUANTIFICATION", "FEATURE_SQL_GRAPH_RETURN_EXTENSIONS",
    "FEATURE_SQL_GRAPH_PATH_TYPE", "FEATURE_GROUP_BY_GRAPH_PATH",
    "FEATURE_SQL_GRAPH_PATH_SEARCH_PREFIX_PATH_COUNT", "FEATURE_SQL_GRAPH_PATH_MODE",
    "FEATURE_SQL_GRAPH_DYNAMIC_ELEMENT_TYPE", "FEATURE_SQL_GRAPH_DYNAMIC_LABEL_PROPERTIES_IN_DDL",
    "FEATURE_SQL_GRAPH_DYNAMIC_LABEL_EXTENSION_IN_DDL", "FEATURE_SQL_GRAPH_CHEAPEST_PATH",
    "FEATURE_SQL_GRAPH_CALL", "FEATURE_SQL_GRAPH_SET_OPERATION_PROPAGATION_MODE",
    "FEATURE_SQL_GRAPH_DEFAULT_LABEL_AND_PROPERTY_DEFINITION_OPTIONS",
    "FEATURE_SQL_GRAPH_MEASURE_DDL", "FEATURE_SQL_GRAPH_MEASURE_ALLOW_COLUMNS",
    "FEATURE_SQL_GRAPH_SAFE_SAME_ALL_DIFFERENT", "FEATURE_REMOTE_MODEL",
    "FEATURE_STRUCT_POSITIONAL_ACCESSOR", "FEATURE_SINGLE_TABLE_NAME_ARRAY_PATH",
    "FEATURE_LOAD_DATA_PARTITIONS", "FEATURE_CREATE_MODEL_WITH_ALIASED_QUERY_LIST",
    "FEATURE_LOAD_DATA_TEMP_TABLE", "FEATURE_CORRESPONDING", "FEATURE_MODEL_ARG",
    "FEATURE_GROUPING_BUILTIN", "FEATURE_GROUPING_SETS", "FEATURE_CORRESPONDING_FULL",
    "FEATURE_BY_NAME", "FEATURE_LIKE_ANY_SOME_ALL_ARRAY", "FEATURE_LIKE_ANY_SOME_ALL_SUBQUERY",
    "FEATURE_FIRST_AND_LAST_N", "FEATURE_NULLIFZERO_ZEROIFNULL", "FEATURE_PI_FUNCTIONS",
    "FEATURE_CREATE_FUNCTION_LANGUAGE_WITH_CONNECTION", "FEATURE_ARRAY_ZIP",
    "FEATURE_MULTIWAY_UNNEST", "FEATURE_ENABLE_FLOAT_DISTANCE_FUNCTIONS",
    "FEATURE_ENABLE_MEASURES", "FEATURE_GROUP_BY_ALL", "FEATURE_LIMIT_OFFSET_EXPRESSIONS",
    "FEATURE_MAP_TYPE", "FEATURE_LITERAL_CONCATENATION", "FEATURE_DOT_PRODUCT",
    "FEATURE_OPT_IN_NEW_BEHAVIOR_NOT_LIKE_ANY_SOME_ALL", "FEATURE_MANHATTAN_DISTANCE",
    "FEATURE_L1_NORM", "FEATURE_L2_NORM", "FEATURE_WITH_RECURSIVE_DEPTH_MODIFIER",
    "FEATURE_JSON_ARRAY_VALUE_EXTRACTION_FUNCTIONS",
    "FEATURE_JSON_MORE_VALUE_EXTRACTION_FUNCTIONS",
    "FEATURE_IMPLICIT_COERCION_STRING_LITERAL_TO_BYTES", "FEATURE_UUID_TYPE",
    "FEATURE_MULTILEVEL_AGGREGATION", "FEATURE_AGGREGATE_FILTERING",
    "FEATURE_REPLACE_FIELDS_ALLOW_MULTI_ONEOF", "FEATURE_FOR_UPDATE",
    "FEATURE_KLL_FLOAT64_PRIMARY_WITH_DOUBLE_ALIAS",
    "FEATURE_DISALLOW_PIVOT_AND_UNPIVOT_ON_ARRAY_SCANS", "FEATURE_MATCH_RECOGNIZE",
    "FEATURE_INSERT_ON_CONFLICT_CLAUSE", "FEATURE_BITWISE_AGGREGATE_BYTES_SIGNATURES",
    "FEATURE_PIPE_RECURSIVE_UNION", "FEATURE_MULTILEVEL_AGGREGATION_ON_UDAS",
    "FEATURE_FROM_AND_TO_PROTO_INTERVAL", "FEATURE_SIMPLIFY_PIVOT_REWRITE",
    "FEATURE_PIPE_NAMED_WINDOWS", "FEATURE_TVF_PSEUDO_COLUMNS", "FEATURE_LATERAL_JOIN",
    "FEATURE_CHAINED_FUNCTION_CALLS", "FEATURE_TIMESTAMP_PRECISION",
    "FEATURE_QUERY_CONSTANT_WINDOW_FRAME_EXPRESSIONS", "FEATURE_PIPE_DESCRIBE",
    "FEATURE_MULTI_GROUPING_SETS", "FEATURE_PIPE_CALL_INPUT_TABLE",
    "FEATURE_ADDITIONAL_DATE_TIME_FUNCTIONS", "FEATURE_KLL_QUANTILES_EXTRACT_RELATIVE_RANK",
    "FEATURE_MATCH_MAKE_STRUCT_IN_GROUP_BY", "FEATURE_MEASURES_TVF", "FEATURE_ARRAY_DISTINCT",
    "FEATURE_TYPE_ANNOTATIONS_ON_SQL_FUNCTION_ARGUMENTS",
    "FEATURE_ALL_TYPE_ANNOTATIONS_ON_SQL_FUNCTION_ARGUMENTS", "FEATURE_DERIVED_MEASURE",
    "FEATURE_ENABLE_JAROWINKLER_SIMILARITY", "FEATURE_GENERAL_QUANTIFIED_COMPARISONS",
    "FEATURE_MAP_SUBSCRIPT_WITH_SET", "FEATURE_MAP_LITERAL",
    "FEATURE_EXTENDED_PUBLIC_NET_FUNCTIONS", "FEATURE_EXPERIMENTAL_MODULES"]

/-- **The pinned settings of every request.**

* Product mode `PRODUCT_EXTERNAL`: the mode of products outside Google (types and
  functions as BigQuery names them).
* Statement kinds: only `RESOLVED_QUERY_STMT`. The compiled query of a node is a query;
  any other statement is rejected by the analyzer.
* Default time zone `UTC`: the default time zone of BigQuery, unless the project, the organization, the job or the session sets another
  one. That none does is an outside premise, shown when it matters (`GoogleSql.Tree.zonePremise`). (The module's own built-in
  default is another zone; the request always sets this one.)
* `prune_unused_columns = false`: a table scan lists every column of the declared table,
  so that the positions in the answer are positions in the declared schema; dropping
  unread columns is done in Lean, by a rule with a theorem (`Flowtract.Translate.unread_irrelevant`).
* `preserve_column_aliases = true`: the output column names are the names the query
  wrote.
* Error messages in one line.

意味: すべての要求に使う、固定した設定。製品モードは外部製品、文の種類は問い合わせ文だけ、既定の
タイムゾーンは UTC、使わない列は落とさない、列の別名は保つ、誤りの文は 1 行。 -/
def settings : Settings :=
  { productMode := "PRODUCT_EXTERNAL"
    features := languageFeatures
    reservedKeywords := ["QUALIFY", "GRAPH_TABLE"]
    statementKinds := ["RESOLVED_QUERY_STMT"]
    defaultTimeZone := "UTC"
    errorMessageMode := "ERROR_MESSAGE_ONE_LINE"
    pruneUnusedColumns := false
    preserveColumnAliases := true }

end Flowtract.GoogleSql.Analyzer

import Flowtract.Assess.Feature
import Flowtract.GoogleSql.Tree.Constant
import Flowtract.Translate.Phases

/-!
# Flowtract.Assess.Kinds — the kinds of the statements of a script

The parse tree of a script (the answer to `Desk.parse`) names the kind of every statement, also where the statement
cannot be analysed or a statement before it is refused. Two things are read from it: which kinds a node sends, so that the diagnosis counts
them, and whether an operation leaves no table with rows of the pipeline — an external table, a model, an index —, so that
it is counted apart from the tables.
-/

namespace Flowtract.Assess

open Flowtract.Proto (Msg Val)
open Flowtract.GoogleSql.Tree (oneMsg)

/-- 意味: 文の種類の名前（SQL の言葉）から。一覧に無ければ、種類を挙げずに、読まない文とする。 -/
def Feature.ofStatement (kind : String) : Feature := ((Word.find? statementNames kind).map .statement).getD (.matter .statement)

/-- 意味: 文字列の終わりの `p` を除いた残り。`p` で終わらなければ「なし」。 -/
def before? (p s : String) : Option String :=
  (Feature.after? (String.ofList p.toList.reverse) (String.ofList s.toList.reverse)).map fun r => String.ofList r.toList.reverse

/-- 意味: 構文木のフィールドの名前が文の種類を表すなら、その種類の、SQL の言葉。ほかのフィールドでは「なし」。

例: `ast_create_external_table_statement_node` では `CREATE EXTERNAL TABLE`、`ast_aux_load_data_statement_node` では `LOAD DATA`。 -/
def statementWords? (field : String) : Option String :=
  ((Feature.after? "ast_" field).bind (before? "_statement_node")).map fun s =>
    " ".intercalate (((s.splitOn "_").filter (· != "aux")).map Feature.upper)

/-- 意味: DROP が消すものの種類。`kExternalTable` では `EXTERNAL TABLE`。 -/
def droppedWords (kind : String) : String :=
  " ".intercalate (((Translate.camelWords (kind.toList.drop 1)).map String.ofList).map Feature.upper)

/-- 意味: 文 `m` の種類を、文の中の印で細かく分けたもの。`words` は、フィールドの名前から分かる種類。

例: `CREATE INDEX` は、印により `CREATE SEARCH INDEX` か `CREATE VECTOR INDEX`、`DROP` は `DROP MODEL` など、`CREATE ENTITY` は `CREATE RESERVATION` など。 -/
def refinedWords (words : String) (m : Msg) : String :=
  let on (f : String) : Bool := match m.get? f with | some [.bool b] => b | _ => false
  let entity (f : String) : String := match (oneMsg m f).bind (·.get? "id_string") with
    | some [.str s] => (words.splitOn " ").headD "" ++ " " ++ Feature.upper s
    | _ => words
  if words = "CREATE INDEX" then
    if on "is_search" then "CREATE SEARCH INDEX" else if on "is_vector" then "CREATE VECTOR INDEX" else if on "is_ai" then "CREATE AI INDEX" else words
  else if words = "ALTER INDEX" then
    match m.get? "index_type" with
    | some [.enum "INDEX_SEARCH"] => "ALTER SEARCH INDEX"
    | some [.enum "INDEX_VECTOR"] => "ALTER VECTOR INDEX"
    | some [.enum "INDEX_AI"] => "ALTER AI INDEX"
    | _ => words
  else if words = "DROP" then
    match m.get? "schema_object_kind" with
    | some [.enum k] => "DROP " ++ droppedWords k
    | _ => words
  else if words = "CREATE ENTITY" || words = "ALTER ENTITY" then entity "type"
  else if words = "DROP ENTITY" then entity "entity_type"
  else words

/-- 意味: いくつかの種類の文をまとめるだけのメッセージ（`AnyASTDdlStatementProto` など）であること。 -/
def isGroup (m : Msg) : Bool := ((m.type.splitOn ".").getLastD "").startsWith "Any"

mutual
/-- 意味: 構文木 `m` の中のすべての文の種類。手続きと関数の本体の中の文は、そのとき実行されないので含めない。 -/
def statementsIn : Msg → List String
  | .mk _ fs => statementsInF fs
def statementsInF : List (String × List Val) → List String
  | [] => []
  | (f, vs) :: rest => statementsInV (statementWords? f) vs ++ statementsInF rest
def statementsInV (words : Option String) : List Val → List String
  | [] => []
  | .msg m :: vs =>
    (match words with
      | none => statementsIn m
      | some w => (if isGroup m then [] else [refinedWords w m]) ++ if w = "CREATE PROCEDURE" || w = "CREATE FUNCTION" || w = "CREATE TABLE FUNCTION" then [] else statementsIn m) ++
      statementsInV words vs
  | _ :: vs => statementsInV words vs
end

/-- What an operation makes that holds no rows the pipeline computes.

意味: 操作が作るもののうち、パイプラインの計算した行を持たないものの種類。外部テーブル、モデル、索引。 -/
inductive Apart where
  | externalTable | model | index
  deriving DecidableEq, Repr

def Apart.all : List Apart := [.externalTable, .model, .index]

def Apart.name : Apart → String
  | .externalTable => "external table"
  | .model => "model"
  | .index => "index"

theorem Apart.mem_all (a : Apart) : a ∈ Apart.all := by cases a <;> decide

/-- 意味: その種類のものを作る文。 -/
def Apart.makers : Apart → List String
  | .externalTable => ["CREATE EXTERNAL TABLE"]
  | .model => ["CREATE MODEL"]
  | .index => ["CREATE INDEX", "CREATE SEARCH INDEX", "CREATE VECTOR INDEX", "CREATE AI INDEX"]

/-- Everything else — CREATE TABLE, CREATE VIEW, LOAD DATA, CALL, EXECUTE IMMEDIATE and any kind not named here — can leave a table.

意味: テーブルもビューも作らず、行も変えないと分かっている文。`Apart.makers` の文は含まない。 -/
def tableless : List String :=
  ["QUERY", "ASSERT", "IF", "RAISE", "RETURN", "GRANT", "REVOKE",
    "DROP EXTERNAL TABLE", "DROP MODEL", "ALTER MODEL", "EXPORT MODEL", "EXPORT DATA", "CREATE SCHEMA", "ALTER SCHEMA", "ALTER MATERIALIZED VIEW", "DROP INDEX", "DROP SEARCH INDEX", "DROP VECTOR INDEX", "DROP AI INDEX",
    "ALTER INDEX", "ALTER SEARCH INDEX", "ALTER VECTOR INDEX", "ALTER AI INDEX"]

/-- 意味: 文の種類が `kinds` のすべてである操作が、行を持つテーブルもビューも残さないと分かるなら、作るものの種類。いくつもあれば、`Apart.all` の順で最初のもの。
分からなければ「なし」で、テーブルを作るものとして数える。 -/
def apartOf (kinds : List String) : Option Apart :=
  if kinds.all fun k => tableless.contains k || Apart.all.any fun a => a.makers.contains k then
    Apart.all.find? fun a => kinds.any a.makers.contains
  else none

/-- 題名: 分けて数える操作には、テーブルを作りうる文が 1 つも無い

変数:
* `kinds` — 操作の文の種類のすべて
* `a` — 操作の作るものの種類
* `k` — 操作の文 1 つの種類。例: `CREATE MODEL` -/
theorem apartOf_tableless {kinds : List String} {a : Apart} (h : apartOf kinds = some a) {k : String} (hk : k ∈ kinds) :
    k ∈ tableless ∨ ∃ b : Apart, k ∈ b.makers := by
  unfold apartOf at h
  split at h
  · rename_i ha
    have := List.all_eq_true.1 ha k hk
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at this
    exact this.imp id fun ⟨b, _, hb⟩ => ⟨b, hb⟩
  · cases h

/-- 意味: 文の種類のうち、診断が名指しするもの（`statementNames`）。INSERT や CREATE TABLE のような、解析した文の構文として数えるものは含まない。 -/
def namedKinds (kinds : List String) : List Feature := (kinds.filterMap fun k => (Word.find? statementNames k).map Feature.statement).eraseDups

/-- The analyzer names the statement `CREATE INDEX` for every sort of index.

意味: 解析器の述べる種類 `kind` を、ノードの送る文の種類 `kinds` から分かる限り、細かい名前にしたもの。 -/
def sharper (kinds : List String) (kind : String) : String :=
  if Apart.index.makers.contains kind then (kinds.find? Apart.index.makers.contains).getD kind else kind

end Flowtract.Assess

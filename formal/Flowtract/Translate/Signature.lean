import Flowtract.Translate.Interface
import Flowtract.Adapter.Library

/-!
# Flowtract.Translate.Signature — the types that a CREATE statement of a function writes

An external contract states the types of a function, and the statement that makes the function writes most of them, too. Where both do, they have to be the same (`Agrees`): a contract that gives an
INT64 for a function with `RETURNS FLOAT64` would let a column be proved to have a type that it does not have.

The types are read from the text of the statement, the text that the contract states and that is compared with the one the project sends (`definitionOf?`). So one reader serves for the scripts of the
project, the functions of dbt and the hooks. **It reads a closed list of forms.** A type that it does not know, a length behind a type, or a word where none is expected gives no signature, and the
contract is refused. What the statement leaves open (`ANY TYPE`, no `RETURNS`) is named by `WrittenTypes.open`, and only that is left to a confirmation outside.
-/

namespace Flowtract.Translate
open Flowtract.Adapter (Word pathAt afterCreateFunction wordsOf)
open Flowtract.GoogleSql.Core (SqlType)

/-- 意味: 型の名前の語（小文字）が表す、欄も要素も無い型。別名も読む。 -/
def plainType? : String → Option SqlType
  | "bool" | "boolean" => some .bool
  | "int64" | "int" | "smallint" | "integer" | "bigint" | "tinyint" | "byteint" => some .int64
  | "float64" => some .float64
  | "string" => some .string
  | "bytes" => some .bytes
  | "numeric" | "decimal" => some .numeric
  | "bignumeric" | "bigdecimal" => some .bignumeric
  | "date" => some .date
  | "datetime" => some .datetime
  | "time" => some .time
  | "timestamp" => some .timestamp
  | "json" => some .json
  | "interval" => some .interval
  | "geography" => some .geography
  | _ => none

mutual
/-- 意味: 語の並びの先頭に書かれた型と、その後。読めない書き方なら「なし」。最初の引数は、入れ子の深さと項目の数の上限。 -/
def typeAt : Nat → List Word → Option (SqlType × List Word)
  | n + 1, .word s :: ws =>
    match s.toLower, ws with
    | "array", .sign '<' :: r => match typeAt n r with
      | some (t, .sign '>' :: r) => some (.array t, r)
      | _ => none
    | "range", .sign '<' :: r => match typeAt n r with
      | some (.date, .sign '>' :: r) => some (.range .date, r)
      | some (.datetime, .sign '>' :: r) => some (.range .datetime, r)
      | some (.timestamp, .sign '>' :: r) => some (.range .timestamp, r)
      | _ => none
    | "struct", .sign '<' :: r => (columnsAt n r).map fun x => (.struct x.1, x.2)
    | k, r => (plainType? k).map (·, r)
  | _, _ => none

/-- 意味: `<` の後に書かれた項目（名前と型。名前の無い項目の名前は、空）の並びと、閉じる `>` の後。 -/
def columnsAt : Nat → List Word → Option (List (String × SqlType) × List Word)
  | n + 1, ws =>
    let named : String × List Word := match ws with
      | .name s :: r => (s, r)
      | .word s :: x :: r => if [Word.sign ',', .sign '>', .sign '<'].contains x then ("", ws) else (s, x :: r)
      | _ => ("", ws)
    match typeAt n named.2 with
    | some (t, .sign '>' :: r) => some ([(named.1, t)], r)
    | some (t, .sign ',' :: r) => (columnsAt n r).map fun x => ((named.1, t) :: x.1, x.2)
    | _ => none
  | 0, _ => none
end

/-- 意味: 関数を作る文が、引数や結果に書いた型。

構成子:
* `type` — 値の型
* `any` — `ANY TYPE`。どの型とも書いていない
* `table` — 表と、その列の名前と型 -/
inductive WrittenType where
  | type (t : SqlType)
  | any
  | table (cols : List (String × SqlType))
  deriving DecidableEq

/-- 意味: 関数を作る文が書いた、引数の名前と型、結果の型（書いていなければ「なし」）、`NOT DETERMINISTIC` と書いてあること。 -/
structure WrittenTypes where
  params : List (String × WrittenType)
  returns : Option WrittenType
  varies : Bool
  deriving DecidableEq

/-- 意味: 語の並びの先頭に書かれた、引数か結果の型と、その後。 -/
def writtenAt (n : Nat) : List Word → Option (WrittenType × List Word)
  | a :: b :: r =>
    if a.is "any" && b.is "type" then some (.any, r)
    else if a.is "table" && b == .sign '<' then (columnsAt n r).bind fun x => if x.1.all (·.1 != "") then some (.table x.1, x.2) else none
    else (typeAt n (a :: b :: r)).map fun x => (.type x.1, x.2)
  | ws => (typeAt n ws).map fun x => (.type x.1, x.2)

/-- 意味: `(` の後に書かれた引数の並びと、閉じる `)` の後。`NOT AGGREGATE` は読み飛ばす。 -/
def paramsAt : Nat → List Word → Option (List (String × WrittenType) × List Word)
  | n + 1, ws => match ws with
    | .name s :: r | .word s :: r => (writtenAt n r).bind fun x =>
      let after := match x.2 with
        | a :: b :: r => if a.is "not" && b.is "aggregate" then r else x.2
        | r => r
      match after with
      | .sign ')' :: r => some ([(s, x.1)], r)
      | .sign ',' :: r => (paramsAt n r).map fun y => ((s, x.1) :: y.1, y.2)
      | _ => none
    | _ => none
  | 0, _ => none

/-- 意味: 関数を作る文の、結果の型の後に続きうる語。 -/
def afterReturns : List String := ["as", "language", "not", "deterministic", "options", "remote", "sql"]

/-- 意味: 引数の後の語の並びに書かれた、結果の型。書いていなければ、内側が「なし」。読めなければ、外側が「なし」。すぐ後でなく、`AS` より前の別の場所に `RETURNS` があるものも、読めないものとする。 -/
def returnsAt (n : Nat) (ws : List Word) : Option (Option WrittenType) :=
  let ends (r : List Word) : Bool := r.head?.all fun w => afterReturns.any w.is
  match ws with
  | w :: r => if !w.is "returns" then (if ends ws && !(ws.takeWhile (!·.is "as")).any (·.is "returns") then some none else none) else
    match writtenAt n r with
    | some (.any, _) | none => none
    | some (t, r) => if ends r then some (some t) else none
  | [] => some none

/-- 意味: 語の並びが、`AS` より前に `NOT DETERMINISTIC` と書いてあること。 -/
def variesIn (ws : List Word) : Bool :=
  let ws := ws.takeWhile (!·.is "as")
  (ws.zip (ws.drop 1)).any fun x => x.1.is "not" && x.2.is "deterministic"

/-- 意味: 関数を作る文の語の並び `ws` の書いた、引数と結果の型。読めなければ「なし」。 -/
def signatureOf (ws : List Word) : Option WrittenTypes := do
  let n := ws.length
  match ((← afterCreateFunction ["table", "aggregate"] ws) |> pathAt) with
  | some (_, .sign '(' :: r) =>
    let (ps, r) ← match r with
      | .sign ')' :: r => some ([], r)
      | r => paramsAt n r
    some ⟨ps, ← returnsAt n r, variesIn r⟩
  | _ => none

/-- 意味: 関数を作る文 `text` の書いた、引数と結果の型。読めなければ「なし」。 -/
def signature? (text : String) : Option WrittenTypes := signatureOf (wordsOf text)

/-- 意味: 契約の述べる型 `t` が、文の書いた型に合うこと。`ANY TYPE` には、どの型も合う。 -/
def WrittenType.Allows : WrittenType → SqlType → Prop
  | .type u, t => t = u
  | .any, _ => True
  | .table _, _ => False

instance : (w : WrittenType) → (t : SqlType) → Decidable (w.Allows t)
  | .type _, _ => inferInstanceAs (Decidable (_ = _))
  | .any, _ => .isTrue trivial
  | .table _, _ => .isFalse id

/-- 意味: 引数の数が同じで、どの引数でも、契約の述べる型が、文の書いた型に合うこと。 -/
def AllowsAll (ws : List WrittenType) (ts : List SqlType) : Prop := ws.length = ts.length ∧ ∀ x ∈ ws.zip ts, x.1.Allows x.2

instance (ws : List WrittenType) (ts : List SqlType) : Decidable (AllowsAll ws ts) := inferInstanceAs (Decidable (_ ∧ _))

/-- 意味: 表である引数の、列の名前と型。 -/
def WrittenTypes.tables (s : WrittenTypes) : List (List (String × SqlType)) := s.params.filterMap fun p => match p.2 with | .table cols => some cols | _ => none

/-- 意味: 表でない引数。 -/
def WrittenTypes.values (s : WrittenTypes) : List (String × WrittenType) := s.params.filter fun p => match p.2 with | .table _ => false | _ => true

/-- 意味: 表関数の契約 `c` が述べる、渡す表の列 `inputs` と、値の引数の型と名前が、文の書いたとおりであること。列は、名前と順序も同じである。引数の名前は、契約が書いたものだけを、大文字と小文字を区別せずに比べる。 -/
def WrittenTypes.Takes (s : WrittenTypes) (c : ContractDecl) (inputs : List (List SqlType)) : Prop :=
  s.tables.map (·.map (·.2)) = inputs ∧ (s.tables.flatten.map (·.1)) = c.inputs ∧ AllowsAll (s.values.map (·.2)) c.consts ∧
    ∀ x ∈ s.values.zip c.options, x.2 = "" ∨ x.1.1.toLower = x.2.toLower

instance (s : WrittenTypes) (c : ContractDecl) (inputs : List (List SqlType)) : Decidable (s.Takes c inputs) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- **Nothing that the statement writes is contradicted by the contract.** For a function that adds columns to the rows it is given, `RETURNS TABLE` writes all columns together, which is not compared: such a
contract agrees with a statement without `RETURNS` only.

意味: 契約 `c` の形が、文の書いた型のすべてと合うこと。引数の数と型、結果の型、表関数の列の名前と型と順序を比べる。`NOT DETERMINISTIC` と書いた関数の契約は、同じ引数に同じ結果を約束しない。 -/
def WrittenTypes.Agrees (s : WrittenTypes) (c : ContractDecl) : Prop :=
  (s.varies = true → c.same = none) ∧ match c.form with
    | .scalar ps r | .aggregate ps r | .window ps r => AllowsAll (s.params.map (·.2)) ps ∧ ∀ w ∈ s.returns, w.Allows r
    | .rowwise is _ => s.Takes c [is] ∧ s.returns = none
    | .table is out => s.Takes c [is] ∧ ∀ w ∈ s.returns, w = .table out
    | .tables iss out => s.Takes c iss ∧ ∀ w ∈ s.returns, w = .table out

instance (s : WrittenTypes) (c : ContractDecl) : Decidable (s.Agrees c) := by unfold WrittenTypes.Agrees; split <;> infer_instance

/-- 意味: 契約 `c` が、関数を作る文 `text` の書いた型と合うこと（`WrittenTypes.Agrees`）。文を読めなければ、合わない。 -/
def TypesStated (c : ContractDecl) (text : String) : Prop := ∃ s ∈ signature? text, s.Agrees c

instance (c : ContractDecl) (text : String) : Decidable (TypesStated c text) :=
  match h : signature? text with
  | some s => if a : s.Agrees c then .isTrue ⟨s, h, a⟩ else .isFalse fun ⟨s', h', a'⟩ => by rw [h] at h'; cases h'; exact a a'
  | none => .isFalse fun ⟨s', h', _⟩ => by rw [h] at h'; cases h'

/-- 題名: 契約の型が、関数を作る文と合うなら、文が値の型を書いた引数でも結果でも、契約の述べる型は、その型である

変数:
* `c` — 契約
* `text` — 関数を作る文
* `ps`、`r` — 契約の述べる、引数の型と、結果の型 -/
theorem typesStated_scalar {c : ContractDecl} {text : String} (h : TypesStated c text) {ps : List SqlType} {r : SqlType}
    (hf : c.form = .scalar ps r ∨ c.form = .aggregate ps r ∨ c.form = .window ps r) :
    ∃ s, signature? text = some s ∧ s.params.length = ps.length ∧ (∀ (i : Nat) (n : String) (t : SqlType), s.params[i]? = some (n, .type t) → ps[i]? = some t) ∧
      (∀ t, s.returns = some (.type t) → r = t) := by
  obtain ⟨s, hs, ha⟩ := h
  have hb : AllowsAll (s.params.map (·.2)) ps ∧ ∀ w ∈ s.returns, w.Allows r := by
    rcases hf with hf | hf | hf <;> (have := ha.2; rw [hf] at this; exact this)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  rw [List.length_map] at h1
  refine ⟨s, hs, h1, fun i n t hi => ?_, fun t ht => h3 _ ht⟩
  have hl : i < ps.length := h1 ▸ (List.getElem?_eq_some_iff.1 hi).1
  have hz : ((s.params.map (·.2)).zip ps)[i]? = some (.type t, ps[i]) := by
    rw [List.getElem?_zip_eq_some]; exact ⟨by rw [List.getElem?_map, hi]; rfl, List.getElem?_eq_getElem hl⟩
  rw [List.getElem?_eq_getElem hl]
  exact congrArg some (h2 _ (List.mem_of_getElem? hz))

/-- 題名: 表関数の契約の型が、関数を作る文と合うなら、文が書いた結果の列は、名前も型も順序も、契約の述べる列である。渡す表の列の型と名前も、文の書いたとおりである

変数:
* `c` — 契約
* `text` — 関数を作る文
* `iss` — 契約の述べる、渡す表ごとの列の型
* `out` — 契約の述べる、結果の列 -/
theorem typesStated_table {c : ContractDecl} {text : String} (h : TypesStated c text) {iss : List (List SqlType)} {out : List (String × SqlType)}
    (hf : c.form = .tables iss out ∨ ∃ is, iss = [is] ∧ c.form = .table is out) :
    ∃ s, signature? text = some s ∧ (∀ cols, s.returns = some (.table cols) → out = cols) ∧ s.tables.map (·.map (·.2)) = iss ∧ s.tables.flatten.map (·.1) = c.inputs := by
  obtain ⟨s, hs, ha⟩ := h
  have hb : s.Takes c iss ∧ ∀ w ∈ s.returns, w = .table out := by
    rcases hf with hf | ⟨is, rfl, hf⟩ <;> (have := ha.2; rw [hf] at this; exact this)
  exact ⟨s, hs, fun cols hc => by cases hb.2 _ hc; rfl, hb.1.1, hb.1.2.1⟩

/-- 意味: 型を書いたもの。 -/
def WrittenType.show : WrittenType → String
  | .type t => t.text
  | .any => "ANY TYPE"
  | .table cols => "TABLE<" ++ ", ".intercalate (cols.map fun c => c.1 ++ " " ++ c.2.text) ++ ">"

/-- 意味: 文の書いた型を、文の形に書いたもの。 -/
def WrittenTypes.show (s : WrittenTypes) : String :=
  "(" ++ ", ".intercalate (s.params.map fun p => p.1 ++ " " ++ p.2.show) ++ ")" ++ (s.returns.elim "" fun r => " RETURNS " ++ r.show) ++ if s.varies then " NOT DETERMINISTIC" else ""

/-- 意味: 文が型を書いていないところと、そこについて契約 `c` が述べる型。すべて書いてあれば、空。 -/
def WrittenTypes.open (s : WrittenTypes) (c : ContractDecl) : List String :=
  let given := match c.form with | .scalar ps _ | .aggregate ps _ | .window ps _ => ps | _ => c.consts
  (((s.values.zip given).filter fun x => x.1.2 == .any).map fun x => "the parameter " ++ x.1.1 ++ " (ANY TYPE): " ++ x.2.text) ++
    if s.returns.isSome then [] else ["the result: " ++ match c.form with
      | .scalar _ r | .aggregate _ r | .window _ r => r.text
      | .rowwise _ o | .table _ o | .tables _ o => WrittenType.show (.table o)]

private def decl (f : GoogleSql.Core.Form) : ContractDecl := { index := 0, callee := { fn := "p.d.f" }, form := f, consts := [], rows := {}, same := some ⟨.run, none⟩, digest := "" }

#guard decide (TypesStated (decl (.scalar [.string] .float64)) "CREATE OR REPLACE FUNCTION p.d.f(a STRING) RETURNS FLOAT64 LANGUAGE js AS 'return 1;'")
#guard !decide (TypesStated (decl (.scalar [.string] .int64)) "CREATE OR REPLACE FUNCTION p.d.f(a STRING) RETURNS FLOAT64 LANGUAGE js AS 'return 1;'") &&
  !decide (TypesStated (decl (.scalar [.string] .float64)) "CREATE FUNCTION p.d.f(a STRING) RETURNS FLOAT64 NOT DETERMINISTIC LANGUAGE js AS 'return 1;'") &&
  !decide (TypesStated (decl (.scalar [.string] .float64)) "CREATE FUNCTION p.d.f(a STRING, b STRING) RETURNS FLOAT64 LANGUAGE js AS 'return 1;'") &&
  !decide (TypesStated (decl (.scalar [.string] .string)) "CREATE FUNCTION p.d.f(a STRING(5)) AS (a)")
#guard ((signature? "CREATE AGGREGATE FUNCTION p.d.f(a ARRAY<STRUCT<x INT, y ARRAY<BOOL>>>, `b` ANY TYPE NOT AGGREGATE) AS (MAX(b))").map fun s => (s.show, s.returns.isNone)) ==
  some ("(a ARRAY<STRUCT<x INT64, y ARRAY<BOOL>>>, b ANY TYPE)", true)
#guard decide (TypesStated { decl (.table [.int64] [("k", .int64)]) with inputs := ["k"], consts := [.date], options := ["d"] } "CREATE TABLE FUNCTION p.d.f(t TABLE<k INT64>, d DATE) RETURNS TABLE<k INT64> AS SELECT k FROM t") &&
  !decide (TypesStated { decl (.table [.int64] [("k", .int64)]) with inputs := ["k"], consts := [.date], options := ["d"] } "CREATE TABLE FUNCTION p.d.f(t TABLE<k INT64>, d DATE) RETURNS TABLE<n INT64> AS SELECT k AS n FROM t")

end Flowtract.Translate

import Flowtract.GoogleSql.Core.ViewReads
import Flowtract.Schema

/-!
# Flowtract.Translate.Interface — what a goal takes from the declarations of a project

A goal speaks about the relational core, about the declared input tables and about the contracts of the project. This file says how a declared
column becomes a column of the model, and which part of a contract is data. Both the conversion (`Translate.Delivered`) and the goals
(`Flowtract.Verify`) use it. So a project that states requirements and proves goals does not import the reading of the artifacts or
the conversion of SQL.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql
open Flowtract.GoogleSql.Core (SqlType Callee Form RowCount Same)

/-! ## Inputs -/

mutual
/-- 意味: 宣言された列の型の、値の意味。解析器の知らない型と、DATE、DATETIME、TIMESTAMP のほかの RANGE は「なし」。 -/
def valueType? : Schema.ColType → Option SqlType
  | .bool => some .bool
  | .int64 => some .int64
  | .float64 => some .float64
  | .string => some .string
  | .date => some .date
  | .timestamp => some .timestamp
  | .json => some .json
  | .numeric => some .numeric
  | .bignumeric => some .bignumeric
  | .bytes => some .bytes
  | .time => some .time
  | .datetime => some .datetime
  | .interval => some .interval
  | .geography => some .geography
  | .range .date => some (.range .date)
  | .range .datetime => some (.range .datetime)
  | .range .timestamp => some (.range .timestamp)
  | .struct fs => (fieldTypes? fs).map .struct
  | _ => none
/-- The fields of a STRUCT; none if one of them has no value semantics. -/
def fieldTypes? : List Schema.Field → Option (List (String × SqlType))
  | [] => some []
  | .mk n t m :: fs => do
    let t ← valueType? t
    let fs ← fieldTypes? fs
    pure ((n, if m = .repeated then .array t else t) :: fs)
end

/-- 意味: 外部テーブル `n` のファイルから読める行を表す、入力テーブルの名前。例: `p.raw.files` では `p.raw.files@@files`。 -/
def filesName (n : String) : String := n ++ "@@files"

/-- 意味: 外部テーブルの疑似列の名前。その行を読んだファイルのパスを持つ。`SELECT *` には現れない。 -/
def fileNameColumn : String := "_FILE_NAME"

/-- 意味: 列 1 つの、値の意味。照合順序を持つ列と、マイクロ秒より細かい TIMESTAMP の列には無い。REPEATED の列は配列。 -/
def columnType? (c : Schema.Column) : Option SqlType :=
  if c.collation.isSome || c.tooFine then none
  else (valueType? c.type).map fun t => if c.mode = .repeated then .array t else t

/-- 意味: モデルに入る列。値の意味を持つ列だけを、宣言の順に並べる。モデルの行での列の位置は、この並びでの位置。 -/
def modelColumns (t : Schema.Table) : List (Schema.Column × SqlType) :=
  t.columns.filterMap fun c => (columnType? c).map (c, ·)

/-- 意味: モデルに入らない列。文が読んでいれば、変換は断る。 -/
def leftOut (t : Schema.Table) : List Schema.Column := t.columns.filter fun c => (columnType? c).isNone

/-- 意味: NULL にならないと宣言された列の、モデルの行での位置。REPEATED の列も、NULL にはならない。 -/
def requiredColumns (t : Schema.Table) : List Nat :=
  (modelColumns t).zipIdx.filterMap fun x => if x.1.1.mode = .nullable then none else some x.2

/-! ## Contracts -/

/-- **The part of a contract that is data**, and where the contract is.

意味: 契約のうち、値として読み取れる部分。
* `index` — プロジェクトが名前を挙げた定数（`List Core.Contract`）の中での位置（先頭が 0）。
* `inputs` — 表関数の入力の列の名前。型の並びと同じ順。
* `placement` — 行ごとの表関数の新しい列が、入力の列の前に来るか後に来るか。契約に書かれていなければ「なし」。
* `options` — 表関数の定数の引数の名前。`consts` と同じ順。
* `digest` — 契約の全体（条項の命題と、それが参照する定義を含む）の識別値。
* `effect` — 契約が、スクリプトの呼び出す処理の効果を述べるなら、その処理と、結果の行き先。 -/
structure ContractDecl where
  index : Nat
  callee : Callee
  form : Form
  inputs : List String := []
  placement : Option Core.Placement := none
  consts : List SqlType
  options : List String := []
  rows : RowCount
  same : Option Same
  digest : String
  effect : Option Core.OutsideEffect := none
  deriving DecidableEq

/-- 意味: 契約 `c` のデータの部分が、読み取ったとおりであること。 -/
def ContractDecl.Describes (d : ContractDecl) (c : Core.Contract) : Prop :=
  c.callee = d.callee ∧ c.form = d.form ∧ c.inputs = d.inputs ∧ c.placement = d.placement ∧ c.consts = d.consts ∧ c.options = d.options ∧ c.rows = d.rows ∧ c.same = d.same.map Same.declared ∧ c.effect = d.effect

instance {d : ContractDecl} {c : Core.Contract} : Decidable (d.Describes c) := inferInstanceAs (Decidable (_ ∧ _))

/-- The contract with the same data and nothing promised. It has the same place in the typing of a plan. -/
def ContractDecl.contract (d : ContractDecl) : Core.Contract :=
  { callee := d.callee, form := d.form, inputs := d.inputs, placement := d.placement, consts := d.consts, options := d.options, rows := d.rows, effect := d.effect }

/-- 意味: 契約 `c` のデータを、ノード `reader` が実行の後の読み取りである証明目標に置く形にしたもの。そのようなノードが無ければ、そのまま。 -/
def ContractDecl.apart (reader : Option String) (c : ContractDecl) : ContractDecl :=
  match reader with
  | none => c
  | some n => { c with same := c.same.map (·.apart n) }

/-- **The contract a goal speaks about**: the one of the project, whose promise about a whole run does not reach a reading after the run.

意味: プロジェクトの契約 `x` を、証明目標に置く形にしたもの。対象が、テーブルを読むビューでなければ、`x` のまま。そうであれば、1 回の実行の全体に
ついての約束だけが、実行の後の読み取りを除いたものになる（`Scope.apart`）。 -/
def ContractDecl.seen (d : ContractDecl) (x : Core.Contract) : Core.Contract :=
  match d.same with
  | some ⟨.apart n, _⟩ => x.apart n
  | _ => x

theorem ContractDecl.seen_data (d : ContractDecl) (x : Core.Contract) : (d.seen x).callee = x.callee ∧ (d.seen x).form = x.form ∧ (d.seen x).consts = x.consts ∧
    (d.seen x).rows = x.rows ∧ (d.seen x).allows = x.allows ∧ (d.seen x).fails = x.fails := by
  unfold ContractDecl.seen; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Flowtract.Translate

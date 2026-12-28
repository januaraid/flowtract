import Flowtract.GoogleSql.Core.ViewReads
import Flowtract.GoogleSql.Core.VectorSearch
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
* `fixed` — 契約が前提とする、定数の引数の値。
* `digest` — 契約の全体（条項の命題と、それが参照する定義を含む）の識別値。
* `effect` — 契約が、スクリプトの呼び出す処理の効果を述べるなら、その処理と、結果の行き先。
* `made` — プロジェクトの定数にはなく、Flowtract が呼び出しの形と参照文書から作った契約であること（`ContractDecl.builtin`）。そのとき `index` は何も指さない。
* `knows` — 相手が、値を定めきっていない組み込み関数なら、その関数。相手の名前と引数の型から決まり（`knownFn?`）、プロジェクトの契約には書かれていない。
* `guarded` — プロジェクトの契約そのものでなく、それから Flowtract が作った、`SAFE.` を付けた呼び出しの契約であること（`Core.Contract.guarded`）。`index` は、元の契約を指す。 -/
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
  fixed : List Core.Fixed := []
  made : Bool := false
  knows : Option Core.BuiltinFn := none
  guarded : Bool := false
  deriving DecidableEq

/-- 意味: 契約 `c` のデータの部分が、読み取ったとおりであること。 -/
def ContractDecl.Describes (d : ContractDecl) (c : Core.Contract) : Prop :=
  c.callee = d.callee ∧ c.form = d.form ∧ c.inputs = d.inputs ∧ c.placement = d.placement ∧ c.consts = d.consts ∧ c.options = d.options ∧ c.rows = d.rows ∧ c.same = d.same.map Same.declared ∧ c.effect = d.effect ∧ c.fixed = d.fixed ∧ c.knows = none

instance {d : ContractDecl} {c : Core.Contract} : Decidable (d.Describes c) := inferInstanceAs (Decidable (_ ∧ _))

/-- The contract with the same data and nothing promised. It has the same place in the typing of a plan. -/
def ContractDecl.contract (d : ContractDecl) : Core.Contract :=
  { callee := d.callee, form := d.form, inputs := d.inputs, placement := d.placement, consts := d.consts, options := d.options, rows := d.rows, effect := d.effect, fixed := d.fixed, about := fun _ => d.knows }

/-- **The contract Flowtract makes for a call of `VECTOR_SEARCH`**: the shape of the call, and what the reference page says of the rows (`Core.Clause.searched`).

意味: 契約 `d` のデータの部分に、参照文書が結果の行について述べることだけを加えたもの。呼び出しは失敗しうる。同じ引数に同じ結果も約束しない。 -/
def ContractDecl.builtin (d : ContractDecl) : Core.Contract :=
  { d.contract with
    about := fun _ => none
    allows := match d.form with
      | .tables [ts] _ => Core.Clause.searchedValue [ts.length] d.options
      | .tables ts _ => Core.Clause.searched (ts.map (·.length)) d.options
      | _ => fun _ _ => True }

/-- 意味: 契約のデータの部分 `d` が指す契約。プロジェクトの契約の定数 `all` にあるものか、それから作った `SAFE.` を付けた呼び出しの契約か、文書から作ったもの。 -/
def ContractDecl.of? (d : ContractDecl) (all : List Core.Contract) : Option Core.Contract :=
  if d.made then some d.builtin else (all[d.index]?).map fun x => if d.guarded then x.guarded else x

/-- 題名: Flowtract が作る契約は、いつも満たせる

It permits a failure for every argument, so it never makes a goal vacuous. -/
theorem ContractDecl.builtin_realizable (d : ContractDecl) : d.builtin.Realizable := Core.Contract.realizable_of_fails fun _ _ => trivial

theorem ContractDecl.of?_mem {d : ContractDecl} {all : List Core.Contract} {x : Core.Contract} (h : d.of? all = some x) : (x ∈ all ∨ ∃ y ∈ all, x = y.guarded) ∨ (d.made = true ∧ x = d.builtin) := by
  unfold of? at h
  split at h
  · rename_i hm; exact .inr ⟨hm, (Option.some.inj h).symm⟩
  · obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have h1 := List.mem_of_getElem? h1
    split
    · exact .inl (.inr ⟨y, h1, rfl⟩)
    · exact .inl (.inl h1)

/-- 意味: 契約 `c` のデータを、ノード `reader` が実行の後の読み取りである証明目標に置く形にしたもの。そのようなノードが無ければ、そのまま。 -/
def ContractDecl.apart (reader : Option String) (c : ContractDecl) : ContractDecl :=
  match reader with
  | none => c
  | some n => { c with same := c.same.map (·.apart n) }

/-- **The contract a goal speaks about**: the one of the project, whose promise about a whole run does not reach a reading after the run.

意味: プロジェクトの契約 `x` を、証明目標に置く形にしたもの。対象が、テーブルを読むビューでなければ、`x` のまま。そうであれば、1 回の実行の全体に
ついての約束だけが、実行の後の読み取りを除いたものになる（`Scope.apart`）。相手が、値を定めきっていない組み込み関数なら、その関数の値についての約束に
なる（`Core.Contract.Suits`）。 -/
def ContractDecl.seen (d : ContractDecl) (x : Core.Contract) : Core.Contract :=
  let x := { x with about := fun _ => d.knows }
  match d.same with
  | some ⟨.apart n, _⟩ => x.apart n
  | _ => x

theorem ContractDecl.seen_data (d : ContractDecl) (x : Core.Contract) : (d.seen x).callee = x.callee ∧ (d.seen x).form = x.form ∧ (d.seen x).consts = x.consts ∧
    (d.seen x).rows = x.rows ∧ (d.seen x).allows = x.allows ∧ (d.seen x).fails = x.fails ∧ (d.seen x).knows = d.knows := by
  unfold ContractDecl.seen; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Flowtract.Translate

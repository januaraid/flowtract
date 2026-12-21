import Flowtract.Core.Outcome
import Flowtract.GoogleSql.Registry

/-!
# Flowtract.GoogleSql.Source — source-side (resolved AST) semantics (layer L1 and the first block of L2)

Denotational semantics of the resolved AST

    SELECT e₁, …, eₙ FROM t WHERE c

over **one expression language** with three constructors. A condition is an expression of
type BOOL.

* `col i` — column reference by position; `lit t v` — literal of type `t`.
* `call f sig args` — call of a registry entry (`Flowtract.GoogleSql.Registry`), also `SAFE.f`,
  with its **resolved signature** `sig`. Operators (`+`, `=`, `<`, `NOT`, `IS NULL`),
  connectives and conditional forms (`AND`, `OR`, later `IF`, `CASE`, `COALESCE`) and
  functions are all calls. The meaning of a call is `Registry.Apply` only: the entry
  decides, from a result (value or error) of every argument, which results are permitted.
  A call without a usable entry has no formal meaning (every result is permitted);
  lowering rejects it and the verification rejects the pipeline.

`Expr.Sem env r e res` — `res` is a **permitted** result of `e` on row `r`. It is a
relation: entries may be nondeterministic, and errors may or may not surface.

## Error / evaluation-order model (explicit modelling decision)

* Every argument of a call has a result in the model; whether an error of an argument
  becomes an error of the call is decided by the entry: always for eager entries
  (ordinary functions and operators), not necessarily for forms (`FALSE AND <error>` may
  be FALSE or the error).
* A query **succeeds** with any permutation (bag semantics, no ORDER BY) of the rows kept
  by the filter (TRUE keeps; FALSE and NULL drop) and projected.
* A query **may fail** with error kind `e` (`Query.Fails`) if the table is missing, or some
  row — also a row the filter drops — has that error in the filter or in the SELECT list.
  The pipeline outcome records the failure only (`Outcome.failure`); the kind stays
  available in `Query.Fails` for semantics that need it (exception handling).

Divergence is not a permitted outcome of this fragment (finite input, no recursion);
resource exhaustion / quotas are outside the formal model (trust boundary). Whether
BigQuery's behaviour is contained in these outcomes is an external conformance obligation
(`TrustBoundary.EngineConformance`).
-/

namespace Flowtract.GoogleSql

/-- Resolved scalar expression.

意味: 名前解決を終えた SQL の式。列の参照、定数、関数（演算子や AND・OR を含む）の呼び出しのいずれか。

例: `amount + 1`（列の参照と定数 `1` を引数にした `+` の呼び出し）。 -/
inductive Expr where
  | col (i : Nat)
  | lit (t : SqlType) (v : Value)
  | call (f : FnRef) (sig : Signature) (args : List Expr)

/-- Call of a registry function (not `SAFE.`). -/
abbrev Expr.fn (id : FnId) (sig : Signature) (args : List Expr) : Expr := .call ⟨id, false⟩ sig args

/-! ### Decidable equality (the derive handler does not cover the nested list) -/

mutual
def Expr.beq : Expr → Expr → Bool
  | .col i, .col j => i == j
  | .lit t v, .lit t' v' => t == t' && v == v'
  | .call f o as, .call g o' bs => f == g && o == o' && Expr.beqList as bs
  | _, _ => false
def Expr.beqList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Expr.beqList as bs
  | _, _ => false
end

mutual
theorem Expr.beq_iff : ∀ a b : Expr, a.beq b = true ↔ a = b
  | .col i, b => by cases b <;> simp [Expr.beq]
  | .lit t v, b => by cases b <;> simp [Expr.beq]
  | .call f o as, b => by
    cases b with
    | call g o' bs => simp [Expr.beq, Expr.beqList_iff as bs, and_assoc]
    | _ => simp [Expr.beq]
theorem Expr.beqList_iff : ∀ as bs : List Expr, Expr.beqList as bs = true ↔ as = bs
  | [], bs => by cases bs <;> simp [Expr.beqList]
  | a :: as, bs => by
    cases bs with
    | nil => simp [Expr.beqList]
    | cons b bs => simp [Expr.beqList, Expr.beq_iff a b, Expr.beqList_iff as bs]
end

instance : DecidableEq Expr := fun a b => decidable_of_iff _ (Expr.beq_iff a b)

/-- 意味: 検証対象の SQL クエリ（`SELECT 式の並び FROM テーブル WHERE 条件` の形）。参照元テーブル、SELECT の式、WHERE の条件、ORDER BY、LIMIT から成る。

例: `SELECT amount + 1 FROM orders WHERE amount > 0`。 -/
structure Query where
  source : String
  /-- 意味: SELECT 句に書かれた式の並び（出力の各列を計算する式）。例: `amount + 1`。 -/
  select : List Expr
  /-- 意味: WHERE 句の条件式。TRUE になった行だけが残る。例: `amount > 0`。 -/
  filter : Expr
  /-- ORDER BY keys. Order-dependent processing has no formal semantics yet (I-04). -/
  orderBy : List Expr := []
  /-- LIMIT. Order-dependent without ORDER BY; no formal semantics yet (I-04). -/
  limit : Option Nat := none
  deriving DecidableEq

/-- Queries whose semantics is formalized: no order-dependent clause (I-04).

意味: クエリに順序に依存する句（ORDER BY、LIMIT）が無いこと。形式的な意味が定義されているのは、この形のクエリだけである。

例: `SELECT amount FROM orders WHERE amount > 0` は該当する。`... LIMIT 10` を付けると該当しない。 -/
def Query.OrderFree (q : Query) : Prop := q.orderBy = [] ∧ q.limit = none

instance (q : Query) : Decidable q.OrderFree := by unfold Query.OrderFree; infer_instance

/-- Input database: named tables (bags). `none` = table absent.

意味: クエリの入力となるデータベース。テーブル名ごとに、その内容（無ければ「存在しない」）を与える。

例: `orders` には3行の内容があり、`customers` は存在しない、というデータベース。 -/
abbrev Database := String → Option Table

/-! ## Expressions -/

mutual
/-- `res` is a permitted result of the expression on row `r`.

意味: 式の意味。ある行の上で式を評価したとき、どの結果（値またはエラー）が許されるかを定める関係。関数呼び出しの意味は関数レジストリの定義だけで決まる。

例: `amount` が `120` の行の上で、式 `amount + 1` の許される結果は値 `121`。 -/
def Expr.Sem (env : Env) (r : Row) : Expr → Res → Prop
  | .col i, res =>
    res = (match r[i]? with
      | some v => .ok v
      | none => .error .unknownColumn)
  | .lit _ v, res => res = .ok v
  | .call f sig args, res =>
    ∃ rs, Expr.SemAll env r args rs ∧ env.reg.Apply env.ctx f sig rs res
/-- The expressions have the results `rs`, position by position. -/
def Expr.SemAll (env : Env) (r : Row) : List Expr → List Res → Prop
  | [], rs => rs = []
  | a :: as, rs => ∃ x rest, a.Sem env r x ∧ Expr.SemAll env r as rest ∧ rs = x :: rest
end

mutual
/-- Every call in the expression has a usable registry entry, i.e. a formal meaning.

意味: 式が対応範囲に入っていること。式に現れるすべての関数呼び出しが、関数レジストリに使用可能な定義を持つ。

例: `amount + 1` は対応範囲に入る。レジストリに無い関数を呼ぶ式は入らない。 -/
def Expr.supported (g : Registry) : Expr → Bool
  | .col _ => true
  | .lit _ _ => true
  | .call f sig args => (g.entry f sig).isSome && Expr.supportedList g args
/-- 意味: 式の並びのすべての式が対応範囲に入っていること（`Expr.supported` を各式に当てはめたもの）。 -/
def Expr.supportedList (g : Registry) : List Expr → Bool
  | [] => true
  | a :: as => a.supported g && Expr.supportedList g as
end

mutual
/-- Every function call in the expression, with its resolved signature. -/
def Expr.calls : Expr → List (FnRef × Signature)
  | .col _ => []
  | .lit _ _ => []
  | .call f sig args => (f, sig) :: Expr.callsList args
def Expr.callsList : List Expr → List (FnRef × Signature)
  | [] => []
  | a :: as => a.calls ++ Expr.callsList as
end

mutual
/-- 題名: 式が対応範囲内と判定されるのは、式の中のすべての関数呼び出しに登録簿の定義があるとき、かつそのときに限る

An expression is supported exactly when every call in it has a usable registry entry. -/
theorem Expr.supported_iff (g : Registry) : ∀ e : Expr,
    e.supported g = true ↔ ∀ x ∈ e.calls, (g.entry x.1 x.2).isSome = true
  | .col _ => by simp [Expr.supported, Expr.calls]
  | .lit _ _ => by simp [Expr.supported, Expr.calls]
  | .call f sig args => by
    simp [Expr.supported, Expr.calls, Expr.supportedList_iff g args]
theorem Expr.supportedList_iff (g : Registry) : ∀ es : List Expr,
    Expr.supportedList g es = true ↔ ∀ x ∈ Expr.callsList es, (g.entry x.1 x.2).isSome = true
  | [] => by simp [Expr.supportedList, Expr.callsList]
  | a :: as => by
    simp only [Expr.supportedList, Expr.callsList, Bool.and_eq_true, List.mem_append,
      Expr.supported_iff g a, Expr.supportedList_iff g as]
    exact ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (Or.inl hx),
      fun x hx => h x (Or.inr hx)⟩⟩
end

/-- The calls of a query: filter and SELECT list.

意味: クエリに現れる関数呼び出しの一覧（WHERE の条件と SELECT の式の両方から集めたもの）。それぞれ、関数と解決済みのシグネチャ（引数の型と結果の型）の組。

例: `SELECT amount + 1 FROM orders WHERE amount > 0` では、`+` と `>` の2つの呼び出し。 -/
def Query.calls (q : Query) : List (FnRef × Signature) :=
  q.filter.calls ++ Expr.callsList q.select

/-! ## Queries -/

/-- What the query makes of one input row: `some out` — the row is kept and projected to
`out`; `none` — the filter drops it. -/
def Query.RowSem (env : Env) (q : Query) (r : Row) (x : Option Row) : Prop :=
  ∃ v, q.filter.Sem env r (.ok v) ∧
    ((v.asBool = .ok (some true) ∧ ∃ out, Expr.SemAll env r q.select (okAll out) ∧ x = some out) ∨
     (∃ b, v.asBool = .ok b ∧ b ≠ some true ∧ x = none))

/-- The row may make the query fail with error `e`: an error in the filter, a filter value
that is not BOOL, or an error in the SELECT list. -/
def Query.RowErr (env : Env) (q : Query) (r : Row) (e : SqlError) : Prop :=
  q.filter.Sem env r (.error e) ∨
  (∃ v, q.filter.Sem env r (.ok v) ∧ v.asBool = .error e) ∨
  (∃ rs, Expr.SemAll env r q.select rs ∧ .error e ∈ rs)

/-- The query may fail with error kind `e`. -/
def Query.Fails (env : Env) (q : Query) (db : Database) (e : SqlError) : Prop :=
  (db q.source = none ∧ e = .unknownTable) ∨
  ∃ rows, db q.source = some rows ∧ ∃ r ∈ rows, q.RowErr env r e

/-- Source semantics of an order-free query as a relation of permitted outcomes. -/
def srcCore (env : Env) (q : Query) : Semantics Database Table := fun db o =>
  (∃ rows xs t, db q.source = some rows ∧ Pointwise (q.RowSem env) rows xs ∧
      o = .success t ∧ List.Perm (xs.filterMap id) t) ∨
  (o = .failure ∧ ∃ e, q.Fails env db e)

/-- Source semantics. For order-dependent queries (I-04) no meaning is formalized: every
outcome is permitted (trivial over-approximation). Lowering rejects them, and the
verification rejects every pipeline that does not lower.

意味: SQL クエリの意味（変換前の側）。入力データベースごとに、許される実行結果（成功して得られるテーブル、または失敗）を定める。順序に依存するクエリには意味を定めておらず、どの結果も許されるものとして扱う。

例: `SELECT amount FROM orders WHERE amount > 0` は、`orders` の行のうち `amount` が正のものを、任意の並び順で返して成功する。 -/
def srcSem (env : Env) (q : Query) : Semantics Database Table := fun db o =>
  if q.OrderFree then srcCore env q db o else True

end Flowtract.GoogleSql

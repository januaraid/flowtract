import Flowtract.GoogleSql.Source
import Flowtract.GoogleSql.CoreFns

/-!
# Flowtract.GoogleSql.CoreSem — the core operators as expressions

Constructors for calls of core entries with their resolved signatures, and what these
calls mean as expressions, in **every registry that includes the core entries**:

* `conn_sem` — `a AND b` / `a OR b`: the results permitted by `Conn.Out` for a result of
  each operand;
* `isNull_col_sem` — `c IS NULL` on a column;
* `not_sem` — `NOT e` on an operand that has a value.
-/

namespace Flowtract.GoogleSql

def Conn.id : Conn → FnId
  | .and => "$and"
  | .or => "$or"

/-- `a AND b` / `a OR b`. -/
def Expr.conn (c : Conn) (a b : Expr) : Expr := .fn c.id connSig [a, b]

/-- `e IS NULL`, for an operand of type `t`. -/
def Expr.isNull (t : SqlType) (e : Expr) : Expr := .fn "$is_null" ⟨[t], .bool⟩ [e]

/-- `NOT e`. -/
def Expr.not (e : Expr) : Expr := .fn "$not" notSig [e]

section
variable {env : Env} (h : env.reg.IncludesCore)
include h

theorem conn_entry (c : Conn) : env.reg.entry ⟨c.id, false⟩ connSig = some (connSig' c) := by
  cases c
  · exact (h.entry connSig (sp := andSpec) (by simp [Registry.core]) rfl).trans rfl
  · exact (h.entry connSig (sp := orSpec) (by simp [Registry.core]) rfl).trans rfl

/-- 題名: 中核の関数を含む登録簿では、AND・OR の式に許される結果は、両方のオペランドの結果に AND・OR の規則が許す結果に等しい

Meaning of AND / OR: any result `Conn.Out` permits for a result of each operand. -/
theorem conn_sem (c : Conn) (a b : Expr) (r : Row) (res : Res) :
    (Expr.conn c a b).Sem env r res ↔
      ∃ ra rb, a.Sem env r ra ∧ b.Sem env r rb ∧ c.Out ra rb res := by
  simp only [Expr.conn, Expr.fn, Expr.Sem, Expr.SemAll]
  constructor
  · rintro ⟨rs, ⟨ra, _, hra, ⟨rb, _, hrb, rfl, rfl⟩, rfl⟩, hap⟩
    exact ⟨ra, rb, hra, hrb, (Registry.apply_form (conn_entry h c) rfl rfl _ _ _).1 hap⟩
  · rintro ⟨ra, rb, hra, hrb, hout⟩
    exact ⟨[ra, rb], ⟨ra, _, hra, ⟨rb, _, hrb, rfl, rfl⟩, rfl⟩,
      (Registry.apply_form (conn_entry h c) rfl rfl _ _ _).2 hout⟩

theorem isNull_entry (t : SqlType) :
    env.reg.entry ⟨"$is_null", false⟩ ⟨[t], .bool⟩ = some isNullAny :=
  (h.entry _ (sp := isNullSpec) (by simp [Registry.core]) rfl).trans rfl

/-- Meaning of `IS NULL` on a column. -/
theorem isNull_col_sem (t : SqlType) (c : Nat) (r : Row) (res : Res) :
    (Expr.isNull t (.col c)).Sem env r res ↔
      res = (match r[c]? with
        | some v => .ok (Value.bool v.isNone)
        | none => .error .unknownColumn) := by
  simp only [Expr.isNull, Expr.fn, Expr.Sem, Expr.SemAll]
  cases hv : r[c]? with
  | none =>
    constructor
    · rintro ⟨rs, ⟨x, _, rfl, rfl, rfl⟩, hap⟩
      exact (eagerLift_error _ _ _).1
        ((Registry.apply_eager (isNull_entry h t) rfl rfl _ _ _).1 hap)
    · rintro rfl
      exact ⟨_, ⟨_, _, rfl, rfl, rfl⟩,
        (Registry.apply_eager (isNull_entry h t) rfl rfl _ _ _).2 ((eagerLift_error _ _ _).2 rfl)⟩
  | some v =>
    constructor
    · rintro ⟨rs, ⟨x, _, rfl, rfl, rfl⟩, hap⟩
      exact (Registry.apply_fn (isNull_entry h t) rfl rfl rfl _ [v] _).1 hap
    · rintro rfl
      exact ⟨_, ⟨_, _, rfl, rfl, rfl⟩,
        (Registry.apply_fn (isNull_entry h t) rfl rfl rfl _ [v] _).2 rfl⟩

theorem not_entry : env.reg.entry ⟨"$not", false⟩ notSig = some notBool :=
  (h.entry _ (sp := notSpec) (by simp [Registry.core]) rfl).trans rfl

/-- Meaning of `NOT e` when `e` has exactly the value `v`. -/
theorem not_sem (e : Expr) (r : Row) (v : Value) (he : ∀ x, e.Sem env r x ↔ x = .ok v)
    (res : Res) : (Expr.not e).Sem env r res ↔ res = strict1 notD [v] := by
  simp only [Expr.not, Expr.fn, Expr.Sem, Expr.SemAll]
  constructor
  · rintro ⟨rs, ⟨x, _, hx, rfl, rfl⟩, hap⟩
    rw [(he x).1 hx] at hap
    exact (Registry.apply_fn (not_entry h) rfl rfl rfl _ [v] _).1 hap
  · rintro rfl
    exact ⟨_, ⟨_, _, (he _).2 rfl, rfl, rfl⟩,
      (Registry.apply_fn (not_entry h) rfl rfl rfl _ [v] _).2 rfl⟩

end

end Flowtract.GoogleSql

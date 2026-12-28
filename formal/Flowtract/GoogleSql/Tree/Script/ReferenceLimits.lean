import Flowtract.GoogleSql.Tree.PlainCall
import Flowtract.GoogleSql.Tree.Script.ReferenceSaid

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceLimits — the functions of the limits mean what the limits of a variable mean

The analyzer gives `CAST(e AS STRING(10))` as a CAST with the parameters of the type, which `Tree.Read` writes as a call of a function of its own (`typeLengthName`, `typeDigitsName`). `Reference.fitted` says what the limit of a
variable does. Here: both are the same, for every meaning in which no contract has the names of these functions.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err)

theorem one_typed {u : Ty} {t : Core.SqlType} (h : u.sql? = some t) (name : String) : (expand (limitFn name u 1).sig.args []).mapM (·.bind (·.sql?)) = some [t, .int64] := by
  show [some u, some (.simple "INT64")].mapM (·.bind (·.sql?)) = _
  simp [h, Ty.sql?]

theorem two_typed {u : Ty} {t : Core.SqlType} (h : u.sql? = some t) (name : String) : (expand (limitFn name u 2).sig.args []).mapM (·.bind (·.sql?)) = some [t, .int64, .int64] := by
  show [some u, some (.simple "INT64"), some (.simple "INT64")].mapM (·.bind (·.sql?)) = _
  simp [h, Ty.sql?]

/-- 題名: 長さと桁数の制限を当てはめる関数は、外部の処理として宣言されていなければ、変数の制限と同じことをする

変数:
* `D` — 登録された宣言
* `w` — 世界
* `node` — ノード -/
theorem limiting_meaning {D : Decls} {w : Core.World} {node : String} (hD : ∀ e ∈ D.externs, e.name ≠ typeLengthName ∧ e.name ≠ typeDigitsName) : (meaning D w node).Limiting := by
  refine ⟨fun u s v => (ite_eq_left rfl).mpr rfl, fun {u l name ns} h v => ?_⟩
  have hn : name = typeLengthName ∨ name = typeDigitsName := by cases h <;> simp
  have h1 : scalarCallee D (limitFn name u ns.length) = none := leaf_of (List.all_eq_true.2 fun e he => decide_eq_true (by
    show e.name ≠ name
    rcases hn with rfl | rfl
    · exact (hD e he).1
    · exact (hD e he).2))
  have h2 : freshOf (limitFn name u ns.length).name = none := by
    show freshOf name = none
    rcases hn with rfl | rfl <;> decide +kernel
  -- the function that the name and the types choose
  have key : ∀ {k : Core.TypeLimit}, typedOf (limitFn name u ns.length) = some (.lib (.nested (.limit k))) → fitted l v = k.app (v :: ns.map fun n : Nat => some (.int n)) →
      (meaning D w node).scalar (limitFn name u ns.length) [] u (v :: ns.map fun n : Nat => some (.int n)) (fitted l v) := fun {k} h3 h4 => by
    simp only [meaning, h1, h2]
    refine ⟨.fn (.lib (.nested (.limit k))), by unfold calledFor; rw [h3]; rfl, h4.trans ?_⟩
    rfl
  cases h with
  | chars hu =>
    have h3 : typedOf (limitFn typeLengthName u 1) = some (.lib (.nested (.limit (.chars)))) := by
      unfold typedOf
      rw [one_typed hu, show (limitFn _ u 1).sig.ret.type = some u from rfl]
      simp only [Option.bind_some, hu]
      rfl
    exact key h3 (by cases v <;> rfl)
  | octets hu =>
    have h3 : typedOf (limitFn typeLengthName u 1) = some (.lib (.nested (.limit (.octets)))) := by
      unfold typedOf
      rw [one_typed hu, show (limitFn _ u 1).sig.ret.type = some u from rfl]
      simp only [Option.bind_some, hu]
      rfl
    exact key h3 (by cases v <;> rfl)
  | @digits b _ hu =>
    have h3 : typedOf (limitFn typeDigitsName u 1) = some (.lib (.nested (.limit (.digits b)))) := by
      unfold typedOf
      rw [one_typed hu, show (limitFn _ u 1).sig.ret.type = some u from rfl]
      simp only [Option.bind_some, hu]
      cases b <;> rfl
    exact key h3 (by cases b <;> cases v <;> rfl)
  | @scaled b _ _ hu =>
    have h3 : typedOf (limitFn typeDigitsName u 2) = some (.lib (.nested (.limit (.digits b)))) := by
      unfold typedOf
      rw [two_typed hu, show (limitFn _ u 2).sig.ret.type = some u from rfl]
      simp only [Option.bind_some, hu]
      cases b <;> rfl
    exact key h3 (by cases b <;> cases v <;> rfl)

end Flowtract.GoogleSql.Tree.Reference

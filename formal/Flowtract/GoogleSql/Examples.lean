import Flowtract.GoogleSql.Lowering
import Flowtract.GoogleSql.CoreSem

/-!
# Flowtract.GoogleSql.Examples — consequences of the semantics a reviewer can check by eye

* `conn_null_error`, `conn_nondeciding_error` (general): `NULL AND <error>` may give NULL or
  the error; `TRUE AND <error>` gives the error only.
* `conn_absorbs_error` (general): `FALSE AND <error>` and `TRUE OR <error>` may succeed or
  fail — the evaluation order of AND / OR is not fixed.
* `add_overflow`: INT64 overflow of `+` is an error, never wrap-around.
* `unknown_function_rejected`, `uncovered_signature_rejected`,
  `conflicting_signatures_rejected` (general): a call without a registry entry for its
  function, without exactly one entry for its resolved signature, does not lower.
* `badLower_unsound`: the translation obligation `LoweringSound` is refutable — the
  typical NULL bug (`x IS NULL` translated to `x = NULL`) is **not** sound.

`SAFE.ABS` is in `Flowtract.GoogleSql.CoreFns` (`safe_abs_min`).
-/

namespace Flowtract.GoogleSql.Examples

open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.IR

/-- 題名: 中核の関数を含む登録簿で、AND・OR の左の項が結果を決める値を、右の項がエラーを許すなら、その決まる値もエラーも許される結果である

In a registry that includes the core functions: when the left operand permits the value
that decides alone and the right operand permits an error, both the decided value and
the error are permitted results. -/
theorem conn_absorbs_error (env : Env) (h : env.reg.IncludesCore) (r : Row) (c : Conn)
    (a b : Expr) (e : SqlError) (ha : a.Sem env r (.ok (Value.bool c.absorbing)))
    (hb : b.Sem env r (.error e)) :
    (Expr.conn c a b).Sem env r (.ok (Value.bool c.absorbing)) ∧
    (Expr.conn c a b).Sem env r (.error e) :=
  ⟨(conn_sem h c a b r _).2 ⟨_, _, ha, hb, Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)⟩,
    (conn_sem h c a b r _).2 ⟨_, _, ha, hb, Or.inl ⟨e, Or.inr rfl, rfl⟩⟩⟩

/-- 題名: 中核の関数を含む登録簿で、AND・OR の片方が NULL を、もう片方がエラーを許すなら、どちらの並びでも NULL もエラーも許される結果である

In a registry that includes the core functions: when one operand permits NULL and the
other permits an error, both NULL and the error are permitted results (in either order
of the operands). In a filter the NULL drops the row, so
`WHERE keep AND ABS(x) = 1` may succeed where `keep` is NULL and `ABS(x)` fails — the
behaviour observed on BigQuery for AND; for OR the same freedom is the implementer's
judgement. -/
theorem conn_null_error (env : Env) (h : env.reg.IncludesCore) (r : Row) (c : Conn)
    (a b : Expr) (e : SqlError) (ha : a.Sem env r (.ok none)) (hb : b.Sem env r (.error e)) :
    (Expr.conn c a b).Sem env r (.ok none) ∧ (Expr.conn c a b).Sem env r (.error e) ∧
      (Expr.conn c b a).Sem env r (.ok none) ∧ (Expr.conn c b a).Sem env r (.error e) :=
  ⟨(conn_sem h c a b r _).2 ⟨_, _, ha, hb, Or.inr (Or.inr (Or.inl ⟨⟨e, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩))⟩,
    (conn_sem h c a b r _).2 ⟨_, _, ha, hb, Or.inl ⟨e, Or.inr rfl, rfl⟩⟩,
    (conn_sem h c b a r _).2 ⟨_, _, hb, ha, Or.inr (Or.inr (Or.inl ⟨⟨e, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩))⟩,
    (conn_sem h c b a r _).2 ⟨_, _, hb, ha, Or.inl ⟨e, Or.inl rfl, rfl⟩⟩⟩

/-- 題名: 中核の関数を含む登録簿で、AND・OR の左の項が結果を決めない値だけを、右の項がエラーだけを許すなら、許される結果はそのエラーだけである

In a registry that includes the core functions: when the left operand permits only TRUE
for AND (only FALSE for OR: the value that does not decide) and the right operand permits
only an error, that error is the only permitted result. The widened freedom concerns
NULL only. -/
theorem conn_nondeciding_error (env : Env) (h : env.reg.IncludesCore) (r : Row) (c : Conn)
    (a b : Expr) (e : SqlError) (res : Res)
    (ha : ∀ ra, a.Sem env r ra → ra = .ok (Value.bool (!c.absorbing)))
    (hb : ∀ rb, b.Sem env r rb → rb = .error e)
    (hres : (Expr.conn c a b).Sem env r res) : res = .error e := by
  obtain ⟨ra, rb, hra, hrb, hout⟩ := (conn_sem h c a b r res).1 hres
  cases ha ra hra
  cases hb rb hrb
  rcases hout with ⟨e', he | he, rfl⟩ | ⟨habs | habs, _⟩ | ⟨⟨e', ⟨he, _⟩ | ⟨he, _⟩⟩, _⟩ |
    ⟨x, y, _, hy, _⟩
  · cases he
  · cases he; rfl
  · cases c <;> cases habs
  · cases habs
  · cases he
  · cases he
  · cases hy

/-- `9223372036854775807 + 1` has exactly one permitted result: the overflow error. -/
theorem add_overflow (c : Ctx) (res : Res) :
    Registry.core.Apply c ⟨"$add", false⟩ (intInt .int64)
      [.ok (Value.int int64Max), .ok (Value.int 1)] res ↔ res = .error .overflow :=
  Registry.apply_fn (s := addInt) (vs := [Value.int int64Max, Value.int 1]) rfl rfl rfl rfl c res

/-- 題名: 登録簿に無い関数の呼び出しは、変換できない

A call of a function that is not in the registry is rejected by lowering. -/
theorem unknown_function_rejected (g : Registry) (f : FnRef) (sig : Signature)
    (args : List Expr) (h : g.find f.id = none) : lowerE g (.call f sig args) = none := by
  simp [lowerE, Registry.entry, h]

/-- 題名: 登録簿にある関数でも、呼び出しのシグネチャに合う定義が無ければ、変換できない

A call with a resolved signature that no entry of the function covers is rejected:
formalizing one signature of a function does not make its other signatures pass. -/
theorem uncovered_signature_rejected (g : Registry) (f : FnRef) (sig : Signature)
    (args : List Expr) (sp : FnSpec) (h : g.find f.id = some sp) (hs : sp.resolve sig = none) :
    lowerE g (.call f sig args) = none := by
  simp [lowerE, Registry.entry, h, hs]

/-- 題名: 1 つの呼び出しを関数の 2 つの異なる定義が覆う呼び出しは、変換できない

A call whose resolved signature is covered by two different entries of its function
is rejected: competing entries never give a meaning, whatever their order. -/
theorem conflicting_signatures_rejected (g : Registry) (f : FnRef) (sig : Signature)
    (args : List Expr) (sp : FnSpec) (h : g.find f.id = some sp) (a b : SigSpec)
    (ha : a ∈ sp.sigs) (hb : b ∈ sp.sigs) (hab : a ≠ b) (hca : a.covers sig = true)
    (hcb : b.covers sig = true) : lowerE g (.call f sig args) = none :=
  uncovered_signature_rejected g f sig args sp h (FnSpec.resolve_conflict ha hb hab hca hcb)

/-! ### A NULL-incorrect lowering is refuted -/

def env₀ : Env := ⟨Registry.core, ⟨0, "UTC", "", fun _ => none⟩⟩

/-- `x = NULL` on column 0. -/
def eqNull : IExpr := .app "$equal" false (intInt .bool) [.ref 0, .const .int64 none]

/-- `SELECT c0 FROM t WHERE c0 IS NULL`. -/
def qIsNull : Query :=
  { source := "t", select := [.col 0], filter := Expr.isNull .int64 (.col 0) }

/-- Common bug: translating `c0 IS NULL` into `c0 = NULL`; otherwise the proved lowering. -/
def badLowerQ (q : Query) : Option Plan :=
  (lowerQ Registry.core q).map fun p =>
    if q.filter = Expr.isNull .int64 (.col 0) then { p with pred := eqNull } else p

def dbNull : Database := fun t => if t = "t" then some [[none]] else none

theorem eqNull_null (res : Res) (h : IEval env₀ [none] eqNull res) : res = .ok none := by
  cases h with
  | app hargs hap =>
    cases hargs with
    | cons h1 hrest =>
      cases hrest with
      | cons h2 hnil =>
        cases hnil
        cases h2
        cases h1 with
        | ref hv =>
          cases hv
          exact (Registry.apply_fn (s := cmpInt equalD) (vs := [none, none]) rfl rfl rfl rfl _ _).1 hap
        | refMissing hv => cases hv

/-- 題名: 例: `c0 IS NULL` を `c0 = NULL` に変える誤った実行計画への変換は、意味を保存しない -/
theorem badLower_unsound : ¬ LoweringSound badLowerQ (srcSem env₀) (irSem env₀) := by
  intro h
  have hl : badLowerQ qIsNull = some ⟨"t", eqNull, [.ref 0]⟩ := rfl
  have hsrc : srcSem env₀ qIsNull dbNull (.success [[none]]) := by
    simp only [srcSem, show qIsNull.OrderFree from ⟨rfl, rfl⟩, ↓reduceIte]
    refine Or.inl ⟨[[none]], [some [none]], _, rfl, .cons ?_ .nil, rfl, List.Perm.refl _⟩
    refine ⟨Value.bool true, (isNull_col_sem core_includesCore .int64 0 [none] _).2 rfl,
      Or.inl ⟨rfl, [none], ?_, rfl⟩⟩
    simp [qIsNull, Expr.SemAll, Expr.Sem, okAll]
  have hir := (h _ _ hl dbNull _).1 hsrc
  rcases hir with ⟨rows, xs, t, hrows, hp, ht, hperm⟩ | ⟨ho, _⟩
  · cases ht
    cases (show some [[none]] = some rows from hrows)
    cases hp with
    | cons hrow hnil =>
      cases hnil
      cases hrow with
      | keep hpred _ => cases eqNull_null _ hpred
      | dropFalse hpred => cases eqNull_null _ hpred
      | dropNull _ => exact absurd hperm.length_eq (by decide)
  · cases ho

end Flowtract.GoogleSql.Examples

import Flowtract.Sql.CoreSem

/-!
# Flowtract.Assumption — data assumptions and generated check queries (REQ-09, REQ-10, D03)

An assumption is a named predicate on the input database. For checkable assumptions a
check query is *generated in the source SQL language* and its meaning is proved against
the source semantics, for every registry that includes the core entries:

* `check_sound`    : if the engine may return an empty successful result, the assumption
                     holds on that database (no false "pass");
* `check_complete` : if the assumption holds, an empty successful result is permitted;
* `check_result_empty` : if the assumption holds, the empty result is the only
                     successful result.

Binding the check to the *same snapshot* as the verified run is part of the gate
(`Flowtract.Gate`) and of the trust boundary (`SnapshotBinding`).

Covered: `notNull`. Further assumption forms (uniqueness, referential integrity, ranges,
freshness) are listed as next work.
-/

namespace Flowtract.Assumption

open Flowtract Flowtract.Sql

/-- 意味: 入力データについての前提の形。証明が成り立つために入力データが満たしているはずの
条件で、検査クエリを生成して実データで確かめられる。現在ある形は「ある列が NULL でない」の
一つだけ。

例: 「テーブル `orders` が存在し、その `customer_id` 列はどの行でも NULL でない」。 -/
inductive Assumption where
  /-- Table exists and column `col` exists and is non-NULL in every row. `ty` is the type
  of the column: the generated check query needs it for the signature of `IS NULL`. -/
  | notNull (table : String) (col : Nat) (ty : SqlType)
  deriving DecidableEq, Repr

/-- 意味: 前提が、あるデータベースの上で実際に成り立っていること。「NULL でない」の前提では、
そのテーブルがデータベースにあり、どの行でも指定の列に NULL でない値が入っていること。

例: `orders` の全行で `customer_id` に値が入っているデータベースでは、前提「`orders` の
`customer_id` 列は NULL でない」が成り立つ。 -/
def Assumption.Holds (db : Database) : Assumption → Prop
  | .notNull t c _ => ∃ rows, db t = some rows ∧ ∀ r ∈ rows, ∃ x, r[c]? = some (some x)

/-- Generated violation query: returns the violating rows
(`SELECT c FROM t WHERE c IS NULL`).

意味: 前提から生成する検査クエリ。前提に違反する行を返すクエリで、結果が空なら違反なし。

例: 前提「`orders` の `customer_id` 列は NULL でない」に対する
`SELECT customer_id FROM orders WHERE customer_id IS NULL`。 -/
def Assumption.checkQuery : Assumption → Query
  | .notNull t c ty => { source := t, select := [.col c], filter := Expr.isNull ty (.col c) }

/-- The check passes when the engine returns a successful, empty result (0 violations).

意味: 前提の検査が合格すること。その前提の検査クエリをデータベースの上で実行した結果として、
成功かつ空の結果（違反 0 件）がありうること。

例: `orders` に `customer_id` が NULL の行が 1 件もないとき、検査クエリは空の結果で成功し、
検査は合格する。 -/
def CheckPasses (env : Env) (a : Assumption) (db : Database) : Prop :=
  srcSem env a.checkQuery db (.success [])

section
variable {env : Env} (hreg : env.reg.IncludesCore)
include hreg

/-- A row the violation query drops has a non-NULL value in the column. -/
theorem dropped_nonNull (t : String) (c : Nat) (ty : SqlType) (r : Row)
    (h : (Assumption.notNull t c ty).checkQuery.RowSem env r none) : ∃ x, r[c]? = some (some x) := by
  obtain ⟨v, hv, hcase⟩ := h
  rw [show (Assumption.notNull t c ty).checkQuery.filter = Expr.isNull ty (.col c) from rfl,
    isNull_col_sem hreg] at hv
  cases hc : r[c]? with
  | none => simp [hc] at hv
  | some w =>
    cases w with
    | some x => exact ⟨x, rfl⟩
    | none =>
      simp only [hc, Option.isNone_none, Except.ok.injEq] at hv
      subst hv
      rcases hcase with ⟨_, _, _, hx⟩ | ⟨b, hb, hne, _⟩
      · cases hx
      · cases hb
        exact absurd rfl hne

/-- A row with a non-NULL value is dropped, and nothing else may happen to it. -/
theorem nonNull_dropped (t : String) (c : Nat) (ty : SqlType) (r : Row) (x : Datum) (hx : r[c]? = some (some x))
    (y : Option Row) : (Assumption.notNull t c ty).checkQuery.RowSem env r y ↔ y = none := by
  simp only [Query.RowSem]
  rw [show (Assumption.notNull t c ty).checkQuery.filter = Expr.isNull ty (.col c) from rfl]
  simp only [isNull_col_sem hreg, hx, Option.isNone_some, Except.ok.injEq]
  constructor
  · rintro ⟨v, rfl, ⟨ht, _⟩ | ⟨_, _, _, rfl⟩⟩
    · cases ht
    · rfl
  · rintro rfl
    exact ⟨_, rfl, Or.inr ⟨some false, rfl, by simp, rfl⟩⟩

/-- **検査クエリが合格なら、前提は成り立つ。** 前提から生成した検査クエリが、ある
データベースの上で違反する行なし（空の結果）で成功するなら、その前提はそのデータ
ベースで成り立つ。

変数:
* `env` — SQL の意味を定める環境（関数や演算子の登録簿を含み、基本の項目を備えるもの）。例: BigQuery の標準の関数と演算子を登録した環境
* `a` — 検査される前提。例: 「`orders` の `customer_id` 列は NULL でない」
* `db` — 検査クエリを実行したデータベース。例: 検証時のスナップショットにあるテーブル群 -/
theorem check_sound (a : Assumption) (db : Database) (h : CheckPasses env a db) :
    a.Holds db := by
  cases a with
  | notNull t c ty =>
    simp only [CheckPasses, srcSem, show (Assumption.notNull t c ty).checkQuery.OrderFree from
      ⟨rfl, rfl⟩, ↓reduceIte] at h
    rcases h with ⟨rows, xs, t', hdb, hp, ho, hperm⟩ | ⟨ho, _⟩
    · cases ho
      have hnil : xs.filterMap id = [] := List.perm_nil.1 hperm
      refine ⟨rows, hdb, fun r hr => ?_⟩
      obtain ⟨y, hy, hrow⟩ := hp.left r hr
      have : y = none := by
        cases y with
        | none => rfl
        | some out => simpa using List.filterMap_eq_nil_iff.1 hnil (some out) hy
      exact dropped_nonNull hreg t c ty r (this ▸ hrow)
    · cases ho

/-- If the assumption holds, **every** successful result the source semantics permits for
its check query is empty. -/
theorem check_result_empty (a : Assumption) (db : Database) (h : a.Holds db) (t : Table)
    (hr : srcSem env a.checkQuery db (.success t)) : t = [] := by
  cases a with
  | notNull tb c ty =>
    obtain ⟨rows, hdb, hall⟩ := h
    simp only [srcSem, show (Assumption.notNull tb c ty).checkQuery.OrderFree from ⟨rfl, rfl⟩,
      ↓reduceIte] at hr
    rcases hr with ⟨rows', xs, t', hdb', hp, ho, hperm⟩ | ⟨ho, _⟩
    · cases ho
      rw [show (Assumption.notNull tb c ty).checkQuery.source = tb from rfl, hdb] at hdb'
      cases hdb'
      have hnil : xs.filterMap id = [] := by
        refine List.filterMap_eq_nil_iff.2 fun y hy => ?_
        obtain ⟨r, hr', hrow⟩ := hp.right y hy
        obtain ⟨x, hx⟩ := hall r hr'
        exact (nonNull_dropped hreg tb c ty r x hx y).1 hrow
      rw [hnil] at hperm
      exact List.perm_nil.1 hperm.symm
    · cases ho

/-- **前提が成り立つなら、検査クエリは合格する。** 成り立っている前提を、検査が誤って
不合格にすることはない。

変数:
* `env` — SQL の意味を定める環境（関数や演算子の登録簿を含み、基本の項目を備えるもの）。例: BigQuery の標準の関数と演算子を登録した環境
* `a` — 成り立っている前提。例: 「`orders` の `customer_id` 列は NULL でない」
* `db` — その前提が成り立っているデータベース。例: `orders` の全行で `customer_id` に値が入っているスナップショット -/
theorem check_complete (a : Assumption) (db : Database) (h : a.Holds db) :
    CheckPasses env a db := by
  cases a with
  | notNull t c ty =>
    obtain ⟨rows, hdb, hall⟩ := h
    simp only [CheckPasses, srcSem, show (Assumption.notNull t c ty).checkQuery.OrderFree from
      ⟨rfl, rfl⟩, ↓reduceIte]
    refine Or.inl ⟨rows, rows.map (fun _ => none), [], hdb, ?_, rfl, ?_⟩
    · refine Pointwise.of_map _ rows fun r hr => ?_
      obtain ⟨x, hx⟩ := hall r hr
      exact (nonNull_dropped hreg t c ty r x hx none).2 rfl
    · rw [List.filterMap_eq_nil_iff.2 (by simp)]

/-- Assumption set as contract admissibility. -/
def AllHold (as : List Assumption) (db : Database) : Prop := ∀ a ∈ as, a.Holds db

/-- All checks passing on a database establishes admissibility of that database and,
as a by-product, a satisfiability witness (REQ-25). The witness may be trivial (e.g.
empty tables); it does not establish business adequacy. -/
theorem checks_establish (as : List Assumption) (db : Database)
    (h : ∀ a ∈ as, CheckPasses env a db) : AllHold as db ∧ ∃ d, AllHold as d :=
  ⟨fun a ha => check_sound hreg a db (h a ha), db, fun a ha => check_sound hreg a db (h a ha)⟩

end

end Flowtract.Assumption

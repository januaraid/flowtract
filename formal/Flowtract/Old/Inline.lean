import Flowtract.Old.Pipeline
import Flowtract.GoogleSql.CoreSem

/-!
# Flowtract.Old.Pipeline.Inline — a reader of a view against the inlined statement

The engine does not evaluate a logical view first and its reader afterwards: it puts the
query of the view into the reader and runs **one** statement, whose expressions it may
evaluate in any order. This file states that statement concretely for the supported
fragment (`inlineQuery`: one reader over one view over one table) and proves that the
meaning of a reader of views (`Pipeline.withViews`) permits **every outcome that the
model of one statement (`GoogleSql.srcSem`) permits for the inlined statement**
(`inlined_permitted`), for a view of the exact fragment.

In particular a failure is permitted whenever an expression of the reader — of its select
list or of its filter — fails on a row of the table the view reads, also on a row that the
filter of the view drops (`reader_fails_on_dropped_row`, the counterexample of the
independent review of E3 turned into a theorem).

What is **not** stated here: the converse (that the model permits nothing else); the same
statement for a chain of views or for a view that may fail (the definition of `withViews`
treats a chain by removing the filter of every view below, and no meaning is claimed for a
view that may fail); and that `inlineQuery` is the statement the engine really runs — that
BigQuery treats a reader of a view as this statement, evaluated in some order, is a trust
boundary (`Flowtract.TrustBoundary`).
-/

namespace Flowtract.Old.Pipeline

open Flowtract Flowtract.GoogleSql

mutual
/-- 意味: 式が読む列の位置が、どれも `n` より小さいこと。

例: 列が 2 つのビューを読む式 `ABS(c0)` は、`n = 2` で true。 -/
def colsBelow (n : Nat) : Expr → Bool
  | .col i => decide (i < n)
  | .lit _ _ => true
  | .call _ _ args => colsBelowList n args
/-- 意味: 式の並びのどの式も、読む列の位置が `n` より小さいこと。 -/
def colsBelowList (n : Nat) : List Expr → Bool
  | [] => true
  | a :: as => colsBelow n a && colsBelowList n as
end

mutual
/-- 意味: ビューを読む式の、列の参照を、ビューの SELECT の式（`sel`。位置の順）で置き換えた式。
ビューのクエリを読む側に展開したときの、読む側の式である。

例: ビューが `SELECT amount, keep FROM …` のとき、読む側の `ABS(c0)` は `ABS(amount)` になる。 -/
def inlineExpr (sel : List Expr) : Expr → Expr
  | .col i =>
    match sel[i]? with
    | some e => e
    | none => .col i
  | .lit t v => .lit t v
  | .call f sig args => .call f sig (inlineList sel args)
/-- 意味: 式の並びのそれぞれに `inlineExpr` を当てはめたもの。 -/
def inlineList (sel : List Expr) : List Expr → List Expr
  | [] => []
  | a :: as => inlineExpr sel a :: inlineList sel as
end

/-- **The inlined statement.** The reader `a` of a view whose query is `qv`, written as
one statement over the table the view reads: the select list of the reader with the
columns of the view replaced by the view's expressions, under the filter
`<filter of the view> AND <filter of the reader>`.

意味: ビュー（クエリ `qv`）を読むクエリ `a` を、ビューが読むテーブルの上の 1 つの文として書いたもの。
SELECT は、読む側の SELECT の式で、ビューの列をビューの式に置き換えたもの。WHERE は、
「ビューの条件 AND 読む側の条件（同じく置き換えたもの）」。実行エンジンが、ビューを読む文を実行する
ときの形である（そうであることは、信頼境界）。

例: ビュー `SELECT amount FROM raw.orders WHERE keep` を読む `SELECT ABS(c0) FROM v WHERE TRUE` は、
`SELECT ABS(amount) FROM raw.orders WHERE keep AND TRUE`。 -/
def inlineQuery (qv a : Query) : Query :=
  { source := qv.source, select := inlineList qv.select a.select,
    filter := Expr.conn .and qv.filter (inlineExpr qv.select a.filter) }

section
variable {env : Env}

mutual
/-- An inlined expression on a row of the table means what the reader's expression means
on the row of the view, when every expression of the view has exactly one result, a
value, on that row. -/
theorem inlineExpr_sem {sel : List Expr} {r out : Row}
    (hsel : ∀ (i : Nat) (e : Expr), sel[i]? = some e →
      ∃ v : Value, out[i]? = some v ∧ ∀ res : Res, e.Sem env r res ↔ res = .ok v) :
    ∀ (e : Expr), colsBelow sel.length e = true → ∀ res,
      (inlineExpr sel e).Sem env r res ↔ e.Sem env out res
  | .col i, hc, res => by
    simp only [colsBelow, decide_eq_true_eq] at hc
    obtain ⟨e, he⟩ : ∃ e, sel[i]? = some e := ⟨sel[i], List.getElem?_eq_getElem hc⟩
    obtain ⟨v, hv, hsem⟩ := hsel i e he
    simp only [inlineExpr, he, Expr.Sem, hv]
    exact hsem res
  | .lit _ _, _, res => Iff.rfl
  | .call f sig args, hc, res => by
    simp only [colsBelow] at hc
    simp only [inlineExpr, Expr.Sem]
    constructor
    · rintro ⟨rs, h1, h2⟩
      exact ⟨rs, (inlineList_sem hsel args hc rs).1 h1, h2⟩
    · rintro ⟨rs, h1, h2⟩
      exact ⟨rs, (inlineList_sem hsel args hc rs).2 h1, h2⟩
theorem inlineList_sem {sel : List Expr} {r out : Row}
    (hsel : ∀ (i : Nat) (e : Expr), sel[i]? = some e →
      ∃ v : Value, out[i]? = some v ∧ ∀ res : Res, e.Sem env r res ↔ res = .ok v) :
    ∀ (es : List Expr), colsBelowList sel.length es = true → ∀ rs,
      Expr.SemAll env r (inlineList sel es) rs ↔ Expr.SemAll env out es rs
  | [], _, rs => Iff.rfl
  | a :: as, hc, rs => by
    simp only [colsBelowList, Bool.and_eq_true] at hc
    simp only [inlineList, Expr.SemAll]
    constructor
    · rintro ⟨x, rest, h1, h2, h3⟩
      exact ⟨x, rest, (inlineExpr_sem hsel a hc.1 x).1 h1, (inlineList_sem hsel as hc.2 rest).1 h2, h3⟩
    · rintro ⟨x, rest, h1, h2, h3⟩
      exact ⟨x, rest, (inlineExpr_sem hsel a hc.1 x).2 h1, (inlineList_sem hsel as hc.2 rest).2 h2, h3⟩
end

/-- The expressions of a select list of the exact fragment: each has exactly one result on
a row of the schema, the value at its position in the computed row. -/
theorem exact_elems (hg : env.reg.Consistent) {s : Schema} {r : Row} (hr : r.HasSchema s) :
    ∀ (es : List Expr) (ts : List SqlType), Expr.typesOf env.reg s es = some ts →
      Expr.exactList env.reg es = true →
      ∃ vs, Expr.evalXs env.reg r es = some vs ∧
        ∀ (i : Nat) (e : Expr), es[i]? = some e →
          ∃ v : Value, vs[i]? = some v ∧ ∀ res : Res, e.Sem env r res ↔ res = .ok v
  | [], _, _, _ => ⟨[], rfl, fun i e h => by simp at h⟩
  | a :: as, ts, ht, hx => by
    obtain ⟨t, rest, hta, htas, -⟩ := Expr.typesOf_cons ht
    simp only [Expr.exactList, Bool.and_eq_true] at hx
    obtain ⟨v, -, hev, hsem⟩ := Expr.exact_sem hg hr a t hta hx.1
    obtain ⟨vs, hevs, hall⟩ := exact_elems hg hr as rest htas hx.2
    refine ⟨v :: vs, by simp [Expr.evalXs, hev, hevs], fun i e hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨v, rfl, hsem⟩
    | succ n =>
      simp only [List.getElem?_cons_succ] at hi
      simpa using hall n e hi

/-- `x AND y` with a value on the left and a value as the result: the result reads as
BOOL, and either the left operand is TRUE and the right operand is a value that reads the
same, or the left operand is not TRUE and neither is the result. -/
theorem and_ok_cases {fv : Value} {b : Option Bool} (hb : fv.asBool = .ok b) {rb : Res}
    {v : Value} (h : Conn.Out .and (.ok fv) rb (.ok v)) :
    ∃ p, v.asBool = .ok p ∧
      ((b = some true ∧ ∃ y, rb = .ok y ∧ y.asBool = .ok p) ∨ (b ≠ some true ∧ p ≠ some true)) := by
  rcases h with ⟨e, _, hres⟩ | ⟨habs, hres⟩ | ⟨hnull, hres⟩ | ⟨x, y, hx, hy, hres⟩
  · cases hres
  · cases hres
    refine ⟨some false, rfl, ?_⟩
    by_cases hbt : b = some true
    · subst hbt
      rcases habs with habs | habs
      · cases habs
        cases hb
      · exact Or.inl ⟨rfl, _, habs, rfl⟩
    · exact Or.inr ⟨hbt, by simp⟩
  · cases hres
    refine ⟨none, rfl, Or.inr ⟨?_, by simp⟩⟩
    obtain ⟨e, h1 | h1⟩ := hnull
    · cases h1.1
    · cases h1.1
      cases hb
      simp
  · cases hx
    cases hy' : y.asBool with
    | error e' => simp [Conn.strict, hb, hy', bind, Except.bind] at hres
    | ok q =>
      simp only [Conn.strict, hb, hy', bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hres
      subst hres
      refine ⟨Conn.op .and b q, Value.asBool_ofBool _, ?_⟩
      by_cases hbt : b = some true
      · subst hbt
        refine Or.inl ⟨rfl, y, hy, ?_⟩
        rw [hy']
        cases q with
        | none => rfl
        | some qq => cases qq <;> rfl
      · refine Or.inr ⟨hbt, ?_⟩
        cases b with
        | none => cases q with
          | none => simp [Conn.op, and3]
          | some qq => cases qq <;> simp [Conn.op, and3]
        | some bb =>
          cases bb with
          | true => exact absurd rfl hbt
          | false => simp [Conn.op, and3]

/-- `x AND y` with a value on the left and an error as the result: the error is the error
of the right operand, or the right operand is a value that is not BOOL. -/
theorem and_err_cases {fv : Value} {b : Option Bool} (hb : fv.asBool = .ok b) {rb : Res}
    {e : SqlError} (h : Conn.Out .and (.ok fv) rb (.error e)) :
    rb = .error e ∨ ∃ y, rb = .ok y ∧ y.asBool = .error e := by
  rcases h with ⟨e', h1, hres⟩ | ⟨_, hres⟩ | ⟨_, hres⟩ | ⟨x, y, hx, hy, hres⟩
  · cases hres
    rcases h1 with h1 | h1
    · cases h1
    · exact Or.inl h1
  · cases hres
  · cases hres
  · cases hx
    refine Or.inr ⟨y, hy, ?_⟩
    cases hy' : y.asBool with
    | error e' =>
      simp only [Conn.strict, hb, hy', bind, Except.bind] at hres
      cases hres
      rfl
    | ok q => simp [Conn.strict, hb, hy', bind, Except.bind, pure, Except.pure] at hres

/-- One row of the table under the inlined statement, against the same row under "view,
then reader": `out` is the row of the view without its filter. -/
theorem inline_row (hg : env.reg.Consistent) (hcore : env.reg.IncludesCore) {qv a : Query}
    {k : Schema} (hqv : qv.ExactIn env.reg k)
    (hcf : colsBelow qv.select.length a.filter = true)
    (hcs : colsBelowList qv.select.length a.select = true) {r : Row} (hr : r.HasSchema k) :
    ∃ out, rowResult env.reg (queryUnfiltered qv) r = some out ∧
      (rowResult env.reg qv r = some out ∨ rowResult env.reg qv r = none) ∧
      (∀ x, (inlineQuery qv a).RowSem env r x →
        (rowResult env.reg qv r = some out → a.RowSem env out x) ∧
        (rowResult env.reg qv r = none → x = none)) ∧
      (∀ e, (inlineQuery qv a).RowErr env r e → a.RowErr env out e) := by
  obtain ⟨_, hft, hfx, hst, hsx⟩ := hqv
  obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.1 hst
  obtain ⟨fv, hfvt, hfe, hfs⟩ := Expr.exact_sem hg hr qv.filter _ hft hfx
  obtain ⟨out, hevs, helems⟩ := exact_elems hg hr qv.select ts hts hsx
  obtain ⟨b, hb, hfvb⟩ := Value.asBool_of_hasType hfvt
  have hrr : rowResult env.reg qv r = if b = some true then some out else none := by
    subst hfvb
    simp only [rowResult, hfe]
    cases b with
    | none => simp [Value.ofBool]
    | some bb => cases bb <;> simp [Value.ofBool, hevs]
  have hfilter : ∀ res, (inlineQuery qv a).filter.Sem env r res ↔
      ∃ rb, a.filter.Sem env out rb ∧ Conn.Out .and (.ok fv) rb res := by
    intro res
    rw [show (inlineQuery qv a).filter = Expr.conn .and qv.filter (inlineExpr qv.select a.filter)
      from rfl, conn_sem hcore]
    constructor
    · rintro ⟨ra, rb, hra, hrb, hout⟩
      cases (hfs _).1 hra
      exact ⟨rb, (inlineExpr_sem helems _ hcf _).1 hrb, hout⟩
    · rintro ⟨rb, hrb, hout⟩
      exact ⟨_, rb, (hfs _).2 rfl, (inlineExpr_sem helems _ hcf _).2 hrb, hout⟩
  have hselect : ∀ rs, Expr.SemAll env r (inlineQuery qv a).select rs ↔
      Expr.SemAll env out a.select rs := fun rs => inlineList_sem helems _ hcs rs
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · simp [rowResult, queryUnfiltered, Expr.evalX, Value.bool, hevs]
  · rw [hrr]
    by_cases hbt : b = some true
    · exact Or.inl (by simp [hbt])
    · exact Or.inr (by simp [hbt])
  · rintro x ⟨v', hv', hcase⟩
    obtain ⟨rb, hrb, hout⟩ := (hfilter _).1 hv'
    obtain ⟨p, hp, hcases⟩ := and_ok_cases hb hout
    rw [hp] at hcase
    rw [hrr]
    by_cases hbt : b = some true
    · simp only [hbt, ↓reduceIte, reduceCtorEq, false_imp_iff, and_true, forall_const]
      rcases hcases with ⟨-, y, rfl, hy⟩ | ⟨hne, -⟩
      · refine ⟨y, hrb, ?_⟩
        rw [hy]
        rcases hcase with ⟨hpt, o, hsem, rfl⟩ | ⟨b', hb', hne, rfl⟩
        · exact Or.inl ⟨hpt, o, (hselect _).1 hsem, rfl⟩
        · exact Or.inr ⟨b', hb', hne, rfl⟩
      · exact absurd hbt hne
    · simp only [hbt, ↓reduceIte, reduceCtorEq, false_imp_iff, true_and, forall_const]
      rcases hcases with ⟨hbt', -⟩ | ⟨-, hpne⟩
      · exact absurd hbt' hbt
      · rcases hcase with ⟨hpt, -⟩ | ⟨_, _, _, rfl⟩
        · cases hpt
          exact absurd rfl hpne
        · rfl
  · rintro e (he | ⟨v', hv', he⟩ | ⟨rs, hrs, he⟩)
    · obtain ⟨rb, hrb, hout⟩ := (hfilter _).1 he
      rcases and_err_cases hb hout with rfl | ⟨y, rfl, hy⟩
      · exact Or.inl hrb
      · exact Or.inr (Or.inl ⟨y, hrb, hy⟩)
    · obtain ⟨rb, hrb, hout⟩ := (hfilter _).1 hv'
      obtain ⟨p, hp, -⟩ := and_ok_cases hb hout
      rw [hp] at he
      cases he
    · exact Or.inr (Or.inr ⟨rs, (hselect _).1 hrs, he⟩)

/-- The rows of the table under the inlined statement give the rows of the reader over
the rows of the view. -/
theorem inline_rows (hg : env.reg.Consistent) (hcore : env.reg.IncludesCore) {qv a : Query}
    {k : Schema} (hqv : qv.ExactIn env.reg k)
    (hcf : colsBelow qv.select.length a.filter = true)
    (hcs : colsBelowList qv.select.length a.select = true) :
    ∀ (rows : Table), (∀ r ∈ rows, Row.HasSchema r k) → ∀ xs,
      Pointwise ((inlineQuery qv a).RowSem env) rows xs →
      ∃ ys, Pointwise (a.RowSem env) (rows.filterMap (rowResult env.reg qv)) ys ∧
        ys.filterMap id = xs.filterMap id
  | [], _, _, h => by
    cases h
    exact ⟨[], .nil, rfl⟩
  | r :: rows, hsch, _, h => by
    cases h with
    | @cons _ x _ xs hx hrest =>
      obtain ⟨ys, hys, heq⟩ := inline_rows hg hcore hqv hcf hcs rows
        (fun r' hr' => hsch r' (List.mem_cons_of_mem _ hr')) xs hrest
      obtain ⟨out, -, hor, hsem, -⟩ := inline_row hg hcore (a := a) hqv hcf hcs
        (hsch r List.mem_cons_self)
      rcases hor with hsome | hnone
      · refine ⟨x :: ys, ?_, ?_⟩
        · simp only [List.filterMap_cons, hsome]
          exact .cons ((hsem x hx).1 hsome) hys
        · cases x <;> simp [heq]
      · have hxn := (hsem x hx).2 hnone
        subst hxn
        refine ⟨ys, ?_, ?_⟩
        · simpa [List.filterMap_cons, hnone] using hys
        · simpa using heq

end

/-- 題名: 登録簿が整合して中核の関数を含み、ビューの元のテーブルの行が型に合う入力では、失敗し得ないビュー1つを読む、ORDER BY も LIMIT も無くビューの列だけを参照するクエリについて、読む側に展開した1つの文に許される結果は、ビューを読むクエリの意味でも許される

**関数の登録簿が整合して中核の関数を含み、ビューの元のテーブルの行が型に合う入力では、失敗しない範囲のビューを 1 つ読み、
ORDER BY も LIMIT も無くビューの列だけを参照するクエリについて、ビューを読むクエリの意味は、ビューを読む側に展開した 1 つの文に
許される結果を、すべて許す。**
失敗しない範囲のビュー（クエリ `qv`）を 1 つ読むクエリ `a` について、展開した文（`inlineQuery`:
ビューが読むテーブルの上で、`ビューの条件 AND 読む側の条件` のもとに、読む側の式を評価する文）に、
1 つの文のモデル（`GoogleSql.srcSem`）が許す結果は、成功も失敗も、ビューを読むクエリの意味
（`withViews`）が許す。とくに、読む側の式（SELECT の式も、WHERE の条件も）が、ビューの絞り込みで
落ちる行の上で失敗するなら、失敗が許される: 「この実行は失敗しない」という命題は、そのような失敗が
ありえないときにしか証明できない。

述べていないこと: 逆向き（モデルがそれ以外を許さないこと）。ビューが何段も重なる場合と、クエリが
失敗しうるビューの場合の、同じ形の定理。実行エンジンが実際に `inlineQuery` の文を実行すること
（信頼境界）。

変数:
* `env` — 実行環境（関数レジストリは整合していて、中核の関数を含む）。例: 中核の関数のレジストリ
* `v`、`qv` — ビューの名前とクエリ。例: `stg.open` と `SELECT amount FROM raw.orders WHERE keep`
* `a` — ビューを読むクエリ（ORDER BY・LIMIT が無く、ビューの列だけを読む）。例:
  `SELECT ABS(c0) FROM stg.open`
* `k` — ビューが読むテーブルの列の型。例: （INT64、BOOL）
* `db` — その時点のデータベース（ビューが読むテーブルがあれば、その行は `k` の型を持つ）
* `o` — 展開した文に許される結果。例: 失敗 -/
theorem inlined_permitted (env : Env) (hg : env.reg.Consistent) (hcore : env.reg.IncludesCore)
    (v : String) (qv a : Query) (k : Schema) (hqv : qv.ExactIn env.reg k)
    (ha : a.OrderFree) (hsrc : a.source = v)
    (hcf : colsBelow qv.select.length a.filter = true)
    (hcs : colsBelowList qv.select.length a.select = true)
    (db : Database) (hdb : ∀ rows, db qv.source = some rows → ∀ r ∈ rows, Row.HasSchema r k)
    (o : Outcome Table) (h : srcSem env (inlineQuery qv a) db o) :
    withViews (srcSem env) queryReads queryUnfiltered [(v, qv)] a db o := by
  have hread : v ∈ queryReads a := by simp [queryReads, hsrc]
  rw [withViews_cons]
  simp only [hread, ↓reduceIte]
  show (∃ ov, srcSem env qv db ov ∧
      match ov with
      | .success t => srcSem env a (setTable db v t) o
      | .failure => o = .failure
      | .divergence => o = .divergence) ∨
    (o = .failure ∧ ∃ tu, srcSem env (queryUnfiltered qv) db (.success tu) ∧
      srcSem env a (setTable db v tu) .failure)
  have hofI : (inlineQuery qv a).OrderFree := ⟨rfl, rfl⟩
  simp only [srcSem, hofI, ↓reduceIte, srcCore] at h
  have hsrcI : (inlineQuery qv a).source = qv.source := rfl
  cases hrows : db qv.source with
  | none =>
    have ho : o = .failure := by
      rcases h with ⟨rows', _, _, hr', _⟩ | ⟨rfl, _⟩
      · rw [hsrcI, hrows] at hr'
        cases hr'
      · rfl
    subst ho
    refine Or.inl ⟨.failure, ?_, rfl⟩
    simp only [srcSem, hqv.1, ↓reduceIte, srcCore]
    exact Or.inr ⟨trivial, .unknownTable, Or.inl ⟨hrows, rfl⟩⟩
  | some rows =>
    have hsch := hdb rows hrows
    have hview : srcSem env qv db (.success (rows.filterMap (rowResult env.reg qv))) :=
      (exact_sem env hg qv k hqv db rows hrows hsch _).2 ⟨_, rfl, List.Perm.refl _⟩
    have hunf : srcSem env (queryUnfiltered qv) db
        (.success (rows.filterMap (rowResult env.reg (queryUnfiltered qv)))) :=
      (exact_sem env hg _ k (queryUnfiltered_exactIn hqv) db rows hrows hsch _).2
        ⟨_, rfl, List.Perm.refl _⟩
    rcases h with ⟨rows', xs, t, hr', hpw, rfl, hperm⟩ | ⟨rfl, e, hfail⟩
    · rw [hsrcI, hrows] at hr'
      cases hr'
      obtain ⟨ys, hys, heq⟩ := inline_rows hg hcore hqv hcf hcs rows hsch xs hpw
      refine Or.inl ⟨.success _, hview, ?_⟩
      show srcSem env a (setTable db v _) (.success t)
      simp only [srcSem, ha, ↓reduceIte, srcCore]
      refine Or.inl ⟨_, ys, t, by simp [setTable, hsrc], hys, rfl, ?_⟩
      rw [heq]
      exact hperm
    · rcases hfail with ⟨hnone, _⟩ | ⟨rows', hr', r, hmem, herr⟩
      · rw [hsrcI, hrows] at hnone
        cases hnone
      · rw [hsrcI, hrows] at hr'
        cases hr'
        obtain ⟨out, hout, -, -, herr'⟩ := inline_row hg hcore (a := a) hqv hcf hcs (hsch r hmem)
        refine Or.inr ⟨rfl, _, hunf, ?_⟩
        simp only [srcSem, ha, ↓reduceIte, srcCore]
        exact Or.inr ⟨trivial, e, Or.inr ⟨_, by simp [setTable, hsrc], out,
          List.mem_filterMap.2 ⟨r, hmem, hout⟩, herr' e herr⟩⟩

/-! ## The counterexample of the review, as a theorem

Table `t` with the one row (INT64 minimum, FALSE). View `v := SELECT c0 FROM t WHERE c1`
(the exact fragment; its filter drops the row). Reader `SELECT ABS(c0) FROM v`. Evaluated
"view first, then reader" the reader sees no row and cannot fail; as one statement
`SELECT ABS(c0) FROM t WHERE c1 AND TRUE` the model of one statement permits the failure
(`ABS` overflows on the row the filter drops). The meaning of a reader of views permits
it too. -/

namespace Example

def absCall : Expr := .call ⟨"ABS", false⟩ absSig [.col 0]

/-- The view: `SELECT c0 FROM t WHERE c1`. -/
def viewQuery : Query := { source := "t", select := [.col 0], filter := .col 1 }

/-- The reader: `SELECT ABS(c0) FROM v`. -/
def reader : Query :=
  { source := "v", select := [absCall], filter := .lit .bool (Value.bool true) }

def row : Row := [Value.int int64Min, Value.bool false]

def db : Database := fun n => if n = "t" then some [row] else none

def env (ctx : Ctx) : Env := ⟨Registry.core, ctx⟩

/-- The inlined statement may fail: `ABS` overflows on the row its filter drops. -/
theorem inlined_may_fail (ctx : Ctx) :
    srcSem (env ctx) (inlineQuery viewQuery reader) db .failure := by
  have hof : (inlineQuery viewQuery reader).OrderFree := ⟨rfl, rfl⟩
  have habs : Registry.core.entry ⟨"ABS", false⟩ absSig = some absInt := by rfl
  simp only [srcSem, hof, ↓reduceIte, srcCore]
  refine Or.inr ⟨trivial, .overflow, Or.inr ⟨[row], by simp [db, inlineQuery, viewQuery], row,
    by simp, ?_⟩⟩
  refine Or.inr (Or.inr ⟨[.error .overflow], ?_, by simp⟩)
  refine ⟨.error .overflow, [], ?_, rfl, rfl⟩
  refine ⟨[.ok (Value.int int64Min)], ⟨.ok (Value.int int64Min), [], by simp [inlineExpr, viewQuery, Expr.Sem, row],
    rfl, rfl⟩, ?_⟩
  show Registry.core.Apply ctx ⟨"ABS", false⟩ absSig _ _
  rw [Registry.apply_entry habs]
  simp only [SigSpec.RuleFor, absInt, SigSpec.ofStrict1, FnBody.Rule, eagerLift, FnSem.Rel]
  refine Or.inl ⟨[Value.int int64Min], rfl, ?_⟩
  simp [strict1, Value.int, absD, InInt64, int64Min, int64Max]

/-- 題名: 例: ビューの絞り込みで落ちる行の上で読む側の ABS が桁あふれするとき、ビューを読むクエリの失敗は許される

**ビューの絞り込みで落ちる行の上で、読む側の式が失敗するとき、ビューを読むクエリの失敗は
許される。** テーブル `t` の 1 行（INT64 の最小値、FALSE）、ビュー `SELECT c0 FROM t WHERE c1`、
読む側 `SELECT ABS(c0) FROM v` で、読む側の失敗が、モデルで許される（ビューを先に評価してから読む
だけの意味では、ビューが行を落とすので、失敗は許されなかった）。

変数:
* `ctx` — 実行時の文脈（結果に関わらない） -/
theorem reader_fails_on_dropped_row (ctx : Ctx) :
    withViews (srcSem (env ctx)) queryReads queryUnfiltered [("v", viewQuery)] reader db
      .failure := by
  refine inlined_permitted (env ctx) core_consistent core_includesCore "v" viewQuery reader
    [.int64, .bool] ((Query.exactB_iff _ _ _).1
      (by show Query.exactB Registry.core viewQuery [.int64, .bool] = true; decide)) ⟨rfl, rfl⟩ rfl (by decide)
    (by decide) db ?_ _ (inlined_may_fail ctx)
  intro rows hrows r hr
  have : rows = [row] := by simpa [db, viewQuery] using hrows.symm
  subst this
  have : r = row := by simpa using hr
  subst this
  intro i t hi
  match i, hi with
  | 0, hi =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact ⟨_, rfl, by decide⟩
  | 1, hi =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact ⟨_, rfl, by decide⟩
  | n + 2, hi => simp at hi

end Example

end Flowtract.Old.Pipeline

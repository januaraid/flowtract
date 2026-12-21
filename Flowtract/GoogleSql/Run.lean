import Flowtract.GoogleSql.Lemmas

/-!
# Flowtract.GoogleSql.Run — one permitted run of a query on concrete rows, computed

The meaning of a query (`srcSem`) is a relation: on one input it may permit several
outcomes. To show that a **concrete** outcome is permitted on **concrete** rows — which is
what a counterexample has to show (`Flowtract.Verify.Counterexample`) — this file gives
functions that compute one outcome, and proves that what they compute is permitted:

* `Expr.run` — a result of an expression on a row, computed by evaluating every argument
  of every call (the arguments first, an error of an argument is the error of the call).
  `none`: this file computes no result for the expression (a call without a usable entry, a
  `SAFE.` call, a nondeterministic entry, an own evaluation rule — `AND`, `OR` — next to an
  operand that fails or with operands that are not of its types). `none` never means that
  the expression has no result: it means that the result has to be shown by hand, with the
  lemmas of `Flowtract.GoogleSql.Lemmas`.
* `Query.runRow` — what the query makes of one row: kept and projected, dropped, or an
  error.
* `Query.output` — the output table when every row is kept or dropped;
  `Query.failsOn` — some row gives an error.

`Expr.run_sound`, `Query.runRow_ok`, `Query.runRow_error`, `srcSem_of_output`,
`srcSem_of_failsOn`: the computed result is a permitted result. The converse is not
claimed and is false in general: a query may permit other outcomes as well (another order
of the rows; for `AND` and `OR` a result that leaves an operand out).

The functions are structural recursions over closed data, so that the Lean kernel computes
them (`by decide`) for literal rows.
-/

namespace Flowtract.GoogleSql

/-- The values of the results when every result is a value, otherwise the first error.

意味: 結果の並びが、すべて値ならその値の並び、そうでなければ最初のエラー。

例: `[ok 1, ok 2]` は値の並び `[1, 2]`。`[ok 1, error 桁あふれ]` は「桁あふれ」。 -/
def splitRes : List Res → Except SqlError (List Value)
  | [] => .ok []
  | .error e :: _ => .error e
  | .ok v :: rs =>
    match splitRes rs with
    | .ok vs => .ok (v :: vs)
    | .error e => .error e

theorem splitRes_ok : ∀ {rs : List Res} {vs : List Value}, splitRes rs = .ok vs → rs = okAll vs
  | [], vs, h => by cases h; rfl
  | .error e :: _, vs, h => by cases h
  | .ok v :: rs, vs, h => by
    simp only [splitRes] at h
    cases hr : splitRes rs with
    | ok ws =>
      rw [hr] at h
      cases h
      rw [splitRes_ok hr]
      rfl
    | error e => rw [hr] at h; cases h

theorem splitRes_error : ∀ {rs : List Res} {e : SqlError}, splitRes rs = .error e → .error e ∈ rs
  | [], e, h => by cases h
  | .error e' :: _, e, h => by cases h; exact List.mem_cons_self
  | .ok v :: rs, e, h => by
    simp only [splitRes] at h
    cases hr : splitRes rs with
    | ok ws => rw [hr] at h; cases h
    | error e' =>
      rw [hr] at h
      cases h
      exact List.mem_cons_of_mem _ (splitRes_error hr)

/-- 意味: 値の並びが、型の並びに位置ごとに合っているかの判定（`ArgsTyped` を計算する形）。 -/
def argsTypedB : List Value → List SqlType → Bool
  | [], [] => true
  | v :: vs, t :: ts => decide (Value.HasType v t) && argsTypedB vs ts
  | _, _ => false

theorem argsTypedB_sound : ∀ {vs : List Value} {ts : List SqlType},
    argsTypedB vs ts = true → ArgsTyped vs ts
  | [], [], _ => trivial
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | v :: vs, t :: ts, h => by
    simp only [argsTypedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, argsTypedB_sound h.2⟩

/-- **A result of a call, computed from a result of every argument.** For an entry that
evaluates all its arguments: the first error of an argument, otherwise the function of the
entry on the values. For an entry with an evaluation rule of its own (`AND`, `OR`): the
function of the entry on the values, when every argument has a value of its type. `none`
in every other case.

意味: 引数それぞれの結果から計算した、関数の呼び出しの結果 1 つ。引数をすべて評価する定義なら、
引数に最初のエラーがあればそのエラー、無ければ値に定義の関数を当てはめた結果。独自の評価規則を
持つ定義（`AND`、`OR`）なら、どの引数もその型の値のときに限り、値に定義の関数を当てはめた結果。
それ以外（`SAFE.` つきの呼び出し、非決定的な定義、集約）は「なし」（この関数では結果を計算しない）。

例: `$add` に `[ok 1, ok 2]` なら `ok 3`。`[ok 9223372036854775807, ok 1]` ならエラー「桁あふれ」。 -/
def SigSpec.runCall (s : SigSpec) (f : FnRef) (o : Signature) (c : Ctx) (rs : List Res) :
    Option Res :=
  if f.safe then none
  else
    match s.body with
    | .eager sem =>
      match splitRes rs with
      | .error e => some (.error e)
      | .ok vs =>
        match sem o with
        | .fn fn => some (fn vs)
        | .ctxFn fn => some (fn c vs)
        | .rel _ => none
    | .form _ onValues =>
      match splitRes rs with
      | .ok vs => if argsTypedB vs o.params then some (onValues o vs) else none
      | .error _ => none
    | .aggregate _ => none

theorem SigSpec.runCall_sound {s : SigSpec} (hs : s.ScalarConsistent) {f : FnRef} {o : Signature}
    (hc : s.covers o = true) {c : Ctx} {rs : List Res} {res : Res}
    (h : s.runCall f o c rs = some res) : s.RuleFor f o c rs res := by
  unfold SigSpec.runCall at h
  cases hsafe : f.safe with
  | true => simp [hsafe] at h
  | false =>
    simp only [hsafe, Bool.false_eq_true, ↓reduceIte] at h
    simp only [SigSpec.RuleFor, hsafe, Bool.false_eq_true, ↓reduceIte]
    cases hb : s.body with
    | eager sem =>
      simp only [hb] at h
      simp only [FnBody.Rule]
      cases hsp : splitRes rs with
      | error e =>
        simp only [hsp, Option.some.injEq] at h
        subst h
        exact Or.inr ⟨e, splitRes_error hsp, rfl⟩
      | ok vs =>
        simp only [hsp] at h
        refine Or.inl ⟨vs, splitRes_ok hsp, ?_⟩
        cases hsem : sem o with
        | fn fn =>
          simp only [hsem, Option.some.injEq] at h
          subst h
          rfl
        | ctxFn fn =>
          simp only [hsem, Option.some.injEq] at h
          subst h
          rfl
        | rel _ => simp [hsem] at h
    | form rule onValues =>
      simp only [hb] at h
      simp only [FnBody.Rule]
      cases hsp : splitRes rs with
      | error e => simp [hsp] at h
      | ok vs =>
        simp only [hsp] at h
        by_cases ht : argsTypedB vs o.params = true
        · simp only [ht, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [splitRes_ok hsp]
          exact (hs.form_values rule onValues hb o c vs _ hc (argsTypedB_sound ht)).2 rfl
        · simp [ht] at h
    | aggregate _ => simp [hb] at h

mutual
/-- **A result of an expression on a row, computed.** `none`: no result is computed here
(see the head of this file); it never means that the expression has no result.

意味: 行の上での式の結果を 1 つ計算したもの。列の参照は、その位置の値（行にその位置が無ければ
エラー）。定数はその値。関数の呼び出しは、引数をすべて計算してから `SigSpec.runCall` で決める。
「なし」は、この関数では結果を計算しないという意味で、結果が無いという意味ではない。

例: 行 `[1, 10, 0, FALSE]` の上で `0 < 列 2` は `ok FALSE`。 -/
def Expr.run (g : Registry) (c : Ctx) (r : Row) : Expr → Option Res
  | .col i =>
    some (match r[i]? with
      | some v => .ok v
      | none => .error .unknownColumn)
  | .lit _ v => some (.ok v)
  | .call f sig args =>
    match g.entry f sig, Expr.runs g c r args with
    | some s, some rs => s.runCall f sig c rs
    | _, _ => none
/-- 意味: 式の並びの結果を、位置ごとに計算したもの。1 つでも計算しなければ「なし」。 -/
def Expr.runs (g : Registry) (c : Ctx) (r : Row) : List Expr → Option (List Res)
  | [] => some []
  | a :: as =>
    match a.run g c r, Expr.runs g c r as with
    | some x, some rest => some (x :: rest)
    | _, _ => none
end

section
variable {env : Env} {r : Row}

mutual
/-- 題名: 整合した関数登録簿のもとで、式について計算した結果は、その式に許される結果である

**The computed result of an expression is a permitted result.**

**式について計算した結果は、その式の許される結果である。**

変数:
* `env` — 実行環境（関数レジストリは整合している）。例: 中核のレジストリと、ある実行時の文脈
* `r` — 行。例: `[1, 10, 0, FALSE]`
* `e` — 式。例: `0 < 列 2`
* `res` — 計算した結果。例: `ok FALSE` -/
theorem Expr.run_sound (hg : env.reg.Consistent) :
    ∀ (e : Expr) (res : Res), e.run env.reg env.ctx r = some res → e.Sem env r res
  | .col i, res, h => by
    simp only [Expr.run, Option.some.injEq] at h
    simp only [Expr.Sem]
    exact h.symm
  | .lit _ v, res, h => by
    simp only [Expr.run, Option.some.injEq] at h
    simp only [Expr.Sem]
    exact h.symm
  | .call f sig args, res, h => by
    simp only [Expr.run] at h
    cases he : env.reg.entry f sig with
    | none => simp [he] at h
    | some s =>
      cases hr : Expr.runs env.reg env.ctx r args with
      | none => simp [he, hr] at h
      | some rs =>
        simp only [he, hr] at h
        simp only [Expr.Sem]
        obtain ⟨hs, hc⟩ := hg.of_entry he
        exact ⟨rs, Expr.runs_sound hg args rs hr,
          (Registry.apply_entry he _ _ _).2 (SigSpec.runCall_sound hs hc h)⟩
theorem Expr.runs_sound (hg : env.reg.Consistent) :
    ∀ (es : List Expr) (rs : List Res), Expr.runs env.reg env.ctx r es = some rs →
      Expr.SemAll env r es rs
  | [], rs, h => by
    simp only [Expr.runs, Option.some.injEq] at h
    simp only [Expr.SemAll]
    exact h.symm
  | a :: as, rs, h => by
    simp only [Expr.runs] at h
    cases ha : a.run env.reg env.ctx r with
    | none => simp [ha] at h
    | some x =>
      cases hr : Expr.runs env.reg env.ctx r as with
      | none => simp [ha, hr] at h
      | some rest =>
        simp only [ha, hr, Option.some.injEq] at h
        simp only [Expr.SemAll]
        exact ⟨x, rest, Expr.run_sound hg a x ha, Expr.runs_sound hg as rest hr, h.symm⟩
end

end

/-- **What a query makes of one row, computed**: `ok (some out)` — the row is kept and
projected to `out`; `ok none` — the filter drops it; `error e` — the filter or the SELECT
list gives the error `e`. `none`: not computed here.

意味: クエリが 1 行から作るものを計算したもの。`ok (some out)` は「行を残して `out` に射影する」、
`ok none` は「WHERE の条件で落とす」、`error e` は「条件または SELECT の式がエラー `e` になる」。
「なし」は、この関数では計算しないという意味である。

例: `SELECT 列 0, 列 2 WHERE 0 < 列 2` は、行 `[1, 10, 500, FALSE]` から `ok (some [1, 500])`、行
`[2, 10, 0, FALSE]` から `ok none`。 -/
def Query.runRow (g : Registry) (c : Ctx) (q : Query) (r : Row) :
    Option (Except SqlError (Option Row)) :=
  match q.filter.run g c r with
  | none => none
  | some (.error e) => some (.error e)
  | some (.ok v) =>
    match v.asBool with
    | .error e => some (.error e)
    | .ok (some true) =>
      match Expr.runs g c r q.select with
      | none => none
      | some rs =>
        match splitRes rs with
        | .ok out => some (.ok (some out))
        | .error e => some (.error e)
    | .ok _ => some (.ok none)

/-- **A computed keep or drop of a row is permitted.**

**クエリが 1 行から作るものとして計算した「残す」「落とす」は、そのクエリに許されるものである。**

変数:
* `env` — 実行環境（関数レジストリは整合している）。例: 中核のレジストリと、ある実行時の文脈
* `q` — クエリ。例: `SELECT 列 0, 列 2 WHERE 0 < 列 2`
* `r` — 入力の行。例: `[1, 10, 500, FALSE]`
* `x` — 計算した結果。例: `some [1, 500]` -/
theorem Query.runRow_ok {env : Env} (hg : env.reg.Consistent) {q : Query} {r : Row}
    {x : Option Row} (h : q.runRow env.reg env.ctx r = some (.ok x)) : q.RowSem env r x := by
  unfold Query.runRow at h
  cases hf : q.filter.run env.reg env.ctx r with
  | none => simp [hf] at h
  | some fr =>
    cases fr with
    | error e => simp [hf] at h
    | ok v =>
      simp only [hf] at h
      have hfs := Expr.run_sound hg q.filter _ hf
      cases hb : v.asBool with
      | error e => simp [hb] at h
      | ok b =>
        by_cases htrue : b = some true
        · subst htrue
          simp only [hb] at h
          cases hs : Expr.runs env.reg env.ctx r q.select with
          | none => simp [hs] at h
          | some rs =>
            simp only [hs] at h
            cases hsp : splitRes rs with
            | error e => simp [hsp] at h
            | ok out =>
              simp only [hsp, Option.some.injEq, Except.ok.injEq] at h
              subst h
              have hsel := Expr.runs_sound hg q.select rs hs
              rw [splitRes_ok hsp] at hsel
              exact ⟨v, hfs, Or.inl ⟨hb, out, hsel, rfl⟩⟩
        · have hx : x = none := by
            rcases b with _ | _ | _
            · simpa [hb] using h.symm
            · simpa [hb] using h.symm
            · exact absurd rfl htrue
          exact ⟨v, hfs, Or.inr ⟨b, hb, htrue, hx⟩⟩

/-- **A computed error of a row is permitted.**

**クエリが 1 行について計算したエラーは、その行でそのクエリに許される失敗である。**

変数:
* `env`、`q`、`r` — `Query.runRow_ok` と同じ
* `e` — 計算したエラー。例: 「桁あふれ」 -/
theorem Query.runRow_error {env : Env} (hg : env.reg.Consistent) {q : Query} {r : Row}
    {e : SqlError} (h : q.runRow env.reg env.ctx r = some (.error e)) : q.RowErr env r e := by
  unfold Query.runRow at h
  cases hf : q.filter.run env.reg env.ctx r with
  | none => simp [hf] at h
  | some fr =>
    have hfs := Expr.run_sound hg q.filter _ hf
    cases fr with
    | error e' =>
      simp only [hf, Option.some.injEq, Except.error.injEq] at h
      subst h
      exact Or.inl hfs
    | ok v =>
      simp only [hf] at h
      cases hb : v.asBool with
      | error e' =>
        simp only [hb, Option.some.injEq, Except.error.injEq] at h
        subst h
        exact Or.inr (Or.inl ⟨v, hfs, hb⟩)
      | ok b =>
        rcases b with _ | _ | _
        · simp [hb] at h
        · simp [hb] at h
        · simp only [hb] at h
          cases hs : Expr.runs env.reg env.ctx r q.select with
          | none => simp [hs] at h
          | some rs =>
            simp only [hs] at h
            cases hsp : splitRes rs with
            | ok out => simp [hsp] at h
            | error e' =>
              simp only [hsp, Option.some.injEq, Except.error.injEq] at h
              subst h
              exact Or.inr (Or.inr ⟨rs, Expr.runs_sound hg q.select rs hs, splitRes_error hsp⟩)

/-- 意味: クエリが各行から作るものを、行の順に計算したもの。エラーになる行、計算しない行が 1 つでも
あれば「なし」。 -/
def Query.runRows (g : Registry) (c : Ctx) (q : Query) : Table → Option (List (Option Row))
  | [] => some []
  | r :: rows =>
    match q.runRow g c r, Query.runRows g c q rows with
    | some (.ok x), some xs => some (x :: xs)
    | _, _ => none

/-- **The output table of a query on concrete rows, computed**: the kept rows, projected,
in the order of the input rows. `none`: some row gives an error or is not computed.

意味: 具体的な行の上での、クエリの出力のテーブルを計算したもの。残した行を射影して、入力の行の順に
並べる。エラーになる行、計算しない行が 1 つでもあれば「なし」。

例: `SELECT 列 0, 列 2 WHERE 0 < 列 2` は、行 `[1, 10, 500, FALSE]`、`[2, 10, 0, FALSE]` から
`[[1, 500]]`。 -/
def Query.output (g : Registry) (c : Ctx) (q : Query) (rows : Table) : Option Table :=
  (q.runRows g c rows).map (·.filterMap id)

/-- 意味: 具体的な行のうちに、クエリがエラーになる（と計算した）行があるか。

例: `SELECT 列 2 + 1` は、列 2 が 9223372036854775807 の行があれば、真。 -/
def Query.failsOn (g : Registry) (c : Ctx) (q : Query) (rows : Table) : Bool :=
  rows.any fun r =>
    match q.runRow g c r with
    | some (.error _) => true
    | _ => false

theorem Query.runRows_pointwise {env : Env} (hg : env.reg.Consistent) {q : Query} :
    ∀ {rows : Table} {xs : List (Option Row)}, q.runRows env.reg env.ctx rows = some xs →
      Pointwise (q.RowSem env) rows xs
  | [], xs, h => by
    simp only [Query.runRows, Option.some.injEq] at h
    subst h
    exact .nil
  | r :: rows, xs, h => by
    simp only [Query.runRows] at h
    cases hr : q.runRow env.reg env.ctx r with
    | none => simp [hr] at h
    | some y =>
      cases y with
      | error e => simp [hr] at h
      | ok x =>
        cases hrs : Query.runRows env.reg env.ctx q rows with
        | none => simp [hr, hrs] at h
        | some xs' =>
          simp only [hr, hrs, Option.some.injEq] at h
          subst h
          exact .cons (Query.runRow_ok hg hr) (Query.runRows_pointwise hg hrs)

/-- 題名: 登録簿が整合していれば、ORDER BY も LIMIT も無いクエリについて計算した出力は、そのクエリに許される成功の結果である

**The computed output of a query is a permitted successful outcome**, with a consistent
registry and a query without ORDER BY or LIMIT. If the source
table of the query has the rows `rows` and the output computed on them is `t`, the query
may succeed with `t`.

**関数の登録簿が整合していれば、ORDER BY も LIMIT も無いクエリについて計算した出力は、そのクエリに許される成功の結果である。** クエリの参照元のテーブルの
内容が `rows` で、その上で計算した出力が `t` なら、クエリは `t` を返して成功しうる。

変数:
* `env` — 実行環境（関数レジストリは整合している）。例: 中核のレジストリと、ある実行時の文脈
* `q` — クエリ（ORDER BY も LIMIT も無い）。例: `SELECT 列 0, 列 2 WHERE 0 < 列 2`
* `db` — 入力のデータベース。例: `raw.orders` に 2 行
* `rows` — 参照元のテーブルの内容。例: その 2 行
* `t` — 計算した出力。例: 1 行 -/
theorem srcSem_of_output {env : Env} (hg : env.reg.Consistent) {q : Query} (hof : q.OrderFree)
    {db : Database} {rows t : Table} (hdb : db q.source = some rows)
    (h : q.output env.reg env.ctx rows = some t) : srcSem env q db (.success t) := by
  simp only [Query.output, Option.map_eq_some_iff] at h
  obtain ⟨xs, hxs, rfl⟩ := h
  exact (srcSem_success hof db _).2 ⟨rows, xs, hdb, Query.runRows_pointwise hg hxs, List.Perm.refl _⟩

/-- 題名: 登録簿が整合していれば、ORDER BY も LIMIT も無いクエリが参照元のある行でエラーになると計算されるなら、そのクエリは失敗しうる

**A computed error of a row is a permitted failure of the query**, with a consistent
registry and a query without ORDER BY or LIMIT. If the source table
of the query has the rows `rows` and the query is computed to give an error on one of
them, the query may fail.

**関数の登録簿が整合していれば、ORDER BY も LIMIT も無いクエリについて、ある行について計算したエラーは、そのクエリに許される失敗である。** クエリの参照元のテーブルの内容が
`rows` で、そのうちのある行でクエリがエラーになると計算されるなら、クエリは失敗しうる。

変数:
* `env`、`q`、`db`、`rows` — `srcSem_of_output` と同じ。例: 金額が 9223372036854775807 の行を含む
  `raw.orders` と、`SELECT 列 2 + 1` -/
theorem srcSem_of_failsOn {env : Env} (hg : env.reg.Consistent) {q : Query} (hof : q.OrderFree)
    {db : Database} {rows : Table} (hdb : db q.source = some rows)
    (h : q.failsOn env.reg env.ctx rows = true) : srcSem env q db .failure := by
  simp only [Query.failsOn, List.any_eq_true] at h
  obtain ⟨r, hr, hrow⟩ := h
  cases hrr : q.runRow env.reg env.ctx r with
  | none => simp [hrr] at hrow
  | some y =>
    cases y with
    | ok x => simp [hrr] at hrow
    | error e =>
      exact (srcSem_failure hof db).2 ⟨e, Or.inr ⟨rows, hdb, r, hr, Query.runRow_error hg hrr⟩⟩

/-! ## Where a row makes a query fail

A failure of a query is the failure of one of its parts on one row (`Query.RowErr`). The
definitions below name the part, so that a claim "this row makes this part fail with this
error" is a proposition of its own, and compute it. -/

/-- 意味: クエリの中で、ある行についてエラーになる箇所。WHERE の条件の式がエラーになる（`filter`）、
WHERE の条件の値が BOOL として読めない（`filterNotBool`）、SELECT の式の並びの `column` 番目（0 始まり）が
エラーになる（`select`）、のどれか。

例: `SELECT x, x + 1 FROM t` の `x + 1` は `select 1`。 -/
inductive ErrorPart where
  | filter
  | filterNotBool
  | select (column : Nat)
  deriving DecidableEq, Repr

/-- **The part `p` of the query permits the error `e` on the row `r`.**

意味: クエリの箇所 `p` が、行 `r` の上で、エラー `e` を結果として許すこと。`filter` は、条件の式の結果として
エラー `e` が許されること。`filterNotBool` は、条件の式がある値を結果として許し、その値を BOOL として読むと
エラー `e` になること。`select i` は、SELECT の式の並びが位置ごとの結果を持ち、その `i` 番目がエラー `e` で
あること。WHERE の条件がその行を残すかどうかは問わない（`Query.RowErr` と同じ）。

例: `x` が 9223372036854775807 の行の上で、`SELECT x + 1` の `select 0` は「桁あふれ」を許す。 -/
def Query.PartErr (env : Env) (q : Query) (r : Row) : ErrorPart → SqlError → Prop
  | .filter, e => q.filter.Sem env r (.error e)
  | .filterNotBool, e => ∃ v, q.filter.Sem env r (.ok v) ∧ v.asBool = .error e
  | .select i, e => ∃ rs, Expr.SemAll env r q.select rs ∧ rs[i]? = some (.error e)

/-- 題名: クエリのある箇所がある行で許すエラーは、その行でクエリに許されるエラーである

**An error of a part is an error of the row.**

**クエリの箇所がある行で許すエラーは、その行でクエリに許される失敗である。**

変数:
* `env` — 実行環境。例: 中核のレジストリと、ある実行時の文脈
* `q` — クエリ。例: `SELECT x + 1 FROM t`
* `r` — 行。例: `x` が 9223372036854775807 の行
* `p` — 箇所。例: `select 0`
* `e` — エラー。例: 「桁あふれ」 -/
theorem Query.rowErr_of_partErr {env : Env} {q : Query} {r : Row} {p : ErrorPart} {e : SqlError}
    (h : q.PartErr env r p e) : q.RowErr env r e := by
  cases p with
  | filter => exact Or.inl h
  | filterNotBool => exact Or.inr (Or.inl h)
  | select i =>
    obtain ⟨rs, hs, hi⟩ := h
    exact Or.inr (Or.inr ⟨rs, hs, List.mem_of_getElem? hi⟩)

/-- 意味: 結果が、エラー `e` そのものであるかの判定。 -/
def isError (e : SqlError) : Option Res → Bool
  | some (.error e') => decide (e' = e)
  | _ => false

theorem isError_eq {e : SqlError} {x : Option Res} (h : isError e x = true) : x = some (.error e) := by
  unfold isError at h
  split at h
  · rw [of_decide_eq_true h]
  · cases h

/-- 意味: `Query.PartErr` を、評価器（`Expr.run`）で計算する形。真なら `Query.PartErr` が成り立つ
（`Query.partErrB_sound`）。偽は何も意味しない。 -/
def Query.partErrB (g : Registry) (c : Ctx) (q : Query) (r : Row) : ErrorPart → SqlError → Bool
  | .filter, e => isError e (q.filter.run g c r)
  | .filterNotBool, e =>
    match q.filter.run g c r with
    | some (.ok v) =>
      (match v.asBool with
        | .error e' => decide (e' = e)
        | .ok _ => false)
    | _ => false
  | .select i, e =>
    match Expr.runs g c r q.select with
    | some rs => isError e rs[i]?
    | none => false

theorem Query.partErrB_sound {env : Env} (hg : env.reg.Consistent) {q : Query} {r : Row}
    {p : ErrorPart} {e : SqlError} (h : q.partErrB env.reg env.ctx r p e = true) :
    q.PartErr env r p e := by
  cases p with
  | filter => exact Expr.run_sound hg q.filter _ (isError_eq h)
  | filterNotBool =>
    simp only [Query.partErrB] at h
    split at h
    · rename_i v hv
      refine ⟨v, Expr.run_sound hg q.filter _ hv, ?_⟩
      split at h
      · rename_i e' he'
        rw [he', of_decide_eq_true h]
      · cases h
    · cases h
  | select i =>
    simp only [Query.partErrB] at h
    split at h
    · rename_i rs hrs
      exact ⟨rs, Expr.runs_sound hg q.select rs hrs, isError_eq h⟩
    · cases h

/-- 意味: 箇所が指す式。WHERE の条件、または SELECT の式の並びの 1 つ。`filterNotBool` は式の中の呼び出しを
指さないので「なし」。 -/
def Query.partExpr (q : Query) : ErrorPart → Option Expr
  | .filter => some q.filter
  | .filterNotBool => none
  | .select i => q.select[i]?

/-- 意味: 式の中に現れる関数の呼び出し 1 つ。関数、シグネチャ、引数の式。 -/
structure CallSite where
  fn : FnRef
  sig : Signature
  args : List Expr

mutual
/-- 意味: 式の中に現れる関数の呼び出しのすべて。式そのものが呼び出しなら、それも含む。 -/
def Expr.callSites : Expr → List CallSite
  | .col _ => []
  | .lit _ _ => []
  | .call f sig args => ⟨f, sig, args⟩ :: Expr.callSitesAll args
def Expr.callSitesAll : List Expr → List CallSite
  | [] => []
  | a :: as => a.callSites ++ Expr.callSitesAll as
end

/-- **A call of `f` inside the expression gives the error `e` on the argument values `vs`.**

意味: 式 `x` の中に関数 `f` の呼び出しがあり、行 `r` の上で、その引数の式が値 `vs` を結果として許し、
レジストリの定義が、その値に対する呼び出しの結果としてエラー `e` を許すこと。レジストリに使える定義の無い
呼び出しについては成り立たない（意味の無い呼び出しを、エラーの発生箇所として述べることはできない）。

例: `x + 1` の中の `$add` は、`x` が 9223372036854775807 の行の上で、引数の値 `(9223372036854775807, 1)` に
対して「桁あふれ」になる。 -/
def Expr.CallErr (env : Env) (r : Row) (x : Expr) (f : FnRef) (vs : List Value) (e : SqlError) : Prop :=
  ∃ y s, y ∈ x.callSites ∧ y.fn = f ∧ Expr.SemAll env r y.args (okAll vs) ∧
    env.reg.entry f y.sig = some s ∧ s.RuleFor f y.sig env.ctx (okAll vs) (.error e)

/-- 意味: `Expr.CallErr` を、評価器で計算する形。真なら `Expr.CallErr` が成り立つ。偽は何も意味しない。 -/
def Expr.callErrB (g : Registry) (c : Ctx) (r : Row) (x : Expr) (f : FnRef) (vs : List Value)
    (e : SqlError) : Bool :=
  x.callSites.any fun y =>
    decide (y.fn = f) &&
      (match Expr.runs g c r y.args with
        | some rs =>
          (match splitRes rs with
            | .ok ws => decide (ws = vs)
            | .error _ => false)
        | none => false) &&
      (match g.entry f y.sig with
        | some s => isError e (s.runCall f y.sig c (okAll vs))
        | none => false)

theorem Expr.callErrB_sound {env : Env} (hg : env.reg.Consistent) {r : Row} {x : Expr} {f : FnRef}
    {vs : List Value} {e : SqlError} (h : x.callErrB env.reg env.ctx r f vs e = true) :
    x.CallErr env r f vs e := by
  simp only [Expr.callErrB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨y, hmem, ⟨hf, hargs⟩, hcall⟩ := h
  cases he : env.reg.entry f y.sig with
  | none => simp [he] at hcall
  | some s =>
    simp only [he] at hcall
    obtain ⟨hs, hc⟩ := hg.of_entry he
    cases hr : Expr.runs env.reg env.ctx r y.args with
    | none => simp [hr] at hargs
    | some rs =>
      simp only [hr] at hargs
      cases hsp : splitRes rs with
      | error e' => simp [hsp] at hargs
      | ok ws =>
        simp only [hsp, decide_eq_true_eq] at hargs
        subst hargs
        have hsem := Expr.runs_sound hg y.args rs hr
        rw [splitRes_ok hsp] at hsem
        exact ⟨y, s, hmem, hf, hsem, he, SigSpec.runCall_sound hs hc (isError_eq hcall)⟩

/-! ## An error of an argument is an error of the call

`Expr.CallErr` says that a call inside an expression gives an error on its argument values.
That the whole expression then permits that error needs one more fact about the function
registry: that every call on the way up hands an error of one of its arguments on. This is a
stated property of a registry (`Registry.Propagates`), proved for the core registry
(`Registry.core_propagates`). A registry with a form that may skip an argument without
permitting its error (a conditional expression, for example) does not have the property, and
the proof for that registry fails instead of the claim becoming silently weaker. -/

/-- **The signature entry hands an error of an argument on.** For a signature the entry
covers and as many argument results as the signature has parameters: an error among the
argument results is a permitted result of the call.

意味: シグネチャの定義が、引数のエラーを呼び出しの結果として許すこと。その定義が受け持つシグネチャで、
引数の結果の数がシグネチャの引数の数と同じなら、引数の結果の中のどのエラーも、呼び出しの結果として
許される（ほかの結果も許されてよい）。引数を評価せずに済ませ、そのエラーを結果として許さない形の関数
（IF、CASE、COALESCE など）の定義は、これを満たさない。

例: `$add` は満たす（引数のエラーは呼び出しのエラー）。`$and` も満たす（`FALSE AND <エラー>` は FALSE でも
エラーでもよい: エラーは許される結果の 1 つ）。 -/
def SigSpec.Propagates (s : SigSpec) (f : FnRef) : Prop :=
  ∀ (o : Signature) (c : Ctx) (rs : List Res) (e : SqlError), s.covers o = true →
    rs.length = o.params.length → (.error e : Res) ∈ rs → s.RuleFor f o c rs (.error e)

/-- **Every usable entry of the registry hands an error of an argument on.**

意味: レジストリの、呼び出しに使えるどの定義も、引数のエラーを呼び出しの結果として許すこと
（`SigSpec.Propagates`）。

例: 中核のレジストリは満たす（`Registry.core_propagates`）。 -/
def Registry.Propagates (g : Registry) : Prop :=
  ∀ (f : FnRef) (o : Signature) (s : SigSpec), g.entry f o = some s → s.Propagates f

/-- An entry with the eager calling convention hands an error of an argument on. -/
theorem SigSpec.propagates_of_eager {s : SigSpec} (f : FnRef) (h : s.body.isEager = true) :
    s.Propagates f := by
  intro o c rs e _ _ he
  unfold SigSpec.RuleFor
  cases hb : s.body with
  | eager sem =>
    by_cases hs : f.safe = true
    · simp only [hs, ↓reduceIte]
      cases s.safe with
      | none => trivial
      | some sp => exact Or.inr ⟨e, he, rfl⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, FnBody.Rule]
      exact Or.inr ⟨e, he, rfl⟩
  | form _ _ => simp [hb, FnBody.isEager] at h
  | aggregate _ => simp [hb, FnBody.isEager] at h

/-- AND and OR hand an error of an operand on: the error is one of the results `Conn.Out`
permits (others may be permitted too). -/
theorem connSig'_propagates (k : Conn) (f : FnRef) : (connSig' k).Propagates f := by
  intro o c rs e hc hlen he
  cases (beq_iff_eq.1 hc : o = connSig)
  unfold SigSpec.RuleFor
  by_cases hs : f.safe = true
  · simp [hs, connSig']
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, connSig', FnBody.Rule, connRule]
    match rs, hlen, he with
    | [ra, rb], _, he =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      exact Or.inl ⟨e, by rcases he with h | h <;> simp [h], rfl⟩

/-- 題名: 中核の関数登録簿のどの関数も、引数のエラーを呼び出しの結果として許す

**The core registry hands errors of arguments on**: every function of it is eager or is
AND / OR.

**中核のレジストリのどの定義も、引数のエラーを呼び出しの結果として許す。** 中核の関数は、引数をすべて
評価する関数か、AND・OR である。引数を評価せずに済ませ、そのエラーを許さない形の関数をレジストリに加えると、
この証明は通らなくなる。 -/
theorem Registry.core_propagates : Registry.core.Propagates := by
  intro f o s h
  obtain ⟨sp, hfind, hmem, -, -⟩ := Registry.entry_spec h
  have hsp := (Registry.find_mem hfind).1
  simp only [Registry.core, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [addSpec, equalSpec, lessSpec, notSpec, isNullSpec, absSpec, andSpec, orSpec,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
  · subst hmem; exact SigSpec.propagates_of_eager f rfl
  · rcases hmem with rfl | rfl <;> exact SigSpec.propagates_of_eager f rfl
  · rcases hmem with rfl | rfl <;> exact SigSpec.propagates_of_eager f rfl
  · subst hmem; exact SigSpec.propagates_of_eager f rfl
  · subst hmem; exact SigSpec.propagates_of_eager f rfl
  · subst hmem; exact SigSpec.propagates_of_eager f rfl
  · subst hmem; exact connSig'_propagates _ f
  · subst hmem; exact connSig'_propagates _ f

mutual
/-- 意味: 式の中のどの呼び出しも、引数の式の数が、シグネチャの引数の数と同じであること。 -/
def Expr.arityOk : Expr → Bool
  | .col _ => true
  | .lit _ _ => true
  | .call _ sig args => decide (args.length = sig.params.length) && Expr.arityOkAll args
def Expr.arityOkAll : List Expr → Bool
  | [] => true
  | a :: as => a.arityOk && Expr.arityOkAll as
end

theorem Expr.semAll_length {env : Env} {r : Row} : ∀ {as : List Expr} {rs : List Res},
    Expr.SemAll env r as rs → rs.length = as.length
  | [], rs, h => by
    simp only [Expr.SemAll] at h
    simp [h]
  | a :: as, rs, h => by
    simp only [Expr.SemAll] at h
    obtain ⟨x, rest, -, hrest, rfl⟩ := h
    simp [Expr.semAll_length hrest]

theorem Expr.semAll_get {env : Env} {r : Row} : ∀ {as : List Expr} {rs : List Res},
    Expr.SemAll env r as rs → ∀ {i : Nat} {x : Expr}, as[i]? = some x → ∃ res, x.Sem env r res
  | [], _, _, i, x, hi => by simp at hi
  | a :: as, rs, h, i, x, hi => by
    simp only [Expr.SemAll] at h
    obtain ⟨y, rest, hy, hrest, -⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      exact ⟨y, hi ▸ hy⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      exact Expr.semAll_get hrest hi

mutual
theorem Expr.sem_error_of_callSite {env : Env} (hp : env.reg.Propagates) {r : Row} {y : CallSite}
    {s : SigSpec} {vs : List Value} {e : SqlError}
    (hargs : Expr.SemAll env r y.args (okAll vs)) (hent : env.reg.entry y.fn y.sig = some s)
    (hrule : s.RuleFor y.fn y.sig env.ctx (okAll vs) (.error e)) :
    ∀ x : Expr, x.arityOk = true → (∃ res, x.Sem env r res) → y ∈ x.callSites →
      x.Sem env r (.error e)
  | .col _, _, _, hm => by simp [Expr.callSites] at hm
  | .lit _ _, _, _, hm => by simp [Expr.callSites] at hm
  | .call g sig args, ha, ⟨res, hres⟩, hm => by
    simp only [Expr.callSites, List.mem_cons] at hm
    simp only [Expr.arityOk, Bool.and_eq_true, decide_eq_true_eq] at ha
    simp only [Expr.Sem] at hres ⊢
    obtain ⟨rs, hrs, -⟩ := hres
    rcases hm with rfl | hm
    · exact ⟨okAll vs, hargs, (Registry.apply_entry hent _ _ _).2 hrule⟩
    · obtain ⟨rs', hrs', hmem⟩ :=
        Expr.semAll_error_of_callSite hp hargs hent hrule args ha.2 rs hrs hm
      refine ⟨rs', hrs', ?_⟩
      cases hg : env.reg.entry g sig with
      | none => simp [Registry.Apply, hg]
      | some sg =>
        obtain ⟨-, -, -, hcov, -⟩ := Registry.entry_spec hg
        exact (Registry.apply_entry hg _ _ _).2
          (hp g sig sg hg sig env.ctx rs' e hcov (by rw [Expr.semAll_length hrs', ha.1]) hmem)
theorem Expr.semAll_error_of_callSite {env : Env} (hp : env.reg.Propagates) {r : Row}
    {y : CallSite} {s : SigSpec} {vs : List Value} {e : SqlError}
    (hargs : Expr.SemAll env r y.args (okAll vs)) (hent : env.reg.entry y.fn y.sig = some s)
    (hrule : s.RuleFor y.fn y.sig env.ctx (okAll vs) (.error e)) :
    ∀ as : List Expr, Expr.arityOkAll as = true → ∀ rs, Expr.SemAll env r as rs →
      y ∈ Expr.callSitesAll as → ∃ rs', Expr.SemAll env r as rs' ∧ (.error e : Res) ∈ rs'
  | [], _, _, _, hm => by simp [Expr.callSitesAll] at hm
  | a :: as, ha, rs, hrs, hm => by
    simp only [Expr.callSitesAll, List.mem_append] at hm
    simp only [Expr.arityOkAll, Bool.and_eq_true] at ha
    simp only [Expr.SemAll] at hrs
    obtain ⟨x, rest, hx, hrest, rfl⟩ := hrs
    rcases hm with hm | hm
    · refine ⟨.error e :: rest, ?_, List.mem_cons_self⟩
      simp only [Expr.SemAll]
      exact ⟨_, rest, Expr.sem_error_of_callSite hp hargs hent hrule a ha.1 ⟨x, hx⟩ hm, hrest, rfl⟩
    · obtain ⟨rest', h1, h2⟩ :=
        Expr.semAll_error_of_callSite hp hargs hent hrule as ha.2 rest hrest hm
      refine ⟨x :: rest', ?_, List.mem_cons_of_mem _ h2⟩
      simp only [Expr.SemAll]
      exact ⟨x, rest', hx, h1, rfl⟩
end

/-- 題名: 関数がエラーを伝える登録簿のもとでは、どの呼び出しも引数の数がシグネチャに合い、その行で何らかの結果が許される式なら、式の中の呼び出しのエラーは、式全体に許される結果である

**The error of a call inside an expression is a permitted result of the expression.**
Let the registry hand errors of arguments on (`Registry.Propagates`), let every call of the
expression `x` have as many arguments as its signature has parameters, and let `x` have some
permitted result on the row `r`. If a call of `f` inside `x` gives the error `e` on the
argument values `vs` (`Expr.CallErr`), then `e` is a permitted result of `x` on `r`: the
error of that call is handed on by every call around it.

What is not said: that `e` is the only permitted result of `x` (AND and OR may also permit a
value next to an error of an operand), and that no other call of `x` gives an error.

**式の中の呼び出しのエラーは、式全体に許される結果である。** レジストリが引数のエラーを呼び出しの結果として
許し（`Registry.Propagates`）、式 `x` の中のどの呼び出しも引数の数がシグネチャに合い、`x` が行 `r` の上で
何らかの結果を持つとする。`x` の中の関数 `f` の呼び出しが、引数の値 `vs` に対してエラー `e` になるなら
（`Expr.CallErr`）、`e` は、行 `r` の上で `x` に許される結果である: その呼び出しのエラーは、外側のどの
呼び出しでも、結果として許される。述べていないこと: `e` が `x` に許される唯一の結果であること（AND・OR は、
オペランドのエラーのほかに値も許すことがある）、`x` のほかの呼び出しがエラーにならないこと。

変数:
* `env` — 実行環境。例: 中核のレジストリと、ある実行時の文脈
* `r` — 行。例: `x` が 9223372036854775807 の行
* `x` — 式。例: `NOT (x + 1 < 0)`
* `f` — 関数。例: `$add`
* `vs` — 引数の値。例: `(9223372036854775807, 1)`
* `e` — エラー。例: 「桁あふれ」 -/
theorem Expr.sem_error_of_callErr {env : Env} (hp : env.reg.Propagates) {r : Row} {x : Expr}
    {f : FnRef} {vs : List Value} {e : SqlError} (ha : x.arityOk = true)
    (hx : ∃ res, x.Sem env r res) (h : x.CallErr env r f vs e) : x.Sem env r (.error e) := by
  obtain ⟨y, s, hmem, rfl, hargs, hent, hrule⟩ := h
  exact Expr.sem_error_of_callSite hp hargs hent hrule x ha hx hmem

end Flowtract.GoogleSql

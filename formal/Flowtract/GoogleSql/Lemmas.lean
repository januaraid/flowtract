import Flowtract.GoogleSql.CoreFns
import Flowtract.GoogleSql.Source

/-!
# Flowtract.GoogleSql.Lemmas — supporting lemmas for authors of proofs about queries

A proof that a query satisfies a requirement starts from `srcSem` and has to open, step by
step, the definitions of the source semantics: the outcome of a query (`srcSem`,
`srcCore`), what the query makes of one row (`Query.RowSem`), the result of an expression
(`Expr.Sem`, `Expr.SemAll`) and the meaning of a call of a function of the core registry
(`Registry.Apply` for `Registry.core`, `eagerLift`, `strict1`, `strict2`, `Conn.Out`).
The lemmas of this file do these steps once.

**They state nothing new about the semantics.** Each of them is derived from the
definitions named above and from nothing else; none is used by a definition, by the
conversion or by the generation of proof goals. A proof may use them or open the
definitions itself; the result is checked by the kernel either way.

Contents, in the order a proof usually needs them:

1. the outcome of an order-free query: `srcSem_success`, `srcSem_failure`, and
   `srcSem_deterministic` — when the query makes of every row a function of the row, every
   table it may return is a permutation of `rows.filterMap f` — and its form "filter, then
   project", `srcSem_filter_map`;
2. one row: `Query.rowSem_some`, `Query.rowSem_none`, `Query.rowSem_eq`;
3. expressions: `Expr.sem_col` (with `colResult`), `Expr.sem_lit`, `Expr.sem_call1`,
   `Expr.sem_call2`, `Expr.semAll_nil`, `Expr.semAll_cons`, `Expr.semAll_cols`,
   `Expr.semAll_cols_ok`, and for the first `n` columns in order `Expr.semAll_cols_range`;
4. the eager calling convention for one and two arguments (`eagerLift_one`,
   `eagerLift_two`, `Registry.apply_fn1`, `Registry.apply_fn2`) and the values of strict
   functions (`strict1_some`, `strict2_some`, …);
5. the functions of the core registry, each for exactly the signatures the registry has:
   `core_not`, `core_less_int`, `core_less_bool`, `core_equal_int`, `core_equal_bool`,
   `core_add`, `core_is_null`, `core_abs`, `core_safe_abs`, `core_and`, `core_or`, each with
   a form for arguments that are values (`…_ok`) and, where it reads better, for concrete
   kinds of values; and, in the other direction, what the argument was when the value of
   the call is known (`strict1_notD_true`, `strict1_notD_false`, `strict2_lessD_int_true`,
   `strict2_lessD_true_int`, `strict2_equalD_int_true`);
6. AND and OR (`Conn.Out`): what the operands are when the result is TRUE
   (`Conn.and_true`, `Conn.or_true`), the result for two BOOL values (`Conn.out_values`),
   and the complete list of results next to a failing operand (`Conn.out_ok_error`,
   `Conn.out_error_ok`, `Conn.out_error_error`);
7. a value known not to be NULL: `Row.int_of_not_null`, `Row.bool_of_not_null` (for an input
   row and a column declared REQUIRED: `Flowtract.Verify.InputRow.int` and `InputRow.bool`).

The lemmas about a function are about the non-`SAFE.` call, except `core_safe_abs`: `ABS`
is the only core entry with a `SAFE.` variant, and a `SAFE.` call of another core function
has no usable entry (no formal meaning; nothing can be proved about it).
-/

namespace Flowtract.GoogleSql

/-! ## The outcome of a query -/

/-- A list related pointwise by a relation that determines its right side is the image of
the left side.

**各要素について、関係が右側の値を左側の値の関数として決めるなら、点ごとに関係づけられた右側の
リストは、左側のリストにその関数を当てはめたものである。**

変数:
* `R` — 要素どうしの関係
* `f` — 左側の要素から右側の要素を決める関数
* `as`、`bs` — 点ごとに関係づけられた 2 つのリスト -/
theorem Pointwise.eq_map {α β : Type} {R : α → β → Prop} {f : α → β} :
    ∀ {as : List α} {bs : List β}, Pointwise R as bs → (∀ a ∈ as, ∀ b, R a b → b = f a) →
      bs = as.map f
  | _, _, .nil, _ => rfl
  | _, _, .cons hab hrest, h => by
    rw [List.map_cons, h _ List.mem_cons_self _ hab,
      Pointwise.eq_map hrest fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b hb]

/-- The successful outcomes of an order-free query.

**順序に依存しないクエリが表 `t` を返して成功するのは、参照元のテーブルが在り、その各行について
クエリが行から作るもの（残して射影した行、または落とす）を並べ、残った行を任意の順に並べたものが
`t` であるとき、そのときに限る。**

変数:
* `env` — 実行環境
* `q` — クエリ（ORDER BY も LIMIT も無い）
* `db` — 入力のデータベース
* `t` — 返される表 -/
theorem srcSem_success {env : Env} {q : Query} (hof : q.OrderFree) (db : Database) (t : Table) :
    srcSem env q db (.success t) ↔
      ∃ rows xs, db q.source = some rows ∧ Pointwise (q.RowSem env) rows xs ∧
        List.Perm (xs.filterMap id) t := by
  simp only [srcSem, hof, ↓reduceIte, srcCore]
  constructor
  · rintro (⟨rows, xs, t', hdb, hpw, ht, hperm⟩ | ⟨h, _⟩)
    · cases ht
      exact ⟨rows, xs, hdb, hpw, hperm⟩
    · cases h
  · rintro ⟨rows, xs, hdb, hpw, hperm⟩
    exact Or.inl ⟨rows, xs, t, hdb, hpw, rfl, hperm⟩

/-- The failing outcome of an order-free query.

**順序に依存しないクエリが失敗しうるのは、`Query.Fails` が定めるとおり、参照元のテーブルが無いか、
ある行で条件または SELECT の式がエラーになりうるとき、そのときに限る。**

変数:
* `env` — 実行環境
* `q` — クエリ（ORDER BY も LIMIT も無い）
* `db` — 入力のデータベース -/
theorem srcSem_failure {env : Env} {q : Query} (hof : q.OrderFree) (db : Database) :
    srcSem env q db .failure ↔ ∃ e, q.Fails env db e := by
  show (if q.OrderFree then srcCore env q db .failure else True) ↔ _
  simp only [hof, ↓reduceIte]
  unfold srcCore
  constructor
  · rintro (⟨_, _, _, _, _, h, _⟩ | ⟨_, h⟩)
    · cases h
    · exact h
  · exact fun h => Or.inr ⟨rfl, h⟩

/-- **The deterministic-query lemma.** If, on the rows of the source table, what the query
makes of a row is a function `f` of the row, then every table the query may return is a
permutation of `rows.filterMap f`.

**クエリが参照元のテーブルの各行から作るものが、行の関数 `f` で決まるなら、クエリが返しうる表は
どれも、`rows.filterMap f`（各行に `f` を当てはめ、残った行を集めたもの）を並べ替えたものである。**

変数:
* `env` — 実行環境
* `q` — クエリ（ORDER BY も LIMIT も無い）
* `db` — 入力のデータベース
* `f` — 行から、残して射影した行（`some`）または落とす（`none`）を決める関数
* `t` — クエリが返した表 -/
theorem srcSem_deterministic {env : Env} {q : Query} (hof : q.OrderFree) {db : Database}
    {f : Row → Option Row}
    (hf : ∀ rows, db q.source = some rows → ∀ r ∈ rows, ∀ x, q.RowSem env r x → x = f r)
    {t : Table} (h : srcSem env q db (.success t)) :
    ∃ rows, db q.source = some rows ∧ List.Perm (rows.filterMap f) t := by
  obtain ⟨rows, xs, hdb, hpw, hperm⟩ := (srcSem_success hof db t).1 h
  refine ⟨rows, hdb, ?_⟩
  rw [Pointwise.eq_map hpw (hf rows hdb), List.filterMap_map] at hperm
  exact hperm

/-- Keeping the rows that satisfy `keep` and mapping them by `out`, written as one
`filterMap`. -/
theorem filterMap_keep_out {α β : Type} (keep : α → Bool) (out : α → β) (l : List α) :
    l.filterMap (fun a => if keep a then some (out a) else none) = (l.filter keep).map out := by
  induction l with
  | nil => rfl
  | cons a as ih => cases hq : keep a <;> simp [hq, ih]

/-- **The deterministic-query lemma, in the form "filter, then project".** If, on the rows
of the source table, the query keeps exactly the rows with `keep r` and makes `out r` of
them, then every table the query may return is a permutation of
`(rows.filter keep).map out`.

**クエリが参照元のテーブルの各行について、`keep r` の行だけを残して `out r` にするなら、クエリが
返しうる表はどれも、`(rows.filter keep).map out`（残すべき行を選び、出力の行に直したもの）を
並べ替えたものである。行ごとの前提は `Query.rowSem_eq` で示せる。**

変数:
* `env` — 実行環境
* `q` — クエリ（ORDER BY も LIMIT も無い）
* `db` — 入力のデータベース
* `keep` — 残すべき行かどうかの判定
* `out` — 残す行の出力の行
* `t` — クエリが返した表 -/
theorem srcSem_filter_map {env : Env} {q : Query} (hof : q.OrderFree) {db : Database}
    {keep : Row → Bool} {out : Row → Row}
    (hf : ∀ rows, db q.source = some rows → ∀ r ∈ rows, ∀ x, q.RowSem env r x →
      x = if keep r then some (out r) else none)
    {t : Table} (h : srcSem env q db (.success t)) :
    ∃ rows, db q.source = some rows ∧ List.Perm ((rows.filter keep).map out) t := by
  obtain ⟨rows, hdb, hperm⟩ := srcSem_deterministic hof hf h
  exact ⟨rows, hdb, filterMap_keep_out keep out rows ▸ hperm⟩

/-! ## One row -/

/-- A row is kept and projected to `out`.

**クエリが行を残して `out` に射影するのは、WHERE の条件の結果が TRUE で、SELECT の式がすべて値を
持ち、その値の並びが `out` であるとき、そのときに限る。**

変数:
* `env` — 実行環境
* `q` — クエリ
* `r` — 入力の行
* `out` — 出力の行 -/
theorem Query.rowSem_some {env : Env} {q : Query} {r : Row} {out : Row} :
    q.RowSem env r (some out) ↔
      ∃ v, q.filter.Sem env r (.ok v) ∧ v.asBool = .ok (some true) ∧
        Expr.SemAll env r q.select (okAll out) := by
  constructor
  · rintro ⟨v, hf, ⟨hv, out', hsel, hx⟩ | ⟨_, _, _, hx⟩⟩
    · cases hx
      exact ⟨v, hf, hv, hsel⟩
    · cases hx
  · rintro ⟨v, hf, hv, hsel⟩
    exact ⟨v, hf, Or.inl ⟨hv, out, hsel, rfl⟩⟩

/-- A row is dropped.

**クエリが行を落とすのは、WHERE の条件の結果が BOOL として読める値で、TRUE でない（FALSE または
NULL）とき、そのときに限る。**

変数:
* `env` — 実行環境
* `q` — クエリ
* `r` — 入力の行 -/
theorem Query.rowSem_none {env : Env} {q : Query} {r : Row} :
    q.RowSem env r none ↔
      ∃ v b, q.filter.Sem env r (.ok v) ∧ v.asBool = .ok b ∧ b ≠ some true := by
  constructor
  · rintro ⟨v, hf, ⟨_, _, _, hx⟩ | ⟨b, hb, hne, _⟩⟩
    · cases hx
    · exact ⟨v, b, hf, hb, hne⟩
  · rintro ⟨v, b, hf, hb, hne⟩
    exact ⟨v, hf, Or.inr ⟨b, hb, hne, rfl⟩⟩

/-- What a query makes of a row, from three facts about the row: a TRUE filter means the
row is one to keep; on a row to keep the filter is TRUE whenever it has a value; on a row
to keep the SELECT list has the values `out r` whenever it has values.

**行について次の 3 つが分かれば、クエリがその行から作るものは「残すべき行なら `out r`、そうで
なければ落とす」に決まる。(1) 条件が TRUE なら残すべき行である。(2) 残すべき行では、条件が値を持つ
かぎり TRUE である。(3) 残すべき行では、SELECT の式がすべて値を持つかぎり、その並びは `out r`
である。**

変数:
* `env` — 実行環境
* `q` — クエリ
* `r` — 入力の行
* `keep` — 残すべき行かどうかの判定
* `out` — 残す行の出力の行
* `x` — クエリが行から作ったもの -/
theorem Query.rowSem_eq {env : Env} {q : Query} {r : Row} {keep : Row → Bool} {out : Row → Row}
    (h1 : ∀ v, q.filter.Sem env r (.ok v) → v.asBool = .ok (some true) → keep r = true)
    (h2 : keep r = true → ∀ v, q.filter.Sem env r (.ok v) → v.asBool = .ok (some true))
    (h3 : keep r = true → ∀ o, Expr.SemAll env r q.select (okAll o) → o = out r)
    {x : Option Row} (h : q.RowSem env r x) :
    x = if keep r then some (out r) else none := by
  obtain ⟨v, hf, ⟨hv, o, hsel, rfl⟩ | ⟨b, hb, hne, rfl⟩⟩ := h
  · have hk := h1 v hf hv
    rw [hk, h3 hk o hsel]
    rfl
  · cases hk : keep r
    · rfl
    · rw [h2 hk v hf] at hb
      cases hb
      exact absurd rfl hne

/-! ## Expressions -/

/-- The result of a column reference on a row: the value at the position, or the error
"unknown column" when the row has no such position.

意味: 行の上での列の参照の結果。その位置に値があればその値、行にその位置が無ければ「存在しない列」の
エラー。

例: 行 `[1, 10, 500]` の位置 2 は値 `500`、位置 5 はエラー。 -/
def colResult (r : Row) (i : Nat) : Res :=
  match r[i]? with
  | some v => .ok v
  | none => .error .unknownColumn

theorem colResult_ok {r : Row} {i : Nat} {v : Value} : colResult r i = .ok v ↔ r[i]? = some v := by
  unfold colResult
  split
  · rename_i w hw
    rw [hw]
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; rfl
  · rename_i hn
    rw [hn]
    constructor
    · intro h; cases h
    · intro h; cases h

theorem colResult_of_get {r : Row} {i : Nat} {v : Value} (h : r[i]? = some v) :
    colResult r i = .ok v := colResult_ok.2 h

/-- The result of a column reference.

**列の参照の許される結果は、ただ 1 つ、`colResult r i`（その位置の値、無ければエラー）である。**

変数:
* `env` — 実行環境
* `r` — 行
* `i` — 列の位置
* `res` — 結果 -/
theorem Expr.sem_col (env : Env) (r : Row) (i : Nat) (res : Res) :
    (Expr.col i).Sem env r res ↔ res = colResult r i := by
  simp only [Expr.Sem, colResult]
  cases r[i]? <;> exact Iff.rfl

/-- The result of a literal.

**定数の許される結果は、ただ 1 つ、その値である。**

変数:
* `env` — 実行環境
* `r` — 行
* `t`、`v` — 定数の型と値
* `res` — 結果 -/
theorem Expr.sem_lit (env : Env) (r : Row) (t : SqlType) (v : Value) (res : Res) :
    (Expr.lit t v).Sem env r res ↔ res = .ok v := by
  simp only [Expr.Sem]

theorem Expr.semAll_nil (env : Env) (r : Row) (rs : List Res) :
    Expr.SemAll env r [] rs ↔ rs = [] := by
  simp only [Expr.SemAll]

theorem Expr.semAll_cons (env : Env) (r : Row) (a : Expr) (as : List Expr) (rs : List Res) :
    Expr.SemAll env r (a :: as) rs ↔
      ∃ x rest, a.Sem env r x ∧ Expr.SemAll env r as rest ∧ rs = x :: rest := by
  simp only [Expr.SemAll]

/-- The results of one expression.

**式 1 つの並びの結果は、その式の結果 1 つの並びである。**

変数:
* `env` — 実行環境
* `r` — 行
* `a` — 式
* `rs` — 結果の並び -/
theorem Expr.semAll_one (env : Env) (r : Row) (a : Expr) (rs : List Res) :
    Expr.SemAll env r [a] rs ↔ ∃ x, a.Sem env r x ∧ rs = [x] := by
  simp only [Expr.SemAll]
  constructor
  · rintro ⟨x, rest, hx, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, [], hx, rfl, rfl⟩

/-- The results of two expressions.

**式 2 つの並びの結果は、それぞれの式の結果を並べたものである。**

変数:
* `env` — 実行環境
* `r` — 行
* `a`、`b` — 式
* `rs` — 結果の並び -/
theorem Expr.semAll_two (env : Env) (r : Row) (a b : Expr) (rs : List Res) :
    Expr.SemAll env r [a, b] rs ↔ ∃ x y, a.Sem env r x ∧ b.Sem env r y ∧ rs = [x, y] := by
  simp only [Expr.SemAll]
  constructor
  · rintro ⟨x, rest, hx, ⟨y, rest', hy, rfl, rfl⟩, rfl⟩
    exact ⟨x, y, hx, hy, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, _, hx, ⟨y, [], hy, rfl, rfl⟩, rfl⟩

/-- A call with one argument.

**引数 1 つの関数呼び出しの結果は、引数の結果 `ra` があって、レジストリがその呼び出しに `ra` から
許す結果である。**

変数:
* `env` — 実行環境
* `r` — 行
* `f`、`sig` — 関数と解決済みのシグネチャ
* `a` — 引数の式
* `res` — 結果 -/
theorem Expr.sem_call1 (env : Env) (r : Row) (f : FnRef) (sig : Signature) (a : Expr)
    (res : Res) :
    (Expr.call f sig [a]).Sem env r res ↔
      ∃ ra, a.Sem env r ra ∧ env.reg.Apply env.ctx f sig [ra] res := by
  simp only [Expr.Sem, Expr.semAll_one]
  constructor
  · rintro ⟨rs, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, ⟨x, hx, rfl⟩, h⟩

/-- A call with two arguments.

**引数 2 つの関数呼び出しの結果は、引数の結果 `ra`、`rb` があって、レジストリがその呼び出しに
`ra`、`rb` から許す結果である。**

変数:
* `env` — 実行環境
* `r` — 行
* `f`、`sig` — 関数と解決済みのシグネチャ
* `a`、`b` — 引数の式
* `res` — 結果 -/
theorem Expr.sem_call2 (env : Env) (r : Row) (f : FnRef) (sig : Signature) (a b : Expr)
    (res : Res) :
    (Expr.call f sig [a, b]).Sem env r res ↔
      ∃ ra rb, a.Sem env r ra ∧ b.Sem env r rb ∧ env.reg.Apply env.ctx f sig [ra, rb] res := by
  simp only [Expr.Sem, Expr.semAll_two]
  constructor
  · rintro ⟨rs, ⟨x, y, hx, hy, rfl⟩, h⟩
    exact ⟨x, y, hx, hy, h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨_, ⟨x, y, hx, hy, rfl⟩, h⟩

/-- A SELECT list of plain column references.

**列の参照だけを並べた式の並びの結果は、ただ 1 つ、各位置の `colResult` を並べたものである。**

変数:
* `env` — 実行環境
* `r` — 行
* `cols` — 参照する列の位置の並び
* `rs` — 結果の並び -/
theorem Expr.semAll_cols (env : Env) (r : Row) :
    ∀ (cols : List Nat) (rs : List Res),
      Expr.SemAll env r (cols.map Expr.col) rs ↔ rs = cols.map (colResult r)
  | [], rs => by simp only [List.map_nil, Expr.SemAll]
  | i :: cols, rs => by
    simp only [List.map_cons, Expr.SemAll, Expr.sem_col, Expr.semAll_cols env r cols]
    constructor
    · rintro ⟨x, rest, rfl, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨_, _, rfl, rfl, rfl⟩

/-- A SELECT list of plain column references has values exactly when the row has every
position, and the values are those of the positions.

**列の参照だけを並べた式の並びがすべて値を持ち、その並びが `out` であるのは、行が参照するどの位置も
持ち、各位置の値を並べたものが `out` であるとき、そのときに限る。**

変数:
* `env` — 実行環境
* `r` — 行
* `cols` — 参照する列の位置の並び
* `out` — 値の並び（出力の行） -/
theorem Expr.semAll_cols_ok (env : Env) (r : Row) :
    ∀ (cols : List Nat) (out : Row),
      Expr.SemAll env r (cols.map Expr.col) (okAll out) ↔
        cols.map (fun i => r[i]?) = out.map some
  | [], out => by
    rw [Expr.semAll_cols]
    cases out <;> simp [okAll]
  | i :: cols, out => by
    have ih := Expr.semAll_cols_ok env r cols
    simp only [Expr.semAll_cols] at ih ⊢
    cases out with
    | nil => simp [okAll]
    | cons v out =>
      simp only [okAll, List.map_cons, List.cons.injEq]
      rw [show List.map Except.ok out = okAll out from rfl, ih out]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨colResult_ok.1 h.symm, h'⟩
      · rintro ⟨h, h'⟩
        exact ⟨(colResult_ok.2 h).symm, h'⟩

/-- A SELECT list that is the first `n` columns in order (`SELECT c0, c1, …`) has values
exactly when the row has at least `n` positions, and the output row is then the first `n`
values of the row.

**先頭から `n` 個の列をその順に参照する式の並び（位置 `0, 1, …, n-1`）がすべて値を持ち、その並びが
`out` であるのは、行が `n` 個以上の位置を持ち、`out` が行の先頭 `n` 個であるとき、そのときに限る。**

変数:
* `env` — 実行環境
* `r` — 行
* `n` — 参照する列の個数
* `out` — 値の並び（出力の行）

例: `Expr.SemAll env r [.col 0, .col 1, .col 2] (okAll o)` から、`(Expr.semAll_cols_range env r 3 o).1`
で `3 ≤ r.length ∧ o = r.take 3` を得る。 -/
theorem Expr.semAll_cols_range (env : Env) (r : Row) (n : Nat) (out : Row) :
    Expr.SemAll env r ((List.range n).map Expr.col) (okAll out) ↔
      n ≤ r.length ∧ out = r.take n := by
  rw [Expr.semAll_cols_ok]
  constructor
  · intro h
    have hi : ∀ i, i < n → (out[i]?).map some = some (r[i]?) := by
      intro i hin
      have := congrArg (·[i]?) h
      simpa [List.getElem?_map, List.getElem?_range hin] using this.symm
    have hn : n ≤ r.length := by
      cases n with
      | zero => exact Nat.zero_le _
      | succ k =>
        have := hi k (Nat.lt_succ_self k)
        cases ho : out[k]? with
        | none => rw [ho] at this; simp at this
        | some v =>
          rw [ho] at this
          have hr : r[k]? = some v := by simpa using this.symm
          have := (List.getElem?_eq_some_iff.1 hr).1
          omega
    refine ⟨hn, ?_⟩
    have hlen : out.length = n := by simpa using (congrArg List.length h).symm
    apply List.ext_getElem?
    intro i
    by_cases hin : i < n
    · have := hi i hin
      rw [List.getElem?_take_of_lt hin]
      cases ho : out[i]? with
      | none => rw [ho] at this; simp at this
      | some v => rw [ho] at this; simpa using this
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · rintro ⟨hn, rfl⟩
    apply List.ext_getElem?
    intro i
    by_cases hin : i < n
    · simp [List.getElem?_map, List.getElem?_range hin, List.getElem?_take_of_lt hin]
      have : i < r.length := by omega
      simp [List.getElem?_eq_getElem this]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ## The eager calling convention and strict functions -/

/-- The eager convention for one argument.

**引数 1 つの先行評価の呼び出しでは、引数が値ならその値についての関係が結果を決め、引数がエラー
なら結果はそのエラーである。**

変数:
* `R` — 引数の値の並びと結果の関係
* `ra` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem eagerLift_one (R : List Value → Res → Prop) (ra res : Res) :
    eagerLift R [ra] res ↔
      (∃ v, ra = .ok v ∧ R [v] res) ∨ (∃ e, ra = .error e ∧ res = .error e) := by
  constructor
  · rintro (⟨vs, hvs, h⟩ | ⟨e, he, rfl⟩)
    · rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp [okAll] at hvs
      subst hvs
      exact Or.inl ⟨v, rfl, h⟩
    · exact Or.inr ⟨e, (List.mem_singleton.1 he).symm, rfl⟩
  · rintro (⟨v, rfl, h⟩ | ⟨e, rfl, rfl⟩)
    · exact Or.inl ⟨[v], rfl, h⟩
    · exact Or.inr ⟨e, List.mem_cons_self, rfl⟩

/-- The eager convention for two arguments.

**引数 2 つの先行評価の呼び出しでは、両方の引数が値ならその値についての関係が結果を決め、
そうでなければ結果はどちらかの引数のエラーである（両方がエラーなら、どちらのエラーでもよい）。**

変数:
* `R` — 引数の値の並びと結果の関係
* `ra`、`rb` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem eagerLift_two (R : List Value → Res → Prop) (ra rb res : Res) :
    eagerLift R [ra, rb] res ↔
      (∃ x y, ra = .ok x ∧ rb = .ok y ∧ R [x, y] res) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e) := by
  constructor
  · rintro (⟨vs, hvs, h⟩ | ⟨e, he, rfl⟩)
    · rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, vs⟩⟩⟩ <;> simp [okAll] at hvs
      obtain ⟨rfl, rfl⟩ := hvs
      exact Or.inl ⟨x, y, rfl, rfl, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      exact Or.inr ⟨e, he.imp Eq.symm Eq.symm, rfl⟩
  · rintro (⟨x, y, rfl, rfl, h⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨[x, y], rfl, h⟩
    · refine Or.inr ⟨e, ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact he.imp Eq.symm Eq.symm

/-- A non-`SAFE.` call of an eager, deterministic entry with one argument.

**先行評価で決定的な関数の、引数 1 つの呼び出し（`SAFE.` でない）の結果は、引数が値 `v` なら
`fn [v]`、引数がエラーならそのエラーである。**

変数:
* `g` — レジストリ
* `f`、`o` — 関数と解決済みのシグネチャ
* `s` — その呼び出しのシグネチャの定義
* `fn` — 引数の値の並びから結果を決める関数
* `ra` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem Registry.apply_fn1 {g : Registry} {f : FnRef} {o : Signature} {s : SigSpec}
    (h : g.entry f o = some s) (hsafe : f.safe = false) {sem : Signature → FnSem}
    (hb : s.body = .eager sem) {fn : List Value → Res} (hfn : sem o = .fn fn) (c : Ctx)
    (ra res : Res) :
    g.Apply c f o [ra] res ↔
      (∃ v, ra = .ok v ∧ res = fn [v]) ∨ (∃ e, ra = .error e ∧ res = .error e) := by
  rw [Registry.apply_eager h hsafe hb, eagerLift_one, hfn]
  rfl

/-- A non-`SAFE.` call of an eager, deterministic entry with two arguments.

**先行評価で決定的な関数の、引数 2 つの呼び出し（`SAFE.` でない）の結果は、両方の引数が値なら
`fn [x, y]`、そうでなければどちらかの引数のエラーである。**

変数:
* `g` — レジストリ
* `f`、`o` — 関数と解決済みのシグネチャ
* `s` — その呼び出しのシグネチャの定義
* `fn` — 引数の値の並びから結果を決める関数
* `ra`、`rb` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem Registry.apply_fn2 {g : Registry} {f : FnRef} {o : Signature} {s : SigSpec}
    (h : g.entry f o = some s) (hsafe : f.safe = false) {sem : Signature → FnSem}
    (hb : s.body = .eager sem) {fn : List Value → Res} (hfn : sem o = .fn fn) (c : Ctx)
    (ra rb res : Res) :
    g.Apply c f o [ra, rb] res ↔
      (∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = fn [x, y]) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e) := by
  rw [Registry.apply_eager h hsafe hb, eagerLift_two, hfn]
  rfl

theorem strict1_some (f : Datum → Res) (a : Datum) : strict1 f [some a] = f a := rfl

theorem strict1_null (f : Datum → Res) : strict1 f [none] = .ok none := rfl

theorem strict2_some (f : Datum → Datum → Res) (a b : Datum) :
    strict2 f [some a, some b] = f a b := rfl

theorem strict2_null_left (f : Datum → Datum → Res) (y : Value) :
    strict2 f [none, y] = .ok none := rfl

theorem strict2_null_right (f : Datum → Datum → Res) (x : Value) :
    strict2 f [x, none] = .ok none := by
  cases x <;> rfl

/-! ## The functions of the core registry -/

/-- `NOT a` (`$not`, BOOL → BOOL).

**`NOT` の呼び出しの結果は、引数が値 `v` なら `strict1 notD [v]`（NULL なら NULL、BOOL ならその
否定）、引数がエラーならそのエラーである。**

変数:
* `c` — 実行時の文脈
* `ra` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem core_not (c : Ctx) (ra res : Res) :
    Registry.core.Apply c ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [ra] res ↔
      (∃ v, ra = .ok v ∧ res = strict1 notD [v]) ∨ (∃ e, ra = .error e ∧ res = .error e) :=
  Registry.apply_fn1 (s := notBool) (sem := fun _ => .fn (strict1 notD)) rfl rfl rfl rfl c ra res

theorem core_not_ok (c : Ctx) (v : Value) (res : Res) :
    Registry.core.Apply c ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [.ok v] res ↔
      res = strict1 notD [v] := by
  rw [core_not]
  constructor
  · rintro (⟨w, hw, h⟩ | ⟨e, he, _⟩)
    · cases hw; exact h
    · cases he
  · exact fun h => Or.inl ⟨v, rfl, h⟩

/-- `NOT` of a BOOL value is its negation. -/
theorem core_not_bool (c : Ctx) (b : Bool) (res : Res) :
    Registry.core.Apply c ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [.ok (Value.bool b)] res ↔
      res = .ok (Value.bool !b) := core_not_ok c _ res

/-- `a < b` on INT64 (`$less`, INT64, INT64 → BOOL).

**INT64 どうしの `<` の呼び出しの結果は、両方の引数が値なら `strict2 lessD [x, y]`（どちらかが
NULL なら NULL、整数どうしなら大小の真偽）、そうでなければどちらかの引数のエラーである。**

変数:
* `c` — 実行時の文脈
* `ra`、`rb` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem core_less_int (c : Ctx) (ra rb res : Res) :
    Registry.core.Apply c ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [ra, rb] res ↔
      (∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = strict2 lessD [x, y]) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e) :=
  Registry.apply_fn2 (s := cmpInt lessD) (sem := fun _ => .fn (strict2 lessD)) rfl rfl rfl rfl
    c ra rb res

/-- `a < b` on BOOL (`$less`, BOOL, BOOL → BOOL; FALSE < TRUE). -/
theorem core_less_bool (c : Ctx) (ra rb res : Res) :
    Registry.core.Apply c ⟨"$less", false⟩ ⟨[.bool, .bool], .bool⟩ [ra, rb] res ↔
      (∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = strict2 lessD [x, y]) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e) :=
  Registry.apply_fn2 (s := cmpBool lessD) (sem := fun _ => .fn (strict2 lessD)) rfl rfl rfl rfl
    c ra rb res

/-- `a = b` on INT64 (`$equal`, INT64, INT64 → BOOL).

**INT64 どうしの `=` の呼び出しの結果は、両方の引数が値なら `strict2 equalD [x, y]`（どちらかが
NULL なら NULL、整数どうしなら等しいかどうかの真偽）、そうでなければどちらかの引数のエラーである。**

変数:
* `c` — 実行時の文脈
* `ra`、`rb` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem core_equal_int (c : Ctx) (ra rb res : Res) :
    Registry.core.Apply c ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩ [ra, rb] res ↔
      (∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = strict2 equalD [x, y]) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e) :=
  Registry.apply_fn2 (s := cmpInt equalD) (sem := fun _ => .fn (strict2 equalD)) rfl rfl rfl rfl
    c ra rb res

/-- `a = b` on BOOL (`$equal`, BOOL, BOOL → BOOL). -/
theorem core_equal_bool (c : Ctx) (ra rb res : Res) :
    Registry.core.Apply c ⟨"$equal", false⟩ ⟨[.bool, .bool], .bool⟩ [ra, rb] res ↔
      (∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = strict2 equalD [x, y]) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e) :=
  Registry.apply_fn2 (s := cmpBool equalD) (sem := fun _ => .fn (strict2 equalD)) rfl rfl rfl rfl
    c ra rb res

/-- `a + b` on INT64 (`$add`, INT64, INT64 → INT64).

**INT64 どうしの `+` の呼び出しの結果は、両方の引数が値なら `strict2 addD [x, y]`（どちらかが
NULL なら NULL、整数どうしなら和。和が INT64 の範囲を出るなら桁あふれのエラー）、そうでなければ
どちらかの引数のエラーである。**

変数:
* `c` — 実行時の文脈
* `ra`、`rb` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem core_add (c : Ctx) (ra rb res : Res) :
    Registry.core.Apply c ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [ra, rb] res ↔
      (∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = strict2 addD [x, y]) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e) :=
  Registry.apply_fn2 (s := addInt) (sem := fun _ => .fn (strict2 addD)) rfl rfl rfl rfl
    c ra rb res

/-- `ABS(a)` on INT64 (`ABS`, INT64 → INT64).

**`ABS` の呼び出しの結果は、引数が値 `v` なら `strict1 absD [v]`（NULL なら NULL、整数なら絶対値。
INT64 の最小値なら桁あふれのエラー）、引数がエラーならそのエラーである。**

変数:
* `c` — 実行時の文脈
* `ra` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem core_abs (c : Ctx) (ra res : Res) :
    Registry.core.Apply c ⟨"ABS", false⟩ ⟨[.int64], .int64⟩ [ra] res ↔
      (∃ v, ra = .ok v ∧ res = strict1 absD [v]) ∨ (∃ e, ra = .error e ∧ res = .error e) :=
  Registry.apply_fn1 (s := absInt) (sem := fun _ => .fn (strict1 absD)) rfl rfl rfl rfl c ra res

/-- `SAFE.ABS(a)`: the overflow of `ABS` itself becomes NULL; an error of the argument is
not caught.

**`SAFE.ABS` の呼び出しの結果は、引数が値 `v` なら、`ABS` の結果の桁あふれを NULL に替えたもの、
引数がエラーならそのエラーである（引数のエラーは捕まえない）。**

変数:
* `c` — 実行時の文脈
* `ra` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem core_safe_abs (c : Ctx) (ra res : Res) :
    Registry.core.Apply c ⟨"ABS", true⟩ ⟨[.int64], .int64⟩ [ra] res ↔
      (∃ v, ra = .ok v ∧ res = SafeSpec.apply ⟨[.overflow]⟩ (strict1 absD [v])) ∨
      (∃ e, ra = .error e ∧ res = .error e) := by
  rw [Registry.apply_entry (s := absInt) rfl]
  show eagerLift (SafeRel _ _) [ra] res ↔ _
  rw [eagerLift_one]
  constructor
  · rintro (⟨v, hv, r₀, hr₀, hres⟩ | h)
    · cases (show r₀ = strict1 absD [v] from hr₀)
      exact Or.inl ⟨v, hv, hres⟩
    · exact Or.inr h
  · rintro (⟨v, hv, hres⟩ | h)
    · exact Or.inl ⟨v, hv, _, rfl, hres⟩
    · exact Or.inr h

/-- `a IS NULL` (`$is_null`, T → BOOL for every type T): TRUE for NULL, FALSE for every
other value; an error of the argument is an error of the call.

**`IS NULL` の呼び出しの結果は、引数が値 `v` なら「`v` が NULL かどうか」の真偽（NULL には
ならない）、引数がエラーならそのエラーである。引数の型は問わない。**

変数:
* `c` — 実行時の文脈
* `t` — 引数の型
* `ra` — 引数の結果
* `res` — 呼び出しの結果 -/
theorem core_is_null (c : Ctx) (t : SqlType) (ra res : Res) :
    Registry.core.Apply c ⟨"$is_null", false⟩ ⟨[t], .bool⟩ [ra] res ↔
      (∃ v : Value, ra = .ok v ∧ res = .ok (Value.bool v.isNone)) ∨
      (∃ e, ra = .error e ∧ res = .error e) :=
  Registry.apply_fn1 (s := isNullAny) (sem := fun _ => .fn isNullFn)
    (by cases t <;> rfl) rfl rfl rfl c ra res

/-- `a AND b` (`$and`, a form): the permitted results are those of `Conn.Out .and`.

**`AND` の呼び出しに許される結果は、オペランドの結果 `ra`、`rb` に対して `Conn.Out .and` が許す
結果である（評価の順序は仮定しない）。**

変数:
* `c` — 実行時の文脈
* `ra`、`rb` — オペランドの結果
* `res` — 呼び出しの結果 -/
theorem core_and (c : Ctx) (ra rb res : Res) :
    Registry.core.Apply c ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [ra, rb] res ↔
      Conn.Out .and ra rb res :=
  Registry.apply_form (s := connSig' .and) (rule := connRule .and) (fv := connValues .and)
    rfl rfl rfl c _ res

/-- `a OR b` (`$or`, a form): the permitted results are those of `Conn.Out .or`.

**`OR` の呼び出しに許される結果は、オペランドの結果 `ra`、`rb` に対して `Conn.Out .or` が許す
結果である（評価の順序は仮定しない）。**

変数:
* `c` — 実行時の文脈
* `ra`、`rb` — オペランドの結果
* `res` — 呼び出しの結果 -/
theorem core_or (c : Ctx) (ra rb res : Res) :
    Registry.core.Apply c ⟨"$or", false⟩ ⟨[.bool, .bool], .bool⟩ [ra, rb] res ↔
      Conn.Out .or ra rb res :=
  Registry.apply_form (s := connSig' .or) (rule := connRule .or) (fv := connValues .or)
    rfl rfl rfl c _ res

/-! ### Values of the core functions on concrete kinds of arguments -/

theorem lessD_int (x y : Int) : lessD (.int x) (.int y) = .ok (Value.bool (decide (x < y))) := rfl

theorem equalD_int (x y : Int) : equalD (.int x) (.int y) = .ok (Value.bool (decide (x = y))) :=
  rfl

theorem equalD_bool (a b : Bool) : equalD (.bool a) (.bool b) = .ok (Value.bool (a == b)) := rfl

theorem notD_bool (b : Bool) : notD (.bool b) = .ok (Value.bool !b) := rfl

theorem addD_int (x y : Int) :
    addD (.int x) (.int y) = if InInt64 (x + y) then .ok (Value.int (x + y)) else .error .overflow :=
  rfl

theorem absD_int (x : Int) :
    absD (.int x) =
      if InInt64 (Int.natAbs x) then .ok (Value.int (Int.natAbs x)) else .error .overflow :=
  rfl

/-- `x < y` on two INT64 values that are not NULL.

**NULL でない整数 `x`、`y` に対する `<` の結果は、ただ 1 つ、`x < y` の真偽である。**

変数:
* `c` — 実行時の文脈
* `x`、`y` — 整数
* `res` — 呼び出しの結果 -/
theorem core_less_int_val (c : Ctx) (x y : Int) (res : Res) :
    Registry.core.Apply c ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩
        [.ok (Value.int x), .ok (Value.int y)] res ↔
      res = .ok (Value.bool (decide (x < y))) := by
  rw [core_less_int]
  constructor
  · rintro (⟨a, b, ha, hb, h⟩ | ⟨e, he | he, _⟩)
    · cases ha; cases hb; exact h
    · cases he
    · cases he
  · exact fun h => Or.inl ⟨_, _, rfl, rfl, h⟩

/-- `x = y` on two INT64 values that are not NULL.

**NULL でない整数 `x`、`y` に対する `=` の結果は、ただ 1 つ、`x = y` の真偽である。**

変数:
* `c` — 実行時の文脈
* `x`、`y` — 整数
* `res` — 呼び出しの結果 -/
theorem core_equal_int_val (c : Ctx) (x y : Int) (res : Res) :
    Registry.core.Apply c ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩
        [.ok (Value.int x), .ok (Value.int y)] res ↔
      res = .ok (Value.bool (decide (x = y))) := by
  rw [core_equal_int]
  constructor
  · rintro (⟨a, b, ha, hb, h⟩ | ⟨e, he | he, _⟩)
    · cases ha; cases hb; exact h
    · cases he
    · cases he
  · exact fun h => Or.inl ⟨_, _, rfl, rfl, h⟩

/-- `x + y` on two INT64 values that are not NULL: the sum, or the overflow error.

**NULL でない整数 `x`、`y` に対する `+` の結果は、ただ 1 つ、和が INT64 の範囲に入るならその和、
入らないなら桁あふれのエラーである。**

変数:
* `c` — 実行時の文脈
* `x`、`y` — 整数
* `res` — 呼び出しの結果 -/
theorem core_add_val (c : Ctx) (x y : Int) (res : Res) :
    Registry.core.Apply c ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩
        [.ok (Value.int x), .ok (Value.int y)] res ↔
      res = if InInt64 (x + y) then .ok (Value.int (x + y)) else .error .overflow := by
  rw [core_add]
  constructor
  · rintro (⟨a, b, ha, hb, h⟩ | ⟨e, he | he, _⟩)
    · cases ha; cases hb; exact h
    · cases he
    · cases he
  · exact fun h => Or.inl ⟨_, _, rfl, rfl, h⟩

/-- `ABS(x)` on an INT64 value that is not NULL: the absolute value, or the overflow error.

**NULL でない整数 `x` に対する `ABS` の結果は、ただ 1 つ、絶対値が INT64 の範囲に入るならその
絶対値、入らないなら桁あふれのエラーである。**

変数:
* `c` — 実行時の文脈
* `x` — 整数
* `res` — 呼び出しの結果 -/
theorem core_abs_val (c : Ctx) (x : Int) (res : Res) :
    Registry.core.Apply c ⟨"ABS", false⟩ ⟨[.int64], .int64⟩ [.ok (Value.int x)] res ↔
      res = if InInt64 (Int.natAbs x) then .ok (Value.int (Int.natAbs x)) else .error .overflow := by
  rw [core_abs]
  constructor
  · rintro (⟨v, hv, h⟩ | ⟨e, he, _⟩)
    · cases hv; exact h
    · cases he
  · exact fun h => Or.inl ⟨_, rfl, h⟩

/-- `SAFE.ABS(x)` on an INT64 value that is not NULL: the absolute value, or NULL where
`ABS` overflows.

**NULL でない整数 `x` に対する `SAFE.ABS` の結果は、ただ 1 つ、絶対値が INT64 の範囲に入るなら
その絶対値、入らないなら NULL である。**

変数:
* `c` — 実行時の文脈
* `x` — 整数
* `res` — 呼び出しの結果 -/
theorem core_safe_abs_val (c : Ctx) (x : Int) (res : Res) :
    Registry.core.Apply c ⟨"ABS", true⟩ ⟨[.int64], .int64⟩ [.ok (Value.int x)] res ↔
      res = if InInt64 (Int.natAbs x) then .ok (Value.int (Int.natAbs x)) else .ok none := by
  rw [core_safe_abs]
  have hval : SafeSpec.apply ⟨[.overflow]⟩ (strict1 absD [Value.int x]) =
      if InInt64 (Int.natAbs x) then .ok (Value.int (Int.natAbs x)) else .ok none := by
    show SafeSpec.apply ⟨[.overflow]⟩ (absD (.int x)) = _
    rw [absD_int]
    split <;> simp [SafeSpec.apply]
  constructor
  · rintro (⟨v, hv, h⟩ | ⟨e, he, _⟩)
    · cases hv; rw [h, hval]
    · cases he
  · exact fun h => Or.inl ⟨_, rfl, h.trans hval.symm⟩

/-! ### From the value of a call back to its argument

The lemmas above give the result of a call from its arguments. A proof that starts from
"the filter is TRUE on this row" needs the other direction: what the argument was. -/

/-- `NOT v` is TRUE only for `v` = FALSE.

**`NOT` の値が TRUE であるなら、引数の値は FALSE である（NULL でも、BOOL 以外でもない）。**

変数:
* `v` — 引数の値 -/
theorem strict1_notD_true {v : Value} (h : strict1 notD [v] = .ok (Value.bool true)) :
    v = Value.bool false := by
  cases v with
  | none => simp [strict1_null, Value.bool] at h
  | some d =>
    cases d with
    | bool b => cases b <;> simp_all [strict1_some, notD, Value.bool]
    | int i => simp [strict1_some, notD] at h

/-- `NOT v` is FALSE only for `v` = TRUE.

**`NOT` の値が FALSE であるなら、引数の値は TRUE である。**

変数:
* `v` — 引数の値 -/
theorem strict1_notD_false {v : Value} (h : strict1 notD [v] = .ok (Value.bool false)) :
    v = Value.bool true := by
  cases v with
  | none => simp [strict1_null, Value.bool] at h
  | some d =>
    cases d with
    | bool b => cases b <;> simp_all [strict1_some, notD, Value.bool]
    | int i => simp [strict1_some, notD] at h

/-- `x < y` with an INT64 value `x` on the left is TRUE only for an INT64 value `y` greater
than `x`.

**左の引数が整数 `x` である `<` の値が TRUE であるなら、右の引数は NULL でない整数で、`x` より大きい。**

変数:
* `x` — 左の引数（整数）
* `y` — 右の引数の値

例: フィルタ `0 < amount` が TRUE である行では、`amount` の値は正の整数である。 -/
theorem strict2_lessD_int_true {x : Int} {y : Value}
    (h : strict2 lessD [Value.int x, y] = .ok (Value.bool true)) :
    ∃ a : Int, y = Value.int a ∧ x < a := by
  cases y with
  | none => simp [Value.int, strict2_null_right, Value.bool] at h
  | some d =>
    cases d with
    | bool b => simp [Value.int, strict2_some, lessD] at h
    | int i =>
      refine ⟨i, rfl, ?_⟩
      simpa [Value.int, strict2_some, lessD, Value.bool] using h

/-- `x < y` with an INT64 value `y` on the right is TRUE only for an INT64 value `x` less
than `y`.

**右の引数が整数 `y` である `<` の値が TRUE であるなら、左の引数は NULL でない整数で、`y` より小さい。**

変数:
* `x` — 左の引数の値
* `y` — 右の引数（整数） -/
theorem strict2_lessD_true_int {x : Value} {y : Int}
    (h : strict2 lessD [x, Value.int y] = .ok (Value.bool true)) :
    ∃ a : Int, x = Value.int a ∧ a < y := by
  cases x with
  | none => simp [Value.int, strict2_null_left, Value.bool] at h
  | some d =>
    cases d with
    | bool b => simp [Value.int, strict2_some, lessD] at h
    | int i =>
      refine ⟨i, rfl, ?_⟩
      simpa [Value.int, strict2_some, lessD, Value.bool] using h

/-- `x = y` with an INT64 value `x` on the left is TRUE only for `y` = `x`.

**左の引数が整数 `x` である `=` の値が TRUE であるなら、右の引数は同じ整数 `x` である（NULL ではない）。**

変数:
* `x` — 左の引数（整数）
* `y` — 右の引数の値 -/
theorem strict2_equalD_int_true {x : Int} {y : Value}
    (h : strict2 equalD [Value.int x, y] = .ok (Value.bool true)) :
    y = Value.int x := by
  cases y with
  | none => simp [Value.int, strict2_null_right, Value.bool] at h
  | some d =>
    cases d with
    | bool b => simp [Value.int, strict2_some, equalD] at h
    | int i =>
      have : x = i := by simpa [Value.int, strict2_some, equalD, Value.bool] using h
      rw [this]; rfl

/-! ## AND and OR -/

/-- **AND is TRUE only if both operands are TRUE.**

**`AND` の結果が TRUE として読める値なら、両方のオペランドの結果は TRUE である。WHERE が行を残す
のは、このときだけである。**

変数:
* `ra`、`rb` — オペランドの結果
* `v` — `AND` の結果の値 -/
theorem Conn.and_true {ra rb : Res} {v : Value} (h : Conn.Out .and ra rb (.ok v))
    (hv : v.asBool = .ok (some true)) :
    ra = .ok (Value.bool true) ∧ rb = .ok (Value.bool true) := by
  rcases h with ⟨e, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨x, y, rfl, rfl, h⟩
  · cases h
  · cases h; simp [Value.asBool, Value.bool, Conn.absorbing] at hv
  · cases h; simp [Value.asBool] at hv
  · rcases x with _ | ⟨_ | _⟩ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ <;>
      simp_all [Conn.strict, Value.asBool, Value.ofBool, Conn.op, and3, Value.bool, bind,
        Except.bind, pure, Except.pure]

/-- **TRUE AND TRUE is TRUE, and nothing else.**

**両方のオペランドの結果が TRUE なら、`AND` に許される結果は TRUE だけである。**

変数:
* `res` — `AND` の結果 -/
theorem Conn.and_true_true (res : Res) :
    Conn.Out .and (.ok (Value.bool true)) (.ok (Value.bool true)) res ↔
      res = .ok (Value.bool true) := by
  constructor
  · rintro (⟨e, h | h, _⟩ | ⟨h | h, _⟩ | ⟨⟨e, ⟨h, _⟩ | ⟨h, _⟩⟩, _⟩ | ⟨x, y, hx, hy, h⟩)
    · cases h
    · cases h
    · simp [Value.bool, Conn.absorbing] at h
    · simp [Value.bool, Conn.absorbing] at h
    · cases h
    · cases h
    · cases hx; cases hy; exact h
  · rintro rfl
    exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, rfl⟩))

/-- **OR is TRUE only if an operand is TRUE.** (The other operand may be anything, also an
error: a TRUE operand may decide alone.)

**`OR` の結果が TRUE として読める値なら、どちらかのオペランドの結果は TRUE である（もう一方は
何であってもよい。エラーでもよい）。**

変数:
* `ra`、`rb` — オペランドの結果
* `v` — `OR` の結果の値 -/
theorem Conn.or_true {ra rb : Res} {v : Value} (h : Conn.Out .or ra rb (.ok v))
    (hv : v.asBool = .ok (some true)) :
    ra = .ok (Value.bool true) ∨ rb = .ok (Value.bool true) := by
  rcases h with ⟨e, _, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨x, y, rfl, rfl, h⟩
  · cases h
  · exact h
  · cases h; simp [Value.asBool] at hv
  · rcases x with _ | ⟨_ | _⟩ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ <;>
      simp_all [Conn.strict, Value.asBool, Value.ofBool, Conn.op, or3, Value.bool, bind,
        Except.bind, pure, Except.pure]

/-- A deciding operand may decide alone: FALSE for AND, TRUE for OR.

**結果を単独で決める値（AND では FALSE、OR では TRUE）のオペランドがあれば、もう一方が何であっても、
その値は許される結果である。**

変数:
* `c` — AND か OR か
* `ra`、`rb` — オペランドの結果 -/
theorem Conn.out_absorbing (c : Conn) {ra rb : Res}
    (h : ra = .ok (Value.bool c.absorbing) ∨ rb = .ok (Value.bool c.absorbing)) :
    c.Out ra rb (.ok (Value.bool c.absorbing)) :=
  Or.inr (Or.inl ⟨h, rfl⟩)

/-- **Two BOOL values are combined by the truth table, and nothing else is permitted.**

**両方のオペランドが BOOL として読める値（TRUE、FALSE、NULL）なら、許される結果は、ただ 1 つ、
3 値論理で組み合わせた値である。**

変数:
* `c` — AND か OR か
* `p`、`q` — オペランドの 3 値の真偽
* `res` — 結果 -/
theorem Conn.out_values (c : Conn) (p q : Option Bool) (res : Res) :
    c.Out (.ok (Value.ofBool p)) (.ok (Value.ofBool q)) res ↔
      res = .ok (Value.ofBool (c.op p q)) := by
  have hs : c.strict (Value.ofBool p) (Value.ofBool q) = .ok (Value.ofBool (c.op p q)) := by
    simp [Conn.strict, Value.asBool_ofBool, bind, Except.bind, pure, Except.pure]
  constructor
  · rintro (⟨e, h | h, _⟩ | ⟨habs, hres⟩ | ⟨⟨e, ⟨h, _⟩ | ⟨_, h⟩⟩, _⟩ | ⟨x, y, hx, hy, hres⟩)
    · cases h
    · cases h
    · rw [hres, ← hs]
      refine (Conn.strict_absorb c _ _ p q (Value.asBool_ofBool p) (Value.asBool_ofBool q) ?_).symm
      exact habs.imp Except.ok.inj Except.ok.inj
    · cases h
    · cases h
    · cases hx; cases hy
      rw [hres, hs]
  · rintro rfl
    exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, hs.symm⟩))

/-- **A value next to a failing operand**: the error; or the value itself when it decides
alone; or NULL when the value is NULL.

**左のオペランドが値 `x`、右のオペランドがエラー `e` のとき、許される結果は次のものだけである。
エラー `e`。`x` が結果を単独で決める値（AND の FALSE、OR の TRUE）なら、その値。`x` が NULL なら
NULL。したがって `TRUE AND <エラー>` と `FALSE OR <エラー>` の結果はエラーだけである。**

変数:
* `c` — AND か OR か
* `x` — 左のオペランドの値
* `e` — 右のオペランドのエラー
* `res` — 結果 -/
theorem Conn.out_ok_error (c : Conn) (x : Value) (e : SqlError) (res : Res) :
    c.Out (.ok x) (.error e) res ↔
      res = .error e ∨ (x = Value.bool c.absorbing ∧ res = .ok x) ∨ (x = none ∧ res = .ok none) := by
  constructor
  · rintro (⟨e', h | h, rfl⟩ | ⟨h | h, rfl⟩ | ⟨⟨e', ⟨h, _⟩ | ⟨h, _⟩⟩, rfl⟩ | ⟨_, _, _, h, _⟩)
    · cases h
    · cases h; exact Or.inl rfl
    · cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h
    · cases h
    · cases h; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · cases h
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨e, Or.inr rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨e, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩))

/-- **A failing operand next to a value**: as `Conn.out_ok_error`, with the operands
exchanged.

**左のオペランドがエラー `e`、右のオペランドが値 `y` のとき、許される結果は次のものだけである。
エラー `e`。`y` が結果を単独で決める値なら、その値。`y` が NULL なら NULL。**

変数:
* `c` — AND か OR か
* `e` — 左のオペランドのエラー
* `y` — 右のオペランドの値
* `res` — 結果 -/
theorem Conn.out_error_ok (c : Conn) (e : SqlError) (y : Value) (res : Res) :
    c.Out (.error e) (.ok y) res ↔
      res = .error e ∨ (y = Value.bool c.absorbing ∧ res = .ok y) ∨ (y = none ∧ res = .ok none) := by
  constructor
  · rintro (⟨e', h | h, rfl⟩ | ⟨h | h, rfl⟩ | ⟨⟨e', ⟨_, h⟩ | ⟨h, _⟩⟩, rfl⟩ | ⟨_, _, h, _, _⟩)
    · cases h; exact Or.inl rfl
    · cases h
    · cases h
    · cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · cases h
    · cases h
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨e, Or.inl rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨e, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩))

/-- **Two failing operands**: one of the two errors.

**両方のオペランドがエラーのとき、許される結果は、どちらかのエラーだけである。**

変数:
* `c` — AND か OR か
* `e₁`、`e₂` — オペランドのエラー
* `res` — 結果 -/
theorem Conn.out_error_error (c : Conn) (e₁ e₂ : SqlError) (res : Res) :
    c.Out (.error e₁) (.error e₂) res ↔ res = .error e₁ ∨ res = .error e₂ := by
  constructor
  · rintro (⟨e', h | h, rfl⟩ | ⟨h | h, _⟩ | ⟨⟨e', ⟨_, h⟩ | ⟨h, _⟩⟩, _⟩ | ⟨_, _, h, _, _⟩)
    · cases h; exact Or.inl rfl
    · cases h; exact Or.inr rfl
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
  · rintro (rfl | rfl)
    · exact Or.inl ⟨e₁, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨e₂, Or.inr rfl, rfl⟩

/-! ## Normal execution: expressions and queries that cannot fail

The goal of normal execution (`Flowtract.Verify.runGoal`) asks that a run has a successful
outcome and no other. For one query: the source table exists, and on every row neither the
filter nor the SELECT list can fail (`srcSem_total`, `Query.row_total`). That an expression
cannot fail is built along its shape (`Expr.Safe`): column references of rows that conform
to a schema, literals, `NOT`, `AND`, `OR`, `=`, `<` and `IS NULL`. There is no such lemma
for `+` and `ABS`: they fail on overflow, so a proof needs a premise about the values. -/

/-- **The expression cannot fail on the row, and its value has type `t`**: it has a value,
and every permitted result is a value of type `t` (never an error).

意味: 行 `r` の上で、式 `e` がエラーになりえず、結果が型 `t` の値であること。値になる結果が少なくとも
1 つあり、許される結果はどれも型 `t` の値（NULL を含む）で、エラーは許されない。正常実行の証明で、
WHERE の条件と SELECT の式がエラーにならないことを、式の形に沿って組み立てるのに使う。`+` と `ABS` は
桁あふれでエラーになりうるので、この性質を前提なしに与える補題は無い。

例: 行の 4 列目が BOOL の値のとき、式 `NOT is_cancelled`（4 列目の参照の否定）は、BOOL についてこの
性質を持つ。 -/
def Expr.Safe (env : Env) (r : Row) (e : Expr) (t : SqlType) : Prop :=
  (∃ v : Value, e.Sem env r (.ok v)) ∧
    ∀ res, e.Sem env r res → ∃ v : Value, res = .ok v ∧ v.HasType t

/-- A reference to a column that the row has, with a value of type `t`, cannot fail.

**行に在る列の参照は、エラーになりえず、結果はその列の値である。**

変数:
* `env` — 実行環境
* `r` — 行
* `i` — 列の位置
* `v` — 行のその位置の値
* `t` — その値の型 -/
theorem Expr.safe_col {env : Env} {r : Row} {i : Nat} {v : Value} {t : SqlType}
    (h : r[i]? = some v) (hv : v.HasType t) : (Expr.col i).Safe env r t := by
  refine ⟨⟨v, (Expr.sem_col env r i _).2 (colResult_of_get h).symm⟩, fun res hres => ?_⟩
  exact ⟨v, ((Expr.sem_col env r i res).1 hres).trans (colResult_of_get h), hv⟩

/-- A reference to a column of the schema the row conforms to cannot fail, and its value
has the type of the column.

**行がスキーマに合っているなら、スキーマに在る列の参照は、エラーになりえず、結果はその列の型の値で
ある。** 入力テーブルの行については、証明目標の前提（`inputsConform`）がスキーマに合うことを与える。

変数:
* `env` — 実行環境
* `r` — 行
* `s` — 行が合っているスキーマ
* `i` — 列の位置
* `t` — スキーマのその位置の型 -/
theorem Expr.safe_col_of_schema {env : Env} {r : Row} {s : Schema} {i : Nat} {t : SqlType}
    (hs : Row.HasSchema r s) (hi : s[i]? = some t) : (Expr.col i).Safe env r t := by
  obtain ⟨v, hv, ht⟩ := hs i t hi
  exact Expr.safe_col hv ht

/-- A literal cannot fail.

**定数は、エラーになりえず、結果はその値である。**

変数:
* `env` — 実行環境
* `r` — 行
* `t` — 定数に書かれた型
* `v` — 定数の値
* `t'` — その値が持つ型 -/
theorem Expr.safe_lit {env : Env} {r : Row} {t t' : SqlType} {v : Value} (hv : v.HasType t') :
    (Expr.lit t v).Safe env r t' :=
  ⟨⟨v, (Expr.sem_lit env r t v _).2 rfl⟩, fun res hres => ⟨v, (Expr.sem_lit env r t v res).1 hres, hv⟩⟩

/-- A value of type INT64 is NULL or an integer. -/
theorem Value.int64_cases {v : Value} (h : v.HasType .int64) : v = none ∨ ∃ i, v = Value.int i := by
  rcases v with _ | ⟨b | i⟩
  · exact Or.inl rfl
  · exact (h _ rfl).elim
  · exact Or.inr ⟨i, rfl⟩

/-- A value of type BOOL is NULL, TRUE or FALSE. -/
theorem Value.bool_cases {v : Value} (h : v.HasType .bool) : v = none ∨ ∃ b, v = Value.bool b := by
  rcases v with _ | ⟨b | i⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨b, rfl⟩
  · exact (h _ rfl).elim

/-- TRUE and FALSE are values of type BOOL. -/
theorem Value.bool_hasType (b : Bool) : (Value.bool b).HasType .bool := Value.ofBool_hasType (some b)

/-- **A value that is not NULL, of a row that conforms to a schema**: the row has the column,
and its value is an integer.

**行がスキーマに合っていて、INT64 の列の値が NULL でないなら、その値は整数である。** 値が NULL でないことは、
入力テーブルの行なら、REQUIRED と宣言された列について証明目標の前提（`Flowtract.Verify.InputRow`）が与える
（そのまま使える形が `Flowtract.Verify.InputRow.int`）。WHERE の条件や、明示された前提から得てもよい。

変数:
* `r` — 行
* `s` — 行が合っているスキーマ
* `p` — 列の位置
* `i` — その値 -/
theorem Row.int_of_not_null {r : Row} {s : Schema} {p : Nat} (h : Row.HasSchema r s)
    (hs : s[p]? = some .int64) (hn : r[p]? ≠ some none) : ∃ i, r[p]? = some (Value.int i) := by
  obtain ⟨v, hv, ht⟩ := h p .int64 hs
  rcases Value.int64_cases ht with rfl | ⟨i, rfl⟩
  · exact (hn hv).elim
  · exact ⟨i, hv⟩

/-- **A BOOL value that is not NULL, of a row that conforms to a schema**, is TRUE or FALSE.

**行がスキーマに合っていて、BOOL の列の値が NULL でないなら、その値は TRUE か FALSE である。**

変数:
* `r` — 行
* `s` — 行が合っているスキーマ
* `p` — 列の位置
* `b` — その値 -/
theorem Row.bool_of_not_null {r : Row} {s : Schema} {p : Nat} (h : Row.HasSchema r s)
    (hs : s[p]? = some .bool) (hn : r[p]? ≠ some none) : ∃ b, r[p]? = some (Value.bool b) := by
  obtain ⟨v, hv, ht⟩ := h p .bool hs
  rcases Value.bool_cases ht with rfl | ⟨b, rfl⟩
  · exact (hn hv).elim
  · exact ⟨b, hv⟩

/-- A call of a function with one argument cannot fail when its argument cannot fail and
the function has a value of type `t` on every value of the type of the argument.

**引数 1 つの関数呼び出しは、引数がエラーになりえず、関数が引数の型のどの値に対しても型 `t` の値を
返すなら、エラーになりえない。** 個々の関数（`NOT`、`IS NULL`）の補題はこれから得ている。

変数:
* `env` — 実行環境
* `r` — 行
* `f`、`sig` — 関数と解決済みのシグネチャ
* `a` — 引数の式
* `ta`、`t` — 引数の型と結果の型
* `g` — 引数の値から呼び出しの結果を決める関数 -/
theorem Expr.safe_call1 {env : Env} {r : Row} {f : FnRef} {sig : Signature} {a : Expr}
    {ta t : SqlType} {g : Value → Res}
    (happ : ∀ ra res, env.reg.Apply env.ctx f sig [ra] res ↔
      (∃ v, ra = .ok v ∧ res = g v) ∨ (∃ e, ra = .error e ∧ res = .error e))
    (hg : ∀ v : Value, v.HasType ta → ∃ w : Value, g v = .ok w ∧ w.HasType t)
    (ha : a.Safe env r ta) : (Expr.call f sig [a]).Safe env r t := by
  obtain ⟨⟨v, hv⟩, hall⟩ := ha
  constructor
  · obtain ⟨_, hw, hvt⟩ := hall _ hv
    obtain ⟨w, hgw, _⟩ := hg v (by cases hw; exact hvt)
    exact ⟨w, (Expr.sem_call1 env r f sig a _).2 ⟨_, hv, (happ _ _).2 (Or.inl ⟨v, rfl, hgw.symm⟩)⟩⟩
  · intro res hres
    obtain ⟨ra, hra, hap⟩ := (Expr.sem_call1 env r f sig a res).1 hres
    obtain ⟨x, rfl, hx⟩ := hall ra hra
    rcases (happ _ _).1 hap with ⟨y, hy, rfl⟩ | ⟨e, he, _⟩
    · cases hy
      obtain ⟨w, hgw, hw⟩ := hg x hx
      exact ⟨w, hgw, hw⟩
    · cases he

/-- A call of a function with two arguments cannot fail when its arguments cannot fail and
the function has a value of type `t` on all values of the types of the arguments.

**引数 2 つの関数呼び出しは、どちらの引数もエラーになりえず、関数が引数の型のどの値の組に対しても
型 `t` の値を返すなら、エラーになりえない。** 個々の関数（`<`、`=`）の補題はこれから得ている。

変数:
* `env` — 実行環境
* `r` — 行
* `f`、`sig` — 関数と解決済みのシグネチャ
* `a`、`b` — 引数の式
* `ta`、`tb`、`t` — 引数の型と結果の型
* `g` — 引数の値から呼び出しの結果を決める関数 -/
theorem Expr.safe_call2 {env : Env} {r : Row} {f : FnRef} {sig : Signature} {a b : Expr}
    {ta tb t : SqlType} {g : Value → Value → Res}
    (happ : ∀ ra rb res, env.reg.Apply env.ctx f sig [ra, rb] res ↔
      (∃ x y, ra = .ok x ∧ rb = .ok y ∧ res = g x y) ∨
      (∃ e, (ra = .error e ∨ rb = .error e) ∧ res = .error e))
    (hg : ∀ x y : Value, x.HasType ta → y.HasType tb → ∃ w : Value, g x y = .ok w ∧ w.HasType t)
    (ha : a.Safe env r ta) (hb : b.Safe env r tb) : (Expr.call f sig [a, b]).Safe env r t := by
  obtain ⟨⟨va, hva⟩, halla⟩ := ha
  obtain ⟨⟨vb, hvb⟩, hallb⟩ := hb
  constructor
  · obtain ⟨_, hwa, hta⟩ := halla _ hva
    obtain ⟨_, hwb, htb⟩ := hallb _ hvb
    cases hwa; cases hwb
    obtain ⟨w, hgw, _⟩ := hg va vb hta htb
    exact ⟨w, (Expr.sem_call2 env r f sig a b _).2
      ⟨_, _, hva, hvb, (happ _ _ _).2 (Or.inl ⟨va, vb, rfl, rfl, hgw.symm⟩)⟩⟩
  · intro res hres
    obtain ⟨ra, rb, hra, hrb, hap⟩ := (Expr.sem_call2 env r f sig a b res).1 hres
    obtain ⟨x, rfl, hx⟩ := halla ra hra
    obtain ⟨y, rfl, hy⟩ := hallb rb hrb
    rcases (happ _ _ _).1 hap with ⟨x', y', hx', hy', rfl⟩ | ⟨e, he | he, _⟩
    · cases hx'; cases hy'
      exact hg x y hx hy
    · cases he
    · cases he

/-- `NOT a` cannot fail when `a` cannot fail.

**`NOT` は、オペランドがエラーにならない BOOL の式なら、エラーになりえない。**

変数:
* `c` — 実行時の文脈
* `r` — 行
* `a` — オペランドの式 -/
theorem Expr.safe_not {c : Ctx} {r : Row} {a : Expr} (ha : a.Safe ⟨Registry.core, c⟩ r .bool) :
    (Expr.call ⟨"$not", false⟩ ⟨[.bool], .bool⟩ [a]).Safe ⟨Registry.core, c⟩ r .bool :=
  Expr.safe_call1 (g := fun v => strict1 notD [v]) (core_not c) (fun v hv => by
    rcases Value.bool_cases hv with rfl | ⟨b, rfl⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨_, rfl, Value.bool_hasType _⟩) ha

/-- `a IS NULL` cannot fail when `a` cannot fail.

**`IS NULL` は、オペランドがエラーにならない式なら、エラーになりえない。**

変数:
* `c` — 実行時の文脈
* `r` — 行
* `a` — オペランドの式
* `t` — オペランドの型 -/
theorem Expr.safe_is_null {c : Ctx} {r : Row} {a : Expr} {t : SqlType}
    (ha : a.Safe ⟨Registry.core, c⟩ r t) :
    (Expr.call ⟨"$is_null", false⟩ ⟨[t], .bool⟩ [a]).Safe ⟨Registry.core, c⟩ r .bool :=
  Expr.safe_call1 (g := fun v => .ok (Value.bool v.isNone)) (core_is_null c t)
    (fun _ _ => ⟨_, rfl, Value.bool_hasType _⟩) ha

/-- `a + b` on INT64 cannot fail when `a` and `b` cannot fail and the sum of the values they can have
stays in the range of INT64. The bound usually comes from a stated assumption about the input
(`0 ≤ x ≤ 100000`), and what is left is arithmetic: `by simp only [InInt64, int64Min, int64Max]; omega`.

**INT64 どうしの `+` は、両方のオペランドがエラーにならない INT64 の式で、取りうる値の和が INT64 の範囲に
収まるなら、エラーになりえない。** 範囲は、ふつう入力についての前提（たとえば 0 以上 100,000 以下）から
得る。どちらかが NULL なら結果は NULL で、範囲の条件は要らない。

変数:
* `c` — 実行時の文脈
* `r` — 行
* `a`、`b` — オペランドの式
* `i`、`j` — それぞれの式がその行で取りうる整数の値 -/
theorem Expr.safe_add {c : Ctx} {r : Row} {a b : Expr}
    (ha : a.Safe ⟨Registry.core, c⟩ r .int64) (hb : b.Safe ⟨Registry.core, c⟩ r .int64)
    (h : ∀ i j : Int, a.Sem ⟨Registry.core, c⟩ r (.ok (Value.int i)) →
      b.Sem ⟨Registry.core, c⟩ r (.ok (Value.int j)) → InInt64 (i + j)) :
    (Expr.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [a, b]).Safe ⟨Registry.core, c⟩ r .int64 := by
  have val : ∀ x y : Value, x.HasType .int64 → y.HasType .int64 →
      a.Sem ⟨Registry.core, c⟩ r (.ok x) → b.Sem ⟨Registry.core, c⟩ r (.ok y) →
      ∃ w : Value, strict2 addD [x, y] = .ok w ∧ w.HasType .int64 := by
    intro x y hx hy hsx hsy
    rcases Value.int64_cases hx with rfl | ⟨i, rfl⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · rcases Value.int64_cases hy with rfl | ⟨j, rfl⟩
      · exact ⟨none, rfl, Value.null_hasType _⟩
      · have hin := h i j hsx hsy
        refine ⟨Value.int (i + j), ?_, ?_⟩
        · show addD (.int i) (.int j) = _
          rw [addD_int, ite_eq_left hin]
        · simpa [Value.int, Value.HasType, Datum.HasType] using hin
  obtain ⟨⟨x, hsx⟩, halla⟩ := ha
  obtain ⟨⟨y, hsy⟩, hallb⟩ := hb
  constructor
  · obtain ⟨_, hx', hx⟩ := halla _ hsx
    obtain ⟨_, hy', hy⟩ := hallb _ hsy
    cases hx'; cases hy'
    obtain ⟨w, hw, _⟩ := val x y hx hy hsx hsy
    exact ⟨w, (Expr.sem_call2 _ _ _ _ _ _ _).2
      ⟨_, _, hsx, hsy, (core_add c _ _ _).2 (Or.inl ⟨x, y, rfl, rfl, hw.symm⟩)⟩⟩
  · intro res hres
    obtain ⟨ra, rb, hra, hrb, hap⟩ := (Expr.sem_call2 _ _ _ _ _ _ _).1 hres
    obtain ⟨x', rfl, hx⟩ := halla _ hra
    obtain ⟨y', rfl, hy⟩ := hallb _ hrb
    rcases (core_add c _ _ _).1 hap with ⟨_, _, hx', hy', rfl⟩ | ⟨e, he | he, _⟩
    · cases hx'; cases hy'
      exact val x' y' hx hy hra hrb
    · cases he
    · cases he

/-- `a + b` of two columns cannot fail when the values the row has there are INT64 values whose
sum stays in the range of INT64 (nothing is asked when one of them is NULL).

**2 つの列の `+` は、行のその 2 つの値が INT64 の値（NULL を含む）で、どちらも NULL でないときの和が INT64 の
範囲に収まるなら、エラーになりえない。**

変数:
* `c` — 実行時の文脈
* `r` — 行
* `i`、`j` — 列の位置
* `v`、`w` — その位置の値
* `x`、`y` — 2 つの値が整数のときの、その整数 -/
theorem Expr.safe_add_cols {c : Ctx} {r : Row} {i j : Nat} {v w : Value}
    (hv : r[i]? = some v) (hw : r[j]? = some w) (tv : v.HasType .int64) (tw : w.HasType .int64)
    (h : ∀ x y : Int, v = Value.int x → w = Value.int y → InInt64 (x + y)) :
    (Expr.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩ [.col i, .col j]).Safe
      ⟨Registry.core, c⟩ r .int64 :=
  Expr.safe_add (Expr.safe_col hv tv) (Expr.safe_col hw tw) fun x y hx hy => by
    rw [Expr.sem_col, colResult_of_get hv] at hx
    rw [Expr.sem_col, colResult_of_get hw] at hy
    cases hx; cases hy
    exact h x y rfl rfl

/-- `ABS(a)` on INT64 cannot fail when `a` cannot fail and is never the smallest INT64 value.

**INT64 の `ABS` は、オペランドがエラーにならない INT64 の式で、INT64 の最小値にならないなら、エラーに
なりえない。**

変数:
* `c` — 実行時の文脈
* `r` — 行
* `a` — オペランドの式
* `i` — その式がその行で取りうる整数の値 -/
theorem Expr.safe_abs {c : Ctx} {r : Row} {a : Expr}
    (ha : a.Safe ⟨Registry.core, c⟩ r .int64)
    (h : ∀ i : Int, a.Sem ⟨Registry.core, c⟩ r (.ok (Value.int i)) → i ≠ int64Min) :
    (Expr.call ⟨"ABS", false⟩ ⟨[.int64], .int64⟩ [a]).Safe ⟨Registry.core, c⟩ r .int64 := by
  have val : ∀ x : Value, x.HasType .int64 → a.Sem ⟨Registry.core, c⟩ r (.ok x) →
      ∃ w : Value, strict1 absD [x] = .ok w ∧ w.HasType .int64 := by
    intro x hx hs
    rcases Value.int64_cases hx with rfl | ⟨i, rfl⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · have hr : InInt64 i := by simpa [Value.int, Value.HasType, Datum.HasType] using hx
      have hne := h i hs
      have hin : InInt64 i.natAbs := by
        simp only [InInt64, int64Min, int64Max] at hr hne ⊢; omega
      refine ⟨Value.int i.natAbs, ?_, ?_⟩
      · show absD (.int i) = _
        rw [absD_int, ite_eq_left hin]
      · simpa [Value.int, Value.HasType, Datum.HasType] using hin
  obtain ⟨⟨x, hsx⟩, halla⟩ := ha
  constructor
  · obtain ⟨_, hx', hx⟩ := halla _ hsx
    cases hx'
    obtain ⟨w, hw, _⟩ := val x hx hsx
    exact ⟨w, (Expr.sem_call1 _ _ _ _ _ _).2
      ⟨_, hsx, (core_abs c _ _).2 (Or.inl ⟨x, rfl, hw.symm⟩)⟩⟩
  · intro res hres
    obtain ⟨ra, hra, hap⟩ := (Expr.sem_call1 _ _ _ _ _ _).1 hres
    obtain ⟨x', rfl, hx⟩ := halla _ hra
    rcases (core_abs c _ _).1 hap with ⟨_, hx', rfl⟩ | ⟨e, he, _⟩
    · cases hx'
      exact val x' hx hra
    · cases he

/-- `a < b` on INT64 cannot fail when `a` and `b` cannot fail.

**INT64 どうしの `<` は、両方のオペランドがエラーにならない INT64 の式なら、エラーになりえない。**

変数:
* `c` — 実行時の文脈
* `r` — 行
* `a`、`b` — オペランドの式 -/
theorem Expr.safe_less_int {c : Ctx} {r : Row} {a b : Expr}
    (ha : a.Safe ⟨Registry.core, c⟩ r .int64) (hb : b.Safe ⟨Registry.core, c⟩ r .int64) :
    (Expr.call ⟨"$less", false⟩ ⟨[.int64, .int64], .bool⟩ [a, b]).Safe ⟨Registry.core, c⟩ r .bool :=
  Expr.safe_call2 (g := fun x y => strict2 lessD [x, y]) (core_less_int c) (fun x y hx hy => by
    rcases Value.int64_cases hx with rfl | ⟨i, rfl⟩ <;> rcases Value.int64_cases hy with rfl | ⟨j, rfl⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨_, rfl, Value.bool_hasType _⟩) ha hb

/-- `a < b` on BOOL cannot fail when `a` and `b` cannot fail. -/
theorem Expr.safe_less_bool {c : Ctx} {r : Row} {a b : Expr}
    (ha : a.Safe ⟨Registry.core, c⟩ r .bool) (hb : b.Safe ⟨Registry.core, c⟩ r .bool) :
    (Expr.call ⟨"$less", false⟩ ⟨[.bool, .bool], .bool⟩ [a, b]).Safe ⟨Registry.core, c⟩ r .bool :=
  Expr.safe_call2 (g := fun x y => strict2 lessD [x, y]) (core_less_bool c) (fun x y hx hy => by
    rcases Value.bool_cases hx with rfl | ⟨i, rfl⟩ <;> rcases Value.bool_cases hy with rfl | ⟨j, rfl⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨_, rfl, Value.bool_hasType _⟩) ha hb

/-- `a = b` on INT64 cannot fail when `a` and `b` cannot fail.

**INT64 どうしの `=` は、両方のオペランドがエラーにならない INT64 の式なら、エラーになりえない。**

変数:
* `c` — 実行時の文脈
* `r` — 行
* `a`、`b` — オペランドの式 -/
theorem Expr.safe_equal_int {c : Ctx} {r : Row} {a b : Expr}
    (ha : a.Safe ⟨Registry.core, c⟩ r .int64) (hb : b.Safe ⟨Registry.core, c⟩ r .int64) :
    (Expr.call ⟨"$equal", false⟩ ⟨[.int64, .int64], .bool⟩ [a, b]).Safe ⟨Registry.core, c⟩ r .bool :=
  Expr.safe_call2 (g := fun x y => strict2 equalD [x, y]) (core_equal_int c) (fun x y hx hy => by
    rcases Value.int64_cases hx with rfl | ⟨i, rfl⟩ <;> rcases Value.int64_cases hy with rfl | ⟨j, rfl⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨_, rfl, Value.bool_hasType _⟩) ha hb

/-- `a = b` on BOOL cannot fail when `a` and `b` cannot fail. -/
theorem Expr.safe_equal_bool {c : Ctx} {r : Row} {a b : Expr}
    (ha : a.Safe ⟨Registry.core, c⟩ r .bool) (hb : b.Safe ⟨Registry.core, c⟩ r .bool) :
    (Expr.call ⟨"$equal", false⟩ ⟨[.bool, .bool], .bool⟩ [a, b]).Safe ⟨Registry.core, c⟩ r .bool :=
  Expr.safe_call2 (g := fun x y => strict2 equalD [x, y]) (core_equal_bool c) (fun x y hx hy => by
    rcases Value.bool_cases hx with rfl | ⟨i, rfl⟩ <;> rcases Value.bool_cases hy with rfl | ⟨j, rfl⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨none, rfl, Value.null_hasType _⟩
    · exact ⟨_, rfl, Value.bool_hasType _⟩) ha hb

/-- AND and OR cannot fail when both operands cannot fail: with two BOOL values the only
permitted result is the value of the truth table.

**AND と OR は、両方のオペランドがエラーにならない BOOL の式なら、エラーになりえない。** 評価の順序は
仮定していない。両方が値なら、許される結果は 3 値論理で組み合わせた値だけである。

変数:
* `env` — 実行環境
* `r` — 行
* `f`、`sig` — 関数と解決済みのシグネチャ
* `k` — AND か OR か
* `a`、`b` — オペランドの式 -/
theorem Expr.safe_conn {env : Env} {r : Row} {f : FnRef} {sig : Signature} {k : Conn} {a b : Expr}
    (happ : ∀ ra rb res, env.reg.Apply env.ctx f sig [ra, rb] res ↔ k.Out ra rb res)
    (ha : a.Safe env r .bool) (hb : b.Safe env r .bool) :
    (Expr.call f sig [a, b]).Safe env r .bool := by
  obtain ⟨⟨va, hva⟩, halla⟩ := ha
  obtain ⟨⟨vb, hvb⟩, hallb⟩ := hb
  have key : ∀ x y : Value, x.HasType .bool → y.HasType .bool → ∀ res, k.Out (.ok x) (.ok y) res →
      ∃ w : Value, res = .ok w ∧ w.HasType .bool := by
    intro x y hx hy res h
    obtain ⟨p, _, rfl⟩ := Value.asBool_of_hasType hx
    obtain ⟨q, _, rfl⟩ := Value.asBool_of_hasType hy
    exact ⟨_, (Conn.out_values k p q res).1 h, Value.ofBool_hasType _⟩
  constructor
  · obtain ⟨_, hwa, hta⟩ := halla _ hva
    obtain ⟨_, hwb, htb⟩ := hallb _ hvb
    cases hwa; cases hwb
    obtain ⟨p, _, rfl⟩ := Value.asBool_of_hasType hta
    obtain ⟨q, _, rfl⟩ := Value.asBool_of_hasType htb
    exact ⟨_, (Expr.sem_call2 env r f sig a b _).2
      ⟨_, _, hva, hvb, (happ _ _ _).2 ((Conn.out_values k p q _).2 rfl)⟩⟩
  · intro res hres
    obtain ⟨ra, rb, hra, hrb, hap⟩ := (Expr.sem_call2 env r f sig a b res).1 hres
    obtain ⟨x, rfl, hx⟩ := halla ra hra
    obtain ⟨y, rfl, hy⟩ := hallb rb hrb
    exact key x y hx hy res ((happ _ _ _).1 hap)

/-- `a AND b` cannot fail when `a` and `b` cannot fail.

**`AND` は、両方のオペランドがエラーにならない BOOL の式なら、エラーになりえない。**

変数:
* `c` — 実行時の文脈
* `r` — 行
* `a`、`b` — オペランドの式 -/
theorem Expr.safe_and {c : Ctx} {r : Row} {a b : Expr}
    (ha : a.Safe ⟨Registry.core, c⟩ r .bool) (hb : b.Safe ⟨Registry.core, c⟩ r .bool) :
    (Expr.call ⟨"$and", false⟩ ⟨[.bool, .bool], .bool⟩ [a, b]).Safe ⟨Registry.core, c⟩ r .bool :=
  Expr.safe_conn (k := .and) (core_and c) ha hb

/-- `a OR b` cannot fail when `a` and `b` cannot fail.

**`OR` は、両方のオペランドがエラーにならない BOOL の式なら、エラーになりえない。**

変数:
* `c` — 実行時の文脈
* `r` — 行
* `a`、`b` — オペランドの式 -/
theorem Expr.safe_or {c : Ctx} {r : Row} {a b : Expr}
    (ha : a.Safe ⟨Registry.core, c⟩ r .bool) (hb : b.Safe ⟨Registry.core, c⟩ r .bool) :
    (Expr.call ⟨"$or", false⟩ ⟨[.bool, .bool], .bool⟩ [a, b]).Safe ⟨Registry.core, c⟩ r .bool :=
  Expr.safe_conn (k := .or) (core_or c) ha hb

/-- **No expression of the list can fail on the row**: the list has values, and every
permitted list of results consists of values only.

意味: 行 `r` の上で、式の並び `es` のどの式もエラーになりえないこと。すべてが値になる結果が少なくとも
1 つあり、許される結果の並びはどれも値だけからなる。SELECT の式の並びに使う。

例: 3 列以上ある行の上で、先頭の 3 列の参照の並びは、この性質を持つ。 -/
def Expr.SafeAll (env : Env) (r : Row) (es : List Expr) : Prop :=
  (∃ out : Row, Expr.SemAll env r es (okAll out)) ∧
    ∀ rs, Expr.SemAll env r es rs → ∃ out : Row, rs = okAll out

/-- The empty list of expressions cannot fail. -/
theorem Expr.safeAll_nil (env : Env) (r : Row) : Expr.SafeAll env r [] :=
  ⟨⟨[], (Expr.semAll_nil env r _).2 rfl⟩, fun rs h => ⟨[], (Expr.semAll_nil env r rs).1 h⟩⟩

/-- A list of expressions cannot fail when its first expression and the rest cannot fail.

**式の並びは、先頭の式がエラーになりえず、残りの並びもエラーになりえないなら、エラーになりえない。**

変数:
* `env` — 実行環境
* `r` — 行
* `a` — 先頭の式
* `as` — 残りの式の並び
* `t` — 先頭の式の結果の型 -/
theorem Expr.safeAll_cons {env : Env} {r : Row} {a : Expr} {as : List Expr} {t : SqlType}
    (ha : a.Safe env r t) (has : Expr.SafeAll env r as) : Expr.SafeAll env r (a :: as) := by
  obtain ⟨⟨v, hv⟩, hall⟩ := ha
  obtain ⟨⟨out, hout⟩, halls⟩ := has
  constructor
  · exact ⟨v :: out, (Expr.semAll_cons env r a as _).2 ⟨_, _, hv, hout, rfl⟩⟩
  · intro rs h
    obtain ⟨x, rest, hx, hrest, rfl⟩ := (Expr.semAll_cons env r a as rs).1 h
    obtain ⟨w, rfl, _⟩ := hall x hx
    obtain ⟨o, rfl⟩ := halls rest hrest
    exact ⟨w :: o, rfl⟩

/-- A column reference in front of a list that cannot fail: the type of the column does not
matter. -/
theorem Expr.safeAll_cons_col {env : Env} {r : Row} {i : Nat} {as : List Expr} (hi : i < r.length)
    (has : Expr.SafeAll env r as) : Expr.SafeAll env r (Expr.col i :: as) := by
  have hget : r[i]? = some r[i] := List.getElem?_eq_getElem hi
  obtain ⟨⟨out, hout⟩, halls⟩ := has
  constructor
  · exact ⟨r[i] :: out, (Expr.semAll_cons env r _ as _).2
      ⟨_, _, (Expr.sem_col env r i _).2 (colResult_of_get hget).symm, hout, rfl⟩⟩
  · intro rs h
    obtain ⟨x, rest, hx, hrest, rfl⟩ := (Expr.semAll_cons env r _ as rs).1 h
    obtain ⟨o, rfl⟩ := halls rest hrest
    exact ⟨r[i] :: o, by rw [(Expr.sem_col env r i x).1 hx, colResult_of_get hget]; rfl⟩

/-- A SELECT list of references to columns the row has cannot fail.

**行に在る列の参照だけを並べた式の並びは、エラーになりえない（列の型は問わない）。**

変数:
* `env` — 実行環境
* `r` — 行
* `cols` — 参照する列の位置の並び -/
theorem Expr.safeAll_cols {env : Env} {r : Row} {cols : List Nat} (h : ∀ i ∈ cols, i < r.length) :
    Expr.SafeAll env r (cols.map Expr.col) := by
  induction cols with
  | nil => exact Expr.safeAll_nil env r
  | cons i is ih =>
    exact Expr.safeAll_cons_col (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- **A row on which the filter and the SELECT list cannot fail**: the query makes
something of the row (keeps and projects it, or drops it), and the row cannot make the
query fail.

**行 `r` の上で、WHERE の条件がエラーにならない BOOL の式で、SELECT の式の並びもエラーになりえない
なら、クエリはその行から何かを作り（残して射影するか、落とす）、その行がクエリを失敗させることは
ない。**

変数:
* `env` — 実行環境
* `q` — クエリ
* `r` — 行 -/
theorem Query.row_total {env : Env} {q : Query} {r : Row}
    (hf : q.filter.Safe env r .bool) (hs : Expr.SafeAll env r q.select) :
    (∃ x, q.RowSem env r x) ∧ ∀ e, ¬ q.RowErr env r e := by
  obtain ⟨⟨v, hv⟩, hall⟩ := hf
  obtain ⟨⟨out, hout⟩, halls⟩ := hs
  constructor
  · obtain ⟨_, hw, hvt⟩ := hall _ hv
    cases hw
    obtain ⟨b, hb, _⟩ := Value.asBool_of_hasType hvt
    by_cases hbt : b = some true
    · exact ⟨some out, v, hv, Or.inl ⟨hbt ▸ hb, out, hout, rfl⟩⟩
    · exact ⟨none, v, hv, Or.inr ⟨b, hb, hbt, rfl⟩⟩
  · rintro e (h | ⟨v', hv', hbad⟩ | ⟨rs, hrs, hmem⟩)
    · obtain ⟨_, hw, _⟩ := hall _ h
      cases hw
    · obtain ⟨_, hw, hvt⟩ := hall _ hv'
      cases hw
      obtain ⟨b, hb, _⟩ := Value.asBool_of_hasType hvt
      rw [hb] at hbad
      cases hbad
    · obtain ⟨o, rfl⟩ := halls rs hrs
      simp [okAll] at hmem

/-- If every element of a list is related to something, the list is related pointwise to
some list. -/
theorem Pointwise.exists_of_forall {α β : Type} {R : α → β → Prop} :
    ∀ (as : List α), (∀ a ∈ as, ∃ b, R a b) → ∃ bs, Pointwise R as bs
  | [], _ => ⟨[], .nil⟩
  | a :: as, h =>
    let ⟨b, hb⟩ := h a List.mem_cons_self
    let ⟨bs, hbs⟩ := Pointwise.exists_of_forall as fun x hx => h x (List.mem_cons_of_mem _ hx)
    ⟨b :: bs, .cons hb hbs⟩

/-- Every row a query returns was made from a row of its source: what is known of the rows of the
source (types, bounds, a filter) is carried to the rows of the result with it.

**クエリが返したどの行も、参照元のテーブルのある行から作られている。** 上流のテーブルの行について
分かっていること（型、範囲、絞り込みの条件）を、下流のテーブルの行へ運ぶときに使う。

変数:
* `env` — 実行環境
* `q` — クエリ（ORDER BY も LIMIT も無い）
* `db` — 入力のデータベース
* `t` — クエリが成功して返したテーブル
* `out` — そのテーブルの行
* `rows`、`r` — 参照元のテーブルの行の並びと、`out` の元になった行 -/
theorem srcSem_mem {env : Env} {q : Query} (hof : q.OrderFree) {db : Database} {t : Table}
    (h : srcSem env q db (.success t)) {out : Row} (hout : out ∈ t) :
    ∃ rows, db q.source = some rows ∧ ∃ r ∈ rows, q.RowSem env r (some out) := by
  obtain ⟨rows, xs, hdb, hp, hperm⟩ := (srcSem_success hof db t).1 h
  have key : ∀ (rows : Table) (xs : List (Option Row)), Pointwise (q.RowSem env) rows xs →
      out ∈ xs.filterMap id → ∃ r ∈ rows, q.RowSem env r (some out) := by
    intro rows xs hp
    induction hp with
    | nil => simp
    | @cons a b as bs hab _ ih =>
      intro hm
      cases b with
      | none =>
        obtain ⟨r, hr, hs⟩ := ih (by simpa using hm)
        exact ⟨r, List.mem_cons_of_mem _ hr, hs⟩
      | some o =>
        rcases List.mem_cons.1 (show out ∈ o :: bs.filterMap id from hm) with rfl | h'
        · exact ⟨a, List.mem_cons_self, hab⟩
        · obtain ⟨r, hr, hs⟩ := ih h'
          exact ⟨r, List.mem_cons_of_mem _ hr, hs⟩
  exact ⟨rows, hdb, key rows xs hp (hperm.mem_iff.2 hout)⟩

/-- **The normal-execution lemma for one query.** If the source table exists and, on each
of its rows, the query makes something of the row and the row cannot make the query fail,
then the query has a successful outcome and no other outcome.

**参照元のテーブルが在り、そのどの行についても、クエリがその行から何かを作り、その行がクエリを失敗
させることがないなら、クエリには成功する結果があり、失敗する結果も終わらない結果も無い。** 行ごとの
前提は `Query.row_total` で示せる。

変数:
* `env` — 実行環境
* `q` — クエリ（ORDER BY も LIMIT も無い）
* `db` — 入力のデータベース
* `rows` — 参照元のテーブルの行 -/
theorem srcSem_total {env : Env} {q : Query} (hof : q.OrderFree) {db : Database} {rows : Table}
    (hdb : db q.source = some rows)
    (hrow : ∀ r ∈ rows, (∃ x, q.RowSem env r x) ∧ ∀ e, ¬ q.RowErr env r e) :
    (∃ t, srcSem env q db (.success t)) ∧ ∀ o, srcSem env q db o → ∃ t, o = .success t := by
  constructor
  · obtain ⟨xs, hxs⟩ := Pointwise.exists_of_forall rows fun r hr => (hrow r hr).1
    exact ⟨_, (srcSem_success hof db _).2 ⟨rows, xs, hdb, hxs, List.Perm.refl _⟩⟩
  · intro o ho
    cases o with
    | success t => exact ⟨t, rfl⟩
    | failure =>
      obtain ⟨e, he⟩ := (srcSem_failure hof db).1 ho
      rcases he with ⟨hnone, _⟩ | ⟨rows', hdb', r, hr, herr⟩
      · rw [hdb] at hnone; cases hnone
      · rw [hdb] at hdb'; cases hdb'
        exact ((hrow r hr).2 e herr).elim
    | divergence =>
      simp only [srcSem, hof, ↓reduceIte, srcCore] at ho
      rcases ho with ⟨_, _, _, _, _, h, _⟩ | ⟨h, _⟩ <;> cases h

end Flowtract.GoogleSql

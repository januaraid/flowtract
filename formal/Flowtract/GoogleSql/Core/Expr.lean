import Flowtract.GoogleSql.Core.Fn

/-!
# Flowtract.GoogleSql.Core.Expr — expressions: one value and a set of possible errors

The meaning of an expression is `EDen`: **the value it has when it succeeds, and the errors it
may give**. Both are computed.

* Every argument of an ordinary call may give its error.
* AND and OR take any number of operands (`EDen.conn`). An error of an operand may always
  surface; it need not when another operand decides the result, or is NULL.
* IF and the forms made from it: only the condition and the chosen branch can fail (the
  documentation of the conditional expressions guarantees it).
* `SAFE.f(args)`: an error of `f` itself becomes NULL, an error of an argument stays.

**Partial rows.** An engine may evaluate an expression before all columns of its row exist: a
condition moved below a join, a SELECT expression below an aggregation. So an expression is
evaluated on *cells* (`Cells`): `none` is a column that does not exist yet. What reads such a
column cannot be evaluated yet: `ok = false` **without an error**. On a full row
(`Row.full`) every cell exists, and there an expression without a possible error has a value
(`Expr.eval_good`).

An expression contains no subquery and no external call: both are operators of a plan that
append a column (`Rel.apply`, `Rel.call`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 式。`col i` は行の `i` 番目の列、`outer i` は外側の問い合わせの行の `i` 番目の列（相関
サブクエリの中だけで使う）。`conn false` は AND、`conn true` は OR で、オペランドは何個でもよい。`ifNull` は
IFNULL と、引数が 2 つの COALESCE。

例: `amount > 0 AND status = 'paid'` は `.conn false [.call .lt [.lit .int64 (Value.int 0), .col 2], .call .eq [.col 1, .lit .string (Value.str "paid")]]`。 -/
inductive Expr where
  | col (i : Nat)
  | outer (i : Nat)
  | lit (t : SqlType) (v : Value)
  | call (f : Fn) (args : List Expr)
  | safe (f : Fn) (args : List Expr)
  /-- AND (`false`) and OR (`true`): the parameter is the value that decides alone. -/
  | conn (abs : Bool) (es : List Expr)
  | ite (c a b : Expr)
  | ifNull (a b : Expr)

/-- A value, or `none` while the column does not exist yet.

意味: まだ計算されていないかもしれない列の値。`none` は「まだ無い」で、SQL の NULL（`some none`）とは違う。 -/
abbrev Cell := Option Value

/-- 意味: 一部の列がまだ無いかもしれない行。 -/
abbrev Cells := List Cell

/-- 意味: すべての列がそろった行。 -/
abbrev Row.full (r : Row) : Cells := r.map some

/-- 意味: 式を評価した結果。成功したときの値、値が得られるかどうか、起こりうるエラーの並び。 -/
structure EDen where
  val : Value
  ok : Bool
  errs : List Err
  deriving DecidableEq

def EDen.pure (v : Value) : EDen := ⟨v, true, []⟩

/-- It cannot be evaluated yet. -/
def EDen.absent : EDen := ⟨none, false, []⟩

def EDen.cell (d : EDen) : Cell := if d.ok then some d.val else none

/-- The result of a function whose arguments have the errors `errs` and are there if `ok`. -/
def EDen.ofRes (errs : List Err) (ok : Bool) (r : Except Err Value) : EDen :=
  if ok then
    match r with
    | .ok v => ⟨v, true, errs⟩
    | .error e => ⟨none, false, errs ++ [e]⟩
  else ⟨none, false, errs⟩

def EDen.call (f : List Value → Except Err Value) (as : List EDen) : EDen :=
  .ofRes (as.flatMap (·.errs)) (as.all (·.ok)) (f (as.map (·.val)))

/-- An error of the function itself is NULL. A size beyond INT64 is no such error: it is
excluded by a premise of the environment, not by `SAFE.`. -/
def EDen.safeCall (f : List Value → Except Err Value) (as : List EDen) : EDen :=
  .call (fun vs => match f vs with
    | .error (.size k) => .error (.size k)
    | r => .ok (r.toOption.getD none)) as

/-- The operand has the value `v`. -/
def EDen.is (d : EDen) (v : Value) : Bool := d.ok && decide (d.val = v)

/-- **AND (`abs = false`) and OR (`abs = true`) of any number of operands.**

* An operand with the deciding value decides alone;
* otherwise, if an operand cannot be evaluated yet, neither can the whole;
* otherwise NULL if an operand is NULL, which a failing operand need not prevent;
* otherwise every operand has the other value, or one has failed.

意味: AND（`abs` が FALSE）と OR（`abs` が TRUE）。オペランドのエラーは、いつでも表に出うる。結果を 1 つで決める
値のオペランドがあれば、結果はその値。無くて NULL のオペランドがあれば NULL。 -/
def EDen.conn (abs : Bool) (ds : List EDen) : EDen :=
  let errs := ds.flatMap fun d => d.errs ++ if d.val.isBoolish then [] else [.typeMismatch]
  if ds.any (·.is (some (.bool abs))) then ⟨some (.bool abs), true, errs⟩
  else if ds.any (fun d => !d.ok && d.errs.isEmpty) then ⟨none, false, errs⟩
  else if ds.any (·.is none) then ⟨none, true, errs⟩
  else if ds.all (·.is (some (.bool !abs))) then ⟨some (.bool !abs), true, errs⟩
  else ⟨none, false, errs⟩

def EDen.ite (c a b : EDen) : EDen :=
  if !c.ok then ⟨none, false, c.errs⟩
  else if !c.val.isBoolish then ⟨none, false, c.errs ++ [.typeMismatch]⟩
  else if c.val.isTrue then ⟨a.val, a.ok, c.errs ++ a.errs⟩
  else ⟨b.val, b.ok, c.errs ++ b.errs⟩

def EDen.ifNull (a b : EDen) : EDen :=
  if !a.ok then a
  else if a.val = none then ⟨b.val, b.ok, a.errs ++ b.errs⟩
  else a

def cellAt (c : Cells) (i : Nat) : EDen :=
  match c[i]? with
  | some (some v) => .pure v
  | some none => .absent
  | none => ⟨none, false, [.unknownColumn]⟩

mutual
/-- **The meaning of an expression** on the cells `c`, inside a subquery for the outer cells
`out`.

意味: 行 `c`（外側の行 `out`）の上で式を評価した結果。 -/
def Expr.eval (env : Env) (out c : Cells) : Expr → EDen
  | .col i => cellAt c i
  | .outer i => cellAt out i
  | .lit _ v => .pure v
  | .call f as => .call (f.app env) (Expr.evalList env out c as)
  | .safe f as => .safeCall (f.app env) (Expr.evalList env out c as)
  | .conn abs es => .conn abs (Expr.evalList env out c es)
  | .ite q a b => .ite (q.eval env out c) (a.eval env out c) (b.eval env out c)
  | .ifNull a b => .ifNull (a.eval env out c) (b.eval env out c)
def Expr.evalList (env : Env) (out c : Cells) : List Expr → List EDen
  | [] => []
  | a :: as => a.eval env out c :: Expr.evalList env out c as
end

theorem Expr.evalList_eq (env : Env) (out c : Cells) : ∀ es : List Expr,
    Expr.evalList env out c es = es.map (·.eval env out c)
  | [] => rfl
  | e :: es => by simp [Expr.evalList, Expr.evalList_eq env out c es]

@[simp] theorem cellAt_full {r : Row} {i : Nat} {v : Value} (h : r[i]? = some v) :
    cellAt r.full i = .pure v := by simp [cellAt, List.getElem?_map, h]

/-! ## No possible error means a value -/

/-- 意味: 起こりうるエラーが無ければ、値が得られること。 -/
def EDen.Good (d : EDen) : Prop := d.errs = [] → d.ok = true

theorem EDen.ofRes_good {errs : List Err} {ok : Bool} {r : Except Err Value} (h : errs = [] → ok = true) :
    (EDen.ofRes errs ok r).Good := by
  intro he
  unfold EDen.ofRes at he ⊢
  cases ok
  · simp at he; exact absurd (h he) (by simp)
  · cases r <;> simp_all

theorem EDen.call_good (f : List Value → Except Err Value) {as : List EDen} (h : ∀ a ∈ as, a.Good) :
    (EDen.call f as).Good :=
  EDen.ofRes_good fun he => List.all_eq_true.2 fun a ha => h a ha (List.flatMap_eq_nil_iff.1 he a ha)

theorem EDen.call_errs {f : List Value → Except Err Value} {as : List EDen} (h : (EDen.call f as).errs = []) :
    ∀ a ∈ as, a.errs = [] := by
  have : as.flatMap (·.errs) = [] := by
    unfold EDen.call EDen.ofRes at h
    split at h
    · split at h
      · exact h
      · simp at h
    · exact h
  exact List.flatMap_eq_nil_iff.1 this

/-- 題名: `SAFE.` を付けた関数は、関数自身のエラーを NULL に変えるが、引数の計算で起こるエラーは消さない

述べていないこと: 結果が INT64 に収まらない大きさ（`Err.size`）は、`SAFE.` でも NULL にならない。その場合は、前半の仮定に含めていない。

変数:
* `f` — 引数の値に対する関数。例: DIV
* `as` — 引数の評価結果の並び。例: 値 10 と値 0 -/
theorem EDen.safeCall_spec (f : List Value → Except Err Value) (as : List EDen) :
    ((∀ a ∈ as, a.ok = true) → (∀ k, f (as.map (·.val)) ≠ .error (.size k)) →
      EDen.safeCall f as = ⟨(f (as.map (·.val))).toOption.getD none, true, as.flatMap (·.errs)⟩) ∧
    ((∃ a ∈ as, a.ok = false) → (EDen.safeCall f as).ok = false ∧ (EDen.safeCall f as).errs = as.flatMap (·.errs)) := by
  constructor
  · intro h hk
    have : as.all (·.ok) = true := List.all_eq_true.2 h
    simp only [EDen.safeCall, EDen.call, EDen.ofRes, this, ↓reduceIte]
  · intro h
    have : as.all (·.ok) = false := List.all_eq_false.2 (h.imp fun a h => ⟨h.1, by simp [h.2]⟩)
    simp [EDen.safeCall, EDen.call, EDen.ofRes, this]

theorem EDen.conn_errs {abs : Bool} {ds : List EDen} : (EDen.conn abs ds).errs =
    ds.flatMap fun d => d.errs ++ if d.val.isBoolish then [] else [.typeMismatch] := by
  unfold EDen.conn; simp only; repeat' split
  all_goals rfl

/-- 題名: AND・OR の結果を 1 つで決める値のオペランドがあれば、ほかのオペランドが失敗しても、その値も、失敗も、許される結果である

**One operand decides**: FALSE for AND, TRUE for OR. The errors of the other operands stay permitted.

変数:
* `abs` — 結果を 1 つで決める値。AND では FALSE、OR では TRUE
* `ds` — オペランドの評価の結果の並び。例: FALSE と、ゼロ除算で失敗するもの
* `d` — その値を持つオペランド -/
theorem EDen.conn_decided {abs : Bool} {ds : List EDen} {d : EDen} (hd : d ∈ ds) (h : d.is (some (.bool abs)) = true) :
    (EDen.conn abs ds).ok = true ∧ (EDen.conn abs ds).val = some (.bool abs) ∧
      ∀ x ∈ ds, ∀ e ∈ x.errs, e ∈ (EDen.conn abs ds).errs := by
  have ha : ds.any (·.is (some (.bool abs))) = true := List.any_eq_true.2 ⟨d, hd, h⟩
  refine ⟨by simp [EDen.conn, ha], by simp [EDen.conn, ha], fun x hx e he => ?_⟩
  rw [EDen.conn_errs]
  exact List.mem_flatMap.2 ⟨x, hx, List.mem_append_left _ he⟩

/-- 題名: AND・OR の結果を 1 つで決めるオペランドが無く、NULL のオペランドがあれば、ほかのオペランドが失敗しても、NULL も、失敗も、許される結果である

**NULL beside a failure is NULL or the failure**, in either order of the operands. In a filter the NULL drops the row.

変数:
* `abs` — 結果を 1 つで決める値。AND では FALSE、OR では TRUE
* `ds` — オペランドの評価の結果の並び。どれも、値が決まるか、起こりうるエラーを持つ。例: NULL と、ゼロ除算で失敗するもの
* `d` — NULL のオペランド -/
theorem EDen.conn_null {abs : Bool} {ds : List EDen} {d : EDen} (hd : d ∈ ds) (h : d.is none = true)
    (hn : ∀ x ∈ ds, x.is (some (.bool abs)) = false) (hp : ∀ x ∈ ds, x.ok = true ∨ x.errs ≠ []) :
    (EDen.conn abs ds).ok = true ∧ (EDen.conn abs ds).val = none ∧
      ∀ x ∈ ds, ∀ e ∈ x.errs, e ∈ (EDen.conn abs ds).errs := by
  have h1 : ds.any (·.is (some (.bool abs))) = false := List.any_eq_false.2 fun x hx => by simp [hn x hx]
  have h2 : ds.any (fun d => !d.ok && d.errs.isEmpty) = false := List.any_eq_false.2 fun x hx => by
    rcases hp x hx with h | h <;> simp [h]
  have h3 : ds.any (·.is none) = true := List.any_eq_true.2 ⟨d, hd, h⟩
  refine ⟨by simp [EDen.conn, h1, h2, h3], by simp [EDen.conn, h1, h2, h3], fun x hx e he => ?_⟩
  rw [EDen.conn_errs]
  exact List.mem_flatMap.2 ⟨x, hx, List.mem_append_left _ he⟩

/-- 題名: AND・OR のオペランドの 1 つが失敗し、ほかのどれも、結果を 1 つで決める値でも NULL でもなければ、許される結果は失敗だけである

**The freedom concerns the deciding value and NULL only.**

変数:
* `abs` — 結果を 1 つで決める値。AND では FALSE、OR では TRUE
* `ds` — オペランドの評価の結果の並び。例: AND の、TRUE と、ゼロ除算で失敗するもの
* `d` — 失敗するオペランド -/
theorem EDen.conn_fails {abs : Bool} {ds : List EDen} {d : EDen} (hd : d ∈ ds) (h : d.ok = false)
    (hn : ∀ x ∈ ds, x.is (some (.bool abs)) = false ∧ x.is none = false) : (EDen.conn abs ds).ok = false := by
  have h1 : ds.any (·.is (some (.bool abs))) = false := List.any_eq_false.2 fun x hx => by simp [(hn x hx).1]
  have h3 : ds.any (·.is none) = false := List.any_eq_false.2 fun x hx => by simp [(hn x hx).2]
  have h4 : ds.all (·.is (some (.bool !abs))) = false := List.all_eq_false.2 ⟨d, hd, by simp [EDen.is, h]⟩
  unfold EDen.conn
  simp only [h1, h3, h4, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- 題名: 論理演算でエラーが起こりえないのは、どのオペランドでもエラーが起こりえず、値が真偽値か NULL であるときに限る -/
theorem EDen.conn_errs_nil {abs : Bool} {ds : List EDen} :
    (EDen.conn abs ds).errs = [] ↔ ∀ d ∈ ds, d.errs = [] ∧ d.val.isBoolish = true := by
  rw [EDen.conn_errs, List.flatMap_eq_nil_iff]
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  cases d.val.isBoolish <;> simp

theorem boolish_cases {v : Value} (h : v.isBoolish = true) (abs : Bool) :
    v = none ∨ v = some (.bool abs) ∨ v = some (.bool !abs) := by
  rcases v with _ | ⟨b⟩ | _ <;> simp_all [Value.isBoolish]
  cases b <;> cases abs <;> simp

theorem EDen.conn_good (abs : Bool) {ds : List EDen} (h : ∀ d ∈ ds, d.Good) : (EDen.conn abs ds).Good := by
  intro he
  have hd := EDen.conn_errs_nil.1 he
  unfold EDen.conn
  simp only
  split
  · rfl
  · rename_i h1
    split
    · rename_i h2
      obtain ⟨d, hm, h2⟩ := List.any_eq_true.1 h2
      simp [h d hm (hd d hm).1] at h2
    · split
      · rfl
      · rename_i h3
        rw [ite_eq_left]
        refine List.all_eq_true.2 fun d hm => ?_
        simp only [List.any_eq_true, not_exists, not_and, EDen.is] at h1 h3
        have a1 := h1 d hm; have a3 := h3 d hm
        simp only [h d hm (hd d hm).1, Bool.true_and, decide_eq_true_eq] at a1 a3
        simp only [EDen.is, h d hm (hd d hm).1, Bool.true_and, decide_eq_true_eq]
        exact ((boolish_cases (hd d hm).2 abs).resolve_left a3).resolve_left a1

theorem EDen.ite_good {c a b : EDen} (hc : c.Good) (ha : a.Good) (hb : b.Good) : (EDen.ite c a b).Good := by
  unfold EDen.ite EDen.Good at *
  cases hok : c.ok
  · intro h; simp_all
  · cases hB : c.val.isBoolish
    · intro h; simp at h
    · cases c.val.isTrue <;> intro h <;> simp_all

theorem EDen.ifNull_good {a b : EDen} (ha : a.Good) (hb : b.Good) : (EDen.ifNull a b).Good := by
  unfold EDen.ifNull EDen.Good at *
  cases hok : a.ok
  · intro h; simp_all
  · by_cases hn : a.val = none
    · intro h; simp_all
    · intro h; simp_all

theorem cellAt_good (r : Row) (i : Nat) : (cellAt r.full i).Good := by
  unfold cellAt
  simp only [Row.full, List.getElem?_map]
  cases r[i]? with
  | none => exact fun h => nomatch h
  | some v => exact fun _ => rfl

mutual
/-- **Progress**: on a full row an expression without possible errors has a value.

**すべての列がそろった行の上で、起こりうるエラーの無い式は、必ず値を持つ。** -/
theorem Expr.eval_good (env : Env) (o r : Row) : ∀ e : Expr, (e.eval env o.full r.full).Good
  | .col i => by unfold Expr.eval; exact cellAt_good r i
  | .outer i => by unfold Expr.eval; exact cellAt_good o i
  | .lit _ _ => fun _ => rfl
  | .call f as => by unfold Expr.eval; exact EDen.call_good _ (Expr.evalList_good env o r as)
  | .safe f as => by unfold Expr.eval; exact EDen.call_good _ (Expr.evalList_good env o r as)
  | .conn _ es => by unfold Expr.eval; exact EDen.conn_good _ (Expr.evalList_good env o r es)
  | .ite c a b => by
    unfold Expr.eval; exact EDen.ite_good (c.eval_good env o r) (a.eval_good env o r) (b.eval_good env o r)
  | .ifNull a b => by
    unfold Expr.eval; exact EDen.ifNull_good (a.eval_good env o r) (b.eval_good env o r)
theorem Expr.evalList_good (env : Env) (o r : Row) : ∀ es : List Expr,
    ∀ a ∈ Expr.evalList env o.full r.full es, a.Good
  | [], _, h => by simp [Expr.evalList] at h
  | e :: es, a, h => by
    simp only [Expr.evalList, List.mem_cons] at h
    rcases h with rfl | h
    · exact e.eval_good env o r
    · exact Expr.evalList_good env o r es a h
end

/-! ## The direct rule for AND and OR -/

/-- An outcome of an operand or of the whole. -/
abbrev Res := Except Err Value

/-- **What AND and OR permit**, for operands that have the outcomes `rs`: an error of an
operand may surface; a deciding operand may decide alone; NULL is possible if an operand is
NULL and no operand decides, or a failing one may hide the decision; otherwise every operand
has the other value. It equals every order and nesting of the documented rule for two operands
(proved for the present model in `research/googlesql-full/model/Bridge/Nary.lean`).

意味: AND・OR の、オペランドの結果の並び `rs` に対して許される結果。 -/
def OutN (abs : Bool) (rs : List Res) (t : Res) : Prop :=
  (∃ e, Except.error e ∈ rs ∧ t = .error e) ∨
  (.ok (some (.bool abs)) ∈ rs ∧ t = .ok (some (.bool abs))) ∨
  (.ok none ∈ rs ∧ (.ok (some (.bool abs)) ∈ rs → ∃ e, Except.error e ∈ rs) ∧ t = .ok none) ∨
  ((∀ r ∈ rs, r = .ok (some (.bool !abs))) ∧ t = .ok (some (.bool !abs)))

/-- An outcome of a full evaluation. -/
def EDen.Out (d : EDen) (r : Res) : Prop :=
  (∃ e ∈ d.errs, r = .error e) ∨ (d.ok = true ∧ r = .ok d.val)

/-- **The computed value of AND and OR is right**: where no operand can fail, the direct rule
permits exactly one outcome, the computed value. -/
theorem EDen.conn_outN {abs : Bool} {ds : List EDen} (hg : ∀ d ∈ ds, d.Good) (he : (EDen.conn abs ds).errs = [])
    (t : Res) : OutN abs (ds.map fun d => .ok d.val) t ↔ t = .ok (EDen.conn abs ds).val := by
  have hd := EDen.conn_errs_nil.1 he
  have ho : ∀ d ∈ ds, d.ok = true := fun d hm => hg d hm (hd d hm).1
  have hne : ∀ e, Except.error e ∉ ds.map fun d => (Except.ok d.val : Res) := by simp
  have hmem : ∀ v : Value, (Except.ok v ∈ ds.map fun d => (Except.ok d.val : Res)) ↔ ds.any (·.is v) = true := by
    intro v
    simp only [List.mem_map, Except.ok.injEq, List.any_eq_true, EDen.is, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨d, hm, h⟩ => ⟨d, hm, ho d hm, h⟩, fun ⟨d, hm, _, h⟩ => ⟨d, hm, h⟩⟩
  have hall : (∀ r ∈ ds.map fun d => (Except.ok d.val : Res), r = .ok (some (.bool !abs))) ↔
      ds.all (·.is (some (.bool !abs))) = true := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Except.ok.injEq,
      List.all_eq_true, EDen.is, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h d hm => ⟨ho d hm, h d hm⟩, fun h d hm => (h d hm).2⟩
  have hab : ds.any (fun d => !d.ok && d.errs.isEmpty) = false := by
    refine List.any_eq_false.2 fun d hm => ?_
    simp [ho d hm]
  have hflip : ds.any (·.is (some (.bool abs))) = true → ds.all (·.is (some (.bool !abs))) = false := by
    intro h
    obtain ⟨d, hm, h⟩ := List.any_eq_true.1 h
    refine Bool.eq_false_iff.2 fun h' => ?_
    have := List.all_eq_true.1 h' d hm
    simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at h this
    rw [h.2] at this; cases abs <;> simp at this
  have hnull : ds.any (·.is none) = true → ds.all (·.is (some (.bool !abs))) = false := by
    intro h
    obtain ⟨d, hm, h⟩ := List.any_eq_true.1 h
    refine Bool.eq_false_iff.2 fun h' => ?_
    have := List.all_eq_true.1 h' d hm
    simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at h this
    rw [h.2] at this; simp at this
  have hok := EDen.conn_good abs hg he
  simp only [OutN, hmem, hall, hne, exists_false, false_and, false_or, imp_false]
  unfold EDen.conn at hok ⊢
  simp only [hab] at hok ⊢
  cases h1 : ds.any (·.is (some (.bool abs)))
  · cases h2 : ds.any (·.is none)
    · cases h3 : ds.all (·.is (some (.bool !abs)))
      · simp [h1, h2, h3] at hok
      · simp
    · simp [hnull h2]
  · simp [hflip h1]

end Flowtract.GoogleSql.Core

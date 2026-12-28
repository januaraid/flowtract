import Flowtract.GoogleSql.Core.Handed
import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Dropped — aggregates that rows the query drops could make fail

The model computes an aggregate over the rows its own joins and conditions keep, and a call with DISTINCT, HAVING MAX or a frame over the rows these leave. No page of the documentation and nothing in the source of GoogleSQL that was read names a plan
that computes such a function on other rows (head of `Core.Early`); a plan without a ground is not modelled. As no page excludes it either, a report names the nodes where a failure of such a plan is conceivable (`Translate.droppedPremise`).

* **What is conceivable** (`Rel.Uncounted`) is said over the plan of the semantics: the places of `Rel.Within`, the operators that may drop rows (`Rel.Loses`), the calls that leave out rows of their group (`AggFn.Narrows`, `WinFn.Narrows`), and the functions that fail on some rows (`AggFn.Safe`, `WinFn.Safe`).
  `Rel.uncounted_of`: wherever an operator below a function that can fail does not hand on everything its inputs give (`Rel.Keeps`, said of every operator without a default case), the plan is one of these.
* **What the report tests** is `Rel.foldsDropped`, a computation on the form of the plan. `Rel.Uncounted.folds`: it finds every such plan. It may name a node where no such failure exists.

**Outside of this statement**:

* a function computed over the rows of several groups or partitions together. That GROUP BY and PARTITION BY divide the rows is not counted as dropping them; otherwise every grouped sum would be named. The premise says it in general;
* other values of an argument on the same row, such as the branch an `IF` does not choose: expressions are computed row by row, and what can fail of them is counted by itself (`Rel.Fault.expr`);
* the rows of earlier iterations of a recursion. The documentation forbids aggregates, window functions and table functions over the reference of a recursion to itself, and the conversion refuses them (`Rel.foldsOver`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 一覧の集約関数が、ある行の並びの上で失敗しうること。 -/
def AggLib.mayFail : AggLib → Bool
  | .countIf | .extreme _ _ | .concat | .approxCount => false
  | _ => true

/-- 意味: 集約関数が、ある行の並びの上で失敗しうること。合計の桁あふれや、契約の述べる失敗など。 -/
def AggFn.mayFail : AggFn → Bool
  | .sum | .ext _ _ => true
  | .of _ a => a.mayFail
  | .lib f => f.mayFail
  | .countStar | .count | .countDistinct | .min | .max | .anyValue | .arrayAgg | .arrayAggBy _ _ | .stringAgg _ _ _ => false

theorem AggFn.mayFail_plain : ∀ a : AggFn, a.plain.mayFail = a.mayFail
  | .of _ a => AggFn.mayFail_plain a
  | .countStar | .count | .countDistinct | .sum | .min | .max | .anyValue | .arrayAgg | .arrayAggBy _ _ | .stringAgg _ _ _ | .ext _ _ | .lib _ => rfl

/-- 題名: 失敗しうるとしない集約関数は、どの行の並びの上でも失敗しない

変数:
* `D` — 宣言と契約
* `a` — 集約関数。例: COUNT
* `rows` — 引数の行の並び -/
theorem AggFn.safe_of {D : Decls} : ∀ {a : AggFn}, a.mayFail = false → ∀ rows, a.Safe D rows
  | .of m a, h, rows => fun _ _ => ⟨AggFn.safe_of (a := a) h _, fun g _ => AggFn.safe_of (a := a) h g⟩
  | .lib .countIf, _, _ | .lib .concat, _, _ => trivial
  | .lib .approxCount, _, _ => rfl
  | .lib (.extreme _ _), _, _ => trivial
  | .sum, h, _ | .ext _ _, h, _ => by cases h
  | .countStar, _, _ | .count, _, _ | .countDistinct, _, _ | .min, _, _ | .max, _, _ | .anyValue, _, _ | .arrayAgg, _, _ | .arrayAggBy _ _, _, _ | .stringAgg _ _ _, _, _ => trivial

/-- 意味: 引数の式 `es` のうち、定数の値だけを残したもの。定数でない所は NULL にする。 -/
def constantRow (es : List Expr) : Row := es.map fun | .lit _ v => v | _ => none

/-- 題名: 定数の引数だけを見て、位置で決まる窓関数が受け付けると分かれば、ほかの引数がどの値の行でも受け付ける

変数:
* `f` — 窓関数。例: LAG
* `c` — 定数でない所を NULL にした引数。例: `LAG(x, 1)` なら `[NULL, 1]`
* `r` — 実際の行の引数 -/
theorem PosFn.fits_of {f : PosFn} {c r : Row} (h : ∀ i : Nat, (r[i]? : Option Value) = c[i]? ∨ (c[i]? : Option Value) = some none) (hc : f.fits c = true) : f.fits r = true := by
  have at0 : (∃ k, (c[0]? : Option Value) = some (some k)) → (r[0]? : Option Value) = c[0]? := fun ⟨k, hk⟩ => (h 0).resolve_right fun e => by rw [hk] at e; cases e
  have at1 : (c[1]? : Option Value) ≠ some none → (r[1]? : Option Value) = c[1]? := fun hn => (h 1).resolve_right hn
  cases f <;> simp only [PosFn.fits] at hc ⊢
  case ntile =>
    have : ∃ k, (c[0]? : Option Value) = some (some k) := by
      split at hc
      · exact ⟨_, ‹_›⟩
      · exact absurd hc Bool.false_ne_true
    rw [at0 this]; exact hc
  case shift => rw [at1 fun e => by rw [e] at hc; exact absurd hc (by decide)]; exact hc
  case nth => rw [at1 fun e => by rw [e] at hc; exact absurd hc (by decide)]; exact hc
  case percentileCont => rw [at1 fun e => by rw [e] at hc; exact absurd hc (by decide)]; exact hc
  case percentileDisc => rw [at1 fun e => by rw [e] at hc; exact absurd hc (by decide)]; exact hc

/-- 意味: 引数の式が `args` の窓関数が、ある行の並びの上で失敗しうること。LAG の行数のような引数が、受け付ける定数なら、失敗しない。 -/
def WinFn.mayFail (args : List Expr) : WinFn → Bool
  | .rowNumber | .lag | .lead => false
  | .sumRows | .ext _ _ => true
  | .whole a | .frame a _ _ _ => a.mayFail
  | .pos f n _ _ => !f.fits ((constantRow args).take n)

/-- 題名: 失敗しうるとしない窓関数は、その引数の式から作られるどの行の並びの上でも失敗しない

変数:
* `D` — 宣言と契約
* `args` — 引数の式。例: `x` と定数 1
* `f` — 窓関数。例: LAG
* `rows` — 引数の行の並び -/
theorem WinFn.safe_of {D : Decls} {args : List Expr} {rows : List Row} (hr : ∀ r ∈ rows, ∃ env out c, r = (exprsOf env out args).map fun g => (g c).val) :
    ∀ {f : WinFn}, f.mayFail args = false → f.Safe D rows
  | .rowNumber, _ | .lag, _ | .lead, _ => trivial
  | .sumRows, h | .ext _ _, h => by cases h
  | .whole a, h => AggFn.safe_of (a := a) h rows
  | .frame a _ _ _, h => fun _ _ => AggFn.safe_of (a := a) h _
  | .pos f n _ _, h => fun r hm => by
    obtain ⟨env, out, c, rfl⟩ := hr r hm
    refine PosFn.fits_of (c := (constantRow args).take n) (fun i => ?_) (by simpa [WinFn.mayFail] using h)
    simp only [List.getElem?_take, constantRow, exprsOf, List.getElem?_map]
    split
    · cases args[i]? with
      | none => exact .inl rfl
      | some e => cases e <;> first | exact .inl rfl | exact .inr rfl
    · exact .inl rfl

/-! ## What is conceivable -/

/-- 意味: 演算が、集約関数か、窓関数か、入力全体に対する外部の表関数を計算し、その関数が、ある引数の行の並びの上で失敗すること。窓関数の引数の行は、その引数の式の値である。表関数については、失敗を許す契約がありうることをいう。 -/
def Rel.FailsOnSome : Rel → Prop
  | .agg _ as _ => ∃ a ∈ as, ∃ D rows, ¬ a.fn.Safe D rows
  | .window _ _ f args _ => ∃ D rows, (∀ r ∈ rows, ∃ env out c, r = (exprsOf env out args).map fun g => (g c).val) ∧ ¬ f.Safe D rows
  | .table f consts _ => ∃ (D : Decls) (c : Contract) (rows : List Row), D.contract? f = some c ∧ c.fails ⟨consts, rows⟩
  | .scan _ | .values _ _ | .filter _ _ | .project _ _ | .join _ _ _ _ _ _ | .unnest _ _ _ | .union _ _ | .distinct _ | .limit _ _ _ | .apply _ _ _ _ | .call _ _ _ _ | .rowwise _ _ _ _ _ | .recur _ _ _ => False

/-- 意味: 演算が計算する集約関数か窓関数の呼び出しに、行を除く指定（DISTINCT、HAVING MAX など）か範囲（ROWS、RANGE）が付いていて、その指定を外した関数が、ある行の並びの上で失敗すること。 -/
def Rel.CallNarrows : Rel → Prop
  | .agg _ as _ => ∃ a ∈ as, a.fn.Narrows ∧ ∃ D rows, ¬ a.fn.plain.Safe D rows
  | .window _ _ f args _ => f.Narrows ∧ ∃ D rows, (∀ r ∈ rows, ∃ env out c, r = (exprsOf env out args).map fun g => (g c).val) ∧ ¬ f.plain.Safe D rows
  | .scan _ | .values _ _ | .filter _ _ | .project _ _ | .join _ _ _ _ _ _ | .unnest _ _ _ | .union _ _ | .distinct _ | .limit _ _ _ | .apply _ _ _ _ | .call _ _ _ _ | .rowwise _ _ _ _ _ | .table _ _ _ | .recur _ _ _ => False

/-- **A failure the model does not count is conceivable in the plan**: somewhere in it, also inside a subquery, stands an aggregate, a window function or an external table function that fails on some rows, and somewhere below it, also inside a subquery, an operator that
may drop rows or adds a value that rests on rows, or on a part of them; or the call itself leaves out rows of its group or partition: DISTINCT, HAVING MAX, HAVING MIN, IGNORE NULLS, LIMIT, a frame.

An aggregate or window function over the reference of a recursion to itself does not occur: the documentation forbids it, and the conversion refuses it (`Rel.foldsOver`, `Tree.recursive_plain`).

意味: 計画のどこか（サブクエリの中を含む）に、ある行の上では失敗する集約関数か窓関数か外部の表関数があり、その下のどこかに、行を落としうるか、サブクエリの値を足す演算があること。または、その呼び出しに、行を除く指定か範囲が付いていること。 -/
def Rel.Uncounted (q : Rel) : Prop :=
  ∃ s f t b, Rel.Within q s f t b ∧ (f.CallNarrows ∨ f.FailsOnSome ∧ ∃ x ∈ f.inputs t, ∃ g u c, Rel.Within x.1 x.2.2 g u c ∧ g.Loses)

/-- **Nothing is left out**: wherever the rows below a function that can fail are not everything the operators below could hand on, in some world, over some tables, with some choice of the engine, a failure the model does not count is conceivable, and so (`Rel.Uncounted.folds`) reported.

題名: 失敗しうる集約関数の下に、入力の行、行の組、値のどれかを上に渡さない演算があれば、数えない失敗が考えられる計画とする

変数:
* `q` — ビューを開いた計画
* `f`、`x` — その中の、集約関数か窓関数か外部の表関数の演算と、その入力
* `g` — `x` の中のどこかの演算。例: `DISTINCT`
* `w`、`db`、`ch`、`out` — 外部の答え、テーブルの内容、エンジンの選択、外側の行 -/
theorem Rel.uncounted_of {q f g : Rel} {s t u : Site} {b c : Bool} {x : Rel × Nat × Site} {w : World} {db : Database} {ch : Choice} {out : Cells}
    (hf : Rel.Within q s f t b) (fails : f.FailsOnSome) (hx : x ∈ f.inputs t) (hg : Rel.Within x.1 x.2.2 g u c)
    (ok : (g.den w db ch u out).ok = true) (less : ¬ g.Keeps w db ch u out) : q.Uncounted :=
  ⟨s, f, t, b, hf, .inr ⟨fails, x, hx, g, u, c, hg, Rel.loses_of ok less⟩⟩

/-! ## What the report tests -/

/-- 意味: 計画についての 4 つの事実。`one` は、FROM の無い 1 行（`Rel.oneRow`）であること。`var` は、スクリプトの変数を読むだけのもの（`Rel.ofVariable`）であること。`drops` は、サブクエリの中を含めて、行か、行の組を落としうるか、サブクエリの値を足す演算があること。
`folds` は、計画のどこかで、失敗しうる集約関数か窓関数か外部の表関数が、そのような計画の上に立つか、行を除く指定か範囲の付いた呼び出しであること。 -/
structure Folded where
  one : Bool := false
  var : Bool := false
  drops : Bool := false
  folds : Bool := false

/-- 意味: 2 つの計画のどちらかについて成り立つ事実。 -/
def Folded.or (a b : Folded) : Folded := { drops := a.drops || b.drops, folds := a.folds || b.folds }

/-- `Rel.drops` over the whole plan, with the joins, the DISTINCT, the LIMIT and the subqueries it leaves out (`Rel.drops_folded`, `Rel.Loses.drops`).

The facts of an input are named once and used several times: written out at each use, they were computed again at every operator, so the time grew exponentially with the depth.

意味: 計画の `Folded`。`m` が答える名前（ビュー）は、その答えを使う。 -/
def Rel.folded (m : String → Option Folded) : Rel → Folded
  | .scan n => (m n).getD { var := isVariable n }
  | .values ts rows => { one := (Rel.values ts rows).oneRow }
  | .filter p q => let x := q.folded m; { drops := p.drops || x.drops, folds := x.folds }
  | .limit _ _ q | .distinct q | .rowwise _ _ _ _ q => { drops := true, folds := (q.folded m).folds }
  | .join _ _ _ _ l r => let x := l.folded m; let y := r.folded m; { drops := true, folds := x.folds || y.folds }
  | .unnest _ outer q => let x := q.folded m; { drops := outer || !x.one || x.drops, folds := x.folds }
  | .agg _ as q => let x := q.folded m; { drops := as.any (·.fn.narrows) || x.drops, folds := as.any (fun a => a.fn.mayFail && (a.fn.narrows || x.drops)) || x.folds }
  | .window _ _ f args q => let x := q.folded m; { drops := f.isPartial || x.drops, folds := f.mayFail args && (f.narrows || x.drops) || x.folds }
  | .table _ _ q => let x := q.folded m; { drops := x.drops, folds := x.drops || x.folds }
  | .apply _ _ l r => let x := l.folded m; let y := r.folded m; { drops := !x.var || x.drops || y.drops, folds := x.folds || y.folds }
  | .union l r => let x := l.folded m; let y := r.folded m; x.or y
  | .recur d b st => let x := b.folded m; let y := st.folded fun n => if n = workName then none else m n; { drops := d || x.drops || y.drops, folds := x.folds || y.folds }
  | .project _ q | .call _ _ _ q => let x := q.folded m; { drops := x.drops, folds := x.folds }

/-- 題名: ビューをその場所に置いた計画の事実は、ビューごとの事実から求めたものと同じである

変数:
* `q` — 問い合わせ
* `v` — ビューの名前から、その問い合わせへの対応 -/
theorem Rel.folded_inline : ∀ (q : Rel) (v : String → Option Rel), (q.inline v).folded (fun _ => none) = q.folded fun n => (v n).map (Rel.folded fun _ => none)
  | .scan n, v => by
    show ((v n).getD (.scan n)).folded _ = ((v n).map (Rel.folded fun _ => none)).getD { var := isVariable n }
    cases v n <;> rfl
  | .values .., _ => rfl
  | .filter _ q, v | .project _ q, v | .agg _ _ q, v | .window _ _ _ _ q, v | .unnest _ _ q, v | .distinct q, v | .limit _ _ q, v
  | .call _ _ _ q, v | .rowwise _ _ _ _ q, v | .table _ _ q, v => by simp only [Rel.inline, Rel.folded, Rel.folded_inline q]
  | .join _ _ _ _ l r, v | .union l r, v | .apply _ _ l r, v => by simp only [Rel.inline, Rel.folded, Rel.folded_inline l, Rel.folded_inline r]
  | .recur _ l r, v => by
    simp only [Rel.inline, Rel.folded, ite_self, Rel.folded_inline l, Rel.folded_inline r]
    have e : (fun n => (if n = workName then none else v n).map (Rel.folded fun _ => none)) = fun n => if n = workName then none else (v n).map (Rel.folded fun _ => none) := funext fun n => by
      by_cases h : n = workName <;> simp only [h, ↓reduceIte, Option.map_none]
    rw [e]

/-- 意味: `m` が、どの名前も、FROM の無い 1 行とも、変数を読むだけのものとも言わないこと。ビューをその場所に置いた後は、名前はテーブルだけである。 -/
def NoneOne (m : String → Option Folded) : Prop := ∀ n f, m n = some f → f.one = false ∧ f.var = false

theorem Rel.folded_one {m : String → Option Folded} (hm : NoneOne m) : ∀ q : Rel, (q.folded m).one = q.oneRow
  | .scan n => by
    show ((m n).getD { var := isVariable n }).one = false
    cases h : m n with
    | none => rfl
    | some f => exact (hm n f h).1
  | .values .. | .filter .. | .limit .. | .distinct _ | .join .. | .unnest .. | .agg .. | .window .. | .apply .. | .union .. | .recur .. | .project .. | .call .. | .rowwise .. | .table .. => rfl

theorem Rel.folded_var {m : String → Option Folded} (hm : NoneOne m) : ∀ {q : Rel}, q.ofVariable = false → (q.folded m).var = false
  | .scan n, hq => by
    show ((m n).getD { var := isVariable n }).var = false
    cases h : m n with
    | none => exact hq
    | some f => exact (hm n f h).2
  | .values .., _ | .filter .., _ | .limit .., _ | .distinct _, _ | .join .., _ | .unnest .., _ | .agg .., _ | .window .., _ | .apply .., _ | .union .., _ | .recur .., _ | .project .., _ | .call .., _ | .rowwise .., _ | .table .., _ => rfl

/-- 題名: 計画の中に行を落としうる条件か内部結合があれば、`Folded` も、落としうるとする

変数:
* `m` — 名前についての事実
* `q` — 計画。例: 内部結合の上の条件 -/
theorem Rel.drops_folded {m : String → Option Folded} (hm : NoneOne m) : ∀ {q : Rel}, q.drops = true → (q.folded m).drops = true
  | .scan _, h | .values .., h => by cases h
  | .filter p q, h => Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp_right (Rel.drops_folded hm))
  | .join .., _ | .distinct _, _ | .limit .., _ | .rowwise .., _ => rfl
  | .unnest e outer q, h => by
    have h := Bool.or_eq_true_iff.1 h
    simp only [Rel.folded, Rel.folded_one hm, Bool.or_eq_true]
    rcases h with h | h
    · exact .inl (.inr (Bool.and_eq_true_iff.1 h).2)
    · exact .inr (Rel.drops_folded hm h)
  | .union l r, h => Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp (Rel.drops_folded hm) (Rel.drops_folded hm))
  | .recur _ b st, h => Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp (fun h => Bool.or_eq_true_iff.2 (.inr (Rel.drops_folded hm h))) (Rel.drops_folded fun n f => by
      split
      · exact nofun
      · exact hm n f))
  | .apply _ _ _ q, h => Bool.or_eq_true_iff.2 (.inr (Rel.drops_folded hm (q := q) h))
  | .agg _ _ q, h | .window _ _ _ _ q, h => Bool.or_eq_true_iff.2 (.inr (Rel.drops_folded hm (q := q) h))
  | .project _ q, h | .call _ _ _ q, h | .table _ _ q, h => Rel.drops_folded hm (q := q) h

theorem Rel.Loses.drops {m : String → Option Folded} (hm : NoneOne m) {q : Rel} (h : q.Loses) : (q.folded m).drops = true := by
  cases h with
  | pairs | fills | same | rest | answers | again => rfl
  | value h => simp [Rel.folded, Rel.folded_var hm h]
  | narrowed ha h => exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨_, ha, h.test⟩))
  | framed h => simp [Rel.folded, h.test]
  | restricts i h one =>
    cases q with
    | filter p q => exact Bool.or_eq_true_iff.2 (.inl h)
    | join => rfl
    | unnest e outer q => simp [Rel.folded, Rel.folded_one hm, one e outer q rfl]
    | _ => cases h

/-- 意味: 計画 `a` について分かる事実は、計画 `b` についても分かること。`a` が `b` の中にあるときに使う。 -/
def Folded.Up (a b : Folded) : Prop := (a.drops = true → b.drops = true) ∧ (a.folds = true → b.folds = true)

/-- 題名: 計画の中のどの場所にある計画の事実も、全体の事実に含まれる

変数:
* `q`、`q'` — 全体の計画と、その中の計画。例: 集約と、その下のサブクエリの中の条件
* `s`、`s'` — それぞれの場所
* `b` — 途中に、行を落としうる演算があるか -/
theorem Rel.Within.folded {q q' : Rel} {s s' : Site} {b : Bool} (h : Rel.Within q s q' s' b) :
    ∀ m, NoneOne m → ∃ m', NoneOne m' ∧ (q'.folded m').Up (q.folded m) := by
  induction h with
  | here => exact fun m hm => ⟨m, hm, id, id⟩
  | @input q s x q' s' b hx _ ih =>
    intro m hm
    obtain ⟨m', hm', u⟩ := ih m hm
    refine ⟨m', hm', ?_⟩
    have up : (x.1.folded m).Up (q.folded m) := by
      cases q <;> simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false] at hx
      case join | union => rcases hx with rfl | rfl <;> constructor <;> intro h <;> simp [Rel.folded, Folded.or, h]
      all_goals subst hx; constructor <;> intro h <;> simp [Rel.folded, h]
    exact ⟨up.1 ∘ u.1, up.2 ∘ u.2⟩
  | sub i _ ih =>
    intro m hm
    obtain ⟨m', hm', u⟩ := ih m hm
    exact ⟨m', hm', fun h => Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 (.inr (u.1 h)))), fun h => Bool.or_eq_true_iff.2 (.inl (u.2 h))⟩
  | step i _ ih =>
    intro m hm
    obtain ⟨m', hm', u⟩ := ih (fun n => if n = workName then none else m n) fun n f => by
      dsimp only; split
      · exact nofun
      · exact hm n f
    exact ⟨m', hm', fun h => Bool.or_eq_true_iff.2 (.inr (u.1 h)), fun h => Bool.or_eq_true_iff.2 (.inr (u.2 h))⟩

/-- 意味: ビューごとの `Folded`。新しいものが先。 -/
abbrev ViewFolds := List (String × Folded)

/-- 意味: ビューごとの事実 `ms` を使った、問い合わせの事実。 -/
def Rel.foldedBy (ms : ViewFolds) (q : Rel) : Folded := q.folded fun n => ms.lookup n

/-- 意味: `ms` が、ビュー `vs` の事実であること。 -/
def Views.FoldAs (vs : Views) (ms : ViewFolds) : Prop := ∀ n, ms.lookup n = (vs.lookup n).map (Rel.folded fun _ => none)

theorem Rel.foldedBy_eq {vs : Views} {ms : ViewFolds} (h : vs.FoldAs ms) (q : Rel) : q.foldedBy ms = (vs.plan q).folded fun _ => none := by
  unfold Rel.foldedBy Views.plan
  rw [Rel.folded_inline]
  exact congrArg (Rel.folded · q) (funext h)

theorem Views.FoldAs.cons {vs : Views} {ms : ViewFolds} (h : vs.FoldAs ms) (n : String) (q : Rel) : Views.FoldAs ((n, vs.plan q) :: vs) ((n, q.foldedBy ms) :: ms) := fun m => by
  rw [List.lookup_cons, List.lookup_cons]
  split
  · rw [Rel.foldedBy_eq h]; rfl
  · exact h m

/-- 意味: 計画のどこかで、失敗しうる集約関数か窓関数が、行を落としうる計画の上に立つか、行を除く指定か範囲の付いた呼び出しであること。報告が調べるもの。 -/
def Rel.foldsDropped (q : Rel) : Bool := (q.folded fun _ => none).folds

theorem AggFn.mayFail_of {D : Decls} {a : AggFn} {rows : List Row} (h : ¬ a.Safe D rows) : a.mayFail = true :=
  Bool.not_eq_false _ ▸ fun e => h (AggFn.safe_of e rows)

/-- 題名: 形式モデルの数えない失敗が考えられる計画は、どれも、報告が見つける

変数:
* `q` — ビューを開いた計画。例: 結合の上の `SUM(amount)` -/
theorem Rel.Uncounted.folds {q : Rel} (h : q.Uncounted) : q.foldsDropped = true := by
  obtain ⟨s, f, t, b, hw, hf⟩ := h
  obtain ⟨m, hm, u⟩ := hw.folded (fun _ => none) nofun
  refine u.2 ?_
  rcases hf with hf | ⟨hf, x, hx, g, v, c, hg, hl⟩
  · cases f with
    | agg keys as q =>
      obtain ⟨a, ha, hn, D, rows, hs⟩ := hf
      have := AggFn.mayFail_plain a.fn ▸ AggFn.mayFail_of hs
      exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨a, ha, by simp [this, hn.test]⟩))
    | window part order f args q =>
      obtain ⟨hn, D, rows, hr, hs⟩ := hf
      have : f.mayFail args = true := Bool.not_eq_false _ ▸ fun e => hs (WinFn.safe_of hr (by
        cases f <;> first | exact e | exact (AggFn.mayFail_plain _).trans e))
      simp [Rel.folded, this, hn.test]
    | _ => exact hf.elim
  · obtain ⟨m', hm', w⟩ := hg.folded m hm
    have hd := w.1 (hl.drops hm')
    cases f with
    | agg keys as q =>
      obtain ⟨a, ha, D, rows, hs⟩ := hf
      obtain rfl := List.mem_singleton.1 hx
      exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨a, ha, by simp [AggFn.mayFail_of hs, hd]⟩))
    | window part order f args q =>
      obtain ⟨D, rows, hr, hs⟩ := hf
      obtain rfl := List.mem_singleton.1 hx
      have : f.mayFail args = true := Bool.not_eq_false _ ▸ fun e => hs (WinFn.safe_of hr e)
      simp [Rel.folded, this, hd]
    | table f consts q =>
      obtain rfl := List.mem_singleton.1 hx
      simp [Rel.folded, hd]
    | _ => exact hf.elim

end Flowtract.GoogleSql.Core

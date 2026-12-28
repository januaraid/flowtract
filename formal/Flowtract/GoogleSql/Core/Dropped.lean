import Flowtract.GoogleSql.Core.Check
import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Dropped — aggregates that rows the query drops could make fail

The model computes an aggregate over the rows its own join and conditions keep, not over the others with them. That BigQuery meets no error of an aggregate on rows that are dropped is no statement of the documentation; it was seen in a finite
number of runs (`Core.uncountedErrors`). `Rel.folded` finds the plans where it matters, so that a report names their nodes (`Translate.droppedPremise`): an aggregate or a window function that can fail stands over a condition, a join or a LIMIT.
The test asks the form of the plan only and may name a node where no such failure exists; that a function it leaves out never fails is `AggFn.safe_of` and `PosFn.fits_of`.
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
  | _ => false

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

/-- 意味: 計画についての 2 つの事実。`drops` は、行か、行の組を落としうること（条件、結合、LIMIT、行の無い側を NULL で埋める UNNEST のどれかを含む）。`folds` は、計画のどこかで、失敗しうる集約関数か
窓関数が、行を落としうる計画の上に立つこと。 -/
structure Folded where
  drops : Bool := false
  folds : Bool := false

/-- 意味: 2 つの計画のどちらかについて成り立つ事実。 -/
def Folded.or (a b : Folded) : Folded := ⟨a.drops || b.drops, a.folds || b.folds⟩

/-- 意味: 計画の `Folded`。`m` が答える名前（ビュー）は、その答えを使う。 -/
def Rel.folded (m : String → Option Folded) : Rel → Folded
  | .scan n => (m n).getD {}
  | .values _ _ => {}
  | .filter _ q | .limit _ _ q => ⟨true, (q.folded m).folds⟩
  | .join _ _ _ _ l r => ⟨true, (l.folded m).folds || (r.folded m).folds⟩
  | .unnest _ outer q => ⟨outer || (q.folded m).drops, (q.folded m).folds⟩
  | .agg _ as q => ⟨(q.folded m).drops, (as.any (·.fn.mayFail) && (q.folded m).drops) || (q.folded m).folds⟩
  | .window _ _ f args q => ⟨(q.folded m).drops, (f.mayFail args && (q.folded m).drops) || (q.folded m).folds⟩
  | .apply _ _ sub q => ⟨(q.folded m).drops, (sub.folded m).folds || (q.folded m).folds⟩
  | .union l r => (l.folded m).or (r.folded m)
  | .recur _ b st => (b.folded m).or (st.folded fun n => if n = workName then none else m n)
  | .project _ q | .distinct q | .call _ _ _ q | .rowwise _ _ _ _ q | .table _ _ q => q.folded m

/-- 題名: ビューをその場所に置いた計画の事実は、ビューごとの事実から求めたものと同じである

変数:
* `q` — 問い合わせ
* `v` — ビューの名前から、その問い合わせへの対応 -/
theorem Rel.folded_inline : ∀ (q : Rel) (v : String → Option Rel), (q.inline v).folded (fun _ => none) = q.folded fun n => (v n).map (Rel.folded fun _ => none)
  | .scan n, v => by
    show ((v n).getD (.scan n)).folded _ = ((v n).map (Rel.folded fun _ => none)).getD {}
    cases v n <;> rfl
  | .values .., _ => rfl
  | .filter _ q, v | .project _ q, v | .agg _ _ q, v | .window _ _ _ _ q, v | .unnest _ _ q, v | .distinct q, v | .limit _ _ q, v
  | .call _ _ _ q, v | .rowwise _ _ _ _ q, v | .table _ _ q, v => by simp only [Rel.inline, Rel.folded, Rel.folded_inline q]
  | .join _ _ _ _ l r, v | .union l r, v | .apply _ _ l r, v => by simp only [Rel.inline, Rel.folded, Rel.folded_inline l, Rel.folded_inline r]
  | .recur _ l r, v => by
    simp only [Rel.inline, Rel.folded, ite_self, Rel.folded_inline l, Rel.folded_inline r]
    refine congrArg (fun m => Folded.or _ (Rel.folded m r)) (funext fun n => ?_)
    by_cases h : n = workName <;> simp only [h, ↓reduceIte, Option.map_none]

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

/-- 意味: 計画のどこかで、失敗しうる集約関数か窓関数が、行を落としうる計画（条件、結合、LIMIT、NULL で埋める UNNEST を含むもの）の上に立つこと。 -/
def Rel.foldsDropped (q : Rel) : Bool := (q.folded fun _ => none).folds

end Flowtract.GoogleSql.Core

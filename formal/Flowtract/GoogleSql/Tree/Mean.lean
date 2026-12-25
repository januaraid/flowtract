import Flowtract.GoogleSql.Tree.Value
import Flowtract.GoogleSql.Tree.DocClean

/-!
# Flowtract.GoogleSql.Tree.Mean — the functions a tree is read with

`Tree.Sem` leaves open what a function means (`Meaning`). Here it is filled in: functions of
GoogleSQL by the function table (`Op.value`, the aggregates of the core), functions with a contract
by the answers of the world, any call of the same node giving any of its answers.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Site Callee Contract AggFn WinFn Value Err Res EDen)

/-- 意味: 1 つの値を返す外部呼び出しの結果。失敗は、どれも同じエラー。 -/
def oneRes : Except Err Core.Table → Res
  | .ok [[v]] => .ok v
  | .ok _ => .error .typeMismatch
  | .error _ => .error .external

/-- 意味: 2 つの引数の結果を比べた結果。どちらかがエラーなら、そのエラー。 -/
def Compared (f : Core.Datum → Core.Datum → Option Bool) (r s c : Res) : Prop :=
  (∃ e, r = .error e ∧ c = .error e) ∨ (∃ e, s = .error e ∧ c = .error e) ∨ ∃ v u, r = .ok v ∧ s = .ok u ∧ c = Core.cmp f [v, u]

/-- **What a function defined by others permits**, beside its value on the values of all arguments.

意味: ほかの関数で定義されている関数に、引数の結果の並びに対して許される結果。

* `x BETWEEN a AND b` は `a <= x AND x <= b` と、`x IN (a, b)` は `x = a OR x = b` と定義されている。だから、AND と OR の
  規則が当てはまり、引数の 1 つがエラーでも、残りだけで結果が決まることがある。`x` は 1 度だけ評価する。
* `DATE_SUB(d, INTERVAL n DAY)` を、`-n` 日を足すこととして計算すると、`-n` が INT64 に収まらないとき、`d` が NULL でも
  エラーになりうる。

例: `10 BETWEEN 1 / 0 AND 5` に許される結果は、エラーと FALSE。 -/
def Op.Early (env : Core.Env) : Op → List Res → Res → Prop
  | .between, [x, a, b], res => ∃ c d, Compared Core.leD a x c ∧ Compared Core.leD x b d ∧ Core.OutN false [c, d] res
  | .inList, x :: rs, res => ∃ cs, Core.Each (fun r c => Compared Core.eqD x r c) rs cs ∧ Core.OutN true cs res
  | .dateSub, [_, .ok n], res => ∃ e, Core.Fn.neg.app env [n] = .error e ∧ res = .error e
  | _, _, _ => False

/-- What a function permits beside its value does not depend on the type of the result or the number of arguments. -/
theorem early_called {env : Core.Env} {name : String} {parts : List Int} {safe : Bool} {t : Option Core.SqlType} {n : Nat} {op : Op}
    {rs : List Res} {res : Res} (h : calledOp name parts safe t n = some op) (he : op.Early env rs res) :
    (opOf name parts).bind (·.withSafe safe) = some op := by
  unfold calledOp at h
  obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  rw [h1]
  cases o <;> try exact h2
  simp only [Op.at, Option.map_eq_some_iff] at h2
  obtain ⟨x, -, rfl⟩ := h2
  unfold CallForm.op at he
  (repeat' split at he) <;> exact he.elim

theorem called_early {env : Core.Env} {name : String} {parts : List Int} {safe : Bool} {t : Option Core.SqlType} {n : Nat} {op op' : Op}
    {rs : List Res} {res : Res} (h : calledOp name parts safe t n = some op) (h' : (opOf name parts).bind (·.withSafe safe) = some op')
    (he : op'.Early env rs res) : op' = op := by
  unfold calledOp at h
  rw [h', Option.bind_some] at h
  cases op' <;> first | exact he.elim | exact Option.some.inj h

/-- 意味: 集約関数の値。COUNTIF は TRUE の行の数。LOGICAL_OR と LOGICAL_AND は、FALSE < TRUE の順での最大値と
最小値。ほかは、中核の集約関数。 -/
def AggOp.den (w : World) (s : Site) (sh : Core.Shuffle Core.Row) (rows : List (List Value)) : AggOp → EDen
  | .countIf => Core.sizeDen .count (rows.filter fun r => r.headD none = some (.bool true)).length
  | .countStar => AggFn.countStar.run w s sh rows
  | .count => AggFn.count.run w s sh rows
  | .sum => AggFn.sum.run w s sh rows
  | .min | .all => AggFn.min.run w s sh rows
  | .max | .any => AggFn.max.run w s sh rows
  | .anyValue => AggFn.anyValue.run w s sh rows
  | .arrayAgg => AggFn.arrayAgg.run w s sh rows

/-- 意味: 宣言した契約と世界 `w` の下での、関数の意味。外部の関数の答えは、`node` の中のどこかの呼び出しの答え。 -/
def meaning (D : Decls) (w : World) (node : String) : Meaning where
  scalar f parts t vs res := match scalarCallee D f with
    | some c => ∃ s : Site, s.node = node ∧ res = oneRes (w.ext s c ⟨[], [vs]⟩)
    | none => ∃ op, calledOp f.name parts f.safe t.sql? vs.length = some op ∧ res = op.value w.env vs
  form f parts rs res := scalarCallee D f = none ∧ ∃ op, ((opOf f.name parts).bind (·.withSafe f.safe)) = some op ∧ op.Early w.env rs res
  cast a t safe v res := if a = t then res = .ok v else ∃ f, castOf a t = some f ∧ res = (castOp safe f).value w.env [v]
  agg f _ rows res := ∃ (s : Site) (sh : Core.Shuffle Core.Row), s.node = node ∧ match D.extern? f.name f.sig.context with
    | some c => (AggFn.run w s sh rows (.ext c.callee [])).Out res
    | none => ∃ op, aggOf f.name = some op ∧ (op.den w s sh rows).Out res
  win f _ rows res := ∃ (s : Site) (sh : Core.Shuffle Core.Row) (fn : WinFn), s.node = node ∧
    (match D.extern? f.name f.sig.context with
      | some c => fn = .ext c.callee []
      | none => ∃ op, winOf f.name = some op ∧ fn = match op with | .rowNumber => .rowNumber | .lag => .lag | .lead => .lead) ∧
    ((∃ i < rows.length, ∃ e ∈ (fn.run w s sh rows i).errs, res = .error e) ∨
      ((∀ i < rows.length, (fn.run w s sh rows i).ok = true) ∧ res = .ok ((List.range rows.length).map fun i => (fn.run w s sh rows i).val)))
  apart f := f.name ∉ lazyNames ∧ (scalarCallee D f).isSome = true
  tvf n context resolved args res := ∃ (s : Site) (c : Contract) (consts : Core.Row) (rows : List (List Value)),
    s.node = node ∧ D.extern? n context c.callee.model = some c ∧ Given D args = some (consts, c.callee.model, some rows) ∧
    match c.form with
      | .table _ _ => res = (w.ext s c.callee ⟨consts, rows⟩).mapError fun _ => .external
      | .rowwise _ _ => ∃ p is, c.placement = some p ∧ positions (relationNames resolved) c.inputs = some is ∧
          ∃ out : List (Except Err Core.Table), Core.Each (fun r a => ∃ s' : Site, s'.node = node ∧ a = w.ext s' c.callee ⟨consts, [Core.Den.argRow is r]⟩) rows out ∧
          ((∃ e, Except.error e ∈ out ∧ res = .error .external) ∨
            ∃ ts : List Core.Table, out = ts.map .ok ∧ res = .ok (List.zipWith (fun r t => t.map (placed p r)) rows ts).flatten)
      | _ => False
where
  /-- The constants, the model and the table of a call. -/
  Given (D : Decls) : List ArgVal → Option (Core.Row × Option String × Option (List (List Value)))
    | [] => some ([], none, none)
    | .scalar v :: as => (Given D as).map fun x => (v :: x.1, x.2)
    | .model n i :: as => (Given D as).bind fun x => if x.2.1.isSome then none else (D.model? n i).map fun m => (x.1, some m, x.2.2)
    | .relation rows :: as => (Given D as).bind fun x => if x.2.2.isSome then none else some (x.1, x.2.1, some rows)

end Flowtract.GoogleSql.Tree

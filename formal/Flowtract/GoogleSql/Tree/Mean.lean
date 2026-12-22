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
  scalar f parts _ vs res := match scalarCallee D f with
    | some c => ∃ s : Site, s.node = node ∧ res = oneRes (w.ext s c ⟨[], [vs]⟩)
    | none => ∃ op, ((opOf f.name parts).bind (·.withSafe f.safe)) = some op ∧ res = op.value w.env vs
  cast a t _ v res := if a = .simple "INT64" ∧ t = .simple "DOUBLE" then res = Core.Fn.toFloat.app w.env [v] else a = t ∧ res = .ok v
  agg f _ rows res := ∃ (s : Site) (sh : Core.Shuffle Core.Row), s.node = node ∧ match D.extern? f.name f.sig.context with
    | some c => (AggFn.run w s sh rows (.ext c.callee [])).Out res
    | none => ∃ op, aggOf f.name = some op ∧ (op.den w s sh rows).Out res
  win f _ rows res := ∃ (s : Site) (sh : Core.Shuffle Core.Row) (fn : WinFn), s.node = node ∧
    (match D.extern? f.name f.sig.context with
      | some c => fn = .ext c.callee []
      | none => ∃ op, winOf f.name = some op ∧ fn = match op with | .rowNumber => .rowNumber | .lag => .lag | .lead => .lead) ∧
    ((∃ i < rows.length, ∃ e ∈ (fn.run w s sh rows i).errs, res = .error e) ∨
      ((∀ i < rows.length, (fn.run w s sh rows i).ok = true) ∧ res = .ok ((List.range rows.length).map fun i => (fn.run w s sh rows i).val)))
  tvf n context args res := ∃ (s : Site) (c : Contract) (consts : Core.Row) (rows : List (List Value)),
    s.node = node ∧ D.extern? n context c.callee.model = some c ∧ Given D args = some (consts, c.callee.model, some rows) ∧
    match c.form with
      | .table _ _ => res = (w.ext s c.callee ⟨consts, rows⟩).mapError fun _ => .external
      | .rowwise _ _ => ∃ out : List (Except Err Core.Table), Core.Each (fun r a => ∃ s' : Site, s'.node = node ∧ a = w.ext s' c.callee ⟨consts, [r]⟩) rows out ∧
          ((∃ e, Except.error e ∈ out ∧ res = .error .external) ∨
            ∃ ts : List Core.Table, out = ts.map .ok ∧ res = .ok (List.zipWith (fun r t => t.map (r ++ ·)) rows ts).flatten)
      | _ => False
where
  /-- The constants, the model and the table of a call. -/
  Given (D : Decls) : List ArgVal → Option (Core.Row × Option String × Option (List (List Value)))
    | [] => some ([], none, none)
    | .scalar v :: as => (Given D as).map fun x => (v :: x.1, x.2)
    | .model n i :: as => (Given D as).bind fun x => if x.2.1.isSome then none else (D.model? n i).map fun m => (x.1, some m, x.2.2)
    | .relation rows :: as => (Given D as).bind fun x => if x.2.2.isSome then none else some (x.1, x.2.1, some rows)

end Flowtract.GoogleSql.Tree

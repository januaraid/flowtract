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
def Compared (f : List Value → Except Err Value) (r s c : Res) : Prop :=
  (∃ e, r = .error e ∧ c = .error e) ∨ (∃ e, s = .error e ∧ c = .error e) ∨ ∃ v u, r = .ok v ∧ s = .ok u ∧ c = f [v, u]

/-- **What a function defined by others permits**, beside its value on the values of all arguments.

意味: ほかの関数で定義されている関数に、引数の結果の並びに対して許される結果。

* `x BETWEEN a AND b` は `a <= x AND x <= b` と、`x IN (a, b)` は `x = a OR x = b` と定義されている。だから、AND と OR の
  規則が当てはまり、引数の 1 つがエラーでも、残りだけで結果が決まることがある。`x` は 1 度だけ評価する。
* `DATE_SUB(d, INTERVAL n DAY)` を、`-n` 日を足すこととして計算すると、`-n` が INT64 に収まらないとき、`d` が NULL でも
  エラーになりうる。

例: `10 BETWEEN 1 / 0 AND 5` に許される結果は、エラーと FALSE。 -/
def Op.Early (env : Core.Env) : Op → List Res → Res → Prop
  | .between, [x, a, b], res => ∃ c d, Compared (Core.cmp Core.leD) a x c ∧ Compared (Core.cmp Core.leD) x b d ∧ Core.OutN false [c, d] res
  | .inList, x :: rs, res => ∃ cs, Core.Each (fun r c => Compared Core.equal x r c) rs cs ∧ Core.OutN true cs res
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

theorem calledFor_early {env : Core.Env} {f : Fn} {parts : List Int} {t : Option Core.SqlType} {n : Nat} {op : Op}
    {rs : List Res} {res : Res} (h : calledFor f parts t n = some op) (he : op.Early env rs res) :
    typedOf f = none ∧ (opOf f.name parts).bind (·.withSafe f.safe) = some op := by
  unfold calledFor at h
  split at h
  · cases h; unfold castOp at he; split at he <;> exact he.elim
  · exact ⟨‹_›, early_called h he⟩

theorem called_early_for {env : Core.Env} {f : Fn} {parts : List Int} {t : Option Core.SqlType} {n : Nat} {op op' : Op}
    {rs : List Res} {res : Res} (h : calledFor f parts t n = some op) (hn : typedOf f = none)
    (h' : (opOf f.name parts).bind (·.withSafe f.safe) = some op') (he : op'.Early env rs res) : op' = op := by
  simp only [calledFor, hn] at h
  exact called_early h h' he

/-- 意味: 宣言した契約と世界 `w` の下での、関数の意味。外部の関数の答えは、`node` の中のどこかの呼び出しの答え。
呼び出すたびに新しい値を返す関数の答えは、返しうる値のどれか。 -/
def meaning (D : Decls) (w : World) (node : String) : Meaning where
  scalar f parts t vs res := match scalarCallee D f with
    | some c => ∃ s : Site, s.node = node ∧ res = oneRes (w.ext s c ⟨[], [vs]⟩)
    | none => match freshOf f.name with
      | some g => ∃ v, g.Allows v = true ∧ res = .ok v
      | none => ∃ op, calledFor f parts t.sql? vs.length = some op ∧ res = op.value w.env vs
  form f parts rs res := scalarCallee D f = none ∧ freshOf f.name = none ∧ typedOf f = none ∧ ∃ op, ((opOf f.name parts).bind (·.withSafe f.safe)) = some op ∧ op.Early w.env rs res
  cast a t safe v res := if a = t then res = .ok v else ∃ f, castOf a t safe = some f ∧ res = (castOp safe f).value w.env [v]
  agg f t rows res := ∃ (s : Site) (sh : Core.Shuffle Core.Row), s.node = node ∧ match D.extern? f.name f.sig with
    | some c => (AggFn.run w s sh.still rows (.ext c.callee [])).Out res
    | none => ∃ a, t.sql?.bind (aggOf f.name) = some a ∧ (a.run w s sh.still rows).Out res
  win f _ rows res := ∃ (s : Site) (sh : Core.Shuffle Core.Row) (fn : WinFn), s.node = node ∧
    (∃ c, D.extern? f.name f.sig = some c ∧ fn = .ext c.callee []) ∧
    ((∃ i < rows.length, ∃ e ∈ (fn.run w s sh rows i).errs, res = .error e) ∨
      ((∀ i < rows.length, (fn.run w s sh rows i).ok = true) ∧ res = .ok ((List.range rows.length).map fun i => (fn.run w s sh rows i).val)))
  pos f t nulls s res := D.extern? f.name f.sig = none ∧
    ∃ (p : Core.PosFn) (v : Value), t.sql?.bind (posOf f.name · nulls) = some p ∧ (p.run v s).Out res
  apart f := f.name ∉ lazyNames ∧ (scalarCallee D f).isSome = true
  tvf n sig resolved args res := match (if args.any (·.value?.isSome) then rowContract? D.externs n sig else none) with
    | some c => Answered D w node n sig.withoutValues (withRow c resolved) (asRow args) res
    | none => Answered D w node n sig resolved args res
where
  /-- What the contract a call fits permits. -/
  Answered (D : Decls) (w : World) (node n : String) (sig : Sig) (resolved : List Kept) (args : List ArgVal) (res : Except Err (List (List Value))) : Prop := ∃ (s : Site) (c : Contract) (consts : Core.Row) (tables : List (List (List Value))) (rows : List (List Value)),
    s.node = node ∧ D.tvf? n sig c.callee.model resolved consts = some c ∧ Given D args = some (consts, c.callee.model, tables) ∧
    (∃ united, c.form.handed tables = some united ∧ rows.Perm united) ∧
    match c.form with
      | .rowwise _ _ => ∃ p is, some c.place = some p ∧ positions (relationNames resolved) c.inputs = some is ∧
          ∃ out : List (Except Err Core.Table), Core.Each (fun r a => ∃ s' : Site, s'.node = node ∧ a = w.ext s' c.callee ⟨givenOf consts, [Core.Den.argRow is r]⟩) rows out ∧
          ((∃ e, Except.error e ∈ out ∧ res = .error .external) ∨
            ∃ ts : List Core.Table, out = ts.map .ok ∧ res = .ok (List.zipWith (fun r t => t.map (placed p r)) rows ts).flatten)
      | f => f.whole?.isSome = true ∧ res = (w.ext s c.callee ⟨givenOf consts, rows⟩).mapError fun _ => .external
  /-- The constants, the model and the tables of a call. -/
  Given (D : Decls) : List ArgVal → Option (Core.Row × Option String × List (List (List Value)))
    | [] => some ([], none, [])
    | .scalar v :: as => (Given D as).map fun x => (v :: x.1, x.2)
    | .model n i :: as => (Given D as).bind fun x => if x.2.1.isSome then none else (D.model? n i).map fun m => (x.1, some m, x.2.2)
    | .relation rows :: as => (Given D as).map fun x => (x.1, x.2.1, rows :: x.2.2)

instance meaning_whole (D : Decls) (w : World) (node : String) : (meaning D w node).Whole := ⟨fun _ _ h => h⟩

/-- A contract that takes the values as a row answers no call that still has values as constants. -/
theorem rowContract_none {D : Decls} {n : String} {sig : Sig} {c c' : Contract} {m : Option String} {rs : List Kept} {vs : Core.Row}
    (h : D.tvf? n sig m rs vs = some c) (h' : rowContract? D.externs n sig = some c') : vs = [] := by
  obtain ⟨e, he, -, ht, -⟩ := D.tvf_only h
  simp only [Extern.takes, Bool.and_eq_true, decide_eq_true_eq] at ht
  unfold rowContract? at h'
  split at h'
  · rename_i e' hf
    have : e = e' := List.mem_singleton.1 (hf ▸ List.mem_filter.2 ⟨he, by simp [ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.2]⟩)
    subst this
    split at h'
    · rename_i hg
      have h1 := ht.1.1.1.1.1.1.2.2
      rw [hg.1] at h1
      exact List.map_eq_nil_iff.1 h1.symm
    · cases h'
  · cases h'

theorem given_values {D : Decls} : ∀ {ags : List ArgVal} {vs : Core.Row} {m : Option String} {us : List (List (List Value))},
    meaning.Given D ags = some (vs, m, us) → ags.filterMap (·.value?) = vs
  | [], _, _, _, h => by cases h; rfl
  | .scalar v :: as, _, _, _, h => by
    simp only [meaning.Given, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, m, u⟩, h1, h2⟩ := h
    cases h2
    rw [List.filterMap_cons]; simpa only [ArgVal.value?, List.cons.injEq, true_and] using given_values h1
  | .model n i :: as, _, _, _, h => by
    simp only [meaning.Given, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, m, u⟩, h1, h2⟩ := h
    split at h2
    · cases h2
    · obtain ⟨m', -, h3⟩ := Option.map_eq_some_iff.1 h2
      cases h3
      rw [List.filterMap_cons]; simpa only [ArgVal.value?, List.cons.injEq, true_and] using given_values h1
  | .relation r :: as, _, _, _, h => by
    simp only [meaning.Given, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, m, u⟩, h1, h2⟩ := h
    cases h2
    rw [List.filterMap_cons]; simpa only [ArgVal.value?, List.cons.injEq, true_and] using given_values h1

theorem tvf_plain {D : Decls} {w : World} {node n : String} {sig : Sig} {rs : List Kept} {ags : List ArgVal} {res : Except Err (List (List Value))}
    (h : ags.filterMap (·.value?) = []) : (meaning D w node).tvf n sig rs ags res ↔ meaning.Answered D w node n sig rs ags res := by
  have : (ags.any fun a => a.value?.isSome) = false := by
    rw [List.any_eq_false]
    intro a ha
    simp [List.filterMap_eq_nil_iff.1 h a ha]
  simp only [meaning, this, Bool.false_eq_true, ite_false]

/-- For a call whose constants a contract fits, nothing is handed over as a row. -/
theorem tvf_answered {D : Decls} {w : World} {node n : String} {sig : Sig} {rs : List Kept} {ags : List ArgVal} {c : Contract} {m m' : Option String} {vs : Core.Row}
    {us : List (List (List Value))} {res : Except Err (List (List Value))} (h : D.tvf? n sig m rs vs = some c) (hg : meaning.Given D ags = some (vs, m', us)) :
    (meaning D w node).tvf n sig rs ags res ↔ meaning.Answered D w node n sig rs ags res := by
  cases h1 : rowContract? D.externs n sig with
  | none => simp only [meaning, h1, ite_self]
  | some c' => exact tvf_plain ((given_values hg).trans (rowContract_none h h1))

/-- What is computed apart from an expression in this meaning is a call that a contract answers (`Env.outside` of `Decls.env`). -/
theorem apart_outside {D : Decls} {w : World} {node : String} {f : Fn} (h : (meaning D w node).apart f) : (D.extern? f.name f.sig).isSome = true := by
  have h := h.2
  unfold scalarCallee at h
  cases he : D.extern? f.name f.sig with
  | none => rw [he] at h; exact absurd h (by simp)
  | some => rfl

end Flowtract.GoogleSql.Tree

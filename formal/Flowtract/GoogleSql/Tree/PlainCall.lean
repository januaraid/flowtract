import Flowtract.GoogleSql.Tree.Plain
import Flowtract.GoogleSql.Tree.PlainSet
import Flowtract.GoogleSql.Tree.Same

/-!
# Flowtract.GoogleSql.Tree.PlainCall — the calls `Tree.Plain` writes

The meaning of a call of one of the functions `Tree.Plain` uses, as a fact about its arguments only.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)

theorem Expr.Same.same {M : Meaning} {x : Ctx} (a : Expr) : Expr.Same M x x a a := ⟨rfl, rfl, fun _ _ _ => .rfl, fun _ _ _ => .rfl⟩
theorem Scan.Same.same {M : Meaning} {x : Ctx} (s : Scan) : Scan.Same M x x s s := ⟨rfl, fun _ _ => .rfl⟩

theorem each_self {α : Type} {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) → Each R l l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (.head _), each_self fun _ hm => h _ (.tail _ hm)⟩

/-- 意味: 関数 `f` の呼び出しが、いつも `op` を計算すること。契約の名前が重ならず、引数に日付の部分を取らない。 -/
structure Leaf (D : Decls) (f : Fn) (op : Core.Fn) : Prop where
  free : scalarCallee D f = none
  untyped : typedOf f = none
  eager : f.name ∉ lazyNames
  fixed : freshOf f.name = none
  safe : f.safe = false
  parts : partsOf f.name = [[]]
  op : opOf f.name [] = some (.fn op)

variable {D : Decls} {w : World} {node : String} {x : Ctx} {o r : Asn}

theorem leaf_of {f : Fn} (h : Extern.leaves D.externs f = true) : scalarCallee D f = none := by rw [scalarCallee, leaves_none h]; rfl

set_option maxRecDepth 8000 in
theorem Leaf.same (h : Extern.leaves D.externs (builtin "$is_not_distinct_from") = true) :
    Leaf D (builtin "$is_not_distinct_from") (.lib (.other (.distinct true))) :=
  ⟨leaf_of h, by rfl, by decide, by decide +kernel, rfl, by decide +kernel, by rfl⟩

set_option maxRecDepth 8000 in
theorem Leaf.isNull (h : Extern.leaves D.externs (builtin "$is_null") = true) : Leaf D (builtin "$is_null") .isNull :=
  ⟨leaf_of h, by rfl, by decide, by decide +kernel, rfl, by decide +kernel, by rfl⟩

set_option maxRecDepth 8000 in
theorem Leaf.less (h : Extern.leaves D.externs (builtin "$less") = true) : Leaf D (builtin "$less") .lt :=
  ⟨leaf_of h, by rfl, by decide, by decide +kernel, rfl, by decide +kernel, by rfl⟩

set_option maxRecDepth 8000 in
theorem Leaf.makeArray (h : Extern.leaves D.externs (builtin "$make_array") = true) : Leaf D (builtin "$make_array") (.lib (.arr .make)) :=
  ⟨leaf_of h, by rfl, by decide, by decide +kernel, rfl, by decide +kernel, by rfl⟩

theorem leaf_ev {f : Fn} {op : Core.Fn} (k : Leaf D f op) {t : Ty} {as : List Expr} {res} (h : Expr.Ev (meaning D w node) x o r (.call f t as) res) :
    (∃ vs, Exprs.Ev (meaning D w node) x o r (valueArgs as) (.ok vs) ∧ res = op.app w.env vs) ∨
      ∃ e, res = .error e ∧ Exprs.Ev (meaning D w node) x o r (valueArgs as) (.error e) := by
  cases h with
  | call _ h1 h2 =>
    simp only [meaning, k.free, k.fixed] at h2
    obtain ⟨op', h3, h4⟩ := h2
    simp only [calledFor, k.untyped, calledOp] at h3
    obtain ⟨o1, h5, h6⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨o2, h7, h8⟩ := Option.bind_eq_some_iff.1 h5
    have hp := mem_partsOf.2 (show (opOf f.name (as.filterMap partOf)).isSome = true by rw [h7]; rfl)
    rw [k.parts, List.mem_singleton] at hp
    rw [hp, k.op] at h7
    cases h7
    rw [k.safe] at h8
    cases h8
    cases h6
    exact .inl ⟨_, h1, h4⟩
  | callErr _ h1 => exact .inr ⟨_, rfl, h1⟩
  | callForm _ _ h2 =>
    obtain ⟨-, -, -, op', h3, h4⟩ := h2
    obtain ⟨o2, h7, h8⟩ := Option.bind_eq_some_iff.1 h3
    have hp := mem_partsOf.2 (show (opOf f.name (as.filterMap partOf)).isSome = true by rw [h7]; rfl)
    rw [k.parts, List.mem_singleton] at hp
    rw [hp, k.op] at h7
    cases h7
    rw [k.safe] at h8
    cases h8
    exact h4.elim
  | conn h _ _ => exact absurd (by rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> (first | unfold isAnd at h | unfold isOr at h) <;> rw [h] <;> decide) k.eager
  | connBad h _ _ _ => exact absurd (by rcases h with h | h <;> (first | unfold isAnd at h | unfold isOr at h) <;> rw [h] <;> decide) k.eager
  | ifTrue h _ _ | ifElse h _ _ _ | ifErr h _ | ifBad h _ _ | caseNo h _ | caseWith h _ _ | caseErr h _ => exact absurd (by rw [h]; decide) k.eager
  | first h _ => exact absurd (by rcases h with h | h <;> rw [h] <;> decide) k.eager
  | early h _ _ _ => exact absurd h k.eager

theorem leaf_ok {f : Fn} {op : Core.Fn} (k : Leaf D f op) {t : Ty} {as : List Expr} (hp : as.filterMap partOf = []) {vs : List Value}
    (h : Exprs.Ev (meaning D w node) x o r (valueArgs as) (.ok vs)) : Expr.Ev (meaning D w node) x o r (.call f t as) (op.app w.env vs) := by
  refine .call k.eager h ?_
  simp only [meaning, k.free, k.fixed, hp]
  exact ⟨.fn op, by simp only [calledFor, k.untyped, calledOp]; rw [k.op, k.safe]; rfl, rfl⟩

end Flowtract.GoogleSql.Tree

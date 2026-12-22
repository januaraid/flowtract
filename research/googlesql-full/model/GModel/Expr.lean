import GModel.Fn

/-!
# Expressions: one value and a set of possible errors

The meaning of an expression on a row is `EDen`: **the value it has when it succeeds, and
the errors it may give**. Both are computed. Freedom of the engine is in the second part:

* every argument of an ordinary call may give its error;
* AND and OR: an error of an operand may always surface, and need not when the other
  operand decides the result or is NULL (the rule `Conn.Out` of the product);
* IF and the forms made from it: only the condition and the chosen branch can fail. The
  documentation of the conditional expressions guarantees that errors of branches that are
  not chosen are ignored;
* `SAFE.f(args)`: an error of `f` itself becomes NULL, an error of an argument stays.

A subquery is not an expression here (see `GModel.Rel`), so expressions and relations are
not mutually recursive.
-/

namespace GModel

inductive Expr where
  | col (i : Nat)
  | lit (v : Val)
  | call (f : Fn) (args : List Expr)
  | safe (f : Fn) (args : List Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | ite (c a b : Expr)
  /-- IFNULL(a, b), COALESCE with two arguments: `a` is evaluated once. -/
  | ifNull (a b : Expr)

structure EDen where
  /-- The value, if the evaluation succeeds. NULL where `ok` is false. -/
  val : Val
  /-- There is a successful evaluation. -/
  ok : Bool
  /-- The errors the evaluation may give. -/
  errs : List Err
  deriving DecidableEq

def EDen.pure (v : Val) : EDen := ⟨v, true, []⟩

/-- The call of a function on argument results. -/
def EDen.ofRes (errs : List Err) (ok : Bool) (r : Except Err Val) : EDen :=
  if ok then
    match r with
    | .ok v => ⟨v, true, errs⟩
    | .error e => ⟨.null, false, errs ++ [e]⟩
  else ⟨.null, false, errs⟩

def EDen.call (f : List Val → Except Err Val) (as : List EDen) : EDen :=
  .ofRes (as.flatMap (·.errs)) (as.all (·.ok)) (f (as.map (·.val)))

/-- An error of the function itself is NULL. -/
def EDen.safeCall (f : List Val → Except Err Val) (as : List EDen) : EDen :=
  .call (fun vs => .ok ((f vs).toOption.getD .null)) as

/-- AND (`abs = false`) and OR (`abs = true`); `abs` is the value that decides alone. -/
def EDen.conn (abs : Bool) (a b : EDen) : EDen :=
  let mism := if a.val.isBoolish && b.val.isBoolish then [] else [Err.typeMismatch]
  let val : Val :=
    if a.val = .bool abs ∨ b.val = .bool abs then .bool abs
    else if a.val = .null ∨ b.val = .null then .null
    else .bool !abs
  let ok := mism.isEmpty && ((a.ok && b.ok) ||
    (a.ok && (a.val = .bool abs ∨ a.val = .null)) || (b.ok && (b.val = .bool abs ∨ b.val = .null)))
  ⟨if ok then val else .null, ok, a.errs ++ b.errs ++ mism⟩

def EDen.ite (c a b : EDen) : EDen :=
  if !c.ok then ⟨.null, false, c.errs⟩
  else if !c.val.isBoolish then ⟨.null, false, c.errs ++ [.typeMismatch]⟩
  else if c.val.isTrue then ⟨a.val, a.ok, c.errs ++ a.errs⟩
  else ⟨b.val, b.ok, c.errs ++ b.errs⟩

def EDen.ifNull (a b : EDen) : EDen :=
  if !a.ok then a
  else if a.val = .null then ⟨b.val, b.ok, a.errs ++ b.errs⟩
  else a

mutual
/-- The meaning of an expression on a row. -/
def Expr.den (w : World) (r : Row) : Expr → EDen
  | .col i =>
    match r[i]? with
    | some v => .pure v
    | none => ⟨.null, false, [.unknownColumn]⟩
  | .lit v => .pure v
  | .call f as => .call (f.app w) (Expr.denList w r as)
  | .safe f as => .safeCall (f.app w) (Expr.denList w r as)
  | .and a b => .conn false (a.den w r) (b.den w r)
  | .or a b => .conn true (a.den w r) (b.den w r)
  | .ite c a b => .ite (c.den w r) (a.den w r) (b.den w r)
  | .ifNull a b => .ifNull (a.den w r) (b.den w r)
def Expr.denList (w : World) (r : Row) : List Expr → List EDen
  | [] => []
  | a :: as => a.den w r :: Expr.denList w r as
end

/-! ## No possible error means success -/

def EDen.Good (d : EDen) : Prop := d.errs = [] → d.ok = true

theorem EDen.call_good (f : List Val → Except Err Val) {as : List EDen}
    (h : ∀ a ∈ as, a.Good) : (EDen.call f as).Good := by
  intro he
  unfold EDen.call EDen.ofRes at he ⊢
  by_cases hok : as.all (·.ok) = true
  · simp only [hok, ↓reduceIte] at he ⊢
    split at he <;> rename_i hr <;> simp_all
  · simp only [hok, Bool.false_eq_true, ↓reduceIte] at he
    refine absurd (List.all_eq_true.2 fun a ha => h a ha ?_) hok
    exact List.flatMap_eq_nil_iff.1 he a ha

theorem EDen.conn_good (abs : Bool) {a b : EDen} (ha : a.Good) (hb : b.Good) :
    (EDen.conn abs a b).Good := by
  intro he
  simp only [EDen.conn, List.append_eq_nil_iff] at he ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  rw [h3, ha h1, hb h2]
  rfl

theorem EDen.ite_good {c a b : EDen} (hc : c.Good) (ha : a.Good) (hb : b.Good) :
    (EDen.ite c a b).Good := by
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
  · by_cases hn : a.val = .null
    · intro h; simp_all
    · intro h; simp_all

mutual
/-- **Progress**: an expression without possible errors succeeds. -/
theorem Expr.den_good (w : World) (r : Row) : ∀ e : Expr, (e.den w r).Good
  | .col i => by
    unfold Expr.den
    split
    · exact fun _ => rfl
    · exact fun h => nomatch h
  | .lit _ => fun _ => rfl
  | .call f as => by
    unfold Expr.den; exact EDen.call_good _ (Expr.denList_good w r as)
  | .safe f as => by
    unfold Expr.den; exact EDen.call_good _ (Expr.denList_good w r as)
  | .and a b => by
    unfold Expr.den; exact EDen.conn_good _ (a.den_good w r) (b.den_good w r)
  | .or a b => by
    unfold Expr.den; exact EDen.conn_good _ (a.den_good w r) (b.den_good w r)
  | .ite c a b => by
    unfold Expr.den; exact EDen.ite_good (c.den_good w r) (a.den_good w r) (b.den_good w r)
  | .ifNull a b => by
    unfold Expr.den; exact EDen.ifNull_good (a.den_good w r) (b.den_good w r)
theorem Expr.denList_good (w : World) (r : Row) : ∀ es : List Expr, ∀ a ∈ Expr.denList w r es, a.Good
  | [], _, h => by simp [Expr.denList] at h
  | e :: es, a, h => by
    simp only [Expr.denList, List.mem_cons] at h
    rcases h with rfl | h
    · exact e.den_good w r
    · exact Expr.denList_good w r es a h
end

end GModel

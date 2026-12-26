import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Fixed — expressions that can fail only in a part that reads no column

`DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)` can fail, so a condition such as `d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)` is not static. But it reads no
column: it has one value in the whole run, and that this one value is no failure is all there is to show (`Expr.fixed_errs`, `exprsSafe_fixed`).
-/

namespace Flowtract.GoogleSql.Core

mutual
/-- 意味: 式が、行の列を読まないこと。値は、どの行でも同じである。 -/
def Expr.closed : Expr → Bool
  | .col _ | .outer _ => false
  | .lit _ _ => true
  | .call _ as | .safe _ as | .conn _ as => Expr.closedAll as
  | .ite c a b => c.closed && a.closed && b.closed
  | .ifNull a b => a.closed && b.closed
def Expr.closedAll : List Expr → Bool
  | [] => true
  | e :: es => e.closed && Expr.closedAll es
end

mutual
/-- 意味: 式のうち、失敗しうるのに列を読まない、最も外側の部分。例: `d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)` では `DATE_SUB(…)`。 -/
def Expr.fixed (e : Expr) : List Expr :=
  if e.static then [] else if e.closed then [e] else match e with
    | .col _ | .outer _ | .lit _ _ => []
    | .call _ as | .safe _ as | .conn _ as => Expr.fixedAll as
    | .ite c a b => c.fixed ++ (a.fixed ++ b.fixed)
    | .ifNull a b => a.fixed ++ b.fixed
def Expr.fixedAll : List Expr → List Expr
  | [] => []
  | e :: es => e.fixed ++ Expr.fixedAll es
end

mutual
/-- 意味: 式の、失敗しうる部分が、どれも列を読まないこと（`Expr.fixed`）。 -/
def Expr.mild (e : Expr) : Bool :=
  e.static || e.closed || match e with
    | .col _ | .outer _ | .lit _ _ => true
    | .call f as => f.static && Expr.mildAll as
    | .safe _ as | .conn _ as => Expr.mildAll as
    | .ite c a b => c.mild && a.mild && b.mild
    | .ifNull a b => a.mild && b.mild
def Expr.mildAll : List Expr → Bool
  | [] => true
  | e :: es => e.mild && Expr.mildAll es
end

mutual
/-- 列を読まない式の値は、どの行でも同じである。 -/
theorem Expr.eval_closed (env : Env) (o c : Cells) : ∀ e : Expr, e.closed = true → e.eval env o c = e.eval env [] []
  | .col _, h | .outer _, h => by simp [Expr.closed] at h
  | .lit _ _, _ => by unfold Expr.eval; rfl
  | .call _ as, h | .safe _ as, h | .conn _ as, h => by
    unfold Expr.closed at h; unfold Expr.eval; rw [Expr.evalList_closed env o c as h]
  | .ite q a b, h => by
    simp only [Expr.closed, Bool.and_eq_true] at h
    unfold Expr.eval; rw [q.eval_closed env o c h.1.1, a.eval_closed env o c h.1.2, b.eval_closed env o c h.2]
  | .ifNull a b, h => by
    simp only [Expr.closed, Bool.and_eq_true] at h
    unfold Expr.eval; rw [a.eval_closed env o c h.1, b.eval_closed env o c h.2]
theorem Expr.evalList_closed (env : Env) (o c : Cells) : ∀ es : List Expr, Expr.closedAll es = true →
    Expr.evalList env o c es = Expr.evalList env [] [] es
  | [], _ => by simp only [Expr.evalList]
  | e :: es, h => by
    simp only [Expr.closedAll, Bool.and_eq_true] at h
    simp only [Expr.evalList]; rw [e.eval_closed env o c h.1, Expr.evalList_closed env o c es h.2]
end

/-- What the two short ways of `Expr.mild` say; the rest is about the parts. -/
private theorem fixed_split {env : Env} {os ts : List SqlType} {o c : Cells} {e : Expr} {t : SqlType} {rest : Bool} {parts : List Expr}
    (ho : CellsTyped o os) (hc : CellsTyped c ts) (ht : e.type? os ts = some t) (hm : (e.static || e.closed || rest) = true)
    (hf : ∀ k ∈ (if e.static then [] else if e.closed then [e] else parts), (k.eval env [] []).errs = [])
    (go : rest = true → (∀ k ∈ parts, (k.eval env [] []).errs = []) → SizeOnly (e.eval env o c).errs) : SizeOnly (e.eval env o c).errs := by
  by_cases h1 : e.static = true
  · exact e.static_errs env ho hc ht h1
  · by_cases h2 : e.closed = true
    · rw [e.eval_closed env o c h2, hf e (by simp [h1, h2])]; exact .nil
    · simp only [h1, h2, Bool.false_or] at hm hf
      exact go hm (by simpa using hf)

mutual
/-- 題名: 失敗しうる部分が列を読まない式は、その部分が失敗しなければ、型の合うどの行でも失敗しない（大きさが INT64 を超えることは別に数える） -/
theorem Expr.fixed_errs (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os) (hc : CellsTyped c ts) :
    ∀ (e : Expr) {t : SqlType}, e.type? os ts = some t → e.mild = true → (∀ k ∈ e.fixed, (k.eval env [] []).errs = []) →
      SizeOnly (e.eval env o c).errs
  | .col i, t, h, _, _ | .outer i, t, h, _, _ | .lit _ _, t, h, _, _ => Expr.static_errs env ho hc _ h rfl
  | .call f as, t, h, hm, hf => by
    unfold Expr.mild at hm; unfold Expr.fixed at hf
    refine fixed_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hs⟩ := h
    simp only [Bool.and_eq_true] at hm
    unfold Expr.eval
    exact .ofRes (.flatMap (Expr.fixedAll_errs env ho hc as hu hm.2 hf)) fun e he =>
      f.app_static env hs (Expr.evalList_typed env ho hc as hu) hm.1 he
  | .safe f as, t, h, hm, hf => by
    unfold Expr.mild at hm; unfold Expr.fixed at hf
    refine fixed_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hs⟩ := h
    unfold Expr.eval
    refine .ofRes (.flatMap (Expr.fixedAll_errs env ho hc as hu hm hf)) fun e he => ?_
    dsimp only at he
    split at he
    · cases he; exact ⟨_, rfl⟩
    · cases he
  | .conn b es, t, h, hm, hf => by
    unfold Expr.mild at hm; unfold Expr.fixed at hf
    refine fixed_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?] at h
    split at h
    · rename_i us hu
      split at h <;> cases h
      rename_i hall
      unfold Expr.eval
      rw [EDen.conn_errs]
      refine .flatMap fun d hd => (Expr.fixedAll_errs env ho hc es hu hm hf d hd).append ?_
      rw [Expr.allBool env ho hc es hu (by simpa using hall) d hd]
      exact .nil
    · cases h
  | .ite q a b, t, h, hm, hf => by
    unfold Expr.mild at hm; unfold Expr.fixed at hf
    refine fixed_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?] at h
    split at h
    · rename_i hq ha hb
      split at h <;> cases h
      rename_i he; subst he
      simp only [Bool.and_eq_true] at hm
      have hq' := (q.eval_typed env ho hc hq).boolish
      have hq := q.fixed_errs env ho hc hq hm.1.1 fun k hk => hf k (List.mem_append_left _ hk)
      have ha := a.fixed_errs env ho hc ha hm.1.2 fun k hk => hf k (List.mem_append_right _ (List.mem_append_left _ hk))
      have hb := b.fixed_errs env ho hc hb hm.2 fun k hk => hf k (List.mem_append_right _ (List.mem_append_right _ hk))
      unfold Expr.eval EDen.ite
      simp only [hq', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      · exact hq
      · exact hq.append ha
      · exact hq.append hb
    · cases h
  | .ifNull a b, t, h, hm, hf => by
    unfold Expr.mild at hm; unfold Expr.fixed at hf
    refine fixed_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?] at h
    split at h
    · rename_i ha hb
      simp only [Bool.and_eq_true] at hm
      have ha := a.fixed_errs env ho hc ha hm.1 fun k hk => hf k (List.mem_append_left _ hk)
      have hb := b.fixed_errs env ho hc hb hm.2 fun k hk => hf k (List.mem_append_right _ hk)
      unfold Expr.eval EDen.ifNull
      repeat' split
      · exact ha
      · exact ha.append hb
      · exact ha
    · cases h
theorem Expr.fixedAll_errs (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os) (hc : CellsTyped c ts) :
    ∀ (es : List Expr) {us : List SqlType}, Expr.types? os ts es = some us → Expr.mildAll es = true →
      (∀ k ∈ Expr.fixedAll es, (k.eval env [] []).errs = []) → ∀ d ∈ Expr.evalList env o c es, SizeOnly d.errs
  | [], _, _, _, _, d, hd => by simp [Expr.evalList] at hd
  | e :: es, us, h, hm, hf, d, hd => by
    simp only [Expr.types?] at h
    split at h
    · rename_i he hes
      simp only [Expr.mildAll, Bool.and_eq_true] at hm
      simp only [Expr.evalList, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact e.fixed_errs env ho hc he hm.1 fun k hk => hf k (by unfold Expr.fixedAll; exact List.mem_append_left _ hk)
      · exact Expr.fixedAll_errs env ho hc es hes hm.2 (fun k hk => hf k (by unfold Expr.fixedAll; exact List.mem_append_right _ hk)) d hd
    · cases h
end

private theorem evalList_mem {env : Env} {o c : Cells} : ∀ {es : List Expr} {e : Expr}, e ∈ es → e.eval env o c ∈ Expr.evalList env o c es
  | _ :: _, _, .head _ => by simp only [Expr.evalList]; exact List.mem_cons_self
  | _ :: _, _, .tail _ h => by simp only [Expr.evalList]; exact List.mem_cons_of_mem _ (evalList_mem h)

/-- 題名: 演算の式は、失敗しうる部分が列を読まず、その部分が失敗しないなら、型の合うどの行でも失敗しない

`ExprsSafe`, one of the parts of `Rel.Risks`, for expressions such as `d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`. That the rows have the types is
`Rel.den_typed`. -/
theorem exprsSafe_fixed {env : Env} {os ts us : List SqlType} {o : Cells} {es : List Expr} {cs : List Cells} (ho : CellsTyped o os)
    (hc : ∀ c ∈ cs, CellsTyped c ts) (ht : Expr.types? os ts es = some us) (hm : Expr.mildAll es = true)
    (hf : ∀ k ∈ Expr.fixedAll es, (k.eval env [] []).errs = []) : ExprsSafe env o es cs := fun _ he _ c hc' =>
  Expr.fixedAll_errs env ho (hc c hc') es ht hm hf _ (evalList_mem he)

end Flowtract.GoogleSql.Core

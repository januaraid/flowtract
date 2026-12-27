import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Fixed — expressions that can fail only in a part

A comparison or an AND cannot fail by itself. So an expression that can fail does so in a part, and that the part does not fail is all there is to show
(`Expr.partsIn`, `Expr.parts_errs`). Two kinds of parts are of use:

* a part that reads no column (`Expr.fixed`), as `DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)` in `d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`: it has one value in
  the whole run (`Expr.fixed_errs`, `exprsSafe_fixed`);
* the innermost call that can fail (`Expr.inner`), which may read columns (`exprsSafe_inner`).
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

/-- 意味: 引数がどれも失敗しない呼び出しであること。式の中で失敗しうるものを、最も内側で見るときの部分。 -/
def Expr.inner : Expr → Bool
  | .call _ as => Expr.staticAll as
  | _ => false

mutual
/-- 意味: 式のうち、失敗しうる、`p` に当たる最も外側の部分。 -/
def Expr.partsIn (p : Expr → Bool) (e : Expr) : List Expr :=
  if e.static then [] else if p e then [e] else match e with
    | .col _ | .outer _ | .lit _ _ => []
    | .call _ as | .safe _ as | .conn _ as => Expr.partsInAll p as
    | .ite c a b => c.partsIn p ++ (a.partsIn p ++ b.partsIn p)
    | .ifNull a b => a.partsIn p ++ b.partsIn p
def Expr.partsInAll (p : Expr → Bool) : List Expr → List Expr
  | [] => []
  | e :: es => e.partsIn p ++ Expr.partsInAll p es
end

mutual
/-- 意味: 式が失敗しうるのは、`p` に当たる部分（`Expr.partsIn`）の中だけであること。 -/
def Expr.mildIn (p : Expr → Bool) (e : Expr) : Bool :=
  e.static || p e || match e with
    | .col _ | .outer _ | .lit _ _ => true
    | .call f as => f.static && Expr.mildInAll p as
    | .safe _ as | .conn _ as => Expr.mildInAll p as
    | .ite c a b => c.mildIn p && a.mildIn p && b.mildIn p
    | .ifNull a b => a.mildIn p && b.mildIn p
def Expr.mildInAll (p : Expr → Bool) : List Expr → Bool
  | [] => true
  | e :: es => e.mildIn p && Expr.mildInAll p es
end

/-- 意味: 式のうち、失敗しうるのに列を読まない、最も外側の部分。例: `d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)` では `DATE_SUB(…)`。 -/
abbrev Expr.fixed (e : Expr) : List Expr := e.partsIn Expr.closed
abbrev Expr.fixedAll (es : List Expr) : List Expr := Expr.partsInAll Expr.closed es
/-- 意味: 式の、失敗しうる部分が、どれも列を読まないこと（`Expr.fixed`）。 -/
abbrev Expr.mild (e : Expr) : Bool := e.mildIn Expr.closed
abbrev Expr.mildAll (es : List Expr) : Bool := Expr.mildInAll Expr.closed es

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

/-- What the two short ways of `Expr.mildIn` say; the rest is about the parts. -/
private theorem parts_split {p : Expr → Bool} {env : Env} {os ts : List SqlType} {o c : Cells} {e : Expr} {t : SqlType} {rest : Bool} {parts : List Expr}
    (ho : CellsTyped o os) (hc : CellsTyped c ts) (ht : e.type? os ts = some t) (hm : (e.static || p e || rest) = true)
    (hf : ∀ k ∈ (if e.static then [] else if p e then [e] else parts), SizeOnly (k.eval env o c).errs)
    (go : rest = true → (∀ k ∈ parts, SizeOnly (k.eval env o c).errs) → SizeOnly (e.eval env o c).errs) : SizeOnly (e.eval env o c).errs := by
  by_cases h1 : e.static = true
  · exact e.static_errs env ho hc ht h1
  · by_cases h2 : p e = true
    · exact hf e (by simp [h1, h2])
    · simp only [h1, h2, Bool.false_or] at hm hf
      exact go hm (by simpa using hf)

mutual
/-- 題名: 式は、失敗しうる部分が失敗しなければ、型の合う行で失敗しない（大きさが INT64 を超えることは別に数える） -/
theorem Expr.parts_errs (p : Expr → Bool) (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os) (hc : CellsTyped c ts) :
    ∀ (e : Expr) {t : SqlType}, e.type? os ts = some t → e.mildIn p = true → (∀ k ∈ e.partsIn p, SizeOnly (k.eval env o c).errs) →
      SizeOnly (e.eval env o c).errs
  | .col i, t, h, _, _ | .outer i, t, h, _, _ | .lit _ _, t, h, _, _ => Expr.static_errs env ho hc _ h rfl
  | .call f as, t, h, hm, hf => by
    unfold Expr.mildIn at hm; unfold Expr.partsIn at hf
    refine parts_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hs⟩ := h
    simp only [Bool.and_eq_true] at hm
    unfold Expr.eval
    exact .ofRes (.flatMap (Expr.partsAll_errs p env ho hc as hu hm.2 hf)) fun e he =>
      f.app_static env hs (Expr.evalList_typed env ho hc as hu) hm.1 he
  | .safe f as, t, h, hm, hf => by
    unfold Expr.mildIn at hm; unfold Expr.partsIn at hf
    refine parts_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hu, hs⟩ := h
    unfold Expr.eval
    refine .ofRes (.flatMap (Expr.partsAll_errs p env ho hc as hu hm hf)) fun e he => ?_
    dsimp only at he
    split at he
    · cases he; exact ⟨_, rfl⟩
    · cases he
  | .conn b es, t, h, hm, hf => by
    unfold Expr.mildIn at hm; unfold Expr.partsIn at hf
    refine parts_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?] at h
    split at h
    · rename_i us hu
      split at h <;> cases h
      rename_i hall
      unfold Expr.eval
      rw [EDen.conn_errs]
      refine .flatMap fun d hd => (Expr.partsAll_errs p env ho hc es hu hm hf d hd).append ?_
      rw [Expr.allBool env ho hc es hu (by simpa using hall) d hd]
      exact .nil
    · cases h
  | .ite q a b, t, h, hm, hf => by
    unfold Expr.mildIn at hm; unfold Expr.partsIn at hf
    refine parts_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?] at h
    split at h
    · rename_i hq ha hb
      split at h <;> cases h
      rename_i he; subst he
      simp only [Bool.and_eq_true] at hm
      have hq' := (q.eval_typed env ho hc hq).boolish
      have hq := q.parts_errs p env ho hc hq hm.1.1 fun k hk => hf k (List.mem_append_left _ hk)
      have ha := a.parts_errs p env ho hc ha hm.1.2 fun k hk => hf k (List.mem_append_right _ (List.mem_append_left _ hk))
      have hb := b.parts_errs p env ho hc hb hm.2 fun k hk => hf k (List.mem_append_right _ (List.mem_append_right _ hk))
      unfold Expr.eval EDen.ite
      simp only [hq', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      · exact hq
      · exact hq.append ha
      · exact hq.append hb
    · cases h
  | .ifNull a b, t, h, hm, hf => by
    unfold Expr.mildIn at hm; unfold Expr.partsIn at hf
    refine parts_split ho hc h hm hf fun hm hf => ?_
    simp only [Expr.type?] at h
    split at h
    · rename_i ha hb
      simp only [Bool.and_eq_true] at hm
      have ha := a.parts_errs p env ho hc ha hm.1 fun k hk => hf k (List.mem_append_left _ hk)
      have hb := b.parts_errs p env ho hc hb hm.2 fun k hk => hf k (List.mem_append_right _ hk)
      unfold Expr.eval EDen.ifNull
      repeat' split
      · exact ha
      · exact ha.append hb
      · exact ha
    · cases h
theorem Expr.partsAll_errs (p : Expr → Bool) (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os) (hc : CellsTyped c ts) :
    ∀ (es : List Expr) {us : List SqlType}, Expr.types? os ts es = some us → Expr.mildInAll p es = true →
      (∀ k ∈ Expr.partsInAll p es, SizeOnly (k.eval env o c).errs) → ∀ d ∈ Expr.evalList env o c es, SizeOnly d.errs
  | [], _, _, _, _, d, hd => by simp [Expr.evalList] at hd
  | e :: es, us, h, hm, hf, d, hd => by
    simp only [Expr.types?] at h
    split at h
    · rename_i he hes
      simp only [Expr.mildInAll, Bool.and_eq_true] at hm
      simp only [Expr.evalList, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact e.parts_errs p env ho hc he hm.1 fun k hk => hf k (by unfold Expr.partsInAll; exact List.mem_append_left _ hk)
      · exact Expr.partsAll_errs p env ho hc es hes hm.2 (fun k hk => hf k (by unfold Expr.partsInAll; exact List.mem_append_right _ hk)) d hd
    · cases h
end

mutual
private theorem partsIn_mem {p : Expr → Bool} {k : Expr} : ∀ e : Expr, k ∈ e.partsIn p → p k = true
  | .col _, h | .outer _, h | .lit _ _, h => by unfold Expr.partsIn at h; simp [Expr.static] at h
  | .call _ as, h | .safe _ as, h | .conn _ as, h => by
    unfold Expr.partsIn at h
    split at h
    · cases h
    · split at h
      · rename_i hp; obtain rfl := List.mem_singleton.1 h; exact hp
      · exact partsInAll_mem as h
  | .ite c a b, h => by
    unfold Expr.partsIn at h
    split at h
    · cases h
    · split at h
      · rename_i hp; obtain rfl := List.mem_singleton.1 h; exact hp
      · rcases List.mem_append.1 h with h | h
        · exact partsIn_mem c h
        · rcases List.mem_append.1 h with h | h
          · exact partsIn_mem a h
          · exact partsIn_mem b h
  | .ifNull a b, h => by
    unfold Expr.partsIn at h
    split at h
    · cases h
    · split at h
      · rename_i hp; obtain rfl := List.mem_singleton.1 h; exact hp
      · rcases List.mem_append.1 h with h | h
        · exact partsIn_mem a h
        · exact partsIn_mem b h
private theorem partsInAll_mem {p : Expr → Bool} {k : Expr} : ∀ es : List Expr, k ∈ Expr.partsInAll p es → p k = true
  | [], h => by simp [Expr.partsInAll] at h
  | e :: es, h => by
    unfold Expr.partsInAll at h
    rcases List.mem_append.1 h with h | h
    · exact partsIn_mem e h
    · exact partsInAll_mem es h
end

/-- 題名: 失敗しうる部分が列を読まない式は、その部分が失敗しなければ、型の合うどの行でも失敗しない（大きさが INT64 を超えることは別に数える） -/
theorem Expr.fixed_errs (env : Env) {os ts : List SqlType} {o c : Cells} (ho : CellsTyped o os) (hc : CellsTyped c ts) (e : Expr) {t : SqlType}
    (ht : e.type? os ts = some t) (hm : e.mild = true) (hf : ∀ k ∈ e.fixed, (k.eval env [] []).errs = []) : SizeOnly (e.eval env o c).errs :=
  e.parts_errs Expr.closed env ho hc ht hm fun k hk => by rw [k.eval_closed env o c (partsIn_mem e hk), hf k hk]; exact .nil

private theorem evalList_mem {env : Env} {o c : Cells} : ∀ {es : List Expr} {e : Expr}, e ∈ es → e.eval env o c ∈ Expr.evalList env o c es
  | _ :: _, _, .head _ => by simp only [Expr.evalList]; exact List.mem_cons_self
  | _ :: _, _, .tail _ h => by simp only [Expr.evalList]; exact List.mem_cons_of_mem _ (evalList_mem h)

/-- 題名: 演算の式は、失敗しうる部分が列を読まず、その部分が失敗しないなら、型の合うどの行でも失敗しない

`ExprsSafe`, one of the parts of `Rel.Risks`, for expressions such as `d >= DATE_SUB(CURRENT_DATE(), INTERVAL 7 DAY)`. That the rows have the types is
`Rel.den_typed`. -/
theorem exprsSafe_fixed {env : Env} {os ts us : List SqlType} {o : Cells} {es : List Expr} {cs : List Cells} (ho : CellsTyped o os)
    (hc : ∀ c ∈ cs, CellsTyped c ts) (ht : Expr.types? os ts es = some us) (hm : Expr.mildAll es = true)
    (hf : ∀ k ∈ Expr.fixedAll es, (k.eval env [] []).errs = []) : ExprsSafe env o es cs := fun _ he _ c hc' =>
  Expr.partsAll_errs Expr.closed env ho (hc c hc') es ht hm (fun k hk => by rw [k.eval_closed env o c (partsInAll_mem es hk), hf k hk]; exact .nil) _ (evalList_mem he)

/-- 題名: 演算の式は、最も内側の失敗しうる呼び出しが失敗しないなら、型の合う行で失敗しない

As `exprsSafe_fixed`, for a part that reads columns: of `d >= DATE_SUB(e, INTERVAL 3 DAY)` it leaves `DATE_SUB(e, INTERVAL 3 DAY)`. -/
theorem exprsSafe_inner {env : Env} {os ts us : List SqlType} {o : Cells} {es : List Expr} {cs : List Cells} (ho : CellsTyped o os)
    (hc : ∀ c ∈ cs, CellsTyped c ts) (ht : Expr.types? os ts es = some us) (hm : Expr.mildInAll Expr.inner es = true)
    (hf : ∀ k ∈ Expr.partsInAll Expr.inner es, ∀ c ∈ cs, (k.eval env o c).errs = []) : ExprsSafe env o es cs := fun _ he _ c hc' =>
  Expr.partsAll_errs Expr.inner env ho (hc c hc') es ht hm (fun k hk => by rw [hf k hk c hc']; exact .nil) _ (evalList_mem he)

end Flowtract.GoogleSql.Core

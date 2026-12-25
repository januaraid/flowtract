import Flowtract.GoogleSql.Tree.Same

/-!
# Flowtract.GoogleSql.Tree.Agree — an expression reads only the columns it names

`Expr.reads` lists the columns of the current row an expression names, those it hands to a subquery included. Two rows that agree on
them permit the same outcomes. So a clause may be computed over rows with further columns.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

mutual
/-- 意味: 式が読む、いまの行の列の識別番号。副問い合わせに渡す列を含む。外側の行の列は含まない。 -/
def Expr.reads : Expr → List ColId
  | .lit .. => []
  | .col c b => if b then [] else [c.id]
  | .call _ _ as => Exprs.reads as
  | .cast _ a _ => a.reads
  | .makeStruct _ as => Exprs.reads as
  | .getField _ a _ => a.reads
  | .subquery _ _ ps none _ => passedOn ps
  | .subquery _ _ ps (some a) _ => a.reads ++ passedOn ps
def Exprs.reads : List Expr → List ColId
  | [] => []
  | a :: as => a.reads ++ Exprs.reads as
/-- The columns of the current row that are handed to a subquery. -/
def passedOn : List (Col × Bool) → List ColId
  | [] => []
  | (c, b) :: ps => (if b then [] else [c.id]) ++ passedOn ps
end

variable {M : Meaning} {x : Ctx} {o r r' : Asn}

theorem params_agree {ps : List (Col × Bool)} (h : ∀ i ∈ passedOn ps, r i = r' i) {p : Asn} (hp : Params o r ps p) : Params o r' ps p := by
  obtain ⟨vs, h1, h2⟩ := hp
  refine ⟨vs, ?_, h2⟩
  rw [← h1]
  clear h1 h2
  induction ps with
  | nil => rfl
  | cons c ps ih =>
    obtain ⟨c, b⟩ := c
    have h3 := ih fun i hi => h i (by simp only [passedOn, List.mem_append]; exact .inr hi)
    simp only [List.mapM_cons, h3]
    cases b with
    | true => rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte, h c.id (by simp [passedOn])]

theorem subquery_to (t : Ty) (k : String) {ps : List (Col × Bool)} (s : Scan) (hp : ∀ i ∈ passedOn ps, r i = r' i) :
    ∀ {i : Option Expr}, (∀ a, i = some a → Expr.To M x o r x o r' a a) → Expr.To M x o r x o r' (.subquery t k ps i s) (.subquery t k ps i s) := by
  intro i hi
  have key : ∀ {res}, Expr.Ev M x o r (.subquery t k ps i s) res → Expr.Ev M x o r' (.subquery t k ps i s) res := fun hv => by
    cases hv with
    | «exists» h1 h2 => exact .exists (params_agree hp h1) h2
    | scalarNone h1 h2 => exact .scalarNone (params_agree hp h1) h2
    | scalarOne h1 h2 h3 => exact .scalarOne (params_agree hp h1) h2 h3
    | scalarMany h1 h2 => exact .scalarMany (params_agree hp h1) h2
    | array h1 h2 h3 => exact .array (params_agree hp h1) h2 h3
    | arrayMany h1 h2 h3 => exact .arrayMany (params_agree hp h1) h2 h3
    | «in» h0 h1 h2 h3 => exact .in ((hi _ rfl).ev h0) (params_agree hp h1) h2 h3
    | inNone h0 h1 h2 => exact .inNone ((hi _ rfl).ev h0) (params_agree hp h1) h2
    | inErr h0 => exact .inErr ((hi _ rfl).ev h0)
    | subErr h1 h2 => exact .subErr (params_agree hp h1) h2
  refine ⟨rfl, rfl, key, ?_⟩
  rintro e ⟨p, h1, h2⟩
  cases h1 with
  | sub => exact ⟨_, .sub, key h2⟩
  | operand h0 h1 => obtain ⟨p', h5, h6⟩ := (hi _ rfl).apart ⟨p, h1, h2⟩; exact ⟨p', .operand h0 h5, h6⟩

mutual
theorem Expr.agree : ∀ (a : Expr), (∀ i ∈ a.reads, r i = r' i) → Expr.To M x o r x o r' a a
  | .lit t l e i, _ => ⟨rfl, rfl, fun h => (by cases h with | lit h => exact .lit h), by rintro _ ⟨p, h, -⟩; cases h⟩
  | .col c b, h => ⟨rfl, rfl, fun hv => (by
      cases hv with
      | col h1 => exact .col ((h c.id (by simp [Expr.reads])) ▸ h1)
      | outer h1 => exact .outer h1), by rintro _ ⟨p, h, -⟩; cases h⟩
  | .call f t as, h => call_to f t (Exprs.agree as (by simpa only [Expr.reads] using h))
  | .cast t a s, h => cast_to t s (Expr.agree a (by simpa only [Expr.reads] using h))
  | .makeStruct t as, h => makeStruct_to t (Exprs.agree as (by simpa only [Expr.reads] using h))
  | .getField t a i, h => getField_to t i (Expr.agree a (by simpa only [Expr.reads] using h))
  | .subquery t k ps none s, h => subquery_to t k s (by simpa only [Expr.reads] using h) nofun
  | .subquery t k ps (some a) s, h => by
    simp only [Expr.reads, List.mem_append] at h
    refine subquery_to t k s (fun i hi => h i (.inr hi)) ?_
    rintro _ ⟨⟩; exact Expr.agree a fun i hi => h i (.inl hi)
theorem Exprs.agree : ∀ (as : List Expr), (∀ i ∈ Exprs.reads as, r i = r' i) → Each (Expr.To M x o r x o r') as as
  | [], _ => trivial
  | a :: as, h => by
    simp only [Exprs.reads, List.mem_append] at h
    exact ⟨Expr.agree a fun i hi => h i (.inl hi), Exprs.agree as fun i hi => h i (.inr hi)⟩
end

/-- **Rows that agree on the columns the expressions read permit the same values and the same errors.** -/
theorem Exprs.ev_agree {as : List Expr} (h : ∀ i ∈ Exprs.reads as, r i = r' i) {res} : Exprs.Ev M x o r as res ↔ Exprs.Ev M x o r' as res :=
  ⟨fun hv => hv.to (Exprs.agree as h), fun hv => hv.to (Exprs.agree as fun i hi => (h i hi).symm)⟩

end Flowtract.GoogleSql.Tree

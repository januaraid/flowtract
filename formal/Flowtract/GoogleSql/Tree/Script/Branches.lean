import Flowtract.GoogleSql.Tree.Script.VariablesScript
import Flowtract.GoogleSql.Tree.Settled

/-!
# Flowtract.GoogleSql.Tree.Script.Branches — values that only some paths of a script need

A statement in a branch of IF or CASE that gives a variable a value, or that checks a condition, is run on every path, with `IF(flag, x, y)` in the
place of `x` (`Script.Item`, `whenOpen`). In the model an IF does not protect a subquery or an external call inside (`Expr.Ev.early`), so such a part
could fail on a path that never comes to the statement. `Script.Item.effect` therefore accepts such a statement only without these parts, also in the
bodies of the functions it calls (`Original.whole`). A variable of `WITH`, and a computed argument of a function of the script, that `withBody` can only
write as a subquery counts as one. `item_branches` in `Script.Read` says what this gives: the IF permits exactly the outcomes of the
side that the flag chooses.

A statement that changes rows is guarded as a whole instead (`Command.gated`; `gated_open`, `gated_shut`, `skipped_shut` in `Script.Steps`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

mutual
/-- 意味: 式の中に、式とは別に計算されて、IF に守られない部分が無いこと。そのような部分は、サブクエリと、契約が答える関数（`out`）の呼び出しである。 -/
def Expr.whole (out : String → Sig → Bool) : Expr → Bool
  | .lit .. | .col .. => true
  | .call f _ as => !out f.name f.sig && Exprs.whole out as
  | .cast _ a _ | .getField _ a _ => a.whole out
  | .makeStruct _ as => Exprs.whole out as
  | .withExpr _ _ _ b => b.whole out
  | .subquery .. => false
def Exprs.whole (out : String → Sig → Bool) : List Expr → Bool
  | [] => true
  | a :: as => a.whole out && Exprs.whole out as
end

/-- 意味: テーブルを読まずに 1 行を計算する走査の、計算する式の並び。ほかの走査では「なし」。 -/
def Scan.rowValues? : Scan → Option (List Expr)
  | .singleRow _ => some []
  | .project _ cs i => i.rowValues?.map (cs.map (·.2) ++ ·)
  | _ => none

/-- 意味: 変数に値を入れる文か、条件を確かめる文が、テーブルを読まずに計算する式の並び。ほかの文では「なし」。 -/
def Original.values? : Original → Option (List Expr)
  | .set a => a.scan.rowValues?.map (a.values ++ ·)
  | .other (.assert q) => q.scan.rowValues?
  | _ => none

/-- 意味: 文が、IF に守られない部分の無い式だけを、テーブルを読まずに計算すること。 -/
def Original.whole (out : String → Sig → Bool) (w : Original) : Bool := w.values?.any (Exprs.whole out)

/-- 意味: 式 `p` が、式 `a` そのものか、`a` の一部であること。サブクエリの中には入らない。 -/
inductive Within (p : Expr) : Expr → Prop
  | self : Within p p
  | call {f t as a} : a ∈ as → Within p a → Within p (.call f t as)
  | cast {t a s} : Within p a → Within p (.cast t a s)
  | makeStruct {t as a} : a ∈ as → Within p a → Within p (.makeStruct t as)
  | getField {t a i} : Within p a → Within p (.getField t a i)
  | withExpr {t vs a b} : Within p b → Within p (.withExpr t vs a b)

/-- 意味: 式 `e` の中の、変数を条件とするどの IF も、変数の値が選ぶ側だけを計算したときと、許される結果（値かエラー）がちょうど同じであること。選ばれない側は、
エラーも値も加えない。`M` は関数の意味、`V` は変数の値と、呼ぶ関数の定義。 -/
def Expr.Chosen (M : Meaning) (V : Values) (e : Expr) : Prop :=
  ∀ {f g : Fn} {t u : Ty} {a b : Expr} {n : String} {v : Value}, Within (.call f t [.call g u [], a, b]) e → f.name = "GoogleSQL:if" →
    g.variable? = some n → V n = some (u, v) → v.isBoolish = true → ∀ (x : Ctx) (o r : Asn) (res : Except Err Value),
      Expr.Ev (M.reading V) x o r (.call f t [.call g u [], a, b]) res ↔ Expr.Ev (M.reading V) x o r (if v = some (.bool true) then a else b) res

variable {M : Meaning} {V : Values} {out : String → Sig → Bool}

theorem Exprs.whole_mem : ∀ {as : List Expr}, Exprs.whole out as = true → ∀ a ∈ as, a.whole out = true
  | [], _, _, hm => by cases hm
  | c :: cs, h, b, hm => by
    simp only [Exprs.whole, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact Exprs.whole_mem h.2 b hm

theorem Expr.whole_within {p a : Expr} (hp : Within p a) (h : a.whole out = true) : p.whole out = true := by
  induction hp with
  | self => exact h
  | call hm _ ih => simp only [Expr.whole, Bool.and_eq_true] at h; exact ih (Exprs.whole_mem h.2 _ hm)
  | makeStruct hm _ ih => exact ih (Exprs.whole_mem (by simpa only [Expr.whole] using h) _ hm)
  | cast _ ih | getField _ ih | withExpr _ ih => exact ih (by simpa only [Expr.whole] using h)

/-- Such an expression has no part that is computed apart from it. -/
theorem Expr.whole_calm (hM : ∀ f, M.apart f → out f.name f.sig = true) {a p : Expr} (hp : Apart M a p) : a.whole out = false := by
  induction hp with
  | sub => simp [Expr.whole]
  | operand => simp [Expr.whole]
  | extern hf => simp [Expr.whole, hM _ hf]
  | call hm _ ih =>
    refine Bool.eq_false_iff.2 fun h => ?_
    simp only [Expr.whole, Bool.and_eq_true] at h
    rw [Exprs.whole_mem h.2 _ (List.mem_filter.1 hm).1] at ih; cases ih
  | makeStruct hm _ ih =>
    refine Bool.eq_false_iff.2 fun h => ?_
    simp only [Expr.whole] at h
    rw [Exprs.whole_mem h _ hm] at ih; cases ih
  | cast _ ih | getField _ ih | withExpr _ ih => simpa only [Expr.whole] using ih

/-- 意味: 変数を読む式の結果は、その変数の値だけである。 -/
theorem variable_settled {x : Ctx} {o r : Asn} {g : Fn} {n : String} {u : Ty} {v : Value} (hg : g.variable? = some n) (hv : V n = some (u, v)) :
    Settled (M.reading V) x o r (.call g u []) v := by
  intro res
  constructor
  · intro h
    obtain ⟨w, h1, h2⟩ := read_value hg h
    rw [hv] at h1; cases h1; exact h2
  · rintro rfl
    refine .call (Fn.variable_plain hg).1 .nil ?_
    simp only [Meaning.reading, hg]
    exact ⟨trivial, v, hv, rfl⟩

theorem Expr.whole_chosen (hM : ∀ f, M.apart f → out f.name f.sig = true) {e : Expr} (h : e.whole out = true) : e.Chosen M V := by
  intro f g t u a b n v hw hf hg hv hb x o r res
  have h1 := Expr.whole_within hw h
  simp only [Expr.whole, Bool.and_eq_true] at h1
  have hc : ∀ c ∈ [Expr.call g u [], a, b], ∀ {p}, ¬ Apart (M.reading V) c p := fun c hm p hp => by
    have := Expr.whole_calm (M := M.reading V) (fun f h => hM f h.2.2) hp
    rw [Exprs.whole_mem h1.2 c hm] at this; cases this
  exact if_ev_settled hf (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp)) (variable_settled hg hv) hb

theorem Original.whole_values {w : Original} (h : w.whole out = true) : ∃ es, w.values? = some es ∧ ∀ e ∈ es, e.whole out = true := by
  unfold Original.whole at h
  cases hv : w.values? with
  | none => rw [hv] at h; cases h
  | some es => rw [hv] at h; exact ⟨es, rfl, Exprs.whole_mem h⟩

end Flowtract.GoogleSql.Tree

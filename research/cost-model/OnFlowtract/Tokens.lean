import Cost.Derive
import Flowtract.Term

/-!
# The complete form of a term

The cost function of `Flowtract.Catalog.Tm.tokens` is made from its definition. The definition joins the words of the
parts with `++`, which copies what stands to its left. So the cost is not proportional to the words that come out:
`tokens_square` for a function applied to `n` arguments. `tokensTo` hands on what is to follow instead; it gives the same
words (`tokens_eq`), and its cost is proportional to them (`tokensTo_linear`).
-/

namespace OnFlowtract.Tokens
open Flowtract.Catalog

-- The program runs `List.appendTR`, which goes through the left list twice.
cost_of List.append := fun {α : Type _} (xs _ : List α) => 2 * xs.length + 1
cost_of Bool.decEq := fun (_ _ : Bool) => 1
derive_cost Lvl.tokens
derive_cost lvlsTokens
derive_cost Lit.tokens
derive_cost BinderKind.tok
derive_cost boolTok
derive_cost Tm.tokens

/-- A function applied to `n` arguments. -/
def spine : Nat → Tm
  | 0 => .var 0 "f"
  | n + 1 => .app (spine n) (.var 0 "x")

theorem spine_length : ∀ n, (spine n).tokens.length = 4 * n + 3
  | 0 => rfl
  | n + 1 => by
    simp only [spine, Tm.tokens, List.length_cons, List.length_append, spine_length n, List.length_nil]; omega

/-- **The definition as a program takes the square of the words it gives**, for a function with many arguments. -/
theorem tokens_square : ∀ n, 4 * (n * n) ≤ Tm.tokens.cost (spine n)
  | 0 => Nat.zero_le _
  | n + 1 => by
    have := tokens_square n
    rw [spine, Tm.tokens.cost]
    simp only [List.append.cost, spine_length, Nat.succ_mul, Nat.mul_succ]
    omega

/-! ## The same words in proportion to their number -/

def lvlTo : Lvl → List Tok → List Tok
  | .zero, r => .sym "zero" :: r
  | .succ l, r => .sym "succ" :: lvlTo l r
  | .max a b, r => .sym "max" :: lvlTo a (lvlTo b r)
  | .imax a b, r => .sym "imax" :: lvlTo a (lvlTo b r)
  | .param n, r => .sym "param" :: .str n :: r
  | .other t, r => .sym "level" :: .str t :: r

def lvlsTo : List Lvl → List Tok → List Tok
  | [], r => .sym "nil" :: r
  | l :: ls, r => .sym "cons" :: lvlTo l (lvlsTo ls r)

def litTo : Lit → List Tok → List Tok
  | .nat n, r => .sym "nat" :: .nat n :: r
  | .str s, r => .sym "string" :: .str s :: r

/-- The words of a term, and `r` behind them. -/
def tokensTo : Tm → List Tok → List Tok
  | .var i n, r => .sym "var" :: .nat i :: .str n :: r
  | .const n ls, r => .sym "const" :: .str n :: lvlsTo ls r
  | .lit l, r => .sym "lit" :: litTo l r
  | .sort l, r => .sym "sort" :: lvlTo l r
  | .app f a, r => .sym "app" :: tokensTo f (tokensTo a r)
  | .lam x k ty b, r => .sym "fun" :: .str x :: k.tok :: tokensTo ty (tokensTo b r)
  | .all x k p ty b, r => .sym "forall" :: .str x :: k.tok :: boolTok p :: tokensTo ty (tokensTo b r)
  | .bind x ty v b nd, r => .sym "let" :: .str x :: boolTok nd :: tokensTo ty (tokensTo v (tokensTo b r))
  | .proj s i e, r => .sym "proj" :: .str s :: .nat i :: tokensTo e r
  | .mdata t e, r => .sym "annotation" :: .str t :: tokensTo e r
  | .other t, r => .sym "other" :: .str t :: r

theorem lvlTo_eq : ∀ (l : Lvl) (r), lvlTo l r = l.tokens ++ r
  | .zero, _ | .param _, _ | .other _, _ => rfl
  | .succ l, r => by simp [lvlTo, Lvl.tokens, lvlTo_eq l]
  | .max a b, r | .imax a b, r => by simp [lvlTo, Lvl.tokens, lvlTo_eq a, lvlTo_eq b]

theorem lvlsTo_eq : ∀ (ls : List Lvl) (r), lvlsTo ls r = lvlsTokens ls ++ r
  | [], _ => rfl
  | l :: ls, r => by simp [lvlsTo, lvlsTokens, lvlTo_eq l, lvlsTo_eq ls]

theorem litTo_eq (l : Lit) (r) : litTo l r = l.tokens ++ r := by cases l <;> rfl

/-- **The same words.** -/
theorem tokens_eq : ∀ (t : Tm) (r), tokensTo t r = t.tokens ++ r
  | .var .., _ | .other _, _ => rfl
  | .const n ls, r => by simp [tokensTo, Tm.tokens, lvlsTo_eq]
  | .lit l, r => by simp [tokensTo, Tm.tokens, litTo_eq]
  | .sort l, r => by simp [tokensTo, Tm.tokens, lvlTo_eq]
  | .app f a, r => by simp [tokensTo, Tm.tokens, tokens_eq f, tokens_eq a]
  | .lam _ _ ty b, r | .all _ _ _ ty b, r => by simp [tokensTo, Tm.tokens, tokens_eq ty, tokens_eq b]
  | .bind _ ty v b _, r => by simp [tokensTo, Tm.tokens, tokens_eq ty, tokens_eq v, tokens_eq b]
  | .proj _ _ e, r | .mdata _ e, r => by simp [tokensTo, Tm.tokens, tokens_eq e]

derive_cost lvlTo
derive_cost lvlsTo
derive_cost litTo
derive_cost tokensTo

theorem lvlTo_linear : ∀ (l : Lvl) (r), lvlTo.cost l r ≤ 5 * l.tokens.length
  | .zero, _ | .param _, _ | .other _, _ => by simp [lvlTo.cost, Lvl.tokens]
  | .succ l, r => by
    have := lvlTo_linear l r
    simp only [lvlTo.cost, Lvl.tokens, List.length_cons]; omega
  | .max a b, r | .imax a b, r => by
    have := lvlTo_linear a (lvlTo b r)
    have := lvlTo_linear b r
    simp only [lvlTo.cost, Lvl.tokens, List.length_cons, List.length_append]; omega

theorem lvlsTo_linear : ∀ (ls : List Lvl) (r), lvlsTo.cost ls r ≤ 5 * (lvlsTokens ls).length
  | [], _ => by simp [lvlsTo.cost, lvlsTokens]
  | l :: ls, r => by
    have := lvlTo_linear l (lvlsTo ls r)
    have := lvlsTo_linear ls r
    simp only [lvlsTo.cost, lvlsTokens, List.length_cons, List.length_append]; omega

theorem litTo_linear (l : Lit) (r) : litTo.cost l r ≤ 5 * l.tokens.length := by cases l <;> simp [litTo.cost, Lit.tokens]

theorem kind_const (k : BinderKind) : BinderKind.tok.cost k = 2 := by cases k <;> rfl
theorem bool_const (b : Bool) : boolTok.cost b ≤ 5 := by cases b <;> decide

/-- **In proportion to the words that come out**, whatever the shape of the term. -/
theorem tokensTo_linear : ∀ (t : Tm) (r), tokensTo.cost t r ≤ 5 * t.tokens.length
  | .var .., _ | .other _, _ => by simp [tokensTo.cost, Tm.tokens]
  | .const n ls, r => by
    have := lvlsTo_linear ls r
    simp only [tokensTo.cost, Tm.tokens, List.length_cons]; omega
  | .lit l, r => by
    have := litTo_linear l r
    simp only [tokensTo.cost, Tm.tokens, List.length_cons]; omega
  | .sort l, r => by
    have := lvlTo_linear l r
    simp only [tokensTo.cost, Tm.tokens, List.length_cons]; omega
  | .app f a, r => by
    have := tokensTo_linear f (tokensTo a r)
    have := tokensTo_linear a r
    simp only [tokensTo.cost, Tm.tokens, List.length_cons, List.length_append]; omega
  | .lam _ k ty b, r => by
    have := tokensTo_linear ty (tokensTo b r)
    have := tokensTo_linear b r
    simp only [tokensTo.cost, Tm.tokens, List.length_cons, List.length_append, kind_const]; omega
  | .all _ k p ty b, r => by
    have := tokensTo_linear ty (tokensTo b r)
    have := tokensTo_linear b r
    have := bool_const p
    simp only [tokensTo.cost, Tm.tokens, List.length_cons, List.length_append, kind_const]; omega
  | .bind _ ty v b nd, r => by
    have := tokensTo_linear ty (tokensTo v (tokensTo b r))
    have := tokensTo_linear v (tokensTo b r)
    have := tokensTo_linear b r
    have := bool_const nd
    simp only [tokensTo.cost, Tm.tokens, List.length_cons, List.length_append]; omega
  | .proj _ _ e, r | .mdata _ e, r => by
    have := tokensTo_linear e r
    simp only [tokensTo.cost, Tm.tokens, List.length_cons]; omega

end OnFlowtract.Tokens

import Flowtract.Term

/-!
# The words of a term

`Flowtract.Catalog.Tm.tokens` joins the words of the parts with `++`, which copies what stands to its left. A function
applied to `n` arguments is copied at every argument, and what is copied there has `4 * k + 3` words after `k` arguments
(`spine_length`): together about `2 * n * n` words for a result of `4 * n + 3`. That sum is read off the definition; no theorem speaks of copying.

`tokensTo` takes the words that follow as an argument, so nothing is copied, and gives the same words (`tokens_eq`). **It is a proposal
and not in the product.**
-/

namespace OnFlowtract.Tokens
open Flowtract.Catalog

/-- A function applied to `n` arguments. -/
def spine : Nat → Tm
  | 0 => .var 0 "f"
  | n + 1 => .app (spine n) (.var 0 "x")

theorem spine_length : ∀ n, (spine n).tokens.length = 4 * n + 3
  | 0 => rfl
  | n + 1 => by
    simp only [spine, Tm.tokens, List.length_cons, List.length_append, spine_length n, List.length_nil]; omega

/-! ## The same words without copying -/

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

end OnFlowtract.Tokens

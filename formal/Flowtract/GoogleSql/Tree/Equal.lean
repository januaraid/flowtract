import Flowtract.GoogleSql.Tree.Syntax

/-!
# Flowtract.GoogleSql.Tree.Equal — two trees are the same

The trees contain lists of themselves, for which Lean makes no decision of equality. `Expr.same` and `Scan.same` compare two trees; where the answer is yes, they
are equal (`Expr.same_eq`). `n` bounds the depth; with too small a bound the answer is no.
-/

namespace Flowtract.GoogleSql.Tree

/-! ## Constants -/

mutual
/-- 意味: 2 つの定数が同じ書き方であることの検査。 -/
def Lit.same : Nat → Lit → Lit → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a = b
  | _ + 1, .int a, .int b => a = b
  | _ + 1, .double a, .double b => a = b
  | _ + 1, .string a, .string b => a = b
  | _ + 1, .date a, .date b => a = b
  | _ + 1, .json a, .json b => a = b
  | _ + 1, .enum a, .enum b => a = b
  | _ + 1, .encoded a, .encoded b => a = b
  | n + 1, .range a b, .range c d => Lit.same n a c && Lit.same n b d
  | n + 1, .array as, .array bs => Lit.sameAll n as bs
  | n + 1, .struct as, .struct bs => Lit.sameAll n as bs
  | _ + 1, _, _ => false

def Lit.sameAll : Nat → List Lit → List Lit → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | n + 1, a :: as, b :: bs => Lit.same n a b && Lit.sameAll n as bs
  | _ + 1, _, _ => false
end

mutual
theorem Lit.same_eq : ∀ (n : Nat) (a b : Lit), Lit.same n a b = true → a = b
  | 0, _, _, h => by simp [Lit.same] at h
  | n + 1, a, b, h => by
    unfold Lit.same at h
    split at h <;> try (first | contradiction | rfl | (rw [Lit.sameAll_eq _ _ _ h]) | (rw [decide_eq_true_eq] at h; subst h; rfl))
    rw [Bool.and_eq_true] at h
    rw [Lit.same_eq _ _ _ h.1, Lit.same_eq _ _ _ h.2]

theorem Lit.sameAll_eq : ∀ (n : Nat) (a b : List Lit), Lit.sameAll n a b = true → a = b
  | 0, _, _, h => by simp [Lit.sameAll] at h
  | n + 1, a, b, h => by
    unfold Lit.sameAll at h
    split at h <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at h
    · rfl
    · rw [Lit.same_eq _ _ _ h.1, Lit.sameAll_eq _ _ _ h.2]
end

/-! ## Expressions and scans -/

/-- 意味: 書かれていてもいなくてもよいものの、一致の検査。 -/
def sameSome {α : Type} (f : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => f a b
  | _, _ => false

/-- 意味: 並びの一致の検査。 -/
def sameAll {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && sameAll f as bs
  | _, _ => false

theorem sameSome_eq {α : Type} {f : α → α → Bool} (h : ∀ a b, f a b = true → a = b) : ∀ {a b : Option α}, sameSome f a b = true → a = b
  | none, none, _ => rfl
  | some a, some b, h1 => by rw [h a b h1]
  | none, some _, h1 | some _, none, h1 => by cases h1

theorem sameAll_eq {α : Type} {f : α → α → Bool} (h : ∀ a b, f a b = true → a = b) : ∀ {a b : List α}, sameAll f a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h1 => by
    simp only [sameAll, Bool.and_eq_true] at h1
    rw [h a b h1.1, sameAll_eq h h1.2]
  | [], _ :: _, h1 | _ :: _, [], h1 => by cases h1

/-- 意味: 組の一致の検査。 -/
def samePair {α β : Type} (f : α → α → Bool) (g : β → β → Bool) (a b : α × β) : Bool := f a.1 b.1 && g a.2 b.2

theorem samePair_eq {α β : Type} {f : α → α → Bool} {g : β → β → Bool} (h : ∀ a b, f a b = true → a = b) (h' : ∀ a b, g a b = true → a = b) (a b : α × β)
    (hs : samePair f g a b = true) : a = b := by
  simp only [samePair, Bool.and_eq_true] at hs
  exact Prod.ext (h _ _ hs.1) (h' _ _ hs.2)

/-- 意味: 決められる一致の検査。 -/
def sameAs {α : Type} [DecidableEq α] (a b : α) : Bool := decide (a = b)

theorem sameAs_eq {α : Type} [DecidableEq α] (a b : α) (h : sameAs a b = true) : a = b := of_decide_eq_true h

/-- 意味: `GROUPING SETS` の項目の一致の検査。`n` は深さの上限。 -/
def GroupingSet.same : Nat → GroupingSet → GroupingSet → Bool
  | 0, _, _ => false
  | _ + 1, .set a, .set b => a = b
  | _ + 1, .rollup a, .rollup b => a = b
  | _ + 1, .cube a, .cube b => a = b
  | n + 1, .list a, .list b => sameAll (GroupingSet.same n) a b
  | n + 1, .product a, .product b => sameAll (GroupingSet.same n) a b
  | _ + 1, _, _ => false

theorem GroupingSet.same_eq : ∀ (n : Nat) (a b : GroupingSet), GroupingSet.same n a b = true → a = b
  | 0, _, _, h => by simp [GroupingSet.same] at h
  | n + 1, a, b, h => by
    have h1 := @sameAll_eq _ _ (GroupingSet.same_eq n)
    unfold GroupingSet.same at h
    split at h <;> grind

mutual
/-- 意味: 2 つの式の木が同じであることの検査。`n` は深さの上限で、足りなければ答えは「いいえ」。 -/
def Expr.same : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .lit t l e i, .lit t' l' e' i' => t = t' && Lit.same n l l' && e = e' && i = i'
  | _ + 1, .col c k, .col c' k' => c = c' && k = k'
  | n + 1, .call f t as, .call f' t' bs => f = f' && t = t' && sameAll (Expr.same n) as bs
  | n + 1, .cast t a s, .cast t' b s' => t = t' && s = s' && Expr.same n a b
  | n + 1, .makeStruct t as, .makeStruct t' bs => t = t' && sameAll (Expr.same n) as bs
  | n + 1, .getField t a i, .getField t' b i' => t = t' && i = i' && Expr.same n a b
  | n + 1, .subquery t k ps i s, .subquery t' k' ps' i' s' => t = t' && k = k' && ps = ps' && sameSome (Expr.same n) i i' && Scan.same n s s'
  | n + 1, .withExpr t vs a b, .withExpr t' vs' a' b' => t = t' && sameAll (samePair sameAs (Expr.same n)) vs vs' && Expr.same n a a' && Expr.same n b b'
  | _ + 1, _, _ => false

def Agg.same : Nat → Agg → Agg → Bool
  | 0, _, _ => false
  | n + 1, .mk f t as d u h is l, .mk f' t' as' d' u' h' is' l' =>
    f = f' && t = t' && d = d' && u = u' && h = h' && is = is' && sameAll (Expr.same n) as as' && sameSome (Expr.same n) l l'

def Bound.same : Nat → Bound → Bound → Bool
  | 0, _, _ => false
  | n + 1, .mk k a, .mk k' a' => k = k' && sameSome (Expr.same n) a a'

def Win.same : Nat → Win → Win → Bool
  | 0, _, _ => false
  | n + 1, .mk f t as d u fr, .mk f' t' as' d' u' fr' =>
    f = f' && t = t' && d = d' && u = u' && sameAll (Expr.same n) as as' && sameSome (samePair sameAs (samePair (Bound.same n) (Bound.same n))) fr fr'

def WinGroup.same : Nat → WinGroup → WinGroup → Bool
  | 0, _, _ => false
  | n + 1, .mk p o fs, .mk p' o' fs' => p = p' && o = o' && sameAll (samePair sameAs (Win.same n)) fs fs'

def TvfArg.same : Nat → TvfArg → TvfArg → Bool
  | 0, _, _ => false
  | n + 1, .scalar a, .scalar b => Expr.same n a b
  | n + 1, .relation s cs, .relation s' cs' => cs = cs' && Scan.same n s s'
  | _ + 1, .model m i, .model m' i' => m = m' && i = i'
  | _ + 1, _, _ => false

/-- 意味: 2 つの走査の木が同じであることの検査。 -/
def Scan.same : Nat → Scan → Scan → Bool
  | 0, _, _ => false
  | _ + 1, .singleRow h, .singleRow h' => h = h'
  | _ + 1, .table h m a is, .table h' m' a' is' => h = h' && m = m' && a = a' && is = is'
  | n + 1, .filter h i p, .filter h' i' p' => h = h' && Scan.same n i i' && Expr.same n p p'
  | n + 1, .project h cs i, .project h' cs' i' => h = h' && sameAll (samePair sameAs (Expr.same n)) cs cs' && Scan.same n i i'
  | n + 1, .join h k l r on u, .join h' k' l' r' on' u' => h = h' && k = k' && u = u' && Scan.same n l l' && Scan.same n r r' && sameSome (Expr.same n) on on'
  | n + 1, .aggregate h i ks as, .aggregate h' i' ks' as' =>
    h = h' && Scan.same n i i' && sameAll (samePair sameAs (Expr.same n)) ks ks' && sameAll (samePair sameAs (Agg.same n)) as as'
  | n + 1, .grouping h i ks as gs cs b, .grouping h' i' ks' as' gs' cs' b' =>
    h = h' && cs = cs' && Scan.same n i i' && sameAll (samePair sameAs (Expr.same n)) ks ks' && sameAll (samePair sameAs (Agg.same n)) as as' &&
      sameAll (GroupingSet.same n) gs gs' && Scan.same n b b'
  | n + 1, .keyed h s b, .keyed h' s' b' => h = h' && Scan.same n s s' && Scan.same n b b'
  | n + 1, .analytic h i gs, .analytic h' i' gs' => h = h' && Scan.same n i i' && sameAll (WinGroup.same n) gs gs'
  | n + 1, .setOp h k is, .setOp h' k' is' => h = h' && k = k' && sameAll (samePair (Scan.same n) sameAs) is is'
  | n + 1, .array h i as es off on o, .array h' i' as' es' off' on' o' =>
    h = h' && es = es' && off = off' && o = o' && sameSome (Scan.same n) i i' && sameAll (Expr.same n) as as' && sameSome (Expr.same n) on on'
  | n + 1, .withs h es q, .withs h' es' q' => h = h' && sameAll (samePair sameAs (Scan.same n)) es es' && Scan.same n q q'
  | _ + 1, .withRef h m, .withRef h' m' => h = h' && m = m'
  | n + 1, .recursive h b st, .recursive h' b' st' => h = h' && sameAll (samePair (Scan.same n) sameAs) b b' && sameAll (samePair (Scan.same n) sameAs) st st'
  | _ + 1, .recursiveRef h, .recursiveRef h' => h = h'
  | n + 1, .tvf h m a rs out as is g, .tvf h' m' a' rs' out' as' is' g' =>
    h = h' && m = m' && a = a' && rs = rs' && out = out' && is = is' && g = g' && sameAll (TvfArg.same n) as as'
  | n + 1, .pivot h i ks as t vs cs, .pivot h' i' ks' as' t' vs' cs' =>
    h = h' && cs = cs' && Scan.same n i i' && sameAll (samePair sameAs (Expr.same n)) ks ks' && sameAll (Agg.same n) as as' && Expr.same n t t' &&
      sameAll (Expr.same n) vs vs'
  | n + 1, .unpivot h i vs c ls as ps u, .unpivot h' i' vs' c' ls' as' ps' u' =>
    h = h' && vs = vs' && c = c' && as = as' && u = u' && Scan.same n i i' && sameAll (Expr.same n) ls ls' && sameAll (samePair sameAs (Expr.same n)) ps ps'
  | n + 1, .sample h i m z u, .sample h' i' m' z' u' => h = h' && m = m' && u = u' && Scan.same n i i' && Expr.same n z z'
  | n + 1, .orderBy h i is, .orderBy h' i' is' => h = h' && is = is' && Scan.same n i i'
  | n + 1, .limit h i c d, .limit h' i' c' d' => h = h' && Scan.same n i i' && sameSome (Expr.same n) c c' && sameSome (Expr.same n) d d'
  | _ + 1, _, _ => false
end

mutual
theorem Expr.same_eq : ∀ (n : Nat) (a b : Expr), Expr.same n a b = true → a = b
  | 0, _, _, h => by simp [Expr.same] at h
  | n + 1, a, b, h => by
    have e := Expr.same_eq n
    have es := @sameAll_eq _ _ e
    have eo := @sameSome_eq _ _ e
    have ec := @sameAll_eq _ _ (samePair_eq (sameAs_eq (α := Col)) e)
    have s := Scan.same_eq n
    have l := Lit.same_eq n
    unfold Expr.same at h
    split at h <;> grind

theorem Agg.same_eq : ∀ (n : Nat) (a b : Agg), Agg.same n a b = true → a = b
  | 0, _, _, h => by simp [Agg.same] at h
  | n + 1, .mk .., .mk .., h => by
    have es := @sameAll_eq _ _ (Expr.same_eq n)
    have eo := @sameSome_eq _ _ (Expr.same_eq n)
    unfold Agg.same at h
    grind

theorem Bound.same_eq : ∀ (n : Nat) (a b : Bound), Bound.same n a b = true → a = b
  | 0, _, _, h => by simp [Bound.same] at h
  | n + 1, .mk .., .mk .., h => by
    have eo := @sameSome_eq _ _ (Expr.same_eq n)
    unfold Bound.same at h
    grind

theorem Win.same_eq : ∀ (n : Nat) (a b : Win), Win.same n a b = true → a = b
  | 0, _, _, h => by simp [Win.same] at h
  | n + 1, .mk .., .mk .., h => by
    have es := @sameAll_eq _ _ (Expr.same_eq n)
    have ef := @sameSome_eq _ _ (samePair_eq (sameAs_eq (α := String)) (samePair_eq (Bound.same_eq n) (Bound.same_eq n)))
    unfold Win.same at h
    grind

theorem WinGroup.same_eq : ∀ (n : Nat) (a b : WinGroup), WinGroup.same n a b = true → a = b
  | 0, _, _, h => by simp [WinGroup.same] at h
  | n + 1, .mk .., .mk .., h => by
    have ew := @sameAll_eq _ _ (samePair_eq (sameAs_eq (α := Col)) (Win.same_eq n))
    unfold WinGroup.same at h
    grind

theorem TvfArg.same_eq : ∀ (n : Nat) (a b : TvfArg), TvfArg.same n a b = true → a = b
  | 0, _, _, h => by simp [TvfArg.same] at h
  | n + 1, a, b, h => by
    have e := Expr.same_eq n
    have s := Scan.same_eq n
    unfold TvfArg.same at h
    split at h <;> grind

theorem Scan.same_eq : ∀ (n : Nat) (a b : Scan), Scan.same n a b = true → a = b
  | 0, _, _, h => by simp [Scan.same] at h
  | n + 1, a, b, h => by
    have e := Expr.same_eq n
    have es := @sameAll_eq _ _ e
    have eo := @sameSome_eq _ _ e
    have ec := @sameAll_eq _ _ (samePair_eq (sameAs_eq (α := Col)) e)
    have s := Scan.same_eq n
    have so := @sameSome_eq _ _ s
    have ss := @sameAll_eq _ _ (samePair_eq s (sameAs_eq (α := List Col)))
    have sw := @sameAll_eq _ _ (samePair_eq (sameAs_eq (α := String)) s)
    have g := @sameAll_eq _ _ (GroupingSet.same_eq n)
    have a1 := @sameAll_eq _ _ (Agg.same_eq n)
    have a2 := @sameAll_eq _ _ (samePair_eq (sameAs_eq (α := Col)) (Agg.same_eq n))
    have w := @sameAll_eq _ _ (WinGroup.same_eq n)
    have t := @sameAll_eq _ _ (TvfArg.same_eq n)
    unfold Scan.same at h
    split at h <;> grind
end

end Flowtract.GoogleSql.Tree

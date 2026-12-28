import Flowtract.GoogleSql.Tree.Again
import Flowtract.GoogleSql.Tree.Rule
import Flowtract.GoogleSql.Tree.Keys

/-!
# Flowtract.GoogleSql.Tree.AgainPass — the joins of a statement with an item that may be computed again

The analyzer's answer is read by rules (`Tree.Read`). Behind them this pass writes a join of which an item may give another result at every evaluation as `Tree.Again`
does, inside `.keyed` beside the join as it was read. So the answer can still be written back: `Scan.original` undoes the pass (`original_again`), and what is proved of the
reading of an answer holds with the pass, too.

`vol` tells the functions that can give another value for the same arguments. Not written so: a join that `againFits` does not accept, a join that keeps the rows of such an item
without a partner, an UNNEST beside such an item, and of two such items the one that the other is computed again for. These items are computed once, and the premise
`Translate.evaluationsPremise` says so (`Core.Rel.placesIn` finds them).
-/

namespace Flowtract.GoogleSql.Tree

open Build

/-! ## One join -/

/-- **The join of `a` and `b` where an item may be computed again for every row of the other one.** `va`, `vb`: whether the item may give another result.

意味: 計算し直すと結果が変わりうる項目のある結合。計算し直すのは、相手の無い行が残らない側である。書き直せなければ、読んだとおりの結合。 -/
def againJoin (va vb : Bool) (h : Head) (kind : String) (a b : Scan) (on : Option Expr) (u : Bool) : Scan :=
  let p := on.getD yes
  if vb && ["INNER", "LEFT"].contains kind && againFits h a b p then againScan h a b p (kind = "LEFT")
  else if va && ["INNER", "RIGHT"].contains kind && againFits h b a p then againScan h b a p (kind = "RIGHT")
  else .join h kind a b on u

/-! ## The whole tree -/

/-- 意味: `WITH` の名前のうち、読むたびに結果が変わりうるもの。再帰する問い合わせの結果は、公式文書によれば実体化されるので、変わらない。 -/
def entryVaries (vol : Fn → Bool) (V : List String) (n : String) : Scan → List String
  | .recursive .. => V.filter (· ≠ n)
  | s => if s.varies vol V then n :: V else V.filter (· ≠ n)

def entriesVary (vol : Fn → Bool) : List String → List (String × Scan) → List String
  | V, [] => V
  | V, (n, s) :: es => entriesVary vol (entryVaries vol V n s) es

mutual
/-- 意味: 式の中の問い合わせの、計算し直しうる項目のある結合を書き直した式。 -/
def Expr.again (vol : Fn → Bool) (V : List String) : Expr → Expr
  | .lit t l e i => .lit t l e i
  | .col c b => .col c b
  | .call f t as => .call f t (Exprs.again vol V as)
  | .cast t a s => .cast t (a.again vol V) s
  | .makeStruct t as => .makeStruct t (Exprs.again vol V as)
  | .getField t a i => .getField t (a.again vol V) i
  | .withExpr t vs a b => .withExpr t vs a (b.again vol V)
  | .subquery t k ps none s => .subquery t k ps none (s.again vol V)
  | .subquery t k ps (some a) s => .subquery t k ps (some (a.again vol V)) (s.again vol V)
def Exprs.again (vol : Fn → Bool) (V : List String) : List Expr → List Expr
  | [] => []
  | a :: as => a.again vol V :: Exprs.again vol V as
def Expr.again? (vol : Fn → Bool) (V : List String) : Option Expr → Option Expr
  | none => none
  | some a => some (a.again vol V)
def Computed.again (vol : Fn → Bool) (V : List String) : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, a) :: as => (c, a.again vol V) :: Computed.again vol V as
def Aggs.again (vol : Fn → Bool) (V : List String) : List (Col × Agg) → List (Col × Agg)
  | [] => []
  | (c, .mk f t as d n h o l) :: rest => (c, .mk f t (Exprs.again vol V as) d n h o l) :: Aggs.again vol V rest
def Calls.again (vol : Fn → Bool) (V : List String) : List Agg → List Agg
  | [] => []
  | .mk f t as d n h o l :: rest => .mk f t (Exprs.again vol V as) d n h o l :: Calls.again vol V rest
def Wins.again (vol : Fn → Bool) (V : List String) : List (Col × Win) → List (Col × Win)
  | [] => []
  | (c, .mk f t as d n fr) :: rest => (c, .mk f t (Exprs.again vol V as) d n fr) :: Wins.again vol V rest
def Groups.again (vol : Fn → Bool) (V : List String) : List WinGroup → List WinGroup
  | [] => []
  | .mk p o fs :: rest => .mk p o (Wins.again vol V fs) :: Groups.again vol V rest
def TvfArgs.again (vol : Fn → Bool) (V : List String) : List TvfArg → List TvfArg
  | [] => []
  | .scalar e :: as => .scalar (e.again vol V) :: TvfArgs.again vol V as
  | .relation s cs :: as => .relation (s.again vol V) cs :: TvfArgs.again vol V as
  | .model n i :: as => .model n i :: TvfArgs.again vol V as
def Entries.again (vol : Fn → Bool) : List String → List (String × Scan) → List (String × Scan)
  | _, [] => []
  | V, (n, s) :: es => (n, s.again vol V) :: Entries.again vol (entryVaries vol V n s) es
def Inputs.again (vol : Fn → Bool) (V : List String) : List (Scan × List Col) → List (Scan × List Col)
  | [] => []
  | (s, cs) :: is => (s.again vol V, cs) :: Inputs.again vol V is
/-- 意味: 走査の中の、計算し直しうる項目のある結合を、`Tree.Again` の形に書き直した走査。`vol` は、同じ引数に違う値を返しうる関数。`V` は、読むたびに結果が
変わりうる `WITH` の名前。 -/
def Scan.again (vol : Fn → Bool) (V : List String) : Scan → Scan
  | .singleRow h => .singleRow h
  | .table h n a is => .table h n a is
  | .filter h i p => .filter h (i.again vol V) (p.again vol V)
  | .project h cs i => .project h (Computed.again vol V cs) (i.again vol V)
  | .join h k l r on u =>
    let l' := l.again vol V
    let r' := r.again vol V
    let on' := Expr.again? vol V on
    if l.varies vol V || r.varies vol V then
      .keyed h.marked (.join h k l r on u) (againJoin (l.varies vol V) (r.varies vol V) h k l' r' on' u)
    else .join h k l' r' on' u
  | .aggregate h i ks as => .aggregate h (i.again vol V) (Computed.again vol V ks) (Aggs.again vol V as)
  | .grouping h i ks as gs cs b => .grouping h i ks as gs cs (b.again vol V)
  | .keyed h s b =>
    if h.isMarked then .keyed h.marked (.keyed h s b) (b.again vol V) else .keyed h s (b.again vol V)
  | .analytic h i gs => .analytic h (i.again vol V) (Groups.again vol V gs)
  | .setOp h k is => .setOp h k (Inputs.again vol V is)
  | .array h none as es off on out => .array h none (Exprs.again vol V as) es off (Expr.again? vol V on) out
  | .array h (some i) as es off on out => .array h (some (i.again vol V)) (Exprs.again vol V as) es off (Expr.again? vol V on) out
  | .withs h es q => .withs h (Entries.again vol V es) (q.again vol (entriesVary vol V es))
  | .withRef h n => .withRef h n
  | .recursive h b st => .recursive h (Inputs.again vol V b) (Inputs.again vol V st)
  | .recursiveRef h => .recursiveRef h
  | .tvf h n a rs out as is sig => .tvf h n a rs out (TvfArgs.again vol V as) is sig
  | .pivot h i ks calls t vs cs => .pivot h (i.again vol V) (Computed.again vol V ks) (Calls.again vol V calls) (t.again vol V) (Exprs.again vol V vs) cs
  | .unpivot h i vs c ls as ps n => .unpivot h (i.again vol V) vs c ls as (Computed.again vol V ps) n
  | .sample h i m z u => .sample h (i.again vol V) m z u
  | .orderBy h i is => .orderBy h (i.again vol V) is
  | .limit h i c d => .limit h (i.again vol V) c d
end

/-! ## Back to the tree as it was read -/

mutual
/-- 意味: `Expr.again` を戻した式。 -/
def Expr.original : Expr → Expr
  | .lit t l e i => .lit t l e i
  | .col c b => .col c b
  | .call f t as => .call f t (Exprs.original as)
  | .cast t a s => .cast t (a.original) s
  | .makeStruct t as => .makeStruct t (Exprs.original as)
  | .getField t a i => .getField t (a.original) i
  | .withExpr t vs a b => .withExpr t vs a (b.original)
  | .subquery t k ps none s => .subquery t k ps none (s.original)
  | .subquery t k ps (some a) s => .subquery t k ps (some (a.original)) (s.original)
def Exprs.original : List Expr → List Expr
  | [] => []
  | a :: as => a.original :: Exprs.original as
def Expr.original? : Option Expr → Option Expr
  | none => none
  | some a => some (a.original)
def Computed.original : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, a) :: as => (c, a.original) :: Computed.original as
def Aggs.original : List (Col × Agg) → List (Col × Agg)
  | [] => []
  | (c, .mk f t as d n h o l) :: rest => (c, .mk f t (Exprs.original as) d n h o l) :: Aggs.original rest
def Calls.original : List Agg → List Agg
  | [] => []
  | .mk f t as d n h o l :: rest => .mk f t (Exprs.original as) d n h o l :: Calls.original rest
def Wins.original : List (Col × Win) → List (Col × Win)
  | [] => []
  | (c, .mk f t as d n fr) :: rest => (c, .mk f t (Exprs.original as) d n fr) :: Wins.original rest
def Groups.original : List WinGroup → List WinGroup
  | [] => []
  | .mk p o fs :: rest => .mk p o (Wins.original fs) :: Groups.original rest
def TvfArgs.original : List TvfArg → List TvfArg
  | [] => []
  | .scalar e :: as => .scalar (e.original) :: TvfArgs.original as
  | .relation s cs :: as => .relation (s.original) cs :: TvfArgs.original as
  | .model n i :: as => .model n i :: TvfArgs.original as
def Entries.original : List (String × Scan) → List (String × Scan)
  | [] => []
  | (n, s) :: es => (n, s.original) :: Entries.original es
def Inputs.original : List (Scan × List Col) → List (Scan × List Col)
  | [] => []
  | (s, cs) :: is => (s.original, cs) :: Inputs.original is
/-- 意味: `Scan.again` を戻した、解析器の答えから読んだとおりの走査。 -/
def Scan.original : Scan → Scan
  | .singleRow h => .singleRow h
  | .table h n a is => .table h n a is
  | .filter h i p => .filter h (i.original) (p.original)
  | .project h cs i => .project h (Computed.original cs) (i.original)
  | .join h k l r on u => .join h k l.original r.original (Expr.original? on) u
  | .aggregate h i ks as => .aggregate h (i.original) (Computed.original ks) (Aggs.original as)
  | .grouping h i ks as gs cs b => .grouping h i ks as gs cs (b.original)
  | .keyed h s b => if h.isMarked then s else .keyed h s b.original
  | .analytic h i gs => .analytic h (i.original) (Groups.original gs)
  | .setOp h k is => .setOp h k (Inputs.original is)
  | .array h none as es off on out => .array h none (Exprs.original as) es off (Expr.original? on) out
  | .array h (some i) as es off on out => .array h (some i.original) (Exprs.original as) es off (Expr.original? on) out
  | .withs h es q => .withs h (Entries.original es) q.original
  | .withRef h n => .withRef h n
  | .recursive h b st => .recursive h (Inputs.original b) (Inputs.original st)
  | .recursiveRef h => .recursiveRef h
  | .tvf h n a rs out as is sig => .tvf h n a rs out (TvfArgs.original as) is sig
  | .pivot h i ks calls t vs cs => .pivot h (i.original) (Computed.original ks) (Calls.original calls) (t.original) (Exprs.original vs) cs
  | .unpivot h i vs c ls as ps n => .unpivot h (i.original) vs c ls as (Computed.original ps) n
  | .sample h i m z u => .sample h (i.original) m z u
  | .orderBy h i is => .orderBy h (i.original) is
  | .limit h i c d => .limit h (i.original) c d
end

theorem marked_isMarked (h : Head) : h.marked.isMarked = true := by simp [Head.marked, Head.isMarked]

section
variable {vol : Fn → Bool}

mutual
theorem Expr.original_again : ∀ (a : Expr) (V : List String), (a.again vol V).original = a
  | .lit .., _ | .col .., _ => rfl
  | .call f t as, V => by simp only [Expr.again, Expr.original, Exprs.original_again as V]
  | .cast t a s, V => by simp only [Expr.again, Expr.original, Expr.original_again a V]
  | .makeStruct t as, V => by simp only [Expr.again, Expr.original, Exprs.original_again as V]
  | .getField t a i, V => by simp only [Expr.again, Expr.original, Expr.original_again a V]
  | .withExpr t vs a b, V => by simp only [Expr.again, Expr.original, Expr.original_again b V]
  | .subquery t k ps none s, V => by simp only [Expr.again, Expr.original, Scan.original_again s V]
  | .subquery t k ps (some a) s, V => by simp only [Expr.again, Expr.original, Expr.original_again a V, Scan.original_again s V]
theorem Exprs.original_again : ∀ (as : List Expr) (V : List String), Exprs.original (Exprs.again vol V as) = as
  | [], _ => rfl
  | a :: as, V => by simp only [Exprs.again, Exprs.original, Expr.original_again a V, Exprs.original_again as V]
theorem Expr.original_again? : ∀ (a : Option Expr) (V : List String), Expr.original? (Expr.again? vol V a) = a
  | none, _ => rfl
  | some a, V => by simp only [Expr.again?, Expr.original?, Expr.original_again a V]
theorem Computed.original_again : ∀ (as : List (Col × Expr)) (V : List String), Computed.original (Computed.again vol V as) = as
  | [], _ => rfl
  | (_, a) :: as, V => by simp only [Computed.again, Computed.original, Expr.original_again a V, Computed.original_again as V]
theorem Aggs.original_again : ∀ (as : List (Col × Agg)) (V : List String), Aggs.original (Aggs.again vol V as) = as
  | [], _ => rfl
  | (_, .mk _ _ as _ _ _ _ _) :: rest, V => by simp only [Aggs.again, Aggs.original, Exprs.original_again as V, Aggs.original_again rest V]
theorem Calls.original_again : ∀ (as : List Agg) (V : List String), Calls.original (Calls.again vol V as) = as
  | [], _ => rfl
  | .mk _ _ as _ _ _ _ _ :: rest, V => by simp only [Calls.again, Calls.original, Exprs.original_again as V, Calls.original_again rest V]
theorem Wins.original_again : ∀ (as : List (Col × Win)) (V : List String), Wins.original (Wins.again vol V as) = as
  | [], _ => rfl
  | (_, .mk _ _ as _ _ _) :: rest, V => by simp only [Wins.again, Wins.original, Exprs.original_again as V, Wins.original_again rest V]
theorem Groups.original_again : ∀ (as : List WinGroup) (V : List String), Groups.original (Groups.again vol V as) = as
  | [], _ => rfl
  | .mk _ _ fs :: rest, V => by simp only [Groups.again, Groups.original, Wins.original_again fs V, Groups.original_again rest V]
theorem TvfArgs.original_again : ∀ (as : List TvfArg) (V : List String), TvfArgs.original (TvfArgs.again vol V as) = as
  | [], _ => rfl
  | .scalar a :: as, V => by simp only [TvfArgs.again, TvfArgs.original, Expr.original_again a V, TvfArgs.original_again as V]
  | .relation s _ :: as, V => by simp only [TvfArgs.again, TvfArgs.original, Scan.original_again s V, TvfArgs.original_again as V]
  | .model _ _ :: as, V => by simp only [TvfArgs.again, TvfArgs.original, TvfArgs.original_again as V]
theorem Entries.original_again : ∀ (es : List (String × Scan)) (V : List String), Entries.original (Entries.again vol V es) = es
  | [], _ => rfl
  | (_, s) :: es, V => by simp only [Entries.again, Entries.original, Scan.original_again s V, Entries.original_again es _]
theorem Inputs.original_again : ∀ (is : List (Scan × List Col)) (V : List String), Inputs.original (Inputs.again vol V is) = is
  | [], _ => rfl
  | (s, _) :: is, V => by simp only [Inputs.again, Inputs.original, Scan.original_again s V, Inputs.original_again is V]
/-- **What was read can be read off again from what the pass writes.** -/
theorem Scan.original_again : ∀ (s : Scan) (V : List String), (s.again vol V).original = s
  | .singleRow _, _ | .table .., _ | .withRef .., _ | .recursiveRef _, _ => rfl
  | .filter h i p, V => by simp only [Scan.again, Scan.original, Scan.original_again i V, Expr.original_again p V]
  | .project h cs i, V => by simp only [Scan.again, Scan.original, Scan.original_again i V, Computed.original_again cs V]
  | .join h k l r on u, V => by
    unfold Scan.again; dsimp only
    split
    · simp only [Scan.original, marked_isMarked, ite_true]
    · simp only [Scan.original, Scan.original_again l V, Scan.original_again r V, Expr.original_again? on V]
  | .aggregate h i ks as, V => by simp only [Scan.again, Scan.original, Scan.original_again i V, Computed.original_again ks V, Aggs.original_again as V]
  | .grouping h i ks as gs cs b, V => by simp only [Scan.again, Scan.original, Scan.original_again b V]
  | .keyed h s b, V => by
    have hb := Scan.original_again b V
    unfold Scan.again
    split
    · simp only [Scan.original, marked_isMarked, ite_true]
    · rename_i hm
      simp only [Scan.original, hm, hb, Bool.false_eq_true, ite_false]
  | .analytic h i gs, V => by simp only [Scan.again, Scan.original, Scan.original_again i V, Groups.original_again gs V]
  | .setOp h k is, V => by simp only [Scan.again, Scan.original, Inputs.original_again is V]
  | .array h none as es off on out, V => by simp only [Scan.again, Scan.original, Exprs.original_again as V, Expr.original_again? on V]
  | .array h (some i) as es off on out, V => by simp only [Scan.again, Scan.original, Scan.original_again i V, Exprs.original_again as V, Expr.original_again? on V]
  | .withs h es q, V => by simp only [Scan.again, Scan.original, Entries.original_again es V, Scan.original_again q _]
  | .recursive h b st, V => by simp only [Scan.again, Scan.original, Inputs.original_again b V, Inputs.original_again st V]
  | .tvf h n a rs out as is sig, V => by simp only [Scan.again, Scan.original, TvfArgs.original_again as V]
  | .pivot h i ks calls t vs cs, V => by
    simp only [Scan.again, Scan.original, Scan.original_again i V, Computed.original_again ks V, Calls.original_again calls V, Expr.original_again t V, Exprs.original_again vs V]
  | .unpivot h i vs c ls as ps n, V => by simp only [Scan.again, Scan.original, Scan.original_again i V, Computed.original_again ps V]
  | .sample h i m z u, V => by simp only [Scan.again, Scan.original, Scan.original_again i V]
  | .orderBy h i is, V => by simp only [Scan.again, Scan.original, Scan.original_again i V]
  | .limit h i c d, V => by simp only [Scan.again, Scan.original, Scan.original_again i V]
end

end

/-! ## The rules -/

/-- 意味: 読んだ走査を `Scan.again` で書き直す規則。`vol` が無ければ、読んだとおりにする。 -/
def againScanRule : Option (Fn → Bool) → Rule Scan Scan
  | some vol => Rule.build (fun s => .ok (s.again vol [])) Scan.original fun s _ h => by cases h; exact Scan.original_again s []
  | none => Rule.iso id id fun _ => rfl

/-- 意味: 読んだ式の中の問い合わせを、同じように書き直す規則。 -/
def againExprRule : Option (Fn → Bool) → Rule Expr Expr
  | some vol => Rule.build (fun a => .ok (a.again vol [])) Expr.original fun a _ h => by cases h; exact Expr.original_again a []
  | none => Rule.iso id id fun _ => rfl

end Flowtract.GoogleSql.Tree

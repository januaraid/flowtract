import Flowtract.GoogleSql.Tree.Again
import Flowtract.GoogleSql.Tree.Rule
import Flowtract.GoogleSql.Tree.Keys

/-!
# Flowtract.GoogleSql.Tree.AgainPass — the joins of a statement with an item that may be computed again

The analyzer's answer is read by rules (`Tree.Read`). Behind them this pass writes every join of which an item may give another result at every evaluation as
`Tree.Again` does, inside `.keyed` beside the join as it was read. So the answer can still be written back: `Scan.original` undoes the pass (`original_again`), and what is
proved of the reading of an answer holds with the pass, too. A join that cannot be written so is refused (`Scan.fixed`), never read as if its items were computed once.

An UNNEST of an array that reads no column of the item before it is a join of that item with the elements, so it is treated in the same way.
-/

namespace Flowtract.GoogleSql.Tree

open Build

/-! ## Either of two scans -/

/-- 意味: `RAND() < 0.5`。どちらの値にもなりうる。 -/
def tossed : Expr :=
  .call (builtin "$less") boolT [.call (builtin "rand") (.simple "DOUBLE") [], .lit (.simple "DOUBLE") (.double 0x3FE0000000000000) false 0]

/-- 意味: 走査 `s` か走査 `t` の、どちらか一方の行。どちらになるかは決まっていない。 -/
def eitherScan (h : Head) (s t : Scan) : Scan :=
  let i := freshId h.all
  let m : Col := ⟨i, "$again", "which", boolT⟩
  let c : Col := ⟨i + 1, "$again", "coin", boolT⟩
  let tagged : List Col := h.cols ++ [m]
  .project ⟨h.all, false, []⟩ [] (.filter ⟨tagged ++ [c], false, []⟩
    (.join ⟨tagged ++ [c], false, []⟩ "INNER"
      (.setOp ⟨tagged, false, []⟩ "UNION_ALL" [(.project ⟨tagged, false, []⟩ [(m, yes)] s, tagged), (.project ⟨tagged, false, []⟩ [(m, no)] t, tagged)])
      (.project ⟨[c], false, []⟩ [(c, tossed)] (.singleRow ⟨[], false, []⟩)) none false)
    (ifE boolT (at_ c) (at_ m) (ifE boolT (at_ m) no yes)))

/-! ## One join -/

/-- 意味: 結合が持つ、相手の無い行。左の行と、右の行。 -/
def keepsOf (kind : String) : Bool × Bool := (kind = "LEFT" || kind = "FULL", kind = "RIGHT" || kind = "FULL")

/-- **The join of `a` and `b` where an item may be computed again for every row of the other one.** `va` and `vb`: whether that item may give another result. An item
that always gives the same result is the one computed once. Where both may give another one, either of them can be the one computed again; not both, because the rows
that the evaluations of an item belong to are those of an evaluation of the other.

意味: 計算し直すと結果が変わりうる項目のある結合。書き直せなければ「なし」。 -/
def againJoin (va vb : Bool) (h : Head) (kind : String) (a b : Scan) (on : Option Expr) : Option Scan :=
  let p := on.getD yes
  let (ka, kb) := keepsOf kind
  if ["INNER", "LEFT", "RIGHT", "FULL"].contains kind && againFits h a b p && againFits h b a p then
    some (if !va then againScan h a b p ka kb else if !vb then againScan h b a p kb ka else eitherScan h (againScan h a b p ka kb) (againScan h b a p kb ka))
  else none

/-- 意味: 走査 `s` を、書き直したものを添えた走査にする。`t` は、書き直せないときの走査。 -/
def noted (h : Head) (s t : Scan) : Option Scan → Scan
  | some b => .keyed (h.marked false) s b
  | none => .keyed (h.marked true) s t

/-- 意味: `UNNEST` の配列が、前の項目の列を読まないか。 -/
def standsAlone (i : Scan) (as : List Expr) : Bool := (as.flatMap Expr.around).all fun c => c.2 || !i.head.ids.contains c.1.id

/-- 意味: 要素だけの表。 -/
def elementTable (as : List Expr) (es : List Col) (off : Option Col) : Scan := .array ⟨es ++ off.toList, false, []⟩ none as es off none false

/-- 意味: `UNNEST` で書かれた結合の、計算し直しうる項目を書き直したもの。`s` は、読んだとおりの走査。`i'`、`as'`、`on'` は、中を書き直した部品。 -/
def againArray (vb : Bool) (s : Scan) (h : Head) (i' : Scan) (as' : List Expr) (es : List Col) (off : Option Col) (on' : Option Expr) (out : Bool) : Scan :=
  noted h s (.array h (some i') as' es off on' out) (againJoin true vb h (if out then "LEFT" else "INNER") i' (elementTable as' es off) on')

/-- 意味: 式の並びの値が、計算のたびに変わりうること。 -/
def drawn (vol : Fn → Bool) (V : List String) (as : List Expr) : Bool := (elementTable as [] none).varies vol V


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
    if l.varies vol V || r.varies vol V then noted h (.join h k l r on u) (.join h k l' r' on' u) (againJoin (l.varies vol V) (r.varies vol V) h k l' r' on')
    else .join h k l' r' on' u
  | .aggregate h i ks as => .aggregate h (i.again vol V) (Computed.again vol V ks) (Aggs.again vol V as)
  | .grouping h i ks as gs cs b => .grouping h i ks as gs cs (b.again vol V)
  | .keyed h s b =>
    if h.isMarked then .keyed (h.marked false) (.keyed h s b) (b.again vol V)
    else match s with
      | .array ha (some i) as es off on out =>
        if i.varies vol V && standsAlone i as then
          againArray (drawn vol V as) (.keyed h (.array ha (some i) as es off on out) b) h (i.again vol V) (Exprs.again vol V as) es off (Expr.again? vol V on) out
        else .keyed h (.array ha (some i) as es off on out) (b.again vol V)
      | s => .keyed h s (b.again vol V)
  | .analytic h i gs => .analytic h (i.again vol V) (Groups.again vol V gs)
  | .setOp h k is => .setOp h k (Inputs.again vol V is)
  | .array h none as es off on out => .array h none (Exprs.again vol V as) es off (Expr.again? vol V on) out
  | .array h (some i) as es off on out =>
    if i.varies vol V && standsAlone i as then
      againArray (drawn vol V as) (.array h (some i) as es off on out) h (i.again vol V) (Exprs.again vol V as) es off (Expr.again? vol V on) out
    else .array h (some (i.again vol V)) (Exprs.again vol V as) es off (Expr.again? vol V on) out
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

/-- 意味: 使うものの中に、書き直せなかった結合があるか。 -/
def anyFixed (us : List Dep) : Bool := us.any fun | .fixed => true | _ => false

/-- 意味: 書き直せなかった結合を断る理由。 -/
def fixedRefusal : ReadRefusal := .value "ResolvedJoinScan" "input_scan"
  "an item that may give another result each time it is computed, in a join that cannot be written with the item computed again for each row of the other one"
  "a join of which the condition and the columns are those of its two items, or a table that the result of that item was written to before"

theorem marked_isMarked (h : Head) (b : Bool) : (h.marked b).isMarked = true := by cases b <;> simp [Head.marked, Head.isMarked]

theorem noted_original (h : Head) (s t : Scan) (b : Option Scan) : (noted h s t b).original = s := by
  cases b <;> simp [noted, Scan.original, marked_isMarked]

theorem againArray_original {vb : Bool} {s : Scan} {h : Head} {i' : Scan} {as' : List Expr} {es : List Col} {off : Option Col} {on' : Option Expr} {out : Bool} :
    (againArray vb s h i' as' es off on' out).original = s := noted_original ..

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
    · exact noted_original ..
    · simp only [Scan.original, Scan.original_again l V, Scan.original_again r V, Expr.original_again? on V]
  | .aggregate h i ks as, V => by simp only [Scan.again, Scan.original, Scan.original_again i V, Computed.original_again ks V, Aggs.original_again as V]
  | .grouping h i ks as gs cs b, V => by simp only [Scan.again, Scan.original, Scan.original_again b V]
  | .keyed h s b, V => by
    have hb := Scan.original_again b V
    unfold Scan.again
    split
    · simp only [Scan.original, marked_isMarked, ite_true]
    · rename_i hm
      split
      · split
        · exact againArray_original
        · simp only [Scan.original, hm, hb, Bool.false_eq_true, ite_false]
      · simp only [Scan.original, hm, hb, Bool.false_eq_true, ite_false]
  | .analytic h i gs, V => by simp only [Scan.again, Scan.original, Scan.original_again i V, Groups.original_again gs V]
  | .setOp h k is, V => by simp only [Scan.again, Scan.original, Inputs.original_again is V]
  | .array h none as es off on out, V => by simp only [Scan.again, Scan.original, Exprs.original_again as V, Expr.original_again? on V]
  | .array h (some i) as es off on out, V => by
    unfold Scan.again
    split
    · exact againArray_original
    · simp only [Scan.original, Scan.original_again i V, Exprs.original_again as V, Expr.original_again? on V]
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

/-- 意味: 読んだ走査を `Scan.again` で書き直す規則。書き直せない結合があれば断る。 -/
def againScanRule (vol : Fn → Bool) : Rule Scan Scan :=
  Rule.build (fun s => if anyFixed (s.again vol []).uses then refuse fixedRefusal else .ok (s.again vol [])) Scan.original fun s t h => by
    split at h
    · cases h
    · cases h; exact Scan.original_again s []

/-- 意味: 読んだ式の中の問い合わせを、同じように書き直す規則。 -/
def againExprRule (vol : Fn → Bool) : Rule Expr Expr :=
  Rule.build (fun a => if anyFixed (a.again vol []).uses then refuse fixedRefusal else .ok (a.again vol [])) Expr.original fun a b h => by
    split at h
    · cases h
    · cases h; exact Expr.original_again a []

end Flowtract.GoogleSql.Tree

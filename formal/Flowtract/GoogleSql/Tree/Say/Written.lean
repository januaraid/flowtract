import Flowtract.GoogleSql.Tree.Say.Fields

/-!
# Flowtract.GoogleSql.Tree.Say.Written — a tree whose added parts are the ones their definitions give

`Says` compares the parts of a tree that come from the answer. The reader also adds parts: a body beside a scan or an expression, the keys of ORDER BY behind the arguments of an aggregate,
an inner cast. The meaning of a tree rests on them. `Stmt.Written` says that each of them is what its definition makes of the parts beside it, and that the checks of a scan
were passed. A tree that is `Written` is determined by the message it says (`says_unique`, in `Say.Unique`).
-/

namespace Flowtract.GoogleSql.Tree

open Core

mutual
/-- 意味: 式の、読み取りが付け加えた部分が、どれも、その定義がほかの部分から作るものであること。中の式と走査についても。 -/
inductive Expr.Written : Expr → Prop
  | lit {t : Ty} {l : Lit} {e : Bool} {i : Int} : l.Written → Expr.Written (.lit t l e i)
  | col {c : Col} {b : Bool} : Expr.Written (.col c b)
  /-- The arguments of a call are those of the answer, with what `drawnArgs` adds. -/
  | call {f : Fn} {t : Ty} {as : List Expr} : exprTag (.call f t (drawnArgs f as)) = "resolved_function_call_base_node" → (∀ a ∈ as, Expr.Written a) → Expr.Written (.call f t (drawnArgs f as))
  | cast {t : Ty} {a : Expr} {safe : Bool} {format zone : Option Expr} {n : Option TypeNumbers} {e : Expr} : castExpr (t, a, safe, format, zone, n) = .ok e →
      Expr.Written a → (∀ x, format = some x → Expr.Written x) → (∀ x, zone = some x → Expr.Written x) → Expr.Written e
  | json {t : Ty} {a : Expr} {n : String} : Expr.Written a → Expr.Written (writtenCall jsonFieldName t [a, .lit (.simple "STRING") (.string n) false 0] false)
  | makeStruct {t : Ty} {as : List Expr} : (∀ a ∈ as, Expr.Written a) → Expr.Written (.makeStruct t as)
  | getField {t : Ty} {a : Expr} {i : Nat} : Expr.Written a → Expr.Written (.getField t a i)
  | withExpr {t : Ty} {vs : List (Col × Expr)} {a : Expr} : (∀ v ∈ vs, Expr.Written v.2) → Expr.Written a → Expr.Written (.withExpr t vs a (withBody t vs a))
  | subquery {t : Ty} {k : String} {ps : List (Col × Bool)} {i : Option Expr} {s : Scan} : (∀ x, i = some x → Expr.Written x) → Scan.Written s → Expr.Written (.subquery t k ps i s)
/-- 意味: 集約についての、同じこと。引数の後ろに並ぶのは、`HAVING` の式と、`ORDER BY` の項目の列を読む式である。 -/
inductive Agg.Written : Agg → Prop
  | mk {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {h : Option (String × Expr)} {o : List OrderItem} {l : Option Expr} :
      byKind f.name = none → ¬(f.name = anyValueName ∧ f.sig.args.length = 2) → (∀ a ∈ as, Expr.Written a) → (∀ y, h = some y → Expr.Written y.2) → (∀ x, l = some x → Expr.Written x) →
      Agg.Written (.mk f t (Agg.join as h o) d n (h.map (·.1)) o l)
  /-- `MAX_BY(x, y)` and `MIN_BY(x, y)`. -/
  | extreme {f : Fn} {t : Ty} {x y : Expr} {k : String} {d : Bool} {n : String} {o : List OrderItem} {l : Option Expr} :
      f.name = anyValueName → f.sig.args.length = 2 → (k = "MAX" ∨ k = "MIN") → Expr.Written x → Expr.Written y → (∀ x, l = some x → Expr.Written x) →
      Agg.Written (.mk f t (Agg.join [x] (some (k, y)) o) d n (some k) o l)
inductive Bound.Written : Bound → Prop
  | mk {k : String} {o : Option Expr} : (∀ x, o = some x → Expr.Written x) → Bound.Written (.mk k o)
/-- 意味: 窓関数についての、同じこと。 -/
inductive Win.Written : Win → Prop
  | mk {f : Fn} {t : Ty} {as : List Expr} {d : Bool} {n : String} {w : Option (String × Bound × Bound)} : (∀ a ∈ as, Expr.Written a) →
      (∀ x, w = some x → Bound.Written x.2.1) → (∀ x, w = some x → Bound.Written x.2.2) → Win.Written (.mk f t as d n w)
inductive WinGroup.Written : WinGroup → Prop
  | mk {p : Option (List (Col × Bool))} {o : Option (List OrderItem)} {fs : List (Col × Win)} : (∀ f ∈ fs, Win.Written f.2) → WinGroup.Written (.mk p o fs)
inductive TvfArg.Written : TvfArg → Prop
  | scalar {e : Expr} : Expr.Written e → TvfArg.Written (.scalar e)
  | relation {s : Scan} {cs : List Col} : Scan.Written s → TvfArg.Written (.relation s cs)
  | model {n : String} {i : Int} : TvfArg.Written (.model n i)
/-- 意味: 走査についての、同じこと。グループ化、集合演算、`PIVOT`、窓関数、`UNNEST`、過去の版の本体は、それぞれの定義が作るものであり、グループ化は、読み取りの検査
（`groupingReasons`）を通っている。 -/
inductive Scan.Written : Scan → Prop
  | singleRow {h : Head} : h.Written → Scan.Written (.singleRow h)
  | table {h : Head} {n a : String} {is : List Nat} : h.Written → current n = n → Scan.Written (.table h n a is)
  | version {h : Head} {n a : String} {is : List Nat} {e : Expr} : h.Written → current (versionName n e) = n → Expr.Written e →
      Scan.Written (.keyed h (writtenVersion h n a is e) (.table h (versionName n e) a is))
  | filter {h : Head} {i : Scan} {p : Expr} : h.Written → Scan.Written i → Expr.Written p → Scan.Written (.filter h i p)
  | project {h : Head} {cs : List (Col × Expr)} {i : Scan} : h.Written → (∀ c ∈ cs, Expr.Written c.2) → Scan.Written i → Scan.Written (.project h cs i)
  | join {h : Head} {k : String} {l r : Scan} {on : Option Expr} {u : Bool} : h.Written → Scan.Written l → Scan.Written r → (∀ x, on = some x → Expr.Written x) → Scan.Written (.join h k l r on u)
  | aggregate {h : Head} {i : Scan} {ks : List (Col × Expr)} {as : List (Col × Agg)} : h.Written → groupingReasons i.head ks as [] [] = [] → Scan.Written i →
      (∀ k ∈ ks, Expr.Written k.2) → (∀ a ∈ as, Agg.Written a.2) → Scan.Written (readAggregate h i ks as)
  | grouping {h : Head} {i : Scan} {ks : List (Col × Expr)} {as : List (Col × Agg)} {gs : List GroupingSet} {cs : List (Col × Col)} : h.Written → ¬(gs = [] ∧ cs = []) →
      groupingReasons i.head ks as gs cs = [] → Scan.Written i → (∀ k ∈ ks, Expr.Written k.2) → (∀ a ∈ as, Agg.Written a.2) →
      Scan.Written (.grouping h i ks as gs cs (groupingBody h i ks as gs cs))
  | analytic {h : Head} {i : Scan} {gs : List WinGroup} : h.Written → windowsApart h i.head gs = true → Scan.Written i → (∀ g ∈ gs, WinGroup.Written g) → Scan.Written (readAnalytic h i gs)
  /-- `m` and `p`: how the columns were matched, a note of the scan where it is not by position. -/
  | setOp {h : Head} {k : String} {is : List (Scan × List Col)} {m p : String} : h.notes = [] → setApart h k is = true → (∀ i ∈ is, Scan.Written i.1) →
      Scan.Written (readSetOp { h with notes := if (m, p) = ("BY_POSITION", "STRICT") then [] else [m, p] } k is)
  | array {h : Head} {i : Option Scan} {as : List Expr} {es : List Col} {off : Option Col} {on : Option Expr} {out : Bool} : h.Written → (∀ s, i = some s → Scan.Written s) →
      (∀ a ∈ as, Expr.Written a) → (∀ x, on = some x → Expr.Written x) → Scan.Written (readArray h i as es off on out)
  /-- `r`: the word RECURSIVE, a note of the scan. -/
  | withs {h : Head} {es : List (String × Scan)} {q : Scan} {r : Bool} : h.notes = [] → (∀ e ∈ es, Scan.Written e.2) → Scan.Written q →
      Scan.Written (.withs { h with notes := if r then ["recursive"] else [] } es q)
  | withRef {h : Head} {n : String} : h.Written → Scan.Written (.withRef h n)
  | recursive {h : Head} {b s : Scan} {bs ss : List Col} : h.Written → Scan.Written b → Scan.Written s → Scan.Written (.recursive h [(b, bs)] [(s, ss)])
  | recursiveRef {h : Head} : h.Written → Scan.Written (.recursiveRef h)
  | tvf {h : Head} {n a : String} {rs : List Kept} {o : List (String × Ty)} {as : List TvfArg} {is : List Nat} {g : Sig} : h.Written → (∀ a ∈ as, TvfArg.Written a) →
      Scan.Written (.tvf h n a rs o as is g)
  | pivot {h : Head} {i : Scan} {ks : List (Col × Expr)} {as : List Agg} {t : Expr} {vs : List Expr} {cs : List (Col × Int × Int)} : h.Written → pivotApart i.head ks as t vs cs = true → Scan.Written i →
      (∀ k ∈ ks, Expr.Written k.2) → (∀ a ∈ as, Agg.Written a) → Expr.Written t → (∀ v ∈ vs, Expr.Written v) → Scan.Written (readPivot h i ks as t vs cs)
  | unpivot {h : Head} {i : Scan} {vs : List Col} {c : Col} {ls : List Expr} {as : List (List Col)} {ps : List (Col × Expr)} {n : Bool} : h.Written → Scan.Written i →
      (∀ l ∈ ls, Expr.Written l) → (∀ l ∈ ls, exprTag l = "resolved_literal_node") → (∀ p ∈ ps, Expr.Written p.2) → Scan.Written (.unpivot h i vs c ls as ps n)
  | sample {h : Head} {i : Scan} {m : String} {z : Expr} {u : String} : h.Written → Scan.Written i → Expr.Written z → Scan.Written (.sample h i m z u)
  | orderBy {h : Head} {i : Scan} {is : List OrderItem} : h.Written → Scan.Written i → Scan.Written (.orderBy h i is)
  | limit {h : Head} {i : Scan} {l o : Option Expr} : h.Written → Scan.Written i → (∀ x, l = some x → Expr.Written x) → (∀ x, o = some x → Expr.Written x) → Scan.Written (.limit h i l o)
end

/-- 意味: 問い合わせ全体の走査 `t` を、最後に書き直したもの（`Scan.again`）。`vol` は、同じ引数に違う値を返しうる関数。書き直さないときは「なし」。 -/
def Scan.finished (vol : Option (Fn → Bool)) (t : Scan) : Scan := match vol with
  | none => t
  | some v => t.again v []

/-- 意味: 問い合わせの木について、読み取りが付け加えた部分が、どれも、その定義がほかの部分から作るものであること。`vol` は、同じ引数に違う値を返しうる関数で、そのような項目のある
結合は、最後に書き直される（`Scan.finished`）。書き直さないときは「なし」。 -/
def Stmt.Written (vol : Option (Fn → Bool)) (s : Stmt) : Prop :=
  s.asRead = false ∧ ∃ t, Scan.Written t ∧ s.scan = t.finished vol

end Flowtract.GoogleSql.Tree

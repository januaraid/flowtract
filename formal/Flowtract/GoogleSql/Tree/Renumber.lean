import Flowtract.GoogleSql.Tree.Sem

/-!
# Flowtract.GoogleSql.Tree.Renumber — the same query with other column numbers

The analyzer gives every column of a statement a number, and a row assigns values to these numbers. The numbers themselves mean nothing: `Expr.ev_renumber` and
`Scan.ev_renumber` (`Tree.RenumberMean`) say that an expression and a query with other numbers, nested queries included, have the same outcomes on the rows whose values stand under the new numbers.

The renaming is a bijection of all numbers (`Renumber`). So two columns never get the same number, and no column outside gets the number of one inside: nothing is captured.
`Renumber.turn` is the one the product uses: it moves a block of numbers up and puts the numbers it meets there into the place that became free.

The constants that a clause asks for (LIMIT, the ends of a window frame) have a meaning only as constants and are left as they are.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

/-- 意味: 列の番号の付け替え。`back` は、元の番号に戻すもの。どちらの向きにも戻るので、違う列が同じ番号になることも、番号の無くなる列もない。 -/
structure Renumber where
  to : ColId → ColId
  back : ColId → ColId
  back_to : ∀ i, back (to i) = i
  to_back : ∀ i, to (back i) = i

/-- 意味: 番号を元に戻す付け替え。 -/
def Renumber.symm (π : Renumber) : Renumber := ⟨π.back, π.to, π.to_back, π.back_to⟩

theorem Renumber.inj (π : Renumber) {i j : ColId} (h : π.to i = π.to j) : i = j := by rw [← π.back_to i, h, π.back_to]

theorem Renumber.to_eq (π : Renumber) {i j : ColId} : π.to i = π.to j ↔ i = j := ⟨π.inj, fun h => h ▸ rfl⟩

/-- 意味: `lo` から `mid` の手前までの番号を、`hi` の手前まで動かす付け替え。`mid` から `hi` の手前までの番号は、空いた所に移る。ほかの番号は変えない。

例: `turn 0 3 10` は、0、1、2 を 7、8、9 に、3 から 9 を 0 から 6 にする。 -/
def Renumber.turn (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) : Renumber where
  to i := if i < lo ∨ hi ≤ i then i else if i < mid then i + (hi - mid) else i - (mid - lo)
  back i := if i < lo ∨ hi ≤ i then i else if i < lo + (hi - mid) then i + (mid - lo) else i - (hi - mid)
  back_to i := by
    dsimp only [ColId] at *
    repeat' split
    all_goals omega
  to_back i := by
    dsimp only [ColId] at *
    repeat' split
    all_goals omega

variable (π : Renumber)

/-- 意味: 列の番号を付け替えたもの。 -/
def Col.renumber (c : Col) : Col := { c with id := π.to c.id }
def Head.renumber (h : Head) : Head := { h with all := h.all.map (Col.renumber π) }
def OrderItem.renumber (i : OrderItem) : OrderItem := { i with col := i.col.renumber π }
/-- The columns handed to a subquery, or those of a partition. -/
def renumberMarked (ps : List (Col × Bool)) : List (Col × Bool) := ps.map fun p => (p.1.renumber π, p.2)

mutual
def GroupingSet.renumber : GroupingSet → GroupingSet
  | .set cs => .set (cs.map (Col.renumber π))
  | .rollup ps => .rollup (ps.map (·.map (Col.renumber π)))
  | .cube ps => .cube (ps.map (·.map (Col.renumber π)))
  | .list is => .list (GroupingSet.renumbers is)
  | .product is => .product (GroupingSet.renumbers is)
def GroupingSet.renumbers : List GroupingSet → List GroupingSet
  | [] => []
  | a :: as => a.renumber :: GroupingSet.renumbers as
end

mutual
/-- 意味: 式の中の、どの深さの列の番号も付け替えたもの。 -/
def Expr.renumber : Expr → Expr
  | .lit t v e f => .lit t v e f
  | .col c k => .col (c.renumber π) k
  | .call f t as => .call f t (Expr.renumbers as)
  | .cast t a s => .cast t a.renumber s
  | .makeStruct t as => .makeStruct t (Expr.renumbers as)
  | .getField t a i => .getField t a.renumber i
  | .withExpr t vs a b => .withExpr t (Expr.renumberColumns vs) a.renumber b.renumber
  | .subquery t k ps none s => .subquery t k (renumberMarked π ps) none s.renumber
  | .subquery t k ps (some a) s => .subquery t k (renumberMarked π ps) (some a.renumber) s.renumber
def Expr.renumbers : List Expr → List Expr
  | [] => []
  | a :: as => a.renumber :: Expr.renumbers as
def Agg.renumber : Agg → Agg
  | .mk f t as d n hv is l => .mk f t (Expr.renumbers as) d n hv (is.map (OrderItem.renumber π)) l
def Agg.renumbers : List Agg → List Agg
  | [] => []
  | a :: as => a.renumber :: Agg.renumbers as
def Win.renumber : Win → Win
  | .mk f t as d n fr => .mk f t (Expr.renumbers as) d n fr
def WinGroup.renumber : WinGroup → WinGroup
  | .mk p is fs => .mk (p.map (renumberMarked π)) (is.map (·.map (OrderItem.renumber π))) (WinGroup.renumberWins fs)
def WinGroup.renumberWins : List (Col × Win) → List (Col × Win)
  | [] => []
  | (c, w) :: ws => (c.renumber π, w.renumber) :: WinGroup.renumberWins ws
def WinGroup.renumbers : List WinGroup → List WinGroup
  | [] => []
  | g :: gs => g.renumber :: WinGroup.renumbers gs
def TvfArg.renumbers : List TvfArg → List TvfArg
  | [] => []
  | .scalar e :: as => .scalar e.renumber :: TvfArg.renumbers as
  | .relation s cs :: as => .relation s.renumber (cs.map (Col.renumber π)) :: TvfArg.renumbers as
  | .model n i :: as => .model n i :: TvfArg.renumbers as
/-- 意味: 走査の中の、どの深さの列の番号も付け替えたもの。テーブルの列の位置と、名前は変えない。 -/
def Scan.renumber : Scan → Scan
  | .singleRow h => .singleRow (h.renumber π)
  | .table h n a is => .table (h.renumber π) n a is
  | .filter h i p => .filter (h.renumber π) i.renumber p.renumber
  | .project h cs i => .project (h.renumber π) (Expr.renumberColumns cs) i.renumber
  | .join h k l r none u => .join (h.renumber π) k l.renumber r.renumber none u
  | .join h k l r (some p) u => .join (h.renumber π) k l.renumber r.renumber (some p.renumber) u
  | .aggregate h i ks as => .aggregate (h.renumber π) i.renumber (Expr.renumberColumns ks) (Agg.renumberColumns as)
  | .grouping h i ks as gs cs b => .grouping (h.renumber π) i.renumber (Expr.renumberColumns ks) (Agg.renumberColumns as) (GroupingSet.renumbers π gs)
      (cs.map fun c => (c.1.renumber π, c.2.renumber π)) b.renumber
  | .keyed h s b => .keyed (h.renumber π) s.renumber b.renumber
  | .analytic h i gs => .analytic (h.renumber π) i.renumber (WinGroup.renumbers gs)
  | .setOp h k is => .setOp (h.renumber π) k (Scan.renumberSides is)
  | .array h none as es off none out => .array (h.renumber π) none (Expr.renumbers as) (es.map (Col.renumber π)) (off.map (Col.renumber π)) none out
  | .array h none as es off (some p) out => .array (h.renumber π) none (Expr.renumbers as) (es.map (Col.renumber π)) (off.map (Col.renumber π)) (some p.renumber) out
  | .array h (some i) as es off none out => .array (h.renumber π) (some i.renumber) (Expr.renumbers as) (es.map (Col.renumber π)) (off.map (Col.renumber π)) none out
  | .array h (some i) as es off (some p) out =>
    .array (h.renumber π) (some i.renumber) (Expr.renumbers as) (es.map (Col.renumber π)) (off.map (Col.renumber π)) (some p.renumber) out
  | .withs h es q => .withs (h.renumber π) (Scan.renumberEntries es) q.renumber
  | .withRef h n => .withRef (h.renumber π) n
  | .recursive h b st => .recursive (h.renumber π) (Scan.renumberSides b) (Scan.renumberSides st)
  | .recursiveRef h => .recursiveRef (h.renumber π)
  | .tvf h n a rs out as is sig => .tvf (h.renumber π) n a rs out (TvfArg.renumbers as) is sig
  | .orderBy h i is => .orderBy (h.renumber π) i.renumber (is.map (OrderItem.renumber π))
  | .limit h i c d => .limit (h.renumber π) i.renumber c d
  | .pivot h i ks as t vs cs => .pivot (h.renumber π) i.renumber (Expr.renumberColumns ks) (Agg.renumbers as) t.renumber (Expr.renumbers vs)
      (cs.map fun c => (c.1.renumber π, c.2))
  | .unpivot h i vs c ls as ps n => .unpivot (h.renumber π) i.renumber (vs.map (Col.renumber π)) (c.renumber π) (Expr.renumbers ls)
      (as.map (·.map (Col.renumber π))) (Expr.renumberColumns ps) n
  | .sample h i m z u => .sample (h.renumber π) i.renumber m z.renumber u
def Expr.renumberColumns : List (Col × Expr) → List (Col × Expr)
  | [] => []
  | (c, e) :: cs => (c.renumber π, e.renumber) :: Expr.renumberColumns cs
def Agg.renumberColumns : List (Col × Agg) → List (Col × Agg)
  | [] => []
  | (c, a) :: cs => (c.renumber π, a.renumber) :: Agg.renumberColumns cs
def Scan.renumberSides : List (Scan × List Col) → List (Scan × List Col)
  | [] => []
  | (s, cs) :: is => (s.renumber, cs.map (Col.renumber π)) :: Scan.renumberSides is
def Scan.renumberEntries : List (String × Scan) → List (String × Scan)
  | [] => []
  | (n, s) :: es => (n, s.renumber) :: Scan.renumberEntries es
end

/-- 意味: 行の値を、付け替えた番号の列に移したもの。 -/
def Asn.renumber (r : Asn) : Asn := fun i => r (π.back i)

/-- 意味: 走査の結果の行を、それぞれ付け替えた番号の列に移したもの。エラーはそのまま。 -/
def renumberRows (res : Except Err (List Asn)) : Except Err (List Asn) := res.map (·.map (Asn.renumber π))

mutual
/-- 意味: 問い合わせを評価する場所の、`WITH` の問い合わせと外側の行の列の番号を付け替えたもの。テーブルの内容は変えない。 -/
def Ctx.renumber : Ctx → Ctx
  | .mk T w => .mk T (Ctx.renumberWiths w)
def Ctx.renumberWiths : List (String × Scan × Asn × Ctx) → List (String × Scan × Asn × Ctx)
  | [] => []
  | (n, s, o, c) :: w => (n, s.renumber π, o.renumber π, c.renumber) :: Ctx.renumberWiths w
end

/-! ## Back to the old numbers -/

variable {π}

theorem Col.renumber_back (c : Col) : (c.renumber π).renumber π.symm = c := by simp [Col.renumber, Renumber.symm, π.back_to]
theorem cols_back (cs : List Col) : (cs.map (Col.renumber π)).map (Col.renumber π.symm) = cs := by
  rw [List.map_map, show Col.renumber π.symm ∘ Col.renumber π = id from funext Col.renumber_back, List.map_id]
theorem colss_back (cs : List (List Col)) : (cs.map (·.map (Col.renumber π))).map (·.map (Col.renumber π.symm)) = cs := by
  rw [List.map_map, show (fun c : List Col => c.map (Col.renumber π.symm)) ∘ (fun c => c.map (Col.renumber π)) = id from funext cols_back, List.map_id]
theorem Head.renumber_back (h : Head) : (h.renumber π).renumber π.symm = h := by simp only [Head.renumber, cols_back]
theorem OrderItem.renumber_back (i : OrderItem) : (i.renumber π).renumber π.symm = i := by simp only [OrderItem.renumber, Col.renumber_back]
theorem items_back (is : List OrderItem) : (is.map (OrderItem.renumber π)).map (OrderItem.renumber π.symm) = is := by
  rw [List.map_map, show OrderItem.renumber π.symm ∘ OrderItem.renumber π = id from funext OrderItem.renumber_back, List.map_id]
theorem marked_back (ps : List (Col × Bool)) : renumberMarked π.symm (renumberMarked π ps) = ps := by
  simp only [renumberMarked, List.map_map, Function.comp_def, Col.renumber_back, List.map_id']
theorem Asn.renumber_back (r : Asn) : (r.renumber π).renumber π.symm = r := by funext i; simp [Asn.renumber, Renumber.symm, π.back_to]
theorem rows_back (l : List Asn) : (l.map (Asn.renumber π)).map (Asn.renumber π.symm) = l := by
  rw [List.map_map, show Asn.renumber π.symm ∘ Asn.renumber π = id from funext Asn.renumber_back, List.map_id]
theorem renumberRows_back (res : Except Err (List Asn)) : renumberRows π.symm (renumberRows π res) = res := by
  cases res with
  | error e => rfl
  | ok l => exact congrArg Except.ok (rows_back l)

mutual
theorem GroupingSet.renumber_back : ∀ g : GroupingSet, (g.renumber π).renumber π.symm = g
  | .set cs => by simp only [GroupingSet.renumber, cols_back]
  | .rollup ps | .cube ps => by simp only [GroupingSet.renumber, colss_back]
  | .list is | .product is => by simp only [GroupingSet.renumber, GroupingSet.renumbers_back is]
theorem GroupingSet.renumbers_back : ∀ gs : List GroupingSet, GroupingSet.renumbers π.symm (GroupingSet.renumbers π gs) = gs
  | [] => by simp only [GroupingSet.renumbers]
  | g :: gs => by simp only [GroupingSet.renumbers, g.renumber_back, GroupingSet.renumbers_back gs]
end

mutual
theorem Expr.renumber_back : ∀ a : Expr, (a.renumber π).renumber π.symm = a
  | .lit .. => by simp only [Expr.renumber]
  | .col .. => by simp only [Expr.renumber, Col.renumber_back]
  | .call _ _ as | .makeStruct _ as => by simp only [Expr.renumber, Expr.renumbers_back as]
  | .cast _ a _ | .getField _ a _ => by simp only [Expr.renumber, a.renumber_back]
  | .withExpr _ vs a b => by simp only [Expr.renumber, Expr.renumberColumns_back vs, a.renumber_back, b.renumber_back]
  | .subquery _ _ _ none s => by simp only [Expr.renumber, marked_back, s.renumber_back]
  | .subquery _ _ _ (some a) s => by simp only [Expr.renumber, marked_back, a.renumber_back, s.renumber_back]
theorem Expr.renumbers_back : ∀ as : List Expr, Expr.renumbers π.symm (Expr.renumbers π as) = as
  | [] => by simp only [Expr.renumbers]
  | a :: as => by simp only [Expr.renumbers, a.renumber_back, Expr.renumbers_back as]
theorem Agg.renumber_back : ∀ a : Agg, (a.renumber π).renumber π.symm = a
  | .mk _ _ as _ _ _ _ _ => by simp only [Agg.renumber, Expr.renumbers_back as, items_back]
theorem Agg.renumbers_back : ∀ as : List Agg, Agg.renumbers π.symm (Agg.renumbers π as) = as
  | [] => by simp only [Agg.renumbers]
  | a :: as => by simp only [Agg.renumbers, a.renumber_back, Agg.renumbers_back as]
theorem Win.renumber_back : ∀ a : Win, (a.renumber π).renumber π.symm = a
  | .mk _ _ as _ _ _ => by simp only [Win.renumber, Expr.renumbers_back as]
theorem WinGroup.renumber_back : ∀ a : WinGroup, (a.renumber π).renumber π.symm = a
  | .mk p is fs => by
    simp only [WinGroup.renumber, WinGroup.renumberWins_back fs, Option.map_map]
    congr 1
    · cases p <;> simp [marked_back]
    · cases is with
      | none => rfl
      | some is => simp only [Option.map_some, Function.comp_apply, items_back]
theorem WinGroup.renumberWins_back : ∀ as : List (Col × Win), WinGroup.renumberWins π.symm (WinGroup.renumberWins π as) = as
  | [] => by simp only [WinGroup.renumberWins]
  | (c, a) :: as => by simp only [WinGroup.renumberWins, c.renumber_back, a.renumber_back, WinGroup.renumberWins_back as]
theorem WinGroup.renumbers_back : ∀ as : List WinGroup, WinGroup.renumbers π.symm (WinGroup.renumbers π as) = as
  | [] => by simp only [WinGroup.renumbers]
  | a :: as => by simp only [WinGroup.renumbers, a.renumber_back, WinGroup.renumbers_back as]
theorem TvfArg.renumbers_back : ∀ as : List TvfArg, TvfArg.renumbers π.symm (TvfArg.renumbers π as) = as
  | [] => by simp only [TvfArg.renumbers]
  | .scalar a :: as => by simp only [TvfArg.renumbers, a.renumber_back, TvfArg.renumbers_back as]
  | .relation a _ :: as => by simp only [TvfArg.renumbers, a.renumber_back, cols_back, TvfArg.renumbers_back as]
  | .model .. :: as => by simp only [TvfArg.renumbers, TvfArg.renumbers_back as]
theorem Scan.renumber_back : ∀ s : Scan, (s.renumber π).renumber π.symm = s
  | .singleRow _ | .table .. | .withRef .. | .recursiveRef _ => by simp only [Scan.renumber, Head.renumber_back]
  | .recursive _ b st => by simp only [Scan.renumber, Head.renumber_back, Scan.renumberSides_back b, Scan.renumberSides_back st]
  | .filter _ i p => by simp only [Scan.renumber, Head.renumber_back, i.renumber_back, p.renumber_back]
  | .project _ cs i => by simp only [Scan.renumber, Head.renumber_back, i.renumber_back, Expr.renumberColumns_back cs]
  | .join _ _ l r none _ => by simp only [Scan.renumber, Head.renumber_back, l.renumber_back, r.renumber_back]
  | .join _ _ l r (some p) _ => by simp only [Scan.renumber, Head.renumber_back, l.renumber_back, r.renumber_back, p.renumber_back]
  | .aggregate _ i ks as => by simp only [Scan.renumber, Head.renumber_back, i.renumber_back, Expr.renumberColumns_back ks, Agg.renumberColumns_back as]
  | .grouping _ i ks as gs cs b => by
    simp only [Scan.renumber, Head.renumber_back, i.renumber_back, Expr.renumberColumns_back ks, Agg.renumberColumns_back as, b.renumber_back,
      GroupingSet.renumbers_back gs, List.map_map, Function.comp_def, Col.renumber_back, List.map_id']
  | .keyed _ s b => by simp only [Scan.renumber, Head.renumber_back, s.renumber_back, b.renumber_back]
  | .analytic _ i gs => by simp only [Scan.renumber, Head.renumber_back, i.renumber_back, WinGroup.renumbers_back gs]
  | .setOp _ _ is => by simp only [Scan.renumber, Head.renumber_back, Scan.renumberSides_back is]
  | .array _ none as _ off none _ => by
    cases off <;> simp only [Scan.renumber, Head.renumber_back, Expr.renumbers_back as, cols_back, Option.map_none, Option.map_some, Col.renumber_back]
  | .array _ none as _ off (some p) _ => by
    cases off <;> simp only [Scan.renumber, Head.renumber_back, Expr.renumbers_back as, cols_back, p.renumber_back, Option.map_none, Option.map_some, Col.renumber_back]
  | .array _ (some i) as _ off none _ => by
    cases off <;> simp only [Scan.renumber, Head.renumber_back, i.renumber_back, Expr.renumbers_back as, cols_back, Option.map_none, Option.map_some, Col.renumber_back]
  | .array _ (some i) as _ off (some p) _ => by
    cases off <;> simp only [Scan.renumber, Head.renumber_back, i.renumber_back, Expr.renumbers_back as, cols_back, p.renumber_back, Option.map_none, Option.map_some,
      Col.renumber_back]
  | .withs _ es q => by simp only [Scan.renumber, Head.renumber_back, Scan.renumberEntries_back es, q.renumber_back]
  | .tvf _ _ _ _ _ as _ _ => by simp only [Scan.renumber, Head.renumber_back, TvfArg.renumbers_back as]
  | .orderBy _ i _ => by simp only [Scan.renumber, Head.renumber_back, i.renumber_back, items_back]
  | .limit _ i _ _ => by simp only [Scan.renumber, Head.renumber_back, i.renumber_back]
  | .pivot _ i ks as t vs _ => by
    simp only [Scan.renumber, Head.renumber_back, i.renumber_back, Expr.renumberColumns_back ks, Agg.renumbers_back as, t.renumber_back, Expr.renumbers_back vs,
      List.map_map, Function.comp_def, Col.renumber_back, List.map_id']
  | .unpivot _ i _ _ ls _ ps _ => by
    simp only [Scan.renumber, Head.renumber_back, i.renumber_back, cols_back, colss_back, Col.renumber_back, Expr.renumbers_back ls, Expr.renumberColumns_back ps]
  | .sample _ i _ z _ => by simp only [Scan.renumber, Head.renumber_back, i.renumber_back, z.renumber_back]
theorem Expr.renumberColumns_back : ∀ as : List (Col × Expr), Expr.renumberColumns π.symm (Expr.renumberColumns π as) = as
  | [] => by simp only [Expr.renumberColumns]
  | (c, a) :: as => by simp only [Expr.renumberColumns, c.renumber_back, a.renumber_back, Expr.renumberColumns_back as]
theorem Agg.renumberColumns_back : ∀ as : List (Col × Agg), Agg.renumberColumns π.symm (Agg.renumberColumns π as) = as
  | [] => by simp only [Agg.renumberColumns]
  | (c, a) :: as => by simp only [Agg.renumberColumns, c.renumber_back, a.renumber_back, Agg.renumberColumns_back as]
theorem Scan.renumberSides_back : ∀ as : List (Scan × List Col), Scan.renumberSides π.symm (Scan.renumberSides π as) = as
  | [] => by simp only [Scan.renumberSides]
  | (a, _) :: as => by simp only [Scan.renumberSides, a.renumber_back, cols_back, Scan.renumberSides_back as]
theorem Scan.renumberEntries_back : ∀ as : List (String × Scan), Scan.renumberEntries π.symm (Scan.renumberEntries π as) = as
  | [] => by simp only [Scan.renumberEntries]
  | (_, a) :: as => by simp only [Scan.renumberEntries, a.renumber_back, Scan.renumberEntries_back as]
end

mutual
theorem Ctx.renumber_back : ∀ x : Ctx, (x.renumber π).renumber π.symm = x
  | .mk _ w => by simp only [Ctx.renumber, Ctx.renumberWiths_back w]
theorem Ctx.renumberWiths_back : ∀ w : List (String × Scan × Asn × Ctx), Ctx.renumberWiths π.symm (Ctx.renumberWiths π w) = w
  | [] => by simp only [Ctx.renumberWiths]
  | (_, s, o, c) :: w => by simp only [Ctx.renumberWiths, s.renumber_back, o.renumber_back, c.renumber_back, Ctx.renumberWiths_back w]
end

end Flowtract.GoogleSql.Tree

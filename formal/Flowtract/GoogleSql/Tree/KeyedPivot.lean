import Flowtract.GoogleSql.Tree.KeyedOnce
import Flowtract.GoogleSql.Tree.PlainPivot

/-!
# PIVOT with keys whose equal values differ

`PivotGroups.Ev` says PIVOT with the equality of the documentation for its keys (`KeyGroups.Ev`) and with the calls that read only the rows whose FOR expression has the value of IN (`pivotAggs`), without the
text the reader groups by and without its marks (`Agg.marked`). `keyedPivot_all`: the scan the reader writes loses no result of it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value Each World)

/-- 意味: キー `keys` の値の等しさで組にする `PIVOT` に許される結果。組ごとに 1 行で、作る列には、`FOR` の式の値が `IN` の値と同じ行だけの集約が入る。入力か、キーの式か、どれかの組の集約が失敗すれば、全体が失敗しうる。 -/
inductive PivotGroups.Ev (M : Meaning) (x : Ctx) (o : Asn) (h : Head) (i : Scan) (keys : List (Col × Expr)) (calls : List Agg) (target : Expr) (values : List Expr)
    (cols : List (Col × Int × Int)) : Except Err (List Asn) → Prop where
  | rows {as l g l'} : pivotAggs calls target values cols = some as → Scan.Ev M x o i (.ok l) → KeyGroups.Ev M x o keys as l (.ok g) → Delivered h g l' →
      PivotGroups.Ev M x o h i keys calls target values cols (.ok l')
  | groupErr {as l e} : pivotAggs calls target values cols = some as → Scan.Ev M x o i (.ok l) → KeyGroups.Ev M x o keys as l (.error e) →
      PivotGroups.Ev M x o h i keys calls target values cols (.error e)
  | inputErr {as e} : pivotAggs calls target values cols = some as → Scan.Ev M x o i (.error e) → PivotGroups.Ev M x o h i keys calls target values cols (.error e)

theorem KeyGroups.Ev.same {M : Meaning} {x : Ctx} {o : Asn} {keys : List (Col × Expr)} {as as' : List (Col × Agg)} (ha : AggsSame M x x as as') {l : List Asn} {res : Except Err (List Asn)}
    (hr : KeyGroups.Ev M x o keys as l res) : KeyGroups.Ev M x o keys as' l res := by
  cases hr with
  | keyErr h => exact .keyErr h
  | aggErr h1 h2 h3 => exact .aggErr h1 h2 (h3.same ha)
  | rows h1 h2 h3 h4 h5 =>
    refine .rows h1 h2 h3 h4 (Each.mono (fun k r ⟨shown, vs, e1, e2, e3, e4⟩ => ⟨shown, vs, e1, e2, e3.same ha, ?_⟩) h5)
    rw [e4, ha.cols]

/-- 題名: 値の等しいキーが違う値を持ちうるときの PIVOT は、許される結果を 1 つも失わない

変数:
* `D` — 変換が使う宣言
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `x` — 見えている名前とテーブル
* `o` — 外側の行
* `h` — 渡す列
* `i` — 入力
* `ks` — キー
* `calls` — 集約
* `t` — FOR の式
* `vs` — IN の値
* `cs` — 作る列
* `res` — 値の等しさで述べた PIVOT に許される結果 -/
theorem keyedPivot_all {D : Decls} {w : World} {node : String} {x : Ctx} {o : Asn} (hD : D.KeysOwn) (hf : Extern.leaves D.externs (builtin "$is_not_distinct_from") = true)
    {h : Head} {i : Scan} {ks : List (Col × Expr)} {calls : List Agg} {t : Expr} {vs : List Expr} {cs : List (Col × Int × Int)} (hx : ks.any (·.1.inexact) = true)
    (ha : pivotApart i.head ks calls t vs cs = true) {res : Except Err (List Asn)} (hr : PivotGroups.Ev (meaning D w node) x o h i ks calls t vs cs res) :
    Scan.Ev (meaning D w node) x o (readPivot h i ks calls t vs cs) res := by
  have marks : ∀ {as : List (Col × Agg)}, pivotAggs calls t vs cs = some as → AggsSame (meaning D w node) x x as (as.map fun a => (a.1, a.2.marked)) := fun {as} h1 => by
    refine Each.map_right.1 (each_self fun a hm => ?_)
    obtain ⟨⟨c, i, j⟩, -, h2⟩ := Each.of_mem (mapM_some.1 h1) a hm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
    obtain ⟨a', -, v, -, b, h3, h4⟩ := h2
    cases h4
    obtain ⟨f, ty, as, d, n, is, l, rfl, h5⟩ := whereSame_eq h3
    exact ⟨rfl, marked_same h5 (same_boolish hf)⟩
  have hk : ks ≠ [] := by rintro rfl; cases hx
  have main : ∀ {as : List (Col × Agg)}, pivotAggs calls t vs cs = some as → readPivot h i ks calls t vs cs = .keyed h (.pivot h i ks calls t vs cs)
      (keyedAggregate h i ks (as.map fun a => (a.1, a.2.marked))) ∧ ∀ {l res}, Scan.Ev (meaning D w node) x o i (.ok l) → KeyGroups.Ev (meaning D w node) x o ks as l res →
        Scan.Passes (meaning D w node) x o h (keyedAggregate h i ks (as.map fun a => (a.1, a.2.marked))) res := fun {as} h1 => by
    have hq : keysApart i.head ks (as.map fun a => (a.1, a.2.marked)) = true := by
      unfold pivotApart at ha; rw [h1, hx] at ha; simpa using ha
    exact ⟨by unfold readPivot; rw [h1]; exact ite_eq_left hx, fun h2 h3 => keyedAggregate_all hD hk hq h2 (h3.same (marks h1))⟩
  cases hr with
  | rows h1 h2 h3 h4 =>
    obtain ⟨e, h5⟩ := main h1
    rw [e]
    refine .keyed (h5 h2 h3 _ h4) ?_
    split <;> first | rfl | exact .refl _
  | groupErr h1 h2 h3 => obtain ⟨e, h5⟩ := main h1; rw [e]; exact .keyedErr (h5 h2 h3)
  | inputErr h1 h2 => rw [(main h1).1]; exact .keyedErr (keyedAggregate_input h2)

end Flowtract.GoogleSql.Tree

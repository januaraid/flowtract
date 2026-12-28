import Flowtract.GoogleSql.Core.ReadDecides

/-!
# Flowtract.GoogleSql.Core.ReadAgain — every row that reads may read an evaluation of its own

`Rel.sharedIn` lists where several rows read one row of an item. For each of these places but one it is shown here that the operator may read the row from another evaluation of
the item each time, and that nothing happens above it that could not happen where the item is computed once, as in the model: joins of every kind, for both sides together
(`Rel.read_joined_again`), `UNNEST` (`Rel.read_unnested_again`) and the table functions called for each row (`Rel.read_rowwise_again`). What the other evaluations have to give is
`Rel.Rereads`: the same values in the columns that are read there, which an item that is not `Rel.loose` in them always does (`Rel.rereads`).

The place without such a theorem is the row around a subquery that reads it: the model computes a subquery for one row around it, and cannot say that each row of the subquery saw
another evaluation of that row. There `Rel.sharedIn` counts all columns as read.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 行の並び `t` が、項目 `x` のほかの評価の行を、`x₀` のどの行にあたるかの順に並べたものであること。`t` は、同じノードでの、失敗しない 1 つの評価の行を並べ替えたもので、`i` 番目の行は、
`x₀` の `i` 番目の行と、列 `R` の値が同じである。ほかの列の値は、違ってよい。 -/
def Rel.Rereads (w : World) (db : Database) (node : String) (out : Cells) (R : Columns) (x : Rel) (x₀ t : List Row) : Prop :=
  (∃ ch s, s.node = node ∧ (x.den w db ch s out).errs = [] ∧ t.Perm (x.den w db ch s out).rows) ∧ t.map (mask R) = x₀.map (mask R)

/-- 題名: 読まれる列の値が計算し直しても変わらない項目は、ほかの評価のどの行の並びも、初めの評価の行に対応する順に並べられる

結合や `UNNEST` が、行ごとに別の評価の行を読むときの「同じ行」は、この対応のことである。項目 `x` が、列 `R` について、計算し直すと変わりうる問い合わせ（`Rel.loose`）でなければ、
失敗しないどの評価 `ch` の行にも、初めの評価 `c0` の行に 1 つずつ対応する並べ方があり、対応する 2 つの行は、`R` の値が同じである。

変数:
* `x` — 項目。例: 結合の片側の副問い合わせ
* `R` — その列のうち、いくつもの行に読まれるもの
* `c0`、`s0` — 初めの評価の、エンジンの選択と場所
* `ch`、`s` — ほかの評価の、エンジンの選択と場所。ノードは同じ -/
theorem Rel.rereads {w : World} {D : Decls} {db : Database} {R : Columns} {os xs : List SqlType} {same : Callee → Bool} (hw : w.Conforms D.contracts) (hs : D.SameFor same) (hd : D.Given db)
    {x : Rel} (hx : x.type? D os = some xs) (hl : x.loose ⟨fun _ => false, same⟩ R = false) {out : Row} (ho : CellsTyped out.full os) {c0 : Choice} {s0 : Site}
    (h0 : (x.den w db c0 s0 out.full).errs = []) (ch : Choice) (s : Site) (hn : s.node = s0.node) (h : (x.den w db ch s out.full).errs = []) :
    ∃ t, t.Perm (x.den w db ch s out.full).rows ∧ x.Rereads w db s0.node out.full R (x.den w db c0 s0 out.full).rows t := by
  have hb : db.BagEq db := fun n => by cases db n <;> simp
  obtain ⟨t, p, e⟩ := perm_lift (x.steady_seen hw hs hd hd hb hl hx Rel.outers_looks ch c0 s s0 out out hn ho ho (fun _ _ => rfl) h h0) rfl
  exact ⟨t, p, ⟨ch, s, hn, h, p⟩, e⟩

section
variable {w : World} {db : Database} {node : String} {out : Cells} {R : Columns} {x : Rel} {x₀ t : List Row}

theorem Rel.Rereads.length (h : x.Rereads w db node out R x₀ t) : t.length = x₀.length := by simpa using congrArg List.length h.2

theorem Rel.Rereads.at (h : x.Rereads w db node out R x₀ t) (i : Nat) : mask R (t.getD i []) = mask R (x₀.getD i []) := by
  have := congrArg (·[i]?) h.2
  simp only [List.getElem?_map] at this
  simp only [List.getD_eq_getElem?_getD]
  cases h1 : t[i]? <;> cases h2 : x₀[i]? <;> simp_all

theorem Rel.Rereads.typed {D : Decls} {os xs : List SqlType} (hw : w.Conforms D.contracts) (hd : D.Given db) (hx : x.type? D os = some xs) (ho : CellsTyped out os)
    (h : x.Rereads w db node out R x₀ t) {i : Nat} (hi : i < x₀.length) : (t.getD i []).Typed xs := by
  have hl := h.length
  obtain ⟨⟨ch, s, -, -, p⟩, -⟩ := h
  refine (x.den_given hw hd hx ch s ho).rows _ (p.mem_iff.1 ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hi)]
  exact List.getElem_mem _
end

private theorem by_number (l : List Row) : (List.range l.length).map (fun i => l.getD i []) = l := by
  refine List.ext_getElem (by simp) fun i h h' => ?_
  simp [h']

private theorem append_same {α : Type} {a a' b b' : List α} (h : a = a') (h' : b = b') : a ++ b = a' ++ b' := by rw [h, h']

private theorem typed_right : ∀ {a b : Row} {ts us : List SqlType}, a.length = ts.length → Row.Typed (a ++ b) (ts ++ us) → b.Typed us
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, e, h => typed_right (Nat.succ.inj e) h.2
  | [], _, _ :: _, _, e, _ => nomatch e
  | _ :: _, _, [], _, e, _ => nomatch e

/-! ## Joins -/

/-- 意味: 左の行 `l₀` と右の行 `r₀` の、結合 `k` の結果。ただし、左の `i` 番目の行と右の `j` 番目の行の組は、左の行を `ls i (j + 1)` から、右の行を `rs j (i + 1)` から読み、相手の無い行を残すときは、
`ls i 0` か `rs j 0` から読む。どの組も、自分のための評価を読む。`wl` と `wr` は、左と右の列の数。 -/
def Rel.joinedAgain (k : JoinKind) (wl wr : Nat) (on : CellFn) (l₀ r₀ : List Row) (ls rs : Nat → Nat → List Row) : List Row :=
  let pair := fun i j => (ls i (j + 1)).getD i [] ++ (rs j (i + 1)).getD j []
  let meets := fun i j => (on (Row.full (pair i j))).val.isTrue
  ((List.range l₀.length).flatMap fun i =>
      if ((List.range r₀.length).filter (meets i)).isEmpty && k.outerLeft then [(ls i 0).getD i [] ++ nulls wr] else ((List.range r₀.length).filter (meets i)).map (pair i)) ++
    if k.outerRight then ((List.range r₀.length).filter fun j => (List.range l₀.length).all fun i => !meets i j).map fun j => nulls wl ++ (rs j 0).getD j [] else []

private theorem joined_once {k : JoinKind} {wl wr : Nat} {on : CellFn} (l r : List Row) : Rel.joinedAgain k wl wr on l r (fun _ _ => l) (fun _ _ => r) =
    (l.flatMap fun a => Den.leftRows k.outerLeft wr a (Den.matched on a r)) ++
      if k.outerRight then (r.filter fun b => l.all fun a => !(on (Row.full (a ++ b))).val.isTrue).map (nulls wl ++ ·) else [] := by
  have hf : ∀ p : Row → Bool, r.filter p = ((List.range r.length).filter fun j => p (r.getD j [])).map fun j => r.getD j [] := fun p => by
    conv => lhs; rw [← by_number r, List.filter_map]
    rfl
  have ha : ∀ p : Row → Bool, l.all p = (List.range l.length).all fun i => p (l.getD i []) := fun p => by
    conv => lhs; rw [← by_number l, List.all_map]
    rfl
  have hm : ∀ f : Row → List Row, l.flatMap f = (List.range l.length).flatMap fun i => f (l.getD i []) := fun f => by
    conv => lhs; rw [← by_number l, List.flatMap_map]
  rw [hm, hf]
  simp only [Rel.joinedAgain, Den.leftRows, Den.matched, ha, hf, List.map_map, List.isEmpty_map, Function.comp_def]

/-- 題名: 結合の両側を、行の組ごとに計算し直しても、起こりうることは、1 回だけ計算したときに起こりうることに限られる

`step_read_again` が、所について、前提が無ければ読まれる列の値が同じだと述べることと、`Rel.read_decides_input` とを、結合についてつなぐ。結合の種類は問わない。相手の無い行を残す側の項目についても述べる。
左の `i` 番目の行と右の `j` 番目の行の組は、どちらの行も、その組のための評価（`ls i (j + 1)` と `rs j (i + 1)`）から読む。それぞれの評価は、結合の行のうち読まれる列 `T` と、結合の条件の読む列では、1 回だけの評価と同じ値を持つ
（`Rel.Rereads`。計算し直すと変わりうる項目でなければ、いつもそうなる：`Rel.rereads`）。このように作った行を、上の計画 `q` が読んで起こりうることは、両側を 1 回だけ計算したモデルの結合の行を読んでも、起こりうる。
結果の列 `R` の値も、成功するかも、起こりうるエラーも同じである。片方の側だけを計算し直すことは、もう片方の評価をどれも同じにした場合である。

結合の条件は、どの組でも、1 回だけの評価の組と同じ値になり、起こりうるエラーも同じである（結論の初めの部分）。だから、計算し直しが、条件に新しいエラーを加えることもない。

述べていないこと: 結合の入力の計算が失敗するとき。早く計算される、入力の行。

変数:
* `q` — 結合の結果を名前 `n` で読む計画。例: 結合の上の集約
* `k`、`wl`、`wr`、`on`、`l`、`r` — 結合の種類、左と右の列の数、条件、左と右の項目
* `T` — 結合の行のうち、`q` の読む列
* `cj`、`sj` — 両側を 1 回だけ計算する結合の、エンジンの選択と場所
* `ls`、`rs` — 行の組ごとの、左と右の項目の評価の行 -/
theorem Rel.read_joined_again {w : World} (q : Rel) {n : String} {us : List SqlType} {D : Decls} {db : Database} {R T : Columns} {os oj ts : List SqlType}
    (hw : w.Conforms D.contracts) (hd : D.Given db) (ht : q.type? (D.set n us) os = some ts) (hT : ∀ S, (Rel.scan n, S) ∈ q.partsIn R → S.Sub T)
    {k : JoinKind} {wl wr : Nat} {on : Expr} {l r : Rel} (hj : (Rel.join k wl wr on l r).type? D oj = some us) {out : Row} (hout : CellsTyped out.full oj)
    (cj : Choice) (sj : Site) (h0 : ((Rel.join k wl wr on l r).den w db cj sj out.full).errs = []) (ls rs : Nat → Nat → List Row)
    (hl : ∀ i j, l.Rereads w db sj.node out.full (fun i => T i || on.sees i) (l.den w db (cj.kid 0) (sj.left k) out.full).rows (ls i j))
    (hr : ∀ j i, r.Rereads w db sj.node out.full (fun i => T (wl + i) || on.sees (wl + i)) (r.den w db (cj.kid 1) (sj.right k) out.full).rows (rs j i))
    (s : Site) (o : Cells) (ho : CellsTyped o os) (ch : Choice) :
    let many := Rel.joinedAgain k wl wr (on.eval w.env out.full) (l.den w db (cj.kid 0) (sj.left k) out.full).rows (r.den w db (cj.kid 1) (sj.right k) out.full).rows ls rs
    let once := ((Rel.join k wl wr on l r).den w db cj sj out.full).rows
    (∀ i j, i < (l.den w db (cj.kid 0) (sj.left k) out.full).rows.length → on.eval w.env out.full (Row.full ((ls i (j + 1)).getD i [] ++ (rs j (i + 1)).getD j [])) =
      on.eval w.env out.full (Row.full ((l.den w db (cj.kid 0) (sj.left k) out.full).rows.getD i [] ++ (r.den w db (cj.kid 1) (sj.right k) out.full).rows.getD j []))) ∧
    ∃ w' ch', w.Varies w' ∧ (q.den w (db.set n many) ch s o).rows.map (mask R) = (q.den w' (db.set n once) ch' s o).rows.map (mask R) ∧
      (q.den w (db.set n many) ch s o).ok = (q.den w' (db.set n once) ch' s o).ok ∧ (q.den w (db.set n many) ch s o).errs = (q.den w' (db.set n once) ch' s o).errs := by
  intro many once
  have hg := Rel.den_good w db (.join k wl wr on l r) cj sj out h0
  have typed := ((Rel.join k wl wr on l r).den_given hw hd hj cj sj hout).rows
  obtain ⟨el, er, tl, tr, hwl, hwr, ton, hus⟩ : ∃ el er, l.type? D oj = some el ∧ r.type? D oj = some er ∧ wl = el.length ∧ wr = er.length ∧ on.type? oj (el ++ er) = some .bool ∧ us = el ++ er := by
    simp only [Rel.type?] at hj
    split at hj
    · split at hj
      · rename_i h
        exact ⟨_, _, ‹_›, ‹_›, h.1, h.2.1, h.2.2, (Option.some.inj hj).symm⟩
      · cases hj
    · cases hj
  generalize hA : (l.den w db (cj.kid 0) (sj.left k) out.full).rows = A at hl
  generalize hB : (r.den w db (cj.kid 1) (sj.right k) out.full).rows = B at hr
  have e : once = Rel.joinedAgain k wl wr (on.eval w.env out.full) A B (fun _ _ => A) fun _ _ => B := by
    rw [joined_once, ← hA, ← hB]
    show ((Rel.join k wl wr on l r).den w db cj sj out.full).rows = _
    simp only [Rel.den, Den.join] at hg ⊢
    simp only [Den.settle_rows, hg, ↓reduceIte]
  have hm : many = Rel.joinedAgain k wl wr (on.eval w.env out.full) A B ls rs := by show Rel.joinedAgain .. = _; rw [hA, hB]
  have la : ∀ i j, i < A.length → ((ls i j).getD i []).length = wl := fun i j hi => ((hl i j).typed hw hd tl hout hi).length.trans hwl.symm
  -- One pair, read from any evaluations.
  have pair : ∀ i j, i < A.length → mask (fun i => T i || on.sees i) ((ls i (j + 1)).getD i [] ++ (rs j (i + 1)).getD j []) = mask (fun i => T i || on.sees i) (A.getD i [] ++ B.getD j []) := fun i j hi =>
    mask_append ((hl i (j + 1)).at i) (by rw [la i _ hi]; exact (hr j (i + 1)).at j)
  have same : ∀ i j, i < A.length → on.eval w.env out.full (Row.full ((ls i (j + 1)).getD i [] ++ (rs j (i + 1)).getD j [])) = on.eval w.env out.full (Row.full (A.getD i [] ++ B.getD j [])) :=
    fun i j hi => Expr.eval_mask (o' := out) (p := fun i => decide (i < oj.length)) (fun _ _ => rfl) (Expr.type_outers ton) (R := fun i => T i || on.sees i) (fun i h => by simp [h]) (pair i j hi)
  have cond : ∀ i j, i < A.length → (on.eval w.env out.full (Row.full ((ls i (j + 1)).getD i [] ++ (rs j (i + 1)).getD j []))).val.isTrue = (on.eval w.env out.full (Row.full (A.getD i [] ++ B.getD j []))).val.isTrue :=
    fun i j hi => by rw [same i j hi]
  refine ⟨same, ?_⟩
  refine q.read_decides_input hw hd (fun x hx => ?_) (fun x hx => typed x hx) ht (fun S hS => .of_eq ?_) s o ho ch
  · subst hus
    rw [hm] at hx
    simp only [Rel.joinedAgain, List.mem_append, List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨i, hi, hx⟩ | hx
    · split at hx
      · rw [List.mem_singleton.1 hx, hwr]; exact row_append ((hl i 0).typed hw hd tl hout hi) (nulls_typed er)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact row_append ((hl i (j + 1)).typed hw hd tl hout hi) ((hr j (i + 1)).typed hw hd tr hout (List.mem_range.1 (List.mem_filter.1 hj).1))
    · split at hx
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        rw [hwl]; exact row_append (nulls_typed el) ((hr j 0).typed hw hd tr hout (List.mem_range.1 (List.mem_filter.1 hj).1))
      · cases hx
  · have sub : ∀ i, S i = true → (T i || on.sees i) = true := fun i hi => by simp [hT S hS i hi]
    have flat : ∀ {f g : Nat → List Row} {m : Nat}, (∀ i, i < m → (f i).map (mask S) = (g i).map (mask S)) → ((List.range m).flatMap f).map (mask S) = ((List.range m).flatMap g).map (mask S) := fun h => by
      rw [List.map_flatMap, List.map_flatMap]
      exact flat_through (m := id) (m' := id) rfl fun a ha a' _ x => by cases x; exact h a (List.mem_range.1 ha)
    rw [hm, show ((Rel.join k wl wr on l r).den w db cj sj out.full).rows = _ from e]
    dsimp only [Rel.joinedAgain]
    rw [List.map_append, List.map_append]
    refine append_same (flat fun i hi => ?_) ?_
    · simp only [cond i _ hi]
      split
      · exact congrArg (fun z => [z]) (mask_append (mask_mono sub ((hl i 0).at i)) rfl)
      · rw [List.map_map, List.map_map]
        exact List.map_congr_left fun j _ => mask_mono sub (pair i j hi)
    · split
      · have : ∀ j, ((List.range A.length).all fun i => !(on.eval w.env out.full (Row.full ((ls i (j + 1)).getD i [] ++ (rs j (i + 1)).getD j []))).val.isTrue) =
            (List.range A.length).all fun i => !(on.eval w.env out.full (Row.full (A.getD i [] ++ B.getD j []))).val.isTrue := fun j =>
          Bool.eq_iff_iff.2 (by
            simp only [List.all_eq_true]
            exact forall_congr' fun i => forall_congr' fun hi => by rw [cond i j (List.mem_range.1 hi)])
        simp only [this, List.map_map]
        refine List.map_congr_left fun j _ => mask_append rfl ?_
        rw [show (nulls wl).length = wl by simp [nulls]]
        exact mask_mono (fun i hi => sub _ hi) ((hr j 0).at j)
      · rfl

/-! ## What stands beside one row -/

/-- 意味: 行 `x₀` のそれぞれの後に、その行から作ったもの（`els i a` は、`i` 番目の行 `a` から作った行の並び）を 1 つずつ付けた行。ただし、`i` 番目の行の `j` 番目のものは、`i` 番目の行を `xs i j` から読んで、その後に付ける。
付けるものは、1 回だけの評価 `x₀` から作る。 -/
def Rel.besideAgain (els : Nat → Row → List Row) (x₀ : List Row) (xs : Nat → Nat → List Row) : List Row :=
  x₀.zipIdx.flatMap fun a => (els a.2 a.1).zipIdx.map fun e => (xs a.2 e.2).getD a.2 [] ++ e.1

/-- 意味: `UNNEST` が行 `a` の後に付けるもの。配列の要素とその番号。空の配列か NULL で、行を残すとき（`outer`）は、NULL の 1 行。 -/
def Rel.unnested (e : CellFn) (outer : Bool) (a : Row) : List Row := if (Den.elems (e a.full).val).isEmpty && outer then [nulls 2] else Den.elems (e a.full).val

private theorem beside_again {w : World} (q : Rel) {n : String} {D : Decls} {db : Database} {R T : Columns} {os ox ts xs us : List SqlType} {x : Rel} {node : String} {out : Row}
    (hw : w.Conforms D.contracts) (hd : D.Given db) (ht : q.type? (D.set n (xs ++ us)) os = some ts) (hT : ∀ S, (Rel.scan n, S) ∈ q.partsIn R → S.Sub T)
    (hx : x.type? D ox = some xs) (hout : CellsTyped out.full ox) {x₀ : List Row} (tx : ∀ r ∈ x₀, r.Typed xs) (els : Nat → Row → List Row) {once : List Row}
    (e : once = x₀.zipIdx.flatMap fun a => (els a.2 a.1).map (a.1 ++ ·)) (typed : ∀ r ∈ once, r.Typed (xs ++ us)) (rd : Nat → Nat → List Row)
    (h : ∀ i j, x.Rereads w db node out.full T x₀ (rd i j)) (s : Site) (o : Cells) (ho : CellsTyped o os) (ch : Choice) :
    ∃ w' ch', w.Varies w' ∧ (q.den w (db.set n (Rel.besideAgain els x₀ rd)) ch s o).rows.map (mask R) = (q.den w' (db.set n once) ch' s o).rows.map (mask R) ∧
      (q.den w (db.set n (Rel.besideAgain els x₀ rd)) ch s o).ok = (q.den w' (db.set n once) ch' s o).ok ∧
      (q.den w (db.set n (Rel.besideAgain els x₀ rd)) ch s o).errs = (q.den w' (db.set n once) ch' s o).errs := by
  have at0 : ∀ a ∈ x₀.zipIdx, a.2 < x₀.length ∧ x₀.getD a.2 [] = a.1 := fun a ha => by
    have := List.mem_zipIdx_iff_getElem?.1 ha
    exact ⟨(List.getElem?_eq_some_iff.1 this).1, by rw [List.getD_eq_getElem?_getD, this]; rfl⟩
  refine q.read_decides_input hw hd (fun y hy => ?_) typed ht (fun S hS => .of_eq ?_) s o ho ch
  · obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨el, hel, rfl⟩ := List.mem_map.1 hy
    refine row_append ((h _ _).typed hw hd hx hout (at0 a ha).1) (typed_right (tx a.1 (List.fst_mem_of_mem_zipIdx ha)).length (typed _ ?_))
    rw [e]
    exact List.mem_flatMap.2 ⟨a, ha, List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx hel)⟩
  · rw [e, Rel.besideAgain, List.map_flatMap, List.map_flatMap]
    refine flat_through (m := id) (m' := id) rfl fun a ha a' _ x => ?_
    cases x
    conv => rhs; rw [← List.zipIdx_map_fst 0 (els a.2 a.1)]
    simp only [List.map_map]
    refine List.map_congr_left fun el _ => mask_append ?_ rfl
    show mask S ((rd a.2 el.2).getD a.2 []) = mask S a.1
    rw [← (at0 a ha).2]
    exact mask_mono (hT S hS) ((h a.2 el.2).at a.2)

/-- 題名: `UNNEST` と並べた項目の行を、配列の要素ごとに計算し直しても、起こりうることは、1 回だけ計算したときに起こりうることに限られる

項目 `x` の `i` 番目の行の配列は、1 回だけ計算し、その `j` 番目の要素と並べる行は、その要素のための評価 `rd i j` から読む。評価は、`UNNEST` の結果のうち読まれる列 `T` では、1 回だけの評価と同じ値を持つ（`Rel.Rereads`、
`Rel.rereads`）。このように作った行を、上の計画 `q` が読んで起こりうることは、モデルの `UNNEST` の行を読んでも、起こりうる。`LEFT JOIN UNNEST` で、要素の無い行を残すときも同じである。

配列を 1 つの行について 1 回だけ読むことの根拠は、`Rel.grounds` にある。配列の式は 1 回だけの評価で計算するので、計算し直しが加えるエラーは無い。

述べていないこと: 配列そのものを、要素ごとに計算し直すとき。項目の計算が失敗するとき。早く計算される、入力の行。

変数:
* `q` — `UNNEST` の結果を名前 `n` で読む計画
* `e`、`outer`、`x` — 配列の式、要素の無い行を残すかどうか、項目
* `T` — `UNNEST` の結果のうち、`q` の読む列
* `cj`、`sj` — 1 回だけ計算するときの、エンジンの選択と場所
* `rd` — 行と要素の番号ごとの、項目の評価の行 -/
theorem Rel.read_unnested_again {w : World} (q : Rel) {n : String} {us : List SqlType} {D : Decls} {db : Database} {R T : Columns} {os ox ts : List SqlType}
    (hw : w.Conforms D.contracts) (hd : D.Given db) (ht : q.type? (D.set n us) os = some ts) (hT : ∀ S, (Rel.scan n, S) ∈ q.partsIn R → S.Sub T)
    {e : Expr} {outer : Bool} {x : Rel} (hj : (Rel.unnest e outer x).type? D ox = some us) {out : Row} (hout : CellsTyped out.full ox)
    (cj : Choice) (sj : Site) (h0 : ((Rel.unnest e outer x).den w db cj sj out.full).errs = []) (rd : Nat → Nat → List Row)
    (h : ∀ i j, x.Rereads w db sj.node out.full T (x.den w db (cj.kid 0) ((sj.at 0).under (!outer)) out.full).rows (rd i j))
    (s : Site) (o : Cells) (ho : CellsTyped o os) (ch : Choice) :
    let many := Rel.besideAgain (fun _ => Rel.unnested (e.eval w.env out.full) outer) (x.den w db (cj.kid 0) ((sj.at 0).under (!outer)) out.full).rows rd
    let once := ((Rel.unnest e outer x).den w db cj sj out.full).rows
    ∃ w' ch', w.Varies w' ∧ (q.den w (db.set n many) ch s o).rows.map (mask R) = (q.den w' (db.set n once) ch' s o).rows.map (mask R) ∧
      (q.den w (db.set n many) ch s o).ok = (q.den w' (db.set n once) ch' s o).ok ∧ (q.den w (db.set n many) ch s o).errs = (q.den w' (db.set n once) ch' s o).errs := by
  intro many once
  have hg := Rel.den_good w db (.unnest e outer x) cj sj out h0
  have typed := ((Rel.unnest e outer x).den_given hw hd hj cj sj hout).rows
  obtain ⟨xs, t, hx, rfl⟩ : ∃ xs t, x.type? D ox = some xs ∧ us = xs ++ [t, .int64] := by
    simp only [Rel.type?] at hj
    split at hj
    · split at hj
      · exact ⟨_, _, ‹_›, (Option.some.inj hj).symm⟩
      · cases hj
    · cases hj
  refine beside_again q hw hd ht hT hx hout ((x.den_given hw hd hx _ _ hout).rows) _ ?_ typed rd h s o ho ch
  show ((Rel.unnest e outer x).den w db cj sj out.full).rows = _
  simp only [Rel.den, Den.unnest, Den.settle_ok, Bool.and_eq_true] at hg ⊢
  simp only [Den.settle_rows, hg.1, ↓reduceIte]
  conv => lhs; rw [← List.zipIdx_map_fst 0 (x.den w db (cj.kid 0) ((sj.at 0).under (!outer)) out.full).rows, List.flatMap_map]
  refine flat_through (m := id) (m' := id) rfl fun a _ a' _ x => ?_
  cases x
  simp only [Den.unnestRow, Den.leftRows, Rel.unnested]
  split <;> rfl

/-- 題名: 行ごとに呼ぶ表関数の入力の行を、答えの行ごとに計算し直しても、起こりうることは、1 回だけ計算したときに起こりうることに限られる

項目 `x` の `i` 番目の行についての呼び出しは 1 回で、引数も 1 回だけ計算する。その答えの `j` 番目の行と並べる行は、その行のための評価 `rd i j` から読む。評価は、結果のうち読まれる列 `T` では、1 回だけの評価と同じ値を持つ
（`Rel.Rereads`、`Rel.rereads`）。このように作った行を、上の計画 `q` が読んで起こりうることは、モデルの行を読んでも、起こりうる。

引数を 1 つの行について 1 回だけ読むことの根拠は、`Rel.grounds` にある。引数は 1 回だけの評価で計算するので、計算し直しが加えるエラーは無い。

述べていないこと: 引数を、答えの行ごとに計算し直すとき。項目の計算が失敗するとき。早く計算される、入力の行。

変数:
* `q` — 表関数の結果を名前 `n` で読む計画
* `f`、`consts`、`is`、`m`、`x` — 表関数、その定数、引数の列、答えの列の数、項目
* `T` — 結果のうち、`q` の読む列
* `cj`、`sj` — 1 回だけ計算するときの、エンジンの選択と場所
* `rd` — 行と答えの番号ごとの、項目の評価の行 -/
theorem Rel.read_rowwise_again {w : World} (q : Rel) {n : String} {us : List SqlType} {D : Decls} {db : Database} {R T : Columns} {os ox ts : List SqlType}
    (hw : w.Conforms D.contracts) (hd : D.Given db) (ht : q.type? (D.set n us) os = some ts) (hT : ∀ S, (Rel.scan n, S) ∈ q.partsIn R → S.Sub T)
    {f : Callee} {consts : Row} {is : List Nat} {m : Nat} {x : Rel} (hj : (Rel.rowwise f consts is m x).type? D ox = some us) {out : Row} (hout : CellsTyped out.full ox)
    (cj : Choice) (sj : Site) (h0 : ((Rel.rowwise f consts is m x).den w db cj sj out.full).errs = []) (rd : Nat → Nat → List Row)
    (h : ∀ i j, x.Rereads w db sj.node out.full T (x.den w db (cj.kid 0) (sj.at 0) out.full).rows (rd i j))
    (s : Site) (o : Cells) (ho : CellsTyped o os) (ch : Choice) :
    let many := Rel.besideAgain (fun i a => Den.outRows (extRun w f consts sj i [Den.argRow is a])) (x.den w db (cj.kid 0) (sj.at 0) out.full).rows rd
    let once := ((Rel.rowwise f consts is m x).den w db cj sj out.full).rows
    ∃ w' ch', w.Varies w' ∧ (q.den w (db.set n many) ch s o).rows.map (mask R) = (q.den w' (db.set n once) ch' s o).rows.map (mask R) ∧
      (q.den w (db.set n many) ch s o).ok = (q.den w' (db.set n once) ch' s o).ok ∧ (q.den w (db.set n many) ch s o).errs = (q.den w' (db.set n once) ch' s o).errs := by
  intro many once
  have typed := ((Rel.rowwise f consts is m x).den_given hw hd hj cj sj hout).rows
  obtain ⟨xs, vs, hx, rfl⟩ : ∃ xs vs, x.type? D ox = some xs ∧ us = xs ++ vs := by
    simp only [Rel.type?] at hj
    split at hj
    · split at hj
      · split at hj
        · split at hj
          · exact ⟨_, _, ‹_›, (Option.some.inj hj).symm⟩
          · cases hj
        · cases hj
      · cases hj
    · cases hj
  exact beside_again q hw hd ht hT hx hout ((x.den_given hw hd hx _ _ hout).rows) _ (Rel.rowwise_rows h0).2.2 typed rd h s o ho ch

end Flowtract.GoogleSql.Core

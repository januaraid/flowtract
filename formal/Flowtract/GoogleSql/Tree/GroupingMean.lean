import Flowtract.GoogleSql.Tree.GroupingTotal
import Flowtract.GoogleSql.Tree.KeyedMean

/-!
# Flowtract.GoogleSql.Tree.GroupingMean — what GROUPING SETS, ROLLUP and CUBE mean, and that the union written for them loses nothing of it

`Scan.Ev` takes for the meaning of `.grouping` the meaning of the union the reader wrote (`groupingBody`). Here is a meaning that does not name the union, from the official pages:

* "Query syntax", GROUP BY GROUPING SETS: "`GROUP BY GROUPING SETS` works by taking a grouping list, generating grouping sets from it, and then producing a table as a union of queries grouped by
  each grouping set." "When evaluating the results for a particular grouping set, expressions that aren't in the grouping set are aggregated and produce a `NULL` placeholder." GROUP BY ROLLUP:
  "generating grouping sets from the prefixes inside this list"; "In the empty grouping set, all rows are aggregated down to a single group." CUBE: "it generates all grouping set combinations".
* "Aggregate functions", GROUPING: "If a groupable item in the `GROUP BY` clause is aggregated (and thus not grouped), this function returns `1`. Otherwise, this function returns `0`."
* The resolved AST, ResolvedAggregateScan: "for each item in <grouping_set_list>, output rows computing the same <aggregate_list> over the input rows using a particular grouping set."

`GroupingSets.Ev` says so with the input computed once. `grouping_all`: every result it permits, an error included, is permitted for the scan the reader makes. The union permits more: the input
may give other rows for each set.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value)

/-! ## The sets an item stands for -/

/-- 題名: ROLLUP が表す集合は、項目の並びの先頭からの部分のすべてである

変数:
* `ps` — ROLLUP の項目の並び
* `s` — グループ化の集合 -/
theorem rollup_sets {ps : List (List Col)} {s : List Col} : s ∈ (GroupingSet.rollup ps).expand ↔ ∃ qs, qs <+: ps ∧ s = qs.flatten := by
  simp only [GroupingSet.expand, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, -, rfl⟩; exact ⟨_, List.take_prefix n ps, rfl⟩
  · rintro ⟨qs, h, rfl⟩
    exact ⟨qs.length, by have := h.length_le; omega, by rw [← List.prefix_iff_eq_take.1 h]⟩

theorem mem_subsets {α : Type} : ∀ {as qs : List α}, qs ∈ subsets as ↔ qs.Sublist as
  | [], qs => by simp [subsets]
  | a :: as, qs => by
    simp only [subsets, List.mem_append, List.mem_map, mem_subsets, List.sublist_cons_iff]
    constructor
    · rintro (⟨r, h, rfl⟩ | h)
      · exact .inr ⟨r, rfl, h⟩
      · exact .inl h
    · rintro (h | ⟨r, rfl, h⟩)
      · exact .inr h
      · exact .inl ⟨r, h, rfl⟩

/-- 題名: CUBE が表す集合は、項目の並びからいくつかを選んだもののすべてである

変数:
* `ps` — CUBE の項目の並び
* `s` — グループ化の集合 -/
theorem cube_sets {ps : List (List Col)} {s : List Col} : s ∈ (GroupingSet.cube ps).expand ↔ ∃ qs : List (List Col), qs.Sublist ps ∧ s = qs.flatten := by
  simp only [GroupingSet.expand, List.mem_map, mem_subsets]
  exact ⟨fun ⟨q, h, e⟩ => ⟨q, h, e.symm⟩, fun ⟨q, h, e⟩ => ⟨q, h, e.symm⟩⟩

theorem subsets_length {α : Type} : ∀ as : List α, (subsets as).length = 2 ^ as.length
  | [] => rfl
  | a :: as => by simp only [subsets, List.length_append, List.length_map, subsets_length as, List.length_cons]; omega

/-! ## The meaning -/

/-- 意味: 集合 `set` の行。`r` は、集合にあるキーと集約の値。集合に無いキーは NULL、`GROUPING(k)` は、`k` が集合にあれば 0、無ければ 1（`outsideSet`）。 -/
def setRow (h : Head) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (calls : List (Col × Col)) (set : List Col) (r : Asn) : Asn :=
  ((r.only (⟨h.all.filter ((keys.filter (set.contains ·.1)).map (·.1) ++ aggs.map (·.1)).contains, false, []⟩ : Head).ids).with
    (.of ((outsideSet h keys calls set).map (·.1.id)) ((outsideSet h keys calls set).map fun c => c.2.map .int))).only (⟨h.all, false, []⟩ : Head).ids

/-- 意味: 入力の行 `l` を、1 つの集合 `set` でまとめた結果。

* `total` — 集合にキーが無ければ、行全体の集計が 1 行。入力に行が無いときは、行の無いことも許す（公式の文書と参照実装が一致しない）
* `groups` — 集合にキーがあれば、キーの値の等しさでまとめた結果（`KeyGroups.Ev`）。エラーも含む -/
inductive OneSet.Ev (M : Meaning) (x : Ctx) (o : Asn) (h : Head) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (calls : List (Col × Col)) (set : List Col) (l : List Asn) :
    Except Err (List Asn) → Prop where
  | total {vs res} : keys.filter (set.contains ·.1) = [] → Aggs.Ev M x o aggs l (.ok vs) →
      (res = [setRow h keys aggs calls set (.of (aggs.map (·.1.id)) vs)] ∨ (l = [] ∧ res = [])) → OneSet.Ev M x o h keys aggs calls set l (.ok res)
  | totalErr {e} : keys.filter (set.contains ·.1) = [] → Aggs.Ev M x o aggs l (.error e) → OneSet.Ev M x o h keys aggs calls set l (.error e)
  | groups {g} : keys.filter (set.contains ·.1) ≠ [] → KeyGroups.Ev M x o (keys.filter (set.contains ·.1)) aggs l (.ok g) →
      OneSet.Ev M x o h keys aggs calls set l (.ok (g.map (setRow h keys aggs calls set)))
  | groupsErr {e} : keys.filter (set.contains ·.1) ≠ [] → KeyGroups.Ev M x o (keys.filter (set.contains ·.1)) aggs l (.error e) →
      OneSet.Ev M x o h keys aggs calls set l (.error e)

/-- 意味: `GROUPING SETS`・`ROLLUP`・`CUBE` の付いた集約の結果。入力を 1 度だけ計算し、同じ行を、項目が表す集合ごとにまとめ、どの集合の行もすべて渡す。
同じ集合が 2 度現れれば、行も 2 度現れる。入力か、どれかの集合の集約が失敗すれば、全体が失敗しうる。 -/
inductive GroupingSets.Ev (M : Meaning) (x : Ctx) (o : Asn) (h : Head) (i : Scan) (keys : List (Col × Expr)) (aggs : List (Col × Agg)) (sets : List GroupingSet)
    (calls : List (Col × Col)) : Except Err (List Asn) → Prop where
  | rows {l outs vs res} : Scan.Ev M x o i (.ok l) → Core.Each (fun s out => OneSet.Ev M x o h keys aggs calls s l (.ok out)) (GroupingSet.expandAll sets) outs →
      outs.flatten.mapM (Asn.vals · h.ids) = some vs → res.Perm (vs.map (Asn.of h.ids)) → GroupingSets.Ev M x o h i keys aggs sets calls (.ok res)
  | inputErr {e} : Scan.Ev M x o i (.error e) → GroupingSets.Ev M x o h i keys aggs sets calls (.error e)
  | setErr {l s e} : Scan.Ev M x o i (.ok l) → s ∈ GroupingSet.expandAll sets → OneSet.Ev M x o h keys aggs calls s l (.error e) →
      GroupingSets.Ev M x o h i keys aggs sets calls (.error e)

/-! ## The union has it -/

variable {D : Decls} {w : Core.World} {node : String} {x : Ctx} {o : Asn} {h : Head} {i : Scan} {keys : List (Col × Expr)} {aggs : List (Col × Agg)}
  {sets : List GroupingSet} {calls : List (Col × Col)}

theorem no_key {set : List Col} (h0 : keys.filter (set.contains ·.1) = []) : ∀ k ∈ keys, k.1 ∉ set := fun k hk hs => by
  have := List.filter_eq_nil_iff.1 h0 k hk
  exact this (List.contains_iff_mem.2 hs)

theorem totalRow_eq {set : List Col} (h0 : keys.filter (set.contains ·.1) = []) (vs : List Value) :
    totalRow h keys aggs calls set vs = setRow h keys aggs calls set (.of (aggs.map (·.1.id)) vs) := by
  unfold totalRow setRow; rw [h0]; rfl

/-- The scan the union has for a set with keys. -/
theorem groupedBy_keys {set : List Col} (h0 : keys.filter (set.contains ·.1) ≠ []) :
    groupedBy h i keys aggs calls set = .project ⟨h.all, false, []⟩ ((outsideSet h keys calls set).map fun c => (c.1, outsideExpr c))
      (keyedAggregate ⟨h.all.filter ((keys.filter (set.contains ·.1)).map (·.1) ++ aggs.map (·.1)).contains, false, []⟩ i (keys.filter (set.contains ·.1)) aggs) := by
  unfold groupedBy
  dsimp only
  rw [ite_eq_right (by simpa using h0)]

theorem outside_values (M : Meaning) (r : Asn) (l : List (Col × Option Int)) :
    Exprs.Ev M x o r ((l.map fun c => (c.1, outsideExpr c)).map (·.2)) (.ok (l.map fun c => c.2.map .int)) := by
  rw [List.map_map]
  refine (exprs_is ?_ _).2 rfl
  induction l with
  | nil => trivial
  | cons c l ih => obtain ⟨c, v⟩ := c; exact ⟨by cases v <;> exact is_lit rfl, ih⟩

theorem oneSet_all (hD : D.TotalsOwn) (hO : D.KeysOwn) (hk : PlainKeys keys) (hn : ((keys.map (·.1) ++ aggs.map (·.1)).map (·.id)).Nodup) {set : List Col} {l : List Asn}
    {res : Except Err (List Asn)} (hi : Scan.Ev (meaning D w node) x o i (.ok l)) (hs : OneSet.Ev (meaning D w node) x o h keys aggs calls set l res) :
    Scan.Ev (meaning D w node) x o (groupedBy h i keys aggs calls set) res := by
  have hk' : PlainKeys (keys.filter (set.contains ·.1)) := fun k hm => hk k (List.mem_filter.1 hm).1
  have hn' : (((keys.filter (set.contains ·.1)).map (·.1) ++ aggs.map (·.1)).map (·.id)).Nodup := hn.sublist (((List.filter_sublist.map _).append (List.Sublist.refl _)).map _)
  cases hs with
  | total h0 h1 h2 =>
    refine (groupedTotal_iff hD (no_key h0)).2 (.inr ⟨l, _, hi, h1, ?_⟩)
    rw [totalRow_eq h0]
    exact h2.imp (congrArg _) fun h => ⟨h.1, congrArg _ h.2⟩
  | totalErr h0 h1 => exact (groupedTotal_iff hD (no_key h0)).2 (.inl ⟨_, rfl, .inr ⟨l, hi, h1⟩⟩)
  | groupsErr h0 h1 => rw [groupedBy_keys h0]; exact project_err.2 (.inl (keyedAggregate_all hO hk' h0 hn' hi h1))
  | @groups g h0 h1 =>
    rw [groupedBy_keys h0]
    let ids := (⟨h.all.filter ((keys.filter (set.contains ·.1)).map (·.1) ++ aggs.map (·.1)).contains, false, []⟩ : Head).ids
    refine .project (l := g.map (Asn.only ids)) (k := g.map fun r => (r.only ids).with (.of ((outsideSet h keys calls set).map (·.1.id)) ((outsideSet h keys calls set).map fun c => c.2.map .int)))
      (keyedAggregate_all hO hk' h0 hn' hi h1 _ (List.Perm.refl _)) (computed_ok.2 ?_) ?_
    · clear h1
      induction g with
      | nil => trivial
      | cons r g ih => exact ⟨⟨_, outside_values _ _ _, by rw [List.map_map]; rfl⟩, ih⟩
    · show List.Perm _ _
      rw [List.map_map]; exact List.Perm.refl _

private theorem sets_all {R S : List Col → List Asn → Prop} (H : ∀ a b, R a b → S a b) : ∀ {l : List (List Col)} {m : List (List Asn)}, Core.Each R l m → Core.Each S l m
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨H _ _ h.1, sets_all H h.2⟩

theorem inputs_sets {M : Meaning} {f : List Col → Scan} : ∀ {ss : List (List Col)} {outs : List (List Asn)} {vs}, Core.Each (fun s out => Scan.Ev M x o (f s) (.ok out)) ss outs →
    outs.flatten.mapM (Asn.vals · h.ids) = some vs → Inputs.Ev M x o (ss.map fun s => (f s, h.all)) (.ok vs)
  | [], [], _, _, h => by cases h; exact .nil
  | s :: ss, out :: outs, vs, ⟨h1, h2⟩, h => by
    rw [List.flatten_cons, List.mapM_append] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .cons h1 hv (inputs_sets h2 hv')

/-- 題名: GROUPING SETS、ROLLUP、CUBE の走査は、公式の文書から書いた意味の許す結果を、エラーも含めて、どれも許す

**The union the reader writes for `GROUPING SETS`, `ROLLUP` and `CUBE` loses no result of `GroupingSets.Ev`.**

変数:
* `D` — 宣言
* `w`、`node` — 世界と、ノードの名前
* `x`、`o` — 走査の外側
* `h` — 渡す列
* `i` — 入力
* `keys`、`aggs` — キーと、作成者の書いた集約
* `sets` — GROUPING SETS などの項目
* `calls` — `GROUPING` の呼び出し
* `res` — 許される結果 -/
theorem grouping_all (hD : D.TotalsOwn) (hO : D.KeysOwn) (hk : PlainKeys keys) (hn : ((keys.map (·.1) ++ aggs.map (·.1)).map (·.id)).Nodup)
    (hs : GroupingSet.expandAll sets ≠ []) {res : Except Err (List Asn)}
    (hr : GroupingSets.Ev (meaning D w node) x o h i keys aggs sets calls res) :
    Scan.Ev (meaning D w node) x o (.grouping h i keys aggs sets calls (groupingBody h i keys aggs sets calls)) res := by
  have err : ∀ {s : List Col} {e}, s ∈ GroupingSet.expandAll sets → Scan.Ev (meaning D w node) x o (groupedBy h i keys aggs calls s) (.error e) →
      Scan.Ev (meaning D w node) x o (.grouping h i keys aggs sets calls (groupingBody h i keys aggs sets calls)) (.error e) := fun hm he =>
    .groupingErr (.unionErr (.err (List.mem_map.2 ⟨_, hm, rfl⟩) he))
  cases hr with
  | rows h1 h2 h3 h4 =>
    exact .grouping (.unionAll (inputs_sets (sets_all (fun _ _ => oneSet_all hD hO hk hn h1) h2) h3) h4) (by split <;> first | rfl | exact List.Perm.refl _)
  | setErr h1 h2 h3 => exact err h2 (oneSet_all hD hO hk hn h1 h3)
  | inputErr h1 =>
    obtain ⟨s, hm⟩ := List.exists_mem_of_ne_nil _ hs
    refine err hm ?_
    by_cases h0 : keys.filter (s.contains ·.1) = []
    · exact (groupedTotal_iff hD (no_key h0)).2 (.inl ⟨_, rfl, .inl h1⟩)
    · rw [groupedBy_keys h0]; exact project_err.2 (.inl (keyedAggregate_input (fun k hm => hk k (List.mem_filter.1 hm).1) h1))

end Flowtract.GoogleSql.Tree

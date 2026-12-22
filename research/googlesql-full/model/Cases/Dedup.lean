import GModel.Lemmas

/-!
# P1. Deduplication: the latest version of every order

    SELECT * FROM raw.orders
    QUALIFY ROW_NUMBER() OVER (PARTITION BY order_id ORDER BY updated_at DESC) = 1

Columns: `order_id`, `updated_at` (here a DATE), `status`. Resolved form: FilterScan over
AnalyticScan. Requirements: one row per order, every order is there, and the row is one of
the latest of its order. What does **not** hold: that the row is determined, when two
versions have the same time.
-/

namespace Cases.Dedup

open GModel

/-- `src`: the table read (`orders` in this case). -/
def numbered (src : String) : Rel := .window [.col 0] [(.col 1, ⟨true⟩)] .rowNumber (.table src)

def query (src : String) : Rel := .filter (.call .eq [.col 3, .lit (.int 1)]) (numbered src)

def schema : List Ty := [.int64, .date, .string]

def Post (orders out : Table) : Prop :=
  (out.map (·[0]?)).Nodup ∧
  (∀ r ∈ orders, ∃ o ∈ out, o[0]? = r[0]? ∧ ∃ x y, r[1]? = some x ∧ o[1]? = some y ∧ x.le y = true) ∧
  (∀ o ∈ out, o.take 3 ∈ orders)

-- begin proof
theorem width {r : Row} (h : Val.hasTypes r schema = true) : ∃ a b c, r = [a, b, c] := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [schema, Val.hasTypes] at h ⊢

theorem Post.perm {orders s t : Table} (h : s.Perm t) : Post orders s → Post orders t := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨(h.map _).nodup_iff.1 h1, fun r hr => ?_, fun o ho => h3 o (h.mem_iff.2 ho)⟩
  obtain ⟨o, ho, hx⟩ := h2 r hr
  exact ⟨o, h.mem_iff.1 ho, hx⟩

/-- Every numbered row — also one the filter drops — has the three columns and a number. -/
theorem numbered_rows (w : World) (ch : Choice) {db : Database} {src : String} {orders : Table}
    (hdb : db src = some orders) (hs : ∀ r ∈ orders, Val.hasTypes r schema = true) {p : List Nat} :
    ∀ r ∈ ((numbered src).den w ch db p []).reach, ∃ a b c i, r = [a, b, c, .int i] ∧ [a, b, c] ∈ orders := by
  intro r hr
  simp only [numbered, Rel.den, hdb, Den.window_leaf, Den.windowOf, List.mem_map, List.mem_flatMap] at hr
  obtain ⟨x, ⟨s, ⟨k, -, rfl⟩, ⟨r, i⟩, hy, rfl⟩, rfl⟩ := hr
  have hm := (Den.mem_groupOf.1 ((Den.sorted_perm (ch.perm _) _).mem_iff.1 (List.fst_mem_of_mem_zipIdx hy))).1
  obtain ⟨a, b, c, rfl⟩ := width (hs r hm)
  exact ⟨a, b, c, _, rfl, hm⟩

theorem verified (w : World) (db : Database) {src : String} (orders : Table) (hdb : db src = some orders)
    (hs : ∀ r ∈ orders, Val.hasTypes r schema = true) : Verified w (query src) db (Post orders) := by
  refine Rel.verified (fun _ _ => Post.perm) fun ch => ?_
  let key : List RowFn := [fun r => (Expr.col 0).den w r]
  let ord : List RowFn := [fun r => (Expr.col 1).den w r]
  have hw : ∀ r ∈ orders, r.length = 3 := fun r hr => by obtain ⟨a, b, c, rfl⟩ := width (hs r hr); rfl
  have hwin := numbered_rows w ch hdb hs (p := [0])
  simp only [numbered, Rel.den, hdb, List.nil_append] at hwin
  have hcond : ∀ a b c i, ((Expr.call .eq [.col 3, .lit (.int 1)]).den w [a, b, c, .int i]) =
      ⟨.bool (decide (i = 1)), true, []⟩ := fun a b c i => by
    simp [Expr.den, Expr.denList, EDen.call, EDen.ofRes, EDen.pure, Fn.app, cmp, strict2, eqV]
  constructor
  · simp only [Rel.run, query, numbered, Rel.den, hdb, Den.filter, List.append_eq_nil_iff, List.nil_append]
    refine ⟨?_, List.flatMap_eq_nil_iff.2 fun r hr => ?_⟩
    · simp only [Den.window, List.append_eq_nil_iff, List.nil_append, errsOnAll_nil, List.flatMap_eq_nil_iff,
        Den.reach_leaf, Choice.late_nil]
      refine ⟨fun f hf r hr => ?_, ?_⟩
      · obtain ⟨a, b, c, rfl⟩ := width (hs r hr)
        simp [WinFn.args] at hf
        rcases hf with rfl | rfl <;> rfl
      · rintro x hx
        rw [Den.windowOf_nil, List.append_nil] at hx
        obtain ⟨s, -, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        rfl
    · obtain ⟨a, b, c, i, rfl, -⟩ := hwin r hr
      simp only [hcond]; rfl
  · have hrows : ((query src).run w ch db).rows = (Den.keysOf (valsOf key) orders).flatMap fun k =>
        (Den.sorted ord [⟨true⟩] (ch.order [1, 0]) (Den.groupOf (valsOf key) orders k)).head?.toList.map
          (· ++ [.int 1]) := by
      rw [← Den.first_rows (d := ⟨orders, true, [], [], []⟩) (args := []) (need := fun r => always.den w r) (late := ch.late [2, 0])
        (f := fun s i => (WinFn.den (fun e r => e.den w r) s i .rowNumber).over [] s) (fun _ _ => rfl) (ch.perm _) hw]
      simp only [Rel.run, query, numbered, Rel.den, hdb, Den.filter, List.nil_append]
      refine List.filter_congr fun r hr => ?_
      obtain ⟨a, b, c, i, rfl, -⟩ := hwin r (Den.rows_reach hr)
      simp [hcond, Val.isTrue]
    rw [hrows]
    -- the first row of a partition: it is in the group, and the latest of it
    have hhead : ∀ k ∈ Den.keysOf (valsOf key) orders, ∃ a b c, [a, b, c] ∈ orders ∧ k = [a] ∧
        (Den.sorted ord [⟨true⟩] (ch.order [1, 0]) (Den.groupOf (valsOf key) orders k)).head? = some [a, b, c] ∧
        ∀ b' c', [a, b', c'] ∈ orders → b'.le b = true := by
      intro k hk
      obtain ⟨r, hr, hrk⟩ := Den.mem_keysOf.1 hk
      have hp := Den.sorted_perm (order := ord) (dirs := [⟨true⟩]) (ch.perm [1, 0]) (Den.groupOf (valsOf key) orders k)
      have hsort := Den.sorted_pairwise (order := ord) (dirs := [⟨true⟩]) rfl (ch.order [1, 0])
        (Den.groupOf (valsOf key) orders k)
      cases hc : Den.sorted ord [⟨true⟩] (ch.order [1, 0]) (Den.groupOf (valsOf key) orders k) with
      | nil => rw [hc] at hp; exact absurd (hp.mem_iff.2 (Den.mem_groupOf.2 ⟨hr, hrk⟩)) (by simp)
      | cons f rest =>
        rw [hc] at hp hsort
        have hf := Den.mem_groupOf.1 (hp.mem_iff.1 List.mem_cons_self)
        obtain ⟨a, b, c, rfl⟩ := width (hs f hf.1)
        have hka : k = [a] := by rw [← hf.2]; rfl
        refine ⟨a, b, c, hf.1, hka, rfl, fun b' c' hm => ?_⟩
        rcases List.mem_cons.1 (hp.mem_iff.2 (Den.mem_groupOf.2 ⟨hm, hka.symm⟩)) with he | he
        · cases he; rcases Val.le_total b b with h | h <;> exact h
        · have := (List.pairwise_cons.1 hsort).1 _ he
          simpa [keysLe, keyLe, valsOf, ord, Expr.den, EDen.pure] using this
    refine ⟨?_, fun r hr => ?_, fun o ho => ?_⟩
    · have : ((Den.keysOf (valsOf key) orders).flatMap fun k => (Den.sorted ord [⟨true⟩] (ch.order [1, 0])
          (Den.groupOf (valsOf key) orders k)).head?.toList.map (· ++ [.int 1])).map (·[0]?) =
          (Den.keysOf (valsOf key) orders).map (·[0]?) := by
        rw [List.map_flatMap, List.map_eq_flatMap]
        refine congrArg List.flatten (List.map_congr_left fun k hk => ?_)
        obtain ⟨a, b, c, -, rfl, h, -⟩ := hhead k hk
        rw [h]; rfl
      rw [this]
      refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (Den.keysOf_nodup (valsOf key) orders))
      intro k k' hk hk' hne he
      obtain ⟨a, _, _, -, rfl, -⟩ := hhead k hk
      obtain ⟨a', _, _, -, rfl, -⟩ := hhead k' hk'
      exact hne (by simpa using he)
    · obtain ⟨a, b, c, rfl⟩ := width (hs r hr)
      have hk : [a] ∈ Den.keysOf (valsOf key) orders := Den.mem_keysOf.2 ⟨_, hr, rfl⟩
      obtain ⟨a', b', c', -, he, h, hmax⟩ := hhead _ hk
      cases he
      exact ⟨[a, b', c', .int 1], List.mem_flatMap.2 ⟨_, hk, by rw [h]; simp⟩, rfl, b, b', rfl, rfl, hmax _ _ hr⟩
    · obtain ⟨k, hk, ho⟩ := List.mem_flatMap.1 ho
      obtain ⟨a, b, c, hm, -, h, -⟩ := hhead k hk
      rw [h] at ho
      simp at ho
      subst ho; exact hm
-- end proof

/-! ## Boundary cases and a counterexample, computed by the kernel -/

def w0 : World := ⟨0, fun _ _ => .error .raised⟩
def one (t : Table) : Database := fun n => if n = "orders" then some t else none

/-- Two versions of order 1 with the same time, NULL as a key, a NULL time. -/
def tied : Table :=
  [[.int 1, .date 5, .str "new"], [.int 1, .date 5, .str "paid"], [.null, .date 1, .str "x"],
   [.null, .null, .str "y"], [.int 2, .null, .str "z"]]

example : ((query "orders").run w0 .id (one [])).rows = [] := by decide
example : ((query "orders").run w0 .id (one tied)).rows =
    [[.int 1, .date 5, .str "new", .int 1], [.null, .date 1, .str "x", .int 1], [.int 2, .null, .str "z", .int 1]] := by
  decide

/-- **The result is not determined by the input**: another choice keeps the other version. A
requirement that names the status of the kept row is refuted by this input. -/
theorem status_not_determined : ¬ Verified w0 (query "orders") (one tied) fun out =>
    [Val.int 1, .date 5, .str "new", .int 1] ∈ out :=
  Rel.refuted .rev (by decide) (by decide)

end Cases.Dedup

import Flowtract.Translate.Graph
import Flowtract.GoogleSql.Core.ViewReads

/-!
# Flowtract.Translate.ReadTwice — an input that a statement reads at two places is in the list the premise names

`Delivered.repeated` counts names in lists it makes on the way. Here a reading is said without them: a place in the query of a statement at which the content of the table is asked for, where the
query of a view stands at every place that reads the view (`Delivered.ReadAt`). Two different places can find different rows, if the table changes while the statement runs.
`read_twice_repeated`: such an input is in the list.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core

/-- **A place at which a query asks for the content of a table.** The path leads through the operations of the query, and at a view into the query of its node. `$recursive` is the name of the
rows of the last step of WITH RECURSIVE, which are no table.

意味: 問い合わせの中の、テーブル `t` の内容を読む場所。場所は、問い合わせの外側の処理から、何番目の入力へ進むかを並べたもの。ビューを読む所では、そのビューの問い合わせの中へ進む。 -/
inductive Delivered.ReadAt (d : Delivered) (t : String) : Rel → List Nat → Prop
  | here : t ≠ workName → ReadAt d t (.scan t) []
  | view {n : CoreNode} {q : Rel} {cols p} : n ∈ d.nodes → n.name ≠ workName → n.stage = .view q cols → ReadAt d t q p → ReadAt d t (.scan n.name) (0 :: p)
  | cached {n : CoreNode} {q : Rel} {cols p} : n ∈ d.nodes → n.name ≠ workName → n.stage = .cached q cols → ReadAt d t q p → ReadAt d t (.scan n.name) (0 :: p)
  | filter {e q p} : ReadAt d t q p → ReadAt d t (.filter e q) (0 :: p)
  | project {es q p} : ReadAt d t q p → ReadAt d t (.project es q) (0 :: p)
  | joinLeft {k wl wr on l r p} : ReadAt d t l p → ReadAt d t (.join k wl wr on l r) (0 :: p)
  | joinRight {k wl wr on l r p} : ReadAt d t r p → ReadAt d t (.join k wl wr on l r) (1 :: p)
  | agg {ks as q p} : ReadAt d t q p → ReadAt d t (.agg ks as q) (0 :: p)
  | window {ps os f as q p} : ReadAt d t q p → ReadAt d t (.window ps os f as q) (0 :: p)
  | unnest {e o q p} : ReadAt d t q p → ReadAt d t (.unnest e o q) (0 :: p)
  | unionLeft {l r p} : ReadAt d t l p → ReadAt d t (.union l r) (0 :: p)
  | unionRight {l r p} : ReadAt d t r p → ReadAt d t (.union l r) (1 :: p)
  | distinct {q p} : ReadAt d t q p → ReadAt d t (.distinct q) (0 :: p)
  | limit {os n q p} : ReadAt d t q p → ReadAt d t (.limit os n q) (0 :: p)
  | applySub {k n sub q p} : ReadAt d t sub p → ReadAt d t (.apply k n sub q) (0 :: p)
  | applyRows {k n sub q p} : ReadAt d t q p → ReadAt d t (.apply k n sub q) (1 :: p)
  | call {f cs as q p} : ReadAt d t q p → ReadAt d t (.call f cs as q) (0 :: p)
  | rowwise {f cs is n q p} : ReadAt d t q p → ReadAt d t (.rowwise f cs is n q) (0 :: p)
  | table {f cs q p} : ReadAt d t q p → ReadAt d t (.table f cs q) (0 :: p)
  | recurBase {b s u p} : ReadAt d t s p → ReadAt d t (.recur b s u) (0 :: p)
  | recurStep {b s u p} : ReadAt d t u p → ReadAt d t (.recur b s u) (1 :: p)

/-! ## The list of the views -/

private def note (vs : List (String × List String)) (x : String × Stage) : List (String × List String) :=
  match x.2 with | .view q _ | .cached q _ => (x.1, Delivered.refers vs q) :: vs | _ => vs

private theorem viewRefers_fold (d : Delivered) : d.viewRefers = d.stages.foldl note [] := by
  unfold Delivered.viewRefers Delivered.stages; rw [List.foldl_map]; rfl

private theorem name_of_view {x : String × Stage} {q : Rel} {cols} (h : x.2 = .view q cols ∨ x.2 = .cached q cols) : x.1 ∈ x.2.names x.1 := by
  rcases h with h | h <;> rw [h] <;> simp [Stage.names]

private theorem note_other {x : String × Stage} {m : String} (h : m ∉ x.2.names x.1) (vs) : (note vs x).lookup m = vs.lookup m := by
  unfold note
  split
  · rename_i q c e
    rw [List.lookup_cons, show (m == x.1) = false from beq_eq_false_iff_ne.2 fun e' => h (e' ▸ name_of_view (.inl e))]
  · rename_i q c e
    rw [List.lookup_cons, show (m == x.1) = false from beq_eq_false_iff_ne.2 fun e' => h (e' ▸ name_of_view (.inr e))]
  · rfl

private theorem fold_other {m : String} : ∀ (es : Stages) (vs : List (String × List String)), m ∉ es.names → (es.foldl note vs).lookup m = vs.lookup m
  | [], _, _ => rfl
  | x :: es, vs, h => by
    simp only [Stages.names, List.flatMap_cons, List.mem_append, not_or] at h
    rw [List.foldl_cons, fold_other es _ h.2, note_other h.1]

private theorem leaves_plain {m : String} (v : String → Option Rel) : ∀ (q : Rel) , m ∈ q.tables → v m = none → m ∈ (q.inline v).tables := by
  intro q
  induction q generalizing v with
  | scan n => intro h e; obtain rfl := List.mem_singleton.1 h; simp [Rel.inline, e, Rel.tables]
  | values => exact fun h => nomatch h
  | join _ _ _ _ l r ihl ihr | union l r ihl ihr | apply _ _ l r ihl ihr =>
    intro h e
    simp only [Rel.inline, Rel.tables, List.mem_append] at h ⊢
    exact h.imp (ihl v · e) (ihr v · e)
  | recur _ l r ihl ihr =>
    intro h e
    simp only [Rel.inline, Rel.tables, List.mem_append, List.mem_filter, decide_eq_true_eq] at h ⊢
    exact h.imp (ihl v · e) fun h => ⟨ihr _ h.1 (by simp [h.2, e]), h.2⟩
  | _ => rename_i ih; exact fun h e => ih v h e

private theorem refers_congr {vs ws : List (String × List String)} {q : Rel} (h : ∀ m ∈ q.tables, vs.lookup m = ws.lookup m) : Delivered.refers vs q = Delivered.refers ws q := by
  unfold Delivered.refers
  generalize q.tables = l at h
  induction l with
  | nil => rfl
  | cons m l ih => rw [List.flatMap_cons, List.flatMap_cons, h m (.head _), ih fun k hk => h k (.tail _ hk)]

/-- Every view of the closure is noted with what its query refers to, seen with all views. -/
private theorem fold_view : ∀ (es : Stages) {D : Decls} {vs : Views} (ms : List (String × List String)), Stages.typed D vs es = true → es.names.Nodup →
    (∀ n ∈ es.names, D.tables n = none) → (∀ n ∈ es.names, vs.lookup n = none) →
    ∀ x ∈ es, ∀ q cols, (x.2 = .view q cols ∨ x.2 = .cached q cols) → (es.foldl note ms).lookup x.1 = some (Delivered.refers (es.foldl note ms) q)
  | [], _, _, _, _, _, _, _ => fun _ h => nomatch h
  | (n, s) :: es, D, vs, ms, ht, hn, hD, hv => by
    simp only [Stages.names, List.flatMap_cons] at hn hD hv
    obtain ⟨-, hn2, hn3⟩ := List.nodup_append.1 hn
    have off : ∀ {m}, m ∈ s.names n → ∀ k ∈ Stages.names es, k ≠ m := fun hm k hk e => hn3 _ hm _ hk e.symm
    have hD2 : ∀ k ∈ Stages.names es, D.tables k = none := fun k hk => hD k (List.mem_append_right _ hk)
    have hv2 : ∀ k ∈ Stages.names es, vs.lookup k = none := fun k hk => hv k (List.mem_append_right _ hk)
    -- the view at the head
    have head : ∀ q cols, (s = .view q cols ∨ s = .cached q cols) → ((vs.plan q).type? D []).isSome → 
        (((n, s) :: es).foldl note ms).lookup n = some (Delivered.refers (((n, s) :: es).foldl note ms) q) := by
      intro q cols hs ht
      have hself : n ∈ s.names n := name_of_view (x := (n, s)) hs
      have hnote : note ms (n, s) = (n, Delivered.refers ms q) :: ms := by rcases hs with rfl | rfl <;> rfl
      rw [List.foldl_cons, fold_other es _ fun h => off hself n h rfl, hnote, List.lookup_cons, show (n == n) = true from beq_self_eq_true n]
      dsimp only
      refine congrArg some (refers_congr fun m hm => ?_)
      obtain ⟨ts, ht⟩ := Option.isSome_iff_exists.1 ht
      have hno : m ∉ s.names n ++ Stages.names es := by
        intro hin
        have := Rel.type_tables _ ht m (leaves_plain _ q hm (hv m hin))
        rw [hD m hin] at this; cases this
      simp only [List.mem_append, not_or] at hno
      rw [fold_other es _ hno.2, ← hnote, note_other hno.1]
    -- the views behind it
    have tail : ∀ {D' : Decls} {vs' : Views}, Stages.typed D' vs' es = true → (∀ k ∈ Stages.names es, D'.tables k = none) → (∀ k ∈ Stages.names es, vs'.lookup k = none) →
        ∀ x ∈ es, ∀ q cols, (x.2 = .view q cols ∨ x.2 = .cached q cols) → (((n, s) :: es).foldl note ms).lookup x.1 = some (Delivered.refers (((n, s) :: es).foldl note ms) q) :=
      fun h1 h2 h3 => fold_view es (note ms (n, s)) h1 hn2 h2 h3
    have pushed : ∀ (p : Rel), n ∈ s.names n → ∀ k ∈ Stages.names es, List.lookup k ((n, p) :: vs) = none := fun p hs k hk => by
      rw [List.lookup_cons, show (k == n) = false from beq_eq_false_iff_ne.2 (off hs k hk)]; exact hv2 k hk
    intro x hx q cols hq
    cases s with
    | view q' c =>
      simp only [Stages.typed, Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases hq with hq | hq <;> cases hq
        exact head q cols (.inl rfl) (by simp [ht.1])
      · exact tail ht.2 hD2 (pushed _ (by simp [Stage.names])) x hx q cols hq
    | cached q' c =>
      simp only [Stages.typed, Bool.and_eq_true, decide_eq_true_eq] at ht
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases hq with hq | hq <;> cases hq
        exact head q cols (.inr rfl) (by simp [ht.1])
      · exact tail ht.2 hD2 (pushed _ (by simp [Stage.names])) x hx q cols hq
    | result q' c =>
      simp only [Stages.typed, Bool.and_eq_true] at ht
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases hq with hq | hq <;> cases hq
      · refine tail ht.2 (fun k hk => ?_) hv2 x hx q cols hq
        rw [Decls.left_tables, ite_eq_right (off (by simp [Stage.names]) k hk)]; exact hD2 k hk
    | script g outs =>
      simp only [Stages.typed, Bool.and_eq_true] at ht
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases hq with hq | hq <;> cases hq
      · refine tail ht.2 (fun k hk => ?_) hv2 x hx q cols hq
        rw [Decls.sets_other _ fun hm => ?_]
        · exact hD2 k hk
        · obtain ⟨o, ho, e⟩ := List.mem_map.1 hm
          have := (Segment.ok_iff.1 ht.1).2 o ho
          obtain ⟨y, hy, e2⟩ := List.mem_map.1 this
          refine off (m := y.1) ?_ k hk (e ▸ e2 ▸ rfl)
          simp only [Stage.names, List.mem_eraseDups]; exact List.mem_map_of_mem hy
    | kept u =>
      simp only [Stages.typed, Bool.and_eq_true] at ht
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases hq with hq | hq <;> cases hq
      · refine tail ht.2 (fun k hk => ?_) hv2 x hx q cols hq
        have := (Segment.ok_iff.1 ht.1.1.1).2 _ (.head _)
        obtain ⟨y, hy, e2⟩ := List.mem_map.1 this
        have hm : after n ∈ Stage.names n (.kept u) := by
          simp only [Stage.names, Update.every, List.mem_cons, List.mem_eraseDups, List.map_append, List.mem_append]
          exact .inr (.inl (.inl (.inl (List.mem_map.2 ⟨y, hy, congrArg Prod.fst e2⟩))))
        simp only [Decls.set, ite_eq_right (off hm k hk)]; exact hD2 k hk

/-! ## Two places are counted twice -/

/-- The number of times a query refers to `t`, the working tables left out. -/
private def hits (vs : List (String × List String)) (t : String) (q : Rel) : Nat := (q.tables.flatMap fun n => if n = workName then [] else (vs.lookup n).getD [n]).count t

private theorem hits_le (vs) (t : String) (q : Rel) : hits vs t q ≤ (Delivered.refers vs q).count t := by
  unfold hits Delivered.refers
  induction q.tables with
  | nil => exact Nat.le_refl _
  | cons n l ih => simp only [List.flatMap_cons, List.count_append]; split <;> simp <;> omega

private theorem hits_two {vs} {t : String} {q a b : Rel} (h : q.tables = a.tables ++ b.tables) : hits vs t q = hits vs t a + hits vs t b := by
  unfold hits; rw [h, List.flatMap_append, List.count_append]

private theorem hits_recur {vs} {t : String} {d a b} : hits vs t (.recur d a b) = hits vs t a + hits vs t b := by
  unfold hits
  rw [Rel.tables, List.flatMap_append, List.count_append]
  refine congrArg _ (congrArg _ ?_)
  induction b.tables with
  | nil => rfl
  | cons n l ih => simp only [ne_eq, decide_not] at ih ⊢; by_cases h : n = workName <;> simp [h, ih]

theorem same_name_same_node (l : List CoreNode) (hn : (l.map (·.name)).Nodup) {n m : CoreNode} (h1 : n ∈ l) (h2 : m ∈ l) (e : n.name = m.name) : n = m := by
  induction l with
  | nil => cases h1
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ h2 => exact absurd (e ▸ List.mem_map_of_mem h2) hn.1
    | tail _ h1 =>
      cases h2 with
      | head => exact absurd (e ▸ List.mem_map_of_mem h1) hn.1
      | tail _ h2 => exact ih hn.2 h1 h2

variable {d : Delivered}

section
variable (hview : ∀ n ∈ d.nodes, ∀ q cols, n.stage = .view q cols ∨ n.stage = .cached q cols → d.viewRefers.lookup n.name = some (Delivered.refers d.viewRefers q))
include hview

private theorem hits_view {t : String} {n : CoreNode} (hn : n ∈ d.nodes) (hw : n.name ≠ workName) {q cols} (h : n.stage = .view q cols ∨ n.stage = .cached q cols) :
    hits d.viewRefers t q ≤ hits d.viewRefers t (.scan n.name) := by
  refine Nat.le_trans (hits_le _ _ _) (Nat.le_of_eq ?_)
  simp [hits, Rel.tables, hw, hview n hn q cols h]

private theorem read_once {t : String} (ht : d.viewRefers.lookup t = none) {q : Rel} {p : List Nat} (h : d.ReadAt t q p) : 1 ≤ hits d.viewRefers t q := by
  induction h with
  | here hw => simp [hits, Rel.tables, hw, ht]
  | view hn hw e _ ih => exact Nat.le_trans ih (hits_view hview hn hw (.inl e))
  | cached hn hw e _ ih => exact Nat.le_trans ih (hits_view hview hn hw (.inr e))
  | joinLeft _ ih | unionLeft _ ih | applySub _ ih => rw [hits_two rfl]; omega
  | joinRight _ ih | unionRight _ ih | applyRows _ ih => rw [hits_two rfl]; omega
  | recurBase _ ih | recurStep _ ih => rw [hits_recur]; omega
  | _ => assumption

private theorem read_twice {t : String} (ht : d.viewRefers.lookup t = none) (hnd : (d.nodes.map (·.name)).Nodup) {q : Rel} {p : List Nat} (h : d.ReadAt t q p) :
    ∀ {p'}, d.ReadAt t q p' → p ≠ p' → 2 ≤ hits d.viewRefers t q := by
  have one := fun {q p} => read_once hview ht (q := q) (p := p)
  have same := fun {n m} => same_name_same_node d.nodes hnd (n := n) (m := m)
  have plain : ∀ {n : CoreNode} {q cols}, n ∈ d.nodes → n.stage = .view q cols ∨ n.stage = .cached q cols → n.name ≠ t := by
    intro n q cols hn h e; have := hview n hn q cols h; rw [e, ht] at this; cases this
  induction h with
  | here hw =>
    intro p' h' hne
    generalize hq : Rel.scan t = q at h'
    cases h' <;> cases hq
    · exact absurd rfl hne
    · rename_i hn _ e _; exact absurd rfl (plain hn (.inl e))
    · rename_i hn _ e _; exact absurd rfl (plain hn (.inr e))
  | @view n q cols p hn hw e h1 ih =>
    intro p' h' hne
    refine Nat.le_trans ?_ (hits_view hview hn hw (.inl e))
    generalize hq : Rel.scan n.name = r at h'
    cases h' with
    | here => cases hq; exact absurd rfl (plain hn (.inl e))
    | view hn' _ e' h2 => 
      cases same hn hn' (Rel.scan.inj hq); rw [e] at e'; cases e'
      exact ih h2 fun h => hne (h ▸ rfl)
    | cached hn' _ e' h2 => cases same hn hn' (Rel.scan.inj hq); rw [e] at e'; cases e'
    | _ => cases hq
  | @cached n q cols p hn hw e h1 ih =>
    intro p' h' hne
    refine Nat.le_trans ?_ (hits_view hview hn hw (.inr e))
    generalize hq : Rel.scan n.name = r at h'
    cases h' with
    | here => cases hq; exact absurd rfl (plain hn (.inr e))
    | view hn' _ e' h2 => cases same hn hn' (Rel.scan.inj hq); rw [e] at e'; cases e'
    | cached hn' _ e' h2 => 
      cases same hn hn' (Rel.scan.inj hq); rw [e] at e'; cases e'
      exact ih h2 fun h => hne (h ▸ rfl)
    | _ => cases hq
  | joinLeft h1 ih | unionLeft h1 ih | applySub h1 ih | joinRight h1 ih | unionRight h1 ih | applyRows h1 ih =>
    intro p' h' hne
    rw [hits_two rfl]
    cases h' <;> rename_i h2 <;>
      first
      | have := ih h2 fun h => hne (h ▸ rfl); omega
      | have := one h1; have := one h2; omega
  | recurBase h1 ih =>
    intro p' h' hne
    rw [hits_recur]
    cases h' with
    | recurBase h2 => have := ih h2 fun h => hne (h ▸ rfl); omega
    | recurStep h2 => have := one h1; have := one h2; omega
  | recurStep h1 ih =>
    intro p' h' hne
    rw [hits_recur]
    cases h' with
    | recurStep h2 => have := ih h2 fun h => hne (h ▸ rfl); omega
    | recurBase h2 => have := one h1; have := one h2; omega
  | filter h1 ih | project h1 ih | agg h1 ih | window h1 ih | unnest h1 ih | distinct h1 ih | limit h1 ih | call h1 ih | rowwise h1 ih | table h1 ih =>
    intro p' h' hne
    cases h' with
    | _ h2 => exact ih h2 fun h => hne (h ▸ rfl)

end

/-- 題名: 渡された変換のどの文についても、その問い合わせがビューを通して違う 2 つの場所で読む入力は、文の中で行が変わらないことを確認する一覧に入る

**What a statement reads at two places is in the list.** The places are those of the query of the statement in the formal model, with the query of a view at every place that reads the view.

変数:
* `sha`、`i`、`format`、`toFile` — 変換の段の引数と、出力の指定
* `d` — 渡された変換
* `t` — 外部の入力テーブル。例: `raw.orders`。1 つに決まった過去の時点の版ではないもの
* `n` — 閉包のノード。例: `mart.sales`
* `q` — そのノードの文の 1 つの問い合わせ
* `p`、`p'` — `t` を読む、違う 2 つの場所。例: 結合の左の中と、右の中 -/
theorem read_twice_repeated {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} (h : step sha i = .done format toFile d) {t : Schema.Table} (ht : t ∈ d.inputs)
    (hp : ¬ (t.table.splitOn "@past:").length > 1) {n : CoreNode} (hn : n ∈ d.nodes) {q : Rel} (hq : q ∈ Delivered.plansOf n.stage) {p p' : List Nat}
    (h1 : d.ReadAt t.table q p) (h2 : d.ReadAt t.table q p') (hne : p ≠ p') : t.table ∈ d.repeated := by
  have hw := (step_checked h).typed
  have hview : ∀ n ∈ d.nodes, ∀ q cols, n.stage = .view q cols ∨ n.stage = .cached q cols → d.viewRefers.lookup n.name = some (Delivered.refers d.viewRefers q) := by
    intro n hn q cols hs
    rw [viewRefers_fold]
    exact fold_view d.stages [] hw.types hw.names hw.inputs (fun _ _ => rfl) (n.name, n.stage) (List.mem_map_of_mem (f := fun n : CoreNode => (n.name, n.stage)) hn) q cols hs
  have hnone : d.viewRefers.lookup t.table = none := by
    rw [viewRefers_fold, fold_other _ _ fun hm => ?_]
    · rfl
    · have := hw.inputs _ hm
      simp only [Delivered.data, Delivered.decls, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq] at this
      exact this t ht rfl
  have hnd : (d.nodes.map (·.name)).Nodup := (List.nodup_append.1 (step_names_apart h)).1
  have := Nat.le_trans (read_twice hview hnone hnd h1 h2 hne) (hits_le _ _ _)
  unfold Delivered.repeated
  refine List.mem_filter.2 ⟨List.mem_map_of_mem ht, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq]
  exact ⟨hp, n, hn, q, hq, this⟩

end Flowtract.Translate

import Flowtract.Translate.Delivered
import Flowtract.GoogleSql.Core.Early

/-!
# Flowtract.Translate.ReadTwice — every input that a statement may read more than once is in the list the premise names

A reading is a place in the query of a statement at which the content of the table is asked for, where the query of a view stands at every place that reads the view (`Delivered.ReadAt`).
Readings of one statement can find different rows, if the table changes while the statement runs. In the list (`Delivered.repeated`) is an input

* that a statement reads at two places (`read_twice_repeated`);
* that a part reads which is computed anew for a row or for a step of a recursion (`read_again_repeated`), though it is written once;
* that a node depends on whose statements, as written, are not one SELECT with at most one table name (`written_repeated`). This also holds of names the plan no longer has.

None of them supposes anything about how the translation was made.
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

theorem Delivered.ReadAt.not_work {d : Delivered} {t : String} {q : Rel} {p : List Nat} (h : d.ReadAt t q p) : t ≠ workName := by
  induction h <;> assumption

/-! ## What is left out of the list -/

theorem mem_repeated {d : Delivered} {t : Schema.Table} (ht : t ∈ d.inputs) (hp : ¬ (t.table.splitOn "@past:").length > 1) {n : CoreNode} (hn : n ∈ d.nodes)
    (hu : n.touches t.table = true) (ho : n.readsOnce = false) : t.table ∈ d.repeated := by
  unfold Delivered.repeated
  refine List.mem_filter.2 ⟨List.mem_map_of_mem ht, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true]
  exact ⟨hp, n, hn, hu, ho⟩

private theorem touches_plan {n : CoreNode} {t : String} {q : Rel} (hq : q ∈ Delivered.plansOf n.stage) (ht : t ∈ q.tables) : n.touches t = true := by
  simp only [CoreNode.touches, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
  exact .inr ⟨q, hq, ht⟩

private theorem oneLine_of {n : CoreNode} {q : Rel} (hq : q ∈ Delivered.plansOf n.stage) (h : n.readsOnce = true) : q.oneLine = true := by
  unfold CoreNode.readsOnce at h
  split at h
  · rename_i e _
    rw [e] at hq
    cases List.mem_singleton.1 hq
    exact (Bool.and_eq_true_iff.1 h).1
  · cases h

/-- A table that a query reads is named by the query itself, or by the query of a view of the closure. -/
private theorem Delivered.ReadAt.named {d : Delivered} {t : String} {q : Rel} {p : List Nat} (h : d.ReadAt t q p) :
    t ∈ q.tables ∨ ∃ m ∈ d.nodes, m.readsOnce = false ∧ m.touches t = true := by
  induction h with
  | here => exact .inl (.head _)
  | view hn _ e _ ih | cached hn _ e _ ih =>
    refine .inr (ih.elim (fun h => ⟨_, hn, ?_, touches_plan (by rw [e]; exact .head _) h⟩) id)
    unfold CoreNode.readsOnce; rw [e]
  | joinLeft _ ih | unionLeft _ ih | applySub _ ih | recurBase _ ih => exact ih.imp_left (List.mem_append_left _)
  | joinRight _ ih | unionRight _ ih | applyRows _ ih => exact ih.imp_left (List.mem_append_right _)
  | recurStep h ih =>
    refine (ih.imp_left fun hm => ?_)
    refine List.mem_append_right _ (List.mem_filter.2 ⟨hm, decide_eq_true ?_⟩)
    exact h.not_work
  | _ => rename_i ih; exact ih

/-- In one line of operations over a table, two readings are at the same place, or the table is a view. -/
private theorem oneLine_place {d : Delivered} {t : String} {q : Rel} {p : List Nat} (h : d.ReadAt t q p) : q.oneLine = true →
    (∃ m ∈ d.nodes, m.readsOnce = false ∧ m.touches t = true) ∨ ∀ p', d.ReadAt t q p' → p = p' := by
  induction h with
  | here =>
    intro _
    by_cases hx : ∃ m ∈ d.nodes, m.readsOnce = false ∧ m.touches t = true
    · exact .inl hx
    · refine .inr fun p' h' => ?_
      cases h' with
      | here => rfl
      | view hn _ e h2 => exact absurd (h2.named.elim (fun h => ⟨_, hn, by unfold CoreNode.readsOnce; rw [e], touches_plan (by rw [e]; exact .head _) h⟩) id) hx
      | cached hn _ e h2 => exact absurd (h2.named.elim (fun h => ⟨_, hn, by unfold CoreNode.readsOnce; rw [e], touches_plan (by rw [e]; exact .head _) h⟩) id) hx
  | view hn _ e h _ | cached hn _ e h _ =>
    exact fun _ => .inl (h.named.elim (fun h => ⟨_, hn, by unfold CoreNode.readsOnce; rw [e], touches_plan (by rw [e]; exact .head _) h⟩) id)
  | filter _ ih | project _ ih | agg _ ih | window _ ih | distinct _ ih | limit _ ih =>
    refine fun ho => (ih ho).imp_right fun h p' h' => ?_
    cases h' with | _ h2 => rw [h _ h2]
  | _ => exact fun ho => nomatch ho

private theorem within_oneLine {q q' : Rel} {s s' : Site} {b : Bool} (h : Rel.Within q s q' s' b) : q.oneLine = true → q'.oneLine = true := by
  induction h with
  | here => exact id
  | @input q s x _ _ _ hx _ ih =>
    intro ho
    refine ih ?_
    cases q <;> first | (cases ho; done) | (cases hx; done) | (rw [List.mem_singleton.1 hx]; exact ho)
  | sub | step => exact fun ho => nomatch ho

private theorem within_tables {q q' : Rel} {s s' : Site} {b : Bool} (h : Rel.Within q s q' s' b) {t : String} (hw : t ≠ workName) : t ∈ q'.tables → t ∈ q.tables := by
  induction h with
  | here => exact id
  | @input q s x _ _ _ hx _ ih =>
    intro ht
    have := ih ht
    cases q <;> simp only [Rel.inputs, List.mem_cons, List.not_mem_nil, or_false] at hx
    case join | union => rcases hx with rfl | rfl <;> simp [Rel.tables, this]
    all_goals subst hx; simp [Rel.tables, this]
  | sub _ _ ih => exact fun ht => List.mem_append_left _ (ih ht)
  | step _ _ ih => exact fun ht => List.mem_append_right _ (List.mem_filter.2 ⟨ih ht, decide_eq_true hw⟩)

/-! ## What is in the list -/

/-- 題名: 渡された変換のどの文についても、その問い合わせがビューを通して違う 2 つの場所で読む入力は、文の中で行が変わらないことを確認する一覧に入る

**What a statement reads at two places is in the list.** The places are those of the query of the statement in the formal model, with the query of a view at every place that reads the view.

変数:
* `d` — 渡された変換
* `t` — 外部の入力テーブル。例: `raw.orders`。1 つに決まった過去の時点の版ではないもの
* `n` — 閉包のノード。例: `mart.sales`
* `q` — そのノードの文の 1 つの問い合わせ
* `p`、`p'` — `t` を読む、違う 2 つの場所。例: 結合の左の中と、右の中 -/
theorem read_twice_repeated {d : Delivered} {t : Schema.Table} (ht : t ∈ d.inputs)
    (hp : ¬ (t.table.splitOn "@past:").length > 1) {n : CoreNode} (hn : n ∈ d.nodes) {q : Rel} (hq : q ∈ Delivered.plansOf n.stage) {p p' : List Nat}
    (h1 : d.ReadAt t.table q p) (h2 : d.ReadAt t.table q p') (hne : p ≠ p') : t.table ∈ d.repeated := by
  have other : (∃ m ∈ d.nodes, m.readsOnce = false ∧ m.touches t.table = true) → t.table ∈ d.repeated := fun ⟨_, hm, ho, hu⟩ => mem_repeated ht hp hm hu ho
  cases ho : n.readsOnce with
  | false => exact h1.named.elim (fun h => mem_repeated ht hp hn (touches_plan hq h) ho) other
  | true => exact (oneLine_place h1 (oneLine_of hq ho)).elim other fun h => absurd (h _ h2) hne

/-- 題名: 渡された変換のどの文についても、その問い合わせの、行ごとに計算されうる副問い合わせか、再帰の段の中で読む入力は、1 度だけ書かれていても、文の中で行が変わらないことを確認する一覧に入る

**What a part reads that may be computed again and again is in the list**, though it is written once. `part` is any place of the plan at which such a part stands: a subquery (scalar, EXISTS, IN, ARRAY; correlated or
not) or a recursion.

変数:
* `d` — 渡された変換
* `t` — 外部の入力テーブル。例: 部品表の外部テーブル。1 つに決まった過去の時点の版ではないもの
* `n` — 閉包のノード
* `q` — そのノードの文の 1 つの問い合わせ
* `part` — `q` の中の、副問い合わせの値を足す処理か、再帰
* `again` — 何度も計算されうる問い合わせ。副問い合わせか、再帰の段 -/
theorem read_again_repeated {d : Delivered} {t : Schema.Table} (ht : t ∈ d.inputs)
    (hp : ¬ (t.table.splitOn "@past:").length > 1) {n : CoreNode} (hn : n ∈ d.nodes) {q : Rel} (hq : q ∈ Delivered.plansOf n.stage)
    {part again : Rel} {s s' : Site} {b : Bool} (hw : Rel.Within q s part s' b)
    (hpart : (∃ k m rows, part = .apply k m again rows) ∨ ∃ u base, part = .recur u base again) {p : List Nat} (h : d.ReadAt t.table again p) : t.table ∈ d.repeated := by
  have ho : n.readsOnce = false := Bool.eq_false_iff.2 fun e => by
    have := within_oneLine hw (oneLine_of hq e)
    rcases hpart with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases this
  refine h.named.elim (fun hm => mem_repeated ht hp hn (touches_plan hq (within_tables hw h.not_work ?_)) ho) fun ⟨_, hm, ho, hu⟩ => mem_repeated ht hp hm hu ho
  rcases hpart with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact List.mem_append_left _ hm
  · exact List.mem_append_right _ (List.mem_filter.2 ⟨hm, decide_eq_true h.not_work⟩)

/-- 題名: 渡された変換で、ノードが依存する入力は、そのノードの文が 1 つの SELECT で、書かれたテーブルの名前が多くても 1 つである場合を除いて、どれも、文の中で行が変わらないことを確認する一覧に入る

**What a statement names twice as it is written is in the list**, also where the plan has fewer readings than the text: in an entry of WITH nobody refers to, in a column that nothing uses. The names are those of the resolved statement
(`Tree.Scan.mentions`). For a node that sends several statements, INSERT, MERGE and the like, every input it depends on is in the list, whatever is written.

変数:
* `d` — 渡された変換
* `t` — 外部の入力テーブル。1 つに決まった過去の時点の版ではないもの
* `n` — 閉包のノード
* `v` — ノードがビューかどうか
* `s` — ノードの、解析器の答えから読んだ SELECT 文 -/
theorem written_repeated {d : Delivered} {t : Schema.Table} (ht : t ∈ d.inputs)
    (hp : ¬ (t.table.splitOn "@past:").length > 1) {n : CoreNode} (hn : n ∈ d.nodes) (hd : t.table ∈ n.dependencies)
    (hs : ∀ v s, n.source = .single v s → 1 < s.scan.mentions.length) : t.table ∈ d.repeated := by
  refine mem_repeated ht hp hn (by simp [CoreNode.touches, hd]) (Bool.eq_false_iff.2 fun e => ?_)
  unfold CoreNode.readsOnce at e
  split at e
  · rename_i h; have := hs _ _ h; have := of_decide_eq_true (Bool.and_eq_true_iff.1 e).2; omega
  · cases e

end Flowtract.Translate

import Flowtract.Translate.ViewsApart
import Flowtract.Translate.Losses

/-!
# Flowtract.Translate.Fullness — what the tables that expire hold before a script has the form of their declaration

`GoogleSql.Tree.Fullness` asks this of the contents a script finds. For a node that the answer does not name with `copyWarning` it follows from what `step` computed (`wearsKnown`), from the declared columns of the inputs
and from the run of the nodes before.
-/

namespace Flowtract.Translate

open Adapter (RawNode)
open GoogleSql.Tree (Item Meaning Tables Stmt Node Nodes.EvAt Scope)
open GoogleSql.Core (Value Branch)

section
variable {T : Tables} {M : Meaning} {its : List (String × Item)} {s : Stmt}

/-- 意味: 名前に付いているもの `x` の、どの行も、`k` 個の値を持つこと。ビューでは、その問い合わせの出力の列が `k` 個であること。 -/
def Wide (k : Nat) : Item → Prop
  | .table rows => ∀ r ∈ rows, r.length = k
  | .view s => s.output.length = k

theorem written_wide {rows : List (List Value)} (h : GoogleSql.Tree.Written T M its s (.ok rows)) : ∀ r ∈ rows, r.length = s.output.length := by
  obtain ⟨res, h1, h2⟩ := h
  cases res with
  | error => cases h2
  | ok l =>
    change _ = s.written l at h2
    unfold Stmt.written at h2
    split at h2
    · rename_i rows' h3
      cases h2
      intro r hr
      obtain ⟨u, hu, h4⟩ := GoogleSql.Tree.Each.of_mem (GoogleSql.Tree.mapM_some.1 h3) r hr
      exact (GoogleSql.Tree.give_length h4).trans (GoogleSql.Tree.Stmt.ev_length h1 u hu)
    · cases h2

theorem ran_wide {g : Option GoogleSql.Core.Gate} {rows : List (List Value)} (h : GoogleSql.Tree.Ran T M its g s (.ok rows)) : ∀ r ∈ rows, r.length = s.output.length := by
  cases g with
  | none => exact written_wide h
  | some g =>
    obtain ⟨res, -, h⟩ := h
    cases res with
    | error => cases h
    | ok l =>
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact written_wide h
      · cases hb : g.before with
        | none => rw [hb] at h; cases h; exact nofun
        | some b =>
          rw [hb] at h
          have := written_wide h
          simpa [Stmt.keeps] using this
end

/-- What stands under a name after the nodes was there before them, or one of them of this name made it, with rows as wide as its columns. -/
theorem nodesAt_wide {H : String → Tables} {M : String → Meaning} {ns : List Node} {its res} (h : Nodes.EvAt H M its ns res) :
    ∀ {its'}, res = .ok its' → ∀ m x, its'.lookup m = some x → its.lookup m = some x ∨ ∃ y ∈ ns, y.name = m ∧ Wide y.stmt.output.length x := by
  induction h with
  | nil => rintro _ ⟨⟩ _ _ h; exact .inl h
  | @view its n s rest res _ ih =>
    intro its' e m x hx
    rcases ih e m x hx with h | ⟨y, hy, h⟩
    · rw [List.lookup_cons] at h
      split at h
      · rename_i e; cases h; exact .inr ⟨_, List.mem_cons_self, (beq_iff_eq.1 e).symm, rfl⟩
      · exact .inl h
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
  | @table its n s g rest rows res hr _ ih =>
    intro its' e m x hx
    rcases ih e m x hx with h | ⟨y, hy, h⟩
    · rw [List.lookup_cons] at h
      split at h
      · rename_i e; cases h; exact .inr ⟨_, List.mem_cons_self, (beq_iff_eq.1 e).symm, ran_wide hr⟩
      · exact .inl h
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
  | fail => intro _ e; cases e

/-- Reading such a name gives rows of this width. -/
theorem seen_wide {T : Tables} {M : Meaning} {k : Nat} {m : String} {x : Item} (hw : Wide k x) : ∀ {its : List (String × Item)}, its.lookup m = some x → ∀ l, GoogleSql.Tree.seen T M its m (.ok l) →
    ∃ rows : List (List Value), l = rows.map GoogleSql.Tree.store ∧ ∀ r ∈ rows, r.length = k
  | [], h, _, _ => by cases h
  | (n, i) :: its, h, l, hl => by
    unfold GoogleSql.Tree.seen at hl
    rw [List.lookup_cons] at h
    by_cases e : m = n
    · subst e
      rw [ite_eq_left rfl] at hl
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      cases i with
      | table rows => cases hl; exact ⟨rows, rfl, hw⟩
      | view s =>
        obtain ⟨res, h1, h2⟩ := hl
        cases res with
        | error => cases h2
        | ok l => cases h2; exact ⟨l, rfl, fun r hr => (GoogleSql.Tree.Stmt.ev_length h1 r hr).trans hw⟩
    · rw [ite_eq_right e] at hl
      rw [beq_eq_false_iff_ne.2 e] at h
      exact seen_wide hw h l hl

/-- A table all of whose columns have a value in the model is full when its rows are as wide as its declaration. -/
theorem wide_full {t : Schema.Table} {f : GoogleSql.Tree.Fading} (hf : fadingOf t = some f) (hc : t.columns.all (fun c => (columnType? c).isSome) = true) {rows : List (List Value)}
    (hr : ∀ r ∈ rows, r.length = t.columns.length) : f.Full (rows.map GoogleSql.Tree.store) := by
  have key : ∀ r : List Value, r.length = t.columns.length → ∃ r' : FullRow Unit, r'.Fits t.columns ∧ r'.stored = GoogleSql.Tree.store r := by
    intro r hr
    refine ⟨r.map .inl, ?_, ?_⟩
    · revert hc hr
      generalize t.columns = cs
      induction cs generalizing r with
      | nil => intro _ hr; cases r with
        | nil => trivial
        | cons => cases hr
      | cons c cs ih =>
        intro hc hr
        cases r with
        | nil => cases hr
        | cons v r =>
          simp only [List.all_cons, Bool.and_eq_true] at hc
          exact ⟨by simpa using hc.1, ih r hc.2 (by simpa using hr)⟩
    · funext i
      simp [FullRow.stored, GoogleSql.Tree.store]
      cases r[i]? <;> rfl
  intro s hs
  obtain ⟨r, hr1, rfl⟩ := List.mem_map.1 hs
  obtain ⟨r', a, b⟩ := key r (hr r hr1)
  have := expiring_full (t := t) (f := f) (by simp [expiring, hf]) (rows := [r']) (by simpa using a)
  exact this _ (by simp [b])

/-- Every node leaves something under its name. -/
theorem nodesAt_made {H : String → Tables} {M : String → Meaning} {ns : List Node} {its res} (h : Nodes.EvAt H M its ns res) :
    ∀ {its'}, res = .ok its' → ∀ m, m ∈ ns.map (·.name) ∨ its.lookup m ≠ none → its'.lookup m ≠ none := by
  induction h with
  | nil => rintro _ ⟨⟩ _ h; exact h.elim nofun id
  | @view its n s rest res _ ih =>
    intro its' e m hm
    refine ih e m ?_
    rw [List.map_cons, List.mem_cons] at hm
    by_cases h1 : m = n
    · exact .inr (by rw [h1, List.lookup_cons_self]; exact nofun)
    · refine hm.elim (fun h => h.elim (fun h => absurd h h1) .inl) fun h => .inr ?_
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 h1]; exact h
  | @table its n s g rest rows res _ _ ih =>
    intro its' e m hm
    refine ih e m ?_
    rw [List.map_cons, List.mem_cons] at hm
    by_cases h1 : m = n
    · exact .inr (by rw [h1, List.lookup_cons_self]; exact nofun)
    · refine hm.elim (fun h => h.elim (fun h => absurd h h1) .inl) fun h => .inr ?_
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 h1]; exact h
  | fail => intro _ e; cases e

/-- The tables a script reads have the names that every script of the node reads them under, but for the table of the node. -/
theorem OfJobs.reads_as {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {b : Branch} {t before texts cs start outs all ms}
    (h : OfJobs desk ages tables moved n b t before texts cs (.script start outs all ms)) {m : String} (hm : m ≠ n.name) : start.now m = (startOf n moved tables).names.now m := by
  have own : ∀ {n0 : RawNode} {own} {texts}, n0.name = n.name → (updateScript n0 (startOf n moved tables) own texts).start.now m = (startOf n moved tables).names.now m := fun e => by
    rw [GoogleSql.Tree.Names.now, (own_names _).1, List.lookup_cons, beq_eq_false_iff_ne.2 (e ▸ hm)]; rfl
  cases h with
  | operation => rfl
  | script h1 _ =>
    cases h1 with
    | table | create | first => rfl
    | update | again => exact own rfl
    | refresh | fresh => rfl
    | rebuild => exact own (texts := []) rfl

/-- What is known of all scripts of a node is known of the one of a case. -/
theorem OfJobs.untouched {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {raw : RawNode} {b : Branch} {t before texts cs w}
    (hj : OfJobs desk ages tables moved raw b t before texts cs w) (hk : raw.incremental = none → raw.kind.computed = false)
    (h : ∀ path before texts, Sent desk (aroundTables raw tables) raw path before texts → ∀ cs s, Jobs (desk path) 0 before texts cs s → ∀ x ∈ tables, x.expires.loses = true → ∀ c ∈ cs, x.table ∉ c.touched) :
    ∀ x ∈ tables, x.expires.loses = true → ∀ c ∈ cs, x.table ∉ c.touched := by
  obtain ⟨path, rfl, hs⟩ := hj.sent hk
  obtain ⟨s, hjobs⟩ := hj.jobs
  exact h path before texts hs cs s hjobs

/-- **What a table that expires holds before the script has the form of its declaration**, by what `wearsKnown` computed.

題名: 期限つきで宣言された依存先の、スクリプトの前の内容の行は、値の意味を持つ列のすべてに、そしてそれだけに値を持つ

変数:
* `inputs` — 宣言された入力。`es` — 前のノードの処理
* `raw`、`tables` — ノードと、その依存先の宣言
* `F` — 外のテーブルの内容。`its` — 前のノードの残した内容 -/
theorem wears_full {U : Type} {inputs : List Schema.Table} {es : GoogleSql.Tree.Stages} {raw : RawNode} {tables : List Schema.Table} (hw : wearsKnown inputs es raw tables = true) {F : FullTables U}
    {its : List (String × Item)} {start : GoogleSql.Tree.Names} (hs : ∀ m, m ≠ raw.name → start.now m = (startOf raw (movedBefore es) tables).names.now m)
    (hb : F.Fits (tables.filter (raw.beside.contains ·.table))) (hi : F.Fits inputs) (h1 : ∀ w ∈ raw.beside, its.lookup w = none) (h2 : ∀ m, (∀ x ∈ es, m ∉ x.2.names x.1) → its.lookup m = none)
    (h3 : ∀ x ∈ es, ∀ m ∈ x.2.left x.1, its.lookup m ≠ none) (h4 : ∀ m z, its.lookup m = some z → ∃ x ∈ es, ∃ y ∈ x.2.every x.1, y.name = m ∧ Wide y.stmt.output.length z) {M : Meaning} :
    ∀ f ∈ expiring tables, ∀ l, GoogleSql.Tree.before F.stored its start M f.table (.ok l) → f.Full l := by
  intro f hf l hl
  obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hf
  have en : f.table = t.table := (fading_named e "").1
  have hlose : t.expires.loses = true := by
    cases hx : t.expires <;> first | rfl | (rw [fadingOf, hx] at e; cases e)
  have hk := List.all_eq_true.1 hw t ht
  simp only [hlose, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hk
  obtain ⟨k1, k2⟩ := hk
  rw [GoogleSql.Tree.before, en, hs _ k1] at hl
  revert k2 hl
  generalize (startOf raw (movedBefore es) tables).names.now t.table = m
  intro hl k2
  have outside : ∀ u : Schema.Table, u.columns = t.columns → its.lookup m = none → F.Fits [u] → u.table = m → f.Full l := fun u hu hn hF hum => by
    obtain ⟨rows, a, b⟩ := hF u List.mem_cons_self
    obtain ⟨rows', a', e'⟩ : ∃ rows', F m = some rows' ∧ l = rows'.map FullRow.stored := by
      have : (F m).map (·.map FullRow.stored) = some l := by
        obtain ⟨_, h1, h2⟩ := GoogleSql.Tree.seen_none hn hl
        cases h2; exact h1
      obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 this
      exact ⟨r, h1, h2.symm⟩
    rw [hum, a'] at a; cases a
    subst e'
    exact expiring_full (t := t) (by simp [expiring, e]) (hu ▸ b)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.contains_iff_mem, List.all_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true] at k2
  rcases k2 with (⟨c1, c2⟩ | ⟨⟨⟨x, hx, c1⟩, c2⟩, c3⟩) | ⟨⟨u, hu, c1, c2⟩, c3⟩
  · exact outside t rfl (c2 ▸ h1 _ c1) (fun t' h' => (by cases List.mem_singleton.1 h'; exact hb _ (List.mem_filter.2 ⟨ht, List.contains_iff_mem.2 c1⟩))) c2.symm
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (h3 x hx m c1)
    obtain ⟨x', hx', y, hy, d1, d2⟩ := h4 m z hz
    obtain ⟨rows, rfl, d3⟩ := seen_wide d2 hz l hl
    have := (c3 x' hx' y hy).resolve_left fun h => h d1
    exact wide_full e (List.all_eq_true.2 c2) fun r hr => (d3 r hr).trans this
  · exact outside u c2 (h2 m fun x hx h => c3 x hx h) (fun t' h' => (by cases List.mem_singleton.1 h'; exact hi _ hu)) c1

/-- The tables that a script finds before its first statement hold the same rows at every moment, as they were written. -/
theorem Starts.heldBy {Z : Meaning → Tables} {its : List (String × Item)} {before : Scope} {start : GoogleSql.Tree.Names} (h : ∀ N, Starts (Z N) its before start) (hr : ∀ N, start.Right (Z N) its)
    (hz : Settles Z before start) {n : String} {x : GoogleSql.Tree.ScopeTable} (hx : before.table? n = some x) :
    ∃ rows, ∀ N, GoogleSql.Tree.HeldBy (x.cols.filterMap (·.2.sql?)) (GoogleSql.Tree.before (Z N) its start N n) rows := by
  obtain ⟨-, a2, a3, K, a4, a5⟩ := (h anyMeaning).there _ _ hx
  refine ⟨K, fun N => ⟨fun r => (seen_old a3).trans ((hz _ _ hx N anyMeaning r).trans (a4 r)), fun r hrow => ⟨a5 r hrow, ?_⟩⟩⟩
  exact (hr anyMeaning _ _ a2).2 anyMeaning (K.map GoogleSql.Tree.store) ((seen_old a3).2 ((a4 _).2 rfl)) (GoogleSql.Tree.store r) (List.mem_map_of_mem hrow) r (a5 r hrow) fun i _ => rfl

end Flowtract.Translate

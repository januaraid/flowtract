import Flowtract.GoogleSql.Tree.Script.Asserted
import Flowtract.GoogleSql.Tree.Script.Extended
import Flowtract.Translate.Sends
import Flowtract.Translate.Written

/-!
# Statements that Flowtract adds to a script, and the nodes for which the answer says so

The statements of a goal are those that were read of the script, and beside them there can be statements of Flowtract itself. `commands_extended` and `operationCommands_extended`: every statement that was
read is there, once and in its order, and everything beside them is of one of the kinds that `GoogleSql.Tree.Adds` lists, for a reason of this node (`dueOf`). Where the answer does not name a node (`addedWarning`), only checks of keys are added, before the first statement and after the last (`GoogleSql.Tree.Asserted`):
`script_added`, `operation_added`. The theorems about branches (`step_branches_run`, `Verify.verified_branches`) and about replaced partitions (`step_replaces`) say both of every node.
-/

namespace Flowtract.Translate

open Adapter (RawNode)
open GoogleSql.Tree (Adds Command Due Extended Scope)

theorem never_of {e : Schema.Expiry} (h : e.loses = false) : e = .never := by simpa [Schema.Expiry.loses] using h

theorem losesSome_mem {ages tables : List Schema.Table} {n : RawNode} {fading : List String} (h : losesSome ages n tables fading = false) :
    ∀ x, x = n.name ∨ x ∈ fading ∨ x ∈ tables.map (·.table) ∨ x ∈ n.helpers ++ n.beside → canLose ages n tables fading x = false := by
  intro x hx
  refine Bool.eq_false_iff.2 (List.any_eq_false.1 (Bool.or_eq_false_iff.1 h).1 x ?_)
  simpa only [List.mem_cons, List.mem_append] using hx

/-- What a table has none of, where its rows cannot go. -/
theorem canLose_none {ages tables : List Schema.Table} {n : RawNode} {fading : List String} {x : String} (h : canLose ages n tables fading x = false) :
    x ∉ fading ∧ (x = n.name → n.expires = .never) ∧ (∀ t ∈ tables, t.table = x → t.expires = .never) ∧ (declaredExpiry ages x).loses = false := by
  simp only [canLose, Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not, Bool.and_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and, Bool.not_eq_true] at h
  exact ⟨h.1.1.1, fun e => never_of (h.1.1.2.resolve_left fun f => f e), fun t ht e => never_of (h.1.2 t ht e), h.2⟩

theorem mayAdd_none {ages tables : List Schema.Table} {n : RawNode} {fading : List String} (h : mayAdd ages n tables fading = false) (hq : queryOnly n = false) :
    n.expires = .never ∧ expiring tables = [] ∧ n.shared = [] ∧ fading = [] ∧ (n.kind = .operation → ages = []) ∧ ∀ w ∈ n.helpers ++ n.beside, (declaredExpiry ages w).loses = false := by
  simp only [mayAdd, hq, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h
  obtain ⟨h, h3⟩ := h
  have known := losesSome_mem h
  have h1 : n.expires = .never := (canLose_none (known _ (.inl rfl))).2.1 rfl
  refine ⟨h1, List.filterMap_eq_nil_iff.2 fun t ht => ?_, h3, List.eq_nil_iff_forall_not_mem.2 fun x hx => (canLose_none (known _ (.inr (.inl hx)))).1 hx, fun hk => ?_, fun w hw => (canLose_none (known _ (.inr (.inr (.inr hw))))).2.2.2⟩
  · rw [fadingOf, (canLose_none (known _ (.inr (.inr (.inl (List.mem_map_of_mem ht)))))).2.2.1 t ht rfl]; rfl
  · have := (Bool.or_eq_false_iff.1 h).2
    simpa [hk] using this

/-! ## What is added -/

/-- **What there is to add for at one node.** Everything is read off the node, the declarations and the tables to which its statements give an expiration.

意味: ノード `n` のスクリプトに、文を加える理由になるもの。`ages` は期限つきで宣言されたテーブル、`tables` は依存先のテーブル、`fading` は文が分割の期限を設定したテーブル。
* `expires` — 期限は、ノードの設定のもの（`n` のテーブル）、文の設定したもの（どの行も消えうるとする）、宣言されたもの
* `outside` — 依存先のテーブルと、その写しの、宣言された期限で消えうる行
* `copies` — 写しを変えるのは、ほかの要素も書くテーブルと、期限つきで宣言された依存先
* `keys` — 確かめるキーは、プロジェクトのどれかの要素か契約が、そのテーブルか、文が読むだけのテーブルに宣言するもの。文のどの間にも現れうるもの（`RawNode.anytime`）を含む -/
def dueOf (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) : Due where
  expires x e := x = n.name ∧ e = n.expires ∨ x ∈ fading ∧ e = .anyRow ∨ e = declaredExpiry ages x ∨ ∃ t ∈ tables, t.table = x ∧ t.expires = e
  outside f := f ∈ expiringCopies (tables.map (·.table)) tables
  copies x := x ∈ n.shared ∨ ∃ t ∈ tables, t.table = x ∧ t.expires.loses = true
  keys x k := (x, k) ∈ n.known ∨ (x, k) ∈ n.keyedBy.map (·.2) ∨ (x, k) ∈ n.readKeys ∨ (x, k) ∈ n.anytime

theorem keysOf_start {known : List (String × GoogleSql.TableKey)} {t : String} {k : GoogleSql.TableKey} (h : k ∈ GoogleSql.Tree.keysOf known true t [] [] []) : (t, k) ∈ known := by
  unfold GoogleSql.Tree.keysOf at h
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    cases h; exact e.1.1 ▸ hx
  · cases h

theorem firstChecks_kinds {D : Due} {s : Scope} {changed : List String} {read : List (String × GoogleSql.TableKey)} (hs : s.keys = []) (hk : ∀ x ∈ s.known, D.keys x.1 x.2) (ha : ∀ x ∈ s.anytime, D.keys x.1 x.2) (hr : ∀ x ∈ read, D.keys x.1 x.2) :
    ∀ c ∈ s.firstChecks changed read, Adds D c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  case inr =>
    obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 hc
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact .check (hr x (List.mem_eraseDups.1 hx)) h
  obtain ⟨t, -, h⟩ := List.mem_flatMap.1 hc
  obtain ⟨k, hm, h⟩ := List.mem_filterMap.1 h
  split at h
  · refine .check ?_ h
    rcases List.mem_append.1 (List.mem_eraseDups.1 hm) with hm | hm
    · rw [hs] at hm; exact hk _ (keysOf_start hm)
    · obtain ⟨x, hx, hm⟩ := List.mem_filterMap.1 hm
      split at hm
      · rename_i e
        simp only [Bool.and_eq_true, beq_iff_eq] at e
        cases hm; exact e.1 ▸ ha x hx
      · cases hm
  · cases h

theorem lastChecks_kinds {D : Due} {s : Scope} {late : List (String × GoogleSql.TableKey)} (hk : ∀ x ∈ late, D.keys x.1 x.2) : ∀ c ∈ s.lastChecks late, Adds D c := by
  intro c hc
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 hc
  obtain ⟨t, h1, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
  · -- the table was found by its name
    have e : t.name = x.1 := by
      have := List.find?_some (Option.filter_eq_some_iff.1 h1).1
      simpa using this
    exact .check (e ▸ hk x hx) h

/-- 題名: 検証の対象にする文の並びは、スクリプトから読んだ文のどれをも、その順に 1 回ずつ含み、そのほかには、Flowtract の加える、決まった種類の文だけを含む

変数:
* `D` — 文を加える理由になるもの
* `w` — スクリプト
* `t` — 読み取りに渡すもの
* `s` — 最後の文の後に見えるもの
* `cs` — 読んだ文の並び -/
theorem commands_extended {D : Due} {w : Script} {t : Desk} (hf : ∀ c ∈ w.first, Adds D c) (hl : ∀ x ∈ w.late, D.keys x.1 x.2) (hs : ∀ x ∈ w.shared, D.copies x)
    (ht : ∀ x ∈ t.tables, x.expires.loses = true → D.copies x.table) (hn : D.expires w.before.target w.expires) (he : ∀ x ∈ t.tables, D.expires x.table x.expires) (hd : ∀ x, D.expires x (declaredExpiry t.ages x))
    (ho : ∀ f ∈ expiringCopies (t.tables.map (·.table)) t.tables, D.outside f) (hw : ∀ x, w.there = some x → x.name = w.before.target) (s : Scope) (cs : List Command) :
    Extended D cs (w.commands t s cs) := by
  have hall : Extended D cs (w.all s cs) := .before hf (.after (lastChecks_kinds hl) (.refl cs))
  unfold Script.commands
  generalize w.all s cs = al at hall
  have hloose : ∀ x ∈ w.loose t al, D.copies x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact hs x hx
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hx).1
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
      simp only [Bool.and_eq_true] at h2
      exact ht u h1 h2.1.1
  have named : ∀ n x, w.table t al n = some x → x.name = n := fun n x hx => by
    unfold Script.table at hx
    split at hx
    · rename_i e; exact (hw x hx).trans e.symm
    · split at hx
      · obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl
      · cases hx
  have gone : ∀ n ∈ w.names t al, ∀ x : GoogleSql.Tree.Target, x.name = n → ∀ f, x.fading (w.age t n) = some f → D.Gone x f := by
    intro n _ x hx f hf
    refine ⟨_, ?_, hf⟩
    unfold Script.age at hf ⊢
    split
    · rename_i e; rw [hx, e]; exact hn
    · rename_i e
      rw [ite_eq_right e] at hf
      split
      · rw [← hx]; exact hd _
      rename_i e'
      rw [ite_eq_right e'] at hf
      unfold ageIn at hf ⊢
      cases hq : t.tables.find? fun y => y.table == n && y.expires.loses with
      | none => rw [hq] at hf; cases hf
      | some y =>
        have h1 := List.find?_some hq
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact (hx.trans h1.1.symm) ▸ he y (List.mem_of_find?_eq_some hq)
  have out : ∀ f ∈ expiringCopies (w.loose t al) t.tables, D.outside f := fun f hf => ho f <| by
    unfold expiringCopies expiring at hf ⊢
    obtain ⟨y, hy, h⟩ := List.mem_filterMap.1 hf
    refine List.mem_filterMap.2 ⟨y, ?_, h⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_left _ hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact List.mem_append_right _ (List.mem_map.2 ⟨z, List.mem_filter.2 ⟨(List.mem_filter.1 hz).1, by simpa using ⟨z, (List.mem_filter.1 hz).1, rfl⟩⟩, rfl⟩)
  refine .before (fun c hc => ?_) (.planOf (.onCopies hloose (part := []) hall) gone out _ named)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  obtain ⟨n, hm, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hx)
  obtain ⟨f, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  exact .loss (gone n hm y (named n y h1) f h3)

theorem lateOn_keyed {n : RawNode} {ws : List String} : ∀ x ∈ n.lateOn ws, x ∈ n.keyedBy.map (·.2) := by
  intro x hx
  unfold RawNode.lateOn at hx
  split at hx
  · cases hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hx)
    exact List.mem_map_of_mem (List.mem_filter.1 hy).1

/-- 題名: 操作についても、検証の対象にする文の並びは、読んだ文のどれをも、その順に 1 回ずつ含み、そのほかには、Flowtract の加える、決まった種類の文だけを含む

変数:
* `ages` — 期限つきで宣言されたテーブル
* `moved` — 更新した後の内容を読むノード
* `n` — 操作
* `tables` — 依存先のテーブル
* `fading` — 文が分割の期限を設定したテーブル
* `s` — 最後の文の後に見えるもの
* `ws` — 操作の書くほかのテーブル
* `cs` — 読んだ文の並び -/
theorem operationCommands_extended (ages : List Schema.Table) (moved : List String) (n : RawNode) (tables : List Schema.Table) (fading : List String) (s : Scope) (ws : List String) (cs : List Command) :
    Extended (dueOf ages n tables fading) cs (operationCommands ages n tables fading (operationAll n (startOf n moved tables) ws s cs)) := by
  refine .planOf (.before (fun c hc => firstChecks_kinds (D := dueOf ages n tables fading) (s := .start n.name none (startOf n moved tables).there) (changed := n.rewritten) (read := untouched cs n.readKeys) rfl
      (fun x hx => Or.inl (List.mem_filter.1 hx).1) (fun x hx => Or.inr (.inr (.inr hx))) (fun x hx => Or.inr (.inr (.inl (List.mem_filter.1 hx).1))) c hc)
      (.after (lastChecks_kinds (D := dueOf ages n tables fading) fun x hx => Or.inr (.inl (lateOn_keyed x hx))) (.refl cs))) (fun m _ t ht f hf => ⟨_, ?_, hf⟩)
    (fun f hf => ?_) _ nofun
  · unfold operationAge at hf ⊢
    split
    · rename_i e; exact .inr (.inl ⟨ht ▸ List.contains_iff_mem.1 e, rfl⟩)
    · rename_i e
      rw [ite_eq_right e] at hf
      split
      · exact .inr (.inr (.inl (by rw [ht])))
      · rename_i e'
        rw [ite_eq_right e'] at hf
        split
        · rename_i e''; exact .inl ⟨ht.trans e'', rfl⟩
        · rename_i e''; rw [ite_eq_right e''] at hf; cases hf
  · show f ∈ expiringCopies _ tables
    unfold expiringCopies expiring
    rw [List.filterMap_append]
    exact List.mem_append_left _ hf

/-! ## Where only checks are added -/

/-- **A script of the node `n`**: of the kinds stated, everything that is added; and only checks of keys before the first and after the last statement, where the answer does not name the node (`mayAdd`). The equations hold of every script that is chosen, by its definition. -/
theorem script_added {ages tables : List Schema.Table} {moved fades : List String} {n : RawNode} (hq : queryOnly n = false) {w : Script} {t : Desk} (ht : t.tables = tables) (ha : t.ages = ages)
    {own : Option GoogleSql.Tree.ScopeTable} (hb : w.before.target = n.name) (hw : ∀ x, w.there = some x → x.name = n.name) (h1 : w.expires = n.expires ∨ w.expires = fadingExpiry fades n.name n.expires) (h2 : w.shared = n.shared) (h3 : w.late = n.late)
    (h4 : w.first = (startOf n moved tables).first n own) (h5 : w.helpers = n.helpers ++ n.beside) (s : Scope) (cs : List Command) :
    Extended (dueOf ages n tables fades) cs (w.commands t s cs) ∧ (mayAdd ages n tables fades = false → ∃ k, GoogleSql.Tree.Asserted k cs (w.commands t s cs)) := by
  subst ht ha
  refine ⟨commands_extended (D := dueOf t.ages n t.tables fades) (by rw [h4]; exact firstChecks_kinds rfl (fun x hx => Or.inl (List.mem_filter.1 hx).1) (fun x hx => Or.inr (.inr (.inr hx))) fun x hx => Or.inr (.inr (.inl hx))) (fun x hx => Or.inr <| .inl (lateOn_keyed x (ws := n.beside) (show x ∈ n.late from h3 ▸ hx)))
    (fun x hx => Or.inl (h2 ▸ hx)) (fun x hx hl => Or.inr ⟨x, hx, rfl, hl⟩) ?_ (fun x hx => Or.inr (.inr (.inr ⟨x, hx, rfl, rfl⟩))) (fun x => Or.inr (.inr (.inl rfl))) (fun _ h => h) (fun x hx => (hw x hx).trans hb.symm) s cs, fun hm => ?_⟩
  · rw [hb]
    rcases h1 with h1 | h1
    · exact .inl ⟨rfl, h1⟩
    · unfold fadingExpiry at h1
      split at h1
      · rename_i e; exact .inr (.inl ⟨List.contains_iff_mem.1 e, h1⟩)
      · exact .inl ⟨rfl, h1⟩
  · obtain ⟨a1, a2, a3, rfl, -, a7⟩ := mayAdd_none hm hq
    refine ⟨w.first.length, w.first, s.lastChecks w.late, ?_, rfl, fun c hc => ?_⟩
    · rw [Script.commands_same (h1.elim (·.trans a1) (·.trans a1)) a2 (h2.trans a3) (h5 ▸ a7)]; rfl
    · rcases List.mem_append.1 hc with hc | hc
      · exact firstChecks_assert c (h4 ▸ hc)
      · exact lastChecks_assert c hc

theorem operation_added {ages tables : List Schema.Table} {moved fades : List String} {n : RawNode} (hq : queryOnly n = false) (hk : n.kind = .operation) (s : Scope) (cs : List Command)
    (ws : List String) :
    Extended (dueOf ages n tables fades) cs (operationCommands ages n tables fades (operationAll n (startOf n moved tables) ws s cs)) ∧
      (mayAdd ages n tables fades = false → ∃ k, GoogleSql.Tree.Asserted k cs (operationCommands ages n tables fades (operationAll n (startOf n moved tables) ws s cs))) := by
  refine ⟨operationCommands_extended .., fun hm => ?_⟩
  · obtain ⟨a1, a2, -, rfl, a6, -⟩ := mayAdd_none hm hq
    cases a6 hk
    refine ⟨_, (startOf n moved tables).first (operationReads n cs) none, s.lastChecks (n.lateOn ws), ?_, rfl, fun c hc => (List.mem_append.1 hc).elim (firstChecks_assert c) (lastChecks_assert c)⟩
    rw [operationCommands_same a1 a2]; rfl

/-- The tree of a node with the tables that its statements give an expiration, chosen so that the check of the answer speaks about them. -/
theorem Origin.quiet {q : Prop} {snap : Bool} {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {sql : String} {source : GoogleSql.Tree.Stage}
    (h : Origin snap desk ages tables moved n sql source) (told : q → ∃ fades, OriginWith snap desk ages tables moved n sql fades source ∧ mayAdd ages n tables fades = false) :
    ∃ fades, OriginWith snap desk ages tables moved n sql fades source ∧ (q → mayAdd ages n tables fades = false) := by
  by_cases hq : q
  · obtain ⟨fades, h1, h2⟩ := told hq
    exact ⟨fades, h1, fun _ => h2⟩
  · obtain ⟨fades, h1⟩ := h
    exact ⟨fades, h1, fun h => absurd h hq⟩

theorem updates_scripted {n : RawNode} {inc : Adapter.RawIncremental} (h : n.incremental = some inc) : queryOnly n = false := by simp [queryOnly, h]

end Flowtract.Translate

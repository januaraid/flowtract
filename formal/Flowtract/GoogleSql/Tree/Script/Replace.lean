import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Replace — replacing a table keeps its partitioning

The page of CREATE TABLE: OR REPLACE cannot replace a table with one of another kind of partitioning. The page of ALTER TABLE: a column by which the table is
partitioned or clustered is neither dropped nor renamed. So a statement that would fail for this reason in every run is refused, and what is known of the
partitioning stays right from statement to statement (`replaced_split`, `altered_split`). What a statement asks of a table that may be there before the script is
remembered (`first_split`), because the next run finds what this one leaves (`Translate.split_sound`).
-/

namespace Flowtract.GoogleSql.Tree
open Proto

variable {α β : Type}

/-- Every result of `x` satisfies `P`. -/
def Yields (P : β → Prop) (x : V β) : Prop := ∀ r, x = .ok r → P r

theorem yields_ok {P : β → Prop} {b : β} (h : P b) : Yields P (.ok b : V β) := by intro r e; cases e; exact h

theorem yields_bind {P : β → Prop} {x : V α} {f : α → V β} (h : ∀ a, x = .ok a → Yields P (f a)) : Yields P (x >>= f) := by
  cases x with
  | error e => intro r h; cases h
  | ok a => exact h a rfl

theorem yields_ite {P : β → Prop} {c : Prop} [Decidable c] {x y : V β} (hx : c → Yields P x) (hy : ¬c → Yields P y) : Yields P (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem refused_else {c : Prop} [Decidable c] {e : ReadRefusal} {x : V α} {y : α} (h : (if c then refuse e else x) = .ok y) : x = .ok y := by
  split at h
  · cases h
  · exact h

theorem Scope.inherited_named {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} {r : ScopeTable × Scope}
    (h : s.inherited what name source cols os = .ok r) : r.1.name = name := by
  unfold Scope.inherited at h
  repeat' first
    | (cases h; done)
    | (cases h; rfl)
    | split at h
    | dsimp only at h

theorem Scope.withTable_table? (s : Scope) (t : ScopeTable) : (s.withTable t).table? t.name = some t := by simp [Scope.withTable, Scope.table?]

theorem Scope.began_table? (s : Scope) (n : String) (os : List RawOption) (m : String) : (s.began n os).table? m = s.table? m := by
  unfold Scope.began Scope.fades; dsimp only; split <;> split <;> rfl

theorem ScopeTable.split_some {t : ScopeTable} {w : List Kept × List Kept} (h : t.split = some w) : t.form = some (w, none) := by
  unfold ScopeTable.split at h
  obtain ⟨⟨a, o⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  cases o with
  | none => cases h2; exact h1
  | some _ => cases h2

theorem splitReason_none {t : ScopeTable} {new : Option SplitForm} (h : splitReason t new = none) : t.split.isSome = true ∧ t.form = new := by
  unfold splitReason at h
  split at h
  · rename_i g
    simpa using g
  · cases h

theorem Scope.replaces_ok {s : Scope} {t : ScopeTable} {n : String} {x : Option SplitForm} {u : Unit} (ht : s.table? n = some t)
    (h : s.replaces true n x = .ok u) : splitReason t x = none := by
  unfold Scope.replaces at h
  rw [ht] at h
  dsimp only [Option.bind] at h
  cases e : splitReason t x with
  | none => rfl
  | some r => rw [e] at h; cases h

theorem ScopeTable.optioned_form (t : ScopeTable) (os : List RawOption) (x : SplitForm × Bool) : (t.optioned os x).form = if x.2 then some x.1 else none := rfl

theorem made_split {s : Scope} {t0 t : ScopeTable} {os : List RawOption} {x : SplitForm × Bool} {n : String} (hn : t0.name = n)
    (h : splitReason t (if x.2 then some x.1 else none) = none) :
    ∃ t' new, (s.withTable (t0.optioned os x)).table? n = some t' ∧ t.split = some new ∧ t'.split = some new ∧ (if x.2 then some x.1 else none) = some (new, none) := by
  obtain ⟨h1, h2⟩ := splitReason_none h
  obtain ⟨new, hw⟩ := Option.isSome_iff_exists.1 h1
  have hx := h2 ▸ ScopeTable.split_some hw
  refine ⟨t0.optioned os x, new, ?_, hw, by rw [ScopeTable.split, ScopeTable.optioned_form, hx]; rfl, hx⟩
  subst hn; exact Scope.withTable_table? s (t0.optioned os x)

theorem Scope.inherited_scope {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} {r : ScopeTable × Scope}
    (h : s.inherited what name source cols os = .ok r) : r.2.tables = s.tables ∧ r.2.dropped = s.dropped ∧ r.2.replaced = s.replaced := by
  unfold Scope.inherited Scope.relies at h
  repeat' first
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl, rfl⟩)
    | split at h
    | dsimp only at h

theorem Scope.began_scope (s : Scope) (n : String) (os : List RawOption) :
    (s.began n os).tables = s.tables ∧ (s.began n os).dropped = s.dropped ∧ (s.began n os).replaced = s.replaced := by
  unfold Scope.began Scope.fades; dsimp only; split <;> split <;> exact ⟨rfl, rfl, rfl⟩

theorem likeName_written {l : Option RawLike} {o : Option String} (h : likeName l = .ok o) : likeWritten l = o := by
  unfold likeName at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · rename_i a i b
    by_cases e : a = b ∧ i = 0
    · rw [ite_eq_left e] at h; cases h; rfl
    · rw [ite_eq_right e] at h; cases h
  · cases h

/-- 意味: `t0` の、分割とクラスタ化と、制限の元（`ScopeTable.drawn`）が、CREATE TABLE の文 `c` に書かれた元のテーブルについて分かっているものであること。元が、文の前に見えるもの `s` にあれば、そのテーブルのもの、無ければ、元の名前だけである。 -/
def FromSource (s : Scope) (c : RawTable) (t0 : ScopeTable) : Prop :=
  ∀ source, c.source? = some source → (∃ t1, s.table? source = some t1 ∧ t0.laid = t1.laid ∧ t0.steady = t1.steady ∧ t0.drawn = t1.drawn) ∨
    (s.table? source = none ∧ t0.laid = (([], []), some source) ∧ t0.steady = true)

theorem Scope.inherited_laid {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} {r : ScopeTable × Scope}
    (h : s.inherited what name source cols os = .ok r) : (∃ t1, s.table? source = some t1 ∧ r.1.laid = t1.laid ∧ r.1.steady = t1.steady ∧ r.1.drawn = t1.drawn) ∨
      (s.table? source = none ∧ r.1.laid = (([], []), some source) ∧ r.1.steady = true) := by
  unfold Scope.inherited at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i t1 ht
    split at h
    · cases h; exact .inl ⟨t1, ht, rfl, rfl, rfl⟩
    · cases h
  · rename_i ht
    split at h
    · cases h
    split at h
    · cases h
    · cases h; exact .inr ⟨ht, rfl, rfl⟩

/-- What CREATE TABLE leaves. `s1` is what is seen while the statement is read: the tables, and what is remembered of them, are those before it. With IF NOT EXISTS a table that is
there stays (`hK`). -/
theorem createOf_yields {P : List Command × Scope → Prop} {s : Scope} {c : RawTable}
    (hP : ∀ (cs : List Command) (s1 s' : Scope) (t' : ScopeTable) (temp : Bool) (mode : CreateMode) (u : Unit), t'.name = c.name → createTemp c.1.1.2.2.1 = .ok temp →
      createMode c.mode = .ok mode →
      (s1.tables = s.tables ∧ s1.dropped = s.dropped ∧ s1.replaced = s.replaced) → (s'.tables = s.tables ∧ s'.dropped = s.dropped ∧ s'.replaced = s.replaced) →
      splitReasons c.1.2.1 (c.laidAfter t').1 = [] → s1.replaces (decide (mode = .replace) && c.2.1.1.isNone) c.name (c.splitAfter t') = .ok u → FromSource s c t' →
      P (cs, ((s'.needing (demandsFilter c.1.2.1) (agesPartitions c.1.2.1) (c.laidAfter t').1).replacing (decide (mode = .replace) && c.2.1.1.isNone) temp c.name (c.splitAfter t')).withTable (t'.optioned c.1.2.1 (c.laidAfter t'))))
    (hK : ∀ (cs : List Command) (s' : Scope), createMode c.mode = .ok .keep → s'.tables = s.tables ∧ s'.dropped = s.dropped ∧ s'.replaced = s.replaced → (s.table? c.name).isSome = true → P (cs, s')) :
    Yields P (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  dsimp only [RawTable.mode, RawTable.name] at hP hK
  unfold Scope.createOf
  dsimp only
  generalize hl : RawTable.laidAfter _ = laid at hP ⊢
  generalize RawTable.splitAfter _ = split at hP ⊢
  refine yields_bind fun src hsrc => ?_
  have h1 := Scope.began_scope s (pathName path) options
  generalize s.began (pathName path) options = s1 at *
  refine yields_bind fun temp ht => ?_
  refine yields_bind fun mode' hmode => ?_
  -- what is done with a table that is ready
  have key : ∀ (cs : List Command) (y : ScopeTable × Scope) (u : Unit), y.1.name = pathName path →
      (y.2.tables = s.tables ∧ y.2.dropped = s.dropped ∧ y.2.replaced = s.replaced) →
      withReasons (splitReasons options (laid y.1).1) (s1.replaces (decide (mode' = .replace) && clone.isNone) (pathName path) (split y.1)) = .ok u →
      FromSource s (((x0, path, scope, mode), options, written, x3, x1, like, x2), (clone, copy), part, clus, query) y.1 →
      P (cs, if mode' = .keep && (y.2.table? (pathName path)).isSome then y.2 else
        ((y.2.needing (demandsFilter options) (agesPartitions options) (laid y.1).1).replacing (decide (mode' = .replace) && clone.isNone) temp (pathName path) (split y.1)).withTable (y.1.optioned options (laid y.1))) := by
    intro cs y u hn h2 ha hf
    obtain ⟨ha1, ha2⟩ := withReasons_ok.1 ha
    split
    · rename_i hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      exact hK _ _ (hk.1 ▸ hmode) h2 (by rw [← hk.2]; exact congrArg _ (congrArg (List.find? _) h2.1.symm))
    · exact hP _ _ _ _ _ _ u hn ht hmode h1 h2 ha1 ha2 hf
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => ?_
  refine yields_bind fun _ _ => ?_
  refine yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  split
  · exact yields_bind nofun
  split
  · rename_i source hcl
    refine yields_ite (fun _ => nofun) fun _ => ?_
    refine yields_ite (fun _ => nofun) fun _ => ?_
    split
    · refine yields_ite (fun _ => nofun) fun _ => ?_
      refine yields_bind fun y hy => ?_
      refine yields_bind fun u ha => ?_
      have h2 := Scope.inherited_scope hy
      refine yields_ok (key _ y u (Scope.inherited_named hy) ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩ ha fun source hs => ?_)
      simp only [RawTable.source?, hcl] at hs
      cases hs
      have := Scope.inherited_laid hy
      rwa [show s1.table? _ = s.table? _ from congrArg (List.find? _) h1.1] at this
    · nofun
  · rename_i hcl
    refine yields_bind fun y hy => ?_
    refine yields_bind fun u ha => ?_
    have hn : y.1.name = pathName path ∧ y.2.tables = s1.tables ∧ y.2.dropped = s1.dropped ∧ y.2.replaced = s1.replaced := by
      split at hy
      · exact ⟨Scope.inherited_named (refused_else (refused_else hy)), Scope.inherited_scope (refused_else (refused_else hy))⟩
      · cases hy; exact ⟨rfl, rfl, rfl, rfl⟩
    have h2 : y.2.tables = s.tables ∧ y.2.dropped = s.dropped ∧ y.2.replaced = s.replaced := ⟨hn.2.1.trans h1.1, hn.2.2.1.trans h1.2.1, hn.2.2.2.trans h1.2.2⟩
    have hf : FromSource s (((x0, path, scope, mode), options, written, x3, x1, like, x2), (clone, copy), part, clus, query) y.1 := by
      intro source hs
      simp only [RawTable.source?, hcl] at hs
      cases (likeName_written hsrc).symm.trans hs
      have := Scope.inherited_laid (refused_else (refused_else hy))
      rwa [show s1.table? _ = s.table? _ from congrArg (List.find? _) h1.1] at this
    split
    · exact yields_ok (key _ y u hn.1 h2 ha hf)
    · refine yields_ite (fun _ => nofun) fun _ => ?_
      refine yields_ite (fun _ => yields_ok (key _ y u hn.1 h2 ha hf)) fun _ => ?_
      refine yields_ite (fun _ => nofun) fun _ => ?_
      refine yields_ite (fun _ => nofun) fun _ => ?_
      exact yields_ok (key _ y u hn.1 h2 ha hf)

/-- 題名: スクリプトが作るテーブルの名前は、ノードの中での名前も、変数のテーブルの名前ではない

**No table a script makes is taken for a variable.** A name with `@` is refused.

変数:
* `s` — 文の前に見えるもの
* `c` — CREATE TABLE の文
* `r` — それを読んだ結果
* `node` — ノードと、文の番号。例: `mart.sales@1` -/
theorem Scope.createOf_not_variable {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) (node : String) :
    Core.isVariable c.name = false ∧ Core.isVariable (node ++ "/" ++ c.name) = false := by
  have hn : '@' ∉ c.name.toList := by
    refine (show Yields (fun _ => '@' ∉ c.name.toList) (s.createOf c) from ?_) r h
    unfold Scope.createOf
    dsimp only
    refine yields_bind fun _ _ => yields_bind fun _ _ => yields_bind fun _ _ => yields_ite (fun _ => yields_bind nofun) fun hc => ?_
    intro _ _ hm
    exact hc (by simp only [Bool.or_eq_true]; exact .inl (List.contains_iff_mem.2 hm))
  have key : ∀ l : List Char, '@' ∉ l.takeWhile (· != '/') → ∀ n : String, n.toList.reverse = l → Core.isVariable n = false := by
    intro l hl n e
    unfold Core.isVariable
    rw [e]
    split
    · rename_i cs hs
      exact absurd (List.mem_reverse.1 (hs ▸ List.mem_cons_self)) hl
    · rfl
  have own : '@' ∉ c.name.toList.reverse.takeWhile (· != '/') := fun hm => hn (List.mem_reverse.1 ((List.takeWhile_sublist _).subset hm))
  refine ⟨key _ own _ rfl, key (c.name.toList.reverse ++ '/' :: node.toList.reverse) (fun hm => ?_) _ (by simp [String.toList_append])⟩
  rw [List.takeWhile_append] at hm
  split at hm
  · simp only [bne_self_eq_false, Bool.false_eq_true, not_false_eq_true, List.takeWhile_cons_of_neg, List.append_nil] at hm
    exact hn (List.mem_reverse.1 hm)
  · exact own hm

/-- What CREATE OR REPLACE TABLE leaves, unless it is a CLONE. -/
theorem createOf_makes {P : List Command × Scope → Prop} {s : Scope} {c : RawTable} (hm : c.mode = "CREATE_OR_REPLACE") (hc : c.2.1.1 = none)
    (hP : ∀ (cs : List Command) (s1 s' : Scope) (t' : ScopeTable) (os : List RawOption) (temp : Bool) (u : Unit), t'.name = c.name → createTemp c.1.1.2.2.1 = .ok temp →
      (s1.tables = s.tables ∧ s1.dropped = s.dropped ∧ s1.replaced = s.replaced) → (s'.tables = s.tables ∧ s'.dropped = s.dropped ∧ s'.replaced = s.replaced) →
      s1.replaces true c.name (c.splitAfter t') = .ok u →
      P (cs, (s'.replacing true temp c.name (c.splitAfter t')).withTable (t'.optioned os (c.laidAfter t')))) :
    Yields P (s.createOf c) := by
  refine createOf_yields (fun cs s1 s' t' temp mode u hn ht hmode h1 h2 _ ha _ => ?_) fun cs s' hk _ _ => ?_
  · rw [hm] at hmode
    cases hmode
    rw [hc] at ha ⊢
    exact hP cs s1 (s'.needing _ _ _) t' _ temp u hn ht h1 h2 ha
  · rw [hm] at hk; cases hk

theorem Scope.table?_tables {s s' : Scope} (h : s'.tables = s.tables) (n : String) : s'.table? n = s.table? n := by unfold Scope.table?; rw [h]

/-- What CREATE OR REPLACE TABLE leaves, when a table of the name is there. -/
theorem createOf_replaced {P : List Command × Scope → Prop} {s : Scope} {c : RawTable} (hm : c.mode = "CREATE_OR_REPLACE") (hc : c.2.1.1 = none)
    {t : ScopeTable} (ht : s.table? c.name = some t)
    (hP : ∀ (cs : List Command) (s' : Scope) (t' : ScopeTable) (os : List RawOption), t'.name = c.name → splitReason t (c.splitAfter t') = none →
      P (cs, s'.withTable (t'.optioned os (c.laidAfter t')))) :
    Yields P (s.createOf c) :=
  createOf_makes hm hc fun _ _ _ _ _ _ _ hn _ h1 _ ha => hP _ _ _ _ hn (Scope.replaces_ok ((Scope.table?_tables h1.1 _).trans ht) ha)

/-- **What the statement asks of a table that may be there before the script is remembered**, to be compared with what the script leaves (`Translate.split_sound`).

題名: CREATE OR REPLACE TABLE の文は、スクリプトがまだ作っても消してもいないテーブルを置き換えるなら、そのテーブルの名前と、新しいテーブルの分割とクラスタ化を、覚えておくものに残す

一時テーブルは、ジョブの前には無いので、残さない。CLONE は、分割の違うテーブルも置き換えられるので、残さない。

変数:
* `s` — 文の前に見えるもの
* `c` — CREATE TABLE の文。例: `CREATE OR REPLACE TABLE p.d.t (…) PARTITION BY d`
* `r` — 残る文と、その後に見えるもの
* `t` — 文の後の、そのテーブル -/
theorem first_split {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) (hm : c.mode = "CREATE_OR_REPLACE") (hc : c.2.1.1 = none)
    (hs : createTemp c.1.1.2.2.1 = .ok false) (ht : s.table? c.name = none) (hd : c.name ∉ s.dropped) :
    ∃ t, r.2.table? c.name = some t ∧ (c.name, t.form) ∈ r.2.replaced := by
  refine createOf_makes (P := fun r => ∃ t, r.2.table? c.name = some t ∧ (c.name, t.form) ∈ r.2.replaced) hm hc ?_ r h
  intro cs s1 s' t' os temp _ hn he _ h2 _
  cases hs.symm.trans he
  refine ⟨t'.optioned os (c.laidAfter t'), ?_, ?_⟩
  · have := Scope.withTable_table? (s'.replacing true false c.name (c.splitAfter t')) (t'.optioned os (c.laidAfter t'))
    rwa [show (t'.optioned os (c.laidAfter t')).name = c.name from hn] at this
  · have h3 : (s'.table? c.name).isNone = true := by rw [Scope.table?_tables h2.1, ht]; rfl
    refine List.mem_append_right _ ?_
    rw [h3, h2.2.1, ScopeTable.optioned_form]
    simpa [RawTable.splitAfter, ScopeTable.optioned] using hd

theorem RawTable.splitAfter_written {c : RawTable} {t : ScopeTable} {new : List Kept × List Kept} (h : c.splitAfter t = some (new, none)) :
    (c.copies = false → new = splitOf c) ∧ ((splitOf c).1 ≠ [] → new.1 = (splitOf c).1) ∧ ((splitOf c).2 ≠ [] → new.2 = (splitOf c).2) := by
  unfold RawTable.splitAfter at h
  split at h
  · replace h := Option.some.inj h
    unfold RawTable.laidAfter at h
    dsimp only at h
    split at h
    · rename_i g
      obtain ⟨rfl, -⟩ := Prod.mk.inj h
      simp only [Bool.and_eq_true] at g
      refine ⟨fun e => absurd g.1 (by simp [e]), fun e => ?_, fun e => ?_⟩ <;> simp [List.isEmpty_iff, e]
    · cases h; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · cases h

/-- **CREATE OR REPLACE TABLE is accepted only where the partitioning and the clustering are known and stay the same.**

題名: 在るテーブルを CREATE OR REPLACE TABLE で置き換える文を、CLONE でなければ、受け付けるのは、そのテーブルの分割とクラスタ化が分かっていて、新しいものと同じときだけである

新しいテーブルの分割とクラスタ化は、文に書かれたものである。LIKE と COPY では、書かれていない方を、元のテーブルから引き継ぐ。

述べていないこと: スクリプトの前から在るテーブルの分割とクラスタ化が、作成の文のとおりであること（外部で確認する前提に挙げる）。

変数:
* `s` — 文の前に見えるもの
* `c` — CREATE TABLE の文。例: `CREATE OR REPLACE TABLE p.d.t (…) PARTITION BY d`
* `r` — 残る文と、その後に見えるもの
* `t` — 文の前に在る、同じ名前のテーブル
* `t'` — 文の後の、同じ名前のテーブル
* `new` — その分割とクラスタ化 -/
theorem replaced_split {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) (hm : c.mode = "CREATE_OR_REPLACE") (hc : c.2.1.1 = none)
    {t : ScopeTable} (ht : s.table? c.name = some t) :
    ∃ t' new, r.2.table? c.name = some t' ∧ t.split = some new ∧ t'.split = some new ∧
      (c.copies = false → new = splitOf c) ∧ ((splitOf c).1 ≠ [] → new.1 = (splitOf c).1) ∧ ((splitOf c).2 ≠ [] → new.2 = (splitOf c).2) := by
  refine createOf_replaced (P := fun r => ∃ t' new, r.2.table? c.name = some t' ∧ t.split = some new ∧ t'.split = some new ∧
      (c.copies = false → new = splitOf c) ∧ ((splitOf c).1 ≠ [] → new.1 = (splitOf c).1) ∧ ((splitOf c).2 ≠ [] → new.2 = (splitOf c).2)) hm hc ht ?_ r h
  intro cs s' t' os hn hx
  obtain ⟨u, new, h1, h2, h3, h4⟩ := made_split (s := s') (os := os) hn hx
  exact ⟨u, new, h1, h2, h3, RawTable.splitAfter_written h4⟩

/-- **ALTER TABLE leaves the columns alone by which the table is partitioned or clustered.**

題名: 列を変える ALTER TABLE を受け付けたなら、分割かクラスタ化に使われていると分かる列を、消しも、名前を変えも、別の型にもしていない

消すことと名前を変えることは、公式文書が認めない。別の型にすることについて公式文書は述べないので、断る。LIKE の文に、分割とクラスタ化の一方だけが書かれているときも、書かれた方については同じである。

述べていないこと: スクリプトの外のテーブルから引き継いだ分割とクラスタ化での、同じこと（`altered_taken`）。

変数:
* `s` — 文の前に見えるもの
* `place` — 文の場所
* `name` — テーブルの名前
* `quiet` — IF EXISTS と書かれていること
* `actions` — 文の操作。例: `DROP COLUMN d`
* `r` — 残る文と、その後に見えるもの
* `t` — 文の前に在るテーブル
* `a` — 操作の 1 つ -/
theorem altered_split {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {r : List Command × Scope}
    (h : s.alterOf place name quiet actions = .ok r) {t : ScopeTable} (ht : s.table? name = some t) {a : RawAction} (ha : a ∈ actions) : t.holds a = none := by
  unfold Scope.alterOf at h
  rw [ht] at h
  dsimp only at h
  obtain ⟨u, hu, -⟩ : ∃ u, t.keepsSplit actions = .ok u ∧ True := by
    cases e : t.keepsSplit actions with
    | ok u => exact ⟨u, rfl, trivial⟩
    | error _ => rw [e] at h; cases h
  unfold ScopeTable.keepsSplit at hu
  split at hu
  · cases hu
  · exact List.findSome?_eq_none_iff.1 ‹_› a ha

/-- 題名: 分割かクラスタ化をスクリプトの外のテーブルから引き継いだテーブルの列を、ALTER TABLE が消すか、名前を変えるか、別の型にするなら、その列は、元のテーブルの名前とともに、後で確かめるものに加わる

すべてのノードを読んだ後に、元を作るノードの分割とクラスタ化と比べる（`Translate.needs_sound`）。どのノードも元を作らないとき、その列が使われていないことは、この文についての前提（`alterNote`）が言う。

述べていないこと: 加わったものが、スクリプトの最後まで残ること。

変数:
* `s` — 文の前に見えるもの
* `place` — 文の場所
* `name` — テーブルの名前
* `quiet` — IF EXISTS と書かれていること
* `actions` — 文の操作。例: `DROP COLUMN d`
* `r` — 残る文と、その後に見えるもの
* `t` — 文の前に在るテーブル
* `source` — 引き継いだ元のテーブル
* `a` — 操作の 1 つ
* `n` — それが変える列と、別の型にするだけであること -/
theorem altered_taken {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {r : List Command × Scope}
    (h : s.alterOf place name quiet actions = .ok r) {t : ScopeTable} (ht : s.table? name = some t) {source : String} (hs : t.laid.2 = some source)
    {a : RawAction} (ha : a ∈ actions) {n : String × Bool} (hn : t.touches a = some n) : ∃ x ∈ r.2.assumed, x.1 = source ∧ .free n.1 n.2 ∈ x.2.2 := by
  have hm : n ∈ actions.filterMap t.touches := List.mem_filterMap.2 ⟨a, ha, hn⟩
  have hb : t.borrowed actions = [(source, (true, none), (actions.filterMap t.touches).map fun x => .free x.1 x.2)] := by
    unfold ScopeTable.borrowed
    rw [hs]
    cases e : actions.filterMap t.touches with
    | nil => rw [e] at hm; cases hm
    | cons _ _ => rfl
  have key : r.2.assumed = s.assumed ++ t.borrowed actions := by
    unfold Scope.alterOf at h
    rw [ht] at h
    dsimp only at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    split at h
    · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
    cases h; rfl
  exact ⟨_, key ▸ List.mem_append_right _ (hb ▸ List.mem_singleton_self _), rfl, List.mem_map_of_mem hm⟩

/-- 題名: ALTER の文が受け入れられるのは、BigQuery が 1 つの文に並べることを許す操作だけが並んでいるときに限る

変数:
* `s`、`place`、`joined` — 文の前に見えるもの、文の場所、ソースに結合する変数のテーブル
* `view` — ALTER VIEW であること
* `path`、`quiet` — テーブルかビューの名前と、IF EXISTS と書かれていること
* `actions` — 操作の並び。例: `ADD COLUMN c INT64, ALTER COLUMN b DROP DEFAULT`
* `r` — 文を読んだ結果 -/
theorem altered_combined {s : Scope} {place : Option String} {joined : List (Col × String)} {view : Bool} {path : List String} {actions : List RawAction} {quiet : Option Bool}
    {r : List Command × Scope} (h : (RawStmt.alter view (path, actions, quiet)).commands s place joined = .ok r) : combined actions = true := by
  unfold RawStmt.commands at h
  dsimp only at h
  split at h
  · unfold Scope.setOptions at h
    dsimp only at h
    split at h
    · cases h
    · unfold withReasons at h
      split at h
      · rename_i he
        by_cases hc : combined actions = true
        · exact hc
        · simp [hc] at he
      · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h, -⟩ := map_ok.1 h
  unfold Scope.alterOf at h
  split at h
  · split at h
    · rename_i hq
      simp only [Bool.and_eq_true] at hq
      exact hq.1.2
    · cases h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  · rename_i hm; simpa using hm

/-! ## The statement as it was read -/

theorem Scope.unzoned_table (s : Scope) (n : String) {t : ScopeTable} (h : s.table? n = some t) : ∃ t', s.unzoned.table? n = some t' ∧ t'.split = t.split := by
  unfold Scope.unzoned
  split
  · exact ⟨t, h, rfl⟩
  · refine ⟨{ t with defaults := t.defaults.map Default.unzoned }, ?_, rfl⟩
    unfold Scope.table? at h ⊢
    dsimp only
    rw [List.find?_map, show ((fun x : ScopeTable => x.name == n) ∘ fun t : ScopeTable => { t with defaults := t.defaults.map Default.unzoned }) = (·.name == n) from rfl, h]
    rfl

/-- What a statement does is what its reading makes of it (`RawStmt.commands`), and the tables that are seen after it are the ones this leaves. -/
theorem item_commands {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    (hk : it.kind = .statement ddl) {st : RawStmt} {joined : List (Col × String)} (hr : it.raw env s m = .ok (st, joined)) :
    ∃ x, (st.coded env s.target).commands s it.place joined = .ok x ∧ ∀ n t, x.2.table? n = some t → ∃ t', r.2.table? n = some t' ∧ t'.split = t.split := by
  obtain ⟨x, h1, he⟩ : ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ ∀ n, r.2.table? n = x.2.unzoned.table? n := by
    obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
    exact ⟨(raw, z.2), p.steps, fun _ => rfl⟩
  unfold Script.Item.steps at h1
  simp only [hk, hr] at h1
  obtain ⟨⟨st', joined'⟩, e1, h1⟩ := bind_ok.1 h1
  cases e1
  obtain ⟨y, e2, h1⟩ := bind_ok.1 h1
  obtain ⟨cs, e2, -⟩ := told_commands e2
  refine ⟨(cs, y.2), e2, fun n t ht => ?_⟩
  have e : x.2 = y.2 := by obtain ⟨_, -, h1⟩ := bind_ok.1 h1; cases h1; rfl
  rw [he n, e]
  exact y.2.unzoned_table n ht

/-- 意味: 読んだ文が、分割とクラスタ化を変えないこと。`s` は文の前に、`s'` は文の後に見えるもの、`st` は書かれたとおりに読んだ文。

* 在るテーブルを置き換える、CLONE でない CREATE OR REPLACE TABLE なら、前のテーブルの分割とクラスタ化が分かっていて、後のテーブルのものと同じで、文に書かれたものとも同じである
* 列を変える ALTER TABLE なら、どの操作も、前のテーブルの分割かクラスタ化に使われていると分かる列に触れていない -/
def KeepsSplit (s s' : Scope) (st : RawStmt) : Prop :=
  (∀ c, st = .create c → c.mode = "CREATE_OR_REPLACE" → c.2.1.1 = none → ∀ t, s.table? c.name = some t → ∃ t' new, s'.table? c.name = some t' ∧ t.split = some new ∧ t'.split = some new ∧
      (c.copies = false → new = splitOf c) ∧ ((splitOf c).1 ≠ [] → new.1 = (splitOf c).1) ∧ ((splitOf c).2 ≠ [] → new.2 = (splitOf c).2)) ∧
    ∀ path actions quiet, st = .alter false (path, actions, quiet) → ∀ t, s.table? (pathName path) = some t → ∀ a ∈ actions, t.holds a = none

theorem item_split {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    (hk : it.kind = .statement ddl) {st : RawStmt} {joined : List (Col × String)} (hr : it.raw env s m = .ok (st, joined)) : KeepsSplit s r.2 st := by
  obtain ⟨x, hx, ht⟩ := item_commands h hk hr
  refine ⟨fun c e hm hc t h1 => ?_, fun path actions quiet e t h1 a ha => ?_⟩
  · subst e
    obtain ⟨y, hy, rfl⟩ := map_ok.1 (((ite_eq_right (by rw [Scope.idle_replace hm]; decide)).trans (ite_eq_right (by rw [Scope.opens_replace hm]; decide))).symm.trans hx)
    obtain ⟨t', new, a1, a2, a3, a4⟩ := replaced_split hy hm hc h1
    obtain ⟨u, b1, b2⟩ := ht _ t' a1
    exact ⟨u, new, b1, a2, b2.trans a3, a4⟩
  · subst e
    rw [coded_same (st := .alter false (path, actions, quiet)) nofun] at hx
    simp only [RawStmt.commands, Bool.false_eq_true, ↓reduceIte] at hx
    split at hx
    · rename_i ho
      have := List.all_eq_true.1 ho a ha
      cases a <;> first | rfl | (cases this)
    · split at hx
      · cases hx
      · obtain ⟨y, hy, -⟩ := map_ok.1 hx
        exact altered_split hy h1 ha

/-- **A statement that changes columns is read only with the sentence that says what has to be confirmed.** What makes it fail and is decided outside is a premise of the answer (`alterNote`); `Reference.World.Alterable` speaks of these sentences.

題名: テーブルの列を変える ALTER を読んだら、その文が成功することを外で確認する前提の文が、記録にある

変数:
* `s` — 文の前に見えるもの
* `r` — 読んだ文と、その後に見えるもの
* `name` — ALTER のテーブル。例: 対象のテーブル
* `actions` — 操作。例: `ADD COLUMN note STRING` -/
theorem alter_told {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {r : List Command × Scope}
    (h : s.alterOf place name quiet actions = .ok r) (hc : r.1 ≠ []) : ∃ what cast known, alterNote what name cast known ∈ r.2.notes := by
  unfold Scope.alterOf at h
  cases ht : s.table? name with
  | none =>
    simp only [ht] at h
    split at h
    · cases h; exact absurd rfl hc
    · cases h
  | some t =>
    simp only [ht] at h
    obtain ⟨keys, -, h⟩ := bind_ok.1 h
    split at h
    · cases h
    obtain ⟨⟨cs, seen⟩, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · cases h
    injection h with h
    subst h
    dsimp only at hc ⊢
    split at hc
    · exact absurd rfl hc
    · rename_i hs
      rw [ite_eq_right hs]
      exact ⟨_, _, _, List.mem_append_right _ List.mem_cons_self⟩

/-- **A table made from another one keeps where its limits come from.** What would have to be false: that after a CREATE TABLE LIKE, COPY or CLONE of the target that is there before the run, or of such a table, the new table is seen without a word
about the target; an ALTER of it would then be read as if its limits were known.

題名: LIKE、COPY、CLONE でテーブルを作る文の後に見える、その名前のテーブルの制限の元は、元のテーブルの制限の元と同じである

変数:
* `s` — 文の前に見えるもの
* `c` — CREATE TABLE の文。例: `CREATE TABLE p.d.copy COPY p.d.target`
* `r` — 残る文と、その後に見えるもの
* `source` — 元のテーブルの名前。例: 前から在る対象
* `t` — 文の前の、元のテーブル -/
theorem created_drawn {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) (hn : s.table? c.name = none ∨ c.mode ≠ "CREATE_IF_NOT_EXISTS")
    {source : String} (hs : c.source? = some source) {t : ScopeTable} (ht : s.table? source = some t) : ∃ t', r.2.table? c.name = some t' ∧ t'.drawn = t.drawn := by
  refine createOf_yields (P := fun r => ∃ t', r.2.table? c.name = some t' ∧ t'.drawn = t.drawn) ?_ ?_ r h
  · intro cs s1 s' t' temp mode _ hname _ _ _ _ _ _ hf
    refine ⟨t'.optioned c.1.2.1 (c.laidAfter t'), hname ▸ Scope.withTable_table? _ (t'.optioned c.1.2.1 (c.laidAfter t')), ?_⟩
    rcases hf source hs with ⟨t1, h1, -, -, h2⟩ | ⟨h1, -⟩
    · cases ht.symm.trans h1; exact h2
    · rw [ht] at h1; cases h1
  · intro _ _ hk _ hs
    rcases hn with hn | hn
    · rw [hn] at hs; cases hs
    · refine absurd ?_ hn
      unfold createMode at hk
      split at hk <;> first | assumption | cases hk

/-- **A length or NOT NULL that decides about the statement is asked for as it is written.** It would be false if an ALTER that takes NOT NULL away, or changes a type or a length, were read on a table whose limits go back to the target
from before the run with nothing in the answer but the sentence that its limits are not stricter.

題名: 前から在る対象のテーブルか、その制限を引き継いだテーブルの、型か長さを変えるか、NOT NULL を外す ALTER を読んだら、対象の列の制限が、作成の文の残すものとちょうど同じであることを外で確認する前提の文が、記録にある。ALTER の後のテーブルも、制限の元は変わらない

変数:
* `s` — 文の前に見えるもの
* `r` — 読んだ文と、その後に見えるもの
* `t` — 文の前のテーブル。例: 前から在る対象か、`CREATE TABLE w LIKE` で対象から作ったもの
* `limits` — 作成の文が対象に残す制限
* `actions` — 操作。例: `ALTER COLUMN code SET DATA TYPE STRING(20)`
* `a` — そのうち、列のいまの制限によって失敗しうるもの -/
theorem alter_exact {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} {r : List Command × Scope}
    (h : s.alterOf place name quiet actions = .ok r) {t : ScopeTable} (ht : s.table? name = some t) {limits : List String} (hd : t.drawn = some limits) :
    (∀ a ∈ actions, a.asksLimits = true → exactNote s.target limits ∈ r.2.notes) ∧ (r.2.table? name).bind (·.drawn) = some limits := by
  unfold Scope.alterOf at h
  simp only [ht] at h
  obtain ⟨keys, -, h⟩ := bind_ok.1 h
  split at h
  · cases h
  obtain ⟨⟨cs, seen⟩, -, h⟩ := bind_ok.1 h
  dsimp only at h
  split at h
  · cases h
  injection h with h
  subst h
  have e : t.name = name := by simpa using List.find?_some ht
  refine ⟨fun a ha hl => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_)), ?_⟩
  · have h1 : actions.any (·.asksLimits) = true := List.any_eq_true.2 ⟨a, ha, hl⟩
    simp [ScopeTable.exactNotes, hd, h1]
  · subst e
    have key : ∀ {o : Option ScopeTable} {x : ScopeTable}, o = some x → x.drawn = some limits → o.bind (·.drawn) = some limits := fun h h' => h ▸ h'
    exact key (Scope.withTable_table? s _) hd

end Flowtract.GoogleSql.Tree

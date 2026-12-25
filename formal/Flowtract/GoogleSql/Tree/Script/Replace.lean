import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Replace — replacing a table keeps its partitioning

The page of CREATE TABLE: OR REPLACE cannot replace a table with one of another kind of partitioning. The page of ALTER TABLE: a column by which the table is
partitioned or clustered is neither dropped nor renamed. So a statement that would fail for this reason in every run is refused, and what is known of the
partitioning stays right from statement to statement (`replaced_split`, `altered_split`).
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

theorem splitReason_none {t : ScopeTable} {new : Option (List Kept × List Kept)} (h : splitReason t new = none) : t.split.isSome = true ∧ t.split = new := by
  unfold splitReason at h
  split at h
  · rename_i g
    simpa using g
  · cases h

theorem Scope.replaces_ok {s : Scope} {t : ScopeTable} {n : String} {x : Option (List Kept × List Kept)} {u : Unit} (ht : s.table? n = some t)
    (h : s.replaces .replace n x = .ok u) : splitReason t x = none := by
  unfold Scope.replaces at h
  rw [ht] at h
  dsimp only [Option.bind] at h
  cases e : splitReason t x with
  | none => rfl
  | some r => rw [e] at h; cases h

theorem made_split {s : Scope} {t0 t : ScopeTable} {os : List RawOption} {x : Option (List Kept × List Kept)} {n : String} (hn : t0.name = n)
    (h : splitReason t x = none) :
    ∃ t' new, (s.withTable (t0.optioned os x)).table? n = some t' ∧ t.split = some new ∧ t'.split = some new ∧ x = some new := by
  obtain ⟨h1, h2⟩ := splitReason_none h
  obtain ⟨new, hw⟩ := Option.isSome_iff_exists.1 h1
  refine ⟨t0.optioned os x, new, ?_, hw, h2 ▸ hw, h2 ▸ hw⟩
  subst hn; exact Scope.withTable_table? s (t0.optioned os x)

/-- What CREATE OR REPLACE TABLE leaves, when a table of the name is there. -/
theorem createOf_replaced {P : List Command × Scope → Prop} {s : Scope} {c : RawTable} (hm : c.mode = "CREATE_OR_REPLACE")
    {t : ScopeTable} (ht : s.table? c.name = some t)
    (hP : ∀ (cs : List Command) (s' : Scope) (t' : ScopeTable) (os : List RawOption), t'.name = c.name → splitReason t (c.splitAfter t') = none →
      P (cs, s'.withTable (t'.optioned os (c.splitAfter t')))) :
    Yields P (s.createOf c) := by
  obtain ⟨⟨⟨x0, path, scope, mode⟩, options, written, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  dsimp only [RawTable.mode, RawTable.name] at hm ht hP
  subst hm
  unfold Scope.createOf
  dsimp only
  generalize RawTable.splitAfter _ = split at hP ⊢
  refine yields_bind fun src _ => ?_
  have ht' := (Scope.began_table? s (pathName path) options (pathName path)).trans ht
  generalize s.began (pathName path) options = s1 at *
  refine yields_bind fun temp _ => ?_
  refine yields_bind fun mode hmode => ?_
  cases hmode
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  refine yields_bind fun _ _ => ?_
  refine yields_bind fun written1 _ => ?_
  refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
  split
  · exact yields_bind nofun
  split
  · refine yields_ite (fun _ => nofun) fun _ => ?_
    refine yields_ite (fun _ => nofun) fun _ => ?_
    split
    · refine yields_ite (fun _ => nofun) fun _ => ?_
      refine yields_bind fun y hy => ?_
      refine yields_bind fun _ ha => ?_
      exact yields_ok (hP _ _ _ _ (Scope.inherited_named hy) (Scope.replaces_ok ht' ha))
    · nofun
  · refine yields_bind fun y hy => ?_
    refine yields_bind fun _ ha => ?_
    have hn : y.1.name = pathName path := by
      split at hy
      · exact Scope.inherited_named (refused_else hy)
      · cases hy; rfl
    have hx := Scope.replaces_ok ht' ha
    split
    · exact yields_ok (hP _ _ _ _ hn hx)
    · refine yields_ite (fun _ => nofun) fun _ => ?_
      refine yields_ite (fun _ => yields_ok (hP _ _ _ _ hn hx)) fun _ => ?_
      refine yields_ite (fun _ => nofun) fun _ => ?_
      refine yields_ite (fun _ => nofun) fun _ => ?_
      exact yields_ok (hP _ _ _ _ hn hx)

theorem RawTable.splitAfter_written {c : RawTable} {t : ScopeTable} {new : List Kept × List Kept} (h : c.splitAfter t = some new) :
    (c.copies = false → new = splitOf c) ∧ ((splitOf c).1 ≠ [] → new.1 = (splitOf c).1) ∧ ((splitOf c).2 ≠ [] → new.2 = (splitOf c).2) := by
  unfold RawTable.splitAfter at h
  dsimp only at h
  split at h
  · rename_i g
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Bool.and_eq_true] at g
    refine ⟨fun e => absurd g.1 (by simp [e]), fun e => ?_, fun e => ?_⟩ <;> simp [List.isEmpty_iff, e]
  · cases h; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **CREATE OR REPLACE TABLE is accepted only where the partitioning and the clustering are known and stay the same.**

題名: 在るテーブルを CREATE OR REPLACE TABLE で置き換える文を受け付けるのは、そのテーブルの分割とクラスタ化が分かっていて、新しいものと同じときだけである

新しいテーブルの分割とクラスタ化は、文に書かれたものである。LIKE、COPY、CLONE では、書かれていない方を、元のテーブルから引き継ぐ。

述べていないこと: スクリプトの前から在るテーブルの分割とクラスタ化が、作成の文のとおりであること（外部で確認する前提に挙げる）。

変数:
* `s` — 文の前に見えるもの
* `c` — CREATE TABLE の文。例: `CREATE OR REPLACE TABLE p.d.t (…) PARTITION BY d`
* `r` — 残る文と、その後に見えるもの
* `t` — 文の前に在る、同じ名前のテーブル
* `t'` — 文の後の、同じ名前のテーブル
* `new` — その分割とクラスタ化 -/
theorem replaced_split {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) (hm : c.mode = "CREATE_OR_REPLACE")
    {t : ScopeTable} (ht : s.table? c.name = some t) :
    ∃ t' new, r.2.table? c.name = some t' ∧ t.split = some new ∧ t'.split = some new ∧
      (c.copies = false → new = splitOf c) ∧ ((splitOf c).1 ≠ [] → new.1 = (splitOf c).1) ∧ ((splitOf c).2 ≠ [] → new.2 = (splitOf c).2) := by
  refine createOf_replaced (P := fun r => ∃ t' new, r.2.table? c.name = some t' ∧ t.split = some new ∧ t'.split = some new ∧
      (c.copies = false → new = splitOf c) ∧ ((splitOf c).1 ≠ [] → new.1 = (splitOf c).1) ∧ ((splitOf c).2 ≠ [] → new.2 = (splitOf c).2)) hm ht ?_ r h
  intro cs s' t' os hn hx
  obtain ⟨u, new, h1, h2, h3, h4⟩ := made_split (s := s') (os := os) hn hx
  exact ⟨u, new, h1, h2, h3, RawTable.splitAfter_written h4⟩

/-- **ALTER TABLE leaves the columns alone by which the table is partitioned or clustered.**

題名: 列を変える ALTER TABLE を受け付けたなら、分割かクラスタ化に使われていると分かる列を、消しも、名前を変えも、別の型にもしていない

消すことと名前を変えることは、公式文書が認めない。別の型にすることについて公式文書は述べないので、断る。

述べていないこと: 分割とクラスタ化が分からないテーブルでの、同じこと（外部で確認する前提に挙げる）。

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

end Flowtract.GoogleSql.Tree

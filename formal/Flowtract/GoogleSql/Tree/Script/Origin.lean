import Flowtract.GoogleSql.Tree.Script.Asked

/-!
# Flowtract.GoogleSql.Tree.Script.Origin — where what is known of a partitioning comes from

A script knows how a table is partitioned and clustered from the statement that made it. `item_forms` says so for one statement: the form of every table that is seen after it was
known before it, under the same name, or is what a CREATE TABLE writes or takes over. `Translate.step_forms` takes this to the scripts of a delivered translation, whose first
statement, the one the tool sends, has the clauses of the settings (`Adapter.RawNode.clauses`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 見えているテーブルの、名前と、分かっている分割とクラスタ化の一覧。 -/
def Scope.forms (s : Scope) : List (String × Option SplitForm) := s.tables.map fun t => (t.name, t.form)

/-- 意味: `x` が、CREATE TABLE の文 `c` が作るテーブルの、名前と、分割とクラスタ化であること。文に書かれた方は書かれたもので、書かれていない方は、元のテーブルのものである。`s` は、文の前に見えるもの。 -/
def MakesForm (s : Scope) (c : RawTable) (x : String × Option SplitForm) : Prop :=
  x.1 = c.name ∧ ∃ t0, FromSource s c t0 ∧ x.2 = c.splitAfter t0

variable {α β : Type} {l : List (String × Option SplitForm)} {P : String × Option SplitForm → Prop}

/-- 意味: `x` が読めたなら、その後に見えるテーブルの、名前と、分割とクラスタ化は、どれも `l` にあるか、`P` を満たすこと。 -/
def Forms (l : List (String × Option SplitForm)) (P : String × Option SplitForm → Prop) (x : V (α × Scope)) : Prop := ∀ r, x = .ok r → ∀ y ∈ r.2.forms, y ∈ l ∨ P y

theorem forms_ok {a : α} {s : Scope} (h : s.forms ⊆ l) : Forms l P (.ok (a, s) : V (α × Scope)) := fun _ e _ hy => by cases e; exact .inl (h hy)

theorem forms_refuse {r : ReadRefusal} : Forms l P (refuse r : V (α × Scope)) := nofun

theorem forms_notCovered {a b c : String} : Forms l P (notCovered a b c : V (α × Scope)) := nofun

theorem forms_refused {r : ReadRefusal} {f : β → V (α × Scope)} : Forms l P (refuse r >>= f) := nofun

theorem forms_uncovered {a b c : String} {f : β → V (α × Scope)} : Forms l P (notCovered a b c >>= f) := nofun

theorem forms_bind {x : V β} {f : β → V (α × Scope)} (h : ∀ b, x = .ok b → Forms l P (f b)) : Forms l P (x >>= f) := fun r e =>
  let ⟨b, h1, h2⟩ := bind_ok.1 e
  h b h1 r h2

theorem forms_ite {c : Prop} [Decidable c] {x y : V (α × Scope)} (hx : Forms l P x) (hy : Forms l P y) : Forms l P (if c then x else y) := by
  split <;> assumption

/-- Reads through the steps of a `do` block up to the scopes it gives. -/
macro "forms" : tactic => `(tactic| repeat' first
  | with_reducible exact forms_notCovered
  | with_reducible exact forms_refuse
  | with_reducible exact forms_uncovered
  | with_reducible exact forms_refused
  | with_reducible refine forms_ok ?_
  | assumption
  | exact fun _ h => h
  | with_reducible refine forms_ite ?_ ?_
  | with_reducible refine forms_bind fun _ _ => ?_
  | split)

theorem forms_of {a b : Scope} (h : a.tables = b.tables) : a.forms ⊆ b.forms := by unfold Scope.forms; rw [h]; exact fun _ h => h

theorem relies_forms (s : Scope) (x : ScopeTable) (cols : List String) : (s.relies x cols).forms ⊆ s.forms := forms_of (by unfold Scope.relies; split <;> rfl)

theorem unzoned_forms (s : Scope) : s.unzoned.forms = s.forms := by
  unfold Scope.unzoned Scope.forms
  split
  · rfl
  · simp only [List.map_map]; rfl

theorem filtered_forms (s : Scope) (p : ScopeTable → Bool) : (s.tables.filter p).map (fun t => (t.name, t.form)) ⊆ s.forms := List.map_subset _ List.filter_sublist.subset

theorem without_forms (s : Scope) (n : String) : (s.without n).forms ⊆ s.forms := filtered_forms s _

/-- A table that is replaced in the scope by one of the same name and form changes nothing here. -/
theorem withTable_forms {s : Scope} {t : ScopeTable} (h : (t.name, t.form) ∈ s.forms) : (s.withTable t).forms ⊆ s.forms := fun y hy => by
  rcases List.mem_cons.1 hy with rfl | hy
  · exact h
  · exact filtered_forms s _ hy

theorem table?_forms {s : Scope} {n : String} {t : ScopeTable} (h : s.table? n = some t) : (t.name, t.form) ∈ s.forms := List.mem_map_of_mem (List.mem_of_find?_eq_some h)

theorem passOver_forms {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} : Forms s.forms P (s.passOver what name notes kind quiet) := by
  unfold Scope.passOver
  forms

theorem setOptions_forms {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} :
    Forms s.forms P (s.setOptions place view name actions quiet) := by
  unfold Scope.setOptions
  dsimp only
  split
  · exact forms_notCovered
  · refine fun r h => forms_bind (fun _ _ => ?_) r (withReasons_ok.1 h).2
    intro r h y hy
    refine (passOver_forms r h y hy).imp_left fun h => ?_
    exact forms_of (by unfold Scope.fades; split <;> rfl) h

theorem alterOf_forms {s : Scope} {place : Option String} {name : String} {quiet : Bool} {actions : List RawAction} : Forms s.forms P (s.alterOf place name quiet actions) := by
  unfold Scope.alterOf
  split
  · forms
  · rename_i t ht
    dsimp only
    forms
    all_goals exact withTable_forms (s := s) (show (t.name, t.form) ∈ s.forms from table?_forms ht)

theorem setOf_forms {s : Scope} {declared : Bool} {names : List String} {q : Stmt} : Forms s.forms P (s.setOf declared names q) := by
  unfold Scope.setOf
  dsimp only
  forms

theorem functionOf_forms {s : Scope} {f : RawFunction} : Forms s.forms P (s.functionOf f) := by
  unfold Scope.functionOf
  dsimp only
  forms
  all_goals exact forms_ok fun _ h => h

theorem inZone_forms (s : Scope) (z : ZoneSet) : (s.inZone z).forms = s.forms := by
  unfold Scope.inZone
  rw [unzoned_forms]
  simp only [Scope.forms, List.map_map]; rfl

theorem holdZone_forms {s : Scope} {q : Stmt} : Forms s.forms P (s.holdZone q) := by
  unfold Scope.holdZone
  dsimp only
  split
  · split
    · exact forms_notCovered
    · refine forms_ok ?_
      rw [inZone_forms]
      exact fun _ h => h
  · exact forms_refuse

/-- 意味: 文 `r` が、`x` の名前のテーブルを必ず作るものではないこと。 -/
def Spares (r : RawStmt) (x : String × Option SplitForm) : Prop := ∀ c, r = .create c → c.mode ≠ "CREATE_IF_NOT_EXISTS" → x.1 ≠ c.name

theorem createOf_forms {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) :
    ∀ y ∈ r.2.forms, (y ∈ s.forms ∧ (c.mode ≠ "CREATE_IF_NOT_EXISTS" → y.1 ≠ c.name)) ∨ MakesForm s c y :=
  createOf_yields (P := fun r => ∀ y ∈ r.2.forms, (y ∈ s.forms ∧ (c.mode ≠ "CREATE_IF_NOT_EXISTS" → y.1 ≠ c.name)) ∨ MakesForm s c y)
    (fun _ _ s' t' _ _ _ hn _ _ _ h _ _ hf y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inr ⟨hn, t', hf, rfl⟩
      · refine .inl ⟨forms_of h.1 (filtered_forms s' _ hy), fun _ e => ?_⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
        have := (List.mem_filter.1 ht).2
        simp only [ScopeTable.optioned, bne_iff_ne, ne_eq] at this
        exact this (e.trans hn.symm))
    (fun _ _ hk h _ y hy => .inl ⟨forms_of h.1 hy, fun hn => by
      unfold createMode at hk
      split at hk <;> first | exact absurd ‹_› hn | cases hk⟩) r h

theorem commands_forms {s : Scope} {place : Option String} {joined : List (Col × String)} {r : RawStmt} {x : List Command × Scope} (h : r.commands s place joined = .ok x) :
    ∀ y ∈ x.2.forms, (y ∈ s.forms ∧ Spares r y) ∨ ∃ c, r = .create c ∧ MakesForm s c y := by
  by_cases hc : ∃ c, r = .create c
  · obtain ⟨c, rfl⟩ := hc
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · rename_i hi
      exact fun y hy => .inl ⟨(passOver_forms (P := fun _ => False) _ h y hy).resolve_right id, fun _ e hm => by cases e; exact absurd (Scope.idle_mode hi) hm⟩
    split at h
    · rename_i ho
      obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h
      rw [e]
      exact fun y hy => .inl ⟨hy, fun _ e hm => by cases e; exact absurd (Scope.opens_mode ho) hm⟩
    obtain ⟨b, h1, rfl⟩ := map_ok.1 h
    exact fun y hy => (createOf_forms h1 y hy).imp (fun ⟨a, b⟩ => ⟨a, fun _ e hm => by cases e; exact b hm⟩) fun h => ⟨c, rfl, h⟩
  suffices hf : Forms s.forms (fun _ => False) (r.commands s place joined) from
    fun y hy => .inl ⟨(hf x h y hy).resolve_right id, fun c e => absurd ⟨c, e⟩ hc⟩
  unfold RawStmt.commands
  split
  case h_7 => exact absurd ⟨_, rfl⟩ hc
  case h_8 => exact functionOf_forms
  case h_11 => exact forms_notCovered
  case h_12 =>
    dsimp only
    forms
    all_goals exact passOver_forms
  case h_13 =>
    split
    · exact setOptions_forms
    · split
      · exact forms_notCovered
      · split
        · exact forms_notCovered
        · intro r h
          obtain ⟨b, h1, rfl⟩ := map_ok.1 h
          exact alterOf_forms b h1
  case h_14 => exact setOptions_forms
  all_goals
    forms
    all_goals first
      | exact without_forms s _
      | exact relies_forms s _ _
      | (dsimp only; split <;> exact forms_ok (relies_forms s _ _))

/-- **How a table is known to be stored comes from a statement that says so.**

題名: 文を読んだ後に見えるどのテーブルでも、分かっている分割とクラスタ化は、その文が CREATE TABLE で、書いたか、元のテーブルから引き継いだものか、文の前に、同じ名前のテーブルのものとして見えていて、その文がそのテーブルを作り直さないものである

元のテーブルが見えなければ、引き継いだものは、元の名前だけで表し、分割が無いとはしない（`FromSource`）。

述べていないこと: ALTER が列を変えたテーブルの、列と値。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文。例: `CREATE TABLE p.d.t LIKE p.d.s`
* `m` — 解析器の答え
* `r` — 読んだ結果
* `y` — 文の後に見えるテーブルの、名前と、分割とクラスタ化 -/
theorem item_forms {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r) :
    ∀ y ∈ r.2.forms, (y ∈ s.forms ∧ ∀ ddl st joined, it.kind = .statement ddl → it.raw env s m = .ok (st, joined) → Spares st y) ∨
      ∃ ddl c joined, it.kind = .statement ddl ∧ it.raw env s m = .ok (.create c, joined) ∧ MakesForm s c y := by
  obtain ⟨x, h1, he⟩ : ∃ x, it.steps env s m (it.raw env s) = .ok x ∧ r.2.forms = x.2.forms := by
    obtain ⟨_, _, raw, _, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
    exact ⟨(raw, z.2), p.steps, unzoned_forms z.2⟩
  rw [he]
  by_cases hk : ∃ ddl, it.kind = .statement ddl
  · obtain ⟨ddl, hk⟩ := hk
    unfold Script.Item.steps at h1
    simp only [hk] at h1
    obtain ⟨⟨st, joined⟩, e1, h1⟩ := bind_ok.1 h1
    obtain ⟨b, h2, h3⟩ := bind_ok.1 h1
    have hb : x.2 = b.2 := by obtain ⟨_, -, h3⟩ := bind_ok.1 h3; cases h3; rfl
    obtain ⟨cs, h2, -⟩ := told_commands h2
    rw [hb]
    refine fun y hy => (commands_forms h2 y hy).imp (fun ⟨a, b⟩ => ⟨a, fun _ _ _ _ e => ?_⟩) fun ⟨c, e, hc⟩ => ⟨ddl, c, joined, hk, coded_create e ▸ e1, hc⟩
    cases e1.symm.trans e
    exact fun c e => b c (by dsimp only; rw [e]; rfl)
  · suffices hf : Forms s.forms (fun _ => False) (it.steps env s m (it.raw env s)) from
      fun y hy => .inl ⟨(hf x h1 y hy).resolve_right id, fun ddl _ _ e => absurd ⟨ddl, e⟩ hk⟩
    unfold Script.Item.steps
    dsimp only
    split
    · split
      · exact setOf_forms
      · exact forms_refuse
    · refine forms_ok ?_
      split <;> exact fun _ h => h
    · exact forms_ok fun _ h => h
    · refine forms_bind fun _ _ => forms_bind fun _ _ => forms_bind fun s' h => ?_
      obtain ⟨_, _, -, -, -, rfl⟩ := await_ok h
      exact forms_ok fun _ h => h
    · split <;> exact forms_bind fun _ _ => forms_ok fun _ h => h
    · refine forms_ok ?_
      rw [inZone_forms]
      exact fun _ h => h
    · exact forms_bind fun _ _ => forms_bind fun _ _ => holdZone_forms
    · exact absurd ⟨_, ‹_›⟩ hk
    · exact forms_bind fun _ _ => forms_bind fun _ _ => forms_bind fun _ _ => setOf_forms
    · exact forms_bind fun _ _ => forms_bind fun _ _ => forms_bind fun _ _ => setOf_forms
    · exact forms_bind fun _ _ => forms_bind fun _ _ => forms_bind fun _ _ => forms_bind fun _ _ => setOf_forms
    · exact forms_bind fun _ _ => forms_bind fun _ _ => forms_ite forms_refuse (forms_ite setOf_forms forms_notCovered)
    · refine forms_bind fun _ _ => forms_bind fun b hb => ?_
      obtain ⟨_, _, _, -, e⟩ := refilled_from hb
      exact forms_ok fun z hz => by rw [e] at hz; exact hz
    · exact forms_bind fun _ _ => forms_bind fun _ _ => forms_ite (forms_ok fun _ h => h) forms_refuse

theorem passOver_assumed {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} {r : List Command × Scope}
    (h : s.passOver what name notes kind quiet = .ok r) : r.2.assumed = s.assumed := by
  unfold Scope.passOver at h
  repeat' first
    | (cases h; exact rfl)
    | (cases h; done)
    | split at h

/-- **An option that asks for a partitioning is not passed over.**

題名: CREATE TABLE の文が、絞り込みの必須化か、NULL でない分割の期限を書くなら、作るテーブルの分割は、文かスクリプトの中のテーブルから分かっていて、その設定に合うか、元のテーブルに求めることとして、後で確かめるものに加わる

後で確かめるものは、すべてのノードを読んだ後に、分割をもともと持つテーブルと比べる（`Translate.needs_sound`）。

変数:
* `s` — 文の前に見えるもの
* `c` — CREATE TABLE の文と、そこに書かれた設定。例: `CREATE TABLE p.d.t COPY p.d.s OPTIONS (require_partition_filter = TRUE)`
* `r` — 残る文と、その後に見えるもの -/
theorem created_needs {s : Scope} {c : RawTable} {r : List Command × Scope} (h : s.createOf c = .ok r) (hn : s.table? c.name = none ∨ c.mode ≠ "CREATE_IF_NOT_EXISTS") :
    ∃ t, r.2.table? c.name = some t ∧ splitReasons c.1.2.1 t.laid = [] ∧ ∀ source, t.laid.1.1 = [] → t.laid.2 = some source →
      (demandsFilter c.1.2.1 = true → (source, (true, none), [.split false]) ∈ r.2.assumed) ∧ (agesPartitions c.1.2.1 = true → (source, (true, none), [.split true]) ∈ r.2.assumed) := by
  refine createOf_yields (P := fun r => ∃ t, r.2.table? c.name = some t ∧ splitReasons c.1.2.1 t.laid = [] ∧ ∀ source, t.laid.1.1 = [] → t.laid.2 = some source →
      (demandsFilter c.1.2.1 = true → (source, (true, none), [.split false]) ∈ r.2.assumed) ∧ (agesPartitions c.1.2.1 = true → (source, (true, none), [.split true]) ∈ r.2.assumed)) ?_ ?_ r h
  · intro cs s1 s' t' temp mode _ ht _ _ _ _ hr _ _
    refine ⟨t'.optioned c.1.2.1 (c.laidAfter t'), ht ▸ Scope.withTable_table? _ (t'.optioned c.1.2.1 (c.laidAfter t')), hr, fun source h1 h2 => ?_⟩
    change (c.laidAfter t').1.1.1 = [] at h1
    change (c.laidAfter t').1.2 = some source at h2
    generalize (c.laidAfter t').1 = laid at h1 h2 ⊢
    obtain ⟨⟨a, b⟩, o⟩ := laid
    cases h1; cases h2
    exact ⟨fun hd => List.mem_append_right _ (List.mem_append_left _ (by rw [ite_eq_left hd]; exact List.mem_singleton_self _)),
      fun hd => List.mem_append_right _ (List.mem_append_right _ (by rw [ite_eq_left hd]; exact List.mem_singleton_self _))⟩
  · intro _ _ hk _ hs
    rcases hn with hn | hn
    · rw [hn] at hs; cases hs
    · refine absurd ?_ hn
      unfold createMode at hk
      split at hk <;> first | assumption | cases hk

/-- **An expiry that ALTER TABLE sets asks for the partitioning too.**

題名: 分割の期限を設定する ALTER TABLE が読めたなら、対象のテーブルの分割は、日付か時刻によると分かっているか、引き継いだ元のテーブルに求めることとして、後で確かめるものに加えてある

NULL で期限を無くす文も同じである。後で確かめるものは、すべてのノードを読んだ後に、分割をもともと持つテーブルと比べる（`Translate.needs_sound`）。

変数:
* `s` — 文の前に見えるもの
* `place` — 文の場所
* `view` — ビューの文かどうか
* `name` — テーブルの名前
* `actions` — 文が並べる操作。例: `SET OPTIONS (partition_expiration_days = 30)`
* `quiet` — IF EXISTS と書かれているかどうか
* `r` — 残る文と、その後に見えるもの
* `t` — 対象のテーブル -/
theorem optioned_needs {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} {r : List Command × Scope}
    (h : s.setOptions place view name actions quiet = .ok r) (hx : (actions.flatMap (·.only?.getD [])).any expiresPartitions = true) {t : ScopeTable}
    (ht : s.table? name = some t) :
    (t.laid.1.1.isEmpty && t.laid.2.isNone || t.laid.1.1.any (·.isRange)) = false ∧
      ∀ source, t.laid.1.1 = [] → t.laid.2 = some source → (source, (true, none), [.split true]) ∈ r.2.assumed := by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨hr, h⟩ := withReasons_ok.1 h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  constructor
  · have := (List.append_eq_nil_iff.1 hr).2
    rw [ht, hx] at this
    unfold expiryReasons at this
    refine Bool.eq_false_iff.2 fun hc => ?_
    change (if (true && _) = true then _ else _) ++ [] = [] at this
    rw [List.append_nil, Bool.true_and, ite_eq_left hc] at this
    cases this
  · intro source h1 h2
    rw [(passOver_assumed h : r.2.assumed = _)]
    unfold Scope.fades Scope.needing Scope.laidOf
    rw [ht, hx]
    generalize hl : t.laid = laid at h1 h2
    obtain ⟨⟨a, b⟩, o⟩ := laid
    cases h1; cases h2
    simp [hl]

end Flowtract.GoogleSql.Tree

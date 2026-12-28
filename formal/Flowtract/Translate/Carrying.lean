import Flowtract.GoogleSql.Tree.Script.Carried
import Flowtract.Translate.Added
import Flowtract.Translate.Checked
import Flowtract.Translate.Meanwhile

/-!
# Flowtract.Translate.Carrying — the list of a node carries the statements that were read, also where rows can expire

`Carrying` is what the theorems about branches need of the list that is verified. It holds of every script that works on no copy of a table: with checks of keys only (`GoogleSql.Tree.Asserted`), and with the statements for the
rows that an expiration can take away, by the checks `Script.placed` and `operationPlaced` that `step` makes.
-/

namespace Flowtract.Translate

open Adapter (RawNode)
open Flowtract.GoogleSql.Tree (Command Conveys Fading Presented Names Scope ScopeTable Target WearPlan)

/-- **What is known of the tables whose rows can go**, before a run and without its contents.

意味: 期限で行が消えうる読むだけのテーブルの行 `outs`、最初の文の前に在ると分かっている、スクリプト自身のテーブル `there`、行が消えうるテーブル `L` について、次が成り立つこと。
* `every` — `outs` は、依存先 `tables` のうち、期限で行が消えるもののすべてである
* `typed` — `there` のテーブルは、最初の文の前に見え、型が合う
* `one` — 1 つのテーブルには、`outs` の 1 つだけがある
* `calm` — 読んだ文のどれも、`outs` のテーブルを、変える前の行のためや、行うかどうかを決めるためには読まない（`Command.itself`）
* `apart` — 読んだ文のどれも、`outs` のテーブルを、書かず、消さない
* `sole` — `there` のテーブルは、対象のテーブルだけである
* `held` — 行が消えうるテーブルが、最初の文の前に在ると分かっていれば、`there` にある -/
structure Carrier (tables : List Schema.Table) (before : Scope) (start : Names) (cs : List Command) (outs : List Fading) (there : String → Option Target) (L : String → Prop) : Prop where
  every : ∀ f, f ∈ outs ↔ f ∈ expiring tables
  typed : ∀ n u, there n = some u → ∃ x, before.table? n = some x ∧ u.types = x.cols.filterMap (·.2.sql?)
  one : ∀ f ∈ outs, outs.find? (·.table == f.table) = some f
  calm : ∀ f ∈ outs, ∀ c ∈ cs, f.table ∉ c.itself
  apart : ∀ f ∈ outs, ∀ c ∈ cs, f.table ∉ c.touched
  sole : ∀ n, there n ≠ none → n = before.target
  held : ∀ n, L n → start.has.lookup n = some true → there n ≠ none

/-- 意味: 検証の対象にした文の並び `all` が、読んだ文 `cs` のどの実行をも含むこと（`GoogleSql.Tree.Conveys`）。`tables` は依存先のテーブル、`before` は最初の文の前に見えるもの、`start` は、そのとき分かっているとするもの、`names` は、`all` の文のそれぞれの名前。
テーブルの内容についての仮定は、`GoogleSql.Tree.Presented` だけである。期限で行が消えるテーブルの行の形と、最初の文の前に在るスクリプト自身のテーブルが、どの時点にも同じであることと、読んだ文が見つける内容が、期限を過ぎた行を除けば、書いた並びの見つける内容であることをいう。
`P` のテーブルは、行が期限で消えうるもの（`Conveys` の `L`）に入る。 -/
def Carrying (tables : List Schema.Table) (before : Scope) (start : Names) (cs all : List Command) (names : List String) (P : String → Prop) : Prop :=
  ∃ (outs : List Fading) (there : String → Option Target) (L : String → Prop) (is : List Nat), (∀ m, P m → L m) ∧ Carrier tables before start cs outs there L ∧ Conveys start cs all names L (Presented outs there L names all cs is) is

/-- **The tables whose rows can be gone between two statements of a script**, by the settings of the node, the declarations and the statements themselves.

意味: ノード `raw` のスクリプトの読んだ文 `cs` が書くテーブル `m` のうち、期限のあるもの。どのノードでも、設定（`raw.expires`）か文（`fades`）が期限を与える、ノードのテーブル。自分のテーブルの前の内容を持ち越さない操作では、ほかに、文が期限を与えるテーブルと、
期限つきで宣言されたテーブル（`ages`）。ほかのノードでは、ほかに、ツールの補助のテーブルと、前後の文の書くテーブル（`raw.helpers`、`raw.beside`）のうち、期限つきで宣言されたもの。`update` は、ノードが、自分のテーブルの前の内容を持ち越すこと。 -/
def Lapses (ages : List Schema.Table) (raw : RawNode) (fades : List String) (update : Bool) (cs : List Command) (m : String) : Prop :=
  m ∈ cs.flatMap (·.writes) ∧ ((m = raw.name ∧ fadingExpiry fades m raw.expires ≠ .never) ∨ (update = false ∧ raw.kind = .operation ∧ operationAge ages raw fades m ≠ .never) ∨
    ((update = true ∨ raw.kind ≠ .operation) ∧ m ≠ raw.name ∧ m ∈ raw.helpers ++ raw.beside ∧ (declaredExpiry ages m).loses = true))

theorem Carrying.of {tables : List Schema.Table} {before : Scope} {start : Names} {cs all : List Command} {names : List String} {P P' : String → Prop} (h : Carrying tables before start cs all names P)
    (hp : ∀ m, P' m → P m) : Carrying tables before start cs all names P' :=
  let ⟨outs, there, L, is, h1, h2⟩ := h; ⟨outs, there, L, is, fun m hm => h1 m (hp m hm), h2⟩

/-- With checks of keys only. -/
theorem Carrying.asserted {before : Scope} {start : Names} {cs all : List Command} {names : List String} {k : Nat} (h : GoogleSql.Tree.Asserted k cs all) {may : List String} {others : List (String × String)} {target final : String} {s' : Names} {ns}
    (hs : GoogleSql.Tree.Script.steps may others target final 0 start all = .ok (ns, names, s')) : Carrying [] before start cs all names fun _ => False := by
  obtain ⟨is, h1⟩ := h.conveys (GoogleSql.Tree.steps_names hs) hs
  refine ⟨[], fun _ => none, fun _ => False, is, fun _ h => h, ⟨fun f => .rfl, nofun, nofun, nofun, nofun, fun _ h => absurd rfl h, nofun⟩, h1.rises, h1.inside, h1.each, h1.keeps, fun D W S hD hl safe st Ts gs res hg hm hQ => h1.runs D W S hD hl safe hg hm ⟨?_, ?_⟩, h1.alone⟩
  · cases st with
    | nil => rfl
    | cons x st => exact (hQ.2.starts x.1 (by simp)).2.elim
  · refine List.ext_getElem (by rw [hQ.2.length]; simp [GoogleSql.Tree.picksOf, h1.each]) fun i i1 i2 => ?_
    have i3 : i < (GoogleSql.Tree.picksOf names is).length := by simpa using i2
    have i4 : i < cs.length := hQ.2.length ▸ i1
    rw [List.getElem_map]
    funext n r
    rcases hQ.2.away i _ _ _ (List.getElem?_eq_getElem i1) (List.getElem?_eq_getElem i3) (List.getElem?_eq_getElem i4) n with h | h | ⟨f, h, -⟩
    · exact h.2.elim
    · exact propext (h r)
    · cases h

theorem fresh_target {n : String} {cs : List (String × GoogleSql.Tree.Ty)} : Target.types ⟨n, GoogleSql.Tree.fresh 1 (cs.map fun c => GoogleSql.Tree.Build.new 0 c.1 c.2), []⟩ = cs.filterMap (·.2.sql?) := by
  show List.filterMap (fun c : GoogleSql.Tree.Col => c.type.sql?) (GoogleSql.Tree.fresh 1 _) = _
  rw [GoogleSql.Tree.fresh_types, List.filterMap_map]; rfl

theorem seen_first {n : String} {own : ScopeTable} {around : GoogleSql.Tree.Surroundings} : (Scope.start n (some own) around).table? n = some { own with name := n, made := false, drawn := some own.limitTexts } := by
  simp [Scope.table?, Scope.start]

/-- **Every script that works on no copy.** -/
theorem Script.carrying {w : Script} {t : Desk} {s : Scope} {cs : List Command} {ns ms} (hl : w.loose t (w.all s cs) = []) (ha : w.aging t (w.all s cs) = []) (hq : ∀ f ∈ expiring t.tables, ∀ c ∈ cs, f.table ∉ c.touched)
    (h1 : GoogleSql.Tree.Calls w.before.target w.there) (hw : ∀ x, w.there = some x → ∃ y, w.before.table? w.before.target = some y ∧ x.types = y.cols.filterMap (·.2.sql?)) (hf : ∀ c ∈ w.first, ∃ q, c = .assert q)
    (h3 : GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands t s cs) = .ok (ns, ms)) (h5 : w.copiesApart t (w.all s cs) = true) (h6 : w.placed t (w.all s cs) = true) :
    Carrying t.tables w.before w.start cs (w.commands t s cs) ms fun m => (m = w.before.target ∧ w.expires ≠ .never) ∨ m ∈ w.making t (w.all s cs) := by
  have hs := Script.settled h5 h6
  have calls := Script.table_calls (t := t) (al := w.all s cs) h1
  simp only [Script.placed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h6
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, q1⟩, q2⟩, p5⟩, p6⟩, p7⟩, p8⟩ := h6
  have outs : expiringCopies [] t.tables = expiring t.tables := by
    unfold expiringCopies; rw [List.filter_eq_nil_iff.2 (by simp), List.map_nil, List.append_nil]
  have plan : WearPlan w.start (w.names t (w.all s cs)) (w.age t) (expiring t.tables) (w.table t (w.all s cs)) w.first cs (s.lastChecks w.late) (w.commands t s cs) := by
    rw [hl, outs] at p1
    refine
      { is := by rw [Script.commands, hl, outs]; rfl
        checks := fun c hc => (List.mem_append.1 hc).elim (hf c) (lastChecks_assert c)
        fits := p1
        sound := List.all_eq_true.2 p2
        nodup := of_decide_eq_true q2
        calls := calls
        listed := fun n hn => let ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hn; (hs.there n u hu).1
        has := fun n u hu => (hs.there n u hu).2
        gone := fun n hn h he => ?_
        one := fun f hf => hs.one f (expiringCopies_mem hf) (by rw [hl]; rfl)
        aged := fun f hf h2 => ?_
        apart := fun n hn => (hs.apart n hn).2.2
        work := fun f hf => hs.work f (expiringCopies_mem hf) }
    · rcases List.mem_cons.1 hn with rfl | hn
      · have h : w.there = none := by simpa [Script.table] using h
        have he : w.expires ≠ .never := by simpa [Script.age] using he
        simpa [h, he] using p4
      · rcases List.mem_append.1 hn with hn | hn
        · have := (q1 n hn).1.1
          rw [h] at this; cases this
        · exact (p8 n hn).1
    · have h1 : fadingIn t.tables f.table ≠ none := by rw [hs.one f (expiringCopies_mem hf) (by rw [hl]; rfl)]; nofun
      exact Script.age_declared (fun e => h1 (by rw [e]; exact p6)) h1
  obtain ⟨s', hsteps, -⟩ := GoogleSql.Tree.nodes_spec h3
  obtain ⟨is, h7⟩ := plan.conveys (scriptNodes_length h3) hsteps
  have hch : w.changing t (w.all s cs) = [] := by rw [Script.changing, ha]; rfl
  have named : ∀ n ∈ w.names t (w.all s cs), n = w.before.target ∨ n ∈ w.making t (w.all s cs) := fun n hn => by
    rw [Script.names, hch] at hn; exact List.mem_cons.1 hn
  refine ⟨_, _, _, is, fun m hm => hm.elim (fun ⟨e, he⟩ => ⟨by rw [e]; exact List.mem_cons_self, by rw [e, Script.age, ite_eq_left rfl]; exact he⟩) fun hm => ⟨.tail _ (List.mem_append_right _ hm), w.making_age hm⟩,
    { every := fun _ => .rfl, typed := fun n u hu => ?_, one := plan.one
      calm := fun f hf c hc hi => ?_
      apart := hq
      sole := fun n hn => Classical.byContradiction fun e => hn (by unfold Script.table; rw [ite_eq_right e, hch]; rfl)
      held := fun n hn hh h => plan.gone n hn.1 h hn.2 hh }, h7⟩
  rotate_left
  · rcases plan.itself (GoogleSql.Tree.nodes_made h3) hsteps hc hi with h | ⟨e, he, h⟩
    · have h := plan.listed _ h
      have := hs.one f (expiringCopies_mem hf) (by rw [hl]; rfl)
      rcases named _ h with h | h
      · rw [h, p6] at this; cases this
      · obtain ⟨u, hu, e, he⟩ := expiring_table hf
        have h := (Bool.and_eq_true_iff.1 (List.mem_filter.1 h).2).1
        simp only [Script.brings, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
        exact h.1.2 u hu (by simpa [e, Schema.Expiry.loses] using he)
    · exact hq f hf e he (List.mem_append_left _ h)
  unfold Script.table at hu
  split at hu
  · rename_i e; exact e ▸ hw u hu
  · split at hu
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact ⟨y, hy, fresh_target⟩
    · cases hu

/-- **Every operation**: it works on no copy. -/
theorem operation_carrying {ages tables : List Schema.Table} {n : RawNode} {moved : List String} {fading ws : List String} {before s : Scope} {start : Names} {cs : List Command} {others : List (String × String)} {target : String} {ns ms t}
    (h5 : GoogleSql.Tree.Script.tables others start target (operationCommands ages n tables fading (operationAll n (startOf n moved tables) ws s cs)) = .ok (ns, ms, t))
    (h6 : operationPlaced ages n tables fading (start.has.lookup ·) (operationAll n (startOf n moved tables) ws s cs) = true) :
    (∀ f ∈ expiring tables, ∀ c ∈ cs, f.table ∉ c.touched) → Carrying tables before start cs (operationCommands ages n tables fading (operationAll n (startOf n moved tables) ws s cs)) ms fun m => m ∈ cs.flatMap (·.writes) ∧ operationAge ages n fading m ≠ .never := by
  intro hq
  simp only [operationPlaced, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at h6
  obtain ⟨⟨p1, p2⟩, p3⟩ := h6
  have unseen : ∀ (names : List String) (age : String → Schema.Expiry), GoogleSql.Tree.addedFirst names age (fun _ => none) = [] := fun names age => by
    unfold GoogleSql.Tree.addedFirst
    refine List.flatMap_eq_nil_iff.2 fun n _ => ?_
    unfold GoogleSql.Tree.goes
    cases age n <;> rfl
  have plan : WearPlan start (operationNames ages n fading (operationAll n (startOf n moved tables) ws s cs)) (operationAge ages n fading) (expiring tables) (fun _ => none) ((startOf n moved tables).first (operationReads n cs) none) cs (s.lastChecks (n.lateOn ws))
      (operationCommands ages n tables fading (operationAll n (startOf n moved tables) ws s cs)) :=
    { is := by
        rw [GoogleSql.Tree.plannedOf, GoogleSql.Tree.onCopies_none]
        show _ = List.map _ (GoogleSql.Tree.addedFirst _ _ fun _ => none) ++ _
        rw [unseen, List.map_nil, List.nil_append, operationCommands, operationFrames]
        exact congrArg _ (GoogleSql.Tree.planOf_has rfl rfl)
      checks := fun c hc => (List.mem_append.1 hc).elim (firstChecks_assert c) (lastChecks_assert c)
      fits := p1
      sound := by rw [unseen]; rfl
      nodup := (GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _)).filter _
      calls := nofun
      listed := fun n h => absurd rfl h
      has := nofun
      gone := fun x hx _ _ => (p2 x hx).1.2
      one := fun f hf => (p3 f hf).2
      aged := fun f _ h => absurd rfl h
      apart := fun x hx => (p2 x hx).1.1
      work := fun f hf => (p3 f hf).1 }
  obtain ⟨hsteps, -⟩ := GoogleSql.Tree.tables_spec h5
  obtain ⟨is, h7⟩ := plan.conveys (GoogleSql.Tree.steps_names hsteps) hsteps
  refine ⟨expiring tables, fun _ => none, _, is, fun m ⟨hm, he⟩ => ⟨List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_append_left _ (by rw [operationAll, List.flatMap_append, List.flatMap_append]; exact List.mem_append_right _ (List.mem_append_left _ hm))), by simpa [Schema.Expiry.loses] using he⟩, he⟩,
    { every := fun _ => .rfl, typed := nofun, one := plan.one
      calm := fun f hf c hc hi => ?_
      apart := hq
      sole := fun _ h => absurd rfl h
      held := fun n hn hh h => plan.gone n hn.1 h hn.2 hh }, h7⟩
  rcases plan.itself (GoogleSql.Tree.tables_made h5) hsteps hc hi with h | ⟨e, he, h⟩
  · exact h rfl
  · exact hq f hf e he (List.mem_append_left _ h)

/-- **Every script of a node that nobody shares a table with and that touches no declared table whose rows expire.** The table of the node may expire, and so may every table that its statements only read.

題名: ほかの者も書くテーブルが無く、期限つきで宣言された依存先を、読むだけの文からなるノードでは、検証の対象にした文の並びが、読んだ文のどの実行をも含む -/
theorem Chosen.carrying {desk : String → Desk} {tables : List Schema.Table} {moved : List String} {n : RawNode} {b : GoogleSql.Core.Branch} {w : Script} (h1 : Chosen desk tables moved n b w)
    (ht : (desk w.path).tables = tables) {ages : List Schema.Table} (hage : (desk w.path).ages = ages) {s : Scope} {cs : List Command} {ns ms}
    (h3 : GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands (desk w.path) s cs) = .ok (ns, ms)) (h5 : w.copiesApart (desk w.path) (w.all s cs) = true)
    (h6 : w.placed (desk w.path) (w.all s cs) = true) (hn : n.shared = []) (hq : ∀ x ∈ tables, x.expires.loses = true → ∀ c ∈ cs, x.table ∉ c.touched) :
    Carrying tables w.before w.start cs (w.commands (desk w.path) s cs) ms fun m => (m = w.before.target ∧ w.expires ≠ .never) ∨
      (m ∈ cs.flatMap (·.writes) ∧ m ≠ w.before.target ∧ m ∈ n.helpers ++ n.beside ∧ (declaredExpiry ages m).loses = true) := by
  have hf : ∀ c ∈ w.first, ∃ q, c = .assert q := by cases h1 <;> exact firstChecks_assert
  have hsh : w.shared = [] := by cases h1 <;> exact hn
  have hw : ∀ x, w.there = some x → ∃ y, w.before.table? w.before.target = some y ∧ x.types = y.cols.filterMap (·.2.sql?) := by
    cases h1 <;> intro x hx <;> cases hx <;> exact ⟨_, seen_first, fresh_target⟩
  have hhe : w.helpers = n.helpers ++ n.beside := by cases h1 <;> rfl
  rw [← ht]
  have none : w.aging (desk w.path) (w.all s cs) = [] := by
    refine List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun x hx h => ?_)
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨h2, -⟩, c, hc, h4⟩ := h
    have quiet : (∃ q, c = .assert q) → False := fun ⟨q, e⟩ => by subst e; cases h4
    rcases List.mem_append.1 hc with hc | hc
    · exact quiet (hf c hc)
    · rcases List.mem_append.1 hc with hc | hc
      · refine hq x (ht ▸ hx) h2 c hc ?_
        simpa [Command.touches, Command.touched] using h4
      · exact quiet (lastChecks_assert c hc)
  refine (Script.carrying (by rw [Script.loose, hsh, List.nil_append, none]; rfl) none (fun f hf c hc => ?_) h1.calls hw hf h3 h5 h6).of fun m hm => hm.imp_right fun ⟨m1, m2, m3, m4⟩ => ?_
  rotate_left
  · obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 m1
    refine List.mem_filter.2 ⟨List.mem_eraseDups.2 (hhe ▸ m3), ?_⟩
    have apart : ((desk w.path).tables.any fun x => x.table == m && x.expires.loses) = false := List.any_eq_false.2 fun x hx h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hq x (ht ▸ hx) h.2 c hc (h.1 ▸ List.mem_append_left _ hm)
    simp only [Script.brings, hhe, hsh, apart, hage, m4, List.contains_iff_mem.2 m3, bne_iff_ne.2 m2, List.contains_nil, Bool.not_false, Bool.and_true, Bool.true_and, List.any_eq_true]
    exact ⟨c, List.mem_append_right _ (List.mem_append_left _ hc), by simp [Command.touches, hm]⟩
  obtain ⟨x, hx, e, hx2⟩ := expiring_table hf
  exact e ▸ hq x (ht ▸ hx) (by simpa [Schema.Expiry.loses] using hx2) c hc

/-- A script to which only checks of keys were added, whatever expires. -/
theorem asserted_script {before : Scope} {start : Names} {helpers : List String} {target final : String} {cs all : List Command} {ns ms}
    (h : GoogleSql.Tree.Script.nodes helpers start target final all = .ok (ns, ms)) (k : Nat) (ha : GoogleSql.Tree.Asserted k cs all) : Carrying [] before start cs all ms fun _ => False :=
  let ⟨_, hs, _⟩ := GoogleSql.Tree.nodes_spec h
  .asserted ha hs

theorem asserted_operation {before : Scope} {start : Names} {others : List (String × String)} {target : String} {cs all : List Command} {ns ms t}
    (h : GoogleSql.Tree.Script.tables others start target all = .ok (ns, ms, t)) (k : Nat) (ha : GoogleSql.Tree.Asserted k cs all) : Carrying [] before start cs all ms fun _ => False :=
  .asserted ha (GoogleSql.Tree.tables_spec h).1

/-- A script that is no operation can lose rows of the table of its node only, and an operation that keeps its table those of that table: the settings and the statements say so. -/
theorem script_lapses {ages : List Schema.Table} {raw : RawNode} {fades : List String} {update : Bool} {cs : List Command} {w : Script} (hb : w.before.target = raw.name) (he : w.expires = fadingExpiry fades raw.name raw.expires)
    (hk : update = false → raw.kind ≠ .operation) (m : String) (h : Lapses ages raw fades update cs m) : (m = w.before.target ∧ w.expires ≠ .never) ∨
      (m ∈ cs.flatMap (·.writes) ∧ m ≠ w.before.target ∧ m ∈ raw.helpers ++ raw.beside ∧ (declaredExpiry ages m).loses = true) := by
  rcases h.2 with ⟨rfl, h1⟩ | ⟨h1, h2, -⟩ | ⟨-, h1, h2, h3⟩
  · exact .inl ⟨hb.symm, he ▸ h1⟩
  · exact absurd h2 (hk h1)
  · exact .inr ⟨h.1, hb ▸ h1, h2, h3⟩

theorem operation_lapses {ages : List Schema.Table} {raw : RawNode} {fades : List String} {update : Bool} {cs : List Command} (hu : update = false) (hk : raw.kind = .operation) (m : String) (h : Lapses ages raw fades update cs m) :
    m ∈ cs.flatMap (·.writes) ∧ operationAge ages raw fades m ≠ .never := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨rfl, h1⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩
  · unfold operationAge
    unfold fadingExpiry at h1
    split
    · exact nofun
    · rename_i h2
      rw [ite_eq_right h2] at h1
      split
      · rename_i h3; simpa [Schema.Expiry.loses] using h3
      · rw [ite_eq_left rfl]; exact h1
  · exact h1
  · exact absurd hk (h1.resolve_left (by rw [hu]; nofun))

end Flowtract.Translate

import Flowtract.Whole.Means

/-!
# Flowtract.Whole.OneRun — a run of one node that makes its table, in the words of the verification

`one_remade` (`Whole/OneTable.lean`) says what the record of a run of one node is; `sqlRun_one` (`Whole/OneSql.lean`) says what the goals of a verification speak about. `one_run` joins them, by what is trusted about the surroundings (`Lawful`) and nothing else:
a run of the node is one of the results the goals speak about, or the run stopped at one of their errors, or they permit nothing.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Err Table RunWorld)
open GoogleSql.Tree (Stmt Meaning Tables Put Decls)
open Translate (ContractDecl FullTables FullRow Delivered StepInput contractsOf)
open Verify (Case SqlRun)

variable {U : Type}

private theorem given_contracts (D : Decls) (C) : ∀ args, GoogleSql.Tree.meaning.Given { D with contracts := C } args = GoogleSql.Tree.meaning.Given D args
  | [] => rfl
  | .scalar v :: as => by simp only [GoogleSql.Tree.meaning.Given, given_contracts D C as]
  | .model n i :: as => by simp only [GoogleSql.Tree.meaning.Given, given_contracts D C as]; rfl
  | .relation rows :: as => by simp only [GoogleSql.Tree.meaning.Given, given_contracts D C as]

/-- What a function means depends on the lists of external functions and models alone: neither on the declared tables nor on the list of contracts that the conversion uses. -/
theorem meaning_contracts (D : Decls) (C) (w : GoogleSql.Core.World) (n : String) : GoogleSql.Tree.meaning { D with contracts := C } w n = GoogleSql.Tree.meaning D w n := by
  unfold GoogleSql.Tree.meaning
  rw [show GoogleSql.Tree.meaning.Given { D with contracts := C } = GoogleSql.Tree.meaning.Given D from funext (given_contracts D C)]
  rfl

theorem functions_case (d : Delivered) (cs : List ContractDecl) (c : Case) (w : GoogleSql.Core.World) (n : String) :
    GoogleSql.Tree.meaning (d.caseDecls cs c) w n = GoogleSql.Tree.meaning (Translate.treeDecls [] cs) w n := by
  unfold Delivered.caseDecls
  rw [meaning_contracts]
  exact Translate.meaning_tables (Translate.treeDecls [] cs) _ w n

theorem Alike.refl (M : Meaning) : Alike M M := ⟨(Meaning.Wider.moment M 0).1.trans (Meaning.Wider.moment M 0).2, (Meaning.Wider.moment M 0).1.trans (Meaning.Wider.moment M 0).2⟩
theorem Alike.trans {M M' M'' : Meaning} (h : Alike M M') (h' : Alike M' M'') : Alike M M'' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
theorem Alike.symm {M M' : Meaning} (h : Alike M M') : Alike M' M := ⟨h.2, h.1⟩

/-- A meaning that permits the same as one without variables has no variables. -/
theorem NoReads.of_wider {M M' : Meaning} (h : NoReads M) (hw : M'.Wider M) : NoReads M' where
  scalar f ps t vs r hv hr := h.scalar f ps t vs r hv (hw.scalar _ _ _ _ _ hr)
  form f ps rs r hv hr := h.form f ps rs r hv (hw.form ▸ hr)
  apart f hv hr := h.apart f hv (hw.apart ▸ hr)
  inside f is hr := h.inside f is (hw.inside _ _ hr)

variable {S : Setup U} {cs : List ContractDecl} {n : Node} {q : Stmt}

theorem Lawful.view_iff {look : Look} {s : Site} {x : Nature U} (hl : Lawful cs look [n] s x) : s.start.isView n.name ↔ look.object n.name = .view := by
  have h := hl.looked n.name
  have hp := (hl.placed (.table n.name)).2 ⟨n, List.mem_singleton.2 rfl, rfl⟩
  unfold Store.isView
  cases e : s.start (.table n.name) with
  | none => exact absurd e hp
  | some t => cases t with
    | none => rw [e] at h; dsimp only at h; rw [h]; simp
    | some t => cases t with
      | rows => rw [e] at h; dsimp only at h; rw [h.1]; simp
      | view | other => rw [e] at h; dsimp only at h; rw [h]; simp
      | function | procedure => exact (hl.kinded _ _ e).elim

theorem Lawful.not_other {look : Look} {s : Site} {x : Nature U} (hl : Lawful cs look [n] s x) (h : look.object n.name ≠ .other) : s.start (.table n.name) ≠ some (some .other) := fun e => by
  have := hl.looked n.name
  rw [e] at this; exact h this

theorem lasting_work {T : String} (h : lasting T = true) : T ≠ GoogleSql.Core.workName := by
  rintro rfl; revert h; decide +kernel

/-- 意味: 2 つの問い合わせが、同じ名前と型の列を出し、どの意味とどのテーブルの上でも、同じ結果を許すこと。挙げるテーブルも、書き方から分かること（`GoogleSql.Tree.WrittenForm`）も同じであること。解析器の付ける番号などは、違ってよい。 -/
structure Same (q q' : Stmt) : Prop where
  columns : q.output.map (fun c => (c.1, c.2.type)) = q'.output.map fun c => (c.1, c.2.type)
  rows : ∀ (M : Meaning) (x : Tables) r, Stmt.Ev M x q r ↔ Stmt.Ev M x q' r
  mentions : ∀ m, m ∈ q.scan.mentions ↔ m ∈ q'.scan.mentions
  form : ∀ E, (q.scan.form E []).folds = (q'.scan.form E []).folds ∧ (q.scan.form E []).again = (q'.scan.form E []).again

theorem Same.refl (q : Stmt) : Same q q := ⟨rfl, fun _ _ _ => .rfl, fun _ => .rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem Same.types {q q' : Stmt} (h : Same q q') : q.types = q'.types := by
  have := congrArg (List.filterMap fun c => c.2.sql?) h.columns
  rw [List.filterMap_map, List.filterMap_map] at this
  exact this

theorem Same.put {q q' : Stmt} (h : Same q q') {M : Meaning} {x : GoogleSql.Tree.Tables} {r} : GoogleSql.Tree.Put q.types (Stmt.Ev M x q) r ↔ GoogleSql.Tree.Put q'.types (Stmt.Ev M x q') r := by
  rw [h.types]
  exact ⟨GoogleSql.Tree.Put.mono fun r h' => (h.rows M x r).1 h', GoogleSql.Tree.Put.mono fun r h' => (h.rows M x r).2 h'⟩

/-- A node that makes its table anew in one statement makes no view. -/
theorem not_viewed {q' : Stmt} (hnodes : S.nodes = [n]) (hs : n.Anew S.look q') : ¬ S.Viewed := by
  rintro ⟨m, hm, q, js, as, h1, h2, h3⟩
  rw [hnodes] at hm
  cases List.mem_singleton.1 hm
  obtain ⟨as', h4, h5⟩ := hs.only js h1
  cases h2.symm.trans h4
  have : Act.view S.target q ∈ as.filter Act.more := List.mem_filter.2 ⟨h3, rfl⟩
  rw [h5] at this
  cases List.mem_singleton.1 this

/-- The only moment of a run of one node with one statement is the one of that statement, and every name of the model has it. -/
theorem one_moment {q' : Stmt} {look : Look} {s : Site} (hnodes : S.nodes = [n]) (hr : IsRun s look [n] S.record) (hs : n.Anew S.look q')
    {places} (ht : S.Timed places) {co : Course} {i : Nat} (h1 : S.record n.name = some co) (h2 : ∀ x u, co.stood x u ↔ x = maker (decide (S.look.object n.name = .view)) ∧ u = i) :
    (∀ k u, S.Stands k u ↔ k = some n.name ∧ u = co.clock i) ∧ ∀ k, S.speak k = (some n.name, co.clock i) := by
  have h : ∀ k u, S.Stands k u ↔ k = some n.name ∧ u = co.clock i := by
    intro k u
    cases k with
    | none => exact ⟨fun h => (not_viewed hnodes hs h.1).elim, fun h => nomatch h.1⟩
    | some k =>
      constructor
      · rintro ⟨c, x, j, h3, -, h4, rfl⟩
        obtain ⟨m, hm, e⟩ := hr.named k c h3
        cases List.mem_singleton.1 hm
        subst e
        rw [h1] at h3; cases h3
        exact ⟨rfl, by rw [((h2 _ _).1 h4).2]⟩
      · rintro ⟨e, rfl⟩
        cases e
        exact ⟨co, _, i, h1, trivial, (h2 _ _).2 ⟨rfl, rfl⟩, rfl⟩
  refine ⟨h, fun k => ?_⟩
  rcases ht.stands k with h3 | h3
  · obtain ⟨e1, e2⟩ := (h _ _).1 h3; exact Prod.ext e1 e2
  · exact absurd ((h _ _).2 ⟨rfl, rfl⟩) (h3 _ _)

theorem world_const {k : String} {u : Nat} (h : ∀ m, S.speak m = (some k, u)) : S.world = ⟨fun _ => S.nature.time u, S.nature.fns, S.nature.ext k u, fun _ => S.nature.own k u⟩ := by
  unfold Setup.world Setup.answers
  simp only [h, Option.elim_some]

/-- 題名: 自分のテーブルを 1 つの問い合わせから作り直すノードだけの、どの実行も、検証が語る SQL の結果のどれかになるか、そのエラーで止まるか、SQL の意味がどの結果も許さない

**A run of one node is a run the goals speak about.** Nothing is supposed of the outcome: that an error does not occur, and that some result is permitted, is what the verification has to show.

変数:
* `S` — 実行と、その周り
* `cs` — プロジェクトの契約
* `n` — ノード
* `q` — 解析器の答えを読んだ問い合わせ
* `q'` — 送った文が表す、テーブルを作り直す問い合わせ
* `d` — 渡された変換
* `sha`、`si` — 変換の段の引数
* `c` — 実行の場合 -/
theorem one_run {sha : ByteArray → String} {si : StepInput} {d : Delivered} (hc : contractsOf sha si = .ok cs) (c : Case) (hnodes : S.nodes = [n])
    (hl : Lawful cs S.look [n] S.site S.nature) (hf : ¬ S.nature.departs .failure) (hr : IsRun S.site S.look [n] S.record) (hn : lasting n.name = true) (hfade : n.fades = false) {places} (hu : S.Timed places)
    {q' : Stmt} (he : Same q q') (hs : n.Anew S.look q')
    (ht : d.trees = [(n.name, .single false q)]) (htarget : d.target = n.name) (hq : q.asRead = false) :
    ∃ co u, S.record n.name = some co ∧ (∀ k v, S.Stands k v ↔ k = some n.name ∧ v = u) ∧ (∀ k, S.speak k = (some n.name, u)) ∧ ((∀ m ∈ q.scan.mentions, m ≠ n.name ∧ (S.nature.full u m).isSome = true) →
      let R := SqlRun sha si d c S.world fun _ => S.nature.full u
      (∃ rows l e, R (.ok rows) ∧ co.fate = .ended e l ∧ l (.table n.name) = some (some (.rows q'.shown rows))) ∨ (co.fate = .stopped ∧ ((∃ e, R (.error e)) ∨ ¬ ∃ x, R x))) := by
  have hg : ∀ j x r, ¬ S.site.gone j x r := fun j x r h => by
    obtain ⟨m, hm, -, h⟩ := hl.fades _ _ _ h
    cases List.mem_singleton.1 hm; rw [hfade] at h; cases h
  obtain ⟨co, i, h1, -, -, hmark, m, st, hv, hfun, hst, h⟩ := one_remade hg hr hn hs hl.view_iff (hl.not_other (hl.plain hf n (List.mem_singleton.2 rfl)))
  obtain ⟨hstands, hspeak⟩ := one_moment hnodes hr hs hu h1 hmark
  refine ⟨co, co.clock i, h1, hstands, hspeak, fun hin => ?_⟩
  have hworld := world_const hspeak
  -- the job sees no function of its own
  have hfuns : m.funs = [] := by
    cases e : m.funs with
    | nil => rfl
    | cons x xs =>
      have h2 : m.funs.lookup x.1 = some x.2 := by rw [e]; obtain ⟨a, b⟩ := x; simp
      have h3 := (hl.placed (.function x.1)).1 (by rw [(hfun _ _).1 h2]; exact nofun)
      obtain ⟨_, -, h3⟩ := h3; cases h3
  unfold Remade Making at h
  dsimp only at h
  generalize hM : ({ (S.site.world n.name).meaning (co.clock i) (co.clock i) none with moment := i } : Meaning) = M at h
  have hw : Alike M (GoogleSql.Tree.meaning (d.caseDecls cs c) (S.world.at n.name) n.name) := by
    rw [functions_case]
    have h2 := hl.means n.name (co.clock i) (co.clock i)
    have h3 := Meaning.Wider.moment ((S.site.world n.name).meaning (co.clock i) (co.clock i) none) i
    rw [hM] at h3
    refine Alike.trans ⟨h3.2, h3.1⟩ (h2.trans ?_)
    rw [hworld]
    exact Alike.refl _
  have hno : NoReads M := NoReads.of_wider (meaning_noReads (D := d.caseDecls cs c) (cs := cs) rfl _ _) hw.1
  have hjob : Alike (m.meaning M) (GoogleSql.Tree.meaning (d.caseDecls cs c) (S.world.at n.name) n.name) := Alike.trans (Alike.symm (bare_wider hno hv hfuns)) hw
  have away : ∀ x, x ≠ n.name → st (.table x) = none := fun x hx => by
    rw [hst _ fun e => hx (Key.table.inj e)]
    refine Classical.byContradiction fun h2 => ?_
    obtain ⟨k, hk, h3⟩ := (hl.placed _).1 h2
    exact hx (by rw [Key.table.inj h3, List.mem_singleton.1 hk])
  have sees : ∀ x, x ≠ n.name → ∀ r, Sees (S.site.outer (co.clock i)) st [] M x r ↔ S.site.outer (co.clock i) x r := fun x hx r => by
    constructor
    · rintro ⟨k, h2⟩
      cases k with
      | zero => exact h2.elim
      | succ k => unfold seen at h2; rw [away x hx] at h2; exact h2
    · intro h2; exact ⟨1, by unfold seen; rw [away x hx]; exact h2⟩
  have hT : ∀ x ∈ GoogleSql.Core.workName :: q.scan.mentions, ∀ r, Sees (S.site.outer (co.clock i)) st [] M x r ↔ (S.nature.full (co.clock i)).stored x r := by
    intro x hx r
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [sees _ (Ne.symm (lasting_work hn))]
      refine ⟨fun h2 => (hl.work _ _ h2).elim, ?_⟩
      rintro ⟨t, h2, -⟩
      obtain ⟨rows, h3, -⟩ := Option.map_eq_some_iff.1 h2
      exact (hl.work _ _ ((hl.content _ _ _ h3 _).2 rfl)).elim
    · obtain ⟨h2, h3⟩ := hin x hx
      obtain ⟨rows, h3⟩ := Option.isSome_iff_exists.1 h3
      rw [sees x h2, hl.content _ _ _ h3]
      simp only [FullTables.stored, Tables.stored, h3, Option.map_some, Option.some.injEq, exists_eq_left']
  have key : ∀ {r}, SqlRun sha si d c S.world (fun _ => S.nature.full (co.clock i)) r ↔ Put q.types (Stmt.Ev (m.meaning M) (Sees (S.site.outer (co.clock i)) st [] M) q) r :=
    sqlRun_one ht htarget hq hc hjob hT
  simp only [key, he.put]
  exact h

end Flowtract.Whole

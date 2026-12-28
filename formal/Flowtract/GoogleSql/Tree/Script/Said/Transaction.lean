import Flowtract.GoogleSql.Tree.Script.ReferenceSaid

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Transaction — transactions, from what was read

* `committed_matched` — BEGIN TRANSACTION, statements and COMMIT: nothing is read for the two, and nothing is asked but that no transaction is open.
* `rolled_matched` — with ROLLBACK, where rows may go by expiration at any time and only the tables that are put back are written inside (`Code.Writes`): the first statements copy the rows of every table that is changed, the last ones write them back (`Restored`; `restoredB` computes it).
* `undone_matched` — the same for surroundings in which no row expires, whatever is written inside.
* `read_changes` — which tables the statements between change, from the statements that were read.
* `inside_matched` — a statement on tables where a transaction may be open.

**What is asked beyond the reading**, by name: the rows that a table that is put back got from the script before BEGIN fit the columns it has at BEGIN (`hw`, a condition on `Γ.holds`, which belongs to the place: a script may
make the table again, or add a column, before BEGIN); a table that the script may not have written before BEGIN has rows from before the script that fit too and one certain content, or reading it fails (`Stood`; the premise falls away where `Γ.holds` says that it was written). The second is the outside premise on the columns of a table.

The names of the copies (`Saved.nameAt`) have to be among the names `P` that no written table has. `isScriptVar` does not hold of them.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Γ : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop}

/-! ## COMMIT -/

/-- 題名: 開いているトランザクションが無ければ、`COMMIT` で終わるトランザクションは、中の文を順に読んだものに対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書く名前
* `Γ` — 前に見えるもの
* `Γ'` — 中の文の後に見えるもの
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `p` — 中の文
* `f` — その、読んだもの -/
theorem committed_matched {β : Type} {R : Parts β} {Can : β → Nat → Meaning → Prop} {Γ' : Scene} {p : Code} {f : Flow β} (hs : Γ.saved = none)
    (h : ∀ v, Matched W S P rd wr Can R { Γ with saved := some v } p f { Γ' with saved := some v }) : Matched W S P rd wr Can R Γ (.seq .start (.seq p .commit)) f { Γ' with saved := none } :=
  .committed hs h

/-! ## A statement inside -/

/-- In a transaction the current time is that of BEGIN, so the meaning of a place is one for two times: `j`, when the transaction began, and `k`, when the statement begins.

題名: テーブルについての文 1 つは、トランザクションの中でも、永続するテーブルを作るか消す文でなければ、そのまま読んだ文に対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `rd` — 読む名前
* `wr` — 書く名前
* `Γ` — 見えるもの。開いているトランザクションも含む
* `Can` — 場所ごとの、選べる意味
* `a` — 場所と、読んだもの
* `c` — 文 -/
theorem inside_matched {a : List Nat × Reading α} {c : Command} (hc : a.2.stmt = .other c) (hv : VarTypes.Sees a.2.vars Γ) (hb : Γ.saved = none ∨ c.barred = some false) (hP : ∀ n ∈ c.writes ++ c.dropped, P n = false)
    (hu : a.2.Uses rd wr) (on : a.2.on = true) (hC : ∀ j k, (Γ.saved = none → j = k) → Can a j (W.meaning j k Γ.zone)) (hh : c.Leaves Γ.holds.written) :
    Matched W S P rd wr Can (places α) Γ (.tables [c]) (.stmt a .done) Γ := by
  have u := (hu on).2.1 c hc
  refine .tables (as := [a]) (cs' := [c]) (I := fun _ _ _ => True) (fun d hd => ?_) (fun d hd => ?_) (hb.imp id fun h d hd => ?_) (timely_all (W := W.frozen S) fun j k h b hb => ?_) (.refl _) (fun _ _ _ _ => trivial) ⟨⟨hv, hc, hP⟩, trivial⟩
  · cases List.mem_singleton.1 hd; exact u
  · cases List.mem_singleton.1 hd; exact ⟨u.2, hh⟩
  · cases List.mem_singleton.1 hd; exact h
  · cases List.mem_singleton.1 hb; exact hC j k h

/-! ## ROLLBACK -/

/-- 意味: 読んだスクリプト `r` の、普通に終わりうる道のどの文も、書くか消すテーブルが `Q` に当たること。必ず失敗する枝の文は問わない。 -/
def Changes (Q : String → Prop) : Flow (Reading α) → Prop
  | .done | .raise .. => True
  | .stmt x r => (∀ n ∈ x.stmt.touches, Q n) ∧ Changes Q r
  | .ifs _ _ _ yes no r => (yes.fails = true ∨ Changes Q yes) ∧ (no.fails = true ∨ Changes Q no) ∧ Changes Q r
  | .guarded b _ h r => Changes Q b ∧ h.fails = true ∧ Changes Q r

theorem changes_skirts {Q : String → Prop} {n : String} (hn : ¬ Q n) : ∀ (f : Flow (List Nat × Reading α)), Changes Q (f.map (·.2)) → Skirts (places α) n f
  | .done, _ | .raise .., _ => trivial
  | .stmt a r, h => by
    refine ⟨?_, changes_skirts hn r h.2⟩
    have h1 : n ∉ a.2.stmt.touches := fun hc => hn (h.1 n hc)
    show Original.Spares n a.2.stmt
    cases e : a.2.stmt <;> rw [e] at h1 <;> exact h1
  | .ifs _ _ _ yes no r, h =>
    ⟨h.1.imp (fun h => by rwa [map_fails] at h) (changes_skirts hn yes), h.2.1.imp (fun h => by rwa [map_fails] at h) (changes_skirts hn no), changes_skirts hn r h.2.2⟩
  | .guarded b _ g r, h => ⟨changes_skirts hn b h.1, .inl (by have := h.2.1; rwa [map_fails] at this), changes_skirts hn r h.2.2⟩

/-- **What was read of a transaction that ends with ROLLBACK.**

意味: `xs` が、`ss` のテーブルの行を控える文を、`ys` が、控えた行を戻す文を読んだもので、中の文 `r` が、`ss` のテーブルと、中で宣言した変数だけを変えること。控えの名前は、書かれたどのテーブルのものでもない `P` の名前で、
前に見える変数 `vars` のものでもない。 -/
structure Restored (P : String → Bool) (vars : Scope) (ss : List Tree.Saved) (xs : List (Reading α)) (r : Flow (Reading α)) (ys : List (Reading α)) : Prop where
  fine : Tree.Saved.Fine ss
  saves : Each (fun x s => x.stmt = .other s.save) xs ss
  backs : Each (fun x s => x.stmt = .other s.back) ys ss
  own : ∀ s ∈ ss, P s.kept = true ∧ s.kept ∉ vars.map (·.1) ∧ P s.target.name = false ∧ s.target.name ∉ vars.map (·.1)
  inside : Changes (fun n => n ∈ ss.map (·.target.name) ∨ (P n = true ∧ n ∉ vars.map (·.1) ∧ n ∉ ss.map (·.kept))) r

theorem each_of_map {β γ δ : Type} {Q : γ → δ → Prop} {g : β → γ} : ∀ {l : List β} {l' : List δ}, Each Q (l.map g) l' → Each (fun a x => Q (g a) x) l l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, each_of_map h.2⟩

/-- 題名: 変えるテーブルの行を控え、中の文を行い、控えた行を戻すと読んだものは、`ROLLBACK` で終わるトランザクションに対応する

トランザクションの中でも、始まりに期限の過ぎていた行は消えうる。消えた行は `ROLLBACK` で戻らず、元に戻すテーブルのほかに `p` が何かを書けば、それは戻される。だから `hq` は、`p` が元に戻すテーブルだけを書くことである（`Code.Plain.writes`）。仮定 `hw` は、`BEGIN` までにスクリプトがそのテーブルに書いた行が、`BEGIN` でのテーブルの列に合うことで（`Γ.holds`）、`hb` は、`BEGIN` までに書いていないかもしれないテーブルの、スクリプトの前の内容についての、同じことである。

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前。変数と控えのもの
* `rd` — 読む名前
* `wr` — 書く名前
* `Γ` — 前に見えるもの
* `V`、`J` — 中の文の後に見える変数と、そこまでに書いたテーブルの内容の条件
* `Can` — 場所ごとの、選べる意味
* `ss` — 元に戻すテーブル
* `as`、`f`、`bs` — 行を控える文と、中の文と、行を戻す文の場所
* `p` — 中の文 -/
theorem rolled_matched (hC : ∀ a k, ∃ M, Can a k M) (hS : W.Still rd wr S) (hv : ∀ M n r, P n = true → ¬ S M n r) {V : Scope} {ss : List Tree.Saved} {as bs : List (List Nat × Reading α)} {p : Code} {f : Flow (List Nat × Reading α)} (h : Restored P Γ.vars ss (as.map (·.2)) (f.map (·.2)) (bs.map (·.2)))
    (hs : Γ.saved = none) (hc : Γ.callers = []) {J : AtPlace} (hw : ∀ s ∈ ss, ∀ K, Γ.holds s.target.name (some (some K)) → s.target.Fits K) (hb : ∀ s ∈ ss, Γ.holds s.target.name none → Stood W S s.target)
    {X : String → Prop} (hX : ∀ n, X n → n ∈ ss.map (·.target.name) ∨ W.Lasting) (hq : p.Writes W Γ.procs X) (hp : ∀ v, Matched W S P rd wr Can (places α) { Γ with saved := some v } p f { Γ with vars := V, saved := some v, holds := J }) :
    Matched W S P rd wr Can (places α) Γ (.seq .start (.seq p .rollback)) (Flow.append (as.foldr .stmt .done) (Flow.append f (bs.foldr .stmt .done))) { Γ with vars := V } := by
  have kept : ∀ s ∈ ss, s.kept ∉ ss.map (·.target.name) := fun s hs hk => by
    obtain ⟨u, hu, e⟩ := List.mem_map.1 hk
    exact h.fine.apart s hs u hu e.symm
  have key : Undoes W S P (places α) Γ ss as bs f :=
    { fine := h.fine, saves := each_of_map h.saves, backs := each_of_map h.backs
      held := fun s hs => ⟨(h.own s hs).1, (h.own s hs).2.1, (h.own s hs).2.2.1⟩
      written := hw, before := hb
      still := fun n h1 h2 => changes_skirts (fun hq => hq.elim h1 fun hq => by rw [h2] at hq; cases hq.1) f h.inside
      kept := fun s hs => changes_skirts (fun hq => hq.elim (kept s hs) fun hq => hq.2.2 (List.mem_map_of_mem hs)) f h.inside
      vars := fun x hx => changes_skirts (fun hq => hq.elim (fun hq => by
        obtain ⟨s, hs, e⟩ := List.mem_map.1 hq
        exact (h.own s hs).2.2.2 (e ▸ List.mem_map_of_mem hx)) fun hq => hq.2.1 (List.mem_map_of_mem hx)) f h.inside }
  have := Matched.undone (rd := rd) (Can := Can) (Γ' := { Γ with vars := V, holds := J }) hs key hc hc rfl rfl hX hq fun v => straight_sim (W := W) hC hS hv (hp v)
  rwa [← hs] at this

/-- 補助定理: `rolled_matched` のうち、どの行も期限で消えない周りのもの。 -/
theorem undone_matched (hC : ∀ a k, ∃ M, Can a k M) (hS : W.Still rd wr S) (hv : ∀ M n r, P n = true → ¬ S M n r) {V : Scope} {ss : List Tree.Saved} {as bs : List (List Nat × Reading α)} {p : Code} {f : Flow (List Nat × Reading α)} (h : Restored P Γ.vars ss (as.map (·.2)) (f.map (·.2)) (bs.map (·.2)))
    (hs : Γ.saved = none) (hc : Γ.callers = []) {J : AtPlace} (hw : ∀ s ∈ ss, ∀ K, Γ.holds s.target.name (some (some K)) → s.target.Fits K) (hb : ∀ s ∈ ss, Γ.holds s.target.name none → Stood W S s.target)
    (hq : p.Calm W Γ.procs) (hp : ∀ v, Matched W.still S P rd wr Can (places α) { Γ with saved := some v } p f { Γ with vars := V, saved := some v, holds := J }) :
    Matched W S P rd wr Can (places α) Γ (.seq .start (.seq p .rollback)) (Flow.append (as.foldr .stmt .done) (Flow.append f (bs.foldr .stmt .done))) { Γ with vars := V } := by
  obtain ⟨hL, hq⟩ := hq
  have e : W.still = W := by
    have : (fun _ _ _ => False) = W.gone := funext fun k => funext fun n => funext fun r => propext ⟨False.elim, hL k n r⟩
    unfold World.still; rw [this]
  exact rolled_matched hC hS hv h hs hc hw hb (fun _ _ => .inr hL) hq fun v => e ▸ hp v

/-! ## From the statements that were read -/

theorem touches_free (o : Original) : o.free.touches = o.touches := by
  cases o <;> first | rfl | (rename_i c; cases c <;> rfl)

theorem touches_bare (u : Bool) (e : ReadStmt) : (e.bare u).touches = e.stmt.touches := by
  cases u
  · rfl
  · exact touches_free _

theorem changes_stmts {Q : String → Prop} {r : Flow (Reading α)} (hr : Changes Q r) : ∀ {xs : List (Reading α)}, (∀ x ∈ xs, ∀ n ∈ x.stmt.touches, Q n) → Changes Q (xs.foldr .stmt r)
  | [], _ => hr
  | x :: _, h => ⟨h x List.mem_cons_self, changes_stmts hr fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem partsRead_touches {Q : String → Prop} {u : Bool} {a : α} : ∀ {es : List (Meaning × ReadStmt)}, (∀ e ∈ es, ∀ n ∈ e.2.stmt.touches, Q n) → ∀ x ∈ partsRead u a es, ∀ n ∈ x.stmt.touches, Q n
  | [], _, x, hx => by cases hx
  | [e], h, x, hx => by
    cases List.mem_singleton.1 hx
    intro n hn
    exact h e List.mem_cons_self n (by rw [← touches_bare u]; exact hn)
  | e :: f :: es, h, x, hx => by
    have one : ∀ {g : Meaning × ReadStmt}, g ∈ e :: f :: es → ∀ n ∈ (g.2.told g.1 a (g.2.bare u)).stmt.touches, Q n := fun hg n hn => h _ hg n (by rw [← touches_bare u]; exact hn)
    unfold partsRead at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact one (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact partsRead_touches (fun g hg => h g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))) x hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact one List.mem_cons_self
      · exact partsRead_touches (fun g hg => h g (List.mem_cons_of_mem _ hg)) x hx

/-- 題名: ある部分のために読んだどの文も、書くか消すテーブルが `Q` に当たるなら、読んだスクリプトの、普通に終わりうる道の文も、`Q` に当たるテーブルだけを変える

変数:
* `Q` — テーブルの名前の条件
* `M` — 読まない部分に置く、関数の意味
* `u` — 分岐の中であること
* `p` — 書かれた文の並び
* `gs` — 並びの要素ごとに読んだ文
* `r` — その、読んだもの -/
theorem read_changes {Q : String → Prop} {M : Meaning} {u : Bool} {p : Flow α} {gs : List (List (Meaning × ReadStmt))} {r : Flow (Reading α)} (h : p.Reads M u gs r)
    (hq : ∀ es ∈ gs, ∀ e ∈ es, ∀ n ∈ e.2.stmt.touches, Q n) : Changes Q r := by
  induction h with
  | done | raise => trivial
  | stmt _ ih => exact changes_stmts (ih fun es he => hq es (List.mem_cons_of_mem _ he)) (partsRead_touches (hq _ List.mem_cons_self))
  | ifs _ _ _ _ _ i1 i2 i3 => exact ⟨.inr (i1 fun es he => hq es (by simp [he])), .inr (i2 fun es he => hq es (by simp [he])), i3 fun es he => hq es (by simp [he])⟩
  | failsYes hf _ _ i2 i3 => exact ⟨.inl (by rw [map_fails]; exact hf), .inr (i2 fun es he => hq es (by simp [he])), i3 fun es he => hq es (by simp [he])⟩
  | failsNo _ hf _ _ i1 i3 => exact ⟨.inr (i1 fun es he => hq es (by simp [he])), .inl (by rw [map_fails]; exact hf), i3 fun es he => hq es (by simp [he])⟩
  | guarded hf _ _ i1 i3 => exact ⟨i1 fun es he => hq es (by simp [he]), by rw [map_fails]; exact hf, i3 fun es he => hq es (by simp [he])⟩

/-! ## The test -/

/-- 意味: 読んだ文が、テーブル `t` のすべての行を、テーブル `n` の内容にするもの（`Target.copy`）であること。 -/
def copyB (t : Target) (n : String) (temp : Bool) : Original → Bool
  | .other (.create m .replace p ⟨out, .table h k a is, false⟩) =>
    decide (m = n) && decide (p = temp) && decide (out = t.cols.map fun c => (c.name, c)) && decide (h = ⟨t.cols, false, []⟩) && decide (k = t.name) && decide (a = "") && decide (is = List.range t.cols.length)
  | _ => false

theorem copyB_ok {t : Target} {n : String} {temp : Bool} {o : Original} (h : copyB t n temp o = true) : o = .other (t.copy n temp) := by
  unfold copyB at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    rfl
  · cases h

/-- 意味: `Changes` の検査。 -/
def changesB (Q : String → Bool) : Flow (Reading α) → Bool
  | .done | .raise .. => true
  | .stmt x r => x.stmt.touches.all Q && changesB Q r
  | .ifs _ _ _ yes no r => (yes.fails || changesB Q yes) && (no.fails || changesB Q no) && changesB Q r
  | .guarded b _ h r => changesB Q b && h.fails && changesB Q r

theorem changesB_ok {Q : String → Bool} {Q' : String → Prop} (hq : ∀ n, Q n = true → Q' n) : ∀ {r : Flow (Reading α)}, changesB Q r = true → Changes Q' r
  | .done, _ | .raise .., _ => trivial
  | .stmt x r, h => by
    simp only [changesB, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨fun n hn => hq n (h.1 n hn), changesB_ok hq h.2⟩
  | .ifs _ _ _ yes no r, h => by
    simp only [changesB, Bool.and_eq_true, Bool.or_eq_true] at h
    exact ⟨h.1.1.imp id (changesB_ok hq), h.1.2.imp id (changesB_ok hq), changesB_ok hq h.2⟩
  | .guarded b _ g r, h => by
    simp only [changesB, Bool.and_eq_true] at h
    exact ⟨changesB_ok hq h.1.1, h.1.2, changesB_ok hq h.2⟩

/-- 意味: 2 つの並びが同じ長さで、どの組も `Q` に当たること。 -/
def eachB {β γ : Type} (Q : β → γ → Bool) : List β → List γ → Bool
  | [], [] => true
  | b :: bs, c :: cs => Q b c && eachB Q bs cs
  | _, _ => false

theorem eachB_ok {β γ : Type} {Q : β → γ → Bool} {Q' : β → γ → Prop} (hq : ∀ b c, Q b c = true → Q' b c) : ∀ {bs : List β} {cs : List γ}, eachB Q bs cs = true → Each Q' bs cs
  | [], [], _ => trivial
  | b :: bs, c :: cs, h => by
    simp only [eachB, Bool.and_eq_true] at h
    exact ⟨hq b c h.1, eachB_ok hq h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

/-- 意味: `Restored` の検査。計算できる。 -/
def restoredB (P : String → Bool) (vars : Scope) (ss : List Tree.Saved) (xs : List (Reading α)) (r : Flow (Reading α)) (ys : List (Reading α)) : Bool :=
  Tree.Saved.fineB ss && eachB (fun x s => copyB s.target s.kept true x.stmt) xs ss && eachB (fun x s => copyB s.held s.target.name s.temp x.stmt) ys ss &&
    (ss.all fun s => P s.kept && !(vars.map (·.1)).contains s.kept && !P s.target.name && !(vars.map (·.1)).contains s.target.name) &&
    changesB (fun n => (ss.map (·.target.name)).contains n || (P n && !(vars.map (·.1)).contains n && !(ss.map (·.kept)).contains n)) r

theorem restoredB_ok {vars : Scope} {ss : List Tree.Saved} {xs ys : List (Reading α)} {r : Flow (Reading α)} (h : restoredB P vars ss xs r ys = true) : Restored P vars ss xs r ys := by
  simp only [restoredB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨Tree.Saved.fineB_ok h1, eachB_ok (fun _ _ h => copyB_ok h) h2, eachB_ok (fun _ _ h => copyB_ok h) h3, fun s hs => ?_, changesB_ok (fun n hn => ?_) h5⟩
  · have := List.all_eq_true.1 h4 s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at hn
    exact hn.imp id fun h => ⟨h.1.1, h.1.2, h.2⟩

end Flowtract.GoogleSql.Tree.Reference

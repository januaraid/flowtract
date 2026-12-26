import Flowtract.GoogleSql.Tree.Script.Control
import Flowtract.GoogleSql.Tree.Script.Settle
import Flowtract.GoogleSql.Tree.Script.Undone
import Flowtract.GoogleSql.Tree.Script.WiderStep

/-!
# Flowtract.GoogleSql.Tree.Script.Followed — a whole script with IF, and the statements written for it

`Control.flat_ok` is about statements that are abstract, `Aim.permits`, `guarded_open` and `guarded_stays` are about one statement each. Here they are put together:
whatever a script with branches can do, the list of statements can do that has a variable for every condition (`written_permits`). The script knows none of these
variables, so its states and those of the list differ (`State.More`): the list also holds the variables of the conditions, a variable declared in a branch that is not
taken (it is NULL there), and the rows of a table that a branch that is not taken would have changed, written as they were.

What is asked of the list is said by `Control.Op.For`, statement by statement. It is about the statements as they were read.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Row)
open Control (Flow World Flags Out opened marked Reach follow)

/-! ## The script -/

/-- 意味: 分岐のあるスクリプトの、文と条件の、読んだもの。`meaning` は、使う関数の意味、`vars` は、読める変数、`stmt` は文、`cond` は、条件の式。 -/
structure Parts (α : Type) where
  meaning : α → Meaning
  vars : α → VarTypes
  stmt : α → Original
  cond : α → Expr

/-- 意味: 文と条件が `W` のとおりにすることは、読んだ文と式の結果であること。`E` は、テーブルが前からあるか、`S` は、前の内容。 -/
structure Parts.Does {α : Type} (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) (W : World α State) : Prop where
  on : ∀ a s t, W.step a s (.on t) → Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) s (R.stmt a) (.ok t)
  fail : ∀ a s t, W.step a s (.fail t) → ∃ e, Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) s (R.stmt a) (.error e)
  test : ∀ c s b, W.test c s b → ∃ r, Expr.Ev ((R.meaning c).reading (s.values (R.vars c))) (.mk (s.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r ∧ tested r = b

/-! ## What is known between two statements -/

/-- 意味: 並びの途中で分かっていること。`flags` は、値の入った条件の変数の番号、`vars` は、値を持つ変数、`made` は、条件の下で宣言する変数のうち、もう値が入っているか
もしれないもの、`tables` は、あることと、行の型が合うことが分かっているテーブル。 -/
structure Place where
  flags : List Nat
  vars : VarTypes
  made : List String
  tables : List Target

/-- 意味: テーブル `t` があり、中の行が、もう一度書き込んでも変わらないこと。 -/
def Target.Ready (E : String → Option Bool) (S : Meaning → Tables) (st : State) (t : Target) : Prop := t.Sound ∧ ∃ K : List (List Value),
  (st.lookup t.name = some (some K) ∨ (st.lookup t.name = none ∧ E t.name = some true ∧ ∀ M r, S M t.name r ↔ r = .ok (K.map store))) ∧
  ∀ r ∈ K, r.length = t.cols.length ∧ Row.write r t.types = some r

/-- 意味: スクリプトの状態 `s` と、作った並びの状態 `s'` の関係。`f` は、条件の変数の値、`name` は、条件の変数の名前、`P` は、条件の変数と、条件の下で宣言する変数の名前であること。 -/
structure Place.Now (name : Nat → String) (P : String → Bool) (E : String → Option Bool) (S : Meaning → Tables) (p : Place) (s s' : State) (f : Flags) : Prop where
  more : s.More P E S s'
  own : ∀ i, s.lookup (name i) = none
  fresh : ∀ n, P n = true → n ∉ p.made → s.lookup n = none
  flag : ∀ i ∈ p.flags, s'.lookup (name i) = some (some [[some (.bool (f i))]])
  settled : s'.Settled p.vars
  ready : ∀ t ∈ p.tables, t.Ready E S s'

/-- 意味: 行を変える文が書く値の式の数が、列の数と同じであること。 -/
def Dml.Whole (t : Target) : Dml → Prop
  | .insert src => ∀ s ∈ src, s.2.length = t.cols.length
  | .update _ sets => sets.length = t.cols.length
  | .merge _ _ cs => ∀ c ∈ cs, ∀ es, c.act = some es → es.length = t.cols.length
  | _ => True

/-- 意味: 文が、テーブル `t` に、`t` の列の行だけを書くこと。前からあれば何もしない文は、含まない。 -/
def Command.Writes (t : Target) : Command → Prop
  | .dml u d => u.name = t.name ∧ u.cols.length = t.cols.length ∧ u.types = t.types ∧ d.Whole u
  | .create n m _ q => n = t.name ∧ m ≠ .keep ∧ q.types = t.types ∧ q.output.length = t.cols.length
  | .empty n m _ _ => n = t.name ∧ m ≠ .keep
  | .gated _ c => c.Writes t
  | _ => False

/-- 意味: 文 `w` の後に、テーブル `t` があり、行の型が合うと分かること。 -/
def Original.Readies (before : List Target) (w : Original) (t : Target) : Prop := t.Sound ∧ match w with
  | .set a => t ∈ before ∧ t.name ∉ a.tables
  | .other c => (t ∈ before ∧ t.name ∉ c.writes ∧ t.name ∉ c.dropped) ∨ c.Writes t

/-- 意味: 文 `w` の前に分かっていることが `p` のとき、後に `vars` と `tables` が分かること。`τ` は、文が読める変数。 -/
structure Original.Goes (p : Place) (τ : VarTypes) (w : Original) (vars : VarTypes) (tables : List Target) : Prop where
  sees : τ.Within p.vars
  holds : w.Holds
  leaves : w.Leaves p.vars vars
  readies : ∀ t ∈ tables, w.Readies p.tables t

/-- 意味: 式がどれも、1 行だけの上で計算した列 1 つをそのまま渡す代入であること。DECLARE の文がこの形になる。 -/
structure Assign.Plain (a : Assign) : Prop where
  scan : ∃ (cs : List (Col × Expr)) (k : Head), a.scan = .project ⟨cs.map (·.1), false, []⟩ cs (.singleRow k) ∧ AllKept (cs.map (·.1)) ∧
    ∀ e ∈ a.values, ∃ c ∈ cs, e = .col c.1 false
  cols : AllKept a.cols
  count : a.values.length = a.cols.length
  names : a.tables.length = a.cols.length

/-! ## What is asked of the list -/

/-- 意味: 文を実行するかどうかを決める条件の変数 `g` に、値が入っていて、文がそれを BOOL の変数として読めること。 -/
def Guards (name : Nat → String) (p : Place) (τ : VarTypes) (g : Option Nat) : Prop := ∀ i, g = some i → i ∈ p.flags ∧ τ (name i) = some boolTy

/-- 意味: 文 `w` の前の `p` から後の `q` で、条件の変数が増えず、`w` が条件の変数に触れず、条件の下で宣言する変数に値を入れたなら `q.made` にあること。 -/
structure Original.Apart (name : Nat → String) (P : String → Bool) (p q : Place) (w : Original) : Prop where
  flags : ∀ i ∈ q.flags, i ∈ p.flags
  made : ∀ n ∈ p.made, n ∈ q.made
  own : match w with
    | .set a => ∀ n ∈ a.tables, (∀ i, n ≠ name i) ∧ (P n = true → n ∈ q.made)
    | .other c => ∀ n ∈ c.writes ++ c.dropped, P n = false

/-- **What the statements must be that are written for one element of the list** (`Control.Op`). `p`, `q`: what is known before and after.

意味: 並びの要素 1 つのために書いた文の並びの、読んだ形。

* `plain` — 条件の無い文。書かれたままである
* `set`、`declare`、`change`、`query` — 条件の付いた SET、DECLARE、行を変える文、問い合わせ。条件を除くと、書かれた文になる
* `ask`、`raise`、`flag` — 条件か RAISE のために書いた文 -/
inductive Control.Op.For {α : Type} (R : Parts α) (name : Nat → String) (P : String → Bool) (p : Place) : Control.Op α → List (Meaning × VarTypes × Original) → Place → Prop
  | skip {a} : Control.Op.For R name P p (.skip a) [] p
  | plain {a τ q} : (R.vars a).More τ → (R.stmt a).Goes p τ q.vars q.tables → (R.stmt a).Apart name P p q →
      Control.Op.For R name P p (.run none a) [(R.meaning a, τ, R.stmt a)] q
  | set {g a τ w n t q} : w.unguarded (name g) (some (n, t)) = some (R.stmt a) → τ n = some t → t.sql?.isSome = true → Guards name p τ (some g) →
      (R.vars a).More τ → w.Goes p τ q.vars q.tables → (R.stmt a).Apart name P p q → Control.Op.For R name P p (.run (some g) a) [(R.meaning a, τ, w)] q
  | declare {g a τ b q} : (Original.set b).unguarded (name g) none = some (R.stmt a) → b.Plain → (∀ n ∈ b.tables, P n = true ∧ n ∉ p.made) →
      Guards name p τ (some g) → (R.vars a).More τ → (Original.set b).Goes p τ q.vars q.tables → (R.stmt a).Apart name P p q →
      Control.Op.For R name P p (.run (some g) a) [(R.meaning a, τ, .set b)] q
  | change {g a τ t d q} : R.stmt a = .other (.dml t d) → t ∈ p.tables → Guards name p τ (some g) → (R.vars a).More τ →
      (Original.other (.gated (name g) (.dml t d))).Goes p τ q.vars q.tables → (R.stmt a).Apart name P p q →
      Control.Op.For R name P p (.run (some g) a) [(R.meaning a, τ, .other (.gated (name g) (.dml t d)))] q
  | query {g a τ b s q} : R.stmt a = .other (.query b s) → Guards name p τ (some g) → (R.vars a).More τ →
      (Original.other (.gated (name g) (.query b s))).Goes p τ q.vars q.tables → (R.stmt a).Apart name P p q →
      Control.Op.For R name P p (.run (some g) a) [(R.meaning a, τ, .other (.gated (name g) (.query b s)))] q
  | ask {g c want τ w q} : w.aimed (.ask (g.map name) want) = some (R.cond c) → Truths (R.meaning c) → Guards name p τ g → (R.vars c).More τ →
      w.Goes p τ q.vars q.tables → (∀ i ∈ q.flags, i ∈ p.flags) → (∀ n ∈ p.made, n ∈ q.made) → Control.Op.For R name P p (.ask g c want) [(R.meaning c, τ, w)] q
  | raise {g a M τ w e q} : w.aimed (.raise (g.map name)) = some e → Truths M → Guards name p τ g →
      w.Goes p τ q.vars q.tables → (∀ i ∈ q.flags, i ∈ p.flags) → (∀ n ∈ p.made, n ∈ q.made) → Control.Op.For R name P p (.raise g a) [(M, τ, w)] q
  | flag {g k c τ a M τ' b e m q} : (Original.set a).aimed (.flag (g.map name)) = some (R.cond c) → a.tables = [name k] → Truths (R.meaning c) →
      Guards name p τ g → (R.vars c).More τ → (Original.set a).Goes p τ m.vars m.tables →
      (Original.set b).aimed (.otherwise (g.map name) (name k)) = some e → b.tables = [name (k + 1)] → Truths M →
      Guards name p τ' g → τ' (name k) = some boolTy → (Original.set b).Goes m τ' q.vars q.tables →
      k ∉ p.flags → k + 1 ∉ p.flags → (∀ i ∈ q.flags, i ∈ p.flags ∨ i = k ∨ i = k + 1) → (∀ n ∈ p.made, n ∈ q.made) →
      Control.Op.For R name P p (.flag g k c) [(R.meaning c, τ, .set a), (M, τ', .set b)] q

/-- 意味: 並びの要素ごとに、書いた文が `Control.Op.For` のとおりであること。`p` は始まりに、`q` は終わりに分かっていること。 -/
inductive Control.Op.All {α : Type} (R : Parts α) (name : Nat → String) (P : String → Bool) : Place → List (Control.Op α) → List (Meaning × VarTypes × Original) → Place → Prop
  | nil {p} : Control.Op.All R name P p [] [] p
  | cons {p m q op ops ws us} : Control.Op.For R name P p op ws m → Control.Op.All R name P m ops us q → Control.Op.All R name P p (op :: ops) (ws ++ us) q

variable {E : String → Option Bool} {S : Meaning → Tables} {P : String → Bool} {name : Nat → String}

/-! ### The rows a statement leaves -/

theorem exprs_len {M : Meaning} {x : Ctx} {o r : Asn} : ∀ {es : List Expr} {vs : List Value}, Exprs.Ev M x o r es (.ok vs) → vs.length = es.length
  | [], _, h => by cases h; rfl
  | _ :: _, _, h => by cases h with | cons _ h => simp [exprs_len h]

theorem added_len {M : Meaning} {x : Ctx} {n : Nat} : ∀ {src : List (Scan × List Expr)} {new : List (List Value)}, Added.Ev M x src (.ok new) →
    (∀ s ∈ src, s.2.length = n) → ∀ r ∈ new, r.length = n
  | [], _, h, _, _, hr => by cases h; cases hr
  | _ :: _, _, h, hn, r, hr => by
    cases h with
    | cons h1 h2 h3 =>
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨q, _, h4⟩ := Tree.Each.of_mem h2 _ hr
        rw [exprs_len h4]; exact hn _ List.mem_cons_self
      · exact added_len h3 (fun s hs => hn s (List.mem_cons_of_mem _ hs)) r hr

theorem numbered_mem {cs : List Clause} {n : Nat} {es : List Expr} (h : written cs n = some es) : ∃ c ∈ cs, c.act = some es := by
  obtain ⟨c, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  have h3 : (n, c) ∈ numbered cs := by
    clear h h2
    generalize numbered cs = l at h1 ⊢
    induction l with
    | nil => cases h1
    | cons a l ih =>
      obtain ⟨k, d⟩ := a
      simp only [List.lookup_cons] at h1
      split at h1
      · rename_i e; cases h1; rw [beq_iff_eq.1 e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h1)
  obtain ⟨p, hp, e⟩ := List.mem_map.1 h3
  cases e
  exact ⟨p.1, List.fst_mem_of_mem_zipIdx hp, h2⟩

theorem dml_len {M : Meaning} {x : Ctx} {t : Target} {d : Dml} {rows : List (List Value)} (h : Dml.Ev M x t d (.ok rows)) (hd : d.Whole t) :
    ∀ r ∈ rows, r.length = t.cols.length := by
  have val : ∀ {a : Asn} {v : List Value}, a.vals t.ids = some v → v.length = t.cols.length := fun h => by rw [vals_length h]; simp [Target.ids]
  intro r hr
  cases h with
  | insert _ h1 h2 _ h3 =>
    rcases List.mem_append.1 (h3.mem_iff.1 hr) with hr | hr
    · obtain ⟨_, _, h⟩ := Tree.Each.of_mem h1 _ hr; exact val h
    · exact added_len h2 hd r hr
  | update _ _ h1 _ h3 =>
    obtain ⟨_, _, h⟩ := Tree.Each.of_mem h1 _ (h3.mem_iff.1 hr)
    have hd : List.length _ = _ := hd
    rw [← Core.Each.length h]; simp [hd]
  | delete _ _ h1 h3 => obtain ⟨_, _, h⟩ := Tree.Each.of_mem h1 _ (h3.mem_iff.1 hr); exact val h
  | truncate => cases hr
  | merge _ _ _ _ _ _ h1 _ _ h2 h3 =>
    rcases List.mem_append.1 (h3.mem_iff.1 hr) with hr | hr
    · obtain ⟨_, _, h⟩ := Tree.Each.of_mem h2 _ hr; exact val h
    · obtain ⟨w, hw, e⟩ := List.mem_filterMap.1 hr
      obtain ⟨p, _, h⟩ := Tree.Each.of_mem h1 _ hw
      unfold Wrote at h
      split at h
      · rename_i es he
        obtain ⟨vs, rfl, h⟩ := h
        cases e
        obtain ⟨c, hc, h4⟩ := numbered_mem he
        rw [exprs_len h]; exact hd c hc es h4
      · subst h; cases e

/-- Rows that were written have the length and the types of the table. -/
theorem put_fits {ts : List Core.SqlType} {n : Nat} {A : Except Err (List (List Value)) → Prop} {K : List (List Value)} (h : Put ts A (.ok K))
    (hl : ∀ res, A (.ok res) → ∀ r ∈ res, r.length = n) : ∀ r ∈ K, r.length = n ∧ Row.write r ts = some r := by
  obtain ⟨res, h1, h2⟩ := put_ok.1 h
  intro r hr
  obtain ⟨q, hq, h3⟩ := Tree.Each.of_mem (each_mapM.1 h2) _ hr
  exact ⟨(written_len h3).trans (hl _ h1 q hq), Core.Row.write_again h3⟩

theorem stmt_len {M : Meaning} {T : Tables} {q : Stmt} {rows : List (List Value)} (h : Stmt.Ev M T q (.ok rows)) : ∀ r ∈ rows, r.length = q.output.length := by
  cases h with
  | rows h3 h4 h5 =>
    intro r hr
    obtain ⟨a, _, h7⟩ := Tree.Each.of_mem (each_mapM.1 h4) _ (h5.mem_iff.1 hr)
    rw [vals_length h7]; simp

/-- What a statement writes into a table. -/
theorem command_fits {M : Meaning} {T : Tables} {c : Command} {rs : List (List (List Value))} (h : Command.Ev M T c (.ok rs)) {t : Target} (hr : c.Writes t) :
    ∃ K, rs = [K] ∧ ∀ r ∈ K, r.length = t.cols.length ∧ Row.write r t.types = some r := by
  induction c with
  | dml u d =>
    obtain ⟨_, hc, ht, hd⟩ := hr
    cases h with
    | dml h => exact ⟨_, rfl, by rw [← ht, ← hc]; exact put_fits h fun _ h => dml_len h hd⟩
  | create n m p q =>
    obtain ⟨_, _, ht, hq⟩ := hr
    cases h with
    | create h => exact ⟨_, rfl, by rw [← ht, ← hq]; exact put_fits h fun _ => stmt_len⟩
  | empty => cases h; exact ⟨_, rfl, by simp⟩
  | gated f c ih =>
    cases h with
    | taken _ _ h => exact ih h hr
    | passed _ _ h => obtain ⟨_, hc, ht, _⟩ := hr; exact ⟨_, rfl, by rw [← ht, ← hc]; exact put_fits h fun _ h => by simpa [Target.all] using stmt_len h⟩
    | skipped => cases hr
  | _ => cases hr

/-! ### What stays known -/

theorem Command.Writes.names {t : Target} : ∀ {c : Command}, c.Writes t → c.writes = [t.name] ∧ ∀ n p, c.creates ≠ some (n, .keep, p)
  | .dml .., h => ⟨by rw [Command.writes, h.1], nofun⟩
  | .create .., h => ⟨by rw [Command.writes, h.1], fun _ _ e => by cases e; exact h.2.1 rfl⟩
  | .empty .., h => ⟨by rw [Command.writes, h.1], fun _ _ e => by cases e; exact h.2 rfl⟩
  | .gated _ c, h => ⟨(Command.Writes.names (c := c) h).1, nofun⟩
  | .drop .., h | .set .., h | .assert _, h | .query .., h => h.elim

theorem Target.Ready.same {st st' : State} {t : Target} (h : t.Ready E S st) (e : st'.lookup t.name = st.lookup t.name) : t.Ready E S st' := by
  obtain ⟨h1, K, h2, h3⟩ := h; exact ⟨h1, K, by rw [e]; exact h2, h3⟩

theorem Original.Goes.keeps {p : Place} {M : Meaning} {τ vars : VarTypes} {tables : List Target} {w : Original} {st st' : State} (h : w.Goes p τ vars tables)
    (hs : st.Settled p.vars) (hr : ∀ t ∈ p.tables, t.Ready E S st) (he : Original.Step M τ E (S M) st w (.ok st')) :
    st'.Settled vars ∧ ∀ t ∈ tables, t.Ready E S st' := by
  refine ⟨Original.Step.settled hs h.holds he h.leaves, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := h.readies t ht
  cases he with
  | set => exact (hr t h2.1).same (by rw [lookup_app, lookup_miss h2.2]; rfl)
  | @other c _ he =>
    have stays : (t ∈ p.tables ∧ t.name ∉ c.writes ∧ t.name ∉ c.dropped) → t.Ready E S st' := by
      rintro ⟨h3, h4, h5⟩
      refine (hr t h3).same ?_
      cases he with
      | run => rw [lookup_app, lookup_miss h4]; rfl
      | keep => rfl
      | drop => simp only [Command.dropped, List.mem_singleton] at h5; rw [List.lookup_cons, beq_eq_false_iff_ne.2 h5]
    rcases h2 with h2 | h2
    · exact stays h2
    · obtain ⟨h3, h4⟩ := h2.names
      cases he with
      | run _ h5 =>
        obtain ⟨K, rfl, h6⟩ := command_fits h5 h2
        exact ⟨h1, K, .inl (by rw [h3]; simp), h6⟩
      | keep hc => exact absurd hc (h4 _ _)
      | drop => cases h2

theorem State.More.put {s s' t : State} (h : s.More P E S s') (ht : ∀ n, t.lookup n = s'.lookup n ∨ (s.lookup n = none ∧ P n = true) ∨
    (s.lookup n = none ∧ E n = some true ∧ ∃ rows, t.lookup n = some (some rows) ∧ ∀ M r, S M n r ↔ r = .ok (rows.map store))) : s.More P E S t := by
  intro n
  rcases ht n with e | h1 | h1
  · rw [e]; exact h n
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)

theorem State.More.app {s s' : State} (h : s.More P E S s') (l : State) : State.More P E S (l ++ s) (l ++ s') := by
  intro n
  rw [lookup_app, lookup_app]
  cases l.lookup n with
  | some => exact .inl rfl
  | none => exact h n

/-! ### A flag -/

section
variable {p : Place} {s s' : State} {f : Flags} {τ : VarTypes}

/-- 意味: 状態 `st` で、名前の変数が TRUE であること。 -/
def State.isTrue (st : State) (n : String) : Bool := match st.lookup n with
  | some (some [[some (.bool b)]]) => b
  | _ => false

theorem flag_value {st : State} {n : String} {b : Bool} (ht : τ n = some boolTy) (h : st.lookup n = some (some [[some (.bool b)]])) :
    st.values τ n = some (boolTy, some (.bool (st.isTrue n))) := by
  unfold State.isTrue
  rw [h]
  exact held_values ht h

theorem isTrue_of {st : State} {n : String} {b : Bool} (h : st.lookup n = some (some [[some (.bool b)]])) : st.isTrue n = b := by
  unfold State.isTrue; rw [h]

theorem Place.Now.gate (h : p.Now name P E S s s' f) {g : Option Nat} (hg : Guards name p τ g) : openFlag s'.isTrue (g.map name) = opened f g := by
  cases g with
  | none => rfl
  | some i => exact isTrue_of (h.flag i (hg i rfl).1)

theorem Place.Now.gates (h : p.Now name P E S s s' f) {g : Option Nat} (hg : Guards name p τ g) :
    ∀ n ∈ (g.map name).toList, s'.values τ n = some (boolTy, some (.bool (s'.isTrue n))) := by
  intro n hn
  cases g with
  | none => cases hn
  | some i => cases List.mem_singleton.1 hn; exact flag_value (hg i rfl).2 (h.flag i (hg i rfl).1)

theorem opened_flag {b : Bool} : Opened ([[some (.bool b)]].map store) ↔ b = true := by
  unfold Opened store; cases b <;> simp

end

/-! ### A declaration on a path that is not taken -/

theorem held_null {t : Ty} {u : Core.SqlType} (h : (heldIn t).sql? = some u) : u.writtenNull = none := by
  cases u with
  | array =>
    unfold Ty.sql? at h
    split at h <;> (try cases h) <;> rename_i e
    · cases t <;> cases e
    · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h; cases h
  | _ => rfl

theorem each_partner {α β : Type} {Q : α → β → Prop} : ∀ {l : List α} {m : List β}, Core.Each Q l m → ∀ a ∈ l, ∃ b ∈ m, Q a b
  | [], [], _, _, ha => by cases ha
  | _ :: _, _ :: _, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h.1⟩
    · obtain ⟨b, hb, h⟩ := each_partner h.2 a ha; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem heldAs_none (t : Ty) : heldAs t none = none := by cases t <;> rfl

theorem held_nulls : ∀ (ts : List Ty), Core.Row.write (List.replicate ts.length none) (ts.filterMap fun t => (heldIn t).sql?) = some (List.replicate ts.length none) := by
  have key : ∀ (us : List Core.SqlType) (n : Nat), (∀ u ∈ us, u.writtenNull = none) → Core.Datum.writeFields (List.replicate n none) us = some (List.replicate n none) := by
    intro us
    induction us with
    | nil => intro n _; cases n <;> simp [List.replicate, Core.Datum.writeFields]
    | cons u us ih =>
      intro n hu
      cases n with
      | zero => simp [Core.Datum.writeFields]
      | succ n =>
        rw [List.replicate_succ]
        unfold Core.Datum.writeFields
        rw [ih n fun u h => hu u (List.mem_cons_of_mem _ h), hu u List.mem_cons_self]; rfl
  intro ts
  refine key _ _ fun u hu => ?_
  obtain ⟨t, _, h⟩ := List.mem_filterMap.1 hu
  exact held_null h

theorem nulls_ev {M : Meaning} {x : Ctx} {o r : Asn} : ∀ {es : List Expr}, (∀ e ∈ es, Expr.Ev M x o r e (.ok none)) → Exprs.Ev M x o r es (.ok (List.replicate es.length none))
  | [], _ => .nil
  | _ :: _, h => .cons (h _ List.mem_cons_self) (nulls_ev fun e he => h e (List.mem_cons_of_mem _ he))

theorem of_blanks {c : ColId} : ∀ {is : List ColId}, c ∈ is → Asn.of is (List.replicate is.length none) c = some none
  | i :: is, h => by
    simp only [List.length_cons, List.replicate_succ, Asn.of]
    split
    · rfl
    · rename_i e; exact of_blanks ((List.mem_cons.1 h).resolve_left e)

/-- Columns that are all NULL. -/
theorem null_project {M : Meaning} {x : Ctx} {o r : Asn} {cs : List (Col × Expr)} {i : Scan} (hi : Scan.Ev M x o i (.ok [r])) (hk : AllKept (cs.map (·.1)))
    (h : ∀ c ∈ cs, Expr.Ev M x o r c.2 (.ok none)) :
    ∃ r', Scan.Ev M x o (.project ⟨cs.map (·.1), false, []⟩ cs i) (.ok [r']) ∧ ∀ c ∈ cs, r' c.1.id = some none := by
  have e : (⟨cs.map (·.1), false, []⟩ : Head).ids = cs.map (·.1.id) := by
    unfold Head.ids Head.cols; rw [hk.kept, List.map_map]; rfl
  refine ⟨_, .project hi (.cons (nulls_ev fun e he => ?_) .nil) (.refl _), fun c hc => ?_⟩
  · obtain ⟨c, hc, e⟩ := List.mem_map.1 he; rw [← e]; exact h c hc
  · have hm : c.1.id ∈ cs.map (·.1.id) := List.mem_map_of_mem (f := fun c : Col × Expr => c.1.id) hc
    have := of_blanks hm
    rw [List.length_map] at this ⊢
    unfold Asn.only Asn.with
    rw [e, ite_eq_left hm, this]; rfl

/-- NULL is what the variables have. -/
theorem guarded_null {M : Meaning} {τ : VarTypes} {T : Tables} {st : State} {g : String} {a : Assign} {w : Original}
    (h : (Original.set a).unguarded g none = some w) (hg : st.values τ g = some (boolTy, some (.bool false))) (ha : a.Plain) :
    Original.Step M τ E T st (.set a) (.ok (a.tables.zip ((List.replicate a.cols.length (none : Value)).map fun v => some [[v]]) ++ st)) := by
  obtain ⟨⟨cs, k, h1, h2, h3⟩, h4, h5, _⟩ := ha
  obtain ⟨s, h6, _⟩ := Option.map_eq_some_iff.1 h
  rw [h1] at h6
  simp only [Scan.valuesWhen, Option.bind_eq_some_iff] at h6
  obtain ⟨ds, h6, _⟩ := h6
  have h7 : ∀ c ∈ cs, ∀ r, Expr.Ev (M.reading (st.values τ)) (.mk (st.tables T) []) .empty r c.2 (.ok none) := by
    intro c hc r
    obtain ⟨d, _, h8⟩ := each_partner (each_mapM.1 h6) c hc
    obtain ⟨b, h9, _⟩ := Option.map_eq_some_iff.1 h8
    obtain ⟨e, h10, h11⟩ := value_shut (M := M) (x := .mk (st.tables T) []) (o := .empty) (r := r) h9 hg
    refine h11 _ ?_
    unfold Expr.isNull at h10
    split at h10
    · exact .lit rfl
    · cases h10
  obtain ⟨r, h8, h9⟩ := null_project (i := .singleRow k) .singleRow h2 fun c hc => h7 c hc _
  have hz : (a.cols.zip a.values).map (·.1) = a.cols := by rw [List.map_fst_zip]; omega
  obtain ⟨r', h10, h11⟩ := null_project (cs := a.cols.zip a.values) h8 (by rw [hz]; exact h4) fun c hc => by
    obtain ⟨d, hd, e⟩ := h3 c.2 (List.of_mem_zip hc).2
    rw [e]; exact .col (h9 d hd)
  rw [hz, ← h1] at h10
  have h12 : r'.vals (a.cols.map (·.id)) = some (List.replicate a.cols.length none) := by
    have : ∀ c ∈ a.cols, r' c.id = some none := fun c hc => by
      rw [← hz] at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact h11 d hd
    clear h10 h11 hz h4 h5 h
    unfold Asn.vals
    generalize a.cols = l at this
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, List.mapM_cons, this c List.mem_cons_self, ih fun c hc => this c (List.mem_cons_of_mem _ hc)]; rfl
  have h13 : List.zipWith heldAs (a.cols.map (·.type)) (List.replicate a.cols.length none) = List.replicate a.cols.length none := by
    clear h12 h10 h11 hz h4 h5 h
    induction a.cols with
    | nil => rfl
    | cons c l ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, List.zipWith_cons_cons, heldAs_none, ih]
  refine .set (vs := List.replicate a.cols.length none) (.rows h10 (vs := [List.replicate a.cols.length none]) ?_ (.refl _)) ?_
  · simp [Assign.query, Function.comp_def, h12]
  · rw [h13]
    have := held_nulls (a.cols.map (·.type))
    rw [List.length_map] at this
    rw [← this]; congr 1
    unfold Assign.held Stmt.types; simp [List.filterMap_map, Function.comp_def, heldCol]

/-! ### One element of the list -/

section
variable {α : Type} {R : Parts α} {W : World α State} {p q : Place} {s s' : State} {f : Flags}

theorem one_step {M : Meaning} {τ : VarTypes} {w : Original} {st st' : State} (h : Original.Step M τ E (S M) st w (.ok st')) :
    Original.Ev E S st [(M, τ, w)] (st', none) := .next h .done

/-- The same values for the variables, if the lookups are the same. -/
theorem lookup_front {n : String} {K : Option (List (List Value))} {st : State} (h : st.lookup n = some K) (m : String) : ((n, K) :: st : State).lookup m = st.lookup m := by
  rw [List.lookup_cons]; split
  · rename_i e; rw [beq_iff_eq.1 e, h]
  · rfl

/-- 意味: 並びの要素 1 つの結果 `o` に対して、書いた文が同じ結果で終わりうること。成功なら、後の状態の関係も保たれる。 -/
def Matches (name : Nat → String) (P : String → Bool) (E : String → Option Bool) (S : Meaning → Tables) (q : Place) (s' : State)
    (ws : List (Meaning × VarTypes × Original)) : Option (State × Flags) → Prop
  | some (t, f') => ∃ t', Original.Ev E S s' ws (t', none) ∧ q.Now name P E S t t' f'
  | none => ∃ t' e, Original.Ev E S s' ws (t', some e)

variable (hP : ∀ M n r, P n = true → ¬ S M n r) (hF : ∀ i, P (name i) = true)
include hP

/-- A statement that is run. `w`: the statement with its condition. -/
theorem run_ok (hR : R.Does E S W) {a : α} {τ : VarTypes} {w : Original} (hi : p.Now name P E S s s' f) (ht : (R.vars a).More τ)
    (hw : ∀ res, Original.Step (R.meaning a) τ E (S (R.meaning a)) s' (R.stmt a) res → Original.Step (R.meaning a) τ E (S (R.meaning a)) s' w res)
    (hg : w.Goes p τ q.vars q.tables) (ha : (R.stmt a).Apart name P p q) (hF : ∀ i, P (name i) = true) {o : Option State} (he : Reach (W.step a s) o) :
    Matches name P E S q s' [(R.meaning a, τ, w)] (o.map fun s => (s, f)) := by
  have hc : ∀ c, R.stmt a = .other c → ∀ n ∈ c.writes ++ c.dropped, P n = false := fun c e => by have := ha.own; rw [e] at this; exact this
  have key := Original.Step.wider (w := R.stmt a) (M := R.meaning a) hi.more hP ht hc
  obtain ⟨x, hx, rfl⟩ := he
  cases x with
  | fail u =>
    obtain ⟨e, h1⟩ := hR.fail a s u hx
    exact ⟨s', e, .stop (hw _ (key.2 e h1))⟩
  | on u =>
    obtain ⟨l, rfl, h1, h2, h3⟩ := key.1 u (hR.on a s u hx)
    have h4 := hw _ h1
    obtain ⟨h5, h6⟩ := hg.keeps hi.settled hi.ready h4
    -- which names the statement gives a content
    have own : ∀ n, l.lookup n ≠ none → (∀ i, n ≠ name i) ∧ (P n = true → n ∈ q.made) := by
      intro n hn
      have h7 := ha.own
      cases hs : R.stmt a with
      | set b =>
        rw [hs] at h7
        obtain ⟨vs, rfl⟩ := h2 b hs
        exact h7 n (Classical.byContradiction fun hm => hn (lookup_miss hm))
      | other c =>
        rw [hs] at h7
        have h8 := h7 n (h3 c hs n hn)
        exact ⟨fun i e => by rw [e, hF i] at h8; exact Bool.noConfusion h8, fun h => by rw [h] at h8; cases h8⟩
    refine ⟨_, one_step h4, hi.more.app l, fun i => ?_, fun n hn hm => ?_, fun i hq => ?_, h5, h6⟩
    · rw [lookup_app, hi.own i]
      cases hl : l.lookup (name i) with
      | none => rfl
      | some => exact absurd rfl ((own _ (by rw [hl]; nofun)).1 i)
    · rw [lookup_app, hi.fresh n hn fun h => hm (ha.made n h)]
      cases hl : l.lookup n with
      | none => rfl
      | some => exact absurd ((own _ (by rw [hl]; nofun)).2 hn) hm
    · rw [lookup_app]
      cases hl : l.lookup (name i) with
      | none => exact hi.flag i (ha.flags i hq)
      | some => exact absurd rfl ((own _ (by rw [hl]; nofun)).1 i)

omit hP in
/-- A statement that is not run, or that only looks. -/
theorem rest_ok {M : Meaning} {τ : VarTypes} {w : Original} {t : State} (hi : p.Now name P E S s s' f) (hw : Original.Step M τ E (S M) s' w (.ok t))
    (hg : w.Goes p τ q.vars q.tables) (hq : ∀ i ∈ q.flags, i ∈ p.flags) (hm : ∀ n ∈ p.made, n ∈ q.made)
    (hl : ∀ n, t.lookup n = s'.lookup n ∨ ((∀ i, n ≠ name i) ∧ ((s.lookup n = none ∧ P n = true) ∨
      (s.lookup n = none ∧ E n = some true ∧ ∃ rows, t.lookup n = some (some rows) ∧ ∀ M r, S M n r ↔ r = .ok (rows.map store))))) :
    Matches name P E S q s' [(M, τ, w)] (some (s, f)) := by
  obtain ⟨h5, h6⟩ := hg.keeps hi.settled hi.ready hw
  refine ⟨t, one_step hw, hi.more.put fun n => (hl n).imp_right (·.2), hi.own, fun n hn h => hi.fresh n hn fun h1 => h (hm n h1), fun i hi' => ?_, h5, h6⟩
  rcases hl (name i) with e | ⟨e, _⟩
  · rw [e]; exact hi.flag i (hq i hi')
  · exact absurd rfl (e i)

theorem test_ok (hR : R.Does E S W) {c : α} {τ : VarTypes} (hi : p.Now name P E S s s' f) (ht : (R.vars c).More τ) {b : Option Bool} (h : W.test c s b) :
    ∃ r, Expr.Ev ((R.meaning c).reading (s'.values τ)) (.mk (s'.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r ∧ tested r = b := by
  obtain ⟨r, h1, h2⟩ := hR.test c s b h
  exact ⟨r, h1.wider (hi.more.reading ht _) (.mk (fun _ => .mk (s'.tables (S (R.meaning c))) []) (fun _ _ => hi.more.tables hP _) nofun nofun), h2⟩

include hF in
/-- **One element of the list.** -/
theorem Control.Op.For.ok (hR : R.Does E S W) (hN : ∀ i j, name i = name j → i = j) {op : Control.Op α} {ws : List (Meaning × VarTypes × Original)}
    (h : Control.Op.For R name P p op ws q) (hi : p.Now name P E S s s' f) {o : Option (State × Flags)} (he : op.Ends W (s, f) o) : Matches name P E S q s' ws o := by
  have shut : ∀ {τ : VarTypes} {g : Nat}, Guards name p τ (some g) → f g = false → s'.values τ (name g) = some (boolTy, some (.bool false)) := fun hg ho => by
    have := hi.flag _ (hg _ rfl).1; rw [ho] at this; exact held_values (hg _ rfl).2 this
  have open' : ∀ {τ : VarTypes} {g : Nat}, Guards name p τ (some g) → f g = true → s'.values τ (name g) = some (boolTy, some (.bool true)) := fun hg ho => by
    have := hi.flag _ (hg _ rfl).1; rw [ho] at this; exact held_values (hg _ rfl).2 this
  have reads : ∀ {g : Nat} {b : Bool} {T : Tables}, g ∈ p.flags → f g = b → ∀ r, s'.tables T (name g) r ↔ r = .ok ([[some (.bool b)]].map store) := fun hg ho r => by
    unfold State.tables; rw [hi.flag _ hg, ho]
  have same : ∀ n, s'.lookup n = s'.lookup n ∨ ((∀ i, n ≠ name i) ∧ ((s.lookup n = none ∧ P n = true) ∨
      (s.lookup n = none ∧ E n = some true ∧ ∃ rows, s'.lookup n = some (some rows) ∧ ∀ M r, S M n r ↔ r = .ok (rows.map store)))) := fun _ => .inl rfl
  cases h with
  | skip => cases he; exact ⟨s', .done, hi⟩
  | plain h1 h2 h3 =>
    simp only [Control.Op.Ends, opened] at he
    obtain ⟨t, he, rfl⟩ := he
    exact run_ok hP hR hi h1 (fun _ h => h) h2 h3 hF he
  | @set g a τ w n t _ h1 h2 h3 h4 h5 h6 h7 =>
    simp only [Control.Op.Ends, opened] at he
    cases ho : f g with
    | true =>
      rw [ho] at he
      obtain ⟨t, he, rfl⟩ := he
      exact run_ok hP hR hi h5 (fun _ h => guarded_open h1 (open' h4 ho) h) h6 h7 hF he
    | false =>
      rw [ho] at he; subst he
      obtain ⟨t', h8, h9⟩ := guarded_stays (E := E) (T := S (R.meaning a)) (M := R.meaning a) h1 (shut h4 ho) h2 h3 (hi.settled.within h6.sees)
      exact rest_ok hi h8 h6 h7.flags h7.made fun n => .inl (h9 n)
  | @declare g a τ b _ h1 h2 h3 h4 h5 h6 h7 =>
    simp only [Control.Op.Ends, opened] at he
    cases ho : f g with
    | true =>
      rw [ho] at he
      obtain ⟨t, he, rfl⟩ := he
      exact run_ok hP hR hi h5 (fun _ h => guarded_open h1 (open' h4 ho) h) h6 h7 hF he
    | false =>
      rw [ho] at he; subst he
      refine rest_ok hi (guarded_null h1 (shut h4 ho) h2) h6 h7.flags h7.made fun n => ?_
      by_cases hn : n ∈ b.tables
      · have h8 : ∀ i, n ≠ name i := by
          have h9 := h7.own
          obtain ⟨_, _, h10⟩ := Option.map_eq_some_iff.1 h1
          rw [← h10] at h9
          exact (h9 n hn).1
        exact .inr ⟨h8, .inl ⟨hi.fresh n (h3 n hn).1 (h3 n hn).2, (h3 n hn).1⟩⟩
      · exact .inl (by rw [lookup_app, lookup_miss hn]; rfl)
  | @change g a τ t d _ h1 h2 h3 h4 h5 h6 =>
    simp only [Control.Op.Ends, opened] at he
    cases ho : f g with
    | true =>
      rw [ho] at he
      obtain ⟨u, he, rfl⟩ := he
      refine run_ok hP hR hi h4 (fun res h => ?_) h5 h6 hF he
      rw [h1] at h
      cases h with
      | other h =>
        have ho' := opened_flag.2 (rfl : true = true)
        cases h with
        | run _ h => exact .other (.run (c := .gated _ _) trivial (.taken ((reads (h3 g rfl).1 ho _).2 rfl) ho' h))
        | fail _ h => exact .other (.fail trivial (.taken ((reads (h3 g rfl).1 ho _).2 rfl) ho' h))
        | there h => cases h
        | keep h => cases h
    | false =>
      rw [ho] at he; subst he
      obtain ⟨h7, K, h8, h9⟩ := hi.ready t h2
      have h10 : ∀ r, s'.tables (S (R.meaning a)) t.name r ↔ r = .ok (K.map store) := by
        intro r; unfold State.tables
        rcases h8 with h8 | ⟨h8, _, h11⟩
        · rw [h8]
        · rw [h8]; exact h11 _ r
      have h11 := all_of (M := (R.meaning a).reading (s'.values τ)) h7.types h7.nodup h10 h9
      have h12 : ¬ Opened ([[some (.bool false)]].map store) := fun h => Bool.noConfusion (opened_flag.1 h)
      refine rest_ok (t := (t.name, some K) :: s') hi (.other (.run (c := .gated _ (.dml t d)) trivial (.passed ((reads (h3 g rfl).1 ho _).2 rfl) h12 h11))) h5 h6.flags h6.made fun n => ?_
      rcases h8 with h8 | ⟨h8, h13, h14⟩
      · exact .inl (lookup_front h8 n)
      · by_cases hn : n = t.name
        · subst hn
          have h15 : P t.name = false := by have := h6.own; rw [h1] at this; exact this _ (by simp [Command.writes])
          refine .inr ⟨fun i e => (by rw [e, hF i] at h15; exact Bool.noConfusion h15), .inr ⟨?_, h13, K, by simp, h14⟩⟩
          rcases hi.more t.name with e | ⟨e, _⟩ | ⟨e, _⟩
          · rw [← e, h8]
          · exact e
          · exact e
        · exact .inl (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 hn])
  | @query g a τ b x _ h1 h3 h4 h5 h6 =>
    simp only [Control.Op.Ends, opened] at he
    cases ho : f g with
    | true =>
      rw [ho] at he
      obtain ⟨u, he, rfl⟩ := he
      refine run_ok hP hR hi h4 (fun res h => ?_) h5 h6 hF he
      rw [h1] at h
      cases h with
      | other h =>
        have ho' := opened_flag.2 (rfl : true = true)
        cases h with
        | run _ h => exact .other (.run (c := .gated _ _) trivial (.taken ((reads (h3 g rfl).1 ho _).2 rfl) ho' h))
        | fail _ h => exact .other (.fail trivial (.taken ((reads (h3 g rfl).1 ho _).2 rfl) ho' h))
        | there h => cases h
        | keep h => cases h
    | false =>
      rw [ho] at he; subst he
      have h12 : ¬ Opened ([[some (.bool false)]].map store) := fun h => Bool.noConfusion (opened_flag.1 h)
      exact rest_ok (t := s') hi (.other (.run (c := .gated _ (.query b x)) trivial (.skipped ((reads (h3 g rfl).1 ho _).2 rfl) h12))) h5 h6.flags h6.made same
  | @ask g c want τ w _ h1 h2 h3 h4 h5 h6 h7 =>
    have key := fun out => Aim.permits (M := R.meaning c) (E := E) (T := S (R.meaning c)) (st := s') (τ := τ) h2 h1 (f := s'.isTrue) (out := out) (hi.gates h3)
    simp only [Aim.Wants, Aim.Needs, hi.gate h3] at key
    simp only [Control.Op.Ends] at he
    cases ho : opened f g with
    | false =>
      rw [ho] at he key; subst he
      exact rest_ok hi (key (some none) rfl) h5 h6 h7 same
    | true =>
      rw [ho] at he key
      rcases he with ⟨he, rfl⟩ | ⟨⟨b, hb, he⟩, rfl⟩
      · obtain ⟨r, h8, h9⟩ := test_ok hP hR hi h4 he
        exact rest_ok hi (key (some none) ⟨r, h8, by simp [h9]⟩) h5 h6 h7 same
      · obtain ⟨r, h8, h9⟩ := test_ok hP hR hi h4 he
        obtain ⟨d, h10⟩ := key none ⟨r, h8, by simp [h9, hb]⟩
        exact ⟨s', d, .stop h10⟩
  | @raise g a M τ w e _ h1 h2 h3 h5 h6 h7 =>
    have key := fun out => Aim.permits (M := M) (E := E) (T := S M) (st := s') (τ := τ) h2 h1 (f := s'.isTrue) (out := out) (hi.gates h3)
    simp only [Aim.Wants, Aim.Needs, hi.gate h3] at key
    simp only [Control.Op.Ends] at he
    cases ho : opened f g with
    | false =>
      rw [ho] at he key; subst he
      exact rest_ok hi (key (some none) rfl) h5 h6 h7 same
    | true =>
      rw [ho] at he key; subst he
      obtain ⟨d, h10⟩ := key none rfl
      exact ⟨s', d, .stop h10⟩
  | @flag g k c τ a M τ' b e m _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
    have key := fun out => Aim.permits (M := R.meaning c) (E := E) (T := S (R.meaning c)) (st := s') (τ := τ) h3 h1 (f := s'.isTrue) (out := out) (hi.gates h4)
    simp only [Aim.Wants, Aim.Needs, hi.gate h4] at key
    -- the two variables, one after the other
    have both : ∀ v : Bool, Original.Step (R.meaning c) τ E (S (R.meaning c)) s' (.set a) (.ok ((name k, some [[some (.bool v)]]) :: s')) →
        Matches name P E S q s' [(R.meaning c, τ, .set a), (M, τ', .set b)] (some (s, marked f k v (opened f g && !v))) := by
      intro v hv
      obtain ⟨h17, h18⟩ := h6.keeps hi.settled hi.ready hv
      have nk : ∀ i ∈ p.flags, name i ≠ name k := fun i hi' e => h13 (hN _ _ e ▸ hi')
      have hlk : ∀ i ∈ p.flags, ((name k, some [[some (.bool v)]]) :: s' : State).lookup (name i) = s'.lookup (name i) := fun i hi' => by
        rw [List.lookup_cons, beq_eq_false_iff_ne.2 (nk i hi')]
      have hk : ((name k, some [[some (.bool v)]]) :: s' : State).lookup (name k) = some (some [[some (.bool v)]]) := by simp
      have hgate : openFlag (State.isTrue ((name k, some [[some (.bool v)]]) :: s')) (g.map name) = opened f g := by
        cases g with
        | none => rfl
        | some i => exact isTrue_of ((hlk i (h10 i rfl).1).trans (hi.flag i (h10 i rfl).1))
      have hf : ∀ n ∈ (Aim.otherwise (g.map name) (name k)).names, State.values τ' ((name k, some [[some (.bool v)]]) :: s') n =
          some (boolTy, some (.bool (State.isTrue ((name k, some [[some (.bool v)]]) :: s') n))) := by
        intro n hn
        rcases List.mem_cons.1 hn with rfl | hn
        · exact flag_value h11 hk
        · cases g with
          | none => cases hn
          | some i => cases List.mem_singleton.1 hn; exact flag_value (h10 i rfl).2 ((hlk i (h10 i rfl).1).trans (hi.flag i (h10 i rfl).1))
      have := Aim.permits (M := M) (E := E) (T := S M) (τ := τ') h9 h7 hf (out := some (some (opened f g && !v))) (by
        show _ = _
        rw [hgate, isTrue_of hk])
      obtain ⟨a', n, e1, e2, h19⟩ := this
      cases e1
      rw [h8] at e2; cases e2
      obtain ⟨h20, h21⟩ := h12.keeps h17 h18 h19
      refine ⟨_, .next hv (one_step h19), hi.more.put fun n => ?_, hi.own, fun n hn h => hi.fresh n hn fun h1 => h (h16 n h1), fun i hq => ?_, h20, h21⟩
      · by_cases e1 : n = name (k + 1)
        · subst e1; exact .inr (.inl ⟨hi.own _, hF _⟩)
        · by_cases e2 : n = name k
          · subst e2; exact .inr (.inl ⟨hi.own _, hF _⟩)
          · exact .inl (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e1, List.lookup_cons, beq_eq_false_iff_ne.2 e2])
      · by_cases e1 : i = k + 1
        · subst e1; simp [marked]
        · have e1' : name i ≠ name (k + 1) := fun e => e1 (hN _ _ e)
          rw [List.lookup_cons, beq_eq_false_iff_ne.2 e1']
          by_cases e2 : i = k
          · subst e2; simp [marked]
          · have h22 : i ∈ p.flags := (h15 i hq).resolve_right fun h => h.elim e2 e1
            rw [hlk i h22, hi.flag i h22]; simp [marked, e1, e2]
    have one : ∀ v : Bool, (Original.set a).Does (R.meaning c) τ E (S (R.meaning c)) s' (some (some v)) →
        Original.Step (R.meaning c) τ E (S (R.meaning c)) s' (.set a) (.ok ((name k, some [[some (.bool v)]]) :: s')) := by
      rintro v ⟨a', n, e1, e2, h⟩
      cases e1; rw [h2] at e2; cases e2; exact h
    simp only [Control.Op.Ends] at he
    cases ho : opened f g with
    | false =>
      rw [ho] at he key both; subst he
      exact both false (one _ (key _ rfl))
    | true =>
      rw [ho] at he key both
      rcases he with ⟨he, rfl⟩ | ⟨v, he, rfl⟩
      · obtain ⟨r, h17, h18⟩ := test_ok hP hR hi h5 he
        obtain ⟨d, h19⟩ := key none ⟨r, h17, by simp [h18]⟩
        exact ⟨s', d, .stop h19⟩
      · obtain ⟨r, h17, h18⟩ := test_ok hP hR hi h5 he
        exact both v (one _ (key _ ⟨r, h17, by simp [h18]⟩))

/-! ### The whole list -/

omit hP in
theorem ev_app {ws us : List (Meaning × VarTypes × Original)} {res : State × Option Err} : ∀ {st st' : State}, Original.Ev E S st ws (st', none) → Original.Ev E S st' us res →
    Original.Ev E S st (ws ++ us) res := by
  induction ws with
  | nil => intro st st' h1 h2; cases h1; exact h2
  | cons w ws ih => intro st st' h1 h2; cases h1 with | next h h1 => exact .next h (ih h1 h2)

omit hP in
theorem ev_stop {ws us : List (Meaning × VarTypes × Original)} {e : Err} : ∀ {st st' : State}, Original.Ev E S st ws (st', some e) →
    Original.Ev E S st (ws ++ us) (st', some e) := by
  induction ws with
  | nil => intro st st' h1; cases h1
  | cons w ws ih =>
    intro st st' h1
    cases h1 with
    | next h h1 => exact .next h (ih h1)
    | stop h => exact .stop h

include hF in
theorem Control.Op.All.ok (hR : R.Does E S W) (hN : ∀ i j, name i = name j → i = j) {ops : List (Control.Op α)} {ws : List (Meaning × VarTypes × Original)}
    (h : Control.Op.All R name P p ops ws q) : ∀ {s s' : State} {f : Flags}, p.Now name P E S s s' f → ∀ {o : Option (State × Flags)}, Control.Op.Run W ops (s, f) o →
      Matches name P E S q s' ws o := by
  induction h with
  | nil => intro s s' f hi o he; cases he; exact ⟨s', .done, hi⟩
  | cons h1 _ ih =>
    intro s s' f hi o he
    rcases he with ⟨rfl, he⟩ | ⟨⟨t, f'⟩, he, h2⟩
    · obtain ⟨t', e, h3⟩ := h1.ok hP hF hR hN hi he; exact ⟨t', e, ev_stop h3⟩
    · obtain ⟨t', h3, h4⟩ := h1.ok hP hF hR hN hi he
      have h5 := ih h4 h2
      cases o with
      | none => obtain ⟨u, e, h5⟩ := h5; exact ⟨u, e, ev_app h3 h5⟩
      | some y => obtain ⟨u, h5, h6⟩ := h5; exact ⟨u, ev_app h3 h5, h6⟩

/-- **What a script with branches can do, the statements written for it can do.**

題名: 分岐のあるスクリプトがしうることは、条件を変数に入れて書いた文の並びもしうる。成功して終わるなら同じ結果で成功し、失敗しうるなら失敗しうる

変数:
* `R` — 書かれた文と条件の、読んだもの
* `W` — 文と条件がすること
* `name` — 条件の変数の名前
* `P` — 条件の変数と、条件の下で宣言する変数の名前であること
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `r` — 分岐のあるスクリプト
* `ops` — 分岐の無い並び
* `k` — 次に使える番号
* `ws` — 並びの要素ごとに書いた文の、読んだもの
* `p` — 始まりに分かっていること
* `q` — 終わりに分かっていること
* `s` — 始まりの状態 -/
theorem written_permits (hR : R.Does E S W) (hF : ∀ i, P (name i) = true) (hN : ∀ i j, name i = name j → i = j) {r : Flow α} {ops : List (Control.Op α)} {k : Nat}
    (hr : r.flat none 0 = .ok (ops, k)) {ws : List (Meaning × VarTypes × Original)} (h : Control.Op.All R name P p ops ws q) (hp : p.flags = [])
    (hs : ∀ n, P n = true → s.lookup n = none) (hv : s.Settled p.vars) (ht : ∀ t ∈ p.tables, t.Ready E S s) :
    (∀ t, r.Ends W s (.on t) → ∃ t', Original.Ev E S s ws (t', none) ∧ t.More P E S t') ∧
      ∀ t, r.Ends W s (.fail t) → ∃ t' e, Original.Ev E S s ws (t', some e) := by
  obtain ⟨h1, h2⟩ := Control.flat_ok (W := W) hr s fun _ => false
  have hi : p.Now name P E S s s fun _ => false :=
    ⟨fun _ => .inl rfl, fun i => hs _ (hF i), fun n hn _ => hs n hn, fun i h => (by rw [hp] at h; cases h), hv, ht⟩
  refine ⟨fun t he => ?_, fun t he => h.ok hP hF hR hN hi (h2.2 ⟨t, he⟩)⟩
  obtain ⟨f', he⟩ := (h1 t).2 he
  obtain ⟨t', h3, h4⟩ := h.ok hP hF hR hN hi he
  exact ⟨t', h3, h4.more⟩

end

end Flowtract.GoogleSql.Tree

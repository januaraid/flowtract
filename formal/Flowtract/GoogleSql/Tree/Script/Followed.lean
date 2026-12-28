import Flowtract.GoogleSql.Tree.Script.Control
import Flowtract.GoogleSql.Tree.Script.Aim
import Flowtract.GoogleSql.Tree.Script.Undone
import Flowtract.GoogleSql.Tree.Script.WiderStep
import Flowtract.GoogleSql.Tree.Script.Wears
import Flowtract.GoogleSql.Tree.Script.Rights

/-!
# Flowtract.GoogleSql.Tree.Script.Followed — a whole script with IF, and the statements written for it

`Control.flat_permits` is about statements that are abstract, `Aim.permits` and `when_open` are about one statement each. Here they are put together:
whatever a script with branches can do, the list of statements can do that has a variable for every condition (`written_permits`). The script knows none of these
variables, so its states and those of the list differ (`State.More`): the list also holds the variables of the conditions, a variable declared in a branch that is not
taken (it is NULL there), and the rows of a table that a branch that is not taken would have changed, written as they were.

What the statements do is a `Control.World` with `Parts.Does`. It may have no outcome in a state, as a condition has none that reads a variable without a value; there is
one for every script, `Parts.exactly`.

What is asked of the list is said by `Control.Op.For`, statement by statement. It is about the statements as they were read.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Row)
open Control (Flow World Flags Out opened marked Reach follow)

/-! ## The script -/

/-- 意味: 分岐のあるスクリプトの、文と条件の、読んだもの。`meaning` は、使う関数の意味、`vars` は、読める変数、`stmt` は文、`cond` は、条件の式。`read` は、読んだものであること。
必ず RAISE に行き着く分岐の中の文は、並びに書かないので、読まない。 -/
structure Parts (α : Type) where
  read : α → Prop
  meaning : α → Meaning
  vars : α → VarTypes
  stmt : α → Original
  cond : α → Expr

/-- 意味: 読んだ文と条件が `W` のとおりにすることは、読んだ文と式の結果であること。`E` は、テーブルが前からあるか、`S` は、前の内容。文と条件のそれぞれの始まる前に、`G` の許す行が消えていてよい。 -/
structure Parts.Does {α : Type} (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → String → List Value → Prop) (W : World α State) : Prop where
  on : ∀ a s t, R.read a → W.step a s (.on t) → ∃ u, s.Worn (G (R.meaning a)) u ∧ Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) u (R.stmt a) (.ok t)
  fail : ∀ a s t, R.read a → W.step a s (.fail t) → ∃ u e, s.Worn (G (R.meaning a)) u ∧ Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) u (R.stmt a) (.error e)
  test : ∀ c s b t, R.read c → W.test c s b t → s.Worn (G (R.meaning c)) t ∧
    ∃ r, Expr.Ev ((R.meaning c).reading (t.values (R.vars c))) (.mk (t.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r ∧ tested r = b

/-- 意味: 読んだ文と条件が、読んだとおりにすることだけをする動作。文の結果は、その文に許される結果、条件の値は、その式に許される値である。結果の無い状態では、何もしない。
`E` は、テーブルが前からあるか、`S` は、前の内容、`G` は、文と条件の始まる前に消えていてよい行。 -/
def Parts.exactly {α : Type} (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → String → List Value → Prop) : World α State where
  step a s o := match o with
    | .on t => ∃ u, s.Worn (G (R.meaning a)) u ∧ Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) u (R.stmt a) (.ok t)
    | .fail t => s.Worn (G (R.meaning a)) t ∧ ∃ e, Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) t (R.stmt a) (.error e)
  test c s b t := s.Worn (G (R.meaning c)) t ∧ ∃ r, Expr.Ev ((R.meaning c).reading (t.values (R.vars c))) (.mk (t.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r ∧ tested r = b

/-- **What the statements do, and nothing else, is a behaviour that `Parts.Does` accepts**, whatever the script is: also where a condition is a variable, which has no value in
some states. So a theorem with the premise `R.Does E S G W` speaks about every script, and about all that its statements can do.
Rows can go before every statement and before every condition; the state behind a condition is the one in which it was computed, so the rows are gone for its branch too.
Two statements with the same meaning share one set of rows `G`.

題名: 読んだ文と条件に許されることだけをし、許されることはどれもする動作は、どのスクリプトにもあり、読んだとおりの動作として認められる

変数:
* `R` — 書かれた文と条件の、読んだもの
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `G` — 文と条件の始まる前に、消えていてよい行 -/
theorem Parts.exactly_does {α : Type} (R : Parts α) (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → String → List Value → Prop) : R.Does E S G (R.exactly E S G) ∧
    (∀ a s u t, s.Worn (G (R.meaning a)) u → Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) u (R.stmt a) (.ok t) → (R.exactly E S G).step a s (.on t)) ∧
    (∀ a s u e, s.Worn (G (R.meaning a)) u → Original.Step (R.meaning a) (R.vars a) E (S (R.meaning a)) u (R.stmt a) (.error e) → (R.exactly E S G).step a s (.fail u)) ∧
    ∀ c s t r, s.Worn (G (R.meaning c)) t → Expr.Ev ((R.meaning c).reading (t.values (R.vars c))) (.mk (t.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r →
      (R.exactly E S G).test c s (tested r) t :=
  ⟨⟨fun _ _ _ _ h => h, fun _ _ t _ ⟨h1, e, h2⟩ => ⟨t, e, h1, h2⟩, fun _ _ _ _ _ h => h⟩, fun _ _ u _ h1 h2 => ⟨u, h1, h2⟩, fun _ _ _ e h1 h2 => ⟨h1, e, h2⟩, fun _ _ _ r h1 h => ⟨h1, r, h, rfl⟩⟩

/-! ## What is known between two statements -/

/-- 意味: 並びの途中で、テーブルについて分かっていること。`fits` は、あることと、行の型が合うことが分かっているテーブル、`absent` は、無いことが分かっているテーブルの名前。 -/
structure KnownTables where
  fits : List Target := []
  absent : List String := []

/-- 意味: 並びの途中で分かっていること。`flags` は、値の入った条件の変数の番号、`vars` は、値を持つ変数、`made` は、条件の下で宣言する変数のうち、もう値が入っているか
もしれないもの、`tables` は、テーブルについて分かっていること。 -/
structure Place where
  flags : List Nat
  vars : VarTypes
  made : List String
  tables : KnownTables

/-- 意味: テーブル `t` があり、中の行が、もう一度書き込んでも変わらないこと。 -/
def Target.Ready (E : String → Option Bool) (S : Meaning → Tables) (st : State) (t : Target) : Prop := t.Sound ∧ ∃ K : List (List Value),
  (st.lookup t.name = some (some K) ∨ (st.lookup t.name = none ∧ E t.name = some true ∧ ∀ M r, S M t.name r ↔ r = .ok (K.map store))) ∧
  ∀ r ∈ K, r.length = t.cols.length ∧ Row.write r t.types = some r

/-- 意味: 状態 `st` で、`k` の言うとおりであること。`k.fits` のテーブルがあり、行の型が合う。`k.absent` のテーブルは、スクリプトが消したか、スクリプトの前に無く、まだ作っていない。 -/
def KnownTables.Hold (E : String → Option Bool) (S : Meaning → Tables) (st : State) (k : KnownTables) : Prop :=
  (∀ t ∈ k.fits, t.Ready E S st) ∧ ∀ n ∈ k.absent, st.lookup n = some none ∨ (st.lookup n = none ∧ E n = some false)

/-- 意味: 状態 `st` で、変数 `n` が 1 つの値を持ち、それが TRUE かどうかが `b` であること。TRUE でなければ、FALSE か NULL である。NULL は、条件を計算しない道で残る。 -/
def Marks (st : State) (n : String) (b : Bool) : Prop := st.lookup n = some (some [[some (.bool b)]]) ∨ (b = false ∧ st.lookup n = some (some [[none]]))

/-- 意味: スクリプトの状態 `s` と、作った並びの状態 `s'` の関係。`f` は、条件の変数の値、`name` は、条件の変数の名前、`P` は、条件の変数と、条件の下で宣言する変数の名前であること。 -/
structure Place.Now (name : Nat → String) (P : String → Bool) (E : String → Option Bool) (S : Meaning → Tables) (p : Place) (s s' : State) (f : Flags) : Prop where
  more : s.More P E S s'
  own : ∀ i, s.lookup (name i) = none
  fresh : ∀ n, P n = true → n ∉ p.made → s.lookup n = none
  flag : ∀ i ∈ p.flags, Marks s' (name i) (f i)
  settled : s'.Settled p.vars
  ready : p.tables.Hold E S s'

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

/-- 意味: 文が、テーブル `t` の列で作る `CREATE TABLE IF NOT EXISTS` であること。前からあれば、何もしない。 -/
def Command.Keeps (t : Target) : Command → Prop
  | .create n .keep _ q => n = t.name ∧ q.types = t.types ∧ q.output.length = t.cols.length
  | .empty n .keep _ _ => n = t.name
  | _ => False

/-- 意味: 文が、条件無しに消すテーブルの名前。 -/
def Original.drops : Original → List String
  | .other (.drop n _) => [n]
  | _ => []

/-- 意味: 文 `w` の後に、テーブル `t` があり、行の型が合うと分かること。`CREATE TABLE IF NOT EXISTS` の後では、`t` が前からあって行の型が合うか、前に無いことが、分かっている。 -/
def Original.Readies (before : KnownTables) (w : Original) (t : Target) : Prop := t.Sound ∧ match w with
  | .set a | .setIf _ a => t ∈ before.fits ∧ t.name ∉ a.tables
  | .other c => (t ∈ before.fits ∧ t.name ∉ c.writes ∧ t.name ∉ c.dropped) ∨ c.Writes t ∨ (c.Keeps t ∧ (t ∈ before.fits ∨ t.name ∈ before.absent))

/-- 意味: 文 `w` の前に分かっていることが `p` のとき、後に `vars` と `tables` が分かること。`τ` は、文が読める変数。 -/
structure Original.Goes (p : Place) (τ : VarTypes) (w : Original) (vars : VarTypes) (tables : KnownTables) : Prop where
  sees : τ.Within p.vars
  holds : w.Holds
  known : w.Known p.vars
  leaves : w.Leaves p.vars vars
  readies : ∀ t ∈ tables.fits, w.Readies p.tables t
  absent : ∀ n ∈ tables.absent, n ∈ w.drops ∨ (n ∈ p.tables.absent ∧ n ∉ w.touches)

/-- 意味: NULL の定数であること。 -/
def Expr.isNull : Expr → Bool
  | .lit _ .null _ _ => true
  | _ => false

/-- 意味: 1 行だけの上で、NULL の定数だけを順に計算する走査であること。 -/
def Scan.nulls : Scan → Bool
  | .singleRow _ => true
  | .project _ cs i => cs.all (·.2.isNull) && i.nulls
  | _ => false

/-- 意味: `Scan.nulls` の走査の列のうち、NULL が入っているもの。 -/
def Scan.blanks : Scan → List ColId
  | .project h cs i => h.ids.filter fun c => decide (c ∈ cs.map (·.1.id) ∨ c ∈ i.blanks)
  | _ => []

/-- 意味: どの変数にも NULL を入れる代入であること。DEFAULT の無い DECLARE の文がこの形になる。 -/
structure Assign.Blank (a : Assign) : Prop where
  scan : a.scan.nulls = true
  values : ∀ e ∈ a.values, e.isNull = true ∨ ∃ c : Col, e = .col c false ∧ c.id ∈ a.scan.blanks
  cols : AllKept a.cols
  count : a.values.length = a.cols.length
  names : a.tables.length = a.cols.length

/-! ## What is asked of the list -/

/-- 意味: 条件の変数 `g` があれば、その値が分かっていること。 -/
def Guards (p : Place) (g : Option Nat) : Prop := ∀ i, g = some i → i ∈ p.flags

/-- 意味: 代入 `b` が、条件の下で宣言する変数だけに、まだ値の無いうちに、NULL を入れること。`P` は、そのような変数と条件の変数の名前。 -/
def Fresh (P : String → Bool) (p : Place) (b : Assign) : Prop := b.Blank ∧ ∀ n ∈ b.tables, P n = true ∧ n ∉ p.made

/-- 意味: 文 `w` を行わないとき、`p` に分かっていることから、`w` が変えるはずのものが、いまのまま残ると分かること。行を変える文では、テーブルが `p.tables.fits` にある。 -/
def Original.Stays (p : Place) : Original → Prop
  | .set a => a.tables.length = a.cols.length
  | .other (.dml t _) => t ∈ p.tables.fits
  | .other (.assert _) | .other (.query ..) => True
  | _ => False

/-- 意味: 文 `w` の前の `p` から後の `q` で、条件の変数が増えず、`w` が条件の変数に触れず、条件の下で宣言する変数に値を入れたなら `q.made` にあること。 -/
structure Original.Apart (name : Nat → String) (P : String → Bool) (p q : Place) (w : Original) : Prop where
  flags : ∀ i ∈ q.flags, i ∈ p.flags
  made : ∀ n ∈ p.made, n ∈ q.made
  own : match w with
    | .set a => ∀ n ∈ a.tables, (∀ i, n ≠ name i) ∧ (P n = true → n ∈ q.made)
    | .setIf .. => False
    | .other c => ∀ n ∈ c.writes ++ c.dropped, P n = false

/-- **What the statements must be that are written for one element of the list** (`Control.Op`). `p`, `q`: what is known before and after.

意味: 並びの要素 1 つのために書いた文の並びの、読んだ形。

* `plain` — 条件の無い文。書かれたままである
* `blank` — 条件の下で宣言する変数に、先に、いつも NULL を入れておく文。その後に、残りの文が続く
* `null` — 条件の下の、DEFAULT の無い DECLARE。いつも行う
* `gated` — 条件の下の文。書かれた文に、条件の変数を付けたものである。変数に入れる文では、変数が前から値を持ち、行を変える文では、テーブルがあると分かっている
* `ask`、`raise`、`flag` — 条件か RAISE のために書いた文
* `flagIf` — 条件の下の条件。2 つの変数に、先に NULL を入れておく -/
inductive Control.Op.For {α : Type} (R : Parts α) (name : Nat → String) (P : String → Bool) : Place → Control.Op α → List (Meaning × VarTypes × Original) → Place → Prop
  | skip {p a} : Control.Op.For R name P p (.skip a) [] p
  | plain {p a τ q} : R.read a → (R.vars a).More τ → (R.stmt a).Goes p τ q.vars q.tables → (R.stmt a).Apart name P p q →
      Control.Op.For R name P p (.run none a) [(R.meaning a, τ, R.stmt a)] q
  | blank {p op ws M τ b m q} : Fresh P p b → (∀ n ∈ b.tables, ∀ i, n ≠ name i) → (Original.set b).Goes p τ m.vars m.tables → (∀ i ∈ m.flags, i ∈ p.flags) →
      (∀ n ∈ p.made, n ∈ m.made) → Control.Op.For R name P m op ws q → Control.Op.For R name P p op ((M, τ, .set b) :: ws) q
  | null {p g a τ b q} : R.read a → R.stmt a = .set b → Fresh P p b → (R.vars a).More τ → (Original.set b).Goes p τ q.vars q.tables → (R.stmt a).Apart name P p q →
      Control.Op.For R name P p (.run (some g) a) [(R.meaning a, τ, .set b)] q
  | gated {p g a τ q} : R.read a → (R.stmt a).Stays p → g ∈ p.flags → (R.vars a).More τ →
      ((R.stmt a).under (name g)).Goes p τ q.vars q.tables → (R.stmt a).Apart name P p q →
      Control.Op.For R name P p (.run (some g) a) [(R.meaning a, τ, (R.stmt a).under (name g))] q
  | ask {p g c want τ q} {w : Original} : R.read c → w.aimed (.ask want) = some (R.cond c) → Truths (R.meaning c) → Guards p g → (R.vars c).More τ →
      (w.when (g.map name)).Goes p τ q.vars q.tables → (∀ i ∈ q.flags, i ∈ p.flags) → (∀ n ∈ p.made, n ∈ q.made) →
      Control.Op.For R name P p (.ask g c want) [(R.meaning c, τ, w.when (g.map name))] q
  | raise {p g a M τ e q} {w : Original} : w.aimed .raise = some e → Truths M → Guards p g →
      (w.when (g.map name)).Goes p τ q.vars q.tables → (∀ i ∈ q.flags, i ∈ p.flags) → (∀ n ∈ p.made, n ∈ q.made) →
      Control.Op.For R name P p (.raise g a) [(M, τ, w.when (g.map name))] q
  | flag {p k c τ a M τ' b e m q} : R.read c → (Original.set a).aimed .flag = some (R.cond c) → a.tables = [name k] → Truths (R.meaning c) → (R.vars c).More τ →
      (Original.set a).Goes p τ m.vars m.tables →
      (Original.set b).aimed (.otherwise (name k)) = some e → b.tables = [name (k + 1)] → Truths M → τ' (name k) = some boolTy → (Original.set b).Goes m τ' q.vars q.tables →
      k ∉ p.flags → k + 1 ∉ p.flags → (∀ i ∈ q.flags, i ∈ p.flags ∨ i = k ∨ i = k + 1) → (∀ n ∈ p.made, n ∈ q.made) →
      Control.Op.For R name P p (.flag none k c) [(R.meaning c, τ, .set a), (M, τ', .set b)] q
  | flagIf {p g k c M1 τ1 d1 τ a M2 τ2 d2 M τ' b e m1 m2 m3 q} : R.read c → g ∈ p.flags → d1.Blank → d1.tables = [name k] → (Original.set d1).Goes p τ1 m1.vars m1.tables →
      (Original.set a).aimed .flag = some (R.cond c) → a.tables = [name k] → Truths (R.meaning c) → (R.vars c).More τ → (Original.setIf (name g) a).Goes m1 τ m2.vars m2.tables →
      d2.Blank → d2.tables = [name (k + 1)] → (Original.set d2).Goes m2 τ2 m3.vars m3.tables →
      (Original.set b).aimed (.otherwise (name k)) = some e → b.tables = [name (k + 1)] → Truths M → τ' (name k) = some boolTy →
      (Original.setIf (name g) b).Goes m3 τ' q.vars q.tables →
      k ∉ p.flags → k + 1 ∉ p.flags → (∀ i ∈ q.flags, i ∈ p.flags ∨ i = k ∨ i = k + 1) → (∀ n ∈ p.made, n ∈ q.made) →
      Control.Op.For R name P p (.flag (some g) k c) [(M1, τ1, .set d1), (R.meaning c, τ, .setIf (name g) a), (M2, τ2, .set d2), (M, τ', .setIf (name g) b)] q

/-- 意味: 並びの要素ごとに、書いた文が `Control.Op.For` のとおりであること。`p` は始まりに、`q` は終わりに分かっていること。 -/
inductive Control.Op.All {α : Type} (R : Parts α) (name : Nat → String) (P : String → Bool) : Place → List (Control.Op α) → List (Meaning × VarTypes × Original) → Place → Prop
  | nil {p} : Control.Op.All R name P p [] [] p
  | cons {p m q op ops ws us} : Control.Op.For R name P p op ws m → Control.Op.All R name P m ops us q → Control.Op.All R name P p (op :: ops) (ws ++ us) q

variable {E : String → Option Bool} {S : Meaning → Tables} {G : Meaning → String → List Value → Prop} {P : String → Bool} {name : Nat → String}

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
    | shut _ _ hk h =>
      cases c with
      | dml u d =>
        obtain ⟨_, hc, ht, _⟩ := hr
        cases hk
        cases h with
        | cons h h' =>
          cases h'
          exact ⟨_, rfl, by rw [← ht, ← hc]; exact put_fits h fun _ h => by simpa [Target.all] using stmt_len h⟩
      | gated => cases hk
      | create | empty => cases hk
      | _ => cases hr
  | _ => cases hr

/-- What a CREATE TABLE IF NOT EXISTS writes where it makes the table. -/
theorem command_keeps {M : Meaning} {T : Tables} {c : Command} {rs : List (List (List Value))} (h : Command.Ev M T c (.ok rs)) {t : Target} (hr : c.Keeps t) :
    c.writes = [t.name] ∧ ∃ K, rs = [K] ∧ ∀ r ∈ K, r.length = t.cols.length ∧ Row.write r t.types = some r := by
  unfold Command.Keeps at hr
  split at hr
  · obtain ⟨rfl, ht, hq⟩ := hr
    cases h with
    | create h => exact ⟨rfl, _, rfl, by rw [← ht, ← hq]; exact put_fits h fun _ => stmt_len⟩
  · cases h; exact ⟨congrArg (· :: []) hr, _, rfl, by simp⟩
  · exact hr.elim

/-! ### What stays known -/

theorem Command.Writes.names {t : Target} : ∀ {c : Command}, c.Writes t → c.writes = [t.name] ∧ ∀ n p, c.creates ≠ some (n, .keep, p)
  | .dml .., h => ⟨by rw [Command.writes, h.1], nofun⟩
  | .create .., h => ⟨by rw [Command.writes, h.1], fun _ _ e => by cases e; exact h.2.1 rfl⟩
  | .empty .., h => ⟨by rw [Command.writes, h.1], fun _ _ e => by cases e; exact h.2 rfl⟩
  | .gated _ c, h => ⟨(Command.Writes.names (c := c) h).1, nofun⟩
  | .drop .., h | .set .., h | .assert _, h | .query .., h => h.elim

theorem Target.Ready.same {st st' : State} {t : Target} (h : t.Ready E S st) (e : st'.lookup t.name = st.lookup t.name) : t.Ready E S st' := by
  obtain ⟨h1, K, h2, h3⟩ := h; exact ⟨h1, K, by rw [e]; exact h2, h3⟩

/-- A table that was dropped is not there. -/
theorem gone_after {M : Meaning} {τ : VarTypes} {w : Original} {st st' : State} (he : Original.Step M τ E (S M) st w (.ok st')) {n : String} (hn : n ∈ w.drops) :
    st'.lookup n = some none ∨ (st'.lookup n = none ∧ E n = some false) := by
  unfold Original.drops at hn
  split at hn
  · cases List.mem_singleton.1 hn
    cases he with
    | other he =>
      cases he with
      | run h => exact h.elim
      | keep h => cases h
      | drop => exact .inl (by simp)
  · cases hn

theorem Original.Goes.keeps {p : Place} {M : Meaning} {τ vars : VarTypes} {tables : KnownTables} {w : Original} {st st' : State} (h : w.Goes p τ vars tables)
    (hs : st.Settled p.vars) (hr : p.tables.Hold E S st) (he : Original.Step M τ E (S M) st w (.ok st')) :
    st'.Settled vars ∧ tables.Hold E S st' := by
  refine ⟨Original.Step.settled hs h.holds h.known he h.leaves, fun t ht => ?_, fun n hn => (h.absent n hn).elim (gone_after he) fun h1 => ?_⟩
  rotate_left
  · rw [step_untouched he h1.2]; exact hr.2 n h1.1
  obtain ⟨h1, h2⟩ := h.readies t ht
  cases he with
  | set | setShut => exact (hr.1 t h2.1).same (by rw [lookup_app, lookup_miss h2.2]; rfl)
  | setOpen _ _ he => cases he with | set => exact (hr.1 t h2.1).same (by rw [lookup_app, lookup_miss h2.2]; rfl)
  | @other c _ he =>
    have stays : (t ∈ p.tables.fits ∧ t.name ∉ c.writes ∧ t.name ∉ c.dropped) → t.Ready E S st' := by
      rintro ⟨h3, h4, h5⟩
      refine (hr.1 t h3).same ?_
      cases he with
      | run => rw [lookup_app, lookup_miss h4]; rfl
      | keep => rfl
      | drop => simp only [Command.dropped, List.mem_singleton] at h5; rw [List.lookup_cons, beq_eq_false_iff_ne.2 h5]
    rcases h2 with h2 | h2 | ⟨h2, h3⟩
    · exact stays h2
    rotate_left
    · cases he with
      | run _ h5 =>
        obtain ⟨h4, K, rfl, h6⟩ := command_keeps h5 h2
        exact ⟨h1, K, .inl (by rw [h4]; simp), h6⟩
      | @keep _ n q hc hb =>
        have hn : n = t.name := by
          unfold Command.Keeps at h2
          split at h2 <;> first | exact h2.elim | (cases hc; first | exact h2.1 | exact h2)
        subst hn
        rcases h3 with h3 | h3
        · exact hr.1 t h3
        · refine absurd ?_ hb
          unfold State.has
          rcases hr.2 _ h3 with h4 | ⟨h4, h5⟩
          · rw [h4]; rfl
          · rw [h4, h5]; rfl
      | drop => cases h2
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

theorem isTrue_of {st : State} {n : String} {b : Bool} (h : Marks st n b) : st.isTrue n = b := by
  unfold State.isTrue
  rcases h with h | ⟨rfl, h⟩ <;> rw [h]

theorem Marks.same {st st' : State} {n : String} {b : Bool} (h : Marks st n b) (e : st'.lookup n = st.lookup n) : Marks st' n b := by
  unfold Marks; rw [e]; exact h

/-- The rows of the variable of a condition, and whether a statement behind it is run. -/
theorem Marks.rows {st : State} {n : String} {b : Bool} (h : Marks st n b) (T : Tables) : ∃ l, st.tables T n (.ok l) ∧ (Opened l ↔ b = true) := by
  unfold State.tables
  rcases h with h | ⟨rfl, h⟩
  · exact ⟨_, by rw [h], by unfold Opened store; cases b <;> simp⟩
  · exact ⟨_, by rw [h], by unfold Opened store; simp⟩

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

theorem null_ev {M : Meaning} {x : Ctx} {o r : Asn} {e : Expr} (h : e.isNull = true) : Expr.Ev M x o r e (.ok none) := by
  unfold Expr.isNull at h
  split at h
  · exact .lit rfl
  · cases h

/-- A scan of NULLs has one row, and what it gives there is NULL. -/
theorem nulls_one {M : Meaning} {x : Ctx} {o : Asn} : ∀ {s : Scan}, s.nulls = true → ∃ r, Scan.Ev M x o s (.ok [r]) ∧ ∀ c ∈ s.blanks, r c = some none
  | .singleRow _, _ => ⟨_, .singleRow, by simp [Scan.blanks]⟩
  | .project h cs i, hs => by
    simp only [Scan.nulls, Bool.and_eq_true, List.all_eq_true] at hs
    obtain ⟨r, h1, h2⟩ := nulls_one (M := M) (x := x) (o := o) hs.2
    refine ⟨_, .project h1 (.cons (nulls_ev fun e he => ?_) .nil) (delivered_self _ _), fun c hc => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      exact null_ev (hs.1 c hc)
    · obtain ⟨h3, h4⟩ := List.mem_filter.1 hc
      have h4 := of_decide_eq_true h4
      unfold Asn.only Asn.with
      rw [ite_eq_left h3]
      by_cases h5 : c ∈ cs.map (·.1.id)
      · have := of_blanks h5
        rw [List.length_map] at this ⊢
        rw [this]; rfl
      · rw [of_absent h5]; exact h2 c (h4.resolve_left h5)

/-- A row of columns that are all NULL. -/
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
theorem blank_step {M : Meaning} {τ : VarTypes} {T : Tables} {st : State} {a : Assign} (ha : a.Blank) :
    Original.Step M τ E T st (.set a) (.ok ((a.tables.zip ((List.replicate a.cols.length (none : Value)).map fun v => some [[v]])) ++ st)) := by
  obtain ⟨h1, h3, h4, h5, _⟩ := ha
  obtain ⟨r, h8, h9⟩ := nulls_one (M := M.reading (st.values τ)) (x := .mk (st.tables T) []) (o := .empty) h1
  have hz : (a.cols.zip a.values).map (·.1) = a.cols := by rw [List.map_fst_zip]; omega
  obtain ⟨r', h10, h11⟩ := null_project (cs := a.cols.zip a.values) h8 (by rw [hz]; exact h4) fun c hc => by
    rcases h3 c.2 (List.of_mem_zip hc).2 with e | ⟨d, e, hd⟩
    · exact null_ev e
    · rw [e]; exact .col (h9 _ hd)
  rw [hz] at h10
  have h12 : r'.vals (a.cols.map (·.id)) = some (List.replicate a.cols.length none) := by
    have : ∀ c ∈ a.cols, r' c.id = some none := fun c hc => by
      rw [← hz] at hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc; exact h11 d hd
    clear h10 h11 hz h4 h5 h3
    unfold Asn.vals
    generalize a.cols = l at this
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, List.mapM_cons, this c List.mem_cons_self, ih fun c hc => this c (List.mem_cons_of_mem _ hc)]; rfl
  have h13 : List.zipWith heldAs (a.cols.map (·.type)) (List.replicate a.cols.length none) = List.replicate a.cols.length none := by
    clear h12 h10 h11 hz h4 h5 h3
    induction a.cols with
    | nil => rfl
    | cons c l ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, List.zipWith_cons_cons, heldAs_none, ih]
  refine .set (vs := List.replicate a.cols.length none) (.rows h10 (vs := [List.replicate a.cols.length none]) ?_ (.refl _)) (restAll_same _ _) ?_
  · simp [Assign.query, Function.comp_def, h12]
  · rw [h13]
    have := held_nulls (a.cols.map (·.type))
    rw [List.length_map] at this
    rw [← this]; congr 1
    unfold Assign.held Stmt.types; simp [List.filterMap_map, Function.comp_def, heldCol]

/-! ### The variables of a condition -/

theorem flag_value {τ : VarTypes} {st : State} {n : String} {b : Bool} (ht : τ n = some boolTy) (h : st.lookup n = some (some [[some (.bool b)]])) :
    st.values τ n = some (boolTy, some (.bool b)) := by
  exact held_values ht h

/-- 意味: 名前が `n` だけの、NULL を入れる代入の後の状態。 -/
theorem blank_one {M : Meaning} {τ : VarTypes} {T : Tables} {st : State} {a : Assign} {n : String} (ha : a.Blank) (hn : a.tables = [n]) :
    Original.Step M τ E T st (.set a) (.ok ((n, some [[none]]) :: st)) := by
  have h := blank_step (M := M) (τ := τ) (E := E) (T := T) (st := st) ha
  have h1 := ha.names
  rw [hn] at h h1
  rw [← h1] at h
  exact h

theorem shut_one {M : Meaning} {τ : VarTypes} {T : Tables} {st : State} {a : Assign} {f n : String} {l : List Stored} {v : Option (List (List Value))} (h1 : st.tables T f (.ok l))
    (h2 : ¬ Opened l) (hn : a.tables = [n]) (h : st.lookup n = some v) : Original.Step M τ E T st (.setIf f a) (.ok ((n, v) :: st)) := by
  have := Original.Step.setShut (M := M) (τ := τ) (E := E) (a := a) h1 h2 (vs := [v]) (by rw [hn, List.mapM_cons, h]; rfl)
  rwa [hn] at this

/-! ### One element of the list -/

section
variable {α : Type} {R : Parts α} {W : World α State} {p q : Place} {s s' : State} {f : Flags}

theorem one_step {M : Meaning} {τ : VarTypes} {w : Original} {st st' : State} (h : Original.Step M τ E (S M) st w (.ok st')) :
    Original.Wears E S G st [(M, τ, w)] (st', none) := .next .refl h .done

theorem one_lost {M : Meaning} {τ : VarTypes} {w : Original} {st st0 st' : State} (hg : st.Worn (G M) st0) (h : Original.Step M τ E (S M) st0 w (.ok st')) :
    Original.Wears E S G st [(M, τ, w)] (st', none) := .next hg h .done

/-- The same values for the variables, if the lookups are the same. -/
theorem lookup_front {n : String} {K : Option (List (List Value))} {st : State} (h : st.lookup n = some K) (m : String) : ((n, K) :: st : State).lookup m = st.lookup m := by
  rw [List.lookup_cons]; split
  · rename_i e; rw [beq_iff_eq.1 e, h]
  · rfl

/-- 意味: 並びの要素 1 つの結果 `o` に対して、書いた文が同じ結果で終わりうること。成功なら、後の状態の関係も保たれる。 -/
def Matches (name : Nat → String) (P : String → Bool) (E : String → Option Bool) (S : Meaning → Tables) (G : Meaning → String → List Value → Prop) (q : Place) (s' : State)
    (ws : List (Meaning × VarTypes × Original)) : Option (State × Flags) → Prop
  | some (t, f') => ∃ t', Original.Wears E S G s' ws (t', none) ∧ q.Now name P E S t t' f'
  | none => ∃ t' e, Original.Wears E S G s' ws (t', some e)

/-- 意味: `vars` のどの変数の値も、`G` の許す行ではないこと。 -/
def VarTypes.Steady (G : Meaning → String → List Value → Prop) (vars : VarTypes) : Prop := ∀ n t, vars n = some t → ∀ M r, ¬ G M n r

/-- 意味: 文が値を入れる変数の名前。 -/
def Original.valued : Original → List String
  | .set a | .setIf _ a => a.tables
  | .other _ => []

/-- 意味: 並び `ws` が値を入れるどの変数の値も、`G` の許す行ではないこと。 -/
def SteadyValues (G : Meaning → String → List Value → Prop) (ws : List (Meaning × VarTypes × Original)) : Prop :=
  ∀ w ∈ ws.map (·.2.2), ∀ n ∈ w.valued, ∀ M r, ¬ G M n r

theorem Original.Goes.steady {τ vars : VarTypes} {w : Original} {tables : KnownTables} (h : w.Goes p τ vars tables) (hp : p.vars.Steady G) (hw : ∀ n ∈ w.valued, ∀ M r, ¬ G M n r) :
    vars.Steady G := fun n t hn => by
  have h1 := h.leaves n t hn
  cases w with
  | set a | setIf _ a =>
    rcases h1 with h1 | h1
    · exact hw n (List.of_mem_zip (mem_of_lookup h1)).1
    · exact hp n t h1.2
  | other => exact hp n t h1.2.2

/-- What is known stays known when rows are gone, but not the value of a variable. -/
theorem Place.Now.worn {g : String → List Value → Prop} {t : State} (h : p.Now name P E S s s' f) (hg : s.Worn g t) (hv : ∀ n ty, p.vars n = some ty → ∀ r, ¬ g n r) :
    ∃ t', s'.Worn g t' ∧ p.Now name P E S t t' f := by
  obtain ⟨t', h1, h2, h3⟩ := h.more.worn hg
  have none_same : ∀ {n}, s.lookup n = none → t.lookup n = s.lookup n := fun {n} e => (hg n).resolve_right fun ⟨_, _, h4, _⟩ => by rw [e] at h4; cases h4
  refine ⟨t', h1, h2, fun i => (none_same (h.own i)).trans (h.own i), fun n hn hm => (none_same (h.fresh n hn hm)).trans (h.fresh n hn hm),
    fun i hi => (h.flag i hi).same (h3 _ (none_same (h.own i))), fun n ty hn => ?_, fun u hu => ?_, fun n hn => ?_⟩
  · rw [h1.same (hv n ty hn)]; exact h.settled n ty hn
  · obtain ⟨h4, K, h5, h6⟩ := h.ready.1 u hu
    refine ⟨h4, ?_⟩
    rcases h1 u.name with e | ⟨rows, rows', e1, e2, _, gone, h7, _⟩
    · exact ⟨K, by rw [e]; exact h5, h6⟩
    · rcases h5 with h5 | ⟨h5, _⟩
      · rw [e1] at h5; cases h5
        exact ⟨rows', .inl e2, fun r hr => h6 r (h7.mem_iff.2 (List.mem_append_left _ hr))⟩
      · rw [e1] at h5; cases h5
  · rcases h1 n with e | ⟨_, _, e1, _⟩
    · rw [e]; exact h.ready.2 n hn
    · rcases h.ready.2 n hn with h5 | ⟨h5, _⟩ <;> rw [e1] at h5 <;> cases h5

variable (hP : ∀ M n r, P n = true → ¬ S M n r) (hF : ∀ i, P (name i) = true)
include hP

/-- A statement that is run. `w`: the statement with its condition. -/
theorem run_ok (hR : R.Does E S G W) {a : α} {τ : VarTypes} {w : Original} (hd : R.read a) (hi : p.Now name P E S s s' f) (ht : (R.vars a).More τ)
    (hG : p.vars.Steady G)
    (hw : ∀ {s s'}, p.Now name P E S s s' f → ∀ res, Original.Step (R.meaning a) τ E (S (R.meaning a)) s' (R.stmt a) res → Original.Step (R.meaning a) τ E (S (R.meaning a)) s' w res)
    (hg : w.Goes p τ q.vars q.tables) (ha : (R.stmt a).Apart name P p q) (hF : ∀ i, P (name i) = true) {o : Option State} (he : Reach (W.step a s) o) :
    Matches name P E S G q s' [(R.meaning a, τ, w)] (o.map fun s => (s, f)) := by
  have hc : match R.stmt a with | .set _ => True | .setIf .. => False | .other c => ∀ n ∈ c.writes ++ c.dropped, P n = false := by
    have := ha.own; split <;> simp_all
  obtain ⟨x, hx, rfl⟩ := he
  cases x with
  | fail u =>
    obtain ⟨u, e, hf, h1⟩ := hR.fail a s u hd hx
    obtain ⟨u', hf', hi⟩ := hi.worn hf fun n ty hn r => hG n ty hn _ r
    exact ⟨u', e, .stop hf' (hw hi _ ((Original.Step.wider (w := R.stmt a) (M := R.meaning a) hi.more hP ht hc).2 e h1))⟩
  | on u =>
    obtain ⟨s0, hf, hx⟩ := hR.on a s u hd hx
    obtain ⟨s0', hf', hi⟩ := hi.worn hf fun n ty hn r => hG n ty hn _ r
    clear hf
    generalize s0 = s at *
    have key := Original.Step.wider (w := R.stmt a) (M := R.meaning a) hi.more hP ht hc
    obtain ⟨l, rfl, h1, h2, h3⟩ := key.1 u hx
    have h4 := hw hi _ h1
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
      | setIf => rw [hs] at h7; exact h7.elim
      | other c =>
        rw [hs] at h7
        have h8 := h7 n (h3 c hs n hn)
        exact ⟨fun i e => by rw [e, hF i] at h8; exact Bool.noConfusion h8, fun h => by rw [h] at h8; cases h8⟩
    refine ⟨_, one_lost hf' h4, ?_⟩
    have now : q.Now name P E S (l ++ s) (l ++ s0') f := by
     refine ⟨hi.more.app l, fun i => ?_, fun n hn hm => ?_, fun i hq => ?_, h5, h6⟩
     · rw [lookup_app, hi.own i]
       cases hl : l.lookup (name i) with
       | none => rfl
       | some => exact absurd rfl ((own _ (by rw [hl]; nofun)).1 i)
     · rw [lookup_app, hi.fresh n hn fun h => hm (ha.made n h)]
       cases hl : l.lookup n with
       | none => rfl
       | some => exact absurd ((own _ (by rw [hl]; nofun)).2 hn) hm
     · cases hl : l.lookup (name i) with
       | none => exact (hi.flag i (ha.flags i hq)).same (by rw [lookup_app, hl]; rfl)
       | some => exact absurd rfl ((own _ (by rw [hl]; nofun)).1 i)
    exact now

omit hP in
/-- A statement that is not run, or that only looks. -/
theorem rest_ok {M : Meaning} {τ : VarTypes} {w : Original} {t : State} (hi : p.Now name P E S s s' f) (hw : Original.Step M τ E (S M) s' w (.ok t))
    (hg : w.Goes p τ q.vars q.tables) (hq : ∀ i ∈ q.flags, i ∈ p.flags) (hm : ∀ n ∈ p.made, n ∈ q.made)
    (hl : ∀ n, t.lookup n = s'.lookup n ∨ ((∀ i, n ≠ name i) ∧ ((s.lookup n = none ∧ P n = true) ∨
      (s.lookup n = none ∧ E n = some true ∧ ∃ rows, t.lookup n = some (some rows) ∧ ∀ M r, S M n r ↔ r = .ok (rows.map store))))) :
    Matches name P E S G q s' [(M, τ, w)] (some (s, f)) := by
  obtain ⟨h5, h6⟩ := hg.keeps hi.settled hi.ready hw
  refine ⟨t, one_step hw, hi.more.put fun n => (hl n).imp_right (·.2), hi.own, fun n hn h => hi.fresh n hn fun h1 => h (hm n h1), fun i hi' => ?_, h5, h6⟩
  rcases hl (name i) with e | ⟨e, _⟩
  · exact (hi.flag i (hq i hi')).same e
  · exact absurd rfl (e i)

theorem test_more {c : α} {τ : VarTypes} (hi : s.More P E S s') (ht : (R.vars c).More τ) {b : Option Bool}
    (h : ∃ r, Expr.Ev ((R.meaning c).reading (s.values (R.vars c))) (.mk (s.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r ∧ tested r = b) :
    ∃ r, Expr.Ev ((R.meaning c).reading (s'.values τ)) (.mk (s'.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r ∧ tested r = b := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, h1.wider (hi.reading ht _) (.mk (fun _ => .mk (s'.tables (S (R.meaning c))) []) (fun _ _ => hi.tables hP _) nofun nofun), h2⟩

theorem test_ok (hR : R.Does E S G W) {c : α} {τ : VarTypes} (hd : R.read c) (hi : p.Now name P E S s s' f) (ht : (R.vars c).More τ) (hG : p.vars.Steady G) {b : Option Bool} {t : State} (h : W.test c s b t) :
    ∃ t', s'.Worn (G (R.meaning c)) t' ∧ p.Now name P E S t t' f ∧
      ∃ r, Expr.Ev ((R.meaning c).reading (t'.values τ)) (.mk (t'.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r ∧ tested r = b :=
  let ⟨h1, h2⟩ := hR.test c s b t hd h
  let ⟨t', h3, h4⟩ := hi.worn h1 fun n ty hn r => hG n ty hn _ r
  ⟨t', h3, h4, test_more hP h4.more ht h2⟩

omit hP in
/-- A variable of a branch gets NULL before the branch is reached. -/
theorem blanked_ok {M : Meaning} {τ : VarTypes} {b : Assign} (hi : p.Now name P E S s s' f) (hb : Fresh P p b) (hn : ∀ n ∈ b.tables, ∀ i, n ≠ name i)
    (hg : (Original.set b).Goes p τ q.vars q.tables) (hq : ∀ i ∈ q.flags, i ∈ p.flags) (hm : ∀ n ∈ p.made, n ∈ q.made) :
    Matches name P E S G q s' [(M, τ, .set b)] (some (s, f)) := by
  refine rest_ok hi (blank_step hb.1) hg hq hm fun n => ?_
  by_cases h : n ∈ b.tables
  · exact .inr ⟨hn n h, .inl ⟨hi.fresh n (hb.2 n h).1 (hb.2 n h).2, (hb.2 n h).1⟩⟩
  · exact .inl (by rw [lookup_app, lookup_miss h]; rfl)

omit hP in
theorem Original.Stays.gates {w : Original} (h : w.Stays p) : w.gates = true := by
  unfold Original.Stays at h
  split at h <;> first | rfl | exact h.elim

omit hP in
/-- A statement that is not run: every table and every variable keeps its rows. -/
theorem shut_ok {M : Meaning} {τ : VarTypes} {w : Original} {g : Nat} (hi : p.Now name P E S s s' f) (hw : w.Stays p) (ho : f g = false) (hg : g ∈ p.flags)
    (hk : (w.under (name g)).Known p.vars) (ha : w.Apart name P p q) (hF : ∀ i, P (name i) = true) :
    ∃ t, Original.Step M τ E (S M) s' (w.under (name g)) (.ok t) ∧ ∀ n, t.lookup n = s'.lookup n ∨ ((∀ i, n ≠ name i) ∧ ((s.lookup n = none ∧ P n = true) ∨
      (s.lookup n = none ∧ E n = some true ∧ ∃ rows, t.lookup n = some (some rows) ∧ ∀ M r, S M n r ↔ r = .ok (rows.map store)))) := by
  obtain ⟨l, h1, h2⟩ := (hi.flag g hg).rows (S M)
  have h2 : ¬ Opened l := fun h => by rw [h2.1 h] at ho; cases ho
  unfold Original.Stays at hw
  split at hw
  · rename_i a
    have : ∀ {ns : List String}, (∀ n ∈ ns, ∃ v, s'.lookup n = some v) → ∃ vs, ns.mapM (fun n => s'.lookup n) = some vs := by
      intro ns
      induction ns with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons n ns ih =>
        intro h
        obtain ⟨v, h3⟩ := h n List.mem_cons_self
        obtain ⟨vs, h4⟩ := ih fun n hn => h n (List.mem_cons_of_mem _ hn)
        exact ⟨v :: vs, by rw [List.mapM_cons, h3, h4]; rfl⟩
    obtain ⟨vs, h3⟩ := this (ns := a.tables) fun n hn => by
      have hl : (a.tables.zip (a.cols.map (·.type))).map (·.1) = a.tables := by rw [List.map_fst_zip]; simp [hw]
      rw [← hl] at hn
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
      obtain ⟨v, h4, _⟩ := hi.settled _ _ (hk x hx)
      exact ⟨_, h4⟩
    exact ⟨_, .setShut h1 h2 h3, fun n => .inl (kept_lookup h3 n)⟩
  · rename_i t d
    obtain ⟨h7, K, h8, h9⟩ := hi.ready.1 t hw
    have h10 : ∀ r, s'.tables (S M) t.name r ↔ r = .ok (K.map store) := by
      intro r; unfold State.tables
      rcases h8 with h8 | ⟨h8, _, h11⟩
      · rw [h8]
      · rw [h8]; exact h11 _ r
    have h11 := all_of (M := M.reading (s'.values τ)) h7.types h7.nodup h10 h9
    refine ⟨(t.name, some K) :: s', .other (.run (c := .gated _ (.dml t d)) trivial (.shut h1 h2 rfl (.cons h11 .nil))), fun n => ?_⟩
    rcases h8 with h8 | ⟨h8, h13, h14⟩
    · exact .inl (lookup_front h8 n)
    · by_cases hn : n = t.name
      · subst hn
        have h15 : P t.name = false := ha.own _ (by simp [Command.writes])
        refine .inr ⟨fun i e => (by rw [e, hF i] at h15; exact Bool.noConfusion h15), .inr ⟨?_, h13, K, by simp, h14⟩⟩
        rcases hi.more t.name with e | ⟨e, _⟩ | ⟨e, _⟩
        · rw [← e, h8]
        · exact e
        · exact e
      · exact .inl (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 hn])
  · exact ⟨s', .other (.run (c := .gated _ (.assert _)) trivial (.shut h1 h2 rfl .nil)), fun _ => .inl rfl⟩
  · exact ⟨s', .other (.run (c := .gated _ (.query ..)) trivial (.shut h1 h2 rfl .nil)), fun _ => .inl rfl⟩
  · exact hw.elim

omit hP in
/-- What an element leaves are values of variables that the list or what was before it has set. -/
theorem Control.Op.For.steady {op : Control.Op α} {ws : List (Meaning × VarTypes × Original)} (h : Control.Op.For R name P p op ws q) :
    p.vars.Steady G → SteadyValues G ws → q.vars.Steady G := by
  induction h with
  | skip => exact fun h _ => h
  | plain _ _ h _ => exact fun hp hw => h.steady hp (hw _ (by simp))
  | blank _ _ h _ _ _ ih => exact fun hp hw => ih (h.steady hp (hw _ (by simp))) fun w h => hw w (List.mem_cons_of_mem _ h)
  | null _ _ _ _ h _ => exact fun hp hw => h.steady hp (hw _ (by simp))
  | gated _ _ _ _ h _ => exact fun hp hw => h.steady hp (hw _ (by simp))
  | ask _ _ _ _ _ h _ _ => exact fun hp hw => h.steady hp (hw _ (by simp))
  | raise _ _ _ h _ _ => exact fun hp hw => h.steady hp (hw _ (by simp))
  | flag _ _ _ _ _ h1 _ _ _ _ h2 => exact fun hp hw => h2.steady (h1.steady hp (hw _ (by simp))) (hw _ (by simp))
  | flagIf _ _ _ _ h1 _ _ _ _ h2 _ _ h3 _ _ _ _ h4 =>
    exact fun hp hw => h4.steady (h3.steady (h2.steady (h1.steady hp (hw _ (by simp))) (hw _ (by simp))) (hw _ (by simp))) (hw _ (by simp))

include hF in
/-- **One element of the list.** -/
theorem Control.Op.For.ok (hR : R.Does E S G W) (hN : ∀ i j, name i = name j → i = j) {op : Control.Op α} {ws : List (Meaning × VarTypes × Original)}
    (h : Control.Op.For R name P p op ws q) : p.vars.Steady G → SteadyValues G ws → ∀ {s'}, p.Now name P E S s s' f → ∀ {o : Option (State × Flags)}, op.Ends W (s, f) o → Matches name P E S G q s' ws o := by
  -- the variable of a condition
  have opens : ∀ {p : Place} {s s' : State} {M : Meaning} {τ : VarTypes} {w : Original} {g : Option Nat} {res}, p.Now name P E S s s' f → w.gates = true → Guards p g → opened f g = true →
      Original.Step M τ E (S M) s' w res → Original.Step M τ E (S M) s' (w.when (g.map name)) res := by
    intro p s s' M τ w g res hi hw hg ho h
    cases g with
    | none => exact h
    | some g =>
      obtain ⟨l, h1, h2⟩ := (hi.flag g (hg g rfl)).rows (S M)
      exact when_open hw h1 (h2.2 ho) h
  have shuts : ∀ {p : Place} {s s' : State} {M : Meaning} {τ : VarTypes} {x : Command} {g : Option Nat}, p.Now name P E S s s' f → x.kept = some [] → x.writes = [] → Guards p g →
      opened f g = false → Original.Step M τ E (S M) s' ((Original.other x).when (g.map name)) (.ok s') := by
    intro p s s' M τ x g hi hk hw hg ho
    cases g with
    | none => cases ho
    | some g =>
      obtain ⟨l, h1, h2⟩ := (hi.flag g (hg g rfl)).rows (S M)
      have := Original.Step.other (τ := τ) (E := E) (Step.Ev.run (M := M.reading (s'.values τ)) (E := E) (c := .gated (name g) x) trivial (.shut h1 (fun h => by rw [show f g = false from ho] at h2; cases h2.1 h) hk .nil))
      rwa [show (Command.gated (name g) x).writes = [] from hw] at this
  have looks : ∀ {a : Aim} {w : Original} {e : Expr}, w.aimed a = some e → (∀ y, w ≠ .set y) → ∃ q, w = .other (.assert q) := by
    intro a w e h hn
    unfold Original.aimed at h
    split at h <;> first | cases h; done | skip
    all_goals
      obtain ⟨_, h, _⟩ := Option.bind_eq_some_iff.1 h
      unfold Original.value? at h
      split at h
      · rename_i heq; cases heq <;> exact ⟨_, rfl⟩
      · rename_i heq; cases heq <;> exact absurd rfl (hn _)
      · cases h
  -- the two variables of a condition
  have apart : ∀ {k : Nat}, (name k == name (k + 1)) = false := beq_eq_false_iff_ne.2 fun e => absurd (hN _ _ e) (Nat.ne_of_lt (Nat.lt_succ_self _))
  have first : ∀ {k : Nat} {c : α} {τ : VarTypes} {a : Assign} {st : State} {r : Except Err Value} {v : Bool}, (Original.set a).aimed .flag = some (R.cond c) → a.tables = [name k] →
      Truths (R.meaning c) → Expr.Ev ((R.meaning c).reading (st.values τ)) (.mk (st.tables (S (R.meaning c))) []) .empty .empty (R.cond c) r → tested r = some v →
      Original.Step (R.meaning c) τ E (S (R.meaning c)) st (.set a) (.ok ((name k, some [[some (.bool v)]]) :: st)) := by
    intro k c τ a st r v h1 h2 h3 h4 h5
    obtain ⟨a', n, e1, e2, h⟩ := Aim.permits (E := E) (T := S (R.meaning c)) h3 h1 (f := st.isTrue) (out := some (some v)) nofun ⟨r, h4, by simp [h5]⟩
    cases e1; rw [h2] at e2; cases e2; exact h
  have second : ∀ {k : Nat} {M : Meaning} {T : Tables} {τ : VarTypes} {b : Assign} {st : State} {e : Expr} {v : Bool}, (Original.set b).aimed (.otherwise (name k)) = some e → b.tables = [name (k + 1)] →
      Truths M → τ (name k) = some boolTy → st.lookup (name k) = some (some [[some (.bool v)]]) →
      Original.Step M τ E T st (.set b) (.ok ((name (k + 1), some [[some (.bool !v)]]) :: st)) := by
    intro k M T τ b st e v h1 h2 h3 h4 h5
    obtain ⟨b', n, e1, e2, h⟩ := Aim.permits (E := E) (T := T) (st := st) (τ := τ) h3 h1 (f := st.isTrue) (out := some (some !v))
      (by intro n hn; cases List.mem_singleton.1 hn; rw [isTrue_of (.inl h5)]; exact flag_value h4 h5) (by show _ = _; rw [isTrue_of (.inl h5)])
    cases e1; rw [h2] at e2; cases e2; exact h
  have finish : ∀ {p q : Place} {s s' t : State} {k : Nat} {v w : Bool}, p.Now name P E S s s' f → k ∉ p.flags → k + 1 ∉ p.flags → (∀ i ∈ q.flags, i ∈ p.flags ∨ i = k ∨ i = k + 1) →
      (∀ n ∈ p.made, n ∈ q.made) → Marks t (name k) v → Marks t (name (k + 1)) w → (∀ n, n ≠ name k → n ≠ name (k + 1) → t.lookup n = s'.lookup n) → t.Settled q.vars →
      q.tables.Hold E S t → q.Now name P E S s t (marked f k v w) := by
    intro p q s s' t k v w hi h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨hi.more.put fun n => ?_, hi.own, fun n hn h => hi.fresh n hn fun h1 => h (h4 n h1), fun i hq => ?_, h8, h9⟩
    · by_cases e1 : n = name k
      · subst e1; exact .inr (.inl ⟨hi.own _, hF _⟩)
      by_cases e2 : n = name (k + 1)
      · subst e2; exact .inr (.inl ⟨hi.own _, hF _⟩)
      exact .inl (h7 n e1 e2)
    · by_cases e1 : i = k
      · subst e1; simpa [marked] using h5
      by_cases e2 : i = k + 1
      · subst e2; simpa [marked] using h6
      have := (hi.flag i ((h3 i hq).resolve_right fun h => h.elim e1 e2)).same (h7 _ (fun e => e1 (hN _ _ e)) fun e => e2 (hN _ _ e))
      simpa [marked, e1, e2] using this
  have same : ∀ {s s' : State} n, s'.lookup n = s'.lookup n ∨ ((∀ i, n ≠ name i) ∧ ((s.lookup n = none ∧ P n = true) ∨
      (s.lookup n = none ∧ E n = some true ∧ ∃ rows, s'.lookup n = some (some rows) ∧ ∀ M r, S M n r ↔ r = .ok (rows.map store)))) := fun _ => .inl rfl
  induction h with
  | skip => intro _ _ s' hi o he; cases he; exact ⟨s', .done, hi⟩
  | plain hd h1 h2 h3 =>
    intro hp hv s' hi o he
    simp only [Control.Op.Ends, opened] at he
    obtain ⟨t, he, rfl⟩ := he
    exact run_ok hP hR hd hi h1 hp (fun _ _ h => h) h2 h3 hF he
  | blank h1 h2 h3 h4 h5 _ ih =>
    intro hp hv s' hi o he
    obtain ⟨t, h6, h7⟩ := blanked_ok hi h1 h2 h3 h4 h5
    have := ih (h3.steady hp (hv _ (by simp))) (fun w h => hv w (List.mem_cons_of_mem _ h)) h7 he
    cases o with
    | none => obtain ⟨u, e, h8⟩ := this; exact ⟨u, e, wears_app h6 h8⟩
    | some => obtain ⟨u, h8, h9⟩ := this; exact ⟨u, wears_app h6 h8, h9⟩
  | @null p g a τ b _ hd h1 h2 h3 h4 h5 =>
    intro hp hv s' hi o he
    simp only [Control.Op.Ends, opened] at he
    cases ho : f g with
    | true =>
      rw [ho] at he
      obtain ⟨t, he, rfl⟩ := he
      exact run_ok hP hR hd hi h3 hp (fun _ _ h => h1 ▸ h) h4 h5 hF he
    | false =>
      rw [ho] at he; subst he
      have h6 := h5.own
      rw [h1] at h6
      exact blanked_ok hi h2 (fun n hn => (h6 n hn).1) h4 h5.flags h5.made
  | @gated p g a τ _ hd h1 h2 h3 h4 h5 =>
    intro hp hv s' hi o he
    simp only [Control.Op.Ends, opened] at he
    cases ho : f g with
    | true =>
      rw [ho] at he
      obtain ⟨t, he, rfl⟩ := he
      exact run_ok hP hR hd hi h3 hp (fun hi _ h => let ⟨l, h6, h7⟩ := (hi.flag g h2).rows (S (R.meaning a)); when_open h1.gates h6 (h7.2 ho) h) h4 h5 hF he
    | false =>
      rw [ho] at he; subst he
      obtain ⟨t, h6, h7⟩ := shut_ok (M := R.meaning a) (τ := τ) hi h1 ho h2 h4.known h5 hF
      exact rest_ok hi h6 h4 h5.flags h5.made h7
  | @ask p g c want τ w _ hd h1 h2 h3 h4 h5 h6 h7 =>
    intro hp hv s' hi o he
    obtain ⟨x, rfl⟩ := looks h1 (by rintro y rfl; cases h1)
    have key := fun (s' : State) out => Aim.permits (M := R.meaning c) (E := E) (T := S (R.meaning c)) (st := s') (τ := τ) h2 h1 (f := s'.isTrue) (out := out) nofun
    simp only [Aim.Wants, Aim.Needs] at key
    simp only [Control.Op.Ends] at he
    cases ho : opened f g with
    | false =>
      rw [ho] at he; subst he
      exact rest_ok hi (shuts hi rfl rfl h3 ho) h5 h6 h7 same
    | true =>
      rw [ho] at he
      rcases he with ⟨t, he, rfl⟩ | ⟨⟨b, t, hb, he⟩, rfl⟩
      · obtain ⟨t', hw, hi, r, h8, h9⟩ := test_ok hP hR hd hi h4 hp he
        obtain ⟨u, h10, h11⟩ := rest_ok (G := G) hi (opens hi rfl h3 ho (key t' (some none) ⟨r, h8, by simp [h9]⟩)) h5 h6 h7 same
        exact ⟨u, wears_after hw h10, h11⟩
      · obtain ⟨t', hw, hi, r, h8, h9⟩ := test_ok hP hR hd hi h4 hp he
        obtain ⟨d, h10⟩ := key t' none ⟨r, h8, by simp [h9, hb]⟩
        exact ⟨t', d, .stop hw (opens hi rfl h3 ho h10)⟩
  | @raise p g a M τ w e _ h1 h2 h3 h5 h6 h7 =>
    intro hp hv s' hi o he
    obtain ⟨x, rfl⟩ := looks h1 (by rintro y rfl; cases h1)
    simp only [Control.Op.Ends] at he
    cases ho : opened f g with
    | false =>
      rw [ho] at he; subst he
      exact rest_ok hi (shuts hi rfl rfl h3 ho) h5 h6 h7 same
    | true =>
      rw [ho] at he; subst he
      obtain ⟨d, h10⟩ := Aim.permits (M := M) (E := E) (T := S M) (st := s') (τ := τ) h2 h1 (f := s'.isTrue) (out := none) nofun rfl
      exact ⟨s', d, .stop .refl (opens hi rfl h3 ho h10)⟩
  | @flag p k c τ a M τ' b e m q hd h1 h2 h3 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15 h16 =>
    intro hp hv s' hi o he
    simp only [Control.Op.Ends, opened] at he
    rcases he with ⟨⟨t, he⟩, rfl⟩ | ⟨v, t, he, rfl⟩
    · obtain ⟨s', hw, hi, r, h17, h18⟩ := test_ok hP hR hd hi h5 hp he
      obtain ⟨d, h19⟩ := Aim.permits (E := E) (T := S (R.meaning c)) h3 h1 (f := s'.isTrue) (out := none) nofun ⟨r, h17, by simp [h18]⟩
      exact ⟨s', d, .stop hw h19⟩
    · obtain ⟨s', hw, hi, r, h17, h18⟩ := test_ok hP hR hd hi h5 hp he
      have h19 := first h1 h2 h3 h17 h18
      have h20 := second (T := S M) (st := (name k, some [[some (.bool v)]]) :: s') h7 h8 h9 h11 (v := v) (by simp)
      obtain ⟨h21, h22⟩ := h6.keeps hi.settled hi.ready h19
      obtain ⟨h23, h24⟩ := h12.keeps h21 h22 h20
      exact ⟨_, .next hw h19 (one_step h20), finish hi h13 h14 h15 h16 (.inl (by simp [List.lookup_cons, apart])) (.inl (by simp))
        (fun n e1 e2 => by simp [List.lookup_cons, beq_eq_false_iff_ne.2 e1, beq_eq_false_iff_ne.2 e2]) h23 h24⟩
  | @flagIf p g k c M1 τ1 d1 τ a M2 τ2 d2 M τ' b e m1 m2 m3 q hd hg b1 b2 b3 h1 h2 h3 h5 h6 c1 c2 c3 h7 h8 h9 h11 h12 h13 h14 h15 h16 =>
    intro hp hv s' hi o he
    have ng : name g ≠ name k := fun e => h13 (hN _ _ e ▸ hg)
    have ng' : name g ≠ name (k + 1) := fun e => h14 (hN _ _ e ▸ hg)
    have w1 := blank_one (M := M1) (τ := τ1) (E := E) (T := S M1) (st := s') b1 b2
    have mark : ∀ {s s'}, p.Now name P E S s s' f → Marks ((name k, some [[none]]) :: s') (name g) (f g) := fun hi => (hi.flag g hg).same (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 ng])
    -- the first variable has its NULL; then the condition is computed, perhaps on fewer rows
    have front : ∀ {t' : State}, s'.Worn (G (R.meaning c)) t' → State.Worn (G (R.meaning c)) ((name k, some [[none]]) :: s') ((name k, some [[none]]) :: t') := fun h n => by
      rw [List.lookup_cons, List.lookup_cons]; split
      · exact .inl rfl
      · exact h n
    simp only [Control.Op.Ends, opened] at he
    -- the second variable, whatever the first one is
    have rest : ∀ {s t' : State}, s'.Worn (G (R.meaning c)) t' → p.Now name P E S s t' f → ∀ {v w : Bool} {K : Option (List (List Value))},
        Original.Step (R.meaning c) τ E (S (R.meaning c)) ((name k, some [[none]]) :: t') (.setIf (name g) a) (.ok ((name k, K) :: (name k, some [[none]]) :: t')) → Marks ((name k, K) :: t') (name k) v → (f g = true → K = some [[some (.bool v)]] ∧ w = !v) → (f g = false → w = false) →
        Matches name P E S G q s' [(M1, τ1, .set d1), (R.meaning c, τ, .setIf (name g) a), (M2, τ2, .set d2), (M, τ', .setIf (name g) b)] (some (s, marked f k v w)) := by
      intro s t' hw hi v w K w2 mk ht hf
      obtain ⟨x1, y1⟩ := b3.keeps hi.settled hi.ready (blank_one (M := M1) (τ := τ1) (E := E) (T := S M1) (st := t') b1 b2)
      have mg1 := mark hi
      obtain ⟨x2, y2⟩ := h6.keeps x1 y1 w2
      have w3 := blank_one (M := M2) (τ := τ2) (E := E) (T := S M2) (st := (name k, K) :: (name k, some [[none]]) :: t') c1 c2
      obtain ⟨x3, y3⟩ := c3.keeps x2 y2 w3
      have mg3 : Marks ((name (k + 1), some [[none]]) :: (name k, K) :: (name k, some [[none]]) :: t') (name g) (f g) :=
        mg1.same (by simp [List.lookup_cons, beq_eq_false_iff_ne.2 ng, beq_eq_false_iff_ne.2 ng'])
      obtain ⟨l3, o3, o4⟩ := mg3.rows (S M)
      have mk' : ∀ {L}, Marks ((name (k + 1), L) :: (name (k + 1), some [[none]]) :: (name k, K) :: (name k, some [[none]]) :: t') (name k) v := fun {L} =>
        mk.same (by simp [List.lookup_cons, apart])
      have other : ∀ {L} n, n ≠ name k → n ≠ name (k + 1) →
          ((name (k + 1), L) :: (name (k + 1), some [[none]]) :: (name k, K) :: (name k, some [[none]]) :: t' : State).lookup n = t'.lookup n := fun n e1 e2 => by
        simp [List.lookup_cons, beq_eq_false_iff_ne.2 e1, beq_eq_false_iff_ne.2 e2]
      cases ho : f g with
      | true =>
        obtain ⟨rfl, rfl⟩ := ht ho
        have w4 := when_open (f := name g) rfl o3 (o4.2 ho) (second (T := S M) (v := v) (st := (name (k + 1), some [[none]]) :: (name k, some [[some (.bool v)]]) :: (name k, some [[none]]) :: t') h7 h8 h9 h11
          (by simp [List.lookup_cons, apart]))
        obtain ⟨x4, y4⟩ := h12.keeps x3 y3 w4
        exact ⟨_, .next .refl w1 (.next (front hw) w2 (.next .refl w3 (one_step w4))), finish hi h13 h14 h15 h16 mk' (.inl (by simp)) other x4 y4⟩
      | false =>
        cases hf ho
        have w4 := shut_one (M := M) (τ := τ') (E := E) o3 (fun h => by rw [o4.1 h] at ho; cases ho) h8 (v := some [[none]]) (by simp)
        obtain ⟨x4, y4⟩ := h12.keeps x3 y3 w4
        exact ⟨_, .next .refl w1 (.next (front hw) w2 (.next .refl w3 (one_step w4))), finish hi h13 h14 h15 h16 mk' (.inr ⟨rfl, by simp⟩) other x4 y4⟩
    cases ho : f g with
    | false =>
      rw [ho] at he; subst he
      obtain ⟨l1, o1, o2⟩ := (mark hi).rows (S (R.meaning c))
      exact rest .refl hi (shut_one o1 (fun h => by rw [o2.1 h] at ho; cases ho) h2 (v := some [[none]]) (by simp)) (.inr ⟨rfl, by simp⟩) (fun h => by rw [ho] at h; cases h) fun _ => rfl
    | true =>
      rw [ho] at he
      have more : ∀ {s s'}, p.Now name P E S s s' f → s.More P E S ((name k, some [[none]]) :: s') := fun hi => hi.more.put fun n => by
        by_cases e : n = name k
        · subst e; exact .inr (.inl ⟨hi.own _, hF _⟩)
        · exact .inl (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e])
      rcases he with ⟨⟨t, he⟩, rfl⟩ | ⟨v, t, he, rfl⟩
      · obtain ⟨e1, e2⟩ := hR.test c s none t hd he
        obtain ⟨t', hw, hi⟩ := hi.worn e1 fun n ty hn r => hp n ty hn _ r
        obtain ⟨l1, o1, o2⟩ := (mark hi).rows (S (R.meaning c))
        obtain ⟨r, h17, h18⟩ := test_more hP (more hi) h5 e2
        obtain ⟨d, h19⟩ := Aim.permits (E := E) (T := S (R.meaning c)) h3 h1 (f := t'.isTrue) (out := none) nofun ⟨r, h17, by simp [h18]⟩
        exact ⟨_, d, .next .refl w1 (.stop (front hw) (when_open (f := name g) rfl o1 (o2.2 ho) h19))⟩
      · obtain ⟨e1, e2⟩ := hR.test c s (some v) t hd he
        obtain ⟨t', hw, hi⟩ := hi.worn e1 fun n ty hn r => hp n ty hn _ r
        obtain ⟨l1, o1, o2⟩ := (mark hi).rows (S (R.meaning c))
        obtain ⟨r, h17, h18⟩ := test_more hP (more hi) h5 e2
        exact rest hw hi (when_open (f := name g) rfl o1 (o2.2 ho) (first h1 h2 h3 h17 h18)) (.inl (by simp)) (fun _ => ⟨rfl, rfl⟩) fun h => by rw [ho] at h; cases h

/-! ### The whole list -/

include hF in
theorem Control.Op.All.ok (hR : R.Does E S G W) (hN : ∀ i j, name i = name j → i = j) {ops : List (Control.Op α)} {ws : List (Meaning × VarTypes × Original)}
    (h : Control.Op.All R name P p ops ws q) : p.vars.Steady G → SteadyValues G ws → ∀ {s s' : State} {f : Flags}, p.Now name P E S s s' f → ∀ {o : Option (State × Flags)}, Control.Op.Run W ops (s, f) o →
      Matches name P E S G q s' ws o := by
  induction h with
  | nil => intro _ _ s s' f hi o he; cases he; exact ⟨s', .done, hi⟩
  | cons h1 _ ih =>
    intro hp hv s s' f hi o he
    rw [SteadyValues, List.map_append] at hv
    have v1 : SteadyValues G _ := fun w hw => hv w (List.mem_append_left _ hw)
    rcases he with ⟨rfl, he⟩ | ⟨⟨t, f'⟩, he, h2⟩
    · obtain ⟨t', e, h3⟩ := h1.ok hP hF hR hN hp v1 hi he; exact ⟨t', e, wears_stop h3⟩
    · obtain ⟨t', h3, h4⟩ := h1.ok hP hF hR hN hp v1 hi he
      have h5 := ih (h1.steady hp v1) (fun w hw => hv w (List.mem_append_right _ hw)) h4 h2
      cases o with
      | none => obtain ⟨u, e, h5⟩ := h5; exact ⟨u, e, wears_app h3 h5⟩
      | some y => obtain ⟨u, h5, h6⟩ := h5; exact ⟨u, wears_app h3 h5, h6⟩

/-- **What a script with branches can do, the statements written for it can do.**

題名: 分岐のあるスクリプトがしうることは、条件を変数に入れて書いた文の並びもしうる。成功して終わるなら同じ結果で成功し、失敗しうるなら失敗しうる

変数:
* `R` — 書かれた文と条件の、読んだもの
* `W` — 文と条件がすること
* `name` — 条件の変数の名前
* `P` — 条件の変数と、条件の下で宣言する変数の名前であること
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `G` — 文と条件の始まる前に、消えていてよい行。変数の値は、消えない
* `r` — 分岐のあるスクリプト
* `ops` — 分岐の無い並び
* `k` — 次に使える番号
* `ws` — 並びの要素ごとに書いた文の、読んだもの
* `p` — 始まりに分かっていること
* `q` — 終わりに分かっていること
* `s` — 始まりの状態 -/
theorem written_permits (hR : R.Does E S G W) (hF : ∀ i, P (name i) = true) (hN : ∀ i j, name i = name j → i = j) {r : Flow α} {ops : List (Control.Op α)} {k : Nat}
    (hr : r.flat none 0 = .ok (ops, k)) {ws : List (Meaning × VarTypes × Original)} (h : Control.Op.All R name P p ops ws q) (hp : p.flags = [])
    (hpv : p.vars.Steady G) (hsv : SteadyValues G ws)
    (hs : ∀ n, P n = true → s.lookup n = none) (hv : s.Settled p.vars) (ht : p.tables.Hold E S s) :
    (∀ t, r.Ends W s (.on t) → ∃ t', Original.Wears E S G s ws (t', none) ∧ t.More P E S t') ∧
      ∀ t, r.Ends W s (.fail t) → ∃ t' e, Original.Wears E S G s ws (t', some e) := by
  obtain ⟨h1, h2⟩ := Control.flat_permits (W := W) hr s fun _ => false
  have hi : p.Now name P E S s s fun _ => false :=
    ⟨fun _ => .inl rfl, fun i => hs _ (hF i), fun n hn _ => hs n hn, fun i h => (by rw [hp] at h; cases h), hv, ht⟩
  refine ⟨fun t he => ?_, fun t he => h.ok hP hF hR hN hpv hsv hi (h2 ⟨t, he⟩)⟩
  obtain ⟨f', he⟩ := h1 t he
  obtain ⟨t', h3, h4⟩ := h.ok hP hF hR hN hpv hsv hi he
  exact ⟨t', h3, h4.more⟩

end

end Flowtract.GoogleSql.Tree

import Flowtract.GoogleSql.Tree.Script.Staged

/-!
# Flowtract.GoogleSql.Tree.Script.Free — a run in which rows go wherever they can

`Script.Worn` and `Script.Among` take the places where rows go from what Flowtract writes. Here is a run that does not: every scan of a table that can expire may lack rows
that can have expired, each scan by itself; before the first statement and after every statement each such table that is there may lose rows; and others change the tables they
share with the script whenever they like (`Script.Free`). Nothing of what Flowtract adds to a list of statements is named in this file.

`Wear` says which tables can lose rows: from the declarations and the settings alone. What can go from a table that a statement made depends on the columns that this statement
gave it (`Command.shape?`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-! ## Which tables can lose rows -/

/-- **Which tables can lose rows by age**, as the declarations and the settings say.

意味: どのテーブルの行が期限で消えうるか。
* `age` — スクリプトが作るか変えたテーブルの期限
* `out` — スクリプトがまだ作りも変えもしていないテーブルの、消えうる行。消えなければ「なし」
* `shared` — ほかの者も書くテーブル
* `given` — 内容が、宣言のとおりの型の値を持つと、ほかから分かっているテーブル -/
structure Wear where
  age : String → Schema.Expiry
  out : String → Option Fading
  shared : List String
  given : String → Prop

/-- 意味: スクリプトが作るか変えたテーブルの、列の名前と型。まだなら「なし」。 -/
abbrev Shapes := String → Option (List (String × Ty))

/-- No case for the rest: a new kind of statement has to say here which columns its table has after it.

意味: 文が作るか変えるテーブルと、その列の名前と型。 -/
def Command.shape? : Command → Option (String × List (String × Ty))
  | .dml t _ => some (t.name, t.cols.map fun c => (c.name, c.type))
  | .create n _ _ q => some (n, q.output.map fun c => (c.1, c.2.type))
  | .empty n _ _ cs => some (n, cs.map fun c => (c.name, c.type))
  | .gated _ c => c.shape?
  | .drop .. | .set .. | .assert _ | .query .. => none

/-- 意味: 文 `c` を行った後の、`Shapes`。 -/
def Shapes.after (C : Shapes) (c : Command) : Shapes := fun n => match c.shape? with
  | some x => if x.1 = n then some x.2 else C n
  | none => C n

/-- 意味: 状態 `st` で、テーブル `n` から消えうる行。消えなければ「なし」。スクリプトが作るか変えたテーブルでは、その列 `C` と期限による。 -/
def Wear.now (A : Wear) (C : Shapes) (st : State) (n : String) : Option Fading :=
  if (st.lookup n).isSome then (C n).bind fun cols => Fading.of n cols (A.age n) else A.out n

/-- 意味: 文が、ほかの者も書くテーブルの行を変えること。 -/
def Wear.shares (A : Wear) (c : Command) : Bool := (c.target?.filter fun u => A.shared.contains u.name).isSome

/-! ## One statement -/

/-- **What the places of a statement find**: each the table as it is, or without some of the rows that can have expired, whatever the others find.

意味: 名前 `n` の場所が見つけるもの `T' n` が、テーブル `base n` の内容か、`L` によって消えうる行のいくつかを除いたものであること。どの場所も、ほかの場所とは違う行を欠いていてよい。 -/
structure Finds (p : String → Bool) (base : String → String) (L : String → Option Fading) (now : Int) (T T' : Tables) : Prop where
  tables : ∀ n, p n = true → ∀ r, T' n r → T (base n) r ∨ ∃ f t t', L (base n) = some f ∧ r = .ok t' ∧ T (base n) (.ok t) ∧ Lost (f.May now) t t'
  work : ∀ r, T' Core.workName r → T Core.workName r
  apart : ∀ n, p n = true → (base n = Core.workName ↔ n = Core.workName)

/-- **What a statement can give while rows go anywhere.**

意味: 走査のそれぞれが、消えうる行のいくつかを欠いた、自分だけの内容を読むとき、文 `c` に許される結果が `res` であること。`now` は、文が始まった時点。文がそれ自身で読むもの
（行を変える文の対象、条件の変数、行わないときに残すもの。`Command.itself`）は、文の前のテーブルのままとする。行を変える文の対象から、その文の途中で行が消えないことは、文が始まった時点のテーブルに対して行われることからの推論で、
公式の文書がそう述べているのではない。 -/
def Command.Free (M : Meaning) (now : Int) (L : String → Option Fading) (T : Tables) (c : Command) (res : Except Err (List (List (List Value)))) : Prop :=
  ∃ (p : String → Bool) (base : String → String) (c' : Command) (T' : Tables), c = c'.rename base ∧ c'.only p = true ∧ Finds p base L now T T' ∧
    (∀ m ∈ c'.itself, ∀ r, T' m r → T (base m) r) ∧ Command.Ev M T' c' res

/-- 意味: 読んだ文 1 つと、それを行う時点の名前。
* `node` — 文の名前。時点と、その時点の、スクリプトの外のテーブルの内容を決める
* `gap` — 文の後にテーブルの行が消えるなら、その時点の名前。「なし」なら、いつ消えてもよい
* `changes` — この計算が属する SQL の文が行を変えるなら、その対象
* `also` — その SQL の文のすべての計算の名前。ほかの者も書くテーブルの、同じ内容を見つける -/
structure Timed where
  read : Command
  node : String
  gap : String → Option String
  changes : Option Target
  also : List String

section
variable (D : Decls) (W : String → World) (E : String → Option Bool) (S : String → Tables) (A : Wear)

/-- 意味: 文 1 つの後の状態と、スクリプトの作ったテーブルの列か、エラー。ほかの者も書くテーブルの行を変えた文の結果は、状態に残さない。次の文は、そのときに外に在る内容を見つける。 -/
inductive Step.Free (st : State) (C : Shapes) (x : Timed) : Except Err (State × Shapes) → Prop
  | run {rs} : x.read.runs E st → x.read.Free (meaning D (W x.node) x.node) (W x.node).env.now (A.now C st) (st.tables (S x.node)) (.ok rs) →
      Step.Free st C x (.ok (if A.shares x.read then st else x.read.writes.zip (rs.map some) ++ st, C.after x.read))
  | fail {e} : x.read.runs E st → x.read.Free (meaning D (W x.node) x.node) (W x.node).env.now (A.now C st) (st.tables (S x.node)) (.error e) → Step.Free st C x (.error e)
  | idle {st'} : Step.Rest E st x.read (.ok st') → Step.Free st C x (.ok (st', C))
  | refused {e} : Step.Rest E st x.read (.error e) → Step.Free st C x (.error e)

/-- 意味: 行が消えうるテーブルの行が、どれも、値を持つ列のすべてに、そしてそれだけに、値を持つこと。`A.given` のテーブルが、スクリプトの前のままなら、求めない。ほかから分かるからである。 -/
def Wear.Dated (C : Shapes) (st : State) (T : Tables) : Prop :=
  ∀ n f t, (st.lookup n = none → ¬ A.given n) → A.now C st n = some f → st.tables T n (.ok t) → f.Full t

/-- 意味: SQL の文が、ほかの者も書くテーブルの行を変えるなら、状態 `st` で、その文のどの計算も、対象の、1 つの同じ内容を見つけること。行は、対象の列の型の値を持つ。 -/
def Wear.Meets (st : State) (x : Timed) : Prop :=
  ∀ u, x.changes = some u → u.name ∈ A.shared → ∃ rows, HeldBy u.types (st.tables (S x.node) u.name) rows ∧ ∀ k ∈ x.also, ∀ r, st.tables (S k) u.name r ↔ st.tables (S x.node) u.name r

/-- 意味: 文の後に、消えうる行のいくつかが、在るテーブルのどれからも消えてよいこと。次の文の一部である計算（`Command.isBeside`）の後では、何も変わらない。1 つの文だからである。
まだスクリプトが作っていないテーブルの行が消えることは、文ごとの外の内容 `S` と、走査のそれぞれが欠く行に含まれる。 -/
def Wear.Gap (C : Shapes) (x : Timed) (st st' : State) : Prop :=
  if x.read.isBeside then st' = st else ∀ n, st'.lookup n = st.lookup n ∨
    ∃ f rows rows', A.now C st n = some f ∧ st.lookup n = some (some rows) ∧ st'.lookup n = some (some rows') ∧
      Lost (fun r => ∀ m, x.gap n = some m → f.May (W m).env.now (store r)) rows rows'

/-- **A run of the statements as they were read, in which rows go wherever they can and others write.** Nothing in it says where Flowtract expects rows to go.

意味: 読んだ文を順に行い、走査のそれぞれが、消えうる行のいくつかを欠いた自分だけの内容を読み、文の後のどれでも、在るテーブルのどれからも、消えうる行のいくつかが消え、
ほかの者も書くテーブルは、文ごとに、そのときに外に在る内容を持つ実行の、後の状態と、エラーで終わったときはそのエラー。
ほかの者も書くテーブルを、スクリプトが自分で作り直したときだけは、作ったままの内容が状態に残る。後の文がそれを読むことは、変換が断る（`Translate.besideText?`）。 -/
inductive Script.Free : State → Shapes → List Timed → State × Option Err → Prop
  | done {st C} : Script.Free st C [] (st, none)
  | next {st C x xs st1 C1 st2 res} : A.Dated C st (S x.node) → A.Meets S st x → Step.Free D W E S A st C x (.ok (st1, C1)) → A.Dated C1 st1 (S x.node) → A.Gap W C1 x st1 st2 →
      Script.Free st2 C1 xs res → Script.Free st C (x :: xs) res
  | stop {st C x xs e} : A.Dated C st (S x.node) → A.Meets S st x → Step.Free D W E S A st C x (.error e) → Script.Free st C (x :: xs) (st, some e)
end

/-! ## What such a run keeps -/

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear}

/-- 題名: 読んだ文のどれもが保ち、行が消えることでも失われない、状態についての性質は、行がどこで消え、ほかの者が何を書く実行の後にも成り立つ。エラーで終わった実行でも、終わるまでに書かれたテーブルについて成り立つ

変数:
* `I` — 状態についての性質
* `xs` — 読んだ文
* `st`、`C` — 最初の文の前の状態
* `res` — 後の状態と、エラーで終わったときはそのエラー -/
theorem Script.Free.carry {I : State → Prop} {xs : List Timed} (hs : ∀ st C x st' C', x ∈ xs → I st → Step.Free D W E S A st C x (.ok (st', C')) → I st')
    (hl : ∀ st C x st', x ∈ xs → I st → A.Gap W C x st st' → I st') {st : State} {C : Shapes} {res : State × Option Err} (h : Script.Free D W E S A st C xs res) (hi : I st) : I res.1 := by
  induction h with
  | done => exact hi
  | next _ _ a _ b _ ih =>
    exact ih (fun st C x st' C' h => hs st C x st' C' (.tail _ h)) (fun st C x st' h => hl st C x st' (.tail _ h)) (hl _ _ _ _ (.head _) (hs _ _ _ _ _ (.head _) hi a) b)
  | stop => exact hi

/-- **A property of the rows of the tables that fewer rows still have**, such as that no two rows have the same key: it is enough that the statements keep it.

題名: 行が減っても失われない、テーブルの行についての性質は、読んだ文のどれもが保つなら、行がどこで消え、ほかの者が何を書く実行の後にも、スクリプトが書いたどのテーブルでも成り立つ

変数:
* `Q` — テーブルごとの、行についての性質。例: キーの列の値の組が、どの 2 行でも違う
* `less` — 行のいくつかを除いても、性質は残る。行の順は問わない
* `xs` — 読んだ文
* `st`、`C` — 最初の文の前の状態
* `res` — 後の状態と、エラーで終わったときはそのエラー -/
theorem Script.Free.keeps {Q : String → List (List Value) → Prop} (less : ∀ n rows kept gone, rows.Perm (kept ++ gone) → Q n rows → Q n kept) {xs : List Timed}
    (hs : ∀ st C x st' C', x ∈ xs → (∀ n rows, st.lookup n = some (some rows) → Q n rows) → Step.Free D W E S A st C x (.ok (st', C')) → ∀ n rows, st'.lookup n = some (some rows) → Q n rows)
    {st : State} {C : Shapes} {res : State × Option Err} (h : Script.Free D W E S A st C xs res) (hi : ∀ n rows, st.lookup n = some (some rows) → Q n rows) :
    ∀ n rows, res.1.lookup n = some (some rows) → Q n rows := by
  refine h.carry (I := fun st => ∀ n rows, st.lookup n = some (some rows) → Q n rows) hs (fun st C x st' _ hi hg n rows hr => ?_) hi
  unfold Wear.Gap at hg
  split at hg
  · exact hi n rows (hg ▸ hr)
  · rcases hg n with e | ⟨f, all, kept, -, a, b, gone, c, -⟩
    · exact hi n rows (e ▸ hr)
    · cases b.symm.trans hr
      exact less n all rows gone c (hi n all a)
end

/-! ## The names of the moments

A world gives every name a moment, and every name its content of the tables outside. So that two statements can stand at any two moments, they must have different names. -/

/-- 意味: 2 つの文の時点と、その後に行が消える時点の名前が、どれも違うこと。だから、2 つの文は、どの 2 つの時点にも立てる。 -/
def Timed.Apart (x y : Timed) : Prop := x.node ≠ y.node ∧ (∀ n, x.gap n ≠ some y.node ∧ y.gap n ≠ some x.node) ∧ ∀ n n' m, x.gap n = some m → y.gap n' ≠ some m

/-- 意味: `xs` が、読んだ文の並び `cs` のそれぞれに、`ms` の名前を 1 度ずつ付けたものであること。文の後に、テーブルごとに行が消える時点にも、別の名前が付く。 -/
structure NamesOf (ms : List String) (cs : List Command) (xs : List Timed) : Prop where
  reads : xs.map (·.read) = cs
  among : ∀ x ∈ xs, x.node ∈ ms ∧ (∀ n m, x.gap n = some m → m ∈ ms ∧ m ≠ x.node) ∧ ∀ n n' m, x.gap n = some m → x.gap n' = some m → n = n'
  apart : xs.Pairwise Timed.Apart

/-- **Which computations are one SQL statement**: those marked as part of the next one, and that one.

意味: 並び `xs` で、`changes` と `also` が、書かれた SQL の文のとおりであること。次の文の一部である計算（`Command.isBeside`）`ps` と、その文 `m` が、1 つの SQL の文である。その計算のどれも、`m` が行を変える対象の、1 つの同じ内容を見つける。
`k` は、その内容を見つける時点の名前で、ほかの SQL の文のものではない。最後に、どの文の一部でもない計算が残ってもよい。 -/
inductive Grouped : List Timed → Prop
  | rest {xs} : (∀ x ∈ xs, x.read.isBeside = true ∧ x.changes = none) → Grouped xs
  | statement {ps m k xs} : (∀ x ∈ ps, x.read.isBeside = true) → (∀ x ∈ ps ++ [m], x.changes = m.read.target? ∧ x.also = k :: (ps ++ [m]).map (·.node)) →
      (∀ y ∈ xs, ∀ j ∈ k :: (ps ++ [m]).map (·.node), j ≠ y.node ∧ j ∉ y.also) → Grouped xs → Grouped (ps ++ m :: xs)

/-! ## Two states with the same tables -/

/-- 意味: 2 つの状態が、どの名前についても同じことを言うこと。 -/
def SameState (st st' : State) : Prop := ∀ n, st'.lookup n = st.lookup n

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear} {st st' : State} {C : Shapes}

theorem SameState.trans' {st st1 st2 : State} (h : SameState st st1) (h1 : SameState st1 st2) : SameState st st2 := fun n => (h1 n).trans (h n)

theorem SameState.tables (h : SameState st st') (T : Tables) : st'.tables T = st.tables T := by
  funext n r; simp only [State.tables, h n]

theorem SameState.has (h : SameState st st') (n : String) (p : Bool) : st'.has E n p = st.has E n p := by simp only [State.has, h n]

theorem SameState.now (h : SameState st st') : A.now C st' = A.now C st := by funext n; simp only [Wear.now, h n]

theorem SameState.append (h : SameState st st') (l : State) : SameState (l ++ st) (l ++ st') := by
  intro n
  induction l with
  | nil => exact h n
  | cons a l ih => obtain ⟨m, c⟩ := a; rw [List.cons_append, List.cons_append, List.lookup_cons, List.lookup_cons, ih]

theorem SameState.runs (h : SameState st st') (c : Command) : c.runs E st' ↔ c.runs E st := by
  cases c <;> simp only [Command.runs, h.has]

theorem SameState.step (h : SameState st st') {M : Meaning} {T : Tables} {c : Command} {res} (h1 : Step.Ev M E T st c res) :
    match res with
    | .ok st1 => ∃ st1', Step.Ev M E T st' c (.ok st1') ∧ SameState st1 st1'
    | .error e => Step.Ev M E T st' c (.error e) := by
  cases h1 with
  | run a b => exact ⟨_, .run ((h.runs c).2 a) (h.tables T ▸ b), h.append _⟩
  | fail a b => exact .fail ((h.runs c).2 a) (h.tables T ▸ b)
  | there a b => exact .there a (by rw [h.has]; exact b)
  | keep a b => exact ⟨_, .keep a (by rw [h.has]; exact b), h⟩
  | drop a => exact ⟨_, .drop (by rw [h.has]; exact a), h.append [_]⟩
  | dropErr a => exact .dropErr (by rw [h.has]; exact a)

theorem SameState.rest (h : SameState st st') {c : Command} {res} (h1 : Step.Rest E st c res) :
    match res with
    | .ok st1 => ∃ st1', Step.Rest E st' c (.ok st1') ∧ SameState st1 st1'
    | .error e => Step.Rest E st' c (.error e) := by
  cases h1 with
  | there a b => exact .there a (by rw [h.has]; exact b)
  | keep a b => exact ⟨_, .keep a (by rw [h.has]; exact b), h⟩
  | drop a => exact ⟨_, .drop (by rw [h.has]; exact a), h.append [_]⟩
  | dropErr a => exact .dropErr (by rw [h.has]; exact a)

theorem SameState.free (h : SameState st st') {x : Timed} {res} (h1 : Step.Free D W E S A st C x res) :
    match res with
    | .ok (st1, C1) => ∃ st1', Step.Free D W E S A st' C x (.ok (st1', C1)) ∧ SameState st1 st1'
    | .error e => Step.Free D W E S A st' C x (.error e) := by
  cases h1 with
  | run a b =>
    refine ⟨_, .run ((h.runs _).2 a) (by rw [h.now, h.tables]; exact b), ?_⟩
    split
    · exact h
    · exact h.append _
  | fail a b => exact .fail ((h.runs _).2 a) (by rw [h.now, h.tables]; exact b)
  | idle b => obtain ⟨s, c, d⟩ := h.rest b; exact ⟨s, .idle c, d⟩
  | refused b => exact .refused (h.rest b)

theorem SameState.dated (h : SameState st st') {T : Tables} (h1 : A.Dated C st T) : A.Dated C st' T := by
  intro n f t a b c
  rw [h.now] at b; rw [h.tables] at c; rw [h n] at a
  exact h1 n f t a b c

theorem SameState.meets (h : SameState st st') {x : Timed} (h1 : A.Meets S st x) : A.Meets S st' x := by
  intro u a b
  obtain ⟨rows, c, d⟩ := h1 u a b
  exact ⟨rows, by rw [h.tables]; exact c, by simp only [h.tables]; exact d⟩

/-- What a run can do depends on the tables only. -/
theorem SameState.run {xs : List Timed} {res} (h1 : Script.Free D W E S A st C xs res) : ∀ {st' : State}, SameState st st' →
    ∃ st1', Script.Free D W E S A st' C xs (st1', res.2) ∧ SameState res.1 st1' := by
  induction h1 with
  | done => intro st' h; exact ⟨st', .done, h⟩
  | @next st C x xs st1 C1 st2 res a b c d e _ ih =>
    intro st' h
    obtain ⟨s1, c1, c2⟩ := h.free c
    unfold Wear.Gap at e
    split at e
    · rename_i hb
      subst e
      obtain ⟨s2, i1, i2⟩ := ih c2
      exact ⟨s2, .next (h.dated a) (h.meets b) c1 (c2.dated d) (by unfold Wear.Gap; rw [ite_eq_left hb]) i1, i2⟩
    · rename_i hb
      obtain ⟨s2, i1, i2⟩ := ih (st' := st2) fun _ => rfl
      refine ⟨s2, .next (h.dated a) (h.meets b) c1 (c2.dated d) ?_ i1, i2⟩
      unfold Wear.Gap
      rw [ite_eq_right hb]
      intro n
      rw [c2 n, c2.now]
      exact e n
  | stop a b c => intro st' h; exact ⟨st', .stop (h.dated a) (h.meets b) (h.free c), h⟩
end

end Flowtract.GoogleSql.Tree

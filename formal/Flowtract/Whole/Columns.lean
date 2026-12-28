import Flowtract.GoogleSql.Tree.Script.ReferenceStood

/-!
# Flowtract.Whole.Columns — what a piece of a script does to the columns of a table

The state of a script (`Tree.State`) holds rows without the names of their columns, because a query of the resolved tree reads a table by position. What a reader of the warehouse finds has names and types. This file says how the statements of a script change them,
from the statements as they are written, and nothing about rows.

**Permitted, where it is not decided here**: a piece in which a statement may be passed over, repeated or undone (a branch, a loop, a handler, a procedure, a transaction, a computed text) may leave whatever some of its statements, in any order, leave.
Lengths, precision and other parameters of a type are not in `Columns`.
-/

namespace Flowtract.Whole

open GoogleSql.Tree (Stmt Command Ty)
open GoogleSql.Tree.Reference (Code World Alteration HeldColumn Alters)

/-- 意味: テーブルの列の、名前と型。順序も表す。 -/
abbrev Columns := List (String × Ty)

/-- 意味: 問い合わせの出力の列。`CREATE TABLE … AS q` の作るテーブルと、ビュー `q` の列である。 -/
def _root_.Flowtract.GoogleSql.Tree.Stmt.shown (q : Stmt) : Columns := q.output.map fun c => (c.1, c.2.type)

/-- 意味: 文 `p` が、スクリプト `c` の中に書いてあること。`p` は、中にほかの文を持たない文か、手続きを作る文。`known` は、スクリプトの外で作られた手続きの本体。計算した文字列と、手続きの本体の中の文も数える。 -/
inductive Within (W : World) (known : String → Code → Prop) : Code → Code → Prop
  | tables {cs} : Within W known (.tables cs) (.tables cs)
  | alter {n b as} : Within W known (.alter n b as) (.alter n b as)
  | outside {x e as ts vs} : Within W known (.outside x e as ts vs) (.outside x e as ts vs)
  | rollback : Within W known .rollback .rollback
  | made {x mo ps p} : Within W known (.procedure x mo ps p) (.procedure x mo ps p)
  | seq₁ {p q s} : Within W known p s → Within W known (.seq p q) s
  | seq₂ {p q s} : Within W known q s → Within W known (.seq p q) s
  | yes {c p q s} : Within W known p s → Within W known (.ifs c p q) s
  | no {c p q s} : Within W known q s → Within W known (.ifs c p q) s
  | hold {x e p s} : Within W known p s → Within W known (.hold x e p) s
  | block {p s} : Within W known p s → Within W known (.block p) s
  | body {p h s} : Within W known p s → Within W known (.guarded p h) s
  | handler {p h s} : Within W known h s → Within W known (.guarded p h) s
  | whilst {c p s} : Within W known p s → Within W known (.whilst c p) s
  | repeats {c p s} : Within W known p s → Within W known (.repeats p c) s
  | loop {p s} : Within W known p s → Within W known (.loop p) s
  | each {x l p s} : Within W known p s → Within W known (.each x l p) s
  | procedure {x mo ps p s} : Within W known p s → Within W known (.procedure x mo ps p) s
  | call {x as p s} : known x p → Within W known p s → Within W known (.call x as) s
  | execute {e ns us m t p s} : W.read m t = .other p → Within W known p s → Within W known (.execute e ns us) s

/-- 意味: 中にほかの文を持たない文が、名前 `n` のテーブルの行を変えるか、テーブルを作るか、消すこと。 -/
def Code.writes : Code → String → Prop
  | .tables cs, n => ∃ c ∈ cs, n ∈ c.writes ∨ ∃ q, c = .drop n q
  | .alter x _ _, n => x = n
  | .outside _ _ _ ts _, n => n ∈ ts
  | _, _ => False

/-- 意味: スクリプト `c` の中に、名前 `n` のテーブルの行を変えるか、テーブルを作るか、消す文があること。 -/
def Writes (W : World) (known : String → Code → Prop) (c : Code) (n : String) : Prop := ∃ p, Within W known c p ∧ Code.writes p n

/-- 意味: 1 つの文が、テーブル `n` の列 `b` を `a` にすること。「なし」は、テーブルが無いこと。 -/
def _root_.Flowtract.GoogleSql.Tree.Command.reshapes (n : String) : Command → Option Columns → Option Columns → Prop
  | .create x mode _ q, b, a => if x = n ∧ ¬ (mode = .keep ∧ b.isSome = true) then a = some q.shown else a = b
  | .empty x mode _ cols, b, a => if x = n ∧ ¬ (mode = .keep ∧ b.isSome = true) then a = some (cols.map fun c => (c.name, c.type)) else a = b
  | .drop x _, b, a => a = if x = n then none else b
  | .gated _ c, b, a => a = b ∨ c.reshapes n b a
  | .dml .., b, a | .set .., b, a | .assert _, b, a | .query .., b, a => a = b

/-- 意味: 文の並びが、順に、テーブル `n` の列 `b` を `a` にすること。 -/
def commandsColumns (n : String) : List Command → Option Columns → Option Columns → Prop
  | [], b, a => a = b
  | c :: cs, b, a => ∃ m, c.reshapes n b m ∧ commandsColumns n cs m a

/-- 意味: 中にほかの文を持たない文が、テーブル `n` の列 `b` を `a` にすること。`ALTER TABLE` は、変える前の列が、書いてある決まりの出発点 `before` のとおりなら、決まりのとおりに変える。違うときと、決まりにどの結果も無いときと、外の処理では、何になってもよい。 -/
def Code.sets (n : String) : Code → Option Columns → Option Columns → Prop
  | .tables cs, b, a => commandsColumns n cs b a
  | .alter x before as, b, a => if x = n then (∃ r, Alters before as (some r) ∧ a = some (r.map fun c => (c.name, c.type))) ∨ (¬ ∃ r, Alters before as (some r)) ∨ b ≠ some (before.map fun c => (c.name, c.type)) else a = b
  | .outside _ _ _ ts _, b, a => n ∉ ts → a = b
  | _, b, a => a = b

/-- 意味: スクリプトが普通に進むなら、書いてある文を、どれも 1 度ずつ、書いてある順に行い、取り消さないこと。 -/
def Code.unbroken : Code → Bool
  | .seq p q => Code.unbroken p && Code.unbroken q
  | .block p | .hold _ _ p => Code.unbroken p
  | .skip | .tables _ | .function .. | .declare .. | .set .. | .fields .. | .raise _ | .procedure .. | .outside .. | .zone _ | .alter .. | .passed .. => true
  | .ifs .. | .guarded .. | .whilst .. | .repeats .. | .loop _ | .each .. | .leave | .next | .return | .call .. | .execute .. | .start | .commit | .rollback => false

/-- 意味: `unbroken` のスクリプトが、テーブル `n` の列 `b` を `a` にすること。 -/
def Code.through (n : String) : Code → Option Columns → Option Columns → Prop
  | .seq p q, b, a => ∃ m, Code.through n p b m ∧ Code.through n q m a
  | .block p, b, a | .hold _ _ p, b, a => Code.through n p b a
  | c, b, a => Code.sets n c b a

/-- 意味: スクリプト `c` に書いてある文のいくつかを、どの順でも、何度でも行って、テーブル `n` の列 `b` が `a` になること。 -/
inductive Reaches (W : World) (known : String → Code → Prop) (n : String) (c : Code) : Option Columns → Option Columns → Prop
  | refl {b} : Reaches W known n c b b
  | step {b m a p} : Reaches W known n c b m → Within W known c p → Code.sets n p m a → Reaches W known n c b a

/-- **What a piece of a script may leave of the columns of a table.**

意味: スクリプト `c` を行った後、テーブル `n` の列が `b` から `a` になっていてよいこと。中に取り消す文（ROLLBACK）があれば、何でもよい。 -/
def Code.columns (W : World) (known : String → Code → Prop) (n : String) (c : Code) (b a : Option Columns) : Prop :=
  Within W known c .rollback ∨ if Code.unbroken c then Code.through n c b a else Reaches W known n c b a

theorem _root_.Flowtract.GoogleSql.Tree.Command.reshapes_some (n : String) : ∀ (c : Command) b, ∃ a, c.reshapes n b a
  | .create x mode t q, b => by unfold Command.reshapes; split <;> exact ⟨_, rfl⟩
  | .empty x mode t q, b => by unfold Command.reshapes; split <;> exact ⟨_, rfl⟩
  | .gated f c, b => ⟨b, .inl rfl⟩
  | .drop .., _ | .dml .., _ | .set .., _ | .assert _, _ | .query .., _ => ⟨_, rfl⟩

theorem commandsColumns_some (n : String) : ∀ (cs : List Command) b, ∃ a, commandsColumns n cs b a
  | [], b => ⟨b, rfl⟩
  | c :: cs, b => by
    obtain ⟨m, h⟩ := c.reshapes_some n b
    obtain ⟨a, h'⟩ := commandsColumns_some n cs m
    exact ⟨a, m, h, h'⟩

theorem Code.sets_some (n : String) (c : Code) (b) : ∃ a, Code.sets n c b a := by
  cases c <;> first | exact commandsColumns_some n _ b | exact ⟨b, rfl⟩ | exact ⟨b, fun _ => rfl⟩ | skip
  rename_i x before as
  unfold Code.sets
  by_cases h : x = n
  · simp only [h, ite_true]
    by_cases h' : ∃ r, Alters before as (some r)
    · obtain ⟨r, h'⟩ := h'; exact ⟨_, .inl ⟨r, h', rfl⟩⟩
    · exact ⟨b, .inr (.inl h')⟩
  · simp only [h, ite_false]; exact ⟨b, rfl⟩

theorem Code.through_some (n : String) (c : Code) : ∀ b, ∃ a, Code.through n c b a := by
  induction c with
  | seq p q hp hq =>
    intro b
    obtain ⟨m, h⟩ := hp b
    obtain ⟨a, h'⟩ := hq m
    exact ⟨a, m, h, h'⟩
  | block p h => exact h
  | hold x e p h => exact h
  | _ => exact fun b => Code.sets_some n _ b

/-- Whatever was there before, some columns are permitted: no run disappears because of them. -/
theorem Code.columns_some (W : World) (known : String → Code → Prop) (n : String) (c : Code) (b) : ∃ a, Code.columns W known n c b a := by
  unfold Code.columns
  split
  · obtain ⟨a, h⟩ := Code.through_some n c b; exact ⟨a, .inr h⟩
  · exact ⟨b, .inr .refl⟩

/-- A statement that makes the table anew decides its columns, whatever they were. -/
theorem columns_made {W : World} {known} {n : String} {q : Stmt} {b a} (h : Code.columns W known n (.tables [.create n .replace false q]) b a) : a = some q.shown := by
  rcases h with h | h
  · cases h
  · obtain ⟨m, h1, rfl⟩ : ∃ m, Command.reshapes n (.create n .replace false q) b m ∧ a = m := h
    simpa [Command.reshapes] using h1

end Flowtract.Whole

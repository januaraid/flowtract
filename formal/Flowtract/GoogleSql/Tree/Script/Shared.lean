import Flowtract.GoogleSql.Tree.Script.Equiv

/-!
# Flowtract.GoogleSql.Tree.Script.Shared — a table that others write as well

A log that several nodes of a project write is different at every moment: between two statements of one node, another can have changed it. So a
statement that changes such a table is not turned into a new content that later statements find. It works on a copy (`onCopies`): the copy is made from
the rows the table has at that moment, the statement changes the copy, and nothing reads the copy afterwards. The table itself is never written in the
model, so it stays an input from outside, and every statement that reads it finds rows of its own (`Translate.varies`): any rows of the declared
columns. What is asked of the statement stays: it can fail on none of these rows.

Nothing is taken from what the node wrote before, so nobody has to confirm that no one else writes the table.

A statement that makes or drops the table, or changes its columns, is not rewritten: it leaves a version of the table, and the conversion refuses what
reads it (`Translate.besideText?`).
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: テーブル `w` の行を変える文 1 つが、代わりに変える写しの名前。 -/
def copyName (w : String) : String := w ++ ":copy"

/-- 意味: `ws` のどのテーブルの写しの名前でもないこと。 -/
def noCopy (ws : List String) (n : String) : Bool := ws.all fun w => n != copyName w

/-- 意味: 文が行を変えるテーブル。条件の付いた文では、条件が成り立つときに変えるもの。 -/
def Command.target? : Command → Option Target
  | .dml t _ => some t
  | .gated _ c => c.target?
  | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => none

/-- 意味: 名前 `w` を、写しの名前に替えるもの。ほかの名前は変えない。 -/
def toCopy (w n : String) : String := if n = w then copyName w else n

/-- **Every statement that changes a table of `ws` works on a copy of its rows.** The copy is made before the first query that belongs to the
statement (`Command.isBeside`), so that all of them find the same rows.

意味: 文の並び `cs` の、`ws` のテーブルの行を変える文のそれぞれを、直前に作る写しを変えるものに替えたもの。文の一部である計算（`Command.isBeside`）も、同じ写しを読む。`part` は、
次の文の一部である計算のうち、すでに見たもの。`ws` が空なら、同じ並び（`onCopies_none`）。 -/
def onCopies (ws : List String) (part : List Command) : List Command → List Command
  | [] => part
  | c :: cs =>
    if c.isBeside then onCopies ws (part ++ [c]) cs
    else match c.target?.filter fun t => ws.contains t.name with
      | some t => .create (copyName t.name) .replace true t.all :: ((part ++ [c]).map (·.rename (toCopy t.name)) ++ onCopies ws [] cs)
      | none => part ++ c :: onCopies ws [] cs

/-- 意味: 文が、`ws` のどのテーブルの写しの名前も、読みも、書きも、作りも、消しもせず、行を変える対象の列が、別々の番号と、値の意味を持つ型であること。 -/
def Command.leavesCopies (ws : List String) (c : Command) : Bool :=
  c.only (noCopy ws) && c.writes.all (noCopy ws) && (c.creates.all fun x => noCopy ws x.1) && c.dropped.all (noCopy ws) && c.target?.all Target.sound

/-- 題名: ほかの者も書くテーブルが無ければ、文の並びは変わらない

変数:
* `part` — 次の文の一部である計算
* `cs` — 文の並び -/
theorem onCopies_none : ∀ (cs part : List Command), onCopies [] part cs = part ++ cs
  | [], part => (List.append_nil part).symm
  | c :: cs, part => by
    have h : (c.target?.filter fun t => ([] : List String).contains t.name) = none := by cases c.target? <;> simp
    rw [onCopies, h, onCopies_none cs, onCopies_none cs, List.append_assoc]
    simp

theorem Command.target_rename (σ : String → String) (c : Command) : (c.rename σ).target? = c.target?.map (·.rename σ) := by
  induction c with
  | gated f c ih => exact ih
  | _ => rfl

theorem Command.beside_target {c : Command} (h : c.isBeside = true) : c.target? = none := by
  induction c with
  | gated f c ih => exact ih h
  | query => rfl
  | _ => cases h

/-- **No statement changes the rows of the table itself.**

題名: ほかの者も書くテーブルの行を変える文は、替えた後の並びに 1 つも無い。変えるのは、文ごとの写しだけである

述べていないこと: テーブルを作り直すか消す文が無いこと。

変数:
* `ws` — ほかの者も書くテーブル。例: `p.log.runs`
* `cs` — 読んだ文の並び
* `c` — 替えた後の文
* `t` — その文が行を変えるテーブル -/
theorem onCopies_untouched {ws : List String} (hw : ∀ w ∈ ws, copyName w ∉ ws) : ∀ {cs part : List Command}, (∀ c ∈ part, c.isBeside = true) →
    ∀ c ∈ onCopies ws part cs, ∀ t, c.target? = some t → t.name ∉ ws
  | [], _, hp, c, hc, _, ht => by rw [Command.beside_target (hp c hc)] at ht; cases ht
  | d :: cs, part, hp, c, hc, t, ht => by
    have old : c ∈ part → t.name ∉ ws := fun h => by rw [Command.beside_target (hp c h)] at ht; cases ht
    rw [onCopies] at hc
    split at hc
    · rename_i hb
      exact onCopies_untouched hw (fun x hx => (List.mem_append.1 hx).elim (hp x) fun h => List.mem_singleton.1 h ▸ hb) c hc t ht
    · split at hc
      · rename_i t0 h0
        obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h0
        rcases List.mem_cons.1 hc with rfl | hc
        · cases ht
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
          rw [Command.target_rename] at ht
          rcases List.mem_append.1 hx with hx | hx
          · rw [Command.beside_target (hp x hx)] at ht; cases ht
          · rw [List.mem_singleton.1 hx, h1] at ht
            cases ht
            show toCopy t0.name t0.name ∉ ws
            rw [toCopy, ite_eq_left rfl]
            exact hw _ (List.contains_iff_mem.1 h2)
        · exact onCopies_untouched hw (fun _ h => by cases h) c hc t ht
      · rename_i h0
        rcases List.mem_append.1 hc with hc | hc
        · exact old hc
        rcases List.mem_cons.1 hc with rfl | hc
        · intro h
          rw [ht, Option.filter_some, List.contains_iff_mem.2 h] at h0
          cases h0
        · exact onCopies_untouched hw (fun _ h => by cases h) c hc t ht

/-- **A statement does to the copy what it would do to the table.**

題名: 写しがテーブルと同じ行を持つなら、写しに対して行う文には、テーブルに対して行う文に許される結果が、ちょうど許される

述べていないこと: 写しが、その時点のテーブルの行を持つこと。写しは、テーブルのすべての列を読む問い合わせから作る（`Target.all`）。

変数:
* `M` — 関数の意味
* `w` — ほかの者も書くテーブル。例: `p.log.runs`
* `T` — 文の前のテーブルの内容
* `T'` — 写しを作った後のテーブルの内容
* `c` — 文。写しの名前は読まない
* `res` — 結果

文の並びの全体について、書かれた並びの結果を、写しに替えた並び（`onCopies`）が許すことは、`Script.among_worn` が述べる。

述べていないこと: 並びの全体についての、逆の向き。 -/
theorem Command.copy_ev {M : Meaning} {w : String} {T T' : Tables} (hw : w ≠ Core.workName) (hn : copyName w ≠ Core.workName) (hc : ∀ r, T w r ↔ T' (copyName w) r) (ho : ∀ n, n ≠ w → n ≠ copyName w → ∀ r, T n r ↔ T' n r)
    {c : Command} (h : c.only (· != copyName w) = true) {res} : Command.Ev M T c res ↔ Command.Ev M T' (c.rename (toCopy w)) res := by
  refine Command.ev_rename (p := (· != copyName w)) (σ := toCopy w) (τ := fun n => if n = copyName w then w else n) ⟨fun n hp r => ?_, by simpa using hn.symm, ite_eq_right hw.symm⟩ (fun n hp => ?_) h
  · have hp : n ≠ copyName w := by simpa using hp
    unfold toCopy
    split
    · subst n; exact hc r
    · rename_i h; exact ho n h hp r
  · have hp : n ≠ copyName w := by simpa using hp
    show (if toCopy w n = copyName w then w else toCopy w n) = n
    unfold toCopy
    by_cases h : n = w
    · rw [ite_eq_left h, ite_eq_left rfl, h]
    · rw [ite_eq_right h, ite_eq_right hp]

end Flowtract.GoogleSql.Tree

import Flowtract.GoogleSql.Core.DateFilter

/-!
# Flowtract.GoogleSql.Core.Cases.DateWindow — an incremental model that reads from the newest date on

The two ways to write the filter of an incremental model, `t` being the table before the run:

    SELECT id, d FROM raw WHERE d >= DATE_SUB((SELECT MAX(d) FROM t), INTERVAL 3 DAY)      -- `around`
    SELECT id, d FROM raw WHERE d >= (SELECT DATE_SUB(MAX(d), INTERVAL 3 DAY) FROM t)      -- `within`

The plans have the form `flowtract translate` gives such statements in an incremental model of dbt, with shorter names and fewer columns; the inner projection drops
the column of the subquery. Neither fails if every date of `t` is NULL or from 1900 on
(`around_safe`, `within_safe`). Without that premise it is false: `DATE_SUB` fails for the first days of the year 1.
-/

namespace Flowtract.GoogleSql.Core.Cases.DateWindow

/-- `SELECT MAX(d) FROM t` -/
abbrev newest : Rel := .agg [] [⟨.max, [.col 1]⟩] (.scan "t")

def around : Rel :=
  .project [.col 0, .col 1]
    (.project [.col 0, .col 1]
      (.filter (.call .le [.call (.lib (.time (.unshift .day))) [.col 2, .lit .int64 (some (.int 3))], .col 1])
        (.apply .scalar 2 newest (.scan "raw"))))

def within : Rel :=
  .project [.col 0, .col 1]
    (.project [.col 0, .col 1]
      (.filter (.call .le [.col 2, .col 1])
        (.apply .scalar 2 (.project [.call (.lib (.time (.unshift .day))) [.col 0, .lit .int64 (some (.int 3))]] newest) (.scan "raw"))))

def decls : Decls := { tables := fun n => if n = "raw" ∨ n = "t" then some [.int64, .date] else none }

/-- 意味: どの行の日付も、NULL か、1900-01-01（1970-01-01 の 25567 日前）以後であること。 -/
def From1900 (t : Table) : Prop := ∀ r ∈ t, r[1]? = some none ∨ ∃ d, r[1]? = some (some (.date d)) ∧ -25567 ≤ d

variable {w : World} {db : Database} {ch : Choice} {s : Site} {old : Table}

/-- The premise in the form the lemmas ask for: that no date is after the year 9999 is known from the type. -/
theorem dates (typed : ∀ r ∈ old, r.Typed [.int64, .date]) (h : From1900 old) :
    ∀ r ∈ old, r[1]? = some none ∨ ∃ d, r[1]? = some (some (.date d)) ∧ dateMin + 3 ≤ d ∧ d ≤ dateMax := fun r hr => by
  rcases h r hr with e | ⟨d, e, h1⟩
  · exact .inl e
  · obtain ⟨v, e', hv⟩ := (typed r hr).get (i := 1) rfl
    rw [e] at e'; cases e'
    exact .inr ⟨d, e, by simp only [dateMin]; omega, (hv _ rfl).2⟩

/-- 題名: `DATE_SUB` が副問い合わせの外にある条件は、前の内容の日付がどれも NULL か 1900 年以後なら、失敗しない -/
theorem around_safe (hw : w.Conforms decls.contracts) (hf : decls.Fits db) (hT : db "t" = some old) (h : From1900 old) : around.Risks decls w db ch s (Row.full []) := by
  obtain ⟨_, e, typed⟩ := hf.typed "t" [.int64, .date] rfl
  cases hT.symm.trans e
  exact ⟨⟨⟨Rel.quiet_risks _ (by decide) _ _ _, Rel.daysBack_above_safe hw hf.given hT (dates typed h)⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩

/-- 題名: `DATE_SUB` が副問い合わせの中にある条件も、同じ前提で、失敗しない -/
theorem within_safe (hf : decls.Fits db) (hT : db "t" = some old) (h : From1900 old) : within.Risks decls w db ch s (Row.full []) := by
  obtain ⟨_, e, typed⟩ := hf.typed "t" [.int64, .date] rfl
  cases hT.symm.trans e
  have sub : ∀ {ch : Choice} {s : Site} {out : Cells},
      (Rel.project [.call (.lib (.time (.unshift .day))) [.col 0, .lit .int64 (some (.int 3))]] newest).Risks decls w db ch s out := by
    intro ch s out
    exact ⟨Rel.quiet_risks _ (by decide) _ _ _, Rel.daysBack_safe hT (dates typed h)⟩
  exact ⟨⟨⟨⟨trivial, sub, fun _ h => absurd h (by decide), fun _ _ _ => ⟨sub, fun _ h => absurd h (by decide)⟩⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩

end Flowtract.GoogleSql.Core.Cases.DateWindow

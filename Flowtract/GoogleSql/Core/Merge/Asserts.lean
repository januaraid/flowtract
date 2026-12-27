import Flowtract.GoogleSql.Core.Merge.Variable

/-!
# Flowtract.GoogleSql.Core.Merge.Asserts — an ASSERT that holds does not fail

A statement of a script that fails unless a condition is TRUE (ASSERT, RAISE under a condition, the condition before a turn of a loop) is two nodes: a table
with the value of the condition, and a check that reads this table and nothing else. So a proof of normal execution shows that the
condition is computed without an error and is TRUE, and `Rel.holds_risks` does the rest.
-/

namespace Flowtract.GoogleSql.Core

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

/-- 意味: 1 行 1 列のテーブル `V` に入っている条件の値が、TRUE でなければ失敗する問い合わせ。`ASSERT` の 2 つめのノードである。 -/
abbrev Rel.holds (V : String) : Rel :=
  .project [.col 1] (.project [.col 0, .ite (.col 0) (.lit .int64 none)
    (.call (.builtin (.other .raise)) [.lit .string (some (.str "the condition is not TRUE"))])] (.scan V))

/-- 題名: 条件の値が TRUE なら、それを確かめる文は失敗しない

変数:
* `V` — 条件の値が入っているテーブルの名前
* `h` — その値が TRUE であること -/
theorem Rel.holds_risks {D : Decls} {V : String} (h : db V = some [[some (.bool true)]]) {c : Cells} : (Rel.holds V).Risks D w db ch s c := by
  refine ⟨⟨trivial, fun e he hs x hx => ?_⟩, exprsSafe_static (by decide)⟩
  obtain ⟨r, hr, rfl⟩ := Rel.scan_reach h hx
  obtain rfl := List.mem_singleton.1 hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · cases hs
  · exact nofun

/-- 意味: `ASSERT NOT EXISTS (q)` の条件を計算する問い合わせ。`ASSERT` の 1 つめのノードである。 -/
abbrev Rel.askedNone (q : Rel) : Rel := .project [.call .not [.col 0]] (.apply .exists 0 q (.values [] [[]]))

/-- 題名: NOT EXISTS の条件の計算は、中の問い合わせが失敗しなければ、失敗しない

変数:
* `q` — EXISTS の中の問い合わせ
* `hq` — `q` が、どこで計算しても失敗しないこと -/
theorem Rel.askedNone_risks {D : Decls} {q : Rel} (hq : ∀ ch s c, q.Risks D w db ch s c) {c : Cells} : (Rel.askedNone q).Risks D w db ch s c :=
  ⟨⟨trivial, hq _ _ _, nofun, fun _ _ _ => ⟨hq _ _ _, nofun⟩⟩, exprsSafe_static (by decide)⟩

/-- 題名: NOT EXISTS の条件の値は、中の問い合わせに行が無ければ TRUE である

変数:
* `q` — EXISTS の中の問い合わせ
* `h` — `q` の結果に、行が無いこと -/
theorem Rel.askedNone_rows {q : Rel} (h : ∀ ch s c, (q.den w db ch s c).rows = []) (hn : ((Rel.askedNone q).den w db ch s (Row.full [])).errs = []) :
    ((Rel.askedNone q).den w db ch s (Row.full [])).rows = [[some (.bool true)]] := by
  obtain ⟨h1, r1⟩ := Rel.project_rows (o := []) hn
  obtain ⟨-, h2, r2⟩ := Rel.apply_rows (o := []) h1
  rw [r1, r2]
  have h3 := h2 ([], 0) List.mem_cons_self
  have : (Den.subVal .exists (q.den w db ((ch.kid 0).kid (0 + 1 + 1)) (((s.at 0).at 1).at (0 + 1)) (Row.full []))).val = some (.bool false) := by
    unfold Den.subVal at h3 ⊢
    split
    · rename_i hk
      simp only [hk, ↓reduceIte] at h3
      have := q.den_good w db ((ch.kid 0).kid (0 + 1 + 1)) (((s.at 0).at 1).at (0 + 1)) [] h3
      exact absurd this (by simpa using hk)
    · simp [h]
  exact congrArg (fun v => [rowOf (exprsOf w.env (Row.full []) [.call .not [.col 0]]) [v]]) this
end

end Flowtract.GoogleSql.Core

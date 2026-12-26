import Flowtract.GoogleSql.Core.Settled
import Flowtract.GoogleSql.Core.Several

/-!
# Flowtract.GoogleSql.Core.Checked — a table made with limits on its columns, as one step of a proof

A table whose columns are declared with NOT NULL, a length or a precision is made by two nodes: the empty table, and the rows of the query with the check of
`Rel.checked` above them. `Closure.Steps.checked` takes the two together, so the author of a proof speaks about the rows of the query only. The MERGE into such a
table is `Merge.steps_checked` and `Merge.unique_key_checked` (`Core.Merge.Checked`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 検査を付けた問い合わせ（`Rel.checked`）から読み取った、列の数、制約に反することを表す式、エラーの文、検査の下の問い合わせ、列ごとの NULL。
読み取ったものが計画と一致することは、これを使う補題の仮定が求める。 -/
def Rel.readCheck : Rel → Nat × Expr × String × Rel × List Expr
  | .project _ (.project es (.project fs (.recur _ q (.filter _ (.project cs _))))) =>
    (fs.length - 1, fs.getLastD (.col 0), match es.getLast? with | some (.ite _ (.call _ [.lit _ (some (.str m))]) _) => m | _ => "", q, cs)
  | q => (0, .col 0, "", q, [])

/-- 題名: 列に制約のあるテーブルを作る 2 つのノードは、問い合わせが失敗せず、その行がどれも制約に反しなければ失敗せず、できる行は問い合わせの行である

**A table with NOT NULL or another limit on its columns, made by one query**: the empty table (`N₀`) and the checked rows (`N₁`), as an enforced dbt contract gives
them. A row that the query drops need not satisfy the limit.

変数:
* `_hc` — 計画から読み取った検査（`Rel.readCheck`）。具体的な計画では `rfl`。`q` は検査の下の問い合わせで、`(q := …)` と渡すと読みやすい
* `S` — 問い合わせの結果の行について示すこと。作成者が選ぶ
* `hq` — 問い合わせに残る危険が無いこと、結果の行が `n` 列で検査の式が FALSE であること、エラーが無ければ `S` が成り立つこと。2 つ目は、エラーが無いことを仮定せずに
  示す。`Rel.project_sub`、`Rel.filter_sub`、`Den.Keeps` はその形で使える
* `next` — 残りのノードについて示すこと。`t` はできたテーブルの行で、問い合わせの結果の行 `rows` の並べ替え -/
theorem Closure.Steps.checked {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {N₀ N₁ : String} {q₀ q₁ q : Rel} {c₀ c₁ : List SqlType}
    {rest : Closure} {db : Database} {n : Nat} {bad : Expr} {m : String} {cs cs₀ : List Expr}
    (_hc : (match (views.plan q₁).push [] with | .union _ c => c.readCheck | c => c.readCheck) = (n, bad, m, q, cs)) (S : Table → Prop)
    (hq : ∀ db' : Database, (∀ k, k ≠ N₀ → db' k = db k) → ∀ ch s, q.Risks (D.set N₀ c₀) (E.at N₁) db' ch s (Row.full []) ∧
      (∀ r ∈ (q.den (E.at N₁) db' ch s (Row.full [])).rows, r.length = n ∧ (bad.eval (E.at N₁).env [] r.full).val = some (.bool false)) ∧
      ((q.den (E.at N₁) db' ch s (Row.full [])).errs = [] → S (q.den (E.at N₁) db' ch s (Row.full [])).rows))
    (next : ∀ rows t, S rows → rows.Perm t → Closure.Steps E inv ((D.set N₀ c₀).set N₁ c₁) views rest ((db.set N₀ []).set N₁ t))
    (h₀ : (views.plan q₀).push [] = .filter (.conn false [.lit .bool (some (.bool false))]) (.project cs₀ (.values [] [[]])) := by rfl)
    (h₁ : (views.plan q₁).push [] = .union (.scan N₀) (Rel.checked n bad m (List.range n) q cs) := by rfl)
    (ok : (Expr.allLit cs && Expr.allLit cs₀ && bad.static) = true := by decide) :
    Closure.Steps E inv D views ((N₀, .table q₀ c₀) :: (N₁, .table q₁ c₁) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨hl, hl₀⟩, hb⟩ := ok
  have quiet : cs₀.all (·.static) = true := List.all_eq_true.2 fun e he => by
    have h := List.all_eq_true.1 hl₀ e he
    cases e <;> first | rfl | cases h
  refine Closure.Steps.table (.filter (.conn false [.lit .bool (some (.bool false))]) (.project cs₀ (.values [] [[]]))) (fun ch => ⟨Rel.quiet_risks _ (by simp only [Rel.quiet, quiet, Bool.and_true]; rfl) _ _ _, fun _ t₀ h => ?_⟩) h₀
  rw [(Rel.settled_step hl₀).1] at h
  obtain rfl := h.symm.eq_nil
  have same : ∀ k, k ≠ N₀ → db.set N₀ [] k = db k := fun k hk => by simp [Database.set, hk]
  refine Closure.Steps.table (.union (.scan N₀) (Rel.checked n bad m (List.range n) q cs)) (fun ch => ⟨⟨trivial, Rel.checked_risks (o := []) hl hb (hq _ same _ _).1 (hq _ same _ _).2.1⟩, fun he t ht => ?_⟩) h₁
  obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) he
  obtain ⟨h4, h5⟩ := Rel.checked_rows (o := []) hl (fun r hr => ((hq _ same _ _).2.1 r hr).1) (fun i hi => List.mem_range.1 hi) h2
  have h6 := (Rel.scan_rows (w := E.at N₁) (ch := ch.kid 0) (s := (Site.top N₁).at 0) (show (db.set N₀ []) N₀ = some [] by simp [Database.set]) (out := Row.full [])).eq_nil
  rw [h3, h6, h5, List.nil_append, List.map_congr_left (g := id) fun r hr => by rw [← ((hq _ same _ _).2.1 r hr).1]; exact range_getD, List.map_id] at ht
  exact next _ t ((hq _ same _ _).2.2 h4) ht

end Flowtract.GoogleSql.Core

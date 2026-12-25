import Flowtract.GoogleSql.Core.Merge.Variable

/-!
# Flowtract.GoogleSql.Core.Merge.Asserts — an ASSERT NOT EXISTS that holds does not fail

`ASSERT NOT EXISTS (SELECT …)` in a script is, in the model, a query that fails if the condition is not TRUE: for such a row a scalar
subquery has two rows. Here is what a proof of normal execution needs of it: if the inner query finds no row and does not fail itself, the
whole does not fail.
-/

namespace Flowtract.GoogleSql.Core

section
variable {w : World} {db : Database} {ch : Choice} {s : Site}

/-- The two rows an ASSERT computes for a condition that is not TRUE, with its condition in place. -/
abbrev Rel.twoRows : Rel :=
  .filter (.conn false [.outer 1]) (.union (.project [.lit .int64 (some (.int 1))] (.values [] [[]]))
    (.project [.lit .int64 (some (.int 1))] (.values [] [[]])))

/-- Whether the condition of `ASSERT NOT EXISTS (q)` is not TRUE, beside the condition. -/
abbrev Rel.unasserted (q : Rel) : Rel :=
  .project [.col 0, .ite (.col 0) (.lit .bool (some (.bool false))) (.lit .bool (some (.bool true)))]
    (.project [.call .not [.col 0]] (.apply .exists 0 q (.values [] [[]])))

/-- What `ASSERT NOT EXISTS (q)` is in the model.

意味: 文 `ASSERT NOT EXISTS (q)` を表す問い合わせ。`q` に行があれば、失敗する。 -/
abbrev Rel.assertNone (q : Rel) : Rel :=
  .project [.col 2] (.project [.col 0, .col 1, .col 2] (.apply .scalar 2 .twoRows (.unasserted q)))

/-- What is computed above a new column of the one row without columns, if the column can only be `v`. -/
theorem Den.append_single {one : Nat → Cells → EDen} {more : Nat → Cells → List Cell} {part : Nat → Part} {place : Nat → Nat} {v : Value} {c : Cells}
    (h : ∀ i c, (one i c).ok = true → (one i c).val = v)
    (hm : ∀ i c, ∀ x ∈ more i c, x = some v)
    (hc : c ∈ (Den.append one more part place ⟨[[]], true, [], [], []⟩).reach) : c = [none] ∨ c = [some v] := by
  have cell : ∀ i c, (one i c).cell = none ∨ (one i c).cell = some v := by
    intro i c
    unfold EDen.cell
    split
    · exact .inr (congrArg some (h i c ‹_›))
    · exact .inl rfl
  have early : ∀ (p : Part) (x : Cells × Nat) (n : Nat), x ∈ (p.run [([] : Cells)]).zipIdx n → x.1 = [] := fun p x n hx =>
    List.mem_singleton.1 ((p.sub _).subset (List.fst_mem_of_mem_zipIdx hx))
  rcases Den.mem_reach.1 hc with ⟨r, hr, rfl⟩ | hl | hl
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show r ∈ List.map _ _ from hr)
    cases hk : (one 0 []).ok
    · simp [Den.settle, Row.full, hk] at hx
    · simp [Den.settle, Row.full, hk] at hx
      subst hx
      exact .inr (by simp [Row.full, h 0 [] hk])
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (show c ∈ List.map _ _ from hl)
    cases hk : (one 0 []).ok
    · simp only [Den.settle, Row.full, hk, List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil, List.map_nil, List.map_cons,
        Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hx
      rw [early _ _ _ hx]
      exact (cell _ _).imp (congrArg fun a => [a]) (congrArg fun a => [a])
    · simp [Den.settle, Row.full, hk] at hx
  · have all : ∀ x ∈ (Den.settle (true && [(([] : Row), 0)].all fun x => (one x.2 (Row.full x.1)).ok) (part 1) ⟨[[]], true, [], [], []⟩).reach, x = [] := by
      intro x hx
      cases hk : (one 0 []).ok
      · have hx : x ∈ [] ++ (part 1).run ([[]] ++ []) ++ ([[]] ++ [] ++ []) := by simpa [Den.settle, Row.full, hk, Den.reach] using hx
        simp only [List.append_nil, List.nil_append, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact List.mem_singleton.1 ((Part.sub _ _).subset hx)
        · exact hx
      · simpa [Den.settle, Row.full, hk, Den.reach] using hx
    simp only [Den.append, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.map_nil, List.append_nil,
      List.mem_append, List.mem_flatMap, List.mem_map] at hl
    rcases hl with (⟨x, hx, a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨x, hx, rfl⟩
    · rw [all _ (List.fst_mem_of_mem_zipIdx hx)]
      rcases List.mem_cons.1 ha with rfl | ha
      · exact (cell _ _).imp (congrArg fun a => [a]) (congrArg fun a => [a])
      · exact .inr (congrArg (fun a => [a]) (hm _ _ _ ha))
    · exact .inr (congrArg (fun a => [a]) (hm _ _ _ ha))
    · rw [all x hx]; exact .inl rfl

/-- What is computed above EXISTS, for the one row without columns and a subquery without rows: FALSE, or nothing yet. -/
theorem Rel.exists_reach {q : Rel} {c out : Cells} (h : ∀ ch s c, (q.den w db ch s c).rows = [])
    (he : ∀ ch s c, q.hollow w ch s c = [])
    (hc : c ∈ ((Rel.apply .exists 0 q (.values [] [[]])).den w db ch s out).reach) : c = [none] ∨ c = [some (some (.bool false))] := by
  refine Den.append_single (v := some (.bool false)) (more := fun i c => subGone w .exists q (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c) (one := fun i c => Den.subVal .exists (q.den w db (ch.kid (i + 1 + 1)) ((s.at 1).at (i + 1)) c))
    (part := ch.here.part) (place := ch.here.place) (fun i c ho => ?_) (fun i c x hx => ?_) ?_
  · unfold Den.subVal at ho ⊢
    split at ho
    · cases ho
    · rename_i hk
      simp [hk, h]
  · unfold subGone at hx
    split at hx
    · rw [he] at hx; exact List.mem_singleton.1 hx
    · cases hx
  · simpa [Rel.den, Den.apply, Den.subMore, Den.reach] using hc

/-- 題名: 行の無い問い合わせについての ASSERT NOT EXISTS は、失敗しない

変数:
* `q` — EXISTS の中の問い合わせ
* `hq` — `q` が、どこで計算しても失敗しないこと
* `h` — `q` の結果に、行が無いこと
* `he` — `q` が、読む行が 1 行も無くても行を返す集約（キーの無い集約）でないこと。そのような `q` では、上の式が、行のあるときの値に出会いうる -/
theorem Rel.assertNone_risks {D : Decls} {q : Rel} (hq : ∀ ch s c, q.Risks D w db ch s c) (h : ∀ ch s c, (q.den w db ch s c).rows = [])
    (he : ∀ ch s c, q.hollow w ch s c = []) {c : Cells} :
    (Rel.assertNone q).Risks D w db ch s c := by
  refine ⟨⟨⟨⟨⟨⟨trivial, hq _ _ _, nofun, fun _ _ _ => ⟨hq _ _ _, nofun⟩⟩, exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩,
    Rel.quiet_risks _ (by decide) _ _ _, fun _ _ hw => absurd hw (by decide), fun i c hc => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun _ _ _ => ?_⟩⟩,
    exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩
  obtain ⟨c₁, h1, rfl⟩ := Rel.project_reach hc
  obtain ⟨c₂, h2, rfl⟩ := Rel.project_reach h1
  have e : ∀ ch s, ((Rel.twoRows).den w db ch s (cellsOf (exprsOf w.env c [.col 0, .ite (.col 0) (.lit .bool (some (.bool false)))
      (.lit .bool (some (.bool true)))]) (cellsOf (exprsOf w.env c [.call .not [.col 0]]) c₂))).rows = [] := by
    intro ch s
    simp only [Rel.den, Den.filter]
    refine List.filter_eq_nil_iff.2 fun r _ => ?_
    rcases Rel.exists_reach h he h2 with rfl | rfl <;> exact Bool.false_ne_true
  exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (e _ _))) (Nat.zero_le _)

end

end Flowtract.GoogleSql.Core

import Flowtract.GoogleSql.Tree.Script.ReferenceSaid
import Flowtract.GoogleSql.Tree.Script.ReferenceWorked

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceDeleted — a script that changes a table which is there before it

`ReferenceWorked` has a script in a world without tables. Here is one that changes rows of a table it did not make, in a world with a view over that table, so that `World.Still` says something:

```sql
DECLARE gone BOOL DEFAULT TRUE;
DELETE FROM kept WHERE gone;
```

`kept` has one row before, and `latest` is a view of `kept`, whose content changes with it. The written script is related to its statements by `Says`, as `Translate.step_said_run` asks, and the statements are read into
places by `Control.Flow.Reads`. All premises of `job_permits` hold (`deleted_permits`), and the written script ends normally with an empty table (`deleted_runs`). What it does not show: that the two premises of
`step_said_run` about a whole pipeline (that the texts of the jobs are read into these statements, and that the pipeline cannot fail) can be met with the others; that needs answers of the analyzer.
-/

namespace Flowtract.GoogleSql.Tree.Reference.Deleted

open Core (Value Err Each)
open Control (Flow Out)

/-- 意味: 変数 `gone` を読む関数。 -/
def goneFn : Fn := ⟨variablePrefix ++ "gone", ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩
/-- 意味: 変数 `gone` を読む式。 -/
def readGone : Expr := .call goneFn boolTy []
/-- 意味: 定数 TRUE。 -/
def yes : Expr := .lit boolTy (.bool true) false 0
/-- 意味: 前から在るテーブル `kept`。INT64 の列 `y` を 1 つ持つ。 -/
def kept : Target := ⟨"kept", [Worked.col 1 "y"], []⟩
/-- 意味: `DELETE FROM kept WHERE gone`。 -/
def delete : Command := .dml kept (.delete readGone)
/-- 意味: 書かれたスクリプト。 -/
def code : Code := .seq (.declare ["gone"] (some boolTy) .keep (some yes)) (.seq (.tables [delete]) .skip)
/-- 意味: 構文木のスクリプト。場所は、`false` が DECLARE、`true` が DELETE。 -/
def flow : Flow Bool := .stmt false (.stmt true .done)
/-- 意味: スクリプトの前の `kept` の行。 -/
def rowsBefore : List (List Value) := [[some (.int 1)]]
/-- 意味: `kept` と、それを読むビュー `latest` の在る周り。`latest` の内容は、スクリプトが `kept` に書いたものによって変わる。関数の意味は、現在の時刻が `k` のとき `clock k` である。 -/
def world (clock : Nat → Meaning) : World where
  there n := some (n == "kept" || n == "latest")
  before st _ n r := (n = "kept" ∧ r = .ok (rowsBefore.map store)) ∨ (n = "latest" ∧ ∃ rows, (st.lookup "kept").getD (some rowsBefore) = some rows ∧ r = .ok (rows.map store))
  meaning k _ _ := clock k
  isZone _ := False
  read _ _ := .refused
  outside _ _ _ _ := False
  refuses _ _ := False
  gone _ _ _ := False
/-- 意味: DECLARE を読んだ文。 -/
def start : Assign := ⟨["gone"], [⟨1, "", "gone", boolTy⟩], [.col ⟨2, "", "gone", boolTy⟩ false], .project ⟨[⟨2, "", "gone", boolTy⟩], false, []⟩ [(⟨2, "", "gone", boolTy⟩, yes)] (.singleRow ⟨[], false, []⟩)⟩
/-- 意味: 読んだ文。要素ごとに 1 つ。 -/
def read : List (List ReadStmt) := [[⟨[], [], .set start⟩], [⟨[("gone", boolTy)], [], .other delete⟩]]
/-- 意味: 場所ごとに読んだもの。 -/
def places : Flow (Reading Bool) :=
  .stmt ⟨false, true, mark 1, typesOf [], .set start, .lit boolTy .null false 0⟩ (.stmt ⟨true, true, mark 2, typesOf [("gone", boolTy)], .other delete, .lit boolTy .null false 0⟩ .done)
/-- 意味: 場所の役目。 -/
def role (a : Bool) : Role := if a then .plain (.changes .delete "kept") else .declares ["gone"] (.declares (some (boolTy, .keep)))
/-- 意味: 変数のテーブルの名前であること。 -/
def held (n : String) : Bool := n == "gone"
/-- 意味: スクリプトの読む名前であり、書く名前。`latest` は当たらない。 -/
def used (n : String) : Prop := n = "kept"

theorem still (clock : Nat → Meaning) : (world clock).Still used used ((world clock).before []) := by
  intro st _ M n hn _ r
  cases hn
  simp [world]

/-- The view does change: the premise would not hold if the script read it. -/
theorem changes (clock : Nat → Meaning) : ¬ (world clock).Still (fun _ => True) used ((world clock).before []) := by
  intro h
  have := (h [("kept", some [])] (fun n hn => by
    rw [List.lookup_cons] at hn
    split at hn
    · rename_i e; exact (by simpa [used] using e)
    · exact absurd rfl hn) (clock 0) "latest" trivial rfl (.ok [])).1 (.inr ⟨rfl, [], rfl, rfl⟩)
  rcases this with ⟨h, -⟩ | ⟨-, rows, h, e⟩
  · exact absurd h (by decide)
  · cases h; cases e

theorem reads : flow.Reads (mark 0) false (withMeanings (marks 2) read) places :=
  .stmt (.stmt .done)

theorem says (clock : Nat → Meaning) : Says (world clock) role held {} code flow places { vars := [("gone", boolTy, .keep)] } := by
  refine .declare (ns := ["gone"]) (u := boolTy) (type := some boolTy) (l := .keep) (value := some yes) (xs := [_]) rfl (by decide) ⟨⟨⟨rfl, rfl, rfl, .bare nofun rfl⟩, yes, ⟨by decide +kernel, by decide +kernel, .inl (by decide +kernel), taken_keep (by decide +kernel)⟩, .same rfl (by decide +kernel)⟩, trivial⟩ rfl
    (by decide) (by simp) (by decide) ?_
  exact .stmt rfl (by decide +kernel) ⟨rfl, rfl, rfl, .bare (fun y hy => by cases List.mem_singleton.1 hy; rfl) rfl⟩ rfl rfl (.inl rfl) (by decide) .done

/-- **The premises of `job_permits` are met together by a script with a DELETE.**

題名: 前から在るテーブルの行を、変数を読む条件で消すスクリプトは、`job_permits` の前提をすべて満たし、書かれたスクリプトの成功するどの実行にも、読んだ文ごとの、後戻りしない時刻と意味があって、読んだスクリプトも、同じテーブルで終わりうるか、失敗しうる

変数:
* `clock` — 時刻ごとの、関数の意味。`hL`: 型の長さと桁数の制限を当てはめる関数が、文書のとおりである。Flowtract の与える意味では、いつも成り立つ（`limiting_meaning`）
* `k` — 追う深さ
* `t` — 書かれたスクリプトの終わりの状態 -/
theorem deleted_permits (clock : Nat → Meaning) (hL : ∀ k, (clock k).Limiting) {k : Nat} {t : Memory} (h : code.Succeeds (world clock) k {} t) :
    ∃ κ, Timed (fun _ k M => M = clock k) 0 2 κ ∧ ∃ r', flow.Reads (mark 0) false (withMeanings ((List.range 2).map fun i => (κ i).2) read) r' ∧
      ((∃ u, r'.Ends (Reference.losing noLoss (readings Bool) (world clock).there ((world clock).before [])) [] (.on u) ∧ ∃ j, Level (world clock) ((world clock).before []) held used { vars := [("gone", boolTy, .keep)] } t (u, j)) ∨
        ∃ u, r'.Ends (Reference.losing noLoss (readings Bool) (world clock).there ((world clock).before [])) [] (.fail u)) := by
  have hs := says clock
  refine ((job_permits (W := world clock) (S := (world clock).before []) (P := held) (rd := used) (wr := used) (Can := fun _ k M => M = clock k) (fun _ _ _ _ _ _ ⟨_, _, _, h⟩ => h) (fun _ _ => ⟨_, rfl⟩) (still clock)
    (fun M n r hn h => ?_) reads (code := code) (Γ := .first []) (hs.trail ▸ (said_matched (fun a j k ha => ?_) (fun a k M ha hM => ?_) hs (fun _ _ => trivial) _ ?_ ?_).weaker (Γ := .first []) fun _ _ _ => trivial) Like.start k).1 t h).imp fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, h.2.imp_left fun ⟨u, h1, j, h2, _⟩ => ⟨u, h1, j, h2⟩⟩⟩
  · have hn : n = "gone" := by simpa [held] using hn
    subst hn
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  · unfold Placed; rw [ite_eq_left ha]; exact ⟨⟨0, rfl⟩, fun _ _ => rfl⟩
  · unfold Placed at hM
    rw [ite_eq_left ha] at hM
    obtain ⟨⟨_, rfl⟩, _⟩ := hM
    exact hL _
  · have := numbered_map (fun x => x) places
    rw [this]; exact map_same places
  · intro a ha _
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨by simp [Expr.Meets], nofun, fun b hb => by cases hb; simp [start, yes, Scan.Meets, Computed.Meets, Expr.Meets]⟩
    · cases List.mem_singleton.1 ha
      refine ⟨by simp [Expr.Meets], fun c hc => ?_, nofun⟩
      cases hc
      exact ⟨by simp [delete, kept, readGone, Target.scan, Command.Meets, Dml.Meets, Scan.Meets, Expr.Meets, Exprs.Meets, Asks.within, used], fun n hn => List.mem_singleton.1 hn⟩

/-- 題名: そのスクリプトは、普通に終わり、`kept` を空にしうる

変数:
* `clock` — 時刻ごとの、関数の意味
* `n` — 追う深さ -/
theorem deleted_runs (clock : Nat → Meaning) (n : Nat) : ∃ t, code.Run (world clock) n {} (.on t) ∧ t.tables = [("kept", some [])] := by
  let m1 : Memory := ({} : Memory).declare boolTy .keep [("gone", some (.bool true))]
  suffices h : ∀ below, Code.Step (world clock) below code {} (.on { m1 with tables := [("kept", some [])] }) by
    exact ⟨{ m1 with tables := [("kept", some [])] }, by cases n <;> exact h _, rfl⟩
  intro below
  refine .inl ⟨m1, ?_, .inl ⟨_, ?_, rfl⟩⟩
  · refine (ite_eq_right (by decide)).mpr ((ite_eq_right (by decide)).mpr ⟨[{}], {}, rfl, passing_self _ 1, .inl ⟨.ok [some (.bool true)], ⟨[some (.ok (some (.bool true)))], ?_, .inl ⟨[_], rfl, rfl⟩⟩, rfl⟩⟩)
    exact ⟨⟨clock 0, rfl, some (.ok (some (.bool true))), .lit rfl, some (.ok (some (.bool true))), rfl, .ok (some (.bool true)), .inl rfl, rfl⟩, trivial⟩
  · have hx : ∀ r x, Expr.Ev (m1.meaning (clock 0)) x .empty r readGone (.ok (some (.bool true))) := fun r x => by
      refine .call (by decide +kernel) .nil ?_
      have hv : (goneFn : Fn).variable? = some "gone" := by decide +kernel
      simp only [Memory.meaning, Meaning.reading]
      rw [show Fn.variable? _ = some "gone" from hv]
      exact .inl ⟨trivial, _, rfl, rfl⟩
    refine .inr ⟨fun h => (by cases h.1), _, clock 0, .refl, rfl, .inl ⟨.ok _, ⟨some (.ok _), ?_, rfl⟩, rfl⟩⟩
    refine .run (c := delete) (rs := [[]]) trivial (.dml ⟨.ok [], .delete (ts := [Asn.of [1] [some (.int 1)]]) (vs := [some (.bool true)]) (kept := []) ?_ ⟨hx _ _, trivial⟩ trivial (.refl _), rfl⟩)
    exact .table (.inl ⟨rfl, rfl⟩) rfl (.refl _)

end Flowtract.GoogleSql.Tree.Reference.Deleted

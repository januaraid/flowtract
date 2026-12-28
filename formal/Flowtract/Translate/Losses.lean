import Flowtract.Translate.Sends

/-!
# Flowtract.Translate.Losses — the theorems about lost rows hold for what the conversion writes

`Tree.Stmt.losses_ev`, `Tree.Dml.losses_ev`, `Tree.Fading.scan_ok` and `Tree.Target.lose_some` ask two things: that no contract of the project has the
name of a function the condition about the age is written with (`Tree.Aging.Free`), and that the rows of the table have values in the columns
that have a value in the model, the partitioning column one of its type (`Tree.Fading.Full`). Both hold for the declarations of a conversion.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Each)

/-- 題名: 期限で消えうる行を決める条件に使う関数の名前を、契約が取ることは無い

変数:
* `D` — 解析木の宣言
* `cs` — プロジェクトの契約の並び -/
theorem ages_free {D : GoogleSql.Tree.Decls} {cs : List ContractDecl} (h : D.externs = externs cs) : GoogleSql.Tree.Aging.Free D := by
  have hu : ∀ n ∈ GoogleSql.Tree.Aging.names, GoogleSql.Tree.hasMeaning (GoogleSql.Tree.builtin n).name = true := by decide +kernel
  intro n hn
  rw [h]
  refine List.all_eq_true.2 fun e he => decide_eq_true fun hs => ?_
  have h1 := (externs_not_builtin cs e he n hs).2
  rw [hs] at h1
  rw [hu n hn] at h1; cases h1

/-- 題名: マテリアライズドビューの、保存した値と計算した値の違いを書く式に使う関数の名前を、契約が取ることは無い

変数:
* `D` — 解析木の宣言
* `cs` — プロジェクトの契約の並び -/
theorem answers_free {D : GoogleSql.Tree.Decls} {cs : List ContractDecl} (h : D.externs = externs cs) :
    ∀ n ∈ GoogleSql.Tree.answerNames, GoogleSql.Tree.Extern.leaves D.externs (GoogleSql.Tree.builtin n) = true := by
  have hu : ∀ n ∈ GoogleSql.Tree.answerNames, GoogleSql.Tree.hasMeaning (GoogleSql.Tree.builtin n).name = true := by decide +kernel
  intro n hn
  rw [h]
  refine List.all_eq_true.2 fun e he => decide_eq_true fun hs => ?_
  have h1 := (externs_not_builtin cs e he n hs).2
  rw [hs, hu n hn] at h1; cases h1

/-- 題名: 宣言のとおりの行を持つテーブルは、期限の規則が前提とする形をしている

値の意味を持つ列のすべてに値があり、分割の列の値は、日付か時刻である。

変数:
* `t` — 宣言された、行が期限で消えるテーブル。例: `p.stg.events`
* `f` — その、消えうる行の規則
* `rows` — テーブルの行 -/
theorem expiring_full {U : Type} {t : Schema.Table} {f : GoogleSql.Tree.Fading} (hf : f ∈ expiring [t]) {rows : List (FullRow U)} (hr : ∀ r ∈ rows, r.Fits t.columns)
    (ht : ∀ r ∈ rows, ∀ (i : Nat) c T v, t.columns[i]? = some c → columnType? c = some T → r.stored i = some v → v.HasType T) :
    f.Full (rows.map FullRow.stored) := by
  let ty (c : Schema.Column) : GoogleSql.Tree.Ty := ((columnType? c).map GoogleSql.Tree.plainTy).getD (.simple "")
  let cols := t.columns.map fun c => (c.name, ty c)
  have hty : ∀ c, (ty c).sql? = columnType? c := by
    intro c
    show (((columnType? c).map GoogleSql.Tree.plainTy).getD (.simple "")).sql? = _
    cases columnType? c with
    | none => rfl
    | some T => exact GoogleSql.Tree.plainTy_sql T
  have hof : GoogleSql.Tree.Fading.of t.table cols t.expires = some f := by simpa [expiring, fadingOf] using hf
  have hplaces : f.places = (cols.zipIdx.filter fun c => c.1.2.sql?.isSome).map (·.2) := by
    unfold GoogleSql.Tree.Fading.of at hof
    split at hof
    · cases hof
    · cases hof; rfl
    · cases hof; rfl
  have hcols : ∀ i : Nat, cols[i]? = (t.columns[i]?).map fun c => (c.name, ty c) := fun i => List.getElem?_map ..
  have hin : ∀ i, f.places.contains i = ((t.columns[i]?).any fun c => (columnType? c).isSome) := by
    intro i
    rw [Bool.eq_iff_iff, List.contains_iff_mem, hplaces]
    simp only [List.mem_map, List.mem_filter, Prod.exists, exists_eq_right, List.mem_zipIdx_iff_getElem?, hcols]
    cases h : t.columns[i]? with
    | none => simp
    | some c =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Option.any_some]
      exact ⟨fun ⟨_, _, ⟨_, e⟩, h⟩ => by rw [← hty, e]; exact h, fun h => ⟨_, _, ⟨rfl, rfl⟩, by rw [hty]; exact h⟩⟩
  intro s hs
  obtain ⟨r, hr1, rfl⟩ := List.mem_map.1 hs
  refine ⟨fun i => ?_, fun a ha v hv => ?_⟩
  · rw [hin]
    cases h : t.columns[i]? with
    | none =>
      have hl := Each.length (hr r hr1)
      have : r[i]? = none := List.getElem?_eq_none (hl ▸ List.getElem?_eq_none_iff.1 h)
      simp [FullRow.stored, this]
    | some c =>
      obtain ⟨x, h1, h2⟩ := GoogleSql.Core.Each.get (hr r hr1) h
      cases x <;> simp_all [FullRow.stored]
  · obtain ⟨h1, -⟩ := GoogleSql.Tree.Fading.rule_some ha
    have hag : f.aging = some a := (Option.filter_eq_some_iff.1 ha).1
    have : ∃ x : (String × GoogleSql.Tree.Ty) × Nat, x ∈ cols.zipIdx ∧ a.at = x.2 ∧ a.type = x.1.2 := by
      unfold GoogleSql.Tree.Fading.of at hof
      split at hof
      · cases hof
      · cases hof; cases hag
      · cases hof
        obtain ⟨x, h3, h4⟩ := Option.map_eq_some_iff.1 hag
        cases h4
        exact ⟨x, List.mem_of_find?_eq_some h3, rfl, rfl⟩
    obtain ⟨x, h3, h4, h5⟩ := this
    have h6 := List.mem_zipIdx_iff_getElem?.1 h3
    rw [hcols, ← h4] at h6
    obtain ⟨c, h7, h8⟩ := Option.map_eq_some_iff.1 h6
    have h9 : ty c = a.type := by rw [h5, ← h8]
    have h10 := hty c
    rw [h9] at h10
    have key : ∀ T, columnType? c = some T → v.HasType T := fun T hT => ht r hr1 _ c T v h7 hT hv
    simp only [GoogleSql.Tree.Aging.fits, Bool.and_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1.1.2 with e | e | e
    · rw [e] at h10; exact .inl (key _ h10.symm)
    · rw [e] at h10; exact .inr (.inl (key _ h10.symm))
    · rw [e] at h10; exact .inr (.inr (key _ h10.symm))

/-- **The expiration of the other declarations only adds runs.** Whatever rows a table can lose by its own declaration, it can lose by the one the model takes.

題名: 同じ行についてのほかの宣言の期限を加えても、許される行の消え方は増えるだけで、減らない

期限の無い宣言では、行は 1 つも消えない。

変数:
* `ages` — 行が期限で消えると宣言されたテーブル
* `t` — 入力テーブルの宣言。例: `p.raw.log_*`
* `cols` — その列の名前と型
* `now` — 文が始まった時点
* `rows` — テーブルの行
* `left` — 消えずに残った行 -/
theorem aged_lost (ages : List Schema.Table) (t : Schema.Table) (cols : List (String × GoogleSql.Tree.Ty)) (now : Int) (rows left : List (Nat → Option GoogleSql.Core.Value))
    (h : GoogleSql.Tree.Lost (fun r => ∃ f, GoogleSql.Tree.Fading.of t.table cols t.expires = some f ∧ f.May now r) rows left) :
    GoogleSql.Tree.Lost (fun r => ∃ f, GoogleSql.Tree.Fading.of t.table cols (aged ages t).expires = some f ∧ f.May now r) rows left := by
  rcases (aged_same ages t).2.2 with e | e
  · rw [e]; exact h
  · rw [e]; exact h.mono fun r _ _ => ⟨_, rfl, fun _ h => by cases h⟩

end Flowtract.Translate

import Flowtract.Translate.SwapCheck
import Flowtract.GoogleSql.Tree.Script.CopyLaid

/-!
# Flowtract.Translate.CopyCuts — every partition Flowtract writes for a copy is one the check reads

`Adapter.PartitionSpec.wrapped` writes the partition of a row as a call. `cutOf?` reads that call as a cut, and the check of the statements in place of the copy jobs refuses
what it cannot read. `cut_written` says for every type and every unit a declaration can have that the call is read, and as the function the declaration means (`slicingOf`), so a change
of what a call means (`calledFor`) cannot make the check refuse one of them unnoticed: the proof would fail.

What the analyzer answers for the text is trusted: the function named in the text, its signature, and the unit as a constant.
-/

namespace Flowtract.Translate

open GoogleSql.Tree (Expr Fn Ty Col cutOf? plainOp? partOf typedOf calledFor calledOp)
open GoogleSql.Core (TimeFn TimePart)

/-- 意味: 分割の値の式で、`PartitionSpec.wrapped` が書く関数の名前。例: `timestamp_trunc`、日ごとの DATE の列では `date`。 -/
def cutName (p : Adapter.PartitionSpec) : String := if p.truncated then p.dataType ++ "_trunc" else p.dataType

/-- 意味: 時刻や日付の分割の宣言が、受け付ける型と細かさを持つこと。 -/
def TimeDivided (p : Adapter.PartitionSpec) : Prop := p.dataType ∈ ["date", "datetime", "timestamp"] ∧ p.granularity ∈ ["hour", "day", "month", "year"]

/-- The text that is written is a call of `cutName` with the column, and with the unit where the column is cut. -/
theorem wrapped_call {p : Adapter.PartitionSpec} (h : TimeDivided p) (q : String) :
    p.wrapped q = cutName p ++ "(" ++ q ++ p.field ++ (if p.truncated then ", " ++ p.granularity else "") ++ ")" := by
  obtain ⟨field, type, unit, range⟩ := p
  obtain ⟨h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp [Adapter.PartitionSpec.wrapped, Adapter.PartitionSpec.rendered, Adapter.PartitionSpec.truncated, cutName, String.append_assoc]

/-- The table of the functions, for all twelve pairs of a type and a unit: what the call means is what the declaration means. -/
theorem cut_table : ∀ type ∈ ["date", "datetime", "timestamp"], ∀ unit ∈ ["hour", "day", "month", "year"],
    let p : Adapter.PartitionSpec := { field := "", dataType := type, granularity := unit }
    ∃ k, slicingOf p = some (.by_ (.lib (.time k))) ∧ (k = .dateOf ∨ ∃ u, k = .trunc u) ∧
      ("GoogleSQL:" ++ cutName p) ∉ GoogleSql.Tree.lazyNames ∧ GoogleSql.Tree.freshOf ("GoogleSQL:" ++ cutName p) = none ∧
      (p.truncated = true → ("GoogleSQL:" ++ cutName p) ∉ GoogleSql.Tree.typedAll) ∧ (p.truncated = false → "GoogleSQL:" ++ cutName p = "GoogleSQL:date") ∧
      ∀ t ∈ [GoogleSql.Core.SqlType.date, .datetime, .timestamp],
        calledOp ("GoogleSQL:" ++ cutName p) (if p.truncated then ((partitionPart unit).map fun u => (u.num : Int)).toList else []) false (some t) 1 = some (.fn (.lib (.time k))) := by
  intro type h1 unit h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    first
    | exact ⟨.dateOf, by decide +kernel, .inl rfl, by decide +kernel⟩
    | exact ⟨.trunc .hour, by decide +kernel, .inr ⟨_, rfl⟩, by decide +kernel⟩
    | exact ⟨.trunc .day, by decide +kernel, .inr ⟨_, rfl⟩, by decide +kernel⟩
    | exact ⟨.trunc .month, by decide +kernel, .inr ⟨_, rfl⟩, by decide +kernel⟩
    | exact ⟨.trunc .year, by decide +kernel, .inr ⟨_, rfl⟩, by decide +kernel⟩

/-- **The check reads every partition that is written, as the function the declaration means.**

意味: 分割の宣言 `p` の型が DATE、DATETIME、TIMESTAMP のどれか、細かさが時、日、月、年のどれかなら、分割の値として書く式（`wrapped_call`）への、解析器の答えの呼び出し `f(c, …)` は、`cutOf?` が読め、
読んだ関数は、宣言の定める分割の仕方（`slicingOf`）である。`hf` は、答えの関数が、書いた名前のものであること、`ha` は、`DATE(c)` の引数の型が DATE であること、`hu` は、細かさが定数として
渡されること、`he` は、契約がその関数を定めていないこと。 -/
theorem cut_written {p : Adapter.PartitionSpec} (h : TimeDivided p) {env : GoogleSql.Tree.Env} {f : Fn} {t : Ty} {c : Col} {us : List Expr} {r : GoogleSql.Core.SqlType}
    (hf : f.name = "GoogleSQL:" ++ cutName p) (hs : f.safe = false) (ht : t.sql? = some r) (hr : r ∈ [GoogleSql.Core.SqlType.date, .datetime, .timestamp])
    (ha : p.truncated = false → GoogleSql.Tree.expand f.sig.args [] = [some (.simple "DATE")]) (hu : us.all (fun u => (partOf u).isSome) = true)
    (hp : us.filterMap partOf = if p.truncated then ((partitionPart p.granularity).map fun u => (u.num : Int)).toList else []) (he : env.outside f.name f.sig = false) :
    ∃ k, slicingOf p = some (.by_ (.lib (.time k))) ∧ cutOf? env (.call f t (.col c false :: us)) = some (k, c) := by
  obtain ⟨k, h1, h2, h3, h4, h5, h6, h7⟩ := cut_table p.dataType h.1 p.granularity h.2
  have same : slicingOf p = slicingOf { field := "", dataType := p.dataType, granularity := p.granularity } := by
    have : (p.dataType == "int64") = false := by
      have := h.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e | e <;> rw [e] <;> rfl
    simp only [slicingOf, this]; rfl
  have untyped : typedOf f = none := by
    cases e : typedOf f with
    | none => rfl
    | some g =>
      cases b : p.truncated with
      | true => exact absurd (hf ▸ GoogleSql.Tree.typedOf_name e) (h5 b)
      | false =>
        have n : f.name = "GoogleSQL:date" := hf.trans (h6 b)
        have : typedOf f = none := by
          unfold typedOf
          rw [ha b, n]
          cases f.sig.ret.type.bind (·.sql?) <;> rfl
        rw [this] at e; cases e
  refine ⟨k, same.trans h1, ?_⟩
  have op : plainOp? env f (us.filterMap partOf) t 1 = some (.fn (.lib (.time k))) := by
    unfold plainOp? calledFor
    rw [ite_eq_right (by rw [hf] at he ⊢; simp only [not_or]; exact ⟨h3, by rw [show GoogleSql.Tree.freshOf ("GoogleSQL:" ++ cutName p) = none from h4]; nofun, by rw [he]; nofun⟩), untyped, hf, hs, ht, hp]
    exact h7 r hr
  simp only [cutOf?, hu, ↓reduceIte, op]
  rcases h2 with rfl | ⟨u, rfl⟩ <;> rfl

end Flowtract.Translate

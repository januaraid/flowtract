import Flowtract.GoogleSql.Tree.Keys
import Flowtract.GoogleSql.Tree.Mean
import Flowtract.GoogleSql.Core.GroupKey

/-!
# Flowtract.GoogleSql.Tree.KeysMean — what the parts the reader adds for GROUP BY mean

`Tree.Keys` writes a grouping by values that are equal without being the same as a grouping by a text, and shows ANY_VALUE of the column. Here:
two values get one text exactly if the documentation puts them into one group, and what is shown is a value of the group, any of them.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Value Res Datum)

variable {D : Decls} {w : World} {node : String}

/-- 題名: GROUP BY のキーに付け加えた関数の値が等しいのは、2 つの値が同じ組に入るとき、かつそのときに限る

変数:
* `D` — 変換が使う宣言
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `a` — 1 つ目の値
* `b` — 2 つ目の値
* `r` — 1 つ目の値に対して許される結果
* `s` — 2 つ目の値に対して許される結果 -/
theorem key_same_group (h : D.extern? groupKeyName (addedFn groupKeyName).sig = none) {a b : Value} {r s : Res}
    (hr : (meaning D w node).scalar (addedFn groupKeyName) [] (.simple "STRING") [a] r)
    (hs : (meaning D w node).scalar (addedFn groupKeyName) [] (.simple "STRING") [b] s) :
    r = s ↔ Datum.sameGroupOpt a b = true := by
  have key : ∀ {v : Value} {r : Res}, (meaning D w node).scalar (addedFn groupKeyName) [] (.simple "STRING") [v] r → r = .ok v.groupText := by
    intro v r h1
    have hc : scalarCallee D (addedFn groupKeyName) = none := by
      unfold scalarCallee; rw [show D.extern? (addedFn groupKeyName).name (addedFn groupKeyName).sig = none from h]; rfl
    have hf : freshOf groupKeyName = none := by decide +kernel
    have ho : calledOp groupKeyName [] false (Ty.simple "STRING").sql? 1 = some (.fn (.lib (.other .groupKey))) := by decide +kernel
    simp only [meaning, hc, show freshOf (addedFn groupKeyName).name = none from hf] at h1
    obtain ⟨op, h2, rfl⟩ := h1
    cases ho.symm.trans h2
    rfl
  rw [key hr, key hs]
  exact ⟨fun e => Core.groupText_sameGroup.1 (Except.ok.inj e), fun e => congrArg _ (Core.groupText_sameGroup.2 e)⟩

theorem sameGroup_none {a b : Value} (h : Datum.sameGroupOpt a b = true) : a.isSome = b.isSome := by
  cases a <;> cases b <;> first | rfl | cases h

/-- 題名: 組の列に表示される値として許されるのは、その組の行の値のどれかであり、どの行の値も許される

変数:
* `D` — 変換が使う宣言
* `w` — 外部の関数の答え
* `node` — ノードの名前
* `t` — 列の型
* `us` — 組の行の、キーの値の並び
* `r` — 結果 -/
theorem shown_of_group (h : D.extern? "GoogleSQL:any_value" (addedFn "GoogleSQL:any_value").sig = none) {t : Ty} (ht : t.sql?.isSome = true) {us : List Value} (hn : us ≠ [])
    (hs : ∀ a ∈ us, ∀ b ∈ us, Datum.sameGroupOpt a b = true) (r : Res) :
    (∃ used, ReadRows (addedFn "GoogleSQL:any_value") 1 false "" none [] none (us.map fun v => [v]) used ∧
      (meaning D w node).agg (addedFn "GoogleSQL:any_value") t used r) ↔ ∃ v ∈ us, r = .ok v := by
  obtain ⟨ty, ht⟩ := Option.isSome_iff_exists.1 ht
  have ha : ∀ used : List (List Value), (meaning D w node).agg (addedFn "GoogleSQL:any_value") t used r ↔
      r = .ok ((Core.nonNull (Core.firstCol used)).headD none) := fun used => by
    have e : aggOf "GoogleSQL:any_value" ty = some .anyValue := rfl
    simp only [meaning, show D.extern? "GoogleSQL:any_value" (addedFn "GoogleSQL:any_value").sig = none from h, ht,
      Option.bind_some, show (addedFn "GoogleSQL:any_value").name = "GoogleSQL:any_value" from rfl, e, Option.some.injEq, exists_eq_left',
      Core.AggFn.run, Core.Shuffle.still_run, Core.EDen.Out, Core.EDen.pure, List.not_mem_nil, false_and, exists_false, false_or, true_and]
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨(.top node), default, rfl, h⟩⟩
  -- The first value that is not NULL of a list of the group.
  have hd : ∀ v us', (∀ u ∈ us', u.isSome = v.isSome) → (Core.nonNull (v :: us')).headD none = v := fun v us' hu => by
    cases v with
    | some d => rfl
    | none =>
      have : Core.nonNull (none :: us') = [] := by
        refine List.filter_eq_nil_iff.2 fun u hm => ?_
        rcases List.mem_cons.1 hm with rfl | hm
        · simp
        · simp [hu u hm]
      rw [this]; rfl
  have hf : ∀ l : List Value, Core.firstCol (l.map fun v => [v]) = l := fun l => by
    simp [Core.firstCol, List.map_map, Function.comp_def]
  have hone : ∀ {us' : List Value} {v}, (v :: us').Perm us → (Core.nonNull (Core.firstCol ((v :: us').map fun v => [v]))).headD none = v :=
    fun {us' v} hp => by
      rw [hf]
      exact hd v us' fun u hu => sameGroup_none (hs u (hp.mem_iff.1 (.tail _ hu)) v (hp.mem_iff.1 (.head _)))
  have read : ∀ used, ReadRows (addedFn "GoogleSQL:any_value") 1 false "" none [] none (us.map fun v => [v]) used ↔
      ∃ us' : List Value, us'.Perm us ∧ used = us'.map fun v => [v] := fun used => by
    have cut : ∀ l : List Value, (l.map fun v => [v]).map (·.take 1) = l.map fun v => [v] := fun l => by simp [List.map_map, Function.comp_def]
    simp only [ReadRows, ReadOf, ReadFrom.bare, CountOf, nullsRead, chosenRows, withoutNulls, once, Option.isSome_none, Bool.false_eq_true, false_and, ↓reduceIte]
    constructor
    · rintro ⟨rows', n, rfl, -, -, hp, -, rfl⟩
      have e : (rows'.map (·.headD none)).map (fun v => [v]) = rows' := by
        rw [List.map_map]
        refine (List.map_congr_left fun r hr => ?_).trans (List.map_id _)
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hr)
        rfl
      have hu := hp.map (·.headD none)
      rw [List.map_map, show ((·.headD none) ∘ fun v : Value => [v]) = id from rfl, List.map_id] at hu
      have c := cut (rows'.map (·.headD none))
      rw [e] at c
      exact ⟨_, hu, c.trans e.symm⟩
    · rintro ⟨us', hu, rfl⟩
      refine ⟨us'.map fun v => [v], none, rfl, nofun, nofun, hu.map _, ?_, (cut us').symm⟩
      exact List.pairwise_of_forall fun _ _ => by simp [KeysBefore]
  constructor
  · rintro ⟨used, h1, h2⟩
    obtain ⟨us', hp, rfl⟩ := (read _).1 h1
    rw [ha] at h2
    cases us' with
    | nil => exact absurd (List.nil_perm.1 hp) hn
    | cons v us' => exact ⟨v, hp.mem_iff.1 (.head _), h2.trans (congrArg _ (hone hp))⟩
  · rintro ⟨v, hv, rfl⟩
    have hp := (List.perm_cons_erase hv).symm
    exact ⟨_, (read _).2 ⟨_, hp, rfl⟩, (ha _).2 (congrArg _ (hone hp).symm)⟩

end Flowtract.GoogleSql.Tree

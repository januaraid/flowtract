import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.OneRow — a table function that gives one row per input row

Most functions of BigQuery ML and AI that take a table copy every input row and add columns. Under a
contract with exactly one row per call, the calls lose no row and repeat none, whatever they answer.
-/

namespace Flowtract.GoogleSql.Core

/-- 題名: 1 行に 1 行を返す契約のもとでは、表関数の結果は、入力の行それぞれに列を付け足したものである

**Under a contract with exactly one row per call, every input row occurs once in the result**, with some values
added: of the declared output types, and as the clause `allows` of the contract says.

変数:
* `c` — 相手の契約。例: `ML.PREDICT` が、入力の 1 行に、列 `score` を付けた 1 行を返す
* `is` — 関数が受け取る列の、入力の行での位置。例: 0 と 1
* `ts` — 入力の行の列の型。例: `[INT64, INT64, STRING]`
* `i`、`t` — 契約の入力の列の型と、付け足す列の名前と型。例: `[INT64, INT64]` と `score FLOAT64`
* `he` — エラーが起こりえないこと。`Closure.Steps.table` が渡す -/
theorem Rel.rowwise_once {D : Decls} {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {f : Callee} {consts : Row}
    {is : List Nat} {n : Nat} {q : Rel} {c : Contract} {ts i : List SqlType} {t : List (String × SqlType)} (hw : w.Conforms D.contracts)
    (hc : D.contract? f = some c) (hf : c.form = .rowwise i t) (h1 : c.rows = ⟨1, some 1⟩) (hk : consts.Typed c.consts)
    (hi : is.map (ts[·]?) = i.map some) (hq : ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, r.Typed ts)
    (he : ((Rel.rowwise f consts is n q).den w db ch s o.full).errs = []) :
    ∃ added : Row × Nat → Row, (∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, (added x).Typed (t.map (·.2)) ∧ c.allows ⟨consts, [Den.argRow is x.1]⟩ [added x]) ∧
      ((Rel.rowwise f consts is n q).den w db ch s o.full).rows =
        (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx.map fun x => x.1 ++ added x := by
  obtain ⟨-, hok, hr⟩ := Rel.rowwise_rows he
  have one : ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows.zipIdx, ∃ r : Row, (r.Typed (t.map (·.2)) ∧ c.allows ⟨consts, [Den.argRow is x.1]⟩ [r]) ∧
      Den.outRows (extRun w f consts s x.2 [Den.argRow is x.1]) = [r] := fun x hx => by
    obtain ⟨u, hu⟩ := hok x hx
    have := Decls.answer hw hc ((s.at 1).at x.2) ⟨consts, [Den.argRow is x.1]⟩
      ⟨hk, fun r hr => by rw [List.mem_singleton.1 hr, hf]; exact Den.argRow_typed (hq _ (List.fst_mem_of_mem_zipIdx hx)) hi, fun _ => rfl⟩
    rw [show w.ext _ _ ⟨consts, [Den.argRow is x.1]⟩ = .ok u from hu] at this
    obtain ⟨⟨ht, hn⟩, hall⟩ := this
    rw [hf] at ht hn
    rw [h1] at hn
    have hl : u.length = 1 := Nat.le_antisymm (hn.2 1 rfl) hn.1
    match u, hl with
    | [r], _ => exact ⟨r, ⟨ht r List.mem_cons_self, hall⟩, by rw [hu]; rfl⟩
  refine ⟨fun x => ((Den.outRows (extRun w f consts s x.2 [Den.argRow is x.1])).headD []), fun x hx => ?_, ?_⟩
  · obtain ⟨r, h, e⟩ := one x hx
    dsimp only; rw [e]; exact h
  · rw [hr, List.map_eq_flatMap]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun x hx => ?_)
    obtain ⟨r, -, e⟩ := one x hx
    rw [e]; rfl

/-- 題名: 1 行に 1 行を返す表関数の結果から入力の列だけを読むと、入力から読んだものと同じになる

**What is read of the input columns only is read of every input row once.**

変数:
* `ts` — 入力の行の列の型。例: `[INT64, INT64, STRING]`
* `g` — 入力の列だけを読む関数。例: 先頭の列の値
* `hg` — 付け足した列が、`g` の結果を変えないこと -/
theorem Rel.rowwise_once_map {D : Decls} {w : World} {db : Database} {ch : Choice} {s : Site} {o : Row} {f : Callee} {consts : Row}
    {is : List Nat} {n : Nat} {q : Rel} {c : Contract} {ts i : List SqlType} {t : List (String × SqlType)} (hw : w.Conforms D.contracts)
    (hc : D.contract? f = some c) (hf : c.form = .rowwise i t) (h1 : c.rows = ⟨1, some 1⟩) (hk : consts.Typed c.consts)
    (hi : is.map (ts[·]?) = i.map some) (hq : ∀ r ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, r.Typed ts)
    (he : ((Rel.rowwise f consts is n q).den w db ch s o.full).errs = []) {α : Type} (g : Row → α)
    (hg : ∀ r a : Row, r.Typed ts → g (r ++ a) = g r) :
    ((Rel.rowwise f consts is n q).den w db ch s o.full).rows.map g = (q.den w db (ch.kid 0) (s.at 0) o.full).rows.map g := by
  obtain ⟨added, -, e⟩ := Rel.rowwise_once hw hc hf h1 hk hi hq he
  rw [e, List.map_map, ← zipIdx_map_with g _ 0]
  exact List.map_congr_left fun x hx => hg _ _ (hq _ (List.fst_mem_of_mem_zipIdx hx))

end Flowtract.GoogleSql.Core

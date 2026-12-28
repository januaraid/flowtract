import Flowtract.Verify.CauseFacts
import Flowtract.GoogleSql.Core.WrittenRun

/-!
# Flowtract.Verify.ErrorsApart — errors of the written order, and errors only an early evaluation permits

Normal execution excludes every error the model permits. Such an error is of one of two kinds: the evaluation in which every condition stays where the
query has it has no result; or that evaluation has one, and only what the model leaves to the engine beyond it (a condition or expression evaluated
earlier, a part computed that is not needed) permits the error. `Verify.errors_apart` says that the two kinds together are all of them.

`Counterexample.writtenOrder` says which kind a counterexample shows, computed from its data.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core

variable {m : Model} {all : List GoogleSql.Core.Contract} {as : List AssumptionDef} {cx : Counterexample} {base E : RunWorld} {db : Database}
  {st : Nat → Step}

/-- 題名: ある入力と実行の状況でエラーが起こりうるのは、書かれた順の評価が失敗するときか、書かれた順の評価は成功し、早い評価などだけがエラーを許すときである。正常実行は、この両方を除く

**The two kinds of errors are all of them**, for one input and one world. A failing evaluation in the written order is among what the runs permit, so
excluding the errors of the runs excludes it.

変数:
* `m` — 形式モデル。例: `DIV(10, amount)` を選び、`amount > 0` で絞る `mart.rates` のモデル
* `all`、`as` — 契約の定数と、前提の並び。例: どちらもなし
* `E`、`db` — 実行の世界と、入力。例: 金額が `0` の注文 1 件（書かれた順の評価は成功し、エラーは早い評価だけが許す） -/
theorem errors_apart (hw : Closure.WellTyped (m.decls all) m.nodes) (h : ∀ st, Runs m all as E db st) :
    (∃ st, (m.run E db st).errs ≠ []) ↔
      (∃ st, (m.written E db st).ok = false) ∨ ∃ st, (m.written E db st).ok = true ∧ (m.run E db st).errs ≠ [] := by
  constructor
  · rintro ⟨st, he⟩
    cases hk : (m.written E db st).ok with
    | false => exact .inl ⟨st, hk⟩
    | true => exact .inr ⟨st, hk, he⟩
  · rintro (⟨st, hk⟩ | ⟨st, -, he⟩)
    · refine Classical.byContradiction fun hn => ?_
      have hc : ∀ st, (m.run E db st).errs = [] := fun st => Classical.byContradiction fun he => hn ⟨st, he⟩
      have := (Closure.written_of_clean hw (h st).world (h st).input.1.fits hc st).1
      unfold Model.written at hk
      rw [this] at hk; cases hk
    · exact ⟨st, he⟩

/-- **Whether the evaluation in the written order shows the same.** For data that claim it, the kernel confirmed it. Else Flowtract computes the run with
the data that takes no choice of the engine, and the evaluation of the same data in the written order.

意味: 反例の示すことが、書かれた順の評価でも起こるか。
* 真 — 起こる。データがそう主張しているか、データのとおりでエンジンが何も選ばない評価を、書かれた順で計算すると、同じことが示される。
* 偽 — その評価は結果を持ち、データの示すことにならない。示されたことは、モデルが早い評価などを許すことによってだけ起こる。
* なし — 決まらない。エンジンが何も選ばない実行がデータの示すとおりにならないか、書かれた順の評価も失敗するが、それが同じ失敗とは言えない（式とは別に計算する副問い合わせの失敗など）。

例: WHERE が除く行の上の割り算の失敗は、偽。 -/
def Counterexample.writtenOrder (m : Model) (cx : Counterexample) : Option Bool :=
  match cx.reference with
  | .written => some true
  | .early =>
    let E := cx.world plainWorld
    let st : Nat → Step := fun _ => {}
    if cx.shown.Of (m.run E cx.db st) then
      if cx.WrittenShows m E st then some true else if (m.written E cx.db st).ok then some false else none
    else none

/-- 題名: 確認された反例について、書かれた順の評価でも起こるとするのは、そのとおりの評価があるときであり、早い評価などだけが許すとするのは、同じデータの書かれた順の評価が結果を持ち、示されたことにならないときである

**What a report says about the order of evaluation is computed from a run with the data**, or was confirmed by the kernel.

変数:
* `m` — 形式モデル。例: `DIV(10, amount)` を選び、`amount > 0` で絞る `mart.rates` のモデル
* `all`、`as` — 契約の定数と、前提の並び
* `cx` — 反例のデータ。例: 金額が `0` の注文 1 件と、0 による除算
* `base`、`st` — データに書いていない答えと実行日、エンジンの選択 -/
theorem writtenOrder_fact (hp : cx.Presents m all as base st) :
    (cx.writtenOrder m = some true → ∃ other st', cx.WrittenShows m (cx.world other) st') ∧
      (cx.writtenOrder m = some false → ∃ other st', cx.shown.Of (m.run (cx.world other) cx.db st') ∧
        (m.written (cx.world other) cx.db st').ok = true ∧ ¬ cx.WrittenShows m (cx.world other) st') := by
  unfold Counterexample.writtenOrder
  cases hr : cx.reference with
  | written =>
    obtain ⟨st', h⟩ := hp.written hr
    exact ⟨fun _ => ⟨base, st', h base⟩, nofun⟩
  | early =>
    dsimp only
    split
    · rename_i hs
      split
      · rename_i hw
        exact ⟨fun _ => ⟨plainWorld, _, hw⟩, nofun⟩
      · rename_i hw
        split
        · rename_i hk
          exact ⟨nofun, fun _ => ⟨plainWorld, _, hs, hk, hw⟩⟩
        · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩

end Flowtract.Verify

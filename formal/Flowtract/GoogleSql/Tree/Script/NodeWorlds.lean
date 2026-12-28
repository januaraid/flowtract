import Flowtract.GoogleSql.Core.Closure
import Flowtract.GoogleSql.Tree.Mean

/-!
# One world for statements that were given worlds one by one

A goal speaks about one `RunWorld`: a clock and the values of functions per node, and the answers of the external processing per place. `RunWorld.with` puts the worlds of single nodes together, and `meaning_with`
says that every node then has the meaning of its own world: a meaning asks the world at the places of its node only (`meaning_local`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: `E` のうち、`ns` のノードでの時刻、関数の値、外部の処理の答えを、ノードごとの世界 `w` のものに替えたもの。 -/
def RunWorld.with (E : RunWorld) (ns : List String) (w : String → World) : RunWorld where
  day n := if n ∈ ns then (w n).env.toClock else E.day n
  fns := E.fns
  own n := if n ∈ ns then (w n).env.fns else E.own n
  ext s := if s.node ∈ ns then (w s.node).ext s else E.ext s

/-- 意味: 世界 `w` で、どの実行でも同じ値を返す関数（`BuiltinFn.lasting`）が、`F` のとおりの値を返すこと。 -/
def World.Lasts (w : World) (F : Fns) : Prop := ∀ f vs, f.lasting vs = true → w.env.fns.app f vs = F.app f vs

theorem Fns.mix_of {F G : Fns} (h : ∀ f vs, f.lasting vs = true → G.app f vs = F.app f vs) : F.mix G = G := by
  obtain ⟨g, g1, g2⟩ := G
  have e : (F.mix ⟨g, g1, g2⟩).app = g := by
    funext f vs
    show (if f.lasting vs then F.app f vs else g f vs) = g f vs
    split
    · rename_i hl; exact (h f vs hl).symm
    · rfl
  revert e
  generalize F.mix ⟨g, g1, g2⟩ = K
  obtain ⟨k, k1, k2⟩ := K
  rintro rfl
  rfl

theorem RunWorld.with_env {E : RunWorld} {ns : List String} {w : String → World} {n : String} (hn : n ∈ ns) (h : (w n).Lasts E.fns) : (E.with ns w).env n = (w n).env := by
  simp only [RunWorld.env, RunWorld.with, hn, ↓reduceIte, Fns.mix_of h]

theorem RunWorld.with_other {E : RunWorld} {ns : List String} {w : String → World} {n : String} (hn : n ∉ ns) :
    (E.with ns w).env n = E.env n ∧ ∀ s : Site, s.node = n → (E.with ns w).ext s = E.ext s := by
  refine ⟨by simp only [RunWorld.env, RunWorld.with, hn, ↓reduceIte], fun s hs => ?_⟩
  subst hs
  simp only [RunWorld.with, hn, ↓reduceIte]

end Flowtract.GoogleSql.Core

namespace Flowtract.GoogleSql.Tree

open Core (Value Err World Site RunWorld Fns)

/-- 題名: ノードの関数の意味は、実行の環境と、そのノードの中の場所での、外部の処理の答えだけで決まる

変数:
* `D` — 宣言されたもの
* `w`、`w'` — 2 つの世界
* `node` — ノードの名前 -/
theorem meaning_local {D : Decls} {w w' : World} {node : String} (he : w'.env = w.env) (hx : ∀ s : Site, s.node = node → w'.ext s = w.ext s) : meaning D w' node = meaning D w node := by
  have agg : ∀ {s : Site}, s.node = node → ∀ {a : Core.AggFn} {o : Core.Shuffle Core.Row} {rows}, a.run w' s o rows = a.run w s o rows := fun hs => Core.AggFn.run_same (hx _ hs)
  unfold meaning
  congr 1
  · funext f parts t vs res
    split
    · exact propext (exists_congr fun s => and_congr_right fun hs => by rw [hx s hs])
    · rw [he]
  · rw [he]
  · funext f t rows res
    refine propext (exists_congr fun s => exists_congr fun sh => and_congr_right fun hs => ?_)
    split
    · rw [agg hs]
    · exact exists_congr fun a => and_congr_right fun _ => by rw [agg hs]
  · funext f t rows res
    refine propext (exists_congr fun s => exists_congr fun sh => exists_congr fun fn => and_congr_right fun hs => and_congr_right fun hf => ?_)
    obtain ⟨c, -, rfl⟩ := hf
    simp only [Core.WinFn.run, hx s hs]
  · have same : ∀ n sig resolved args res, meaning.Answered D w' node n sig resolved args res ↔ meaning.Answered D w node n sig resolved args res := by
      intro n sig resolved args res
      refine (exists_congr fun s => exists_congr fun c => exists_congr fun consts => exists_congr fun tables => exists_congr fun rows => and_congr_right fun hs => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => ?_)
      split
      · refine exists_congr fun p => exists_congr fun is => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun out => and_congr_left fun _ => ?_
        have : (fun (r : List Value) (a : Except Err Core.Table) => ∃ s' : Site, s'.node = node ∧ a = w'.ext s' c.callee ⟨givenOf consts, [Core.Den.argRow is r]⟩) =
            fun r a => ∃ s' : Site, s'.node = node ∧ a = w.ext s' c.callee ⟨givenOf consts, [Core.Den.argRow is r]⟩ := by
          funext r a
          exact propext (exists_congr fun s' => and_congr_right fun hs => by rw [hx s' hs])
        rw [this]
      · rw [hx s hs]
    funext n sig resolved args res
    split
    · exact propext (same ..)
    · exact propext (same ..)

/-- 題名: ノードごとの世界をまとめた 1 つの世界で、どのノードの関数の意味も、そのノードの世界での意味である

変数:
* `D` — 宣言されたもの
* `E` — もとの、実行の世界
* `ns` — 世界を替えるノード
* `w` — ノードごとの世界
* `n` — ノード -/
theorem meaning_with {D : Decls} {E : RunWorld} {ns : List String} {w : String → World} {n : String} (hn : n ∈ ns) (h : (w n).Lasts E.fns) :
    meaning D ((E.with ns w).at n) n = meaning D (w n) n :=
  meaning_local (RunWorld.with_env hn h) fun s hs => by subst hs; show (if s.node ∈ ns then _ else _) = _; rw [ite_eq_left hn]

/-- 題名: ノードごとの世界をまとめた 1 つの世界で、ほかのノードの関数の意味は、変わらない

変数:
* `D` — 宣言されたもの
* `E` — もとの、実行の世界
* `ns` — 世界を替えるノード
* `w` — ノードごとの世界
* `n` — ほかのノード -/
theorem meaning_without {D : Decls} {E : RunWorld} {ns : List String} {w : String → World} {n : String} (hn : n ∉ ns) : meaning D ((E.with ns w).at n) n = meaning D (E.at n) n :=
  meaning_local (RunWorld.with_other hn).1 (RunWorld.with_other hn).2

end Flowtract.GoogleSql.Tree

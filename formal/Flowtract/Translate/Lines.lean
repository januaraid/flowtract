import Flowtract.Translate.Variables
import Flowtract.GoogleSql.Tree.Script.SkipsReads

/-!
# Flowtract.Translate.Lines — which command a statement of a script became

`Jobs.original` gives the statements of a script the meanings of the commands made from them, for meanings that are given first. A run of the script as it is written chooses a time and a meaning for each statement;
to find the meanings of the nodes from such a choice, the place of a statement among the commands has to be known before. `Script.Reads.placed` and `Jobs.placed` give these places: they rise, and hold for all meanings.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 番号ごとの意味 `μ` を、番号の並び `is` の順に、並び `ws` のそれぞれに付けたもの。 -/
def placedAt {β : Type} (μ : Nat → Meaning) (is : List Nat) (ws : List β) : List (Meaning × β) := (is.map μ).zip ws

/-- 題名: 読んだ文は、それから作った文の並びの、決まった番号のところにあり、番号は後戻りしない。それは、文にどの意味を付けても変わらない

変数:
* `σ` — 前に値のある変数
* `ws` — 変数と関数の呼び出しを残したまま読んだ文
* `cs` — それから作った文 -/
theorem Script.Reads.placed {σ : VarTypes} {ws : List (Meaning × VarTypes × Original)} {cs : List (Meaning × Command)} (h : Script.Reads σ ws cs) :
    ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i ∈ is, ∃ x, cs[i]? = some x ∧ x.2.isBeside = false) ∧ is.length = ws.length ∧
      ∀ μ : Nat → Meaning, (∀ i, Helpers (μ i)) → Script.Reads σ (placedAt μ is (ws.map (·.2))) (placedAt μ (List.range cs.length) (cs.map (·.2))) := by
  have next : ∀ (μ : Nat → Meaning) {β : Type} (is : List Nat) (l : List β), placedAt μ (is.map (· + 1)) l = placedAt (fun i => μ (i + 1)) is l := fun μ _ is l => by
    unfold placedAt; rw [List.map_map]; rfl
  have up : ∀ {is : List Nat}, is.Pairwise (· < ·) → (is.map (· + 1)).Pairwise (· < ·) := fun h => List.Pairwise.map _ (fun _ _ h => Nat.succ_lt_succ h) h
  induction h with
  | nil => exact ⟨[], .nil, nofun, rfl, fun _ _ => .nil⟩
  | cons _ hw h1 h2 h0 h3 _ ih =>
    obtain ⟨is, a1, a2, a3, a4⟩ := ih
    refine ⟨0 :: is.map (· + 1), List.pairwise_cons.2 ⟨fun j hj => ?_, up a1⟩, fun i hi => ?_, by simp [a3], fun μ hμ => ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hj; exact Nat.succ_pos k
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨_, rfl, Original.Reads.apart ‹_›⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi; exact a2 k hk
    · rw [List.length_cons, List.range_succ_eq_map]
      have := Script.Reads.cons (hμ 0) hw h1 h2 h0 h3 (a4 (fun i => μ (i + 1)) fun i => hμ _)
      rw [← next, ← next] at this
      exact this
  | beside hc _ ih =>
    obtain ⟨is, a1, a2, a3, a4⟩ := ih
    refine ⟨is.map (· + 1), up a1, fun i hi => ?_, by simp [a3], fun μ hμ => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi; exact a2 k hk
    · rw [List.length_cons, List.range_succ_eq_map]
      have := Script.Reads.beside (M := μ 0) hc (a4 (fun i => μ (i + 1)) fun i => hμ _)
      rw [← next, ← next] at this
      exact this

/-- 題名: スクリプトを直したノードのうち、文の式を計算するものの名前は、文ごとに違う

変数:
* `T` — スクリプトの外のテーブルの内容
* `names` — スクリプトのものである名前
* `ns` — 直したノード
* `outs` — 残すテーブルと、その最後の版の名前
* `cs` — スクリプトの文
* `ms` — 文ごとの、式を計算するノードの名前 -/
theorem Turned.nodup {T : Tables} {names : List String} {ns : List Node} {start : Names} {outs : List (String × String)} {cs : List Command} {ms : List String} (h : Turned T names ns (.script start outs cs ms)) : ms.Nodup := by
  have key : Script.together cs ms = true → ms.Nodup := fun h => of_decide_eq_true (Bool.and_eq_true_iff.1 h).1
  cases h with
  | script h1 h2 => exact key (nodes_together h1)
  | tables h1 _ h2 => exact key (tables_together h1)

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Command Scope Meaning Original VarTypes Helpers typesOf placedAt)

/-- **The places of the statements of the jobs among the commands made from them.**

題名: スクリプトから読んだ文は、それから作った文の並びの、決まった番号のところにあり、番号は後戻りしない。それは、文にどの意味を付けても変わらない

変数:
* `t` — スクリプトの読み取りに渡すもの
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `cs` — 読んだ文から作った文
* `s'` — 最後の文の後に見えるもの
* `M` — どれか 1 つの、関数の意味 -/
theorem Jobs.placed {t : Desk} {j : Nat} {s : Scope} {texts : List String} {cs : List Command} {s' : Scope} (h : Jobs t j s texts cs s') {M : Meaning} (hP : Helpers M) :
    ∃ (is : List Nat) (vs : List (VarTypes × Original)), is.Pairwise (· < ·) ∧ (∀ i ∈ is, ∃ c, cs[i]? = some c ∧ c.isBeside = false) ∧ is.length = vs.length ∧ Written t j s texts vs ∧
      ∀ μ : Nat → Meaning, (∀ i, Helpers (μ i)) → GoogleSql.Tree.Script.Reads (typesOf s.types) (placedAt μ is vs) (placedAt μ (List.range cs.length) cs) := by
  obtain ⟨ws, h1, -, h3⟩ := h.original (ms := List.replicate cs.length M) List.length_replicate fun N hN => (List.eq_of_mem_replicate hN).symm ▸ hP
  obtain ⟨is, a1, a2, a3, a4⟩ := h3.placed
  have e : ((List.replicate cs.length M).zip cs).length = cs.length := by simp
  have e' : ((List.replicate cs.length M).zip cs).map (·.2) = cs := List.map_snd_zip (by simp)
  rw [e] at a4
  rw [e'] at a4
  exact ⟨is, ws.map (·.2), a1, fun i hi => (a2 i hi).elim fun x hx => ⟨x.2, by rw [← e', List.getElem?_map, hx.1]; rfl, hx.2⟩, by simpa using a3, h1, a4⟩

end Flowtract.Translate

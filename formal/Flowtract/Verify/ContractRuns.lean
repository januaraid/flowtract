import Flowtract.Verify.EndToEnd
import Flowtract.Verify.PrintedReport
import Flowtract.Verify.Status

/-!
# Flowtract.Verify.ContractRuns — what a contract leaves open, for a whole run, and what a result that rests on contracts says
-/

namespace Flowtract.GoogleSql.Core

theorem Scope.Covers.symm {k : Scope} {a b : Site} (h : k.Covers a b) : k.Covers b a := by
  cases k with
  | statement => exact Eq.symm h
  | run => trivial
  | apart n => exact Iff.symm h

theorem Scope.Covers.trans {k : Scope} {a b c : Site} (h : k.Covers a b) (h' : k.Covers b c) : k.Covers a c := by
  cases k with
  | statement => exact Eq.trans h h'
  | run => trivial
  | apart n => exact Iff.trans h h'

open Classical in
/-- 意味: 契約 `c` の処理の答えのうち、`k` の約束が、場所 `s` の引数 `a` の呼び出しと同じ結果を求める呼び出しのものを、すべて `O` の答えに置き換えた世界。 -/
noncomputable def World.answerAlike (w : World) (c : Contract) (k : Same) (s : Site) (a : Args) (O : Args → Except Err Table) : World :=
  { w with ext := fun s' g' a' => if g' = c.callee ∧ k.scope.Covers s s' ∧ c.TypedArgs a' ∧ c.Alike k a a' then O a' else w.ext s' g' a' }

/-- 題名: 同じ引数に同じ結果を約束する契約でも、同じとみなす呼び出しをまとめて、契約が許すどの答えに置き換えた世界も、契約に従う

変数:
* `w` — 契約に従う世界
* `cs` — 宣言された契約の全体
* `c` — その中の、同じ結果を約束する契約。同じ処理についての契約は、ほかに無い
* `k` — 約束の範囲と、結果を決める列
* `s`、`a` — 呼び出しの場所と引数
* `O` — 引数ごとの新しい答え。どれも契約が許し、成功したどうしは同じ結果である -/
theorem World.Conforms.answerAlike {w : World} {cs : List Contract} (h : w.Conforms cs) {c : Contract} {k : Same}
    (one : ∀ c' ∈ cs, c'.callee = c.callee → c' = c) (hk : c.same = some k) (s : Site) {a : Args} {O : Args → Except Err Table}
    (hO : ∀ b, c.TypedArgs b → c.Alike k a b → c.Permits b (O b))
    (hS : ∀ b b' t u, c.TypedArgs b → c.TypedArgs b' → c.Alike k a b → c.Alike k a b' → O b = .ok t → O b' = .ok u → c.SameResult t u) :
    (w.answerAlike c k s a O).Conforms cs := by
  intro c' hc'
  constructor
  · intro s' b hb
    simp only [World.answerAlike]
    split
    · rename_i he
      rw [one c' hc' he.1]; exact hO b he.2.2.1 he.2.2.2
    · exact (h c' hc').permits s' b hb
  · intro k' hk' s1 s2 a1 a2 t u hs h1 h2 hab ht hu
    simp only [World.answerAlike] at ht hu
    by_cases hg : c'.callee = c.callee
    · cases one c' hc' hg
      rw [hk] at hk'; cases hk'
      by_cases hin : k.scope.Covers s s1 ∧ c.Alike k a a1
      · have hin' : k.scope.Covers s s2 ∧ c.Alike k a a2 := ⟨hin.1.trans hs, Contract.alike_trans hin.2 hab⟩
        rw [ite_eq_left ⟨rfl, hin.1, h1, hin.2⟩] at ht
        rw [ite_eq_left ⟨rfl, hin'.1, h2, hin'.2⟩] at hu
        exact hS a1 a2 t u h1 h2 hin.2 hin'.2 ht hu
      · have hout : ¬ (k.scope.Covers s s2 ∧ c.Alike k a a2) := fun x =>
          hin ⟨x.1.trans hs.symm, Contract.alike_trans x.2 (Contract.alike_symm hab)⟩
        rw [ite_eq_right fun x => hin ⟨x.2.1, x.2.2.2⟩] at ht
        rw [ite_eq_right fun x => hout ⟨x.2.1, x.2.2.2⟩] at hu
        exact (h c hc').same k hk s1 s2 a1 a2 t u hs h1 h2 hab ht hu
    · rw [ite_eq_right fun x => hg x.1] at ht hu
      exact (h c' hc').same k' hk' s1 s2 a1 a2 t u hs h1 h2 hab ht hu
  · exact (h c' hc').known

/-- 題名: 実行の全体についても、契約が許すどの答えも起こりうる。約束の無い契約では 1 回の呼び出しごとに、約束のある契約では同じとみなす呼び出しをまとめて、答えを選び直せる

変数:
* `E` — 契約に従う、1 回の実行の世界（すべてのノードの、外部の処理の答え）
* `cs` — 宣言された契約の全体
* `s` — 呼び出しの場所 -/
theorem RunWorld.every_answer {E : RunWorld} {cs : List Contract} (h : E.Conforms cs) (s : Site) :
    (∀ (g : Callee) (a : Args) (o : Except Err Table),
      (∀ c ∈ cs, c.callee = g → c.same = none ∧ (c.TypedArgs a → c.Permits a o)) →
      ∃ E' : RunWorld, E'.Conforms cs ∧ E'.ext s g a = o ∧ E'.day = E.day ∧ E'.fns = E.fns ∧ E'.own = E.own ∧
        ∀ s' g' a', ¬ (s' = s ∧ g' = g ∧ a' = a) → E'.ext s' g' a' = E.ext s' g' a') ∧
    (∀ (c : Contract) (k : Same) (a : Args) (O : Args → Except Err Table), (∀ c' ∈ cs, c'.callee = c.callee → c' = c) → c.same = some k →
      (∀ b, c.TypedArgs b → c.Alike k a b → c.Permits b (O b)) →
      (∀ b b' t u, c.TypedArgs b → c.TypedArgs b' → c.Alike k a b → c.Alike k a b' → O b = .ok t → O b' = .ok u → c.SameResult t u) →
      ∃ E' : RunWorld, E'.Conforms cs ∧ E'.day = E.day ∧ E'.fns = E.fns ∧ E'.own = E.own ∧
        ∀ s' g' b, (g' = c.callee ∧ k.scope.Covers s s' ∧ c.TypedArgs b ∧ c.Alike k a b → E'.ext s' g' b = O b) ∧
          (¬ (g' = c.callee ∧ k.scope.Covers s s' ∧ c.TypedArgs b ∧ c.Alike k a b) → E'.ext s' g' b = E.ext s' g' b)) := by
  refine ⟨fun g a o ho => ?_, fun c k a O one hk hO hS => ?_⟩
  · refine ⟨{ E with ext := ((E.at s.node).answer s g a o).ext }, fun n => World.Conforms.answer (h n) s ho, ?_, rfl, rfl, rfl, fun s' g' a' hn => ?_⟩
    · simp [World.answer]
    · simp only [World.answer]; rw [ite_eq_right hn]; rfl
  · refine ⟨{ E with ext := ((E.at s.node).answerAlike c k s a O).ext }, fun n => World.Conforms.answerAlike (h n) one hk s hO hS, rfl, rfl, rfl,
      fun s' g' b => ⟨fun hy => ?_, fun hn => ?_⟩⟩
    · simp only [World.answerAlike]; rw [ite_eq_left hy]
    · simp only [World.answerAlike]; rw [ite_eq_right hn]; rfl

end Flowtract.GoogleSql.Core

namespace Flowtract.Verify

open Flowtract.Adapter (Json)

/-- 題名: （カーネルの答えが正しいという仮定のもとで）終了コード 0 なら、呼び出すどの処理にも、契約は 1 つしか無い

変数:
* `i` — 検証の入力
* `L` — プロジェクトの実際の定義 -/
theorem established_one_contract (i : Input) (L : Project) (hf : FactsHold i L) (h : Cli.exitCode (outcomeWith i L) = 0) :
    ((i.model.decls L.contracts).contracts.map (·.callee)).Nodup :=
  have ⟨_, _, _, hn, _⟩ := verified_core i L hf h
  hn

private theorem intercalate_member (sep : String) : ∀ (l : List String) (x : String), x ∈ l → ∃ pre post, sep.intercalate l = pre ++ x ++ post
  | [], _, h => by cases h
  | [y], x, h => by
    cases List.mem_singleton.1 h
    exact ⟨"", "", by simp⟩
  | y :: z :: l, x, h => by
    rw [String.intercalate_cons_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨"", sep ++ sep.intercalate (z :: l), by simp [String.append_assoc]⟩
    · obtain ⟨p, q, e⟩ := intercalate_member sep (z :: l) x h
      exact ⟨y ++ sep ++ p, q, by rw [e]; simp only [String.append_assoc]⟩

/-- 題名: すべて証明済みという最初の結論は、結果が契約に頼るなら、頼るどの契約の名前も含む

変数:
* `cs` — 結果が頼る契約の名前
* `c` — その 1 つ -/
theorem headline_names (cs : List String) (c : String) (hc : c ∈ cs) :
    ∃ pre post, Status.Headline.allProved.textWith cs = pre ++ c ++ post := by
  obtain ⟨p, q, e⟩ := intercalate_member "、" cs c hc
  refine ⟨"形式化されたすべての条件を、外部の処理の契約のもとで証明済み（契約: " ++ p, q ++ "）", ?_⟩
  unfold Status.Headline.textWith
  rw [ite_eq_right (List.ne_nil_of_mem hc), e]
  simp only [String.append_assoc]

/-- 題名: 結果が契約に頼るなら、報告は、JSON でも人が読む文でも、頼る契約の名前と、契約が守られる限りの保証であるという文を書く

変数:
* `i`、`g`、`r` — 検証の入力、出どころ、報告
* `c` — 結果が頼る契約の名前 -/
theorem contracts_sentence (i : Input) (g : Origin) (r : Report) (c : String) (hc : c ∈ contractNames r) :
    (∃ x, (reportJson i g (.verified r)).get? "contracts" = some x ∧ x.get? "used" = some (.arr ((contractNames r).map .str)) ∧
      x.get? "text" = some (.str contractsText)) ∧
    ∃ l ∈ reportLines i g (.verified r), (∃ pre, l = pre ++ oneLine contractsText) ∧ ∃ pre post, l = pre ++ oneLine c ++ post := by
  have hne : (contractNames r).isEmpty = false := by
    cases h : contractNames r with
    | nil => rw [h] at hc; cases hc
    | cons => rfl
  constructor
  · refine ⟨.obj [("used", .arr ((contractNames r).map .str)), ("text", if (contractNames r).isEmpty then .null else .str contractsText),
      ("notCalled", itemsJson i r .unusedContracts)], ?_, rfl, ?_⟩
    · unfold reportJson
      by_cases hv : viewTarget i.translation <;> simp only [hv, ↓reduceIte, Bool.false_eq_true] <;> rfl
    · show some (if (contractNames r).isEmpty then Json.null else .str contractsText) = _
      rw [hne]; rfl
  · let head := "Contracts of external processing the results rest on: " ++ (", ".intercalate (contractNames r) ++ ". " ++ contractsText)
    have hs : ∃ s ∈ textSections i r, s.head = [head] ∧ s.empty = [] := by
      refine ⟨(textSections i r)[14]'(show 14 < 18 by decide), List.getElem_mem _, ?_, rfl⟩
      show ["Contracts of external processing the results rest on: " ++ (if (contractNames r).isEmpty then "(none)" else
        ", ".intercalate (contractNames r) ++ ". " ++ contractsText)] = _
      rw [hne]; rfl
    obtain ⟨s, hs, hh, -⟩ := hs
    have hl : head ∈ s.lines i r := by
      unfold TextSection.lines
      rw [hh]
      dsimp only
      split <;> simp
    refine ⟨oneLine head, ?_, ?_, ?_⟩
    · unfold reportLines
      refine List.mem_map_of_mem ?_
      have := List.mem_flatMap.2 ⟨s, hs, hl⟩
      simp only [List.mem_append]
      first | exact .inl (.inr this) | exact .inr this | exact .inr (.inl this)
    · exact ⟨oneLine ("Contracts of external processing the results rest on: " ++ (", ".intercalate (contractNames r) ++ ". ")), by
        rw [← oneLine_append]; simp only [head, String.append_assoc]⟩
    · obtain ⟨p, q, e⟩ := intercalate_member ", " (contractNames r) c hc
      exact ⟨oneLine ("Contracts of external processing the results rest on: " ++ p), oneLine (q ++ ". " ++ contractsText), by
        rw [← oneLine_append, ← oneLine_append]; simp only [head, e, String.append_assoc]⟩

end Flowtract.Verify

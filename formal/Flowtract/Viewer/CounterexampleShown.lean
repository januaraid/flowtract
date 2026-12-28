import Flowtract.Viewer.Results
import Flowtract.Verify.PrintedReport

/-!
# Flowtract.Viewer.CounterexampleShown — what the display of a counterexample always holds

The sentence that a counterexample is one of the formal model, the table of the output, and the run-time error: of the screen (`Ctx.cxView`) and,
for the sentence, of the text report (`Verify.counterexampleNotes`).
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-- 題名: 画面の反例の表示は、いつも、形式モデル上の反例で本番のデータではないと述べる

変数:
* `c` — ページを作る内容
* `k` — ページの中での、この反例の名前
* `v` — 違反した条件の文
* `x` — 反例
* `sr` — 検証結果
* `i` — 検証結果の中での、反例の位置 -/
theorem counterexample_notice (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) :
    Says (c.cxView k v x sr i) "　形式モデル上の反例で、本番のデータではありません。" := by
  unfold Ctx.cxView; dsimp only
  refine has_el (k := el .p [el .b ["反例"], "　形式モデル上の反例で、本番のデータではありません。"] "cxh") ?_ (has_el (.tail _ (.head _)) (has_text _))
  iterate 7 refine List.mem_append_left _ ?_
  exact .head _

/-- 題名: 成功した実行を示す反例の表示には、その出力のすべての行を並べた表がある

変数は `counterexample_notice` と同じ。 -/
theorem counterexample_output (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (h : J.s (J.get (J.get x "content") "outcome") "kind" = "success") :
    Has (c.cxView k v x sr i) (rowsTable (J.l (J.get (J.get x "content") "outcome") "columns") (J.l (J.get (J.get x "content") "outcome") "columnTypes")
      (J.l (J.get (J.get x "content") "outcome") "rows") none) := by
  unfold Ctx.cxView; dsimp only
  refine has_el ?_ (.here (rowsTable ..) rfl)
  iterate 4 refine List.mem_append_left _ ?_
  refine List.mem_append_right _ ?_
  rw [ite_eq_left (by simp [h])]
  exact List.mem_append_left _ (List.mem_append_right _ (.head _))

/-- 題名: 失敗する実行を示す反例の表示は、カーネルの確かめた原因にエラーの記録があれば、実行時エラーの見出しのもとに、そのエラーの文を述べる。宣言されたキーを破る反例では、キーを破る行の見出しのもとに、その確認の文を述べる

変数は `counterexample_notice` と同じ。 -/
theorem counterexample_error (c : Ctx) (k : String) (v : Node) (x sr : Json) (i : Nat) (h : J.s (J.get (J.get x "content") "outcome") "kind" ≠ "success")
    (hk : J.has (J.get (J.get (J.get x "content") "outcome") "cause") "confirmedByKernel" = true) :
    let out := J.get (J.get x "content") "outcome"
    let error := J.get (J.get out "cause") "error"
    if J.some? (J.get out "keyCheck") then
      (h5 "宣言されたキーを破る行" :: jaText sr (J.s (J.get out "keyCheck") "text")) <:+: (c.cxView k v x sr i).kids ∧
        Has (c.cxView k v x sr i) (h5 "宣言されたキーを破る行") ∧ ∀ n ∈ jaText sr (J.s (J.get out "keyCheck") "text"), n.hides = false → Has (c.cxView k v x sr i) n
    else J.some? error = true → [h5 "実行時エラー", el .p [jaInline sr (J.s error "text")]] <:+: (c.cxView k v x sr i).kids ∧
      Has (c.cxView k v x sr i) (h5 "実行時エラー") ∧ Has (c.cxView k v x sr i) (el .p [jaInline sr (J.s error "text")]) := by
  have hs : ∀ n ∈ (c.cxView k v x sr i).kids, n.hides = false → Has (c.cxView k v x sr i) n := by
    intro n hn hh; unfold Ctx.cxView at hn ⊢; exact has_el hn (.here n hh)
  have hk' : (J.s (J.get (J.get x "content") "outcome") "kind" == "success") = false := by simpa using h
  dsimp only
  split
  · rename_i h1
    have hi : (h5 "宣言されたキーを破る行" :: jaText sr (J.s (J.get (J.get (J.get x "content") "outcome") "keyCheck") "text")) <:+: (c.cxView k v x sr i).kids := by
      unfold Ctx.cxView; dsimp only [el, Node.kids]
      iterate 4 refine infix_left _ ?_
      refine infix_right _ ?_
      simp only [hk', h1, hk, Bool.and_self, Bool.false_eq_true, ite_false, ite_true]; exact List.infix_refl _
    exact ⟨hi, hs _ (hi.subset (.head _)) rfl, fun n hn => hs n (hi.subset (.tail _ hn))⟩
  · rename_i h1
    intro h2
    have hi : [h5 "実行時エラー", el .p [jaInline sr (J.s (J.get (J.get (J.get (J.get x "content") "outcome") "cause") "error") "text")]] <:+: (c.cxView k v x sr i).kids := by
      unfold Ctx.cxView; dsimp only [el, Node.kids]
      iterate 4 refine infix_left _ ?_
      refine infix_right _ ?_
      simp only [hk', h1, h2, hk, Bool.and_self, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]; exact infix_left _ (List.infix_refl _)
    exact ⟨hi, hs _ (hi.subset (.head _)) rfl, hs _ (hi.subset (.tail _ (.head _))) rfl⟩

end Flowtract.Viewer

namespace Flowtract.Verify

/-- 題名: 確認された反例を 1 つでも持つ文の報告は、それが形式モデルでの反例であるという断りを述べる

**The text report says what its counterexamples are** wherever it has one: `counterexampleScope` begins with "This is a counterexample in the formal model".

変数:
* `i` — 検証の入力
* `en` — 確認された反例の証拠
* `cx` — その反例のデータ -/
theorem notes_scope (i : Input) (en : Entry) (hen : en ∈ entries i) (hr : en.refutes = true) (cx : Counterexample) (h : en.fact.bind (·.counterexample) = some cx) :
    "  - what it is: " ++ counterexampleScope ∈ counterexampleNotes i := by
  have hm : cx ∈ (entries i).filterMap fun en => if en.refutes then en.fact.bind (·.counterexample) else none := List.mem_filterMap.2 ⟨en, hen, by rw [hr]; exact h⟩
  unfold counterexampleNotes; dsimp only
  generalize (entries i).filterMap (fun en => if en.refutes then en.fact.bind (·.counterexample) else none) = l at hm ⊢
  have h1 : l.isEmpty = false := by cases l with | nil => cases hm | cons => rfl
  have h2 : l.any (fun _ => true) = true := List.any_eq_true.2 ⟨cx, hm, rfl⟩
  simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]
  simp only [List.mem_append, List.mem_cons]
  iterate 18 refine .inl ?_
  exact .inr (.inl rfl)

end Flowtract.Verify

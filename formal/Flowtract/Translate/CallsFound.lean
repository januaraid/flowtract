import Flowtract.Translate.Noticed

/-!
# Flowtract.Translate.CallsFound — the search for calls in a text misses none that matters

Several checks look for calls in the text of a statement (`Adapter.calledPaths`), because they are made before the analyzer is asked. The reference here is not another search but the syntax tree of the statement,
as the parser of the analyzer gives it (`Tree.writtenCalls`).
-/

namespace Flowtract.Translate

variable {sha : ByteArray → String} {i : StepInput}

/-- 意味: 文 `z` の構文木が挙げるどの呼び出しも、文の前に見える関数か契約の関数を指しうるなら、その名前が読めていて、文字列から見つけた名前（`Adapter.calledPaths`）の中に在ること。先頭の `SAFE.` は除いて比べる。

* `found` — 見つかっていること
* `exact` — プロジェクトの定義する、残る関数を指しうる呼び出しは、その関数の名前のとおりに、大文字と小文字まで同じに書かれていること
* `apart` — 契約の関数の名前で（大文字と小文字を区別せずに）書かれた呼び出しがあれば、その契約の関数は、本体を読んだどの関数とも、同じ名前になりえないこと -/
structure CallsFound (t : Desk) (z : ReadItem) : Prop where
  found : z.before.callable ++ t.contracts.map (·.callee.fn) ≠ [] → ∀ w ∈ GoogleSql.Tree.writtenCalls z.answer, ∃ x, w.name = some x ∧
    ∀ f ∈ z.before.callable ++ t.contracts.map (·.callee.fn), GoogleSql.mayName (bareCall x) f = true → bareCall x ∈ Adapter.calledPaths z.item.sql
  exact : ∀ w ∈ GoogleSql.Tree.writtenCalls z.answer, ∀ x, w.name = some x → ∀ f ∈ z.before.callable, (GoogleSql.Tree.lastingParts? f).isSome = true →
    GoogleSql.mayName (bareCall x) f = true → bareCall x = f
  apart : ∀ w ∈ GoogleSql.Tree.writtenCalls z.answer, ∀ x, w.name = some x → ∀ k ∈ t.contracts, GoogleSql.mayName (bareCall x) k.callee.fn = true → fold (bareCall x) = fold k.callee.fn →
    ∀ f ∈ z.before.callable, GoogleSql.mayName k.callee.fn f = false

theorem missedCalls_none {names : List String} {sql : String} {m : Proto.Msg} (h : missedCalls names sql m = []) (hn : names ≠ []) :
    ∀ w ∈ GoogleSql.Tree.writtenCalls m, ∃ x, w.name = some x ∧ ∀ f ∈ names, GoogleSql.mayName (bareCall x) f = true → bareCall x ∈ Adapter.calledPaths sql := by
  intro w hw
  unfold missedCalls at h
  rw [ite_eq_right (by simpa using hn)] at h
  have := List.filterMap_eq_nil_iff.1 h w hw
  split at this
  · cases this
  rename_i hc
  cases e : w.name with
  | none => rw [e] at hc; exact absurd rfl hc
  | some x =>
    refine ⟨x, rfl, fun f hf hm => Classical.byContradiction fun hx => hc ?_⟩
    rw [e]
    simp only [Option.all_some, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨List.any_eq_true.2 ⟨f, hf, hm⟩, Bool.eq_false_iff.2 fun hc => hx (List.contains_iff_mem.1 hc)⟩

theorem ItemIn.calls {t : Desk} {j k : Nat} {s : GoogleSql.Tree.Scope} {its z} (h : ItemIn t j k s its z) :
    missedCalls (z.before.callable ++ t.contracts.map (·.callee.fn)) z.item.sql z.answer = [] := by
  induction h with
  | here _ _ h => exact Desk.reads_calls h
  | later _ _ _ _ ih => exact ih

theorem JobIn.calls {t : Desk} {j : Nat} {s : GoogleSql.Tree.Scope} {texts z} (h : JobIn t j s texts z) :
    missedCalls (z.before.callable ++ t.contracts.map (·.callee.fn)) z.item.sql z.answer = [] := by
  induction h with
  | here _ _ _ h => exact h.calls
  | later _ _ _ _ _ ih => exact ih

/-- **Every call that the syntax tree has and that can matter is found in the text**, so the checks that look at the text speak about all of them.

題名: 渡された変換のどのスクリプトの、どの文でも、構文木に在る呼び出しのうち、見える関数か契約の関数を指しうるものは、どれも、文字列から探した呼び出しの中に在る

だから、文字列から探した呼び出しについて確かめたこと（`step_called_exactly`）は、構文木に在るどの呼び出しについても言える（`exact`、`apart`）。文の後に続けて渡す、関数の本体の中の呼び出しも入る。

述べていないこと: 解析器の構文木に、書かれたどの呼び出しも在ること。知らない種類の節の中にあるもの。答えに残る呼び出しについては、`step_names_clear` が、知らない種類の節の無いことも含めて述べる。依存閉包の外の要素の文。それは解析器に渡さない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_calls_found {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d (OfStatements CallsFound)) :=
  step_every_script (fun _ _ _ _ _ _ _ _ hz => by
    obtain ⟨_, _, _, hr⟩ := hz.asked
    have hf := fun hn => missedCalls_none hz.calls hn
    have in_ : ∀ w ∈ GoogleSql.Tree.writtenCalls _, ∀ x, w.name = some x → ∀ f ∈ _, GoogleSql.mayName (bareCall x) f = true → bareCall x ∈ Adapter.calledPaths _ := fun w hw x hx f hm hy => by
      obtain ⟨x', e, h1⟩ := hf (List.ne_nil_of_mem hm) w hw
      cases hx.symm.trans e
      exact h1 f hm hy
    refine ⟨hf, fun w hw x hx f hm hl hy => ?_, fun w hw x hx k hk hy hs f hm => ?_⟩
    · have h1 := in_ w hw x hx f (List.mem_append_left _ hm) hy
      have h2 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (Desk.statement_spelled hr) f (List.mem_filter.2 ⟨hm, hl⟩))) _ h1
      rw [hy, Bool.true_and] at h2
      simpa using h2
    · have h1 := in_ w hw x hx k.callee.fn (List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩)) hy
      exact (Desk.statement_clear hr).2.2 f hm k hk (hs ▸ List.mem_map_of_mem h1)) h

end Flowtract.Translate

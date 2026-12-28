import Flowtract.Translate.StepSound

/-!
# Flowtract.Translate.CalledContracts — every external processing that a delivered translation calls has a contract

The check of types gives no type to a call without a contract. So in a delivered translation, whose queries have types in every case, each called processing
is one of the contracts that the translation carries.
-/

namespace Flowtract.GoogleSql.Core

theorem AggFn.type?_callees {D : Decls} : ∀ {a : AggFn} {ts : List SqlType} {t : SqlType}, a.type? D ts = some t → ∀ f ∈ a.callees, D.contract? f ≠ none
  | .ext g _, ts, t, h, f, hf, hn => by
    simp only [AggFn.callees, List.mem_singleton] at hf
    subst hf
    simp [AggFn.type?, hn] at h
  | .of m a, ts, t, h, f, hf, hn => by
    simp only [AggFn.type?] at h
    split at h
    · exact AggFn.type?_callees h f hf hn
    · cases h
  | .countStar, _, _, _, _, hf, _ | .count, _, _, _, _, hf, _ | .sum, _, _, _, _, hf, _ => by cases hf
  | .lib _, _, _, _, _, hf, _ => by cases hf
  | .min, _, _, _, _, hf, _ | .max, _, _, _, _, hf, _ | .anyValue, _, _, _, _, hf, _ | .arrayAgg, _, _, _, _, hf, _ => by cases hf
  | .arrayAggBy .., _, _, _, _, hf, _ | .stringAgg .., _, _, _, _, hf, _ => by cases hf

theorem WinFn.type?_callees {D : Decls} {a : WinFn} {ts : List SqlType} {t : SqlType} (h : a.type? D ts = some t) : ∀ f ∈ a.callees, D.contract? f ≠ none := by
  intro f hf hn
  cases a with
  | ext g _ =>
    simp only [WinFn.callees, List.mem_singleton] at hf
    subst hf
    simp [WinFn.type?, hn] at h
  | whole a => exact AggFn.type?_callees h f hf hn
  | frame a _ _ _ =>
    simp only [WinFn.type?] at h
    split at h
    · exact AggFn.type?_callees h f hf hn
    · cases h
  | _ => cases hf

theorem aggTypes?_callees {D : Decls} {os ts : List SqlType} : ∀ {as : List AggCall} {us : List SqlType}, aggTypes? D os ts as = some us →
    ∀ f ∈ as.flatMap (·.fn.callees), D.contract? f ≠ none
  | [], _, _, _, hf => by cases hf
  | a :: as, us, h, f, hf => by
    unfold aggTypes? at h
    split at h
    · rename_i t ts' h1 h2
      obtain ⟨xs, -, h1⟩ := Option.bind_eq_some_iff.1 h1
      rcases List.mem_append.1 (by simpa using hf : f ∈ a.fn.callees ++ as.flatMap (·.fn.callees)) with hf | hf
      · exact AggFn.type?_callees h1 f hf
      · exact aggTypes?_callees h2 f hf
    · cases h

/-- 題名: 型の付く実行計画が呼ぶ外部の処理には、どれも契約がある

変数:
* `D` — 宣言
* `os` — 外側の問い合わせの行の型
* `q` — 実行計画
* `ts` — その列の型
* `f` — 呼ばれる外部の処理 -/
theorem Rel.type?_callees : ∀ {q : Rel} {D : Decls} {os ts : List SqlType}, q.type? D os = some ts → ∀ f ∈ q.callees, D.contract? f ≠ none
  | .scan _, _, _, _, _, _, hf | .values .., _, _, _, _, _, hf => by cases hf
  | .filter _ q, D, os, ts, h, f, hf | .project _ q, D, os, ts, h, f, hf | .unnest _ _ q, D, os, ts, h, f, hf | .distinct q, D, os, ts, h, f, hf
  | .limit _ _ q, D, os, ts, h, f, hf => by
    unfold Rel.type? at h
    split at h
    · rename_i hq; exact Rel.type?_callees hq f hf
    · cases h
  | .join _ _ _ _ l r, D, os, ts, h, f, hf | .union l r, D, os, ts, h, f, hf => by
    unfold Rel.type? at h
    split at h
    · rename_i h1 h2
      rcases List.mem_append.1 hf with hf | hf
      · exact Rel.type?_callees h1 f hf
      · exact Rel.type?_callees h2 f hf
    · cases h
  | .agg _ as q, D, os, ts, h, f, hf => by
    unfold Rel.type? at h
    split at h
    · rename_i hq
      split at h
      · rename_i h2
        rcases List.mem_append.1 hf with hf | hf
        · exact aggTypes?_callees h2 f hf
        · exact Rel.type?_callees hq f hf
      · cases h
    · cases h
  | .window _ _ w _ q, D, os, ts, h, f, hf => by
    unfold Rel.type? at h
    split at h
    · rename_i hq
      split at h
      · rename_i h3
        obtain ⟨_, -, h3⟩ := Option.bind_eq_some_iff.1 h3
        rcases List.mem_append.1 hf with hf | hf
        · exact WinFn.type?_callees h3 f hf
        · exact Rel.type?_callees hq f hf
      · cases h
    · cases h
  | .apply k n s q, D, os, ts, h, f, hf => by
    unfold Rel.type? at h
    split at h
    · rename_i us hq
      split at h
      · rcases List.mem_append.1 hf with hin | hin
        · split at h
          · rename_i hs; exact Rel.type?_callees hs f hin
          · rename_i hs; exact Rel.type?_callees hs f hin
          · cases h
        · exact Rel.type?_callees hq f hin
      · cases h
    · cases h
  | .call g _ _ q, D, os, ts, h, f, hf | .rowwise g _ _ _ q, D, os, ts, h, f, hf | .table g _ q, D, os, ts, h, f, hf => by
    unfold Rel.type? at h
    split at h
    · rename_i hq hc
      rcases List.mem_cons.1 hf with rfl | hf
      · rw [hc]; exact nofun
      · exact Rel.type?_callees hq f hf
    · cases h
  | .recur d b st, D, os, ts, h, f, hf => by
    unfold Rel.type? at h
    split at h
    · rename_i us hb
      split at h
      · rename_i hs
        rcases List.mem_append.1 hf with hf | hf
        · exact Rel.type?_callees hb f hf
        · exact Rel.type?_callees (D := D.set workName us) hs.1 f hf
      · cases h
    · cases h

/-- What a plan calls it still calls when the views are put in their places. -/
theorem Rel.callees_kept : ∀ (q : Rel) (v : String → Option Rel), ∀ f ∈ q.callees, f ∈ (q.inline v).callees
  | .scan _, _, _, hf | .values .., _, _, hf => by cases hf
  | .filter _ q, v, f, hf | .project _ q, v, f, hf | .unnest _ _ q, v, f, hf | .distinct q, v, f, hf | .limit _ _ q, v, f, hf => Rel.callees_kept q v f hf
  | .join _ _ _ _ l r, v, f, hf | .union l r, v, f, hf | .apply _ _ l r, v, f, hf =>
    List.mem_append.2 ((List.mem_append.1 hf).imp (Rel.callees_kept l v f) (Rel.callees_kept r v f))
  | .recur _ l r, v, f, hf => List.mem_append.2 ((List.mem_append.1 hf).imp (Rel.callees_kept l v f) (Rel.callees_kept r _ f))
  | .agg _ _ q, v, f, hf | .window _ _ _ _ q, v, f, hf => List.mem_append.2 ((List.mem_append.1 hf).imp id (Rel.callees_kept q v f))
  | .call _ _ _ q, v, f, hf | .rowwise _ _ _ _ q, v, f, hf | .table _ _ q, v, f, hf =>
    List.mem_cons.2 ((List.mem_cons.1 hf).imp id (Rel.callees_kept q v f))

namespace Closure

/-- 題名: 型の付く閉包のどのノードの問い合わせが呼ぶ外部の処理にも、契約がある

変数:
* `D` — 宣言
* `vs` — 前のビュー
* `nodes` — 閉包
* `q` — ノードの問い合わせ
* `f` — 呼ばれる外部の処理 -/
theorem typed_callees : ∀ {nodes : Closure} {D : Decls} {vs : Views}, typed D vs nodes = true →
    ∀ x ∈ nodes, ∀ q, (∃ cols, x.2 = .view q cols) ∨ (∃ cols, x.2 = .result q cols) → ∀ f ∈ q.callees, D.contract? f ≠ none
  | (n, .view r cols) :: rest, D, vs, h, x, hx, q, hq, f, hf => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases hq with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      exact Rel.type?_callees h.1 f (Rel.callees_kept _ _ f hf)
    · exact typed_callees h.2 x hx q hq f hf
  | (n, .result r cols) :: rest, D, vs, h, x, hx, q, hq, f, hf => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases hq with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
      exact Rel.type?_callees h.1.1 f (Rel.callees_kept _ _ f hf)
    · have := typed_callees h.2 x hx q hq f hf
      simpa only [Decls.contract?, Decls.left_contracts] using this

end Closure

end Flowtract.GoogleSql.Core

namespace Flowtract.Translate

/-- 題名: 渡された変換では、どのノードの、どの場合のどの問い合わせが呼ぶ外部の処理も、そのノードの呼ぶ相手の一覧にある

意味: `calls` は、ノードを読んだときに作る一覧で、ノードの使うもの（`Done.usesNow`）と、結果がよる契約（`step_contracts`）は、この一覧による。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — ノード
* `q` — その処理の問い合わせの 1 つ
* `f` — 呼ばれる外部の処理。例: `ML.PREDICT` とモデルの名前 -/
theorem step_calls {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∀ n ∈ d.nodes, ∀ q ∈ Delivered.plansOf n.stage, ∀ f ∈ q.callees, f ∈ n.calls := fun _ hn _ hq _ hf =>
  List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 (step_checked h).called _ hn) _ (List.mem_flatMap.2 ⟨_, hq, hf⟩))

/-- 題名: 渡された変換の、どの場合の、どのノードの問い合わせが呼ぶ外部の処理にも、その処理についての契約がある

形式モデルのノードについて述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `p` — 場合。例: テーブルはまだ無い
* `x` — ノード
* `q` — その問い合わせ
* `f` — 呼ばれる外部の処理。例: `ML.PREDICT` とモデルの名前
* `c` — その契約 -/
theorem step_contracted {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
    (p : String → GoogleSql.Core.Branch) : ∀ x ∈ d.stages.closure p, ∀ q, (∃ cols, x.2 = .view q cols) ∨ (∃ cols, x.2 = .result q cols) →
      ∀ f ∈ q.callees, ∃ c ∈ d.contracts, c.callee = f := by
  intro x hx q hq f hf
  have := GoogleSql.Core.Closure.typed_callees ((step_checked h).typed.closure p).types x hx q hq f hf
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 this
  obtain ⟨hm, he⟩ := GoogleSql.Core.Decls.contract?_mem hc
  obtain ⟨e, he', rfl⟩ := List.mem_map.1 (show c ∈ d.contracts.map (·.contract) from hm)
  exact ⟨e, he', he⟩

/-- 題名: 渡された変換が使わない契約として分けて挙げる契約の相手は、どの場合の、どのノードの問い合わせも呼ばない

形式モデルのノードについて述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `c` — 使わない契約
* `p` — 場合。例: テーブルはまだ無い
* `x` — ノード
* `q` — その問い合わせ -/
theorem step_unused_uncalled {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∀ c ∈ d.unusedContracts, ∀ p, ∀ x ∈ d.stages.closure p, ∀ q, (∃ cols, x.2 = .view q cols) ∨ (∃ cols, x.2 = .result q cols) → c.callee ∉ q.callees := by
  intro c hc p x hx q hq hm
  obtain ⟨c', h1, h2⟩ := step_contracted h p x hx q hq _ hm
  obtain ⟨_, -, -, h3, h4⟩ := step_contracts h
  obtain ⟨n, hn, h5⟩ := h3 c' h1
  exact h4 c hc n hn (h2 ▸ h5)

end Flowtract.Translate

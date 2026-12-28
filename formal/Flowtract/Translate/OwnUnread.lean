import Flowtract.GoogleSql.Core.OwnUnread
import Flowtract.Translate.StepSound

/-!
# A creation does not read the own table

What `translate` delivers never has a creation that reads the table it is about to make. For the official tools this matters where they drop the object of that name first (`Whole.SentDbt`): the statement then finds nothing under the name, and it asks for nothing.
-/

namespace Flowtract.GoogleSql.Tree

open Core (after Views)

/-- A node that leaves a table or a view under its own name has this name among those of its converted stage. -/
theorem stagesConv_own : ∀ {es : Stages} {D : Decls} {C : Core.Decls} {vs : Views} {cs : List Converted}, stagesConv D C vs es = .ok cs →
    ∀ (k : Nat) (x : String × Stage) (c : Converted), es[k]? = some x → cs[k]? = some c → x.2.own? x.1 = some (if x.2.isUpdate then after x.1 else x.1) →
      x.1 ∈ c.stage.names x.1
  | [], _, _, _, _, _, k, _, _, hk, _, _ => by simp at hk
  | (n, .single v s) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, ho => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    split at h
    all_goals first
      | (simp only [bad_else, bind_ok, Except.ok.injEq] at h
         obtain ⟨-, cs', h', rfl⟩ := h
         cases k with
         | zero => cases hk; cases hc; simp [Core.Stage.names]
         | succ k => exact stagesConv_own h' k x c hk hc ho)
      | (simp at h)
  | (n, .cached s) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, ho => by
    simp only [stagesConv, bind_ok] at h
    obtain ⟨cl, -, h⟩ := h
    split at h
    · simp only [bad_else, bind_ok, Except.ok.injEq] at h
      obtain ⟨-, cs', h', rfl⟩ := h
      cases k with
      | zero => cases hk; cases hc; simp [Core.Stage.names]
      | succ k => exact stagesConv_own h' k x c hk hc ho
    · simp at h
  | (n, .script s outs) :: rest, D, C, vs, cs, h, k, x, c, hk, hc, ho => by
    simp only [stagesConv, bind_ok, Except.ok.injEq] at h
    obtain ⟨⟨seg, made⟩, h1, cs', h', rfl⟩ := h
    cases k with
    | succ k => exact stagesConv_own h' k x c hk hc ho
    | zero =>
      cases hk; cases hc
      obtain ⟨a1, -, a3, a4⟩ := scriptConv_ok h1
      have hl : outs.lookup n = some n := ho
      rw [← a3] at hl
      obtain ⟨cols, hm, -⟩ := lookup_made hl
      obtain ⟨j, y, z, b1, b2, b3, -⟩ := a4 _ hm
      have e : z.1 = y.name := by
        have := congrArg (·[j]?) (nodesConv_names _ a1).1
        simp only [List.getElem?_map, b1, b2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
        exact this.1
      have hz := List.mem_map_of_mem (f := (·.1)) (List.mem_of_getElem? b2)
      rw [e, b3] at hz
      have e2 : seg.closure.map (·.1) = seg.map (·.1) := by simp [Core.Segment.closure, Function.comp_def]
      rw [e2] at hz
      exact List.mem_eraseDups.2 hz
  | (n, .update c u r) :: rest, D, C, vs, cs, h, k, x, c', hk, hc, ho => by
    simp only [stagesConv, bind_ok, refuse_else, Except.ok.injEq] at h
    obtain ⟨⟨seg, cols⟩, -, ⟨seg', cols'⟩, -, -, rf, -, cs', h', rfl⟩ := h
    cases k with
    | zero => cases hk; cases hc; exact List.mem_cons_self
    | succ k => exact stagesConv_own h' k x c' hk hc ho

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

open GoogleSql.Core (Stages)

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **No delivered creation reads the own table.** The other half of what is said about a tool that drops the object of the name before it makes the table: between the two the name holds nothing, and no statement asks for what was there.

題名: 渡された変換のどのノードでも、作成と全件更新の処理は、自分の文が自分のテーブルを作る前に、自分の名前のテーブルを読まない

テーブル、ビュー、増分更新のノードについて述べる。前後の文も含む。作成の前に、dbt がその名前のものを消しても（`Whole.SentDbt.making`）、前からあったものを読む文は無い。

述べていないこと: 更新の処理が、実行の前の自分のテーブルを読むこと。これは許される。前のフックが自分のテーブルを作り、後の文がそれを読むこと。自分の名前のテーブルを残さない操作（`ho`）。自分のテーブルを、過去の時点を指定して読むこと（`FOR SYSTEM_TIME AS OF`）。
モデルでは、その版は、ほかの名前の表である。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変換したノード -/
theorem step_own_unread (h : step sha i = .done format toFile d) : ∀ n ∈ d.nodes, n.source.own? n.name ≠ none → n.name ∉ Stages.readsOf n.stage := by
  intro n hn hne
  obtain ⟨f, ds, me, -, -, -, -, -, -, -, -, ⟨L, hconv, hL⟩, hns⟩ := run_facts (step_done h)
  obtain ⟨_, _, e, _, _, ⟨_, -, -, hN⟩, e1, _, _, e4, _⟩ := hns n hn
  have ho := hN.origin
  have ho : n.source.own? n.name = some (if n.source.isUpdate then GoogleSql.Core.after n.name else n.name) := by
    cases hv : n.source.own? n.name with
    | none => exact absurd hv hne
    | some v =>
      rw [e1, e4] at hv ⊢
      exact congrArg some (ho.own hv)
  obtain ⟨-, -, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hn
  have hx : d.trees[k]? = some (n.name, n.source) := by simp [Delivered.trees, hk]
  have hl := congrArg (·[k]?) hL
  simp only [List.getElem?_map, hk, Option.map_some] at hl
  cases hc : L[k]? with
  | none => simp [hc] at hl
  | some c =>
    simp only [hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
    have hm := GoogleSql.Tree.stagesConv_own hsc k _ c hx hc ho
    rw [← hl.2.2] at hm
    exact (step_checked h).typed.own_unread (x := (n.name, n.stage)) (List.mem_map.2 ⟨n, hn, rfl⟩) hm

end Flowtract.Translate

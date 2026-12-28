import Flowtract.Translate.Sends

/-!
# Statements that Flowtract adds to a script, and the nodes for which the answer says so

The theorems about branches (`step_branches_run`) and about replaced partitions (`step_replaces`) speak of the statements that a script sends. Where Flowtract adds statements
to them (`Script.commands`, `operationCommands`), they say nothing of the whole list. The answer names every node to which that can happen (`addedWarning`); `step_added`: of the others, nothing is added.
-/

namespace Flowtract.Translate

open Adapter (RawNode)
open GoogleSql.Tree (Command Scope)

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

theorem mayAdd_none {ages tables : List Schema.Table} {n : RawNode} {fading : List String} (h : mayAdd ages n tables fading = false) (hq : queryOnly n = false) :
    n.expires = .never ∧ expiring tables = [] ∧ n.shared = [] ∧ n.knownFirst = [] ∧ n.late = [] ∧ (n.kind = .operation → ages = [] ∧ ∀ ws, n.lateOn ws = []) := by
  simp only [mayAdd, hq, Bool.not_false, Bool.true_and, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.or_eq_true, bne_iff_ne, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun hk => ?_⟩
  obtain ⟨h7, h8⟩ := h6.resolve_left (fun x => x hk)
  refine ⟨h7, fun ws => ?_⟩
  unfold RawNode.lateOn
  split
  · rfl
  · rw [List.filter_eq_nil_iff.2 fun x hx => by simp [h8 x hx]]; rfl

/-- Without a key that can be there from before, nothing is asked before the first statement. -/
theorem first_none {n : RawNode} {moved : List String} {tables : List Schema.Table} (h : n.knownFirst = []) (own : Option GoogleSql.Tree.ScopeTable) :
    (startOf n moved tables).first n own = [] := by
  have h1 : (startOf n moved tables).there.known = [] := h
  unfold Start.first GoogleSql.Tree.Scope.firstChecks
  refine List.flatMap_eq_nil_iff.2 fun t _ => ?_
  have h2 : (GoogleSql.Tree.Scope.start n.name own (startOf n moved tables).there).known = [] := h1
  rw [h2]; rfl

/-- **Of a node that the answer does not name, the statements in the goals are those of its script.**

題名: 渡された変換の警告が、文を書き加えうると述べていないノードでは、検証の対象にする文の並びは、スクリプトから読んだ文のままである

どの場合に選ばれるスクリプト `w` についても、期限で消える行の削除、ほかの要素も書くテーブルの写し、キーの確認は、1 つも加わらない。だから `step_branches_run` と `step_replaces` の、加える文が無いという仮定は、
警告に載らないノードでは成り立つ。問い合わせだけを送るノードは、スクリプトを送らない。

述べていないこと: 警告に載ったノードで、実際に文が加わること。操作の文が、自分のテーブルに分割の期限を設定するとき（仮定 `w.expires = .never` が成り立たない）。変換は、そのときも警告に載せる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `n` — 変換したノード
* `b` — 場合。例: テーブルは既に在り、全件更新は求められていない
* `w` — その場合に送るスクリプト
* `s` — 最後の文の後に見えるもの
* `cs` — 読んだ文の並び -/
theorem step_added (h : step sha i = .done format toFile d) :
    ∃ rep ds decls, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok decls ∧
      ∀ n ∈ d.nodes, addedWarning n.name ∉ d.warnings → ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql tables moved snap,
        Origin snap (deskOf ds i.responses decls (d.treeDecls decls).env tables raw) i.ages tables moved raw sql n.source ∧
        (queryOnly raw = true ∨
          (∀ b w s cs, Chosen (deskOf ds i.responses decls (d.treeDecls decls).env tables raw) tables moved raw b w → (raw.kind = .operation → w.expires = .never) →
            w.commands (deskOf ds i.responses decls (d.treeDecls decls).env tables raw w.path) s cs = cs) ∧
          (raw.kind = .operation → ∀ (s : Scope) (cs : List Command) (ws : List String), operationCommands i.ages raw tables [] (cs ++ s.lastChecks (raw.lateOn ws)) = cs)) := by
  obtain ⟨f, ds, me, hf, hds, hm, -, -, -, -, -, -, hn⟩ := run_facts (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn' quiet => ?_⟩
  obtain ⟨x, hx, e, snap, -, hN, e1, -, -, e4, -, -, -, -, -, -, -, -, -, -, told⟩ := hn n hn'
  obtain ⟨m1, -, -⟩ := hf.nodes (x.node, x.sql) (hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨moved, ho⟩ := hN.origin
  have ages : f.ages = i.ages := hf.ages.1
  rw [ages] at ho told
  refine ⟨e.raw, by rw [hN.raw]; exact m1, e1.symm, e.sql, e.tables, moved, snap, e4 ▸ ho, ?_⟩
  cases hq : queryOnly e.raw with
  | true => exact .inl rfl
  | false =>
    have hno : mayAdd i.ages e.raw e.tables e.fading = false := by
      cases hc : mayAdd i.ages e.raw e.tables e.fading with
      | false => rfl
      | true => exact absurd (told hc) (e1 ▸ quiet)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mayAdd_none hno hq
    refine .inr ⟨fun b w s cs hw hx => ?_, fun hk s cs ws => ?_⟩
    · cases hw with
      | table | create | update | refresh => exact Script.commands_same h1 h2 h3 (first_none h4 _) h5 cs
      | first hk => exact Script.commands_same (hx hk) h2 h3 (first_none (n := fadingNode _ e.raw) h4 _) h5 cs
      | again hk => exact Script.commands_same (hx hk) h2 h3 (first_none (n := fadingNode _ e.raw) h4 _) h5 cs
    · obtain ⟨h7, h8⟩ := h6 hk
      rw [h7, h8, show s.lastChecks [] = [] from rfl, List.append_nil]
      exact operationCommands_same h1 h2 cs

end Flowtract.Translate

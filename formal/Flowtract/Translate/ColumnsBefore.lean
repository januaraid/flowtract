import Flowtract.Translate.Followed
import Flowtract.Translate.Sends
import Flowtract.GoogleSql.Tree.Script.ReferenceAltered

/-!
# Flowtract.Translate.ColumnsBefore — the columns an ALTER TABLE begins with are the columns of the report

A script that runs on a table that is there already is read with columns that Flowtract knows of this table before the first statement. Whether ALTER TABLE succeeds depends on them (`GoogleSql.Tree.Reference.Alters`
speaks of `ScopeTable.before`), so they must be the columns the report asks to confirm, and not others: `step_columns_before`. Then no failure that the columns decide is left to the sentence that the statement succeeds.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope ScopeTable)
open Flowtract.GoogleSql.Core (SqlType)
open Flowtract.Adapter (RawNode)

theorem exact_toConfirm (n : String) (ls : List String) : GoogleSql.Tree.toConfirm (GoogleSql.Tree.exactNote n ls) = true := by
  refine GoogleSql.Tree.letter_toConfirm (c := 'I') ?_ rfl
  simp only [GoogleSql.Tree.exactNote, String.toList_append, List.append_assoc]; rfl

theorem all_said {α β : Type} {f : α → Option β} : ∀ {xs : List α}, (xs.filterMap f).length = xs.length → xs.map f = (xs.filterMap f).map some
  | [], _ => rfl
  | x :: xs, h => by
    cases e : f x with
    | none =>
      rw [List.filterMap_cons_none e] at h
      have := List.length_filterMap_le f xs
      simp only [List.length_cons] at h
      omega
    | some b =>
      rw [List.filterMap_cons_some e] at h ⊢
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.map_cons, e, all_said h]

theorem mapped_types {xs : List (String × GoogleSql.Tree.Col)} : ∀ {ts : List SqlType}, xs.mapM (fun c => GoogleSql.Tree.sqlType c.2.type) = .ok ts → xs.filterMap (·.2.type.sql?) = ts := by
  induction xs with
  | nil => intro ts h; cases h; rfl
  | cons x xs ih =>
    intro ts h
    rw [List.mapM_cons] at h
    obtain ⟨t, h1, h⟩ := bind_ok h
    obtain ⟨us, h2, h⟩ := bind_ok h
    cases h
    have h3 : x.2.type.sql? = some t := by
      unfold GoogleSql.Tree.sqlType at h1
      split at h1
      · rename_i e; cases h1; exact e
      · cases h1
    exact (List.filterMap_cons_some (f := fun c : String × GoogleSql.Tree.Col => c.2.type.sql?) h3).trans (by rw [ih h2])

theorem pairs_eq {α : Type} {f : α → Option SqlType} {ys : List (String × SqlType)} : ∀ {xs : List (String × α)}, xs.map (·.1) = ys.map (·.1) → xs.map (fun c => f c.2) = ys.map (fun c => some c.2) →
    xs.map (fun c => (c.1, f c.2)) = ys.map fun c => (c.1, some c.2) := by
  induction ys with
  | nil => intro xs h _; cases xs <;> simp_all
  | cons y ys ih =>
    intro xs h1 h2
    cases xs with
    | nil => cases h1
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at h1 h2 ⊢
      exact ⟨by rw [h1.1, h2.1], ih h1.2 h2.2⟩

variable {sha : ByteArray → String} {i : StepInput}

/-- **A script that changes the columns of a table that is there begins with the columns the report asks to confirm.** It would be false if the script of an update were read with columns that the creation does not leave, or if a
statement that depends on the exact lengths and NOT NULL of this table were read and the answer did not ask for them.

題名: テーブルが既に在るときのスクリプトは、そのテーブルの列を、ノードの出力の列と同じ名前、型、順序で知っていて、列の制限は、作成の文が残すものである。長さか NOT NULL を当てにする文があるか、複製のジョブが分割を置き換えるなら、制限が作成の文の残すものとちょうど同じであることが、外部で確認する前提に載る

`ALTER TABLE` が成功するかどうかのうち、列で決まることは、この列（`ScopeTable.before`）で決まる。ノードの出力の列は、実行の前に在るテーブルが持つはずのスキーマとして、報告に載る（`Verify.known_schema_of_run`）。

述べていないこと: 実際のテーブルが、その列と制限を持つこと（外部で確認する）。権限、行の流し込み、ポリシー、キーや分割の列のために断られないこと（`GoogleSql.Tree.Reference.World.Alterable`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep`、`ds`、`cs` — 成果物の読み取りの報告と、記述子と、渡された契約の全体
* `n`、`raw` — 前の内容を持ち越すノードと、成果物から読み取った、同じ名前のノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類。テーブルが在るときの更新（incremental）か、テーブルが在るときの全件更新（rebuild）
* `before`、`texts` — 最初の文の前に見えるものと、送るジョブの文字列。例: 増分更新の `ALTER TABLE` と `INSERT`
* `t` — 最初の文の前に見える、ノードのテーブル
* `creation`、`c`、`s` — 作成の文字列と、読んだ文と、その後に見えるもの -/
theorem step_columns_before {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, n.source.isUpdate = true → ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ tables, Scripted i d ds cs raw tables ∧
        ∀ path before texts, (path = "incremental" ∨ path = "rebuild") → Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
          ∃ t, before.table? n.name = some t ∧ t.cols.map (fun c => (c.1, c.2.sql?)) = n.columns.map (fun c => (c.1, some c.2)) ∧ t.made = false ∧ t.drawn = some t.limitTexts ∧
            (∃ creation c s, creationOf raw = .ok creation ∧ Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw "create") 0 (.start raw.name none (aroundTables raw tables)) creation c s ∧
              (s.table? raw.name).any (fun own => decide (t.limits = own.limits ∧ t.even = own.even)) = true) ∧
            (∀ c s, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts c s → ∀ ls, GoogleSql.Tree.exactNote n.name ls ∈ s.notes → (n.name, GoogleSql.Tree.exactNote n.name ls) ∈ d.statementPremises) ∧
            (raw.copySource.isSome = true → (n.name, GoogleSql.Tree.exactNote n.name t.limitTexts) ∈ d.statementPremises) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn hup => ?_⟩
  obtain ⟨e, hed, he⟩ := hd.named n hn
  obtain ⟨sql, hm, -, h2, -⟩ := hd.read e hed
  obtain ⟨m, hm', em, es, -⟩ := hd.made e hed
  obtain rfl := step_owner h hn hm' (em.trans he)
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hed
  obtain ⟨g, x, snap, hx, hN⟩ := hd.facts k e hk
  have hb := hN.began
  rw [← es] at hb
  obtain ⟨y, hy, hy1, hy2, hy3, hy4⟩ := step_made h m hn (fun e => by cases hs : m.source <;> rw [hs] at hup e <;> first | (cases hup; done) | (simp [GoogleSql.Tree.Stage.own?] at e; done)) fun _ => ⟨false, false⟩
  rw [hup, ite_eq_left rfl] at hy2
  -- the table that the creation leaves has the names and the types of the node
  have named : ∀ {n' : RawNode} {start : Start} {creation c s own}, n'.name = e.raw.name → (createScript n' start creation).Ends (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) c s →
      s.table? e.raw.name = some own → madeAs e.raw.name own c = true → y ∈ c → own.cols.map (fun c => (c.1, c.2.sql?)) = m.columns.map (fun c => (c.1, some c.2)) := by
    intro n' start creation c s own hn' hcr ho hma hc
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, h4⟩ := hcr
    have h4 : (s.table? n'.name).all (fun t => c.all fun y => y.name != GoogleSql.Core.after n'.name || y.stmt.output.map (·.1) == t.cols.map (·.1)) = true := h4
    rw [hn', ho] at h4
    have e1 := List.all_eq_true.1 h4 y hc
    have e2 := List.all_eq_true.1 hma y hc
    rw [hy1, hy2, ← he] at e1 e2
    simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at e1 e2
    have e3 : own.cols.filterMap (·.2.sql?) = m.columns.map (·.2) := e2.symm.trans (mapped_types hy4)
    have e4 : own.cols.map (·.1) = m.columns.map (·.1) := e1.symm.trans hy3
    have e5 := all_said (f := fun c : String × GoogleSql.Tree.Ty => c.2.sql?) (xs := own.cols) (by
      rw [e3, List.length_map]; simpa using (congrArg List.length e4).symm)
    rw [e3, List.map_map] at e5
    exact pairs_eq e4 e5
  -- every script sent for the table that is there begins with that table
  have starts : ∀ {creation c0 s own}, creationOf e.raw = .ok creation → Jobs (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw "create") 0 (.start e.raw.name none (aroundTables e.raw e.tables)) creation c0 s →
      s.table? e.raw.name = some own → own.cols.map (fun c => (c.1, c.2.sql?)) = m.columns.map (fun c => (c.1, some c.2)) → queryOnly e.raw = false →
      ∃ raw ∈ f.static.report.reading.extraction.content.nodes, raw.name = m.name ∧ ∃ tables, Scripted i d ds f.contracts raw tables ∧
        ∀ path before texts, (path = "incremental" ∨ path = "rebuild") → Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env tables raw) (aroundTables raw tables) raw path before texts →
          ∃ t, before.table? m.name = some t ∧ t.cols.map (fun c => (c.1, c.2.sql?)) = m.columns.map (fun c => (c.1, some c.2)) ∧ t.made = false ∧ t.drawn = some t.limitTexts ∧
            (∃ creation c s, creationOf raw = .ok creation ∧ Jobs (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env tables raw "create") 0 (.start raw.name none (aroundTables raw tables)) creation c s ∧
              (s.table? raw.name).any (fun own => decide (t.limits = own.limits ∧ t.even = own.even)) = true) ∧
            (∀ c s, Jobs (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env tables raw path) 0 before texts c s → ∀ ls, GoogleSql.Tree.exactNote m.name ls ∈ s.notes → (m.name, GoogleSql.Tree.exactNote m.name ls) ∈ d.statementPremises) ∧
            (raw.copySource.isSome = true → (m.name, GoogleSql.Tree.exactNote m.name t.limitTexts) ∈ d.statementPremises) := by
    intro creation c0 s own hc hj ho hcols hq
    obtain ⟨h0, -, h3⟩ := hd.scripted hf hed hq
    refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, he, e.tables, h0, fun path before texts hp hs => ?_⟩
    obtain ⟨cs, s', hj', hk', -⟩ := h3 _ _ _ hs
    cases hs with
    | create => exact absurd hp (by decide)
    | refresh => split at hp <;> exact absurd hp (by decide)
    | update h1 h4 h5 _ | rebuild h1 h4 h5 _ _ _ _ _ =>
      cases hc.symm.trans h1
      cases (hj.unique h4).2
      cases ho.symm.trans h5
      have hn' : own.name = e.raw.name := by simpa using List.find?_some ho
      refine ⟨{ own with name := e.raw.name, made := false, drawn := some own.limitTexts }, by simp [Scope.table?, Scope.start, he], hcols, rfl, rfl, ⟨_, _, _, hc, hj, ?_⟩, fun c2 s2 h2' ls hx => ?_, fun hcopy => ?_⟩
      · rw [ho]; simp
      · cases (h2'.unique hj').2
        exact he ▸ h2 _ (hk'.notes (he ▸ hx)) (exact_toConfirm _ _)
      · refine he ▸ h2 _ (hk'.notes (hj'.carry (p := (·.notes)) (fun h _ => GoogleSql.Tree.item_noted h _) (fun _ => rfl) ?_)) (exact_toConfirm _ _)
        show _ ∈ (if e.raw.copySource.isSome = true then _ else _) ++ _
        rw [ite_eq_left hcopy]
        exact List.mem_append_left _ List.mem_cons_self
  generalize e.fading = fs at hb
  generalize m.source = S at hb hup hy
  cases hb with
  | query | view =>
    rcases stageOf_forms snap e.raw.kind _ with e | e | e | e <;> rw [e] at hup <;> cases hup
  | script | only | operation => cases hup
  | update hi hj hc ho hm' _ _ _ _ _ =>
    obtain ⟨_, _, hj1, -⟩ := id hc
    exact starts (by unfold creationOf; rw [hi]; exact hj) hj1 ho (named rfl hc ho hm' (by simpa [GoogleSql.Tree.Stage.nodes] using hy)) (by simp [queryOnly, hi])
  | keeps hq hk _ hi hj hc ho hm' _ _ _ =>
    obtain ⟨_, _, hj1, -⟩ := id hc
    exact starts (by unfold creationOf; rw [hi, hk]; exact hj) hj1 ho (named (n' := fadingNode _ e.raw) rfl hc ho hm' (by simpa [GoogleSql.Tree.Stage.nodes] using hy)) hq

end Flowtract.Translate

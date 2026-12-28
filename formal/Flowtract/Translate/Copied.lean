import Flowtract.GoogleSql.Tree.Script.Copies
import Flowtract.Translate.Followed
import Flowtract.Translate.Goes

/-!
# Flowtract.Translate.Copied — what a copied table takes over, and what one run leaves for the next

`checkScopes` looks at what is seen after the last statement of every script of a node. Here is what follows from it for the scripts of a delivered translation.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Tree (Scope)

variable {sha : ByteArray → String} {i : StepInput}

/-- 意味: ノード `n` のスクリプトがテーブル `source` を LIKE、COPY、CLONE の元にしても、分かっているかぎり、新しいテーブルが引き継ぐ期限も制限も無いこと。
`tables` は、依存先のテーブルの宣言。

* `own` — 元が自分のテーブルなら、行は期限で消えない
* `expires` — 元が宣言されたテーブルなら、行は期限で消えない
* `columns` — そのどの列も、NOT NULL ではなく、NOT NULL の項目を含まず、長さも桁の指定も持たない -/
structure HandsOverNothing (n : RawNode) (tables : List Schema.Table) (source : String) : Prop where
  own : source = n.name → n.expires.loses = false
  expires : ∀ t, tables.find? (·.table == source) = some t → t.expires.loses = false
  columns : ∀ t, tables.find? (·.table == source) = some t → ∀ c ∈ t.columns, c.mode ≠ .required ∧ requiredInside c.type = false ∧ c.params = []

theorem said {n : RawNode} {s : Scope} (h : unsaidSetting? n s = none) :
    (∀ x ∈ s.aged, (∃ c now r, Goes c now r x.2) → x.1 = n.name ∧ ∀ c now r, Goes c now r x.2 → Goes c now r n.expires) ∧
      ∀ t, s.table? n.name = some t → t.filtered = some true → n.filterOn.isSome = true := by
  unfold unsaidSetting? at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  refine ⟨fun x hx ⟨c, now, r, hg⟩ => ?_, fun t ht hf => ?_⟩
  · have := List.find?_eq_none.1 h1 x hx
    have hl : x.2.loses = true := by
      cases e : x.2 with
      | never => rw [e] at hg; exact hg.elim
      | _ => rfl
    simp only [hl, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1, fun _ _ _ hg => goes_covers this.2 hg⟩
  · rw [ht] at h2
    cases e : n.filterOn with
    | some _ => rfl
    | none => simp [e, hf] at h2

/-- What `checkScopes` accepts, one check after the other. -/
theorem checkScopes_ok {n : RawNode} {tables : List Schema.Table} {own : Option GoogleSql.Tree.ScopeTable} {scopes : List Scope}
    (h : checkScopes n tables own scopes = .ok ()) {s : Scope} (hs : s ∈ scopes) :
    (n.kind ≠ .operation → unsaidSetting? n s = none) ∧ copiedLimit n tables s = none ∧ (∀ o t, own = some o → s.table? n.name = some t → o.difference t = none) ∧
      copiesFit n own scopes = true ∧ s.given = [] ∧ keyUnseen? n s = none := by
  unfold checkScopes at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hf
    split at h
    · cases h
    · rename_i hc
      split at h
      · cases h
      split at h
      · cases h
      · rename_i hd
        split at h
        case isFalse => cases h
        rename_i hp
        split at h
        case isFalse => cases h
        rename_i hg
        split at h
        · cases h
        rename_i hu
        refine ⟨fun hk => ?_, List.findSome?_eq_none_iff.1 hc s hs, fun o t ho ht => ?_, hp, List.isEmpty_iff.1 (List.all_eq_true.1 hg s hs), List.findSome?_eq_none_iff.1 hu s hs⟩
        · rw [ite_eq_right (by simpa using hk)] at hf
          exact List.findSome?_eq_none_iff.1 hf s hs
        · subst ho
          have := List.findSome?_eq_none_iff.1 hd s hs
          rw [ht] at this
          exact this

theorem copiedLimit_none {n : RawNode} {tables extra : List Schema.Table} {s : Scope} (h : copiedLimit n (tables ++ extra) s = none) {m : String} (hm : m ∈ s.copied) :
    HandsOverNothing n tables m := by
  have h := List.findSome?_eq_none_iff.1 h m hm
  split at h
  · cases h
  · rename_i ho
    have key : ∀ t, tables.find? (·.table == m) = some t → t.expires.loses = false ∧
        ∀ c ∈ t.columns, (decide (c.mode = .required) || requiredInside c.type || !c.params.isEmpty) = false := fun t ht => by
      rw [List.find?_append, ht, Option.some_or, Option.bind_some] at h
      split at h
      · cases h
      · rename_i he
        exact ⟨by simpa using he, fun c hc => by simpa using List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) c hc⟩
    refine ⟨fun e => ?_, fun t ht => (key t ht).1, fun t ht c hc => ?_⟩
    · subst e; simpa using ho
    · have := (key t ht).2 c hc
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', List.isEmpty_iff] at this
      exact ⟨this.1.1, this.1.2, this.2⟩

theorem Passes.nothing {n : RawNode} {tables : List Schema.Table} {own : Option GoogleSql.Tree.ScopeTable} {s : Scope} (h : Passes n tables own s) {m : String}
    (hm : m ∈ s.copied) : HandsOverNothing n tables m := by
  obtain ⟨e, extra, scopes, he, -, hs, h⟩ := h
  have k := copiedLimit_none (checkScopes_ok h hs).2.1 hm
  refine ⟨fun e' => ?_, k.expires, k.columns⟩
  have := k.own e'
  exact Bool.eq_false_iff.2 fun hl => by rw [he hl] at this; cases this

/-- 題名: 既定の値の比較を通った 2 つのテーブルが同じ列を持つなら、一方で分かっているどの既定の値も、他方で同じである

変数:
* `own`、`after` — 比べるテーブル。作成の後のものと、スクリプトの後のもの
* `k` — 列の番号 -/
theorem difference_none {own after : GoogleSql.Tree.ScopeTable} (h : own.difference after = none) (hc : own.cols = after.cols) {k : Nat} (hk : k < own.cols.length) :
    (own.initial k).keptBy (after.initial k) = true := by
  unfold GoogleSql.Tree.ScopeTable.difference at h
  rw [ite_eq_right (fun e => e hc)] at h
  have := List.findSome?_eq_none_iff.1 h k (List.mem_range.2 hk)
  split at this
  · assumption
  · cases this

/-- The scripts of a node with what `checkScopes` was given. -/
theorem step_passes {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → ∃ tables, Scripted i d ds cs raw tables ∧
      AllPass (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw tables := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn => ?_⟩
  obtain ⟨e, hed, he⟩ := hd.named n hn
  obtain ⟨sql, hm, -⟩ := hd.read e hed
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, he, fun hq => ?_⟩
  exact ⟨e.tables, (hd.scripted hf hed hq).1, (hd.free e hed hq).2.2⟩

/-- **A copied table takes over nothing that is known and not modelled.**

題名: 渡された変換のどのスクリプトでも、LIKE、COPY、CLONE の元に書かれたテーブルは、行が期限で消えず、宣言されたどの列も、NOT NULL でなく、長さも桁の指定も持たない

新しいテーブルは、これらを元から引き継ぐ。スクリプトの読み取りは、元がスクリプトの外なら、引き継ぐものが無いとして読む。そこで、あると分かっている元を断る。元が、スクリプトの前の文が作ったテーブルでも、その名前の宣言があれば同じである。

述べていないこと: 宣言されていない元と、パイプラインのノードが残す元。これらについては `step_taken` が述べる。依存先が宣言されたとおりであること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `ds`、`cs`、`raw` — 記述子と、渡された契約の全体と、成果物から読み取ったノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類。例: `create`
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文
* `ddl` — テーブルを作るか消す文かどうか
* `c` — CREATE TABLE の文。例: `CREATE TABLE p.d.t LIKE p.d.s`
* `joined` — ソースの行に値を足す変数のテーブル
* `source` — 元のテーブルの名前。例: `p.d.s` -/
theorem step_copied {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → ∃ tables, Scripted i d ds cs raw tables ∧
      ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
        ∀ z, JobIn (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts z → ∀ ddl c joined source, z.item.kind = .statement ddl →
          z.item.raw (d.treeDecls cs).env z.before z.answer = .ok (.create c, joined) → c.source? = some source → HandsOverNothing raw tables source := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq => ?_⟩
  obtain ⟨tables, hs, hp⟩ := hp hq
  refine ⟨tables, hs, fun path before texts ht z hz ddl c joined source hk hr hc => ?_⟩
  obtain ⟨commands, s, own, hj, hp, -⟩ := hp path before texts ht
  exact hp.nothing (hz.carry (p := (·.copied)) GoogleSql.Tree.item_copied (fun _ => rfl) hj (GoogleSql.Tree.item_source hz.does hk hr hc))

/-- **Every run leaves the default values that the next one was read with.**

題名: 渡された変換のどのノードでも、更新を読むときに在るとしたテーブルで分かっている列の既定の値は、作成、更新、全件更新のどのスクリプトの後でも同じである。操作のほかのノードでは、文が分割の期限を付けるのはノードのテーブルだけで、その期限で消えうる行は、ノードの期限でも消えうる。文がノードのテーブルに絞り込みを要求させるなら、ノードの設定も要求する

INSERT が値を与えない列には、既定の値が入る。更新の文は、作成の後のテーブルが在るとして読むので、どれかのスクリプトが既定の値を変えれば、次の更新は、読んだとおりにはならない。

述べていないこと: 分からないとした既定の値。それを使う文は、読み取りが断る。スクリプトの後の列が、作成の後と違うとき。列が同じことは `step_update_shape` と `step_outputs` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `ds`、`cs`、`raw` — 記述子と、渡された契約の全体と、成果物から読み取ったノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類。例: `refresh`
* `before` — 最初の文の前に見えるもの
* `texts`、`again` — ジョブの文字列。`again` は、更新で送るもの
* `commands`、`s` — 読んだ文の並びと、最後の文の後に見えるもの
* `own` — 更新の前に在るとしたテーブル
* `after` — スクリプトの後の、ノードのテーブル
* `k` — 列の番号 -/
theorem step_defaults {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → ∃ tables, Scripted i d ds cs raw tables ∧
      ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
        ∃ commands s, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts commands s ∧
          (raw.kind ≠ .operation → (∀ x ∈ s.aged, (∃ c now r, Goes c now r x.2) → x.1 = raw.name ∧ ∀ c now r, Goes c now r x.2 → Goes c now r raw.expires) ∧
            ∀ t, s.table? raw.name = some t → t.filtered = some true → raw.filterOn.isSome = true) ∧
          ∀ own again, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw "incremental" (.start raw.name (some own) (aroundTables raw tables)) again →
            ∀ after, s.table? raw.name = some after → own.cols = after.cols → ∀ k < own.cols.length, (own.initial k).keptBy (after.initial k) = true := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq => ?_⟩
  obtain ⟨tables, hs, hp⟩ := hp hq
  refine ⟨tables, hs, fun path before texts ht => ?_⟩
  obtain ⟨commands, s, own, hj, ⟨e, extra, scopes, -, he, hm, hc⟩, hu⟩ := hp path before texts ht
  obtain ⟨b1, -, b3, -⟩ := checkScopes_ok hc hm
  refine ⟨commands, s, hj, fun hk => by have := b1 hk; rw [he hk] at this; exact said this, fun o again ho after ha hcols k hk => difference_none ?_ hcols hk⟩
  obtain ⟨o', e1, e2, e3⟩ := hu o again ho
  have := b3 o' after e1 ha
  unfold GoogleSql.Tree.ScopeTable.difference GoogleSql.Tree.ScopeTable.initial at this ⊢
  rwa [e2, e3] at this

/-- What `copiesFit` says of one of the scripts. -/
theorem copiesFit_left {n : RawNode} {own : Option GoogleSql.Tree.ScopeTable} {scopes : List Scope} (h : copiesFit n own scopes = true) (hn : n.copySource.isSome = true)
    {s : Scope} (hs : s ∈ scopes) :
    ∃ t, s.table? n.name = some t ∧ t.steady = true ∧ t.laid.1.1 ≠ [] ∧ ∀ x ∈ s.replaced, x.1 = n.name → x.2 = some t.laid := by
  unfold copiesFit at h
  have hn : n.copySource.isNone = false := by rw [← Option.not_isSome, hn]; rfl
  rw [hn, Bool.false_or] at h
  cases own with
  | none => cases h
  | some o =>
  rw [Option.any_some] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := h
  obtain ⟨h3, h4⟩ := h3 s hs
  cases ht : s.table? n.name with
  | none => rw [ht] at h3; cases h3
  | some t =>
    rw [ht] at h3
    have h3 : t.form = _ := of_decide_eq_true h3
    simp only [GoogleSql.Tree.ScopeTable.form, h1, ite_true] at h3 h4
    split at h3
    · rename_i hy
      refine ⟨t, rfl, hy, fun e => ?_, fun x hx e => ?_⟩
      · rw [← Option.some.inj h3, e] at h2; simp at h2
      · have := h4 x hx
        simp only [e, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at this
        rw [this, h3]
    · cases h3

/-- **The copy jobs find the partitioning of the settings.**

題名: 渡された変換で、分割を複製のジョブで置き換えるノードのどのスクリプトも、分割されたテーブルを残し、スクリプトの文が、前からあるかもしれないその名前のテーブルを置き換えるときに書いた分割とクラスタ化は、残したものと同じである

dbt は copy_partitions で、中間テーブルの分割を、対象のテーブルの同じ分割へ複製する。ツールの作成の文は、設定の分割とクラスタ化を書く。後のフックがテーブルを作り直して分割を変えると、次の実行の複製は、違う形のテーブルへ書くことになる。

述べていないこと: 実行の前に在るテーブルの分割が、設定のとおりであること。複製のジョブが成功すること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `ds`、`cs`、`raw` — 記述子と、渡された契約の全体と、成果物から読み取ったノード
* `tables` — 解析のときに宣言した表
* `path` — 実行の種類。例: `create`
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `commands`、`s` — 読んだ文の並びと、最後の文の後に見えるもの
* `after` — スクリプトの後の、ノードのテーブル
* `x` — 置き換えたテーブルの名前と、文が書いた分割とクラスタ化 -/
theorem step_copy_split {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d fun ds cs raw => queryOnly raw = false → raw.copySource.isSome = true →
      ∃ tables, Scripted i d ds cs raw tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
          ∃ commands s after, Jobs (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts commands s ∧ s.table? raw.name = some after ∧
            after.steady = true ∧ after.laid.1.1 ≠ [] ∧ ∀ x ∈ s.replaced, x.1 = raw.name → x.2 = some after.laid := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq hr => ?_⟩
  obtain ⟨tables, hs, hp⟩ := hp hq
  refine ⟨tables, hs, fun path before texts ht => ?_⟩
  obtain ⟨commands, s, own, hj, ⟨e, extra, scopes, -, -, hm, hc⟩, -⟩ := hp path before texts ht
  obtain ⟨t, k⟩ := copiesFit_left (checkScopes_ok hc hm).2.2.2.1 hr hm
  exact ⟨commands, s, t, hj, k⟩

end Flowtract.Translate

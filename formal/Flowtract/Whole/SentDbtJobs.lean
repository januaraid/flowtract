import Flowtract.Whole.SentDbtRead
import Flowtract.Adapter.Sent

/-!
# Flowtract.Whole.SentDbtJobs — from the update to the run of a node

`RawNode.jobs` puts the jobs of the update between the hooks and joins the texts of each job. Here the texts of the jobs of a whole update run, hooks included, are compared with those of the definition of dbt.
-/

namespace Flowtract.Whole.Dbt

open Adapter (Json DbtUpdate RawNode Piece scriptText blankText)

/-- 意味: ジョブの文字列の並びを、送るスクリプトにしたもの。空白だけのジョブは送らない（`RawNode.jobs` のもの）。 -/
def scripts (jobs : List (List String)) : List String := (jobs.map scriptText).filter (!blankText ·)

theorem attach_nil : ∀ (js : List (List String)), js ≠ [] → Piece.fill.attach [] [] js = js
  | [], h => absurd rfl h
  | [j], _ => by simp [Piece.fill.attach]
  | j :: k :: js, _ => by simp [Piece.fill.attach, attach_nil (k :: js) (by simp)]

theorem fill_main {js : List (List String)} (h : js ≠ []) : Piece.fill js [.main] = js := attach_nil js h

theorem fill_hook (js : List (List String)) (r : Adapter.Role) (x : String) : Piece.fill js [.sql r x] = [[x]] := rfl

/-- 題名: フックと更新の文からなる実行で送るスクリプトは、前のフック、更新のジョブ、後のフックを、この順に並べたものである

変数:
* `n` — ノード
* `pre`、`post` — 前と後のフックの SQL
* `js` — 更新のジョブ。例: `MERGE` 一文のジョブ一つ -/
theorem jobs_around {n : RawNode} {t : Adapter.Destination} {path : Adapter.RunPath} {pre post : List String} {js : List (List String)}
    (hr : n.runs.on path = pre.map ([Piece.sql .before ·]) ++ [[.main]] ++ post.map ([Piece.sql .after ·])) (hm : n.mainJobs t path = some js) (hj : js ≠ []) :
    n.jobs t path = some (scripts (pre.map ([·]) ++ js ++ post.map ([·]))) := by
  have hf : ∀ (r : Adapter.Role) (l : List String), (l.map ([Piece.sql r ·])).flatMap (Piece.fill js) = l.map ([·]) := by
    intro r l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, List.flatMap_cons, fill_hook, ih]; rfl
  unfold RawNode.jobs
  rw [hm, hr]
  simp only [Option.bind_eq_bind, Option.bind_some, List.flatMap_append, hf, List.flatMap_cons, List.flatMap_nil, fill_main hj, List.append_nil]
  rfl

/-- 意味: dbt の送るフックの文字列。 -/
def hookTexts (hs : List Hook) : List String := ((hs.filter (·.inside)).filter (!·.text.isEmpty)).map (·.text)

theorem hooksInside_jobs (hs : List Hook) : (hooksInside hs).jobs = (hookTexts hs).map ([·]) := by
  unfold hooksInside hookTexts Plan.jobs only
  simp [List.filterMap_map, Part.text, Function.comp_def]

theorem docs_jobs (s : Settings) : (docs s).jobs = [] := by unfold docs when_ only Plan.jobs; cases s.docs <;> rfl

theorem dropped_jobs (b : Bool) (x : String) : (when_ b [.drop x]).jobs = [] := by unfold when_ only Plan.jobs; cases b <;> rfl

/-- 題名: 既にあるテーブルの増分更新で、dbt の送るジョブは、前のフック、更新、後のフック、権限を、この順に並べたものである

変数:
* `s` — 増分更新のモデルの設定
* `w` — 倉庫。テーブルがあり、全件更新を求めていないもの
* `q` — 更新のクエリ -/
theorem incremental_jobs {s : Settings} {w : World} (q : String) (hw : w.stands = .table) (hf : refreshes s w = false) (hc : (s.partition.any (·.copies) && s.strategy == .merge) = false)
    (hs : (update s w (optionsClause s.tempOptions) q).stops = none) :
    (incremental s w q).jobs = (hookTexts s.pre).map ([·]) ++ (update s w (optionsClause s.tempOptions) q).jobs ++ (hookTexts s.post).map ([·]) ++ (grants s w "table" true).jobs := by
  have hi : ∀ hs, (hooksInside hs).stops = none := fun _ => rfl
  have hg : (grants s w "table" true).stops = none := by unfold grants; split <;> rfl
  have hd : (docs s).stops = none := rfl
  have ho : (only []).jobs = [] := rfl
  have ho' : (only []).stops = none := rfl
  unfold incremental
  simp only [hw, hf, hc, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, show (Stands.table != .absent) = true from rfl, show (Stands.table != .view) = true from rfl, Bool.not_true]
  simp [Plan.jobs_append, Plan.stops_append, hi, hs, hg, hd, ho, ho', hooksInside_jobs, docs_jobs, dropped_jobs]

theorem update_jobs_ne (d : DbtUpdate) (t : Adapter.Destination) (q : String) : d.jobs t q ≠ [] := by
  unfold DbtUpdate.jobs
  cases d.method
  all_goals
    intro h
    have := (List.append_eq_nil_iff.mp h).2
    cases this

theorem copied_kept {a : Option String} {k : Adapter.DeclaredKey} {ps : List String} {rest d : DbtUpdate} (h : Adapter.dbtStatement a k ps rest = .dbt d) : d.copied = rest.copied := by
  unfold Adapter.dbtStatement at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem update_ends {d : DbtUpdate} {s : Settings} (h : Agrees d s) {w : World} (hs : (reconciled s w).stops = none) (o q : String) : (update s w o q).stops = none := by
  have hu : ∀ m c, (updating s w o q m c).stops = none := by
    intro m c
    have := h.method
    unfold updating
    cases hd : d.method with
    | merge k => rw [hd] at this; rw [this.1]; rfl
    | overwriteDynamic p =>
      rw [hd] at this
      obtain ⟨a, b, r, e, _⟩ := this
      rcases a with a | a <;> simp only [a, e, b] <;> cases r.copies <;> rfl
    | overwriteStatic p ps =>
      rw [hd] at this
      obtain ⟨a, b, c, r, e, f, _⟩ := this
      have hb : s.partitions.isEmpty = false := by rw [c]; simpa using b
      rcases a with a | a <;> simp only [a, e, f, hb] <;> rfl
  unfold update
  cases s.onChange != .ignore <;> simp [Plan.stops_append, hs, hu, only]

/-- 題名: 外部キーを除いても、更新が途中で止まるかどうかは変わらない -/
theorem update_ends_too {s : Settings} {w : World} {o q : String} (h : (update s.withoutReferences w o q).stops = none) : (update s w o q).stops = none := by
  have hu : ∀ m c, (updating s.withoutReferences w o q m c).stops = (updating s w o q m c).stops := by
    intro m c; unfold updating Settings.withoutReferences only stopping
    cases s.strategy
    · rfl
    all_goals
      cases s.partition with
      | none => rfl
      | some p => cases hp : p.copies <;> cases s.partitions <;> simp [hp]
  unfold update at h ⊢
  have hr : reconciled s.withoutReferences w = reconciled s w := rfl
  have hc : s.withoutReferences.onChange = s.onChange := rfl
  rw [hc, hr] at h
  simp only [Plan.stops_append] at h ⊢
  rw [hu] at h
  cases hx : s.onChange != .ignore <;> simp_all [Plan.stops_append, only]

/-- **A whole update run of a model.** The two right-hand sides differ in the clause `OPTIONS` of the intermediate table only (I2), and in the grants, which are not written (I7).

題名: 受け付けた増分更新のモデルの、更新の実行で、Flowtract が書くジョブは、フックも含めて、dbt の送るジョブと、途中のテーブルの `OPTIONS` と外部キー、権限のほかは同じ文字列からなる

述べていないこと: `entry_written` の述べていないこと。フックの文字列が同じこと（`hpre`、`hpost`。受け付けたモデルでは `node_updated` が示す）。文を 1 つのジョブにつなぐときの、空白と `;`。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `w` — 倉庫。テーブルがあり、全件更新を求めていないもの
* `q` — 更新のクエリ -/
theorem node_update {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : Settings.ofEntry e render = .ok s) {d : DbtUpdate}
    (hk : Adapter.Dbt.nodeKind inc fr e = .incremental) (hd : Adapter.Dbt.statementOf inc e = .dbt d) (ha : Adapter.Dbt.settingProblems ctx e = []) (hm : s.strategy ≠ .microbatch) (hp : d.copied = false)
    (hi : (Adapter.Dbt.otherEntry inc (Adapter.Dbt.idOf e)).bind Adapter.Dbt.headerOf = Adapter.Dbt.headerOf e)
    (hh : ∀ t, s.header = some t → Adapter.blankText t = false)
    (hpre : Adapter.Dbt.hookSql ctx "pre-hook" e = hookTexts s.pre) (hpost : Adapter.Dbt.hookSql ctx "post-hook" e = hookTexts s.post)
    {t : Adapter.Destination} {w : World} (h1 : t.table = s.this) (h2 : t.temp = s.temp) (hn : t.nullsMatch = some w.nulls)
    (hl : t.columns = if (s.onChange != .ignore) && !w.made.isEmpty then w.made else w.columns) (hw : w.stands = .table) (hf : refreshes s w = false)
    (hs : (reconciled s w).stops = none) {q : String} (hq : Adapter.Dbt.incrementalCode inc (Adapter.Dbt.idOf e) = some q) :
    (Adapter.Dbt.modelNode ctx inc fr e).jobs t .incremental =
        some (scripts ((hookTexts s.pre).map ([·]) ++ (update s.withoutReferences w (Adapter.optionsText (Adapter.contractOptions d.contract q)) q).jobs ++ (hookTexts s.post).map ([·]))) ∧
      (incremental s w q).jobs =
        (hookTexts s.pre).map ([·]) ++ (update s w (optionsClause s.tempOptions) q).jobs ++ (hookTexts s.post).map ([·]) ++ (grants s w "table" true).jobs := by
  have hkind : Adapter.Dbt.kindOf e = .incremental := by
    unfold Adapter.Dbt.nodeKind at hk
    split at hk
    · cases hk
    · split at hk
      · cases hk
      · exact hk
  have P := Settings.parts h
  have hmb : Adapter.Dbt.microbatch e = false := by
    have hks : s.kind = .incremental := by have := P.kind; rw [kind_read hkind] at this; exact (Except.ok.inj this).symm
    unfold Adapter.Dbt.microbatch
    rcases strategy_read (hks ▸ P.strategy) hm with ⟨_, h | h⟩ | ⟨_, h⟩ <;> simp [h]
  have hbare : bare d = d := by
    unfold Adapter.Dbt.settingProblems at ha
    simp only [List.append_eq_nil_iff] at ha
    have := (statement_read h hd hkind (by simp_all) (by simp_all) hi hh).2
    rw [Adapter.Dbt.batchDeclarations, hmb] at this
    cases d; simp_all [bare]
  constructor
  · rw [← entry_written h hd hkind ha hp hi hh h1 h2 hn hl hs q, hbare, ← hpre, ← hpost]
    refine jobs_around ?_ ?_ (update_jobs_ne d t q)
    · show (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _ = _
      rw [hk]
      simp only [show Adapter.supportedNodeKind .incremental = true from rfl, ite_true]
      unfold Adapter.Dbt.runsOf
      simp only [hkind, beq_self_eq_true, ite_true]; rfl
    · unfold RawNode.mainJobs
      show (do let i ← (if Adapter.Dbt.nodeKind inc fr e = Dependency.NodeKind.incremental then some (Adapter.Dbt.incrementalOf ctx inc fr e) else none); _) = _
      rw [hk]
      simp only [ite_true, Option.bind_eq_bind, Option.bind_some, Adapter.Dbt.incrementalOf, hq, Option.map_some, hd, Adapter.Dbt.batchedQuery, hmb, Bool.false_eq_true, ite_false, Adapter.UpdateStatement.jobs]
      have : (d.jobs t q).isEmpty = false := by simpa using update_jobs_ne d t q
      simp [this]
  · unfold Adapter.Dbt.settingProblems at ha
    simp only [List.append_eq_nil_iff] at ha
    have A := (statement_read h hd hkind (by simp_all) (by simp_all) hi hh).1
    have hcop : (s.partition.any (·.copies) && s.strategy == .merge) = false := by
      have h1 := (partition_read P.partition (Stores.not_view (.inl hkind))).2
      have h2 := copied_kept hd
      rw [hp] at h2
      have h3 : false = Adapter.Dbt.copiesPartitions e := h2
      rw [h1] at h3
      cases hq : s.partition with
      | none => rfl
      | some p => rw [hq] at h3; have : p.copies = false := h3.symm; simp [this]
    exact incremental_jobs q hw hf hcop (update_ends_too (update_ends A hs _ q))

end Flowtract.Whole.Dbt

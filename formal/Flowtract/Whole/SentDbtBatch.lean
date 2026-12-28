import Flowtract.Whole.SentDbtCreation

/-!
# Flowtract.Whole.SentDbtBatch — batches, and partitions replaced by copy jobs

The jobs of an update run of every accepted incremental model, `microbatch` and `copy_partitions` included.

For a batch dbt runs the incremental materialization with the code of the batch, and the statements are those of `insert_overwrite`. Flowtract writes the same, with the two moments of the window as variables, which it declares in one place.

With `copy_partitions` dbt reads the partitions of the intermediate table and copies each with a call of its own. Flowtract writes statements in the place of the copies. That these leave the rows the copies leave is `Translate.step_copies_read`, about the statements as they were read; here it is shown at which job they stand.
-/

namespace Flowtract.Whole.Dbt

open Adapter (Json DbtUpdate RawNode Piece PartitionSpec Destination blankText scriptText sentText)

/-! ## Partitions replaced by copies -/

/-- 意味: 複製のジョブの代わりに Flowtract の書く文の並び。分割の値の NULL と古すぎる年を断る文、分割の一覧を作る文、一覧の分割を置き換える `MERGE`。dbt は、どれも送らない。 -/
def inPlace (p : PartitionSpec) (t : Destination) : List String :=
  ["declare dbt_partitions_for_replacement array<" ++ p.dataType ++ ">", Adapter.copyable p t.temp,
    "set (dbt_partitions_for_replacement) = (\n  select as struct\n    array_agg(distinct " ++ p.wrapped "" ++ " IGNORE NULLS)\n  from " ++ t.temp ++ "\n)",
    "merge into " ++ t.table ++ " as DBT_INTERNAL_DEST\nusing " ++ ("(\nselect * from " ++ t.temp ++ "\n)") ++ " as DBT_INTERNAL_SOURCE\non FALSE\nwhen not matched by source\n and " ++
      p.wrapped "DBT_INTERNAL_DEST." ++ " in unnest(dbt_partitions_for_replacement)\n then delete" ++ "\nwhen not matched then insert\n  (" ++ Adapter.columnList t.columns ++ ")\nvalues\n  (" ++ Adapter.columnList t.columns ++ ")"]

/-- 題名: `copy_partitions` の更新で、dbt のすることは、途中のテーブルを作るジョブ、列の追加、途中のテーブルにある分割ごとの複製、途中のテーブルを消すジョブを、この順に並べたものである

変数:
* `s` — 設定。`r` は、その分割の宣言
* `w` — 倉庫。`found` は、途中のテーブルにある分割
* `o`、`q` — 途中のテーブルの `OPTIONS` の句と、クエリ -/
theorem copied_acts {s : Settings} {w : World} {r : Partition} (hst : s.strategy = .insertOverwrite ∨ s.strategy = .microbatch) (hpt : s.partitions = []) (e : s.partition = some r) (hr : r.copies = true)
    (hs : (reconciled s w).stops = none) (o q : String) :
    (update s w o q).acts = .job (staging s o q) :: ((if s.onChange != .ignore then (reconciled s w).acts else []) ++ w.found.map (.copy s.temp s.this) ++ [.job [cleaning s]]) := by
  have hcmp : ∀ q, (compared s q).filter Step.acts = [] := by intro q; unfold compared; cases s.contract <;> rfl
  have hj : ∀ ps, Step.acts (.job ps) = true := fun _ => rfl
  have ha : ∀ x, Step.acts (.ask x) = false := fun _ => rfl
  have hcp : ∀ l : List String, (l.map (Step.copy s.temp s.this)).filter Step.acts = l.map (Step.copy s.temp s.this) := fun l => List.filter_eq_self.2 fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl
  unfold update updating
  rcases hst with hst | hst <;> simp only [hst, e, hr, ite_true, hpt] <;> cases hC : (s.onChange != .ignore) <;>
    simp [Plan.steps_append, Plan.stops_append, hs, Plan.acts, only, hcmp, hj, ha, hcp]

/-- **Where the copies stand.** Both make the intermediate table in a job of its own and drop it at the end.

題名: `copy_partitions` の更新で、Flowtract の書くジョブは、途中のテーブルを作る dbt と同じジョブと、dbt の複製の代わりの文に、dbt と同じ、途中のテーブルを消す文を続けた 1 つのジョブである

述べていないこと: 代わりの文が、複製と同じ行を残すこと（`Translate.step_copies_read`）。

変数:
* `d` — Flowtract の読んだ更新の宣言
* `s` — 同じことを述べる dbt の設定
* `t` — 対象と途中のテーブルの名前と、列
* `q` — クエリ -/
theorem update_copied {d : DbtUpdate} {s : Settings} (h : Agrees d s) {t : Destination} (h1 : t.table = s.this) (h2 : t.temp = s.temp) (hp : d.copied = true)
    (hm : s.strategy ≠ .merge) (q : String) :
    ∃ p, (s.strategy = .insertOverwrite ∨ s.strategy = .microbatch) ∧ s.partitions = [] ∧ s.partition = some p ∧ p.copies = true ∧
      d.jobs t q = [(staging s (Adapter.optionsText (Adapter.contractOptions d.contract q)) q).map Part.text, inPlace p.spec t ++ [(cleaning s).text]] := by
  have hst := staging_written h h1 h2 q
  have hc := h.copied
  rw [hp] at hc
  have ht := h.method
  cases hme : d.method with
  | merge k => rw [hme] at ht; exact absurd ht.1 hm
  | overwriteStatic p ps =>
    rw [hme] at ht
    obtain ⟨-, -, -, r, e, f, -⟩ := ht
    rw [e] at hc; simp [f] at hc
  | overwriteDynamic p =>
    rw [hme] at ht
    obtain ⟨hst', hpt, r, e, rfl⟩ := ht
    have hr : r.copies = true := by rw [e] at hc; exact hc.symm
    refine ⟨r, hst', hpt, e, hr, ?_⟩
    unfold DbtUpdate.jobs inPlace
    simp only [hme, hst, hp, Bool.or_true, ite_true, h2]
    have cut : " in unnest(dbt_partitions_for_replacement)\n then delete\nwhen not matched then insert\n  (" = " in unnest(dbt_partitions_for_replacement)\n then delete" ++ "\nwhen not matched then insert\n  (" := by decide
    simp [Part.text, cleaning, String.append_assoc]
    rw [cut, String.append_assoc]

/-! ## The update run -/

theorem hooksInside_acts (hs : List Hook) : (hooksInside hs).acts = hookJobs hs ∧ (hooksInside hs).stops = none := by
  constructor
  · unfold hooksInside hookJobs hookTexts Plan.acts only; simp [List.filter_map, Function.comp_def, Step.acts]
  · rfl

/-- 題名: 既にあるテーブルの増分更新で、dbt のすることは、前のフック、更新、後のフック、権限、記述、途中のテーブルを消すことを、この順に並べたものである

変数:
* `s` — 増分更新のモデルの設定。バッチのものでもよい（`Settings.batch`）
* `w` — 倉庫。テーブルがあり、全件更新を求めていないもの
* `q` — 更新のクエリ -/
theorem incremental_acts {s : Settings} {w : World} (q : String) (hw : w.stands = .table) (hf : refreshes s w = false) (hc : (s.partition.any (·.copies) && s.strategy == .merge) = false)
    (hs : (update s w (optionsClause s.tempOptions) q).stops = none) :
    (incremental s w q).acts = hookJobs s.pre ++ (update s w (optionsClause s.tempOptions) q).acts ++ hookJobs s.post ++ (grants s w "table" true).acts ++ (docs s).acts ++
      (if s.onChange != .ignore then [.drop s.temp] else []) := by
  have hd : (docs s).stops = none := rfl
  have ho : (only []).acts = [] := rfl
  have ho' : (only []).stops = none := rfl
  have hdrop : ∀ b x, (when_ b [.drop x]).acts = if b then [.drop x] else [] := by intro b x; unfold when_ only Plan.acts; cases b <;> rfl
  unfold incremental
  simp only [hw, hf, hc, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, show (Stands.table != .absent) = true from rfl, show (Stands.table != .view) = true from rfl, Bool.not_true]
  simp [Plan.acts_append, Plan.stops_append, (hooksInside_acts _).1, (hooksInside_acts _).2, hs, grants_goes_on, hd, ho, ho', hdrop]

/-- **Every update run of an accepted incremental model.** `node_updated` for the models it leaves out. The code is `batchedQuery`: the compiled code itself, or for `microbatch` the code with the filter of a batch (`batch_code`).

題名: 受け付けた増分更新のモデルの、どの更新の実行でも、Flowtract の書くジョブは、期間の変数の宣言を除くと、dbt の送るものと、途中のテーブルの `OPTIONS` と、分割の複製の代わりの文のほかは同じである

意味: Flowtract の書くジョブ `js` は、`js'` に、期間の変数の宣言を差し込んだものである。`copy_partitions` でなければ、`js'` は dbt の更新のジョブと同じである。`copy_partitions` なら、`js'` は、dbt と同じ途中のテーブルを作るジョブと、複製の代わりの文のジョブである。

述べていないこと: 変数の値を、dbt が書く時刻の文字列に替えても、文の意味が同じこと。外部キー、途中のテーブルの `OPTIONS`、権限、空白だけの `sql_header`（`hh`）。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `first`、`last` — 最初のバッチか、最後のバッチか。バッチに分けないモデルでは、どちらも真
* `w` — 倉庫。テーブルがあり、全件更新を求めていないもの
* `q` — 更新の状態のコンパイル済みコード -/
theorem node_ran {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) (hk : Adapter.Dbt.kindOf e = .incremental)
    (hi : (Adapter.Dbt.otherEntry inc (Adapter.Dbt.idOf e)).bind Adapter.Dbt.headerOf = Adapter.Dbt.headerOf e) (hh : ∀ t, s.header = some t → blankText t = false) :
    ∃ d, Adapter.Dbt.statementOf inc e = .dbt d ∧
      ∀ {t : Destination} {w : World}, t.table = s.this → t.temp = s.temp → t.nullsMatch = some w.nulls → t.columns = (if (s.onChange != .ignore) && !w.made.isEmpty then w.made else w.columns) →
        w.stands = .table → (reconciled s w).stops = none → ∀ {code : String}, Adapter.Dbt.incrementalCode inc (Adapter.Dbt.idOf e) = some code → ∀ q, q = Adapter.Dbt.batchedQuery ctx e code →
          (∃ js js', (Adapter.Dbt.modelNode ctx inc fr e).jobs t .incremental = some (scripts ((hookTexts s.pre).map ([·]) ++ js ++ (hookTexts s.post).map ([·]))) ∧
            Beside (Adapter.Dbt.batchDeclarations e) js js' ∧
            (d.copied = false → js' = (update s.withoutReferences w (Adapter.optionsText (Adapter.contractOptions d.contract q)) q).jobs) ∧
            (d.copied = true → ∃ p, s.partition = some p ∧
              js' = [(staging s.withoutReferences (Adapter.optionsText (Adapter.contractOptions d.contract q)) q).map Part.text, inPlace p.spec t ++ [(cleaning s).text]] ∧
              ∀ o, (update s w o q).acts = .job (staging s o q) :: ((if s.onChange != .ignore then (reconciled s w).acts else []) ++ w.found.map (.copy s.temp s.this) ++ [.job [cleaning s]]))) ∧
          ∀ first last, refreshes (s.batch first last) w = false →
            (incremental (s.batch first last) w q).acts = (if first then hookJobs s.pre else []) ++ (update s w (optionsClause s.tempOptions) q).acts ++ (if last then hookJobs s.post else []) ++
              (grants s w "table" true).acts ++ (docs s).acts ++ (if s.onChange != .ignore then [.drop s.temp] else []) := by
  obtain ⟨d, hd⟩ := statement_some hk h.supported
  refine ⟨d, hd, fun {t w} h1 h2 hn hl hw hs {code} hq q hqq => ?_⟩
  have hp := h.problems
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  obtain ⟨A, hdecl⟩ := statement_read h.read hd hk (by simp_all) (by simp_all) hi hh
  have hc := h.apart hk
  have hends : ∀ o, (update s w o q).stops = none := fun o => update_ends_too (update_ends A hs o q)
  constructor
  · refine ⟨d.jobs t q, (bare d).jobs t q, ?_, ?_, ?_, ?_⟩
    · rw [← h.pre, ← h.post]
      refine jobs_around ?_ ?_ (update_jobs_ne d t q)
      · show (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _ = _
        rw [h.full, hk]
        simp only [show Adapter.supportedNodeKind .incremental = true from rfl, ite_true]
        unfold Adapter.Dbt.runsOf
        simp only [hk, beq_self_eq_true, ite_true]; rfl
      · unfold RawNode.mainJobs
        show (do let i ← (if Adapter.Dbt.nodeKind inc fr e = Dependency.NodeKind.incremental then some (Adapter.Dbt.incrementalOf ctx inc fr e) else none); _) = _
        rw [h.full, hk]
        simp only [ite_true, Option.bind_eq_bind, Option.bind_some, Adapter.Dbt.incrementalOf, hq, Option.map_some, hd, Adapter.UpdateStatement.jobs]
        rw [← hqq]
        have : (d.jobs t q).isEmpty = false := by simpa using update_jobs_ne d t q
        simp [this]
    · rw [← hdecl]
      cases hm : d.method with
      | merge k =>
        -- only a batched model has declarations, and it has no key to merge by
        have hmm : s.strategy = .merge := by have := A.method; rw [show (bare d).method = d.method from rfl, hm] at this; exact this.1
        have hnb : Adapter.Dbt.microbatch e = false := by
          unfold Adapter.Dbt.microbatch
          rcases strategy_any (h.updated hk ▸ (Settings.parts h.read).strategy) with ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · simp [h]
          · simp [h]
          · rw [hmm] at h; cases h
          · rw [hmm] at h; cases h
        have hnil : d.declarations = [] := by rw [hdecl]; unfold Adapter.Dbt.batchDeclarations; rw [hnb]; rfl
        have hbare : bare d = d := by cases d; simp_all [bare]
        rw [hbare, hnil]
        cases hj : d.jobs t q with
        | nil => exact absurd hj (update_jobs_ne d t q)
        | cons x xs => exact ⟨[], x, [], xs, by simp, by simp⟩
      | _ => exact declared_beside d (by intro k; rw [hm]; simp) t q
    · intro hcp
      exact update_written A h1 h2 hn hl hs hcp q
    · intro hcp
      have hm : s.strategy ≠ .merge := by
        intro hm
        have := A.copied
        rw [show (bare d).copied = d.copied from rfl, hcp] at this
        change true = (s.partition.map (·.copies)).getD false at this
        cases hpt : s.partition with
        | none => rw [hpt] at this; cases this
        | some p => rw [hpt] at this hc; have : p.copies = true := this.symm; simp [this, hm] at hc
      obtain ⟨p, e1, e2, e3, e4, e5⟩ := update_copied A h1 h2 hcp hm q
      exact ⟨p, e3, e5, fun o => copied_acts (s := s) e1 e2 e3 e4 hs o q⟩
  · intro first last hf
    exact incremental_acts (s := s.batch first last) q hw hf hc (hends _) |>.trans (by cases first <;> cases last <;> rfl)

theorem earlier_hooks {n : RawNode} {pre post : List String} (hr : n.runs.on .incremental = pre.map ([Piece.sql .before ·]) ++ [[.main]] ++ post.map ([Piece.sql .after ·]))
    (hb : ∀ x ∈ pre, blankText x = false) : (n.earlier .incremental).length = pre.length := by
  unfold RawNode.earlier
  rw [hr]
  clear hr
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    have hx : blankText (scriptText (Adapter.textsOfPieces [Piece.sql .before x])) = false := script_not_blank (a := x) (by simp [Adapter.textsOfPieces]) (hb x (by simp))
    have ih := ih fun y hy => hb y (by simp [hy])
    simp only [List.map_cons, List.cons_append, List.takeWhile_cons]
    rw [show (![Piece.sql .before x].contains .main) = true from by simp]
    simp only [ite_true, List.map_cons, List.filter_cons, hx, Bool.not_false, List.length_cons]
    rw [← ih]

/-- **Which jobs `Translate.step_copies_read` speaks about.** It takes the job after the one at the place `asked`; the first of the two makes the intermediate table, the second holds `inPlace`.

題名: `copy_partitions` を使う受け付けたモデルで、途中のテーブルを作るジョブより前に送るジョブは、前のフックだけであり、複製の元は、途中のテーブルである

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `d` — 更新の宣言。`copy_partitions` を使うもの -/
theorem copied_place {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) (hk : Adapter.Dbt.kindOf e = .incremental)
    {d : DbtUpdate} (hd : Adapter.Dbt.statementOf inc e = .dbt d) (hcp : d.copied = true) :
    (Adapter.Dbt.modelNode ctx inc fr e).asked .incremental = some (hookTexts s.pre).length ∧
      (Adapter.Dbt.modelNode ctx inc fr e).copySource = some ((Adapter.Dbt.modelNode ctx inc fr e).name ++ "__dbt_tmp") := by
  have hst : (Adapter.Dbt.modelNode ctx inc fr e).incremental.map (·.statement) = some (.dbt d) := by
    show (if Adapter.Dbt.nodeKind inc fr e = Dependency.NodeKind.incremental then some (Adapter.Dbt.incrementalOf ctx inc fr e) else none).map (·.statement) = _
    rw [h.full, hk]
    simp only [ite_true, Option.map_some, Adapter.Dbt.incrementalOf, hd]
  constructor
  · unfold RawNode.asked
    rw [hst]
    simp only
    rw [earlier_hooks (pre := hookTexts s.pre) (post := hookTexts s.post) ?_ fun x hx => (h.hooks x (by simp [hx])).2]
    rw [← h.pre, ← h.post]
    show (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _ = _
    rw [h.full, hk]
    simp only [show Adapter.supportedNodeKind .incremental = true from rfl, ite_true]
    unfold Adapter.Dbt.runsOf
    simp only [hk, beq_self_eq_true, ite_true]; rfl
  · unfold RawNode.copySource
    rw [hst]
    simp only [hcp, ite_true]; rfl

/-! ## The code of a batch -/

/-- 意味: バッチの本文の部分 1 つ。

* `kept` — どのバッチでも同じ文字列
* `table` — `event_time` の列 `field` が宣言されたテーブル `name` -/
inductive Bit where
  | kept (text : String)
  | table (name field : String)

/-- 意味: コンパイル結果での文字列。条件は無い。 -/
def Bit.plain : Bit → String
  | .kept x => x
  | .table n _ => n

/-- 意味: バッチの本文での文字列。`start` と `stop` は、期間の始まりと終わりの書き方。 -/
def Bit.within (start stop : String) : Bit → String
  | .kept x => x
  | .table n f => windowed n f start stop

/-- **The code of a batch.** Flowtract has its two variables where dbt writes the two moments in quotation marks; everything else is the same.

題名: 受け付けた `microbatch` のモデルでは、Flowtract の読むバッチの本文は、dbt の書く条件の、始まりと終わりの時刻の位置に、変数の名前を置いたものである

述べていないこと: dbt が、同じ部分に条件を付けること（Jinja の値。外で確認する前提）。変数を時刻の文字列に替えても、文の意味が同じこと。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `code` — コンパイル済みコード -/
theorem batch_code {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) (hb : Adapter.Dbt.microbatch e = true)
    {code : String} (hc : e.getStr? "compiled_code" = some code) :
    ∃ bits : List Bit, Adapter.trimSpace (String.join (bits.map (·.plain))).toList = Adapter.trimSpace code.toList ∧
      Adapter.Dbt.batchedQuery ctx e code = String.join (bits.map (·.within Adapter.batchStart Adapter.batchEnd)) ∧ Unopened (Adapter.Dbt.batchedQuery ctx e code) := by
  have hx := Adapter.Dbt.batch_text_derived ctx inc fr e code hb hc h.supported
  obtain ⟨parts, -, h2, h3, h4⟩ := Adapter.batchCode_written hx
  have key : ∀ l : List (Adapter.HookPiece × String × String), (∀ x ∈ l, x.1.batched (Adapter.Dbt.hookNames ctx e) = some x.2) →
      ∃ bits : List Bit, bits.map (·.plain) = l.map (·.2.1) ∧ bits.map (·.within Adapter.batchStart Adapter.batchEnd) = l.map (·.2.2) := by
    intro l hl
    induction l with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons x l ih =>
      obtain ⟨bits, b1, b2⟩ := ih fun y hy => hl y (by simp [hy])
      rcases Adapter.HookPiece.batched_value (a := x.2.1) (b := x.2.2) (hl x (by simp)) with e | ⟨_, f, -, -, -, e⟩
      · exact ⟨.kept x.2.1 :: bits, by simp only [List.map_cons, b1]; rfl, by simp only [List.map_cons, b2, ← e]; rfl⟩
      · exact ⟨.table x.2.1 f :: bits, by simp only [List.map_cons, b1]; rfl, by simp only [List.map_cons, b2, e]; rfl⟩
  obtain ⟨bits, b1, b2⟩ := key parts h2
  refine ⟨bits, by rw [b1]; exact h3, by rw [b2]; exact h4, unopened_whole ?_⟩
  unfold Adapter.batchCode at hx
  obtain ⟨ps, -, hx⟩ := Option.bind_eq_some_iff.1 hx
  split at hx
  · rename_i hw; rw [← Option.some.inj hx]; exact hw.2.2
  · cases hx

theorem batch_free {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} (hu : (Adapter.Dbt.modelNode ctx inc fr e).unsupported = []) : Adapter.Dbt.batchProblems ctx e = [] := by
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at hu
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := hu
  have hn : Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) = true := by
    cases hsk : Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) with
    | true => rfl
    | false => simp [Adapter.Dbt.modelNode, hsk] at hkind
  simp only [Adapter.Dbt.modelNode, hn, ↓reduceIte, List.append_eq_nil_iff] at hdecl
  exact hdecl.1.1.1.2.1.2

theorem batch_sized {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) (hb : Adapter.Dbt.microbatch e = true) :
    Adapter.Dbt.batchSize e ∈ ["hour", "day", "month", "year"] := by
  have hp := batch_free h.supported
  unfold Adapter.Dbt.batchProblems at hp
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff] at hp
  have hp := hp.1.1.1.1.1.1
  split at hp
  · rename_i hc; simpa using hc
  · cases hp

/-- 題名: 受け付けた `microbatch` のモデルには、dbt の実行するフックが無い -/
theorem batch_unhooked {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) (hb : Adapter.Dbt.microbatch e = true) :
    hookTexts s.pre = [] ∧ hookTexts s.post = [] := by
  have hp := batch_free h.supported
  unfold Adapter.Dbt.batchProblems at hp
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff] at hp
  have hno : (Adapter.Dbt.hooksOf "pre-hook" e ++ Adapter.Dbt.hooksOf "post-hook" e).any Adapter.Dbt.hookRuns = false := by
    cases ha : (Adapter.Dbt.hooksOf "pre-hook" e ++ Adapter.Dbt.hooksOf "post-hook" e).any Adapter.Dbt.hookRuns with
    | false => rfl
    | true => have hp := hp.1.1.1.1.2; rw [ha] at hp; cases hp
  rw [List.any_append, Bool.or_eq_false_iff] at hno
  have none : ∀ key, (Adapter.Dbt.hooksOf key e).any Adapter.Dbt.hookRuns = false → Adapter.Dbt.hookSql ctx key e = [] := by
    intro key hk
    unfold Adapter.Dbt.hookSql
    rw [show (Adapter.Dbt.hooksOf key e).filter Adapter.Dbt.hookRuns = [] from List.filter_eq_nil_iff.2 (List.any_eq_false.1 hk)]
    rfl
  exact ⟨h.pre ▸ none _ hno.1, h.post ▸ none _ hno.2⟩

/-! ## The run that makes the table -/

/-- 題名: 前に同じ文字列の並びを置いても、2 つのスクリプトは同じ文からなる -/
theorem same_behind {as : List String} (ha : ∀ a ∈ as, Finished a) {x y : String} (h : SameScript x y) : SameScript (String.join as ++ x) (String.join as ++ y) := by
  induction as with
  | nil => simpa [String.join] using h
  | cons a as ih =>
    have e : ∀ z, String.join (a :: as) ++ z = a ++ (String.join as ++ z) := fun z => by rw [String.join_cons, String.append_assoc]
    have := ih fun b hb => ha b (by simp [hb])
    unfold SameScript at this ⊢
    rw [e, e, script_append (ha a (by simp)), script_append (ha a (by simp)), this]

theorem declarations_plain : ∀ size ∈ ["hour", "day", "month", "year"], ∀ x ∈ Adapter.windowDeclarations size, Unopened (x ++ ";") ∧ blankText (x ++ ";") = false := by
  let ended := fun size => (Adapter.windowDeclarations size).all fun x => !GoogleSql.Lex.isOpen (GoogleSql.Lex.lex (x ++ ";").toList)
  have h1 : ended "hour" = true := by decide +kernel
  have h2 : ended "day" = true := by decide +kernel
  have h3 : ended "month" = true := by decide +kernel
  have h4 : ended "year" = true := by decide +kernel
  intro size hs x hx
  have h : ended size = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  refine ⟨by simpa [Unopened] using List.all_eq_true.1 h x hx, ?_⟩
  unfold blankText
  rw [String.toList_append, List.all_append]
  simp [show ";".toList = [';'] from rfl, show Char.isWhitespace ';' = false from rfl]

/-- **The first batch, where it makes the table.** What Flowtract writes for a full refresh is the same (`batch_refreshed`).

題名: 受け付けた `microbatch` のモデルの、テーブルを作るバッチで、Flowtract が書くただ 1 つのスクリプトは、期間の変数の宣言の後に、dbt の送るものと、`OPTIONS` の書き方のほかは、空白と空の文を除いて同じものを続けたものである

述べていないこと: `node_created` の述べていないこと。変数を時刻の文字列に替えても、文の意味が同じこと。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `last` — ただ 1 つのバッチであること
* `w` — 倉庫。テーブルが無いか、同じ名前のビューがあるか、全件更新を求めるもの
* `code` — コンパイル済みコード -/
theorem batch_made {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) (hb : Adapter.Dbt.microbatch e = true)
    {code : String} (hc : e.getStr? "compiled_code" = some code) {t : Destination} {w : World} (hw : w.stands = .absent ∨ w.stands = .view ∨ refreshes s w = true) (last : Bool) (q : String)
    (hqq : q = Adapter.Dbt.batchedQuery ctx e code) :
    (∃ job sent, (Adapter.Dbt.modelNode ctx inc fr e).jobs t .create = some [job] ∧ madeScripts s.withoutReferences s.header (Adapter.optionsText (writtenOptions e q)) q = [sent] ∧
        SameScript job (String.join (((Adapter.Dbt.batchDeclarations e).map (· ++ ";")).map sentText) ++ sent)) ∧
      (incremental (s.batch true last) w q).acts = making (s.batch true last) w.goneIncremental s.header (optionsClause s.options) q ++ (grants s w "table" (w.stands != .absent)).acts ++ (docs s).acts ∧
      SameOptions (Adapter.Dbt.optionsOf e) s.options := by
  have hk : Adapter.Dbt.kindOf e = .incremental := by
    unfold Adapter.Dbt.microbatch at hb; exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 hb).2
  have hu : Unopened q := by obtain ⟨_, _, _, hu⟩ := batch_code h hb hc; rw [hqq]; exact hu
  obtain ⟨u1, u2⟩ := batch_unhooked h hb
  have P := Settings.parts h.read
  refine ⟨?_, incremental_made (s := s.batch true last) q (h.updated hk) hw (h.apart hk), h.options⟩
  generalize hW : (Adapter.Dbt.modelNode ctx inc fr e).wholeText (Adapter.contractQuery (Adapter.Dbt.contractOf e) q) = W
  have made := h.made hu
  rw [hW] at made
  have hs := made_scripts (s := s.withoutReferences) made.1 made.2 h.header.1 h.hooks
  have e0 : hookTexts s.withoutReferences.pre = [] := u1
  have e1 : hookTexts s.withoutReferences.post = [] := u2
  have hnb : ∀ l : List String, blankText (scriptText (l ++ [W])) = false := fun l => script_not_blank (by simp) made.2.written.2
  unfold madeScripts at hs ⊢
  rw [e0, e1] at hs ⊢
  simp only [List.map_nil, List.nil_append, List.append_nil, scripts, List.map_cons, List.filter_cons, hnb, Bool.not_false, ite_true, List.filter_nil] at hs ⊢
  refine ⟨scriptText ((Adapter.Dbt.batchDeclarations e).map (· ++ ";") ++ (madeBefore s (written? s.header) q ++ [W])), _, ?_, rfl, ?_⟩
  · have hj := jobs_filled (n := Adapter.Dbt.modelNode ctx inc fr e) (t := t) (path := .create) (pre := []) (post := []) (w := W) (job := Adapter.Dbt.creationJob e (written? s.header) (some q)) ?_ ?_
      (batch_pieces (by rcases stores_kind h.stores P.kind with h | h <;> rw [h.1, h.2] <;> rfl) (partition_read P.partition h.stores.not_view).1 (this_read P.this).1 (written? s.header) q W)
    · rw [hj]
      simp only [scripts, List.map_nil, List.nil_append, List.append_nil, List.map_cons, List.filter_cons, ← List.append_assoc, hnb, Bool.not_false, ite_true, List.filter_nil]
    · show (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _ = _
      rw [h.full, hk]
      simp only [show Adapter.supportedNodeKind .incremental = true from rfl, ite_true]
      have hs := h.header.2
      unfold Adapter.Dbt.runsOf
      simp only [hk, beq_self_eq_true, ite_true, hs, hc, h.pre, h.post, u1, u2, Option.map_some, ← hqq]; rfl
    · show (((e.getStr? "compiled_code").map (Adapter.Dbt.batchedQuery ctx e)).map (Adapter.Dbt.sentQuery (Adapter.Dbt.nodeKind inc fr e) e)).map _ = _
      rw [hc, h.full, hk]
      simp only [Option.map_some, ← hqq]
      rw [← hW]; rfl
  · have hsize : Adapter.Dbt.batchDeclarations e = Adapter.windowDeclarations (Adapter.Dbt.batchSize e) := by unfold Adapter.Dbt.batchDeclarations; rw [hb]; rfl
    have hd : ∀ x ∈ (Adapter.Dbt.batchDeclarations e).map (· ++ ";"), Unopened x ∧ blankText x = false := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [hsize] at hy
      exact declarations_plain _ (batch_sized h hb) y hy
    have hsplit : ∀ a b : List String, scriptText (a ++ b) = scriptText a ++ scriptText b := by
      intro a b; unfold scriptText; rw [List.filter_append, List.map_append, String.join_append]
    have hds : scriptText ((Adapter.Dbt.batchDeclarations e).map (· ++ ";")) = String.join (((Adapter.Dbt.batchDeclarations e).map (· ++ ";")).map sentText) := by
      unfold scriptText
      rw [List.filter_eq_self.2 fun x hx => by simp [(hd x hx).2]]
    rw [hsplit, hds]
    refine same_behind (fun x hx => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (sent_same (hd y hy).1).1
    · have := List.cons.inj hs
      exact this.1

/-- **A full refresh.** The compile result with the flag has to have the same code (`Adapter.Dbt.renderingProblems` refuses another).

題名: 受け付けた `microbatch` のモデルの全件更新で、Flowtract が書くジョブは、初回の作成のものと同じである

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `code` — コンパイル済みコード
* `o` — 全件更新のコンパイル結果にある、同じモデルの記録 -/
theorem batch_refreshed {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) (hb : Adapter.Dbt.microbatch e = true)
    {code : String} (hc : e.getStr? "compiled_code" = some code) (hr : Adapter.Dbt.neverRebuilt e = false) {o : Json} (ho : Adapter.Dbt.otherEntry fr (Adapter.Dbt.idOf e) = some o) (t : Destination) :
    (Adapter.Dbt.modelNode ctx inc fr e).jobs t .refresh = (Adapter.Dbt.modelNode ctx inc fr e).jobs t .create := by
  have hk : Adapter.Dbt.kindOf e = .incremental := by
    unfold Adapter.Dbt.microbatch at hb; exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 hb).2
  have hp := batch_free h.supported
  unfold Adapter.Dbt.batchProblems at hp
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff] at hp
  have hhe : Adapter.Dbt.headerOf e = none := by
    have hp := hp.1.1.1.2
    split at hp
    · cases hp
    · rename_i hn; simpa using hn
  have hre : Adapter.Dbt.renderingProblems e o = [] := by
    have hu := h.supported
    simp only [RawNode.unsupported, List.append_eq_nil_iff] at hu
    obtain ⟨⟨-, hdecl⟩, -⟩ := hu
    simp only [Adapter.Dbt.modelNode, h.full, hk, show Adapter.supportedNodeKind .incremental = true from rfl, ↓reduceIte, List.append_eq_nil_iff] at hdecl
    exact List.flatMap_eq_nil_iff.1 hdecl.1.1.1.2.2 o (by simp [ho])
  unfold Adapter.Dbt.renderingProblems at hre
  rw [hb] at hre
  split at hre
  · cases hre
  rename_i hn
  simp only [Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
  obtain ⟨hcode, hho⟩ := hn
  have hcf : Adapter.Dbt.incrementalCode fr (Adapter.Dbt.idOf e) = some code := by
    unfold Adapter.Dbt.otherEntry at ho
    unfold Adapter.Dbt.incrementalCode
    cases fr with
    | none => cases ho
    | some m => simp only [Option.bind_some] at ho ⊢; rw [ho, Option.bind_some, hcode, hc]
  have hruns : (Adapter.Dbt.modelNode ctx inc fr e).runs.on .refresh = (Adapter.Dbt.modelNode ctx inc fr e).runs.on .create := by
    show (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _ = (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _
    rw [h.full, hk]
    simp only [show Adapter.supportedNodeKind .incremental = true from rfl, ite_true]
    unfold Adapter.Dbt.runsOf Adapter.Dbt.sentHeader
    simp only [hk, beq_self_eq_true, ite_true, ho, Option.bind_some, hho, hhe, hcf, hc, reduceCtorEq, ite_false]; rfl
  have hmain : (Adapter.Dbt.modelNode ctx inc fr e).mainJobs t .refresh = (Adapter.Dbt.modelNode ctx inc fr e).mainJobs t .create := by
    unfold RawNode.mainJobs
    show (((if Adapter.Dbt.nodeKind inc fr e = Dependency.NodeKind.incremental then some (Adapter.Dbt.incrementalOf ctx inc fr e) else none).bind (·.refresh)).orElse _).map _ =
      (((e.getStr? "compiled_code").map (Adapter.Dbt.batchedQuery ctx e)).map (Adapter.Dbt.sentQuery (Adapter.Dbt.nodeKind inc fr e) e)).map _
    rw [h.full, hk]
    simp only [ite_true, Option.bind_some, Adapter.Dbt.incrementalOf, hr, Bool.false_eq_true, ite_false, hcf, hc, Option.map_some]; rfl
  unfold RawNode.jobs
  rw [hruns, hmain]

end Flowtract.Whole.Dbt

import Flowtract.GoogleSql.Tree.Script.Staged
import Flowtract.Translate.Losses

/-!
# Flowtract.Translate.Meanwhile — the statements as they were read, while rows expire and others write

`step_statements` speaks of the statements after Flowtract has added what an expiration can take away, and has replaced a table that others write too by copies
(`Script.commands`, `operationCommands`). Here nothing is added: `Meanwhile` says what a node does when its statements are run **as they were read**, in a world where

* rows that may have expired can be missing in every scan by itself, and go from the table of the script before its first statement (if the table is known to be there), and after
  every statement (`Tree.Script.Worn`);
* a statement that changes a table others write too finds it as it is outside at this moment, and what it does to it does not stay for the next one (`Tree.Script.Among`);
* every statement finds the external inputs as they are at its own moment (`Delivered.History`).

`step_meanwhile`: whatever such a run of the whole closure can leave in the target, or that it can fail, the proof goals speak about. Nothing is asked of the statements beyond what the
conversion checked itself.

The moments at which the model lets rows go are those two, no others: not between the parts of one statement (`Command.isBeside`), and the target of a statement that changes rows loses none
while the statement runs. What goes can be any rows whose partition starts early enough (`Tree.Aging`); that some row must be gone at some moment is never used.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Tree (Work Doing NodeWork Staged Block Loss Turn Target)

/-! ## The copies have the expiration of their tables -/

theorem copyName_inj {a b : String} (h : GoogleSql.Tree.copyName a = GoogleSql.Tree.copyName b) : a = b := by
  have := congrArg String.toList h
  simp only [GoogleSql.Tree.copyName, String.toList_append] at this
  exact String.toList_injective (List.append_cancel_right this)

theorem fading_named {n : String} {cols e} {f : GoogleSql.Tree.Fading} (h : GoogleSql.Tree.Fading.of n cols e = some f) (m : String) :
    f.table = n ∧ GoogleSql.Tree.Fading.of m cols e = some { f with table := m } := by
  unfold GoogleSql.Tree.Fading.of at h ⊢
  split at h <;> cases h <;> exact ⟨rfl, rfl⟩

/-- 意味: 宣言 1 つの、消えうる行。 -/
def fadingOf (t : Schema.Table) : Option GoogleSql.Tree.Fading :=
  GoogleSql.Tree.Fading.of t.table (t.columns.map fun c => (c.name, ((columnType? c).map GoogleSql.Tree.plainTy).getD (.simple ""))) t.expires

/-- 題名: ほかの要素も書くテーブルの写しは、もとのテーブルと同じ期限を持つ

変数:
* `ws` — ほかの要素も書くテーブル。`h2`: 写しの名前を持つものは無い
* `tables` — 依存先のテーブル。`h`: 写しの名前を持つものは無い
* `w` — `ws` の 1 つ -/
theorem expiringCopies_mirrors {ws : List String} {tables : List Schema.Table} (h : ∀ t ∈ tables, GoogleSql.Tree.noCopy ws t.table = true) (h2 : ∀ w ∈ ws, GoogleSql.Tree.noCopy ws w = true) {w : String} (hw : w ∈ ws) :
    GoogleSql.Tree.Mirrors [expiringCopies ws tables] w := by
  have away : ∀ t ∈ tables, ∀ v ∈ ws, t.table ≠ GoogleSql.Tree.copyName v := fun t ht v hv => by simpa using List.all_eq_true.1 (h t ht) v hv
  have named : ∀ {t : Schema.Table} {f}, fadingOf t = some f → f.table = t.table := fun h => (fading_named h "").1
  have e1 : expiringCopies ws tables = tables.filterMap fadingOf ++ (tables.filter fun t => ws.contains t.table).filterMap fun t => fadingOf { t with table := GoogleSql.Tree.copyName t.table } := by
    unfold expiringCopies expiring
    rw [List.filterMap_append, List.filterMap_map]; rfl
  simp only [GoogleSql.Tree.Mirrors, List.flatten_cons, List.flatten_nil, List.append_nil, e1, List.filter_append, List.map_append]
  have a1 : (tables.filterMap fadingOf).filter (·.table = GoogleSql.Tree.copyName w) = [] := List.filter_eq_nil_iff.2 fun f hf => by
    obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hf
    simpa [named e] using away t ht w hw
  have a2 : ((tables.filter fun t => ws.contains t.table).filterMap fun t => fadingOf { t with table := GoogleSql.Tree.copyName t.table }).filter (·.table = w) = [] := List.filter_eq_nil_iff.2 fun f hf => by
    obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hf
    have h1 : f.table = GoogleSql.Tree.copyName t.table := named e
    have h3 : w ≠ GoogleSql.Tree.copyName t.table := by simpa using List.all_eq_true.1 (h2 w hw) t.table (by simpa using (List.mem_filter.1 ht).2)
    simpa [h1] using h3.symm
  rw [a1, a2, List.nil_append, List.map_nil, List.append_nil]
  clear a1 a2 e1 h h2 away
  induction tables with
  | nil => rfl
  | cons t ts ih =>
    have copy : ∀ {f}, fadingOf t = some f → fadingOf { t with table := GoogleSql.Tree.copyName t.table } = some { f with table := GoogleSql.Tree.copyName t.table } := fun h => (fading_named h _).2
    have none_ : fadingOf t = none → fadingOf { t with table := GoogleSql.Tree.copyName t.table } = none := fun h => by
      cases h1 : fadingOf { t with table := GoogleSql.Tree.copyName t.table } with
      | none => rfl
      | some f => have := (fading_named h1 t.table).2; exact absurd (h.symm.trans this) nofun
    by_cases hc : t.table ∈ ws
    · rw [List.filter_cons_of_pos (by simpa using hc), List.filterMap_cons, List.filterMap_cons]
      cases h1 : fadingOf t with
      | none => simp only [none_ h1]; exact ih
      | some f =>
        simp only [copy h1]
        by_cases h2 : t.table = w
        · rw [List.filter_cons_of_pos (by simp [h2]), List.filter_cons_of_pos (by simp [named h1, h2]), List.map_cons, ih, h2]
        · rw [List.filter_cons_of_neg (by simpa using fun e => h2 (copyName_inj e)), List.filter_cons_of_neg (by simpa [named h1] using h2), ih]
    · rw [List.filter_cons_of_neg (by simpa using hc), List.filterMap_cons]
      cases h1 : fadingOf t with
      | none => exact ih
      | some f =>
        have h2 : f.table ≠ w := fun e => hc (named h1 ▸ e ▸ hw)
        simp only [List.filter_cons_of_neg (p := fun f : GoogleSql.Tree.Fading => decide (f.table = w)) (by simpa using h2)]
        exact ih

/-! ## An operation -/

/-- 意味: 操作の読んだ文の並び `cs` のそれぞれに、書き加えるもの。`operationCommands` の段取り。 -/
def operationFrames (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) (cs : List GoogleSql.Tree.Command) : List GoogleSql.Tree.Frame :=
  GoogleSql.Tree.againAll (declaredExpiry ages) ((GoogleSql.Tree.Script.outside [] cs).filter fun t => !fading.contains t && (declaredExpiry ages t).loses)
    (GoogleSql.Tree.againAll (fun _ => .anyRow) fading.eraseDups (GoogleSql.Tree.framesOf (expiring tables) n.expires n.name none cs))

theorem operationFrames_written (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) (cs : List GoogleSql.Tree.Command) :
    (operationFrames ages n tables fading cs).flatMap GoogleSql.Tree.Frame.written = operationCommands ages n tables fading cs := by
  rw [operationFrames, GoogleSql.Tree.againAll_written, GoogleSql.Tree.againAll_written, GoogleSql.Tree.withLoss_frames]; rfl

theorem operationFrames_read (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) (cs : List GoogleSql.Tree.Command) :
    (operationFrames ages n tables fading cs).map (·.read) = cs := by
  rw [operationFrames, GoogleSql.Tree.againAll_read, GoogleSql.Tree.againAll_read, GoogleSql.Tree.framesOf_read]

/-- **Nothing is left out for an operation.**

題名: 操作の文には、期限のある、どのテーブルのどの走査にも、作るか変えた後のどの文の後にも、消えうる行が消えることが、書き加えてある

1 つ目は、文が分割の期限を設定するテーブル、2 つ目は、文が作るか変えるテーブルに期限つきの宣言が当たるとき、3 つ目は、ほかのとき、ノード自身のテーブル、4 つ目は、読むだけのテーブルについてである。
`Trails` は、`Tree.placed_complete` の前提である。

変数:
* `ages` — 期限のある宣言
* `n` — 操作
* `tables` — 依存先のテーブル
* `fading` — 文が分割の期限を設定するテーブル
* `cs` — 読んだ文 -/
theorem operationFrames_complete (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) (cs : List GoogleSql.Tree.Command) :
    (∀ t ∈ fading, GoogleSql.Tree.Trails .anyRow t none (operationFrames ages n tables fading cs)) ∧
    (∀ t ∈ GoogleSql.Tree.Script.outside [] cs, t ∉ fading → (declaredExpiry ages t).loses = true →
      GoogleSql.Tree.Trails (declaredExpiry ages t) t none (operationFrames ages n tables fading cs)) ∧
    (n.name ∉ fading → (declaredExpiry ages n.name).loses = false → GoogleSql.Tree.Trails n.expires n.name none (operationFrames ages n tables fading cs)) ∧
    ∀ g ∈ expiring tables, ∀ f ∈ operationFrames ages n tables fading cs, g ∈ f.within.flatten := by
  refine ⟨fun t ht => ?_, fun t ht h1 h2 => ?_, fun h1 h2 => ?_, fun g hg f hf => ?_⟩
  · refine GoogleSql.Tree.againAll_keeps (fun h => ?_) (GoogleSql.Tree.againAll_trails (e := fun _ => .anyRow) (List.mem_eraseDups.2 ht))
    have := (List.mem_filter.1 h).2
    simp [ht] at this
  · exact GoogleSql.Tree.againAll_trails (e := declaredExpiry ages) (List.mem_filter.2 ⟨ht, by simp [h1, h2]⟩)
  · refine GoogleSql.Tree.againAll_keeps (fun h => ?_) (GoogleSql.Tree.againAll_keeps (fun h => h1 (List.mem_eraseDups.1 h)) (GoogleSql.Tree.framesOf_follows cs (GoogleSql.Tree.calls_none _)))
    have := (List.mem_filter.1 h).2
    simp [h2] at this
  · obtain ⟨g', h1, rfl⟩ := GoogleSql.Tree.againAll_within (p := (· = g)) _ (GoogleSql.Tree.againAll_within (p := (· = g)) _ fun f hf => by
      obtain ⟨⟨now, -, h⟩, -⟩ := GoogleSql.Tree.framesOf_mem (GoogleSql.Tree.calls_none _) hf
      exact ⟨g, by rw [h]; simp [hg], rfl⟩) f hf
    exact h1

/-! ## What a node does -/

/-- **What a node does when its statements are run as they were read.** Nothing Flowtract added is in it.

意味: 場合 `b` に、ノード `n` が送る文を直した並びが `w` のとき（`Sends`）、`q` が、書き加える前の、読んだとおりの文の、消えうる行がいつ消えてもよく、ほかの者も書くテーブルがいつ変わってもよい実行であること。`D` は解析木の宣言、
`W` は、文の名前ごとの、行う時点である。
* `query`、`cached` — 問い合わせは、渡された木のとおり。
* `script` — スクリプト。読んだ文 `w.all s cs` を、`GoogleSql.Tree.Script.Among` のとおりに行う。
* `operation` — 操作。読んだ文と、宣言されたキーの確認を、`GoogleSql.Tree.Script.Worn` のとおりに行う。 -/
inductive Meanwhile (desk : String → Desk) (ages tables : List Schema.Table) (moved : List String) (n : RawNode) (source : GoogleSql.Tree.Stage) (b : GoogleSql.Core.Branch)
    (D : GoogleSql.Tree.Decls) (W : String → GoogleSql.Core.World) : Work → Doing → Prop
  | query {v s} : source = .single v s → Meanwhile desk ages tables moved n source b D W (.query [⟨n.name, v, s, none⟩]) (.query [⟨n.name, v, s, none⟩])
  | cached {s} : source = .cached s → Meanwhile desk ages tables moved n source b D W
      (.query [⟨GoogleSql.Core.refreshOf n.name, false, s.saved, none⟩, ⟨n.name, true, s, none⟩]) (.query [⟨GoogleSql.Core.refreshOf n.name, false, s.saved, none⟩, ⟨n.name, true, s, none⟩])
  | script {w cs ms s} : Chosen desk tables moved n b w → Jobs (desk w.path) 0 w.before w.texts cs s → ms.length = (w.commands (desk w.path) s cs).length →
      GoogleSql.Tree.Script.together (w.commands (desk w.path) s cs) ms = true → w.copiesApart (desk w.path) (w.all s cs) = true →
      Meanwhile desk ages tables moved n source b D W (.script w.start [(w.before.target, w.final)] (w.commands (desk w.path) s cs) ms)
        (.script w.start [(w.before.target, w.final)] fun S r => ∃ before ts tail st1,
          Staged D W w.shared (expiringCopies w.shared (desk w.path).tables) w.expires w.before.target w.there (w.all s cs) ms before ts tail ∧
          GoogleSql.Tree.Losses D S [] before st1 ∧ GoogleSql.Tree.Script.Among D (w.start.has.lookup ·) S w.shared tail st1 ts r)
  | operation {texts cs s ws ns ms t} : n.kind = .operation → n.incremental = none → jobsOf n [] .create = .ok texts →
      Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs s →
      GoogleSql.Tree.Script.tables (ws.map fun w => (w, GoogleSql.Core.after w)) (startOf n moved tables).names n.name (operationCommands ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws))) = .ok (ns, ms, t) →
      source = .script ns (t.kept (operationOuts n ws)) →
      Meanwhile desk ages tables moved n source b D W (.script (startOf n moved tables).names (t.kept (operationOuts n ws)) (operationCommands ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws))) ms)
        (.script (startOf n moved tables).names (t.kept (operationOuts n ws)) fun S r => ∃ bs : List Block,
          bs.map Block.frame = operationFrames ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws)) ∧
          (∀ S, bs.flatMap (·.written D S) = GoogleSql.Tree.withMoment S (fun m => GoogleSql.Tree.meaning D (W m) m) ms (operationCommands ages n tables s.fading (cs ++ s.lastChecks (n.lateOn ws)))) ∧
          GoogleSql.Tree.Script.Worn D ((startOf n moved tables).names.has.lookup ·) S [] bs r)

section
variable {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {source : GoogleSql.Tree.Stage} {b : GoogleSql.Core.Branch}
  {D : GoogleSql.Tree.Decls} {W : String → GoogleSql.Core.World}

/-- Whatever a node sends, it has a run as it was read. -/
theorem Sends.meanwhile {w : Work} (h : Sends desk ages tables moved n source b w) : ∃ q, Meanwhile desk ages tables moved n source b D W w q := by
  cases h with
  | query h => exact ⟨_, .query h⟩
  | cached h => exact ⟨_, .cached h⟩
  | script a b c d e => exact ⟨_, .script a b c d e⟩
  | operation a b c d e f => exact ⟨_, .operation a b c d e f⟩

/-- The target of a script, and the table that is there before its first statement, are the table of the node. -/
theorem Chosen.calls {w : Script} (h : Chosen desk tables moved n b w) : GoogleSql.Tree.Calls w.before.target w.there := by
  cases h <;> intro t e <;> cases e <;> rfl

/-- 意味: `Script.copiesApart` が確かめること。 -/
theorem copiesApart_iff {w : Script} {t : Desk} {cs : List GoogleSql.Tree.Command} : w.copiesApart t cs = true ↔
    ((∀ n ∈ w.before.target :: t.tables.map (·.table), n ≠ GoogleSql.Core.workName ∧ GoogleSql.Tree.noCopy w.shared n = true) ∧ w.before.target ∉ w.shared) ∧
      (GoogleSql.Tree.noCopy w.shared GoogleSql.Core.workName = true ∧ GoogleSql.Core.workName ∉ w.shared) ∧ (∀ v ∈ w.shared, GoogleSql.Tree.noCopy w.shared v = true) ∧
      ∀ c ∈ cs, c.leavesCopies w.shared = true := by
  simp only [Script.copiesApart, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, and_assoc]

/-- **The statements that were read can always be run so.**

題名: 変換が渡したスクリプトの、読んだ文のどれもが、書いた並びのどの時点についても、消えうる行が消え、ほかの者がテーブルを変える実行の段取りを持つ

だから、`Meanwhile.script` の実行が、段取りの無いために 1 つも無いことは無い。

変数:
* `w` — スクリプト
* `cs` — 読んだ文。`s`: 最後の文の後に見えるもの
* `ms` — 書いた文のそれぞれの名前 -/
theorem Chosen.staged {w : Script} (h : Chosen desk tables moved n b w) {cs : List GoogleSql.Tree.Command} {s : GoogleSql.Tree.Scope} {ms : List String}
    (hl : ms.length = (w.commands (desk w.path) s cs).length) (ha : w.copiesApart (desk w.path) (w.all s cs) = true) :
    ∃ before ts tail, Staged D W w.shared (expiringCopies w.shared (desk w.path).tables) w.expires w.before.target w.there (w.all s cs) ms before ts tail := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := copiesApart_iff.1 ha
  refine GoogleSql.Tree.staged_exists hl h.calls (fun v hv => expiringCopies_mirrors (fun t ht => (h1 _ (.tail _ (List.mem_map_of_mem ht))).2) h5 hv) (fun f hf => ?_) (h1 _ (.head _)).1 h2
    (h1 _ (.head _)).2 fun c hc => GoogleSql.Tree.Command.plain_of (h6 c hc)
  obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hf
  rw [(fading_named e "").1]
  rcases List.mem_append.1 ht with ht | ht
  · exact (h1 _ (.tail _ (List.mem_map_of_mem ht))).1
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := List.all_eq_true.1 h3 u.table (by simpa using (List.mem_filter.1 hu).2)
    exact fun e => by simp only [bne_iff_ne] at this; exact this e.symm

/-- The same for an operation. -/
theorem operation_staged {fading : List String} {cs : List GoogleSql.Tree.Command} {ms : List String} (hl : ms.length = (operationCommands ages n tables fading cs).length) :
    ∃ bs : List Block, bs.map Block.frame = operationFrames ages n tables fading cs ∧
      ∀ S, bs.flatMap (·.written D S) = GoogleSql.Tree.withMoment S (fun m => GoogleSql.Tree.meaning D (W m) m) ms (operationCommands ages n tables fading cs) := by
  rw [← operationFrames_written] at hl
  obtain ⟨bs, h1, h2⟩ := GoogleSql.Tree.Frame.timed (D := D) (W := W) hl
  exact ⟨bs, h1, fun S => by rw [h2 S, operationFrames_written]⟩

/-- **What a node does as it was read, the list that Flowtract writes permits.**

題名: 読んだとおりの文の、行が消え、ほかの者がテーブルを変えるどの実行も、書き加えた並びの実行である

変数:
* `D` — 解析木の宣言。`hD`: 比較や時刻の計算の名前で、外部の処理を宣言していない
* `W` — 文の名前ごとの、行う時点
* `w` — 書き加えた並び
* `q` — 読んだとおりの文の実行 -/
theorem Meanwhile.within (hD : GoogleSql.Tree.Aging.Free D) {w : Work} {q : Doing} (h : Meanwhile desk ages tables moved n source b D W w q) :
    q.Within (fun m => GoogleSql.Tree.meaning D (W m) m) w := by
  cases h with
  | query | cached => exact rfl
  | script h1 h2 h3 h4 h5 =>
    obtain ⟨⟨a1, -⟩, ⟨a2, a3⟩, -⟩ := copiesApart_iff.1 h5
    refine ⟨rfl, rfl, fun S r ⟨before, ts, tail, st1, b1, b2, b3⟩ => ?_⟩
    obtain ⟨st, c1, c2⟩ := b1.ev hD a2 (fun v hv e => a3 (e ▸ hv)) b2 b3
    exact ⟨st, c1, fun o ho => by cases List.mem_singleton.1 ho; exact c2 _ (a1 _ (.head _)).2⟩
  | operation =>
    refine ⟨rfl, rfl, fun S r ⟨bs, b1, b2, b3⟩ => ⟨r.1, b2 S ▸ GoogleSql.Tree.Script.worn_ev hD (before := []) .nil b3, fun _ _ => rfl⟩⟩
end

end Flowtract.Translate

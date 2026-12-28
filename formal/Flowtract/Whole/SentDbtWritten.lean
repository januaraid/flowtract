import Flowtract.Whole.SentDbt
import Flowtract.Whole.Texts
import Flowtract.Adapter.Sent

/-!
# Flowtract.Whole.SentDbtWritten — what Flowtract writes for a dbt model is what dbt sends

The texts by which Flowtract updates the table of a dbt model (`Adapter.DbtUpdate.jobs`, `Adapter.SnapshotUpdate.jobs`) against those dbt sends (`Whole.SentDbt`). The jobs are the same, in the same order, with the same statements, letter by letter, for every declaration, but for the differences the theorems name:

* the `OPTIONS` clause: Flowtract leaves it out for the intermediate table, or puts there what it needs to compare the columns of a contract (`update_written`, `SameSnapshot.jobs_written`: dbt's texts with that clause in the place of theirs); for the table itself it is written
  in another way (`creation_written`)
* the columns are written in the order Flowtract was given; dbt writes those of the intermediate table, where it made one (`Destination.columns` is the list dbt uses, by hypothesis)
* whether NULL keys are equal is a flag no artifact records: the theorems speak of both values, and the text with the unknown flag is not dbt's

**Open.** That the settings of dbt and the declaration Flowtract read come from one entry of the manifest (`Agrees` and `SameSnapshot` are hypotheses, and no theorem says that they hold for what `Adapter.Dbt` reads); that the parts of the creating statement are closed texts, which `creation_written` takes as hypotheses;
`copy_partitions`; seeds, views and materialized views, whose texts Flowtract writes as those of a table; hooks; the joining of the statements of a job into one text.
-/

namespace Flowtract.Whole.Dbt

open Adapter (PartitionSpec DbtUpdate DbtMethod DbtKey Destination ContractColumn SnapshotUpdate)

/-- 意味: ジョブの部分の、文字列。 -/
def Part.text : Part → String
  | .raw s => s
  | .statement s => s

/-- 意味: 並びの中のジョブの文字列。dbt だけが答えを読む問い合わせと、API の呼び出しは除く。 -/
def Plan.jobs (p : Plan) : List (List String) := p.steps.filterMap fun
  | .job ps => some (ps.map Part.text)
  | _ => none

theorem Plan.jobs_append (a b : Plan) : (a ++ b).jobs = a.jobs ++ if a.stops.isSome then [] else b.jobs := by
  unfold Plan.jobs
  rw [Plan.steps_append, List.filterMap_append]
  split <;> rfl

/-- 意味: 分割の宣言を、Flowtract の形にしたもの。 -/
def Partition.spec (p : Partition) : PartitionSpec := ⟨p.field, p.dataType, p.granularity, p.range⟩

/-- 意味: dbt が受け付ける型の分割であること。 -/
def Partition.Usual (p : Partition) : Prop := (["date", "timestamp", "datetime"].contains p.dataType = true) ∨ (p.dataType = "int64" ∧ p.range.isSome = true)

/-- 意味: 2 つの、更新する方法が同じであること。 -/
def Method (s : Settings) : DbtMethod → Prop
  | .merge k => s.strategy = .merge ∧ k = (match s.key with | .none => .none | .listed ks => .columns ks | .text t => .expression t)
  | .overwriteDynamic p => s.strategy = .insertOverwrite ∧ s.partitions = [] ∧ ∃ q, s.partition = some q ∧ q.copies = false ∧ p = q.spec
  | .overwriteStatic p ps => s.strategy = .insertOverwrite ∧ ps ≠ [] ∧ s.partitions = ps ∧ ∃ q, s.partition = some q ∧ q.copies = false ∧ p = q.spec

/-- **One declaration, read twice.**

意味: Flowtract の読んだ更新の宣言 `d` と、dbt の持つ設定 `s` が、同じことを述べていること。`declarations` は、Flowtract が期間のために足すもので、ここでは無い。 -/
structure Agrees (d : DbtUpdate) (s : Settings) : Prop where
  method : Method s d.method
  predicates : d.predicates = s.predicates
  partition : d.partition = s.partition.map Partition.spec
  usual : ∀ p ∈ s.partition, p.Usual
  filter : d.requireFilter = s.requireFilter
  updateColumns : d.updateColumns = s.updateColumns
  excludeColumns : d.excludeColumns = s.excludeColumns
  compared : d.compared = (s.onChange != .ignore)
  header : d.header = s.header
  contract : match s.contract with
    | none => d.contract = []
    | some c => d.contract ≠ [] ∧ c.selected = d.contract.map (·.name) ∧ c.declared = (d.contract.map fun x => x.name ++ " " ++ x.dataType ++ if x.notNull then " not null" else "") ++ d.keys
  cluster : d.clusterBy = s.cluster
  declarations : d.declarations = []
  copied : d.copied = false

theorem Partition.spec_truncated (p : Partition) : p.spec.truncated = p.truncated := rfl

theorem Partition.spec_wrapped (p : Partition) (a : String) : p.spec.wrapped a = p.value a := by
  have hr : p.spec.rendered a = p.render a := rfl
  unfold PartitionSpec.wrapped Partition.value
  simp only [hr, Partition.spec_truncated]
  have ht : p.truncated = false → p.dataType ≠ "int64" → p.dataType = "date" := by
    intro h hn
    simp [Partition.truncated, hn] at h
    exact h.1
  have e1 : p.spec.dataType = p.dataType := rfl
  have e2 : p.spec.range = p.range := rfl
  rw [e1, e2]
  by_cases h : p.dataType = "int64"
  · cases hq : p.range <;> simp [h, Partition.value.timed]
  · have hb : (p.dataType == "int64") = false := beq_false_of_ne h
    rw [hb]
    cases hq : p.range <;> cases hc : p.truncated <;> simp [hc, Partition.value.timed]
    all_goals simp [ht hc h]

theorem Partition.spec_clause {p : Partition} (h : p.Usual) : p.spec.clause = p.clause := by
  unfold PartitionSpec.clause Partition.clause
  have hr : p.spec.rendered "" = p.render "" := rfl
  rcases h with h | ⟨h, h'⟩
  · have hn : (p.dataType == "int64") = false := by
      cases e : p.dataType == "int64" with
      | false => rfl
      | true => rw [beq_iff_eq.1 e] at h; revert h; decide
    simp only [h, ite_true, hr]
    have hn' : (p.spec.dataType == "int64") = false := hn
    rw [hn']
  · obtain ⟨r, hr'⟩ := Option.isSome_iff_exists.1 h'
    simp [h, hr', Partition.spec]

/-- 題名: 列の名前を小文字にする仕方は、同じである

変数:
* `c` — 名前 -/
theorem loweredName_small (c : String) : Adapter.loweredName c = small c := by
  unfold Adapter.loweredName small
  generalize c.toList = l
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, ih, List.map_cons]; split <;> rfl

theorem updated_written {d : DbtUpdate} {s : Settings} (h : Agrees d s) (cs : List String) : d.updated cs = updated s cs := by
  unfold DbtUpdate.updated updated
  have e : Adapter.loweredName = small := funext loweredName_small
  rw [h.updateColumns, h.excludeColumns, e]
  rfl

theorem maxPartition_written {d : DbtUpdate} {s : Settings} (h : Agrees d s) (q : String) :
    (Adapter.maxPartition d.partition s.this q).toList = (maxPartition s q).map Part.text := by
  unfold Adapter.maxPartition maxPartition
  rw [h.partition]
  split
  · rfl
  · cases s.partition <;> rfl

theorem headed_text (s : Settings) : (headed s).map Part.text = s.header.toList := by
  unfold headed; cases s.header <;> rfl

/-- 題名: 途中のテーブルを作るジョブの文は、`OPTIONS` の句のほかは、dbt の送るものと 1 文字も違わない

変数:
* `d` — Flowtract の読んだ更新の宣言
* `s` — 同じことを述べる dbt の設定
* `t` — 対象と途中のテーブルの名前
* `q` — クエリ -/
theorem staging_written {d : DbtUpdate} {s : Settings} (h : Agrees d s) {t : Destination} (h1 : t.table = s.this) (h2 : t.temp = s.temp) (q : String) :
    d.createTemp t q = (staging s (Adapter.optionsText (Adapter.contractOptions d.contract q)) q).map Part.text := by
  have hp : ((d.partition.map fun p => "\n" ++ p.clause).getD "") = ((s.partition.map fun p => "\n" ++ p.clause).getD "") := by
    rw [h.partition]
    cases e : s.partition with
    | none => rfl
    | some p => simp [Partition.spec_clause (h.usual p (by simp [e]))]
  have hc : Adapter.contractColumns d.contract d.keys = ((s.contract.map fun c => " (" ++ ", ".intercalate c.declared ++ ")").getD "") ∧ Adapter.contractQuery d.contract q = wrapped s.contract q := by
    have := h.contract
    cases e : s.contract with
    | none => rw [e] at this; simp only at this; rw [this]; exact ⟨rfl, rfl⟩
    | some c =>
      rw [e] at this
      obtain ⟨a, b, c'⟩ := this
      have hf : d.contract.isEmpty = false := by cases hd : d.contract <;> simp_all
      constructor
      · simp only [Adapter.contractColumns, hf, Option.map_some, Option.getD_some, c']; rfl
      · simp only [Adapter.contractQuery, hf, wrapped, b, Adapter.contractBefore, Adapter.contractAfter]; rfl
  unfold DbtUpdate.createTemp DbtUpdate.temporary DbtUpdate.temporaryWith staging creation
  rw [h1, h2, maxPartition_written h, h.declarations, h.header, hp, hc.1, hc.2, h.cluster]
  simp [headed_text, Part.text]

/-- 題名: 更新の条件は、dbt の書くものと同じである

変数:
* `d` — Flowtract の読んだ更新の宣言
* `s` — 同じことを述べる dbt の設定
* `b` — NULL どうしを等しいとみなすか -/
theorem matching_written {d : DbtUpdate} {s : Settings} (h : Agrees d s) (b : Bool) :
    d.matching (match s.key with | .none => .none | .listed ks => .columns ks | .text t => .expression t) (some b) = s.predicates ++ filtered s ++ s.key.conditions b := by
  unfold DbtUpdate.matching filtered
  rw [h.predicates, h.filter, h.partition]
  congr 1
  · congr 1
    cases s.requireFilter <;> cases s.partition <;> rfl
  · cases s.key with
    | none => rfl
    | listed ks => rfl
    | text k => cases b <;> simp [Key.conditions, String.append_assoc]

/-- **What Flowtract writes to update the table of a dbt model is what dbt sends**, for each value of the flag about NULL keys.

題名: 増分更新のモデルの更新で、Flowtract の書くジョブと文は、途中のテーブルの `OPTIONS` の句のほかは、dbt の送るものと、数も、順も、1 文字も違わない

意味: `Agrees` のとき、`copy_partitions` でなく、列の違いで止まらなければ、`DbtUpdate.jobs` は、`Whole.Dbt.update` のジョブの並びに等しい。

変数:
* `d` — Flowtract の読んだ更新の宣言
* `s` — 同じことを述べる dbt の設定
* `t` — 対象と途中のテーブルの名前と、列
* `w` — 倉庫。例: 列が `id`、`d` のテーブルがある
* `q` — クエリ -/
theorem update_written {d : DbtUpdate} {s : Settings} (h : Agrees d s) {t : Destination} {w : World} (h1 : t.table = s.this) (h2 : t.temp = s.temp) (hn : t.nullsMatch = some w.nulls)
    (hc : t.columns = if (s.onChange != .ignore) && !w.made.isEmpty then w.made else w.columns) (hs : (reconciled s w).stops = none) (q : String) :
    d.jobs t q = (update s w (Adapter.optionsText (Adapter.contractOptions d.contract q)) q).jobs := by
  have hst := staging_written h h1 h2 q
  have hr : (reconciled s w).steps.filterMap (fun | Step.job ps => some (ps.map Part.text) | _ => none) = [] := by
    unfold reconciled; split
    · rfl
    · split <;> rfl
  have hcmp : ∀ q, (compared s q).filterMap (fun | Step.job ps => some (ps.map Part.text) | _ => none) = [] := by
    intro q; unfold compared; cases s.contract <;> rfl
  have hcols : Adapter.columnList t.columns = listed t.columns := rfl
  have ht := h.method
  have hcm := h.compared
  have hh := headed_text s
  unfold DbtUpdate.jobs update updating
  rw [hst, hcols, h.declarations, h.header, h.copied, hcm, h1, h2, hn, hc]
  dsimp only
  generalize (if (s.onChange != .ignore) && !w.made.isEmpty then w.made else w.columns) = D
  cases hm : d.method with
  | merge k =>
    rw [hm] at ht
    obtain ⟨hs1, rfl⟩ := ht
    simp only [hs1, matching_written h, updated_written h]
    cases hC : (s.onChange != .ignore) <;> cases hk : s.key <;>
      simp [Plan.jobs, Plan.steps_append, Plan.stops_append, only, hs, hr, hcmp, hh, Part.text, merging, inserting, hk, List.filterMap_append]
  | overwriteDynamic p =>
    rw [hm] at ht
    obtain ⟨hs1, hs2, pp, hs3, hs4, rfl⟩ := ht
    simp only [hs1, hs2, hs3, hs4, Partition.spec_wrapped]
    cases hC : (s.onChange != .ignore) <;>
      simp [Plan.jobs, Plan.steps_append, Plan.stops_append, only, hs, hr, hcmp, Part.text, overwriting, inserting, cleaning, Partition.spec, List.filterMap_append]
  | overwriteStatic p ps =>
    rw [hm] at ht
    obtain ⟨hs1, hs2, hs5, pp, hs3, hs4, rfl⟩ := ht
    have he : ps.isEmpty = false := by cases ps <;> simp_all
    simp only [hs1, hs3, hs4, hs5, he, Partition.spec_wrapped]
    cases hC : (s.onChange != .ignore) <;>
      simp [Plan.jobs, Plan.steps_append, Plan.stops_append, only, hs, hr, hcmp, hh, Part.text, overwriting, inserting, cleaning, List.filterMap_append]

/-! ## The statement that creates the table -/

open GoogleSql.Lex (Piece lex isSealed isBlank)

/-- 意味: 空白だけからなる、空でない文字の並び。 -/
def Blank (g : List Char) : Prop := g ≠ [] ∧ ∀ c ∈ g, isBlank c = true

theorem lex_blank {b : List Char} : ∀ {g : List Char}, (∀ c ∈ g, isBlank c = true) → lex (g ++ b) = g.map (fun c => ⟨.blank, [c]⟩) ++ lex b
  | [], _ => rfl
  | c :: g, h => by
    have hf : GoogleSql.Lex.first (c :: (g ++ b)) = (.blank, 1) := by simp [GoogleSql.Lex.first, h c (by simp)]
    rw [List.cons_append, GoogleSql.Lex.lex_cons, hf, List.map_cons, List.cons_append]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [lex_blank fun x hx => h x (by simp [hx])]

theorem endsBefore_blank (p : Piece) {c : Char} (h : isBlank c = true) : p.endsBefore c = true := by
  have hc : c ∈ GoogleSql.Lex.blanks := by simpa [isBlank] using h
  have h1 : (!GoogleSql.Lex.isNameChar c && c != '\'' && c != '"') = true ∧ c ≠ '-' ∧ c ≠ '*' := by
    have hall : ∀ c ∈ GoogleSql.Lex.blanks, (!GoogleSql.Lex.isNameChar c && c != '\'' && c != '"') = true ∧ c ≠ '-' ∧ c ≠ '*' := by decide
    exact hall c hc
  unfold Piece.endsBefore
  split
  · exact h1.1
  · exact h1.1
  · simp [h1.2.1, h1.2.2]
  · rfl

theorem lex_apart {a g b : List Char} (ha : isSealed (lex a) = true) (hg : Blank g) : lex (a ++ (g ++ b)) = lex a ++ (g.map (fun c => ⟨.blank, [c]⟩) ++ lex b) := by
  rw [GoogleSql.Lex.lex_append a.length (Nat.le_refl _) ha, lex_blank hg.2]
  intro p d _ hd
  obtain ⟨hne, hall⟩ := hg
  cases g with
  | nil => exact absurd rfl hne
  | cons c g => simp at hd; subst hd; exact endsBefore_blank p (hall _ (by simp))

theorem sealed_apart {a g b : List Char} (ha : isSealed (lex a) = true) (hg : Blank g) (hb : isSealed (lex b) = true) : isSealed (lex (a ++ (g ++ b))) = true := by
  rw [lex_apart ha hg]
  unfold isSealed at *
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at *
  constructor
  · unfold GoogleSql.Lex.isOpen at *
    simp [List.any_append, ha.1, hb.1]
  · cases hl : (lex b).getLast? with
    | some p => rw [hl] at hb; simp [List.getLast?_append, hl, hb.2]
    | none =>
      obtain ⟨hne, _⟩ := hg
      have : lex b = [] := by simpa using hl
      cases hg' : g.getLast? with
      | none => simp at hg'; exact absurd hg' hne
      | some c => simp [this, List.getLast?_append, hg']

theorem apart_gaps {gs hs qs : List Piece} (hg : gs ≠ [] ∧ ∀ p ∈ gs, p.isGap = true) (hh : hs ≠ [] ∧ ∀ p ∈ hs, p.isGap = true) :
    ∀ (ps : List Piece) (last : Option Piece) (gap : Bool), apart last gap (ps ++ (gs ++ qs)) = apart last gap (ps ++ (hs ++ qs)) := by
  have all : ∀ (gs : List Piece) (last : Option Piece) (gap : Bool), (gs ≠ [] ∧ ∀ p ∈ gs, p.isGap = true) → apart last gap (gs ++ qs) = apart last true qs := by
    intro gs
    induction gs with
    | nil => intro _ _ h; exact absurd rfl h.1
    | cons p gs ih =>
      intro last gap h
      simp only [List.cons_append, apart, h.2 p (by simp), ite_true]
      cases gs with
      | nil => rfl
      | cons q gs => exact ih last true ⟨by simp, fun x hx => h.2 x (by simp [hx])⟩
  intro ps
  induction ps with
  | nil => intro last gap; simp only [List.nil_append]; rw [all gs last gap hg, all hs last gap hh]
  | cons p ps ih => intro last gap; simp only [List.cons_append, apart, ih]

/-- **White space between two texts.**

題名: 引用符と注釈が閉じた文字列の後の空白を、ほかの空白に替えても、空白を除いて同じ文字列である

変数:
* `a` — 前の文字列
* `g`、`h` — 空白
* `b` — 後の文字列 -/
theorem core_blank {a g h b : String} (ha : isSealed (lex a.toList) = true) (hg : Blank g.toList) (hh : Blank h.toList) : core (a ++ (g ++ b)) = core (a ++ (h ++ b)) := by
  unfold core
  simp only [String.toList_append]
  rw [lex_apart ha hg, lex_apart ha hh]
  exact apart_gaps ⟨by simp [hg.1], by simp [Piece.isGap]⟩ ⟨by simp [hh.1], by simp [Piece.isGap]⟩ _ _ _

theorem apart_closed {p : Piece} (hp : closed p = true) : ∀ (qs : List Piece) (a b : Bool), apart (some p) a qs = apart (some p) b qs
  | [], _, _ => rfl
  | q :: qs, a, b => by
    have ht : tight p q = false := by simp [tight, hp]
    simp only [apart]
    split
    · rfl
    · simp [ht]

/-- 意味: 文字列が、引用符と注釈の閉じたもので、開く括弧で終わること。 -/
def Opened (a : String) : Prop := isSealed (lex a.toList) = true ∧ (lex a.toList).getLast? = some ⟨.sign, ['(']⟩

theorem core_opened {a g b : String} (ha : Opened a) (hg : Blank g.toList) : core (a ++ b) = core (a ++ (g ++ b)) := by
  unfold core
  simp only [String.toList_append]
  rw [lex_apart ha.1 hg, GoogleSql.Lex.lex_append a.toList.length (Nat.le_refl _) ha.1 (by
    intro p d h _; rw [ha.2] at h; cases h; rfl)]
  obtain ⟨ps, hps⟩ := List.getLast?_eq_some_iff.1 ha.2
  rw [hps]
  have e : ∀ (gs : List Piece) (qs : List Piece) (last : Option Piece) (gap : Bool), (∀ p ∈ gs, p.isGap = true) → apart last gap (gs ++ qs) = apart last (gap || !gs.isEmpty) qs := by
    intro gs qs
    induction gs with
    | nil => intro _ gap _; simp
    | cons p gs ih => intro last gap h; simp only [List.cons_append, apart, h p (by simp), ite_true]; rw [ih last true fun x hx => h x (by simp [hx])]; simp
  have k : ∀ (ps : List Piece) (last : Option Piece) (gap : Bool), apart last gap (ps ++ [⟨.sign, ['(']⟩] ++ lex b.toList) =
      apart last gap (ps ++ [⟨.sign, ['(']⟩] ++ (g.toList.map (fun c => ⟨.blank, [c]⟩) ++ lex b.toList)) := by
    intro ps
    induction ps with
    | nil =>
      intro last gap
      simp only [List.nil_append, List.cons_append, apart]
      have hgap : Piece.isGap ⟨.sign, ['(']⟩ = false := rfl
      simp only [hgap, Bool.false_eq_true, ite_false]
      rw [e (g.toList.map _) _ (some ⟨.sign, ['(']⟩) false (by simp [Piece.isGap]), apart_closed (p := ⟨.sign, ['(']⟩) (by decide) _ (false || _) false]
    | cons p ps ih => intro last gap; simp only [List.cons_append, List.append_assoc, apart] at ih ⊢; simp only [ih]
  exact k ps none false

/-- 意味: 文字列が、引用符と注釈の閉じたものであること。 -/
def Whole (a : String) : Prop := isSealed (lex a.toList) = true

theorem blank_space : Blank " ".toList := by constructor <;> decide
theorem blank_line : Blank "\n".toList := by constructor <;> decide

theorem Whole.next {a g b : String} (ha : Whole a) (hg : Blank g.toList) (hb : Whole b) : Whole (a ++ (g ++ b)) := by
  unfold Whole; simp only [String.toList_append]; exact sealed_apart ha hg hb

/-- 意味: `OPTIONS` の句の、前の空白を除いた文字列。 -/
def optionsBody (o : List (String × String)) : String := "options (" ++ (", ".intercalate (o.map fun x => x.1 ++ " = " ++ x.2) ++ ")")

theorem optionsText_body (o : List (String × String)) : Adapter.optionsText o = if o.isEmpty then "" else " " ++ optionsBody o := by
  unfold Adapter.optionsText optionsBody
  split
  · rfl
  · have e : " options (" = " " ++ "options (" := rfl
    rw [e]; simp only [String.append_assoc]

/-- 題名: 作る文の終わりの、`as` とクエリの間の空白は、比べる文字列を変えない

変数:
* `a` — 前の文字列。例: ``create or replace table `p.d.t` ``
* `q` — クエリ -/
theorem as_written {a : String} (ha : Whole a) (q : String) : SameText (a ++ (" as (" ++ q)) (a ++ ("\nas (\n" ++ q)) := by
  have h1 : Opened (a ++ ("\n" ++ "as (")) := by
    refine ⟨Whole.next ha blank_line (by unfold Whole; decide), ?_⟩
    simp only [String.toList_append]
    rw [lex_apart ha blank_line, List.getLast?_append, List.getLast?_append]
    have : (lex "as (".toList).getLast? = some ⟨.sign, ['(']⟩ := by decide
    rw [this]; rfl
  have e1 : " as (" ++ q = " " ++ ("as (" ++ q) := by rw [← String.append_assoc]; rfl
  have e2 : a ++ ("\nas (\n" ++ q) = a ++ ("\n" ++ "as (") ++ ("\n" ++ q) := by simp only [← String.append_assoc]; simp only [String.append_assoc]; rfl
  unfold SameText
  rw [e1, core_blank ha blank_space blank_line, e2, ← core_opened h1 blank_line]
  congr 1
  simp only [String.append_assoc]

/-- **The statement that creates the table of a model.**

題名: モデルのテーブルを作る文で、Flowtract の書くものは、`OPTIONS` の句の書き方のほかは、空白を除いて、dbt の送るものと同じである

意味: 同じ `OPTIONS` の句を書けば、`RawNode.textWith` の文と `creation` の文は、`SameText` の意味で同じである。dbt は、`OPTIONS(k=v)` と書き、設定が無くても空の括弧を書く。Flowtract は、`options (k = v)` と書き、設定が無ければ書かない。

変数:
* `n` — Flowtract の読んだノード。クエリを括弧で囲むもの
* `s` — 同じことを述べる dbt の設定
* `q` — 契約の列を選ぶ形に包んだ後のクエリ -/
theorem creation_written {n : Adapter.RawNode} {s : Settings} (hr : n.relation = s.this) (hne : (s.this == "") = false) (hw : n.wrapped = true)
    (hk : Adapter.contractColumns n.contract n.keys = ((s.contract.map fun c => " (" ++ ", ".intercalate c.declared ++ ")").getD ""))
    (hc : n.clauses = Adapter.storedAs (s.partition.map (·.clause)) s.cluster)
    (h1 : Whole ("create or replace table " ++ s.this ++ Adapter.contractColumns n.contract n.keys)) (h2 : ∀ p ∈ s.partition, Whole p.clause)
    (h3 : Whole ("cluster by " ++ ", ".intercalate s.cluster)) (h4 : Whole (optionsBody n.options)) (q : String) :
    SameText (n.textWith [] (wrapped s.contract q)) (creation s (Adapter.optionsText n.options) s.this q) := by
  unfold Adapter.RawNode.textWith creation
  rw [hr, hne, hw, hc, ← hk, List.append_nil, optionsText_body]
  generalize Adapter.contractColumns n.contract n.keys = K at h1
  generalize wrapped s.contract q = Q
  generalize hH : "create or replace table " ++ s.this ++ K = H at h1
  have tail : ∀ {a : String}, Whole a → ∀ (g : String), g = "" ∨ g = " " ++ optionsBody n.options →
      SameText (a ++ g ++ " as" ++ (" (" ++ Q ++ "\n)")) (a ++ g ++ "\nas (\n" ++ Q ++ "\n)") := by
    intro a ha g hg
    have hag : Whole (a ++ g) := by
      rcases hg with rfl | rfl
      · simpa using ha
      · exact ha.next blank_space h4
    have := as_written hag (Q ++ "\n)")
    have e1 : a ++ g ++ " as" ++ (" (" ++ Q ++ "\n)") = a ++ g ++ (" as (" ++ (Q ++ "\n)")) := by
      have : " as (" = " as" ++ " (" := rfl
      rw [this]; simp only [String.append_assoc]
    have e2 : a ++ g ++ "\nas (\n" ++ Q ++ "\n)" = a ++ g ++ ("\nas (\n" ++ (Q ++ "\n)")) := by simp only [String.append_assoc]
    rw [e1, e2]; exact this
  have hg : (if n.options.isEmpty = true then "" else " " ++ optionsBody n.options) = "" ∨ (if n.options.isEmpty = true then "" else " " ++ optionsBody n.options) = " " ++ optionsBody n.options := by
    split <;> simp
  generalize (if n.options.isEmpty = true then "" else " " ++ optionsBody n.options) = G at hg
  have swap : ∀ {a b c : String}, Whole a → core (a ++ (" " ++ b) ++ c) = core (a ++ ("\n" ++ b) ++ c) := by
    intro a b c ha
    have := core_blank (b := b ++ c) ha blank_space blank_line
    simpa only [String.append_assoc] using this
  have cl : " cluster by " ++ ", ".intercalate s.cluster = " " ++ ("cluster by " ++ ", ".intercalate s.cluster) := by rw [← String.append_assoc]; rfl
  have cl' : "\ncluster by " ++ ", ".intercalate s.cluster = "\n" ++ ("cluster by " ++ ", ".intercalate s.cluster) := by rw [← String.append_assoc]; rfl
  unfold Adapter.storedAs SameText
  rw [cl, cl']
  generalize hC : "cluster by " ++ ", ".intercalate s.cluster = C at h3
  cases hp : s.partition with
  | none => cases hcl : s.cluster.isEmpty with
    | true => simpa [String.append_assoc, SameText] using tail h1 G hg
    | false =>
      have := (swap (b := C) (c := G ++ " as" ++ (" (" ++ Q ++ "\n)")) h1).trans (by simpa only [String.append_assoc, SameText] using tail (h1.next blank_line h3) G hg)
      simpa [String.append_assoc] using this
  | some p =>
    have hP := h2 p (by simp [hp])
    cases hcl : s.cluster.isEmpty with
    | true =>
      have := (swap (b := p.clause) (c := G ++ " as" ++ (" (" ++ Q ++ "\n)")) h1).trans (by simpa only [String.append_assoc, SameText] using tail (h1.next blank_line hP) G hg)
      simpa [String.append_assoc] using this
    | false =>
      have a1 := swap (b := p.clause) (c := (" " ++ C) ++ (G ++ " as" ++ (" (" ++ Q ++ "\n)"))) h1
      have a2 := swap (b := C) (c := G ++ " as" ++ (" (" ++ Q ++ "\n)")) (h1.next blank_line hP)
      have a3 := tail ((h1.next blank_line hP).next blank_line h3) G hg
      simp only [SameText, String.append_assoc] at a1 a2 a3
      simpa [String.append_assoc] using a1.trans (a2.trans a3)

/-! ## Snapshots -/

/-- 意味: Flowtract の読んだ `snapshot` の宣言 `u` と、dbt の持つ設定 `v` が、同じことを述べていること。 -/
structure SameSnapshot (u : SnapshotUpdate) (v : SnapshotSettings) : Prop where
  key : (u.key = .listed v.keys ∧ v.isList = true ∧ v.keys ≠ []) ∨ (∃ k, u.key = .one k ∧ v.keys = [k] ∧ v.isList = false)
  updatedAt : u.strategy.updated = v.updatedAt
  check : match u.strategy with
    | .timestamp _ => v.check = none
    | .check cs _ => v.check = some cs
  invalidates : v.invalidates = (u.hardDeletes == .invalidate)
  recordsDeletes : v.recordsDeletes = (u.hardDeletes == .newRecord)
  currentEnd : u.validToCurrent = v.currentEnd
  names : u.names = ⟨v.validFrom, v.validTo, v.scdId, v.updatedColumn, v.isDeleted⟩

theorem snapshotEquals_written (b : Bool) (x y : String) : Adapter.snapshotEquals (some b) x y = equals b x y := by cases b <;> rfl

namespace SameSnapshot

variable {u : SnapshotUpdate} {v : SnapshotSettings} (h : SameSnapshot u v)
include h

theorem named : u.key.named = v.fields := by
  unfold SnapshotSettings.fields
  rcases h.key with ⟨h1, h2, _⟩ | ⟨k, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2, h3]; rfl

theorem fieldText : u.key.fields = v.fieldText := by unfold Adapter.SnapshotKey.fields SnapshotSettings.fieldText; rw [h.named]

theorem joined (b : Bool) : u.key.join (some b) = v.joined b := by
  have hn := h.named
  unfold SnapshotSettings.joined
  rw [← hn]
  rcases h.key with ⟨h1, h2, _⟩ | ⟨k, h1, _, h3⟩
  · rw [h1, h2]; simp only [Adapter.SnapshotKey.join, snapshotEquals_written, ite_true]
  · rw [h1, h3]; rfl

theorem first : u.key.first = v.first := by
  unfold SnapshotSettings.first
  rcases h.key with ⟨h1, h2, _⟩ | ⟨k, h1, _, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h3]; rfl

theorem scd : u.scdId = v.scd := by
  unfold SnapshotUpdate.scdId SnapshotSettings.scd
  rw [h.updatedAt]
  rcases h.key with ⟨h1, _, _⟩ | ⟨k, h1, h2, _⟩
  · rw [h1]; rfl
  · rw [h1, h2]; rfl

theorem openEnd : u.openEnd = v.openEnd := by unfold SnapshotUpdate.openEnd SnapshotSettings.openEnd; rw [h.updatedAt, h.currentEnd]

theorem records : u.recordsDeletes = v.recordsDeletes := h.recordsDeletes.symm

/-- 題名: `snapshot` のテーブルを作る文のクエリは、dbt の送るものと 1 文字も違わない

変数:
* `q` — 書かれたクエリ -/
theorem creation_written (q : String) : u.creation q = v.built q := by
  unfold SnapshotUpdate.creation SnapshotSettings.built
  rw [h.scd, h.openEnd, h.updatedAt, h.records, h.names]

/-- 題名: 行が変わったという条件は、比べる列がどれもテーブルにあれば、dbt の書くものと 1 文字も違わない

変数:
* `source` — クエリの列
* `columns` — いまのテーブルの列 -/
theorem changed_written {source columns : List String} (hc : ∀ cs, v.check = some cs → ∀ c ∈ cs.getD source, c ∈ columns) : u.changed source = v.changed source columns := by
  have hk := h.check
  have ha := h.updatedAt
  unfold SnapshotUpdate.changed SnapshotSettings.changed
  rw [h.names]
  cases hs : u.strategy with
  | timestamp t => rw [hs] at hk ha; simp only at hk; rw [hk, ← ha]; rfl
  | check cs t =>
    rw [hs] at hk; simp only at hk; rw [hk]
    have : ((cs.getD source).any fun c => !columns.contains c) = false := by
      rw [List.any_eq_false]; intro c hx; simp [hc cs hk c hx]
    simp only [this]; rfl

/-- 題名: 途中のテーブルのクエリは、クエリの列と比べる列がどれもテーブルにあれば、dbt の送るものと 1 文字も違わない

変数:
* `t` — 対象のテーブル
* `b` — NULL どうしを等しいとみなすか
* `q` — 書かれたクエリ -/
theorem staging_written {t : Destination} {b : Bool} (hn : t.nullsMatch = some b) (hs : ∀ c ∈ u.sourceColumns t.columns, c ∈ t.columns)
    (hc : ∀ cs, v.check = some cs → ∀ c ∈ cs.getD (u.sourceColumns t.columns), c ∈ t.columns) (q : String) :
    u.staging t q = v.staged t.table b (u.sourceColumns t.columns) t.columns q := by
  have hd : (u.hardDeletes != .ignore) = (v.invalidates || v.recordsDeletes) := by rw [h.invalidates, h.recordsDeletes]; cases u.hardDeletes <;> rfl
  have hsrc : (String.join ((u.sourceColumns t.columns).map fun c => "snapshotted_data." ++ Adapter.backquoted c ++ ", ")) =
      String.join ((u.sourceColumns t.columns).map fun c => (if t.columns.contains c then "snapshotted_data." else "source_data.") ++ quoted c ++ ", ") := by
    congr 1
    refine List.map_congr_left fun c hx => ?_
    simp [hs c hx]; rfl
  have hc' := h.changed_written hc
  have hu : Adapter.snapshotClock = clock := rfl
  have hh : Adapter.snapshotHash = hashed := rfl
  unfold SnapshotUpdate.staging SnapshotSettings.staged
  dsimp only
  rw [hsrc, hd, hc', h.records, h.currentEnd, h.updatedAt, hn, hu, hh, h.joined b, h.first, h.fieldText, h.openEnd, h.scd, h.names]
  rcases h.key with ⟨h1, h2, _⟩ | ⟨k, h1, _, h3⟩
  · have hf := h.named
    rw [h1] at hf ⊢
    simp only [h2, hf, ite_true, snapshotEquals_written]
    cases v.currentEnd <;> cases v.recordsDeletes <;> cases v.invalidates <;> simp [String.append_assoc]
  · rw [h1]
    simp only [h3, snapshotEquals_written]
    cases v.currentEnd <;> cases v.recordsDeletes <;> cases v.invalidates <;> simp [String.append_assoc]

/-- 題名: 記録を閉じて加える `MERGE` は、列を同じ順で書けば、dbt の送るものと 1 文字も違わない

変数:
* `t` — 対象のテーブル
* `b` — NULL どうしを等しいとみなすか -/
theorem merge_written {t : Destination} {b : Bool} (hn : t.nullsMatch = some b) : u.merge t = v.merged t.table t.temp b t.columns := by
  unfold SnapshotUpdate.merge SnapshotSettings.merged
  simp only [hn, h.names, h.currentEnd, snapshotEquals_written]
  rfl

/-- 題名: `snapshot` のテーブルを更新する 2 つのジョブは、途中のテーブルの `OPTIONS` の句と、書き込む列の順のほかは、dbt の送るものと 1 文字も違わない

変数:
* `s` — 同じ `snapshot` の dbt の設定
* `t` — 対象と途中のテーブルの名前と、列
* `b` — NULL どうしを等しいとみなすか
* `q` — 書かれたクエリ -/
theorem jobs_written {s : Settings} {t : Destination} {b : Bool} (h2 : t.temp = s.temp) (hp : u.partition = s.partition.map Partition.spec) (hu : ∀ p ∈ s.partition, p.Usual) (hl : u.clusterBy = s.cluster)
    (hn : t.nullsMatch = some b) (hs : ∀ c ∈ u.sourceColumns t.columns, c ∈ t.columns) (hc : ∀ cs, v.check = some cs → ∀ c ∈ cs.getD (u.sourceColumns t.columns), c ∈ t.columns) (q : String) :
    u.jobs t q = [[creation { s with contract := none } "" s.temp (v.staged t.table b (u.sourceColumns t.columns) t.columns q)], [v.merged t.table s.temp b t.columns]] := by
  have hq : ((u.partition.map fun p => "\n" ++ p.clause).getD "") = ((s.partition.map fun p => "\n" ++ p.clause).getD "") := by
    rw [hp]
    cases e : s.partition with
    | none => rfl
    | some p => simp [Partition.spec_clause (hu p (by simp [e]))]
  unfold SnapshotUpdate.jobs creation
  simp only [hn, h.staging_written hn hs hc, h.merge_written hn, hq, hl, h2]
  simp [wrapped]

end SameSnapshot

end Flowtract.Whole.Dbt

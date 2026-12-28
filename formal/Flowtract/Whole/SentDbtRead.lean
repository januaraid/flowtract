import Flowtract.Whole.SentDbtEntry
import Flowtract.Whole.SentDbtWritten
import Flowtract.Adapter.Dbt

/-!
# Flowtract.Whole.SentDbtRead — one entry of the manifest, read twice

`Settings.ofEntry` reads an entry with the rules of dbt, `Adapter.Dbt.statementOf` with those of Flowtract. This module proves that both say the same of an incremental model that the reader accepts.
-/

namespace Flowtract.Whole.Dbt

open Adapter (Json DbtUpdate DeclaredKey UpdateStatement)

theorem bind_ok {α β : Type} {x : Read α} {f : α → Read β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- 意味: 設定を読めたときに、設定のどの項目がどう読まれたか。 -/
structure Parts (e : Json) (render : String → String) (s : Settings) : Prop where
  this : need "an entry without relation_name" ((e.getStr? "relation_name").filter fun s => s.endsWith "`") = .ok s.this
  kind : kindOf e = .ok s.kind
  covered : covered e s.kind = .ok ()
  partition : partitionOf e = .ok (s.partition, s.ingestion)
  strategy : strategyOf e s.kind = .ok s.strategy
  key : keyOf e = .ok s.key
  predicates : predicatesOf e = .ok s.predicates
  updateColumns : listSetting e "merge_update_columns" = .ok s.updateColumns
  excludeColumns : listSetting e "merge_exclude_columns" = .ok s.excludeColumns
  partitions : listSetting e "partitions" = .ok s.partitions
  cluster : oneOrMore e "cluster_by" = .ok s.cluster
  header : textSetting e "sql_header" = .ok s.header
  contract : contractOf e = .ok s.contract
  requireFilter : s.requireFilter = ((setting e "require_partition_filter").bind Json.bool? == some true)
  onChange : s.onChange = onChangeOf e
  pre : s.pre = hooksOf e "pre-hook" render
  post : s.post = hooksOf e "post-hook" render
  fullRefresh : s.fullRefresh = (setting e "full_refresh").bind Json.bool?
  options : optionsOf e (s.kind == .view) false = .ok s.options
  snapshot : (if s.kind == .snapshot then (snapshotOf e).map some else .ok none) = .ok s.snapshot

theorem Settings.parts {e : Json} {render : String → String} {s : Settings} (h : Settings.ofEntry e render = .ok s) : Parts e render s := by
  unfold Settings.ofEntry at h
  obtain ⟨_, h0, h⟩ := bind_ok h
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  obtain ⟨_, h4, h⟩ := bind_ok h
  obtain ⟨_, h5, h⟩ := bind_ok h
  obtain ⟨_, h6, h⟩ := bind_ok h
  obtain ⟨_, h7, h⟩ := bind_ok h
  obtain ⟨_, h8, h⟩ := bind_ok h
  obtain ⟨_, h9, h⟩ := bind_ok h
  obtain ⟨_, h10, h⟩ := bind_ok h
  obtain ⟨_, h11, h⟩ := bind_ok h
  obtain ⟨_, h12, h⟩ := bind_ok h
  obtain ⟨_, ho, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  split at h
  all_goals
    rename_i hk
    obtain ⟨_, h13, h⟩ := bind_ok h
    cases h
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, rfl, rfl, rfl, rfl, rfl, ho, by simpa [hk] using h13⟩

/-! ## The settings one by one -/

/-- 題名: 対象のテーブルの名前は、dbt の規則でも Flowtract の規則でも、同じに読まれ、空でない

変数:
* `e` — マニフェストの記録
* `x` — 名前。例: `` `p`.`d`.`t` `` -/
theorem this_read {e : Json} {x : String} {why : String} (h : need why ((e.getStr? "relation_name").filter fun s => s.endsWith "`") = .ok x) : Adapter.Dbt.relationOf e = x ∧ x ≠ "" := by
  unfold Adapter.Dbt.relationOf
  cases hr : e.getStr? "relation_name" with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    simp only [Option.filter] at h
    split at h
    · rename_i hb
      cases h
      refine ⟨rfl, ?_⟩
      rintro rfl
      revert hb; decide +kernel
    · cases h

theorem setting_config (e : Json) (k : String) : setting e k = ((Adapter.Dbt.configOf e).get? k).filter (!·.isNull) := by
  unfold setting Adapter.Dbt.configOf
  cases e.get? "config" <;> rfl

theorem listSetting_read {e : Json} {k : String} {l : List String} (h : listSetting e k = .ok l) : Adapter.Dbt.listOf k e = l := by
  unfold listSetting at h
  rw [setting_config] at h
  unfold Adapter.Dbt.listOf
  cases hv : (Adapter.Dbt.configOf e).get? k with
  | none => rw [hv] at h; cases h; rfl
  | some v =>
    rw [hv] at h
    cases hn : v.isNull with
    | true =>
      simp [Option.filter, hn] at h
      cases v <;> simp_all [Json.isNull, Json.strs?, Json.items?]
    | false =>
      simp only [Option.filter, hn, Bool.not_false, ite_true] at h
      cases hs : v.strs? with
      | none => rw [hs] at h; cases h
      | some x => rw [hs] at h; cases h; simp [hs]

theorem predicates_read {e : Json} {l : List String} (h : predicatesOf e = .ok l) :
    (if (Adapter.Dbt.listOf "predicates" e).isEmpty then Adapter.Dbt.listOf "incremental_predicates" e else Adapter.Dbt.listOf "predicates" e) = l := by
  unfold predicatesOf at h
  obtain ⟨a, h1, h⟩ := bind_ok h
  rw [listSetting_read h1]
  split at h
  · rename_i ha; simp only [ha, ite_true]; exact listSetting_read h
  · rename_i ha; cases h; simp only [ha]; rfl

theorem cluster_read {e : Json} {l : List String} (h : oneOrMore e "cluster_by" = .ok l) : Adapter.Dbt.clusterOf e = l := by
  unfold oneOrMore at h
  rw [setting_config] at h
  unfold Adapter.Dbt.clusterOf
  cases hv : (Adapter.Dbt.configOf e).get? "cluster_by" with
  | none => rw [hv] at h; have := listSetting_read h; unfold Adapter.Dbt.listOf at this; rw [hv] at this; exact this
  | some v =>
    rw [hv] at h
    cases v with
    | str s => simp [Option.filter, Json.isNull] at h; cases h; rfl
    | _ => all_goals
        have := listSetting_read (e := e) (k := "cluster_by") (l := l) (by simpa [Option.filter, Json.isNull] using h)
        unfold Adapter.Dbt.listOf at this; rw [hv] at this; exact this

theorem flag_read (e : Json) (k : String) : ((setting e k).bind Json.bool? == some true) = (((Adapter.Dbt.configOf e).get? k).bind Json.bool? == some true) := by
  rw [setting_config]
  cases (Adapter.Dbt.configOf e).get? k with
  | none => rfl
  | some v => cases v <;> rfl

theorem onChange_read (e : Json) : (onChangeOf e != .ignore) = ["fail", "append_new_columns", "sync_all_columns"].contains (((Adapter.Dbt.configOf e).getStr? "on_schema_change").getD "") := by
  unfold onChangeOf Json.getStr?
  rw [setting_config]
  cases (Adapter.Dbt.configOf e).get? "on_schema_change" with
  | none => decide
  | some v =>
    cases v with
    | str s =>
      simp only [Option.filter, Json.isNull, Bool.not_false, ite_true, Option.bind_some, Json.str?, Option.getD_some]
      split
      · rename_i h; cases h; decide
      · rename_i h; cases h; decide
      · rename_i h; cases h; decide
      · rename_i h1 h2 h3
        have a1 : s ≠ "append_new_columns" := fun h => h1 (by rw [h])
        have a2 : s ≠ "sync_all_columns" := fun h => h2 (by rw [h])
        have a3 : s ≠ "fail" := fun h => h3 (by rw [h])
        simp [a1, a2, a3]
    | _ => all_goals simp [Option.filter, Json.isNull, Json.str?]

theorem kind_read {e : Json} (h : Adapter.Dbt.kindOf e = .incremental) : kindOf e = .ok .incremental := by
  have hr : e.getStr? "resource_type" = some "model" := by
    unfold Adapter.Dbt.kindOf at h
    cases hv : e.getStr? "resource_type" with
    | none => simp [hv] at h
    | some r => by_cases hm : r = "model"
                · rw [hm]
                · simp [hv, hm] at h
  have hm : (Adapter.Dbt.configOf e).getStr? "materialized" = some "incremental" := by
    unfold Adapter.Dbt.kindOf at h
    simp only [hr, Option.getD_some, ite_true] at h
    cases hv : (Adapter.Dbt.configOf e).getStr? "materialized" with
    | none => simp [hv] at h
    | some r =>
      simp only [hv, Option.getD_some] at h
      by_cases hi : r = "incremental"
      · rw [hi]
      · exfalso
        repeat' split at h
        all_goals simp_all
  have hj : setting e "materialized" = some (.str "incremental") := by
    rw [setting_config]
    unfold Json.getStr? at hm
    cases hv : (Adapter.Dbt.configOf e).get? "materialized" with
    | none => rw [hv] at hm; cases hm
    | some v => rw [hv] at hm; cases v <;> simp_all [Json.str?, Json.isNull, Option.filter]
  unfold kindOf
  simp only [hr, hj]

theorem range_read {p : Json} {x : Option (String × String × String)} (h : rangeOf p = .ok x) : Adapter.Dbt.rangeOf p = x := by
  unfold rangeOf at h
  unfold Adapter.Dbt.rangeOf
  cases hr : p.get? "range" with
  | none => rw [hr] at h; cases h; rfl
  | some r =>
    rw [hr] at h
    cases hn : r.isNull with
    | true => simp [Option.filter, hn] at h; cases r <;> simp_all [Json.isNull, Json.get?, Json.fields]
    | false =>
      simp only [Option.filter, hn, Bool.not_false, ite_true] at h
      simp only [Option.bind_some]
      split at h
      · rename_i h1 h2 h3; cases h; simp only [h1, h2, h3]
      · cases h

/-- 意味: Flowtract の読み取りで、モデルが増分更新か、いつも作り直すテーブルであること。 -/
def Stores (e : Json) : Prop := Adapter.Dbt.kindOf e = .incremental ∨ Adapter.Dbt.kindOf e = .table

theorem Stores.not_view {e : Json} (h : Stores e) : Adapter.Dbt.kindOf e ≠ .view := by rcases h with h | h <;> rw [h] <;> decide

theorem partition_read {e : Json} {p : Option Partition} {i : Bool} (h : partitionOf e = .ok (p, i)) (hk : Adapter.Dbt.kindOf e ≠ .view) :
    Adapter.Dbt.partitionOf e = p.map Partition.spec ∧ Adapter.Dbt.copiesPartitions e = (p.map (·.copies)).getD false := by
  unfold partitionOf at h
  rw [setting_config] at h
  have hd : Adapter.Dbt.partitionDeclared e = !Adapter.unset (((Adapter.Dbt.configOf e).get? "partition_by").getD .null) := by
    unfold Adapter.Dbt.partitionDeclared; simp [bne, hk]
  cases hv : (Adapter.Dbt.configOf e).get? "partition_by" with
  | none =>
    rw [hv] at h hd; cases h
    unfold Adapter.Dbt.partitionOf Adapter.Dbt.copiesPartitions; rw [hd]; exact ⟨rfl, rfl⟩
  | some v =>
    rw [hv] at h hd
    cases hn : v.isNull with
    | true =>
      cases v <;> simp [Json.isNull] at hn
      cases h
      unfold Adapter.Dbt.partitionOf Adapter.Dbt.copiesPartitions; rw [hd]; exact ⟨rfl, rfl⟩
    | false =>
      simp only [Option.filter, hn, Bool.not_false, ite_true] at h
      obtain ⟨f, hf, h⟩ := bind_ok h
      obtain ⟨r, hr, h⟩ := bind_ok h
      cases h
      have hf : v.getStr? "field" = some f := by
        cases hg : v.getStr? "field" with
        | none => rw [hg] at hf; cases hf
        | some g => rw [hg] at hf; cases hf; rfl
      have hu : Adapter.unset v = false := by
        cases v with
        | obj l => cases l with
          | nil => cases hf
          | cons => rfl
        | _ => all_goals cases hf
      have hd : Adapter.Dbt.partitionDeclared e = true := by rw [hd]; simp [hu]
      have hr := range_read hr
      constructor
      · unfold Adapter.Dbt.partitionOf
        simp only [hd, hv, hf, Option.bind_some, Option.map_some, Bool.not_true, Bool.false_eq_true, ite_false]
        exact congrArg some (congrArg (Adapter.PartitionSpec.mk _ _ _) hr)
      · unfold Adapter.Dbt.copiesPartitions
        rw [hd, hv]; rfl

theorem usual_read {e : Json} {p : Partition} (h : Adapter.Dbt.partitionOf e = some p.spec) (ha : Adapter.Dbt.partitionProblems e = []) : p.Usual := by
  have hd : Adapter.Dbt.partitionDeclared e = true := by
    cases hd : Adapter.Dbt.partitionDeclared e with
    | true => rfl
    | false => unfold Adapter.Dbt.partitionOf at h; simp [hd] at h
  unfold Adapter.Dbt.partitionProblems at ha
  simp only [hd, h, Bool.not_true, Bool.false_eq_true, ite_false, List.append_eq_nil_iff] at ha
  obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩ := ha
  have e1 : p.spec.dataType = p.dataType := rfl
  have e2 : p.spec.range = p.range := rfl
  rw [e1] at h1 h2; rw [e2] at h2
  by_cases hi : p.dataType = "int64"
  · right
    refine ⟨hi, ?_⟩
    cases hq : p.range with
    | some _ => rfl
    | none => simp [hi, hq] at h2
  · left
    by_cases hc : ["date", "timestamp", "datetime", "int64"].contains p.dataType = true
    · simp [hi] at hc ⊢; exact hc
    · simp only [hc] at h1; cases h1

theorem header_read {e : Json} {x : Option String} (h : textSetting e "sql_header" = .ok x) (hb : ∀ t, x = some t → Adapter.blankText t = false) : Adapter.Dbt.headerOf e = x := by
  unfold textSetting at h
  rw [setting_config] at h
  unfold Adapter.Dbt.headerOf Json.getStr?
  cases hv : (Adapter.Dbt.configOf e).get? "sql_header" with
  | none => rw [hv] at h; cases h; rfl
  | some v =>
    rw [hv] at h
    cases v with
    | null => cases h; rfl
    | str t =>
      simp only [Option.filter, Json.isNull, Bool.not_false, ite_true] at h
      cases h
      by_cases ht : t.isEmpty = true
      · have : t = "" := by simpa using ht
        subst this; rfl
      · have := hb t (by simp [ht])
        simp [Json.str?, Option.filter, this, ht]
    | _ => all_goals cases h

/-- 意味: キーを、Flowtract の形にしたもの。 -/
def Key.written : Key → Adapter.DbtKey
  | .none => .none
  | .listed ks => .columns ks
  | .text t => .expression t

/-- 意味: 成果物のキーを、文に書く形にしたもの（`Adapter.dbtStatement` のもの）。 -/
def keyWritten : DeclaredKey → Adapter.DbtKey
  | .columns (k :: ks) => .columns (k :: ks)
  | .text s => if s.isEmpty then .none else .expression s
  | _ => .none

theorem key_listed {v : Json} {k : Key} (h : Except.map (fun l : List String => if l.isEmpty then Key.none else .listed l)
      (match v.strs? with | some l => (.ok l : Read (List String)) | none => .error "config.unique_key is no list of texts") = .ok k) :
    keyWritten (match v.strs? with | some names => .columns names | none => .other v.render) = k.written := by
  cases hl : v.strs? with
  | none => rw [hl] at h; cases h
  | some l => rw [hl] at h; cases h; cases l <;> rfl

theorem key_read {e : Json} {k : Key} (h : keyOf e = .ok k) : keyWritten (DeclaredKey.ofJson ((Adapter.Dbt.configOf e).get? "unique_key")) = k.written := by
  unfold keyOf listSetting at h
  rw [setting_config] at h
  cases hv : (Adapter.Dbt.configOf e).get? "unique_key" with
  | none => rw [hv] at h; cases h; rfl
  | some v =>
    rw [hv] at h
    cases v with
    | null => cases h; rfl
    | str t =>
      simp only [Option.filter, Json.isNull, Bool.not_false, ite_true] at h
      by_cases ht : t = ""
      · subst ht; cases h; rfl
      · have h' : (Except.ok (Key.text t) : Read Key) = .ok k := by
          rw [← h]
          split
          · rename_i h; cases h
          · rename_i h; cases h; exact absurd rfl ht
          · rename_i h; cases h; rfl
          · rename_i h1 h2 h; cases h; exact absurd rfl (h2 t)
        cases h'; simp [DeclaredKey.ofJson, keyWritten, Key.written, ht]
    | bool b => exact key_listed (v := .bool b) h
    | num t => exact key_listed (v := .num t) h
    | arr l => exact key_listed (v := .arr l) h
    | obj l => exact key_listed (v := .obj l) h

theorem flag_contract (e : Json) : (((setting e "contract").bind (·.get? "enforced")).bind Json.bool? == some true) = Adapter.Dbt.enforced e := by
  rw [setting_config]
  unfold Adapter.Dbt.enforced
  cases (Adapter.Dbt.configOf e).get? "contract" with
  | none => rfl
  | some v => cases v <;> rfl

theorem strategy_any {e : Json} {x : Strategy} (h : strategyOf e .incremental = .ok x) :
    (x = .merge ∧ (Adapter.Dbt.strategyOf e = none ∨ Adapter.Dbt.strategyOf e = some "merge")) ∨ (x = .insertOverwrite ∧ Adapter.Dbt.strategyOf e = some "insert_overwrite") ∨ (x = .microbatch ∧ Adapter.Dbt.strategyOf e = some "microbatch") := by
  unfold strategyOf at h
  rw [setting_config] at h
  unfold Adapter.Dbt.strategyOf Json.getStr?
  cases hv : (Adapter.Dbt.configOf e).get? "incremental_strategy" with
  | none => rw [hv] at h; cases h; exact .inl ⟨rfl, .inl rfl⟩
  | some v =>
    rw [hv] at h
    cases v with
    | null => cases h; exact .inl ⟨rfl, .inl rfl⟩
    | str t =>
      simp only [Option.filter, Json.isNull, Bool.not_false, ite_true] at h
      split at h
      · rename_i g; cases g
      · rename_i g; cases g; cases h; exact .inl ⟨rfl, .inl rfl⟩
      · rename_i g; cases g; cases h; exact .inl ⟨rfl, .inr rfl⟩
      · rename_i g; cases g; cases h; exact .inr (.inl ⟨rfl, rfl⟩)
      · rename_i g; cases g; cases h; exact .inr (.inr ⟨rfl, rfl⟩)
      · cases h
    | _ => all_goals cases h

theorem strategy_read {e : Json} {x : Strategy} (h : strategyOf e .incremental = .ok x) (hm : x ≠ .microbatch) :
    (x = .merge ∧ (Adapter.Dbt.strategyOf e = none ∨ Adapter.Dbt.strategyOf e = some "merge")) ∨ (x = .insertOverwrite ∧ Adapter.Dbt.strategyOf e = some "insert_overwrite") := by
  rcases strategy_any h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact absurd h.1 hm

/-! ## An enforced contract -/

theorem mapM_eq {α β : Type} {f : α → Read β} {g : α → β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r → (∀ x ∈ l, ∀ y, f x = .ok y → y = g x) → r = l.map g
  | [], r, h, _ => by simp only [List.mapM_nil] at h; cases h; rfl
  | x :: l, r, h, hg => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys, hys, h⟩ := bind_ok h
    cases h
    rw [hg x (.head _) y hy, mapM_eq hys fun z hz => hg z (.tail _ hz)]; rfl

theorem beside_read {x : Json} (ho : Adapter.Dbt.constraintOk x = true) (h2 : unreferring x = true) {y : List String} (h : besideColumn x = .ok y) :
    y = if x.getStr? "type" == some "not_null" then ["not null"] else if x.getStr? "type" == some "primary_key" then [Adapter.besideKey] else [] := by
  unfold besideColumn at h
  unfold Adapter.Dbt.constraintOk at ho
  unfold unreferring at h2
  replace ho := (Bool.and_eq_true_iff.1 ho).2
  cases ht : x.getStr? "type" with
  | none => rw [ht] at ho; simp at ho
  | some t =>
    simp only [ht] at ho h
    rw [ht] at h2
    split at h
    · rename_i g; cases g
      have : (x.getStr? "expression").getD "" = "" := by simpa using ho
      rw [this] at h; cases h; decide
    · rename_i g; cases g
      have : (x.getStr? "expression").getD "" = "" := by simp only [Bool.and_eq_true] at ho; simpa using ho.2
      rw [this] at h; cases h; decide
    · rename_i g; cases g; simp at h2
    · rename_i g; cases g; cases h; decide
    · rename_i g; cases g; cases h; decide
    · cases h

theorem after_read {x : Json} (ho : Adapter.Dbt.constraintOk x = true) (h2 : unreferring x = true) {y : List String} (h : afterColumns x = .ok y) :
    y = if x.getStr? "type" == some "primary_key" then
      [(match x.getStr? "name" with | none | some "" => "" | some n => "constraint " ++ n ++ " ") ++ "primary key (" ++ ", ".intercalate (((x.get? "columns").bind Json.strs?).getD []) ++ ") not enforced"] else [] := by
  unfold afterColumns at h
  unfold Adapter.Dbt.constraintOk at ho
  replace ho := (Bool.and_eq_true_iff.1 ho).2
  cases ht : x.getStr? "type" with
  | none => rw [ht] at ho; simp at ho
  | some t =>
    simp only [ht] at ho h
    split at h
    · rename_i g; cases g
      have he : nonempty x "expression" = none := by
        simp only [Bool.and_eq_true] at ho
        unfold nonempty
        cases hx : x.getStr? "expression" with
        | none => rfl
        | some z => have := ho.2; rw [hx] at this; simp at this; simp [this]
      have hn : ((nonempty x "name").map fun n => "constraint " ++ n ++ " ").getD "" = (match x.getStr? "name" with | none | some "" => "" | some n => "constraint " ++ n ++ " ") := by
        unfold nonempty
        cases hx : x.getStr? "name" with
        | none => rfl
        | some z =>
          by_cases hz : z = ""
          · subst hz; rfl
          · have : (some z).filter (!·.isEmpty) = some z := by simp [Option.filter, hz]
            rw [this]
            split
            · rename_i g; cases g
            · rename_i g; cases g; exact absurd rfl hz
            · rename_i g; cases g; rfl
      cases h
      rw [he, hn]
      simp only [beq_self_eq_true, ite_true, Option.map_none, Option.getD_none, names]
      refine congrArg (· :: []) ?_
      apply String.ext
      simp
    · rename_i g; cases g; unfold unreferring at h2; rw [ht] at h2; simp at h2
    · rename_i g; cases g; cases h; rfl
    · rename_i g; cases g; cases h; rfl
    · cases h

theorem flatten_if {α : Type} (p : α → Bool) (g : α → String) : ∀ l : List α, (l.map fun x => if p x then [g x] else []).flatten = (l.filter p).map g
  | [] => rfl
  | x :: l => by cases h : p x <;> simp [h, flatten_if p g l]

theorem filter_ok {k : String} {l : List Json} (ho : ∀ x ∈ l, Adapter.Dbt.constraintOk x = true) :
    l.filter (fun x => x.getStr? "type" == some k && Adapter.Dbt.constraintOk x) = l.filter fun x => x.getStr? "type" == some k :=
  List.filter_congr fun x hx => by rw [ho x hx, Bool.and_true]

theorem flatMap_kept {α β : Type} (p : α → Bool) (f : α → List β) : ∀ {l : List α}, (∀ x ∈ l, p x = false → f x = []) → (l.filter p).flatMap f = l.flatMap f
  | [], _ => rfl
  | x :: l, h => by
    have ih := flatMap_kept p f fun y hy => h y (.tail _ hy)
    cases hp : p x
    · rw [List.filter_cons_of_neg (by simp [hp]), ih, List.flatMap_cons, h x (.head _) hp]; rfl
    · rw [List.filter_cons_of_pos hp, List.flatMap_cons, List.flatMap_cons, ih]

/-- 意味: 契約の列一つを、Flowtract が読んだもの（`Adapter.Dbt.contractOf` のもの）。 -/
def columnWritten (kv : String × Json) : Adapter.ContractColumn :=
  let name := (kv.2.getStr? "name").getD kv.1
  { name := if (kv.2.get? "quote").bind Json.bool? == some true then Adapter.backquoted name else name
    dataType := (kv.2.getStr? "data_type").getD "", notNull := Adapter.Dbt.hasConstraint "not_null" kv.2, beside := Adapter.Dbt.besideOf kv.2 }

/-- 題名: 契約の列の名前と型は、どの制約を書くかによらない -/
theorem column_named {keep : Json → Bool} {kv : String × Json} {y : (String × String) × String} (h : columnOf keep kv = .ok y) : y.1 = ((columnWritten kv).name, (columnWritten kv).dataType) := by
  unfold columnOf at h
  obtain ⟨t, ht, h⟩ := bind_ok h
  have ht : kv.2.getStr? "data_type" = some t := by
    cases hg : kv.2.getStr? "data_type" with
    | none => rw [hg] at ht; cases ht
    | some g => rw [hg] at ht; cases ht; rfl
  split at h
  · cases h
  obtain ⟨ps, _, h⟩ := bind_ok h
  cases h
  unfold columnWritten; simp only [ht, Option.getD_some]; rfl

theorem column_read {kv : String × Json} (ho : ∀ x ∈ constraints kv.2, Adapter.Dbt.constraintOk x = true)
    {y : (String × String) × String} (h : columnOf unreferring kv = .ok y) : y = (((columnWritten kv).name, (columnWritten kv).dataType), (columnWritten kv).text) := by
  have hn := column_named h
  unfold columnOf at h
  obtain ⟨t, ht, h⟩ := bind_ok h
  split at h
  · cases h
  obtain ⟨ps, hp, h⟩ := bind_ok h
  cases h
  have hp := mapM_eq hp fun x hx y hy => beside_read (ho x (List.mem_filter.1 hx).1) (List.mem_filter.1 hx).2 hy
  have hb : ps.flatten = (columnWritten kv).beside := by
    rw [hp, ← List.flatMap_def]
    refine flatMap_kept _ _ fun x _ hx => ?_
    have : x.getStr? "type" = some "foreign_key" := by unfold unreferring at hx; simpa using hx
    rw [this]; rfl
  refine Prod.ext hn ?_
  unfold Adapter.ContractColumn.text
  rw [← hb]
  have h1 := congrArg Prod.fst hn
  have h2 := congrArg Prod.snd hn
  simp only at h1 h2
  rw [← h1, ← h2]

/-- 題名: 強制した契約の列と主キーは、dbt の規則で読んでも、Flowtract の規則で読んでも、外部キーのほかは、同じ文字列になる

変数:
* `e` — マニフェストの、モデルの記録
* `c` — dbt の規則で読んだ契約 -/
theorem contract_read {e : Json} {c : Contract} (h : contractOf e = .ok (some c)) (hk : Adapter.Dbt.kindOf e ≠ .view) (ha : Adapter.Dbt.contractProblems e = []) :
    Adapter.Dbt.contractOf e ≠ [] ∧ c.selected = (Adapter.Dbt.contractOf e).map (·.name) ∧ c.bare = (Adapter.Dbt.contractOf e).map (·.text) ++ Adapter.Dbt.keysOf e := by
  have hen : Adapter.Dbt.enforced e = true := by
    rw [← flag_contract]
    unfold contractOf at h
    split at h
    · cases h
    · rename_i hb; simpa [bne] using hb
  have hview : (Adapter.Dbt.kindOf e == Dependency.NodeKind.view) = false := beq_eq_false_iff_ne.2 hk
  unfold contractOf at h
  have hb : (((setting e "contract").bind (·.get? "enforced")).bind Json.bool? != some true) = false := by unfold bne; rw [flag_contract, hen]; rfl
  simp only [hb, Bool.false_eq_true, ite_false] at h
  obtain ⟨all, h1, h⟩ := bind_ok h
  obtain ⟨bare, h2, h⟩ := bind_ok h
  cases h
  obtain ⟨cols, h1a, h1'⟩ := bind_ok h1
  clear h1
  obtain ⟨_, _, h1'⟩ := bind_ok h1'
  cases h1'
  obtain ⟨cols', h2a, h3⟩ := bind_ok h2
  clear h2
  obtain ⟨model, h3a, h4⟩ := bind_ok h3
  cases h4
  have he : ((e.get? "columns").map Json.fields).getD [] = Adapter.Dbt.columnEntries e := by
    unfold Adapter.Dbt.columnEntries; cases e.get? "columns" <;> rfl
  rw [he] at h1a h2a
  unfold Adapter.Dbt.contractProblems at ha
  simp only [hen, hview, Bool.not_true, Bool.false_eq_true, ite_false, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at ha
  obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
  have hco : Adapter.Dbt.contractOf e = (Adapter.Dbt.columnEntries e).map columnWritten := by unfold Adapter.Dbt.contractOf; rw [hen]; rfl
  have hok : ∀ kv ∈ Adapter.Dbt.columnEntries e, ∀ x ∈ constraints kv.2, Adapter.Dbt.constraintOk x = true := fun kv hkv x hx => by
    have := (ha2 kv hkv).2.2 x hx; simpa using this
  have hmo : ∀ x ∈ constraints e, Adapter.Dbt.constraintOk x = true := fun x hx => by have := ha3 x hx; simpa using this
  have hcols := mapM_eq h2a fun kv hkv y hy => column_read (hok kv hkv) hy
  have hmodel := mapM_eq h3a fun x hx y hy => after_read (hmo x (List.mem_filter.1 hx).1) (List.mem_filter.1 hx).2 hy
  refine ⟨?_, ?_, ?_⟩
  · rw [hco]
    intro hn
    rw [List.map_eq_nil_iff] at hn
    rw [hn] at ha1; simp at ha1
  · have names : ∀ {l : List (String × Json)} {r : List ((String × String) × String)}, l.mapM (columnOf fun _ => true) = .ok r → r.map (·.1.1) = l.map fun kv => (columnWritten kv).name := by
      intro l; induction l with
      | nil => intro r h; simp only [List.mapM_nil] at h; cases h; rfl
      | cons x l ih =>
        intro r h
        rw [List.mapM_cons] at h
        obtain ⟨y, hy, h⟩ := bind_ok h
        obtain ⟨ys, hys, h⟩ := bind_ok h
        cases h
        rw [List.map_cons, List.map_cons, ih hys, column_named hy]
    show cols.map (·.1.1) = _
    rw [names h1a, hco, List.map_map]; rfl
  · unfold Adapter.Dbt.keysOf
    show cols'.map (·.2) ++ model.flatten = _
    rw [hcols, hmodel, flatten_if (fun x : Json => x.getStr? "type" == some "primary_key")]
    simp only [hen, Bool.not_true, Bool.false_eq_true, ite_false]
    refine congr (congrArg _ ?_) ?_
    · rw [hco, List.map_map, List.map_map]; rfl
    · unfold Adapter.Dbt.constraintsOf
      rw [show ((e.get? "constraints").bind Json.items?).getD [] = constraints e from rfl, filter_ok hmo, List.filter_filter]
      have hf : (constraints e).filter (fun x => x.getStr? "type" == some "primary_key" && unreferring x) = (constraints e).filter fun x => x.getStr? "type" == some "primary_key" := by
        refine List.filter_congr fun x _ => ?_
        unfold unreferring
        by_cases hx : x.getStr? "type" = some "primary_key"
        · rw [hx]; rfl
        · simp [hx]
      rw [hf]
      refine List.map_congr_left fun x _ => ?_
      cases x.getStr? "name" <;> rfl

/-- 題名: 外部キーの無いモデルでは、外部キーを除いた設定は、もとの設定である

変数:
* `e` — マニフェストの、モデルの記録
* `s` — dbt の規則で読んだ設定 -/
theorem references_free {e : Json} {render : String → String} {s : Settings} (h : Settings.ofEntry e render = .ok s)
    (h1 : ∀ kv ∈ Adapter.Dbt.columnEntries e, ∀ x ∈ constraints kv.2, unreferring x = true) (h2 : ∀ x ∈ constraints e, unreferring x = true) : s.withoutReferences = s := by
  have he : ((e.get? "columns").map Json.fields).getD [] = Adapter.Dbt.columnEntries e := by
    unfold Adapter.Dbt.columnEntries; cases e.get? "columns" <;> rfl
  have same : declaredWith unreferring e = declaredWith (fun _ => true) e := by
    have hc : ∀ l : List (String × Json), (∀ kv ∈ l, ∀ x ∈ constraints kv.2, unreferring x = true) → l.mapM (columnOf unreferring) = l.mapM (columnOf fun _ => true) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons kv l ih =>
        intro hl
        have hx : columnOf unreferring kv = columnOf (fun _ => true) kv := by
          unfold columnOf; rw [List.filter_eq_self.2 (hl kv (.head _)), List.filter_eq_self.2 fun _ _ => rfl]
        rw [List.mapM_cons, List.mapM_cons, hx, ih fun y hy => hl y (.tail _ hy)]
    unfold declaredWith
    rw [he, hc _ h1, List.filter_eq_self.2 h2, List.filter_eq_self.2 fun _ _ => rfl]
  have hs := (Settings.parts h).contract
  unfold Settings.withoutReferences
  have : (s.contract.map fun c => { c with declared := c.bare }) = s.contract := by
    unfold contractOf at hs
    split at hs
    · cases hc : s.contract with
      | none => rfl
      | some c => rw [hc] at hs; cases hs
    · rw [same] at hs
      obtain ⟨all, h3, hs⟩ := bind_ok hs
      obtain ⟨bare, h4, hs⟩ := bind_ok hs
      rw [h3] at h4; cases h4
      rw [← Except.ok.inj hs]; rfl
  rw [this]

/-- 意味: dbt の規則で読んだ契約 `c` が、列 `cs` とキーの指定 `keys` と同じことを述べること。契約が無ければ、列も無い。 -/
def SameContract (c : Option Contract) (cs : List Adapter.ContractColumn) (keys : List String) : Prop :=
  match c with
  | none => cs = []
  | some c => cs ≠ [] ∧ c.selected = cs.map (·.name) ∧ c.declared = cs.map (·.text) ++ keys

/-- 題名: 契約の列とキーは、dbt の規則で読んでも、Flowtract の規則で読んでも、外部キーのほかは、同じである。強制されない契約は、どちらも読まない

変数:
* `e` — マニフェストの、モデルの記録
* `c` — dbt の規則で読んだ契約。強制されなければ「なし」 -/
theorem contract_both {e : Json} {c : Option Contract} (hct : contractOf e = .ok c) (hk : Adapter.Dbt.kindOf e ≠ .view) (hc1 : Adapter.Dbt.contractProblems e = []) :
    SameContract (c.map fun c => { c with declared := c.bare }) (Adapter.Dbt.contractOf e) (Adapter.Dbt.keysOf e) := by
  cases c with
  | none =>
    have he : Adapter.Dbt.enforced e = false := by
      unfold contractOf at hct
      split at hct
      · rename_i hb; unfold bne at hb; rw [flag_contract] at hb; simpa using hb
      · obtain ⟨_, _, hct⟩ := bind_ok hct
        obtain ⟨_, _, hct⟩ := bind_ok hct
        cases hct
    show Adapter.Dbt.contractOf e = []
    unfold Adapter.Dbt.contractOf; simp [he]
  | some c =>
    have := contract_read hct hk hc1
    exact this

/-! ## The whole declaration -/

/-- **One entry, read twice, says the same.** The foreign keys are left out (`Settings.withoutReferences`), and `hh` leaves out a header of white space, which dbt sends and Flowtract does not write.

題名: 受け付けた増分更新のモデルの宣言は、dbt の規則で読んでも、Flowtract の規則で読んでも、契約の外部キーのほかは、同じである

`microbatch` のモデルでは、Flowtract の宣言は、期間の変数の宣言（`Adapter.Dbt.batchDeclarations`）も持つ。それを除いたもの（`bare`）を比べる。

述べていないこと: 外部キー、空白だけの `sql_header`。

変数:
* `e` — マニフェストの、モデルの記録
* `render` — フックの Jinja を評価すること
* `s` — dbt の規則で読んだ設定
* `rest`、`d` — Flowtract の規則で読んだ宣言 -/
theorem statement_read {e : Json} {render : String → String} {s : Settings} (h : Settings.ofEntry e render = .ok s) {inc : Option Json} {d : DbtUpdate}
    (hd : Adapter.Dbt.statementOf inc e = .dbt d) (hk : Adapter.Dbt.kindOf e = .incremental) (ha : Adapter.Dbt.partitionProblems e = [])
    (hc1 : Adapter.Dbt.contractProblems e = [])
    (hi : (Adapter.Dbt.otherEntry inc (Adapter.Dbt.idOf e)).bind Adapter.Dbt.headerOf = Adapter.Dbt.headerOf e) (hh : ∀ t, s.header = some t → Adapter.blankText t = false) :
    Agrees (bare d) s.withoutReferences ∧ d.declarations = Adapter.Dbt.batchDeclarations e := by
  have P := Settings.parts h
  have hkind : s.kind = .incremental := by have := P.kind; rw [kind_read hk] at this; exact (Except.ok.inj this).symm
  obtain ⟨p1, p2⟩ := partition_read P.partition (Stores.not_view (.inl hk))
  have hst := strategy_any (hkind ▸ P.strategy)
  have hcon := contract_both P.contract (by rw [hk]; decide) hc1
  unfold Adapter.Dbt.statementOf at hd
  have hq := predicates_read P.predicates
  have hf := flag_read e "require_partition_filter"
  have hr := header_read P.header hh
  have hkey := key_read P.key
  have hpart := listSetting_read P.partitions
  -- everything but the method is the declaration itself
  have rest : ∀ m, d = { method := m
                         predicates := s.predicates, partition := s.partition.map Partition.spec, requireFilter := s.requireFilter, updateColumns := s.updateColumns, excludeColumns := s.excludeColumns,
                         compared := s.onChange != .ignore, header := s.header, contract := Adapter.Dbt.contractOf e, keys := Adapter.Dbt.keysOf e, clusterBy := s.cluster, declarations := Adapter.Dbt.batchDeclarations e, copied := (s.partition.map (·.copies)).getD false } →
      Method s m → Agrees (bare d) s.withoutReferences ∧ d.declarations = Adapter.Dbt.batchDeclarations e := by
    intro m he hm
    subst he
    refine ⟨⟨hm, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, hcon, rfl, rfl, rfl⟩, rfl⟩
    intro p h
    refine usual_read (e := e) ?_ ha
    rw [p1, show s.partition = some p from h]; rfl
  simp only [hq, p1, p2, hi, hr, ← P.requireFilter, ← hf, ← P.onChange, ← onChange_read, listSetting_read P.updateColumns, listSetting_read P.excludeColumns, cluster_read P.cluster,
    hpart] at hd
  unfold Adapter.dbtStatement at hd
  split at hd
  · cases hd
  rcases hst with ⟨hs, h⟩ | h
  · have hn : ¬ (Adapter.Dbt.strategyOf e = some "insert_overwrite" ∨ Adapter.Dbt.strategyOf e = some "microbatch") := by rcases h with h | h <;> simp [h]
    simp only [hn, ite_false] at hd
    split at hd
    · cases hd
    · exact rest _ (UpdateStatement.dbt.inj hd).symm ⟨hs, hkey⟩
  · have hor : Adapter.Dbt.strategyOf e = some "insert_overwrite" ∨ Adapter.Dbt.strategyOf e = some "microbatch" := by rcases h with h | h <;> simp [h.2]
    have hs : s.strategy = .insertOverwrite ∨ s.strategy = .microbatch := by rcases h with h | h <;> simp [h.1]
    simp only [hor, ite_true] at hd
    cases hq : s.partition with
    | none => rw [hq] at hd; cases hd
    | some p =>
      rw [hq] at hd rest
      simp only [Option.map_some, Option.getD_some] at hd
      split at hd
      · cases hd
      rename_i hsp
      split at hd
      · cases hd
      refine rest _ (UpdateStatement.dbt.inj hd).symm ?_
      cases hl : s.partitions with
      | nil => exact ⟨hs, hl, p, hq, rfl⟩
      | cons a l => exact ⟨hs, by simp, hl, p, hq, by simpa [hl] using hsp, rfl⟩

/-- 題名: 受け付けた増分更新のモデルの記録から、Flowtract が書く更新のジョブは、期間の変数の宣言のほかは、dbt が送ると定めたものと同じ文字列である

述べていないこと: `copy_partitions`（`hp`）、外部キー、空白だけの `sql_header`。列を足す文と消す文（`hs`）。更新の状態のコンパイル結果の、`sql_header` のほかの設定（同じであることは `Adapter.Dbt.changedProblems` が調べる）。

変数:
* `ctx`、`e` — 読み取りの文脈と、マニフェストの、モデルの記録
* `ha` — 読み取りが、設定を断らないこと
* `t`、`w`、`q` — 名前と列、倉庫、更新のクエリ -/
theorem entry_written {ctx : Adapter.Dbt.Context} {e : Json} {render : String → String} {s : Settings} (h : Settings.ofEntry e render = .ok s) {inc : Option Json} {d : DbtUpdate}
    (hd : Adapter.Dbt.statementOf inc e = .dbt d) (hk : Adapter.Dbt.kindOf e = .incremental) (ha : Adapter.Dbt.settingProblems ctx e = []) (hp : d.copied = false)
    (hi : (Adapter.Dbt.otherEntry inc (Adapter.Dbt.idOf e)).bind Adapter.Dbt.headerOf = Adapter.Dbt.headerOf e)
    (hh : ∀ t, s.header = some t → Adapter.blankText t = false) {t : Adapter.Destination} {w : World} (h1 : t.table = s.this) (h2 : t.temp = s.temp) (hn : t.nullsMatch = some w.nulls)
    (hl : t.columns = if (s.onChange != .ignore) && !w.made.isEmpty then w.made else w.columns) (hs : (reconciled s w).stops = none) (q : String) :
    (bare d).jobs t q = (update s.withoutReferences w (Adapter.optionsText (Adapter.contractOptions d.contract q)) q).jobs := by
  unfold Adapter.Dbt.settingProblems at ha
  simp only [List.append_eq_nil_iff] at ha
  exact update_written (statement_read h hd hk (by simp_all) (by simp_all) hi hh).1 h1 h2 hn hl hs hp q

end Flowtract.Whole.Dbt

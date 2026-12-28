import Flowtract.Adapter.Read

/-!
# Flowtract.Adapter.SettingsShown — the settings in the answer of a reading

`settings_classified` is about the tables of keys. Here it is said of the answer of a reading: every setting it shows has the class and the reason of its key in one of these
tables, or is a key the project invented; and every setting written in an object is shown.
-/

namespace Flowtract.Adapter

/-- 題名: オブジェクトに書かれた設定は、何も設定していない値とツールの記録を除いて、どれも、キーの分類と理由とともに挙がる

変数:
* `table` — キーの表。例: Dataform のテーブルのキーの表
* `pre` — キーの前に書く場所。例: `bigquery.`
* `obj` — 成果物のオブジェクト
* `kv` — その中のキーと値。例: `tags` と `["daily"]`
* `f` — 表にある、そのキーの定義 -/
theorem setting_shown (table : List Field) (pre : String) (obj : Json) (kv : String × Json) (h : kv ∈ obj.fields) (f : Field) (hf : findField table kv.1 = some f)
    (hr : f.record = false) (hi : f.idle kv.2 = false) : ⟨pre ++ kv.1, f.setting, f.why⟩ ∈ settingsIn table pre obj :=
  List.mem_filterMap.2 ⟨kv, h, by simp [hf, hr, hi]⟩

/-- What is shown comes from a field of the table that is no record. -/
theorem settingsIn_field {table : List Field} {pre : String} {obj : Json} {s : DeclaredSetting} (h : s ∈ settingsIn table pre obj) :
    ∃ f ∈ table, f.record = false ∧ s = ⟨pre ++ f.key, f.setting, f.why⟩ := by
  obtain ⟨kv, -, h⟩ := List.mem_filterMap.1 h
  split at h
  · rename_i f hf
    split at h
    · cases h
    · rename_i hn
      cases h
      have hk : f.key = kv.1 := by unfold findField at hf; simpa using List.find?_some hf
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
      exact ⟨f, List.mem_of_find?_eq_some hf, hn.1, by rw [hk]⟩
  · cases h

namespace Dataform

theorem fieldsOf_listed (t : Json) : fieldsOf t ∈ allFields := by
  unfold fieldsOf fieldsFor
  repeat' split
  all_goals simp [allFields]

theorem optionsOf_listed (t : Json) : optionsOf t ∈ allFields := by
  unfold optionsOf
  repeat' split
  all_goals simp_all [allFields]

/-- 題名: Dataform の読み取りの答えがノードに挙げる設定は、どれも、使うキーの表の中の 1 つの定義の分類と理由を持ち、理由の文は空でない

変数:
* `j` — コンパイル結果
* `info` — 答えの、ノード 1 つの情報
* `s` — そこに挙がる設定。例: `bigquery.clusterBy`
* `table` — キーの表
* `f` — その中の、キーの定義
* `pre` — キーの前に書く場所 -/
theorem settings_answered (j : Json) (info : NodeInfo) (hi : info ∈ (read j).info) (s : DeclaredSetting) (hs : s ∈ info.settings) :
    ∃ table ∈ allFields, ∃ f ∈ table, (∃ pre, s.key = pre ++ f.key) ∧ s.cls = f.setting ∧ s.why = f.why ∧ s.why ≠ "" := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hi
  have one : ∀ {table : List Field} {pre obj}, table ∈ allFields → s ∈ settingsIn table pre obj →
      ∃ table ∈ allFields, ∃ f ∈ table, (∃ pre, s.key = pre ++ f.key) ∧ s.cls = f.setting ∧ s.why = f.why ∧ s.why ≠ "" := by
    intro table pre obj ht h
    obtain ⟨f, hf, hr, rfl⟩ := settingsIn_field h
    exact ⟨table, ht, f, hf, ⟨pre, rfl⟩, rfl, rfl, ((settings_classified table ht).2 f hf).resolve_left (by simp [hr])⟩
  have all : ∀ {fields : List Field} {t : Json}, fields ∈ allFields → s ∈ actionSettings fields t →
      ∃ table ∈ allFields, ∃ f ∈ table, (∃ pre, s.key = pre ++ f.key) ∧ s.cls = f.setting ∧ s.why = f.why ∧ s.why ≠ "" := by
    intro fields t hf h
    simp only [actionSettings, List.mem_append, List.mem_flatMap] at h
    rcases h with (((h | h) | h) | h) | ⟨c, -, h⟩
    · exact one hf h
    · exact one (by cases partitioned t <;> simp [allFields]) h
    · exact one (optionsOf_listed t) h
    · exact one (by split <;> simp [allFields]) h
    · exact one (by simp [allFields]) h
  dsimp only at hs
  unfold settingsOf at hs
  split at hs
  · rename_i t _
    exact all (fieldsOf_listed t) hs
  · cases hq : (entries j "operations").find? (nameOf · == n.name) with
    | none => rw [hq] at hs; cases hs
    | some t => rw [hq] at hs; exact all (by simp [allFields]) hs

/-- **An object of a table that holds settings**, with the keys the rules know there.

意味: テーブル `t` の成果物の中で、設定が書かれるオブジェクト `obj` と、その場所の名前 `pre`、その場所のキーの表 `table`。

例: `bigquery` の中のオブジェクト、`bigquery.`、`bigquery` のキーの表。 -/
inductive Holds (t : Json) : List Field → String → Json → Prop
  /-- 意味: テーブルそのもの。 -/
  | table : Holds t (fieldsOf t) "" t
  /-- 意味: `bigquery` の中。 -/
  | bigquery {o : Json} (h : t.get? "bigquery" = some o) : Holds t (bigqueryFields (partitioned t)) "bigquery." o
  /-- 意味: `bigquery.additionalOptions` の中。 -/
  | options {o p : Json} (h : t.get? "bigquery" = some o) (hp : o.get? "additionalOptions" = some p) : Holds t (optionsOf t) "bigquery.additionalOptions." p
  /-- 意味: `actionDescriptor` の中。 -/
  | descriptor {o : Json} (h : t.get? "actionDescriptor" = some o) : Holds t (if isJitTable t then programDescriptorFields else descriptorFields) "actionDescriptor." o
  /-- 意味: `actionDescriptor.columns` の要素の中。 -/
  | column {o c x : Json} {cs : List Json} (h : t.get? "actionDescriptor" = some o) (hc : o.get? "columns" = some c) (hs : c.items? = some cs) (hx : x ∈ cs) :
      Holds t columnFields "actionDescriptor.columns." x

/-- 題名: Dataform のテーブルに書かれた設定は、何も設定していない値とツールの記録を除いて、どれも、読み取りの答えの、そのノードの設定の一覧に、分類と理由とともに挙がる

変数:
* `j` — コンパイル結果
* `info` — 答えの、ノード 1 つの情報
* `t` — そのノードのテーブル
* `table` — 書かれた場所のキーの表
* `pre` — キーの前に書く場所。例: `bigquery.`
* `obj` — 設定の書かれたオブジェクト
* `kv` — その中のキーと値。例: `tags` と `["daily"]`
* `f` — 表にある、そのキーの定義 -/
theorem written_shown (j : Json) (info : NodeInfo) (hi : info ∈ (read j).info) (t : Json) (ht : (entries j "tables").find? (nameOf · == info.name) = some t)
    {table : List Field} {pre : String} {obj : Json} (ho : Holds t table pre obj) (kv : String × Json) (h : kv ∈ obj.fields) (f : Field) (hf : findField table kv.1 = some f)
    (hr : f.record = false) (hv : f.idle kv.2 = false) : ⟨pre ++ kv.1, f.setting, f.why⟩ ∈ info.settings := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hi
  dsimp only at ht ⊢
  unfold settingsOf
  rw [ht]
  have hs := setting_shown table pre obj kv h f hf hr hv
  simp only [actionSettings, List.mem_append, List.mem_flatMap]
  cases ho with
  | table => exact .inl (.inl (.inl (.inl hs)))
  | bigquery h => exact .inl (.inl (.inl (.inr (by unfold bigqueryOf; rw [h]; exact hs))))
  | options h hp => exact .inl (.inl (.inr (by unfold bigqueryOf; rw [h]; dsimp only [Option.getD_some]; rw [hp]; exact hs)))
  | descriptor h => exact .inl (.inr (by rw [h]; exact hs))
  | column h hc hs' hx => exact .inr ⟨_, by rw [h]; dsimp only [Option.bind_some]; rw [hc]; dsimp only [Option.bind_some]; rw [hs']; exact hx, hs⟩

end Dataform

namespace Dbt

theorem configFields_listed (k : Dependency.NodeKind) : configFields k ∈ allFields := by
  cases k with
  | other s =>
    by_cases h : s = "model/table/python"
    · subst h; simp [allFields]
    · have : configFields (.other s) = configFields .table := by simp [configFields, h]
      rw [this]; simp [allFields]
  | operation => rw [show configFields .operation = configFields .table by simp [configFields]]; simp [allFields]
  | _ => simp [allFields]

/-- 題名: dbt の読み取りの答えがノードに挙げる設定は、どれも、使うキーの表の中の 1 つの定義の分類と理由を持つか、その表に無いキーとして、確認する事実を伴うと分類され、どちらでも理由の文は空でない

変数:
* `c` — 作成の状態のコンパイル結果
* `i` — 増分の状態のコンパイル結果（あれば）
* `fr` — 全件更新のコンパイル結果（あれば）
* `info` — 答えの、ノード 1 つの情報
* `s` — そこに挙がる設定。例: `config.cluster_by`
* `table` — キーの表
* `f` — その中の、キーの定義
* `k` — キーの表に無い、利用者のキー。例: `my_key`
* `pre` — キーの前に書く場所 -/
theorem settings_answered (c : Compiled) (i fr : Option Compiled) (info : NodeInfo) (hi : info ∈ (read c i fr).info) (s : DeclaredSetting) (hs : s ∈ info.settings) :
    ((∃ table ∈ allFields, ∃ f ∈ table, (∃ pre, s.key = pre ++ f.key) ∧ s.cls = f.setting ∧ s.why = f.why) ∨
      ∃ table ∈ allFields, ∃ k pre, findField table k = none ∧ s.key = pre ++ k ∧ s.cls = (customField k).setting ∧ s.why = (customField k).why) ∧ s.why ≠ "" := by
  obtain ⟨G, hG⟩ : ∃ G : Prop, G ↔ ((∃ table ∈ allFields, ∃ f ∈ table, (∃ pre, s.key = pre ++ f.key) ∧ s.cls = f.setting ∧ s.why = f.why) ∨
      ∃ table ∈ allFields, ∃ k pre, findField table k = none ∧ s.key = pre ++ k ∧ s.cls = (customField k).setting ∧ s.why = (customField k).why) ∧ s.why ≠ "" := ⟨_, .rfl⟩
  rw [← hG]
  have one : ∀ {table : List Field} {b obj' pre obj}, table ∈ allFields → s ∈ settingsIn (withCustom b table obj') pre obj → G := by
    intro table b obj' pre obj ht h
    obtain ⟨f, hf, hr, rfl⟩ := settingsIn_field h
    rw [hG]
    have listed : f ∈ table → ((∃ table ∈ allFields, ∃ g ∈ table, (∃ p, pre ++ f.key = p ++ g.key) ∧ f.setting = g.setting ∧ f.why = g.why) ∨
        ∃ table ∈ allFields, ∃ k p, findField table k = none ∧ pre ++ f.key = p ++ k ∧ f.setting = (customField k).setting ∧ f.why = (customField k).why) ∧ f.why ≠ "" := fun hf => ⟨.inl ⟨table, ht, f, hf, ⟨pre, rfl⟩, rfl, rfl⟩, ((settings_classified table ht).2 f hf).resolve_left (by simp [hr])⟩
    unfold withCustom at hf
    split at hf
    · rcases List.mem_append.1 hf with hf | hf
      · exact listed hf
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
        exact ⟨.inr ⟨table, ht, k, pre, Option.isNone_iff_eq_none.1 (List.mem_filter.1 hk).2, rfl, rfl, rfl⟩, by simp [customField]⟩
    · exact listed hf
  have plain : ∀ {table : List Field} {pre obj}, table ∈ allFields → s ∈ settingsIn table pre obj → G := fun ht h => one (b := false) (obj' := .null) ht h
  have nested : ∀ {b : Bool} {e : Json}, s ∈ (nestedObjects b e).flatMap (fun x => settingsIn x.1 (x.2.1 ++ ".") x.2.2) → G := by
    intro b e h
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    simp only [nestedObjects, List.mem_append, List.mem_map] at hx
    rcases hx with (((((⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) | ⟨a, -, rfl⟩) | ⟨a, -, rfl⟩) | ⟨a, -, rfl⟩) | hx)
    · exact plain (by simp [allFields]) h
    · exact one (by simp [allFields]) h
    · exact plain (by simp [allFields]) h
    · exact plain (by simp [allFields]) h
    · exact plain (by simp [allFields]) h
    · split at hx
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact plain (by simp [allFields]) h
      · cases hx
  simp only [read, List.mem_append, List.mem_map, List.mem_flatMap] at hi
  rcases hi with ⟨kv, -, rfl⟩ | ⟨sec, -, kv, -, rfl⟩
  · dsimp only at hs
    split at hs
    · simp only [modelSettings, List.mem_append] at hs
      rcases hs with (hs | hs) | hs
      · exact plain (by simp [allFields]) hs
      · exact one (configFields_listed _) hs
      · exact nested hs
    · split at hs
      · simp only [snapshotSettings, List.mem_append] at hs
        rcases hs with (hs | hs) | hs
        · exact plain (by simp [allFields]) hs
        · exact plain (by simp [allFields]) hs
        · exact nested hs
      · cases hs
  · cases hs

/-- **An object of a model that holds settings**, with the keys the rules know there.

意味: モデル `e` の成果物の中で、設定が書かれるオブジェクト `obj` と、その場所の名前 `pre`、その場所のキーの表 `table`。`custom` は、利用者が決めた名前のキーを受け入れること。

例: `config` の中のオブジェクト、`config.`、モデルの設定のキーの表。 -/
inductive Holds (custom : Bool) (e : Json) : List Field → String → Json → Prop
  /-- 意味: モデルそのもの。 -/
  | model : Holds custom e nodeFields "" e
  /-- 意味: `config` の中。 -/
  | config {o : Json} (h : e.get? "config" = some o) : Holds custom e (withCustom custom (configFields (kindOf e)) o) "config." o
  /-- 意味: `columns` の、列 1 つの記述の中。 -/
  | column {o : Json} {c : String × Json} (h : e.get? "columns" = some o) (hc : c ∈ o.fields) : Holds custom e (withCustom custom columnFields c.2) ("columns." ++ c.1 ++ ".") c.2
  /-- 意味: `config.contract` の中。 -/
  | contract {o p : Json} (h : e.get? "config" = some o) (hp : o.get? "contract" = some p) : Holds custom e contractFields "config.contract." p
  /-- 意味: `config.pre-hook` か `config.post-hook` の要素の中。 -/
  | hook {o p x : Json} {hs : List Json} {key : String} (hk : key = "pre-hook" ∨ key = "post-hook") (h : e.get? "config" = some o) (hp : o.get? key = some p) (hi : p.items? = some hs) (hx : x ∈ hs) :
      Holds custom e hookFields ("config." ++ key ++ ".") x
  /-- 意味: `config.partition_by` の中。ビューでは、dbt はこの設定を使わない。 -/
  | partition {o p : Json} (h : e.get? "config" = some o) (hp : o.get? "partition_by" = some p) (hd : partitionDeclared e = true) : Holds custom e partitionFields "config.partition_by." p

/-- 題名: 対応している種類の dbt のモデルに書かれた設定は、何も設定していない値とツールの記録を除いて、どれも、読み取りの答えの、そのノードの設定の一覧に、分類と理由とともに挙がる

変数:
* `c` — 作成の状態のコンパイル結果
* `i` — 増分の状態のコンパイル結果（あれば）
* `fr` — 全件更新のコンパイル結果（あれば）
* `kv` — マニフェストの `nodes` の要素。識別名と値
* `info` — 答えの、ノード 1 つの情報
* `table` — 書かれた場所のキーの表
* `pre` — キーの前に書く場所。例: `config.`
* `obj` — 設定の書かれたオブジェクト
* `x` — その中のキーと値。例: `cluster_by` と `["id"]`
* `f` — 表にある、そのキーの定義 -/
theorem written_shown (c : Compiled) (i fr : Option Compiled) (kv : String × Json) (hkv : kv ∈ entries (c.manifest.getD (.obj [])) "nodes") (hn : isSeed kv.2 = false)
    (hk : supportedNodeKind (kindOf kv.2) = true ∨ isProgramTable kv.2 = true) :
    ∃ info ∈ (read c i fr).info, info.id = kv.1 ∧ info.name = nameOf "alias" kv.2 ∧
      ∀ {table : List Field} {pre : String} {obj : Json}, Holds (customAllowed (c.manifest.getD (.obj []))) kv.2 table pre obj → ∀ x ∈ obj.fields, ∀ f, findField table x.1 = some f →
        f.record = false → f.idle x.2 = false → ⟨pre ++ x.1, f.setting, f.why⟩ ∈ info.settings := by
  refine ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨kv, List.mem_filter.2 ⟨hkv, by rw [hn]; rfl⟩, rfl⟩), rfl, rfl, ?_⟩
  intro table pre obj ho x hx f hf hr hv
  have hs := setting_shown table pre obj x hx f hf hr hv
  dsimp only
  rw [ite_eq_left (by simpa only [Bool.or_eq_true] using hk)]
  simp only [modelSettings, List.mem_append, List.mem_flatMap]
  have deep : ∀ {a : List Field} {p : String} {o : Json}, (a, p, o) ∈ nestedObjects (customAllowed (c.manifest.getD (.obj []))) kv.2 → p ++ "." = pre → a = table → o = obj →
      ∃ y ∈ nestedObjects (customAllowed (c.manifest.getD (.obj []))) kv.2, (⟨pre ++ x.1, f.setting, f.why⟩ : DeclaredSetting) ∈ settingsIn y.1 (y.2.1 ++ ".") y.2.2 := by
    rintro a p o hy rfl rfl rfl; exact ⟨_, hy, hs⟩
  cases ho with
  | model => exact .inl (.inl hs)
  | config h => exact .inl (.inr (by unfold configTable configOf; rw [h]; exact hs))
  | column h hc =>
    refine .inr (deep (p := "columns." ++ _) ?_ rfl rfl rfl)
    simp only [nestedObjects, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inl (.inr ⟨_, by unfold columnEntries; rw [h]; exact hc, rfl⟩))))
  | contract h hp =>
    refine .inr (deep (p := "config.contract") ?_ rfl rfl rfl)
    simp only [nestedObjects, List.mem_append, List.mem_map]
    exact .inl (.inl (.inl (.inr ⟨_, by unfold configOf; rw [h]; dsimp only [Option.getD_some]; rw [hp]; exact List.mem_singleton.2 rfl, rfl⟩)))
  | hook hk h hp hi hx' =>
    rcases hk with rfl | rfl
    · refine .inr (deep (p := "config.pre-hook") ?_ rfl rfl rfl)
      simp only [nestedObjects, List.mem_append, List.mem_map]
      exact .inl (.inl (.inr ⟨_, by unfold hooksOf configOf; rw [h]; dsimp only [Option.getD_some]; rw [hp]; dsimp only [Option.bind_some]; rw [hi]; exact hx', rfl⟩))
    · refine .inr (deep (p := "config.post-hook") ?_ rfl rfl rfl)
      simp only [nestedObjects, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨_, by unfold hooksOf configOf; rw [h]; dsimp only [Option.getD_some]; rw [hp]; dsimp only [Option.bind_some]; rw [hi]; exact hx', rfl⟩)
  | partition h hp hd =>
    refine .inr (deep (p := "config.partition_by") ?_ rfl rfl rfl)
    simp only [nestedObjects, List.mem_append]
    refine .inr ?_
    rw [ite_eq_left hd]
    exact List.mem_map.2 ⟨_, by unfold configOf; rw [h]; dsimp only [Option.getD_some]; rw [hp]; exact List.mem_singleton.2 rfl, rfl⟩

end Dbt

end Flowtract.Adapter

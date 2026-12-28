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
    · exact one (by simp [allFields]) h
    · exact one (by simp [allFields]) h
  dsimp only at hs
  unfold settingsOf at hs
  split at hs
  · rename_i t _
    exact all (fieldsOf_listed t) (List.mem_filter.1 hs).1
  · cases hq : (entries j "operations").find? (nameOf · == n.name) with
    | none => rw [hq] at hs; cases hs
    | some t => rw [hq] at hs; exact all (by simp [allFields]) hs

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

/-- 題名: dbt の読み取りの答えがノードに挙げる設定は、どれも、使うキーの表の中の 1 つの定義の分類と理由を持つか、規則の知らないキーとして、確認する事実を伴うと分類され、どちらでも理由の文は空でない

変数:
* `c` — 作成の状態のコンパイル結果
* `i` — 増分の状態のコンパイル結果（あれば）
* `fr` — 全件更新のコンパイル結果（あれば）
* `info` — 答えの、ノード 1 つの情報
* `s` — そこに挙がる設定。例: `config.cluster_by`
* `table` — キーの表
* `f` — その中の、キーの定義
* `k` — 規則の知らないキー。例: `my_key`
* `pre` — キーの前に書く場所 -/
theorem settings_answered (c : Compiled) (i fr : Option Compiled) (info : NodeInfo) (hi : info ∈ (read c i fr).info) (s : DeclaredSetting) (hs : s ∈ info.settings) :
    ((∃ table ∈ allFields, ∃ f ∈ table, (∃ pre, s.key = pre ++ f.key) ∧ s.cls = f.setting ∧ s.why = f.why) ∨
      ∃ k pre, s.key = pre ++ k ∧ s.cls = (customField k).setting ∧ s.why = (customField k).why) ∧ s.why ≠ "" := by
  obtain ⟨G, hG⟩ : ∃ G : Prop, G ↔ ((∃ table ∈ allFields, ∃ f ∈ table, (∃ pre, s.key = pre ++ f.key) ∧ s.cls = f.setting ∧ s.why = f.why) ∨
      ∃ k pre, s.key = pre ++ k ∧ s.cls = (customField k).setting ∧ s.why = (customField k).why) ∧ s.why ≠ "" := ⟨_, .rfl⟩
  rw [← hG]
  have one : ∀ {table : List Field} {b obj' pre obj}, table ∈ allFields → s ∈ settingsIn (withCustom b table obj') pre obj → G := by
    intro table b obj' pre obj ht h
    obtain ⟨f, hf, hr, rfl⟩ := settingsIn_field h
    rw [hG]
    have listed : f ∈ table → ((∃ table ∈ allFields, ∃ g ∈ table, (∃ p, pre ++ f.key = p ++ g.key) ∧ f.setting = g.setting ∧ f.why = g.why) ∨
        ∃ k p, pre ++ f.key = p ++ k ∧ f.setting = (customField k).setting ∧ f.why = (customField k).why) ∧ f.why ≠ "" := fun hf => ⟨.inl ⟨table, ht, f, hf, ⟨pre, rfl⟩, rfl, rfl⟩, ((settings_classified table ht).2 f hf).resolve_left (by simp [hr])⟩
    unfold withCustom at hf
    split at hf
    · rcases List.mem_append.1 hf with hf | hf
      · exact listed hf
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hf
        exact ⟨.inr ⟨k, pre, rfl, rfl, rfl⟩, by simp [customField]⟩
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

end Dbt

end Flowtract.Adapter

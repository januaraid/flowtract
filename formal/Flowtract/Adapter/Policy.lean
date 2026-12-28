import Flowtract.Adapter
import Flowtract.GoogleSql.Settings
import Flowtract.GoogleSql.PartitionBy

/-!
# Flowtract.Adapter.Policy — how the keys of an artifact are classified

A compiled artifact is a JSON document whose objects have many keys. A reader that takes
the keys it knows and ignores the rest reads a different pipeline than the framework runs
as soon as an ignored key changes what a node does. The reading rules therefore classify
**every** key of every object they read into, by a table per kind of object
(`Flowtract.Adapter.Dataform`, `Flowtract.Adapter.Dbt`). "Read into" means: the document
itself, every node of a supported kind, every declared source, and every object inside
them from which a rule takes a value or whose content could say something about the node —
Dataform: `projectConfig`, `target`, `canonicalTarget`, the entries of
`dependencyTargets`, `actionDescriptor` and the entries of its `columns`; dbt: `metadata`,
`config`, `depends_on` and the entries of `columns`. A nested object is classified by the
same rule as its parent (`classifyAt`, `classifyItems`, `classifyValues`), and a value
that should be an object or an array and is not is reported like an unknown key.

What is **not** classified, and why: the value of a key classified as "no effect" is not
looked into (the classification says that nothing in it matters); a node of a kind that
is never supported is unsupported by its kind, whatever its keys; of `run_results.json`
and of `graphErrors` only the listed facts are checked (`Dbt.runProblems`,
`Dataform.malformed`), they are not part of any node.

The classes:

* **read** — the key is read and its value is delivered in the extraction;
* **no effect** — the key does not change what the node computes or how its table is
  updated (a file name, a description, a time stamp, a value that is already applied in
  another key that is read); it is listed as such only where the examination of the tool
  established it, with the reason next to the entry;
* **premise** — the key does not change the result of a run that succeeds, but whether it
  succeeds, or what holds of the table, rests on a fact outside the artifact (the existing table
  has the declared partitioning, the readers may see the column); the node is read, and the fact
  is reported as a warning of that node (`settingWarnings`). A partition expiration is in this class too: it does change
  the table, the node carries it (`RawNode.expires`) and the model allows the loss of the rows it can concern, and what is left to
  confirm is that BigQuery accepts the value;
* **feature** — the key declares something that has no formal meaning, or whose effect cannot be
  determined from the artifacts. With one of the
  listed default values (the values the tool writes when the feature is not used) nothing
  is declared; with any other value the node is outside the supported range, and the key
  and its value, as written, are reported (`classify_feature`);
* a key that is in no table is **unknown**: the node (or, for an object of the artifact as
  a whole, the artifact) is outside the supported range (`classify_unknown`).

Every setting has exactly one of the four classes of the owner's decision (`SettingClass`,
`Field.setting`, `one_class`): no effect, affects the result, affects success, order or target,
not supported. A setting keeps the reason of its class as data (`Field.why`), and the
reading reports it with the node (`settingsIn`). Keys that are records of the tool and no
setting of the author (names, paths, times) are marked (`Field.record`) and are not reported.

Nothing of a classified object is dropped silently: `classify_nil` says that an object for
which nothing is reported has only keys of its table, each feature at a default.

The tables are the judgement of the implementer from the artifacts of the tool versions
that were examined (Dataform core 3.2.1, dbt-core 1.12.8 with dbt-bigquery 1.12.5). That a
key classified as "no effect" really has none is not proved: it is a trust boundary
(`Flowtract.TrustBoundary`), and the tables are what a reviewer looks at.

Besides the classification, a key that is read must have the JSON type the rules expect
(`shapeProblems`): a value of another type makes the artifact unusable — it is not read as
if the key were absent.
-/

namespace Flowtract.Adapter

/-- 意味: 成果物のオブジェクトのキーの扱い。読み取る、効果が無い、意味を定めていない機能
（既定値の一覧つき）、外で確認する事実を伴うもの、のいずれか。 -/
inductive FieldClass where
  /-- 意味: 成功した実行の結果は変えないか、変えることを形式モデルが許していて、そのほかに、成果物の外の事実に依ることがあるキー。値が `defaults` の
  どれかなら何も宣言されていない。それ以外の値なら受け入れて、確認すべき事実 `confirm` を挙げる。 -/
  | premise (defaults : List Json) (confirm : String)
  /-- 意味: 読み取って、読み取り結果に入れるキー。 -/
  | read
  /-- 意味: ノードが計算する内容にも、テーブルの更新のしかたにも影響しないキー。 -/
  | noEffect
  /-- 意味: 形式的な意味を定めていない機能を宣言するキー。値が `defaults` のどれかなら、その機能は
  使われていない。それ以外の値なら、対応範囲の外。 -/
  | feature (defaults : List Json)

/-- 意味: テーブルの期限が伴う、外で確認する事実。 -/
def tableExpiryPremise : String :=
  "Every query of the pipeline and every reader of the results reads the table or view before its expiration; at that time BigQuery deletes it as a whole. The time therefore lies after the end of the run that writes the table. An incremental run does not extend it."

/-- 意味: 分割（パーティション）の期限が伴う、外で確認する事実と、形式モデルがその期限をどう扱うか。 -/
def partitionExpiryPremise : String :=
  "BigQuery accepts the partition expiration written here for this table; otherwise every creation of the table fails. The loss of rows itself is part of the formal model: rows can be gone after any statement, for each reader different ones. If the partitioning by a date or time column and the number of days are understood, these are the rows whose partition can have reached that age, the rows without a value in that column, and those outside the years 1960 to 2159; otherwise any rows."

/-- The classes of a setting.

意味: 設定の分類。結果・正常な実行・順序のどれにも影響しない、結果に影響する、正常な実行・順序・対象に
影響する、対応していない（成果物からは影響を決められないものを含む）のいずれか。

例: タグは「影響しない」、`uniqueKey` は「結果に影響する」、`partitionBy` は「正常な実行に影響する」。 -/
inductive SettingClass where
  /-- 意味: 結果、正常な実行、順序のどれにも影響しない。 -/
  | noEffect
  /-- 意味: 結果に影響する。読み取って意味に反映する。 -/
  | result
  /-- 意味: 正常な実行、順序、対象のどれかに影響する。読み取って反映するか、確認する事実として挙げる。 -/
  | execution
  /-- 意味: 対応していない。既定値以外なら、理由を付けて断る。 -/
  | refused
  deriving DecidableEq, Repr

/-- 意味: 設定の分類を、報告のために文字にしたもの。 -/
def SettingClass.name : SettingClass → String
  | .noEffect => "no effect"
  | .result => "affects the result"
  | .execution => "affects success, order or target"
  | .refused => "not supported"

/-- 意味: キー一つの扱いの定義。キーの名前、扱い、値の型の検査（読み取るキーについて）、分類の理由。 -/
structure Field where
  /-- 意味: キーの名前。例: `incrementalQuery`。 -/
  key : String
  /-- 意味: このキーの扱い。 -/
  cls : FieldClass
  /-- 意味: 値が、規則の期待する型であるかの検査。型を問わないキーでは常に真。 -/
  shape : Json → Bool := fun _ => true
  /-- 意味: このキーが必ず無ければならないかどうか。 -/
  required : Bool := false
  /-- 意味: この扱いの理由（英語。報告にそのまま出る）。 -/
  why : String := ""
  /-- 意味: ツールの記録で、利用者の設定ではないキー。報告の設定の一覧に挙げない。 -/
  record : Bool := false
  /-- 意味: 何も設定していないときにツールが書く値（空の値のほかに）。 -/
  initial : List Json := []
  /-- 意味: 読み取るキーが影響するもの。 -/
  carried : SettingClass := .result

/-- 意味: キーの設定としての分類。 -/
def Field.setting (f : Field) : SettingClass :=
  match f.cls with
  | .read => f.carried
  | .noEffect => .noEffect
  | .premise .. => .execution
  | .feature _ => .refused

/-- 意味: キーの表 `table` から、名前 `k` のキーの定義を引く。無ければ「なし」。 -/
def findField (table : List Field) (k : String) : Option Field := table.find? (·.key == k)

/-- 意味: キー一つ（名前 `k`、値 `v`）について、対応範囲の外にある理由を返す。表に無いキーは
`unknown key: 名前`、機能のキーで値が既定値のどれでもないものは、キーの名前。値は書かれたまま
文字にする。`pre` は、入れ子のオブジェクトのキーに付ける接頭辞（例: `config.`）。 -/
def classifyKey (table : List Field) (pre : String) (k : String) (v : Json) :
    List (String × String) :=
  match findField table k with
  | none => [("unknown key: " ++ pre ++ k, v.render)]
  | some f =>
    match f.cls with
    | .feature defaults => if defaults.any v.same then [] else [(pre ++ k, v.render)]
    | _ => []

/-- The reasons for which an object is outside the supported range, by its table: every
unknown key and every feature key whose value is not a default.

意味: オブジェクト `obj` について、キーの表 `table` に照らして、対応範囲の外にある理由の一覧を
作る。表に無いキーと、既定値でない値を持つ機能のキーを、すべて挙げる。

例: Dataform のテーブルに `preOps: ["DECLARE …"]` があれば、（`preOps`、`["DECLARE …"]`）。 -/
def classify (table : List Field) (pre : String) (obj : Json) : List (String × String) :=
  obj.fields.flatMap fun kv => classifyKey table pre kv.1 kv.2

/-- 題名: 読み取りの規則に無いキーは、「知らないキー」として分類結果に挙がる

**表に無いキーは、必ず報告される。** 読み飛ばされることはない。

変数:
* `table` — キーの表。例: Dataform のテーブルのキーの表
* `pre` — 入れ子のキーに付ける接頭辞。例: `config.`
* `obj` — 成果物のオブジェクト。例: Dataform のテーブル一つ
* `k` — そのオブジェクトにあり、表に無いキー。例: 規則が知らない `newSetting`
* `v` — そのキーの値。例: `true` -/
theorem classify_unknown (table : List Field) (pre : String) (obj : Json) (k : String)
    (v : Json) (hkv : (k, v) ∈ obj.fields) (hk : findField table k = none) :
    ("unknown key: " ++ pre ++ k, v.render) ∈ classify table pre obj := by
  refine List.mem_flatMap.2 ⟨(k, v), hkv, ?_⟩
  simp [classifyKey, hk]

/-- 題名: 意味を定めていない機能のキーが既定値以外の値を持てば、そのキーは分類結果に挙がる

**機能のキーが既定値でない値を持てば、必ず報告される。**

変数:
* `table` — キーの表。例: Dataform のテーブルのキーの表
* `pre` — 入れ子のキーに付ける接頭辞。例: `config.`
* `obj` — 成果物のオブジェクト。例: Dataform のテーブル一つ
* `k` — そのオブジェクトにある、機能のキー。例: `onSchemaChange`
* `v` — そのキーの値。例: `"EXTEND"`
* `f` — 表にある、そのキーの定義。例: 既定値 `"IGNORE"` の機能
* `defaults` — 機能が使われていないことを表す値の一覧。例: `"IGNORE"` -/
theorem classify_feature (table : List Field) (pre : String) (obj : Json) (k : String)
    (v : Json) (hkv : (k, v) ∈ obj.fields) (f : Field) (hf : findField table k = some f)
    (defaults : List Json) (hc : f.cls = .feature defaults) (hv : defaults.any v.same = false) :
    (pre ++ k, v.render) ∈ classify table pre obj := by
  refine List.mem_flatMap.2 ⟨(k, v), hkv, ?_⟩
  simp [classifyKey, hf, hc, hv]

/-- 題名: 分類結果が空なら、オブジェクトのどのキーも規則にあり、意味を定めていない機能のキーはどれも既定値である

**何も報告されないオブジェクトのキーは、すべて表にあり、機能のキーはどれも既定値である。**

変数:
* `table` — キーの表。例: dbt のモデルの設定のキーの表
* `pre` — 入れ子のキーに付ける接頭辞。例: `config.`
* `obj` — 成果物のオブジェクト。例: dbt のモデルの `config`
* `k` — そのオブジェクトのキー。例: `on_schema_change`
* `v` — そのキーの値。例: `"ignore"`
* `f` — 表にある、そのキーの定義。例: 既定値 `"ignore"` の機能
* `defaults` — 機能が使われていないことを表す値の一覧。例: `"ignore"` -/
theorem classify_nil (table : List Field) (pre : String) (obj : Json)
    (h : classify table pre obj = []) (k : String) (v : Json) (hkv : (k, v) ∈ obj.fields) :
    ∃ f, findField table k = some f ∧
      ∀ defaults, f.cls = .feature defaults → defaults.any v.same = true := by
  have hk : classifyKey table pre k v = [] := by
    simp only [classify, List.flatMap_eq_nil_iff] at h
    exact h (k, v) hkv
  unfold classifyKey at hk
  cases hf : findField table k with
  | none => simp [hf] at hk
  | some f =>
    refine ⟨f, rfl, fun defaults hc => ?_⟩
    simp only [hf, hc] at hk
    cases hd : defaults.any v.same with
    | true => rfl
    | false => simp [hd] at hk

/-- 題名: 同じキーが二度出てこないキーの表では、どのキーの定義も一つで、分類も一つに決まる

変数:
* `table` — キーの表。例: Dataform のテーブルのキーの表
* `f` — その中の、キー一つの定義。例: `tags` の定義
* `g` — 同じ名前のキーの定義。例: `tags` の定義 -/
theorem one_class (table : List Field) (h : (table.map (·.key)).Nodup) (f : Field) (hf : f ∈ table) :
    findField table f.key = some f ∧ ∀ g ∈ table, g.key = f.key → g.setting = f.setting := by
  have key : ∀ (l : List Field) (f : Field), (l.map (·.key)).Nodup → f ∈ l → l.find? (·.key == f.key) = some f := by
    intro l f
    induction l with
    | nil => intro _ h; cases h
    | cons a l ih =>
      intro hn hm
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hm with rfl | hm'
      · simp
      · have : a.key ≠ f.key := fun e => hn.1 (e ▸ List.mem_map_of_mem hm')
        simp only [List.find?_cons, beq_eq_false_iff_ne.2 this]
        exact ih hn.2 hm'
  refine ⟨key table f h hf, fun g hg e => ?_⟩
  have hg' := key table g h hg
  rw [e, key table f h hf] at hg'
  cases hg'
  rfl

/-- 意味: 何も設定されていないことを表す値（`null`、`false`、空の文字列・一覧・オブジェクト）。 -/
def unset : Json → Bool
  | .null | .bool false | .str "" | .arr [] | .obj [] => true
  | _ => false

/-- A setting that a node declares.

意味: 宣言された設定一つ。書かれた場所つきのキー、分類、その理由。

例: `tags`、「影響しない」、「実行するアクションを選ぶだけである」。 -/
structure DeclaredSetting where
  /-- 意味: キー（入れ子の場所つき）。 -/
  key : String
  /-- 意味: 分類。 -/
  cls : SettingClass
  /-- 意味: 分類の理由。 -/
  why : String
  deriving DecidableEq, Repr

/-- 意味: キーの値が、何も設定していないことを表すかどうか。空の値、何も設定していないときにツールが書く値、
機能が使われていないことや確認が要らないことを表す値のどれか。 -/
def Field.idle (f : Field) (v : Json) : Bool :=
  unset v || f.initial.any v.same ||
    match f.cls with
    | .premise defaults _ | .feature defaults => defaults.any v.same
    | _ => false

/-- 意味: オブジェクトに書かれた設定の一覧。受け入れたものも断ったものも、分類と理由を付けて挙げる。何も
設定していない値と、ツールの記録は挙げない。 -/
def settingsIn (table : List Field) (pre : String) (obj : Json) : List DeclaredSetting :=
  obj.fields.filterMap fun kv =>
    match findField table kv.1 with
    | some f =>
      if f.record || f.idle kv.2 then none
      else some ⟨pre ++ kv.1, f.setting, f.why⟩
    | none => none

/-- 意味: オブジェクトに書かれた設定が伴う、外で確認する事実の一覧（場所つきのキーと、確認する内容）。 -/
def premisesIn (table : List Field) (pre : String) (obj : Json) : List (String × String) :=
  obj.fields.filterMap fun kv =>
    match findField table kv.1 with
    | some f =>
      match f.cls with
      | .premise defaults confirm => if defaults.any kv.2.same then none else some (pre ++ kv.1, confirm)
      | _ => none
    | none => none

/-- 題名: 確認する事実を伴う設定に既定値以外の値が書かれていれば、その事実は必ず挙がる

変数:
* `table` — キーの表。例: `bigquery` のキーの表
* `pre` — 場所の接頭辞。例: `bigquery.`
* `obj` — 成果物のオブジェクト。例: テーブルの `bigquery`
* `k` — キー。例: `partitionBy`
* `v` — 書かれた値。例: `"d"`
* `f` — 表にある、そのキーの定義。例: `partitionBy` の定義
* `defaults` — 何も宣言していないことを表す値。例: 空の文字列
* `confirm` — 確認する事実。例: 既存のテーブルの分割が宣言と同じであること -/
theorem premise_listed (table : List Field) (pre : String) (obj : Json) (k : String) (v : Json)
    (hkv : (k, v) ∈ obj.fields) (f : Field) (hf : findField table k = some f)
    (defaults : List Json) (confirm : String) (hc : f.cls = .premise defaults confirm)
    (hv : defaults.any v.same = false) : (pre ++ k, confirm) ∈ premisesIn table pre obj := by
  refine List.mem_filterMap.2 ⟨(k, v), hkv, ?_⟩
  simp [hf, hc, hv]

/-- 補助定理: 挙がった前提は、オブジェクトに書かれたキーから来ていて、そのキーは、表で、その前提を伴う設定であり、値は既定値でない。 -/
theorem premise_from {table : List Field} {pre : String} {obj : Json} {k c : String} (h : (pre ++ k, c) ∈ premisesIn table pre obj) :
    ∃ kv ∈ obj.fields, kv.1 = k ∧ ∃ g ds, findField table k = some g ∧ g.cls = .premise ds c ∧ ds.any kv.2.same = false := by
  obtain ⟨kv, h1, h2⟩ := List.mem_filterMap.1 h
  split at h2
  · rename_i g hg
    split at h2
    · rename_i ds c' hc
      split at h2
      · cases h2
      · rename_i hd
        cases h2' : kv
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        have hk : kv.1 = k := by
          have := congrArg String.toList h2.1
          simpa [String.toList_append, String.toList_inj] using this
        exact ⟨kv, h1, hk, g, ds, hk ▸ hg, h2.2 ▸ hc, by simpa using hd⟩
    · cases h2
  · cases h2

/-- 補助定理: 日数が書かれた期限では、行が消えうる。 -/
theorem ofDays_loses (p : Option (String × Schema.PartitionUnit)) (d : Option String) : (Schema.Expiry.ofDays p d).loses = true := by
  unfold Schema.Expiry.ofDays; split <;> rfl

/-- The defects of shape of an object, by its table: a required key that is missing, and a
key whose value has not the expected type. `at` says where, for the message.

意味: オブジェクト `obj` の形の欠陥の一覧（キーの表に照らして）。必須のキーが無い、値の型が規則の
期待と違う。そのキーが無いものとして読むことはしない。どう断るかは、使う側で決まる。成果物、ノード、その設定の、いちばん外側のキーなら、成果物は「使えない」（3）。
その中のオブジェクトのキーなら（`classifyObject`）、ノードは対応範囲の外にある（4）。外側のキーは、成果物を読むのに要る形であり、内側のキーは、1 つのノードの設定だからである。
`loc` は、メッセージに書く場所。

例: `protected` の値が文字列 `"yes"` なら、`… key protected has an unexpected type`。 -/
def shapeProblems (table : List Field) (loc : String) (obj : Json) : List String :=
  table.flatMap fun f =>
    match obj.get? f.key with
    | none => if f.required then [loc ++ ": required key " ++ f.key ++ " is missing"] else []
    | some v =>
      if f.shape v then [] else [loc ++ ": key " ++ f.key ++ " has an unexpected type"]

/-- **The shapes a table declares are checked in every nested object.** Where a value is read with a function for one type, a value of another type
would else count as a missing one.

意味: 入れ子の値 `v`（場所の名前 `loc`）を、オブジェクトとしてキーの表に照らす。オブジェクトで
なければ、そのこと自体を、対応範囲の外にある理由として挙げる（読み飛ばさない）。値の型が表の期待と違うことと、必須のキーが無いことも挙げる（`shapeProblems`）。

例: フックの `transaction` の値が文字列 `"false"` なら、挙げる。 -/
def classifyObject (table : List Field) (loc : String) (v : Json) : List (String × String) :=
  if v.isObj then classify table (loc ++ ".") v ++ (shapeProblems table loc v).map (·, v.render) else [("not an object: " ++ loc, v.render)]

/-- 意味: オブジェクト `parent` のキー `key` の値（入れ子のオブジェクト）を、キーの表に照らす。
そのキーが無ければ何も挙げない。`pre` は、親の場所を表す接頭辞。

例: Dataform のテーブルの `target` に、表に無いキー `region` があれば、
（`unknown key: target.region`、その値）。 -/
def classifyAt (table : List Field) (pre : String) (parent : Json) (key : String) :
    List (String × String) :=
  match parent.get? key with
  | some v => classifyObject table (pre ++ key) v
  | none => []

/-- 意味: オブジェクト `parent` のキー `key` の値（オブジェクトの配列）の要素を、それぞれキーの表に
照らす。配列でない値は、そのこと自体を理由として挙げる。 -/
def classifyItems (table : List Field) (pre : String) (parent : Json) (key : String) :
    List (String × String) :=
  match parent.get? key with
  | some (.arr xs) => xs.flatMap (classifyObject table (pre ++ key))
  | some v => [("not an array: " ++ pre ++ key, v.render)]
  | none => []

/-- 意味: オブジェクト `parent` のキー `key` の値（名前からオブジェクトへの対応）の値を、それぞれ
キーの表に照らす。オブジェクトでない値は、そのこと自体を理由として挙げる。

例: dbt のモデルの `columns` の、列 `order_id` の記述に、表に無いキーがあれば、
（`unknown key: columns.order_id.そのキー`、その値）。 -/
def classifyValues (table : List Field) (pre : String) (parent : Json) (key : String) :
    List (String × String) :=
  match parent.get? key with
  | some (.obj fs) => fs.flatMap fun kv => classifyObject table (pre ++ key ++ "." ++ kv.1) kv.2
  | some v => [("not an object: " ++ pre ++ key, v.render)]
  | none => []

/-- 題名: 入れ子のオブジェクトの中の、規則に無いキーも、場所の前置きを付けて「知らないキー」として挙がる

**入れ子のオブジェクトの、表に無いキーも、必ず報告される。**

変数:
* `table` — 入れ子のオブジェクトのキーの表。例: Dataform の `target` のキーの表
* `pre` — 親の場所を表す接頭辞。例: 空
* `parent` — 親のオブジェクト。例: Dataform のテーブル一つ
* `key` — 入れ子のオブジェクトを値に持つキー。例: `target`
* `v` — その値（オブジェクト）。例: `{"database": …, "schema": …, "name": …, "region": "eu"}`
* `k` — その中の、表に無いキー。例: `region`
* `x` — そのキーの値。例: `"eu"` -/
theorem classifyAt_unknown (table : List Field) (pre : String) (parent : Json) (key : String)
    (v : Json) (hv : parent.get? key = some v) (hobj : v.isObj = true) (k : String) (x : Json)
    (hkx : (k, x) ∈ v.fields) (hk : findField table k = none) :
    ("unknown key: " ++ (pre ++ key ++ ".") ++ k, x.render) ∈ classifyAt table pre parent key := by
  simp only [classifyAt, hv, classifyObject, hobj, ↓reduceIte]
  exact List.mem_append_left _ (classify_unknown table _ v k x hkx hk)

/-- 意味: 値が文字列であること。 -/
def isStr (j : Json) : Bool := j.str?.isSome
/-- 意味: 値が真偽値であること。 -/
def isBool (j : Json) : Bool := j.bool?.isSome
/-- 意味: 値が配列であること。 -/
def isArr (j : Json) : Bool := j.items?.isSome
/-- 意味: 値が文字列の配列であること。 -/
def isStrs (j : Json) : Bool := j.strs?.isSome
/-- 意味: 値が文字列か `null` であること。 -/
def isStrOrNull (j : Json) : Bool := j.isNull || isStr j
/-- 意味: 値が真偽値か `null` であること。 -/
def isBoolOrNull (j : Json) : Bool := j.isNull || isBool j

/-- 意味: 値がオブジェクトか `null` であること。 -/
def isObjOrNull (j : Json) : Bool := j.isNull || j.isObj

/-- A member that is read with a function for one type counts as missing if its value has another type. So every member a table reads has to refuse a value of some type.

意味: 規則が値を読むキーなら、キーの表が、どれかの型の値を断ること。調べる値は、`null` と、真偽値、数、文字列、配列、オブジェクトを 1 つずつ。読まないキーでは、いつも真。 -/
def Field.typed (f : Field) : Bool :=
  match f.cls with
  | .read => [Json.null, .bool true, .num "1", .str "", .arr [], .obj []].any (!f.shape ·)
  | _ => true

/-- 意味: 文字列が、空であるか、空白の文字だけからなること。SQL として読むキーの値がこうで
あれば、SQL が無いものとして扱う（成果物は「使えない」）。 -/
def blank (s : String) : Bool := s.toList.all Char.isWhitespace

/-- 意味: 文字列が、ツールの版の表記として読めること: ASCII の数字（0〜9）を少なくとも 1 つ含む。
空の文字列、空白だけの文字列（改行しない空白 U+00A0 などを含む）、数字を含まない語は、版を
書いていないものとして扱う。版の番号の形（`1.12.8` など）までは求めない。

例: `1.12.8`、`3.2.1`、`99.0.0-beta` は true。空、空白だけ、`unknown` は false。 -/
def namesVersion (s : String) : Bool := s.toList.any Char.isDigit

/-- 意味: 文字列の最初の行（最初の改行の前まで）。 -/
def firstLine (s : String) : String :=
  String.ofList (s.toList.takeWhile fun c => c != '\n' && c != '\r')

/-- 意味: 名前の一部（データベース、スキーマ、テーブルの名前）に使える文字であること。逆引用符の間にそのまま書けて（`Schema.quotedChar`）、`.`、`$`、`*` でない。BigQuery は、
`$` の後をパーティションの指定と、`*` をワイルドカードと読む。 -/
def partChar (c : Char) : Bool := Schema.plainChar c && c != '.'

/-- 意味: 名前の一部（データベース、スキーマ、テーブルの名前）として、そのまま `.` でつないで逆引用符の間に書いてよい文字列であること。空でなく、使える文字
（`partChar`）だけからなる。そうでない名前は、別の名前と区別できなくなるので、受け付けない。

例: `orders`、`注文 1` は当たる。`order\x73` は、文の中では `orders` を指すので、当たらない。 -/
def partOk (s : String) : Bool := s != "" && s.toList.all partChar

/-- 意味: 読むだけのテーブルの名前として書いてよい文字列であること。`partOk` か、最後の 1 文字が `*` で、その前が使える文字だけからなる（ワイルドカードテーブル）。例: `events_*`。 -/
def readPartOk (s : String) : Bool := partOk s || (s.toList.getLast? == some '*' && s.toList.dropLast.all partChar)

#guard partOk "orders" && partOk " a b" && !["", "a.b", "order\\x73", "a\nb", "t*", "t$1", "a`b"].any partOk && readPartOk "events_*" && !readPartOk "a*b"

theorem partChar_quoted {c : Char} (h : partChar c = true) : Schema.quotedChar c = true ∧ c ≠ '.' := by
  simp only [partChar, Schema.plainChar, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1, h.2⟩

theorem partOk_chars {s : String} (h : partOk s = true) : ∀ c ∈ s.toList, Schema.quotedChar c = true ∧ c ≠ '.' := fun c hc =>
  partChar_quoted (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 c hc)

theorem readPartOk_chars {s : String} (h : readPartOk s = true) : ∀ c ∈ s.toList, Schema.quotedChar c = true ∧ c ≠ '.' := by
  intro c hc
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact partOk_chars h c hc
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    have hl : s.toList.getLast? = some '*' := by simpa using h1
    obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.1 hl
    rw [hy] at hc h2
    rw [List.dropLast_concat] at h2
    rcases List.mem_append.1 hc with hc | hc
    · exact partChar_quoted (List.all_eq_true.1 h2 c hc)
    · rw [List.mem_singleton.1 hc]; decide

/-- 意味: データベース・スキーマ・テーブルの名前から作る、ノードやソースの名前。3 つを `.` で
つないだもの。例: `flowtract-fixture.mart.valid_orders`。 -/
def qualified (database schema name : String) : String := database ++ "." ++ schema ++ "." ++ name

/-! ## What a name denotes where a tool writes it -/

theorem closeAt_name {b : List Char} (hb : ∀ c ∈ b, Schema.quotedChar c = true) (r : List Char) : ∀ n : Nat,
    GoogleSql.Lex.closeAt '`' false n (b ++ '`' :: r) = some (n + b.length + 1) := by
  induction b with
  | nil => intro n; rw [List.nil_append, GoogleSql.Lex.closeAt_plain (by decide)]; simp
  | cons c b ih =>
    intro n
    have hc := hb c (List.mem_cons_self ..)
    have h1 : c ≠ '`' := by rintro rfl; exact absurd hc (by decide)
    have h2 : c ≠ '\\' := by rintro rfl; exact absurd hc (by decide)
    have h3 : GoogleSql.Lex.isBreak c = false := by
      rw [← Bool.not_eq_true]; intro h
      simp only [GoogleSql.Lex.isBreak, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | rfl <;> exact absurd hc (by decide)
    rw [List.cons_append, GoogleSql.Lex.closeAt_plain h2, ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
    simp [h1, h3]; omega

/-- 意味: 名前 `b` を逆引用符で囲んだものが表す名前は、`b` そのものである。 -/
theorem name_denotes {b : List Char} (hb : ∀ c ∈ b, Schema.quotedChar c = true) :
    GoogleSql.Lex.Piece.denotes? ⟨.name, '`' :: (b ++ ['`'])⟩ = some (String.ofList b) := by
  have hbody : GoogleSql.Lex.Piece.body ⟨.name, '`' :: (b ++ ['`'])⟩ = b := by
    have e : ('`' :: (b ++ ['`'])).dropWhile GoogleSql.Lex.isNameChar = '`' :: (b ++ ['`']) := by
      rw [List.dropWhile_cons, ite_eq_right (by decide)]
    unfold GoogleSql.Lex.Piece.body
    simp only [e]
    split
    · rename_i h
      obtain ⟨rfl, _⟩ := List.cons.inj h
      simp
    · simp
  have hn : '\\' ∉ b := fun h => absurd (hb _ h) (by decide)
  simp [GoogleSql.Lex.Piece.denotes?, hbody, hn]

theorem lex_name {b : List Char} (hb : ∀ c ∈ b, Schema.quotedChar c = true) (r : List Char) :
    GoogleSql.Lex.lex ('`' :: (b ++ '`' :: r)) = ⟨.name, '`' :: (b ++ ['`'])⟩ :: GoogleSql.Lex.lex r := by
  have hf : GoogleSql.Lex.first ('`' :: (b ++ '`' :: r)) = (.name, b.length + 2) := by
    have h1 : GoogleSql.Lex.isBlank '`' = false := by decide
    have h2 : GoogleSql.Lex.isNameChar '`' = false := by decide
    simp [GoogleSql.Lex.first, h1, h2, closeAt_name hb]; omega
  rw [GoogleSql.Lex.lex_cons, hf]
  have e : '`' :: (b ++ '`' :: r) = ('`' :: (b ++ ['`'])) ++ r := by simp
  have hl : ('`' :: (b ++ ['`'])).length = b.length + 2 := by simp
  simp only [e]
  rw [← hl, List.take_left, List.drop_left]

theorem lex_dot (r : List Char) : GoogleSql.Lex.lex ('.' :: r) = ⟨.sign, ['.']⟩ :: GoogleSql.Lex.lex r := by
  have hf : GoogleSql.Lex.first ('.' :: r) = (.sign, 1) := by
    have h1 : GoogleSql.Lex.isBlank '.' = false := by decide
    have h2 : GoogleSql.Lex.isNameChar '.' = false := by decide
    simp [GoogleSql.Lex.first, h1, h2]
  rw [GoogleSql.Lex.lex_cons, hf]; simp

/-- 題名: 逆引用符も `\` も制御文字も含まない名前は、そのまま逆引用符で囲めば、1 つの名前として読まれ、その名前自身を表す

変数:
* `s` — 名前。例: `p.mart.orders` -/
theorem quoted_denotes {s : String} (h : ∀ c ∈ s.toList, Schema.quotedChar c = true) :
    (GoogleSql.Lex.lex (backquoted s).toList).map (·.denotes?) = [some s] := by
  have e : (backquoted s).toList = '`' :: (s.toList ++ ['`']) := by simp [backquoted]
  rw [e, lex_name h []]
  simp only [List.map_cons, name_denotes h, String.ofList_toList]
  rfl

theorem dotted_inj {a b x y : List Char} (ha : '.' ∉ a) (hb : '.' ∉ b) (h : a ++ '.' :: x = b ++ '.' :: y) : a = b ∧ x = y := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simpa using h
    | cons c b => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self ..) hb
  | cons c a ih => cases b with
    | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd (h.1 ▸ List.mem_cons_self ..) ha
    | cons d b =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨e1, e2⟩ := ih (fun m => ha (List.mem_cons_of_mem _ m)) (fun m => hb (List.mem_cons_of_mem _ m)) h.2
      exact ⟨by rw [h.1, e1], e2⟩

/-- 題名: 受け付ける部分から作った名前が同じなら、データベース、スキーマ、テーブルの名前がどれも同じである

変数:
* `d`、`s`、`n` — データベース、スキーマ、テーブルの名前
* `d'`、`s'`、`n'` — もう 1 つのテーブルの 3 つの名前 -/
theorem qualified_inj {d s n d' s' n' : String} (hd : partOk d = true) (hs : partOk s = true) (hd' : partOk d' = true) (hs' : partOk s' = true)
    (h : qualified d s n = qualified d' s' n') : d = d' ∧ s = s' ∧ n = n' := by
  have no {x : String} (hx : partOk x = true) : '.' ∉ x.toList := fun m => (partOk_chars hx _ m).2 rfl
  have e := congrArg String.toList h
  simp only [qualified, String.toList_append, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := dotted_inj (no hd) (no hd') e
  obtain ⟨e3, e4⟩ := dotted_inj (no hs) (no hs') e2
  exact ⟨String.toList_inj.1 e1, String.toList_inj.1 e3, String.toList_inj.1 e4⟩

theorem qualified_chars {d s n : String} (hd : partOk d = true) (hs : partOk s = true) (hn : readPartOk n = true) :
    ∀ c ∈ (qualified d s n).toList, Schema.quotedChar c = true := by
  intro c hc
  simp only [qualified, String.toList_append, List.mem_append] at hc
  rcases hc with (((hc | hc) | hc) | hc) | hc
  · exact (partOk_chars hd c hc).1
  · rw [show c = '.' by simpa using hc]; decide
  · exact (partOk_chars hs c hc).1
  · rw [show c = '.' by simpa using hc]; decide
  · exact (readPartOk_chars hn c hc).1

/-! ## The clauses of the statement that creates a table

Both frameworks write the partition and the cluster columns into the statement as they are, between the
name of the table and `OPTIONS`. A text that holds more than the expression could set an option or
replace the query. Only the forms that BigQuery documents for a table made from a query are read;
every other text is refused. -/

/-- 意味: 読みかけの語（逆順の文字の並び）を、語の並びの先頭に加えたもの。空なら何もしない。 -/
def withWord (word : List Char) (rest : List String) : List String :=
  if word.isEmpty then rest else String.ofList word.reverse :: rest

/-- The words of a clause: names and numbers, names in backquotes, and `( ) , -`.

意味: 句の文字列を、語の並びに分けたもの。英数字と `_` の並び、逆引用符で囲んだ名前、`(`、`)`、`,`、`-` だけを読む。
ほかの文字（引用符、`;`、`=`、`/` など）があれば「なし」。`quoted` は逆引用符の中かどうか、`word` は読みかけの語。

例: `DATE(ts)` は `DATE`、`(`、`ts`、`)`。`d; drop table x` は「なし」。 -/
def clauseWords (quoted : Bool) (word : List Char) : List Char → Option (List String)
  | [] => if quoted then none else some (withWord word [])
  | c :: r =>
    if quoted then
      if c == '`' then
        if word.isEmpty then none
        else (clauseWords false [] r).map (String.ofList ('`' :: (word.reverse ++ ['`'])) :: ·)
      else if !Schema.quotedChar c then none
      else clauseWords true (c :: word) r
    else if c.isAlphanum || c == '_' then clauseWords false (c :: word) r
    else if c.isWhitespace then (clauseWords false [] r).map (withWord word)
    else if c == '`' then if word.isEmpty then clauseWords true [] r else none
    else if c == '(' || c == ')' || c == ',' || c == '-' then
      (clauseWords false [] r).map fun ws => withWord word (String.ofList [c] :: ws)
    else none

/-- 意味: 語が列の名前なら、その名前（逆引用符を除く）。取り込みの時刻の疑似列（`_PARTITIONTIME`、`_PARTITIONDATE`）は、
クエリから作るテーブルの分割には使えないので「なし」。 -/
def clauseColumn (word : String) : Option String :=
  let name : Option String := match word.toList with
    | '`' :: r => some (String.ofList r.dropLast)
    | c :: _ => if c.isAlpha || c == '_' then some word else none
    | [] => none
  name.filter (!GoogleSql.isIngestionColumn ·)

/-- 意味: 語の並びが、列の名前を `,` で区切って並べたものなら、その名前の一覧。そうでなければ「なし」。 -/
def namesInWords : List String → Option (List String)
  | [c] => (clauseColumn c).map fun n => [n]
  | c :: "," :: r => (clauseColumn c).bind fun n => (namesInWords r).map (n :: ·)
  | _ => none

/-- 意味: 句の文字列が、列の名前を `,` で区切って並べたものなら、その名前の一覧。そうでなければ「なし」。

例: `id` は `id` だけの一覧。`id OPTIONS(default_rounding_mode='ROUND_HALF_EVEN')` は「なし」。 -/
def clauseColumns (text : String) : Option (List String) := (clauseWords false [] text.toList).bind namesInWords

/-- The types of a clustering column, from the page "Introduction to clustered tables".

意味: `CLUSTER BY` に書ける列の型。 -/
def clusterTypes : List String :=
  ["BIGNUMERIC", "BOOL", "DATE", "DATETIME", "GEOGRAPHY", "INT64", "NUMERIC", "RANGE", "STRING", "TIMESTAMP"]

/-- 意味: `CLUSTER BY` に書かれる文字列の一覧 `texts` が挙げる列。 -/
def clusterColumns (texts : List String) : List LayoutColumn :=
  (texts.flatMap fun s => (clauseColumns s).getD []).map fun n => { name := n, types := clusterTypes }

/-- 意味: `CLUSTER BY` に書かれる文字列の一覧 `texts` についての報告。列の名前の並びとして読めないものと、BigQuery の上限（4 つ）を
超える列と、2 度挙げた列。`loc` は、書かれた設定の名前。 -/
def clusterProblems (loc : String) (texts : List String) : List (String × String) :=
  (texts.filter fun s => (clauseColumns s).isNone).map ((loc ++ " is not a list of column names", Json.quote ·)) ++
  (if (texts.flatMap fun s => (clauseColumns s).getD []).length ≤ 4 then [] else
    [(loc ++ " names more than the 4 columns BigQuery allows", ", ".intercalate texts)]) ++
  (if ((texts.flatMap fun s => (clauseColumns s).getD []).map String.toLower).Nodup then [] else
    [(loc ++ " names a column twice, which BigQuery refuses", ", ".intercalate texts)])

/-! ## Texts that the tool writes into its statements as they are

Two questions, asked apart. Can the text end the place it stands in? `Lex.standsAlone` decides that for every place alike (`Lex.stands_alone`). Is it what belongs there: a
name, a value? That is asked where the model does not have the text, because the place is left out of its statements (options, constraints). -/

/-- 意味: ツールが文にそのまま書き入れる文字列の一覧 `texts`（書かれた設定の名前と、文字列）のうち、書き入れる場所を終わらせうるもの（`Lex.standsAlone` でないもの）。 -/
def placedProblems (texts : List (String × String)) : List (String × String) :=
  (texts.filter (!GoogleSql.Lex.standsAlone ·.2)).map fun x =>
    ("a text that can end the place in the statement it is written into (it is empty, holds a semicolon, a bracket without its partner, an open quotation, or a comment without the line break that ends it, or a backslash in a quotation that starts no escape of GoogleSQL): " ++ x.1,
      Json.quote x.2)

/-- 意味: `OPTIONS` の `名前=` の後に書ける、一つの値として読めること。書き入れる場所を終わらせず、語、文字列、空白と、値を書くための記号だけからなる。 -/
def optionValue (s : String) : Bool :=
  GoogleSql.Lex.standsAlone s && (GoogleSql.Lex.lex s.toList).all fun p => match p.kind with
    | .blank | .word | .text => true
    | .sign => p.chars.all "_.,+-*:()[]".toList.contains
    | _ => false

/-- 意味: 引用符 `q` の間にそのまま書かれたとき、一つの文字列になり、中の `\` で始まる書き方が、どれも GoogleSQL のものであること。 -/
def quotedOnce (q : Char) (s : String) : Bool :=
  match GoogleSql.Lex.lex (q :: s.toList ++ [q]) with
  | [p] => p.kind == .text && p.value?.isSome
  | _ => false

/-- 意味: dbt が関数の本体を書く形（`r'''` と `'''` の間、前後に改行）に書かれたとき、一つの文字列になること。 -/
def quotedBody (s : String) : Bool :=
  match GoogleSql.Lex.lex ("r'''\n" ++ s ++ "\n    '''").toList with
  | [p] => p.kind == .text
  | _ => false

/-- 意味: 部分が、逆引用符で囲んだ、空でない名前で、書かれたままの名前を表すこと（`Schema.quotedChar`）。 -/
def quotedPiece (p : GoogleSql.Lex.Piece) : Bool := p.kind == .name && !p.body.isEmpty && p.body.all Schema.quotedChar

/-- 意味: 部分の並びが、`.` か `-` でつないだ名前だけであること。 -/
def namePieces (ps : List GoogleSql.Lex.Piece) : Bool :=
  !ps.isEmpty && ps.all fun p => p.kind == .word || quotedPiece p || p.is '.' || p.is '-'

/-- 意味: 列かテーブルの名前だけの文字列であること。 -/
def nameText (s : String) : Bool := GoogleSql.Lex.standsAlone s && namePieces (GoogleSql.Lex.lex s.toList)

/-- 意味: `REFERENCES` の後に書ける、テーブルの名前と、括弧の中の列の名前の並びであること。例: `` `p.d.t` (id) ``。 -/
def referenceText (s : String) : Bool :=
  let ps := GoogleSql.Lex.lex s.toList
  let table := ((ps.takeWhile (!·.is '(')).reverse.dropWhile (·.kind == .blank)).reverse
  GoogleSql.Lex.standsAlone s && match ((ps.dropWhile (!·.is '(')).filter (·.kind != .blank)).reverse with
  | last :: columns => namePieces table && last.is ')' && 1 < columns.length &&
      columns.dropLast.all fun p => p.kind == .word || quotedPiece p || p.is ','
  | [] => false

/-- 意味: 開いている括弧が `n` 個のところから、型の名前の後に書ける部分だけが続き、括弧がすべて閉じること。括弧の外には、名前も `,` も書けない。 -/
def typeRest : Nat → List GoogleSql.Lex.Piece → Bool
  | n, [] => n == 0
  | n, p :: ps =>
    if p.is '<' || p.is '(' then typeRest (n + 1) ps
    else if p.is '>' || p.is ')' then n != 0 && typeRest (n - 1) ps
    else n != 0 && (p.kind == .word || quotedPiece p || p.is ',') && typeRest n ps

/-- 意味: 型一つとして読める文字列であること。書き入れる場所を終わらせず、型の名前と、括弧に入れた長さか要素の型からなる。例: `numeric(10, 2)`。 -/
def typeText (s : String) : Bool :=
  GoogleSql.Lex.standsAlone s && match (GoogleSql.Lex.lex s.toList).filter (·.kind != .blank) with
  | p :: ps => p.kind == .word && typeRest 0 ps
  | [] => false

/-- 意味: 関数の引数の型として読める文字列であること。型一つか、`ANY TYPE`。集約関数の引数では、後に `NOT AGGREGATE` があってもよい。 -/
def argumentType (s : String) : Bool :=
  typeText s || GoogleSql.Lex.standsAlone s && match (GoogleSql.Lex.lex s.toList).filter (·.kind != .blank) with
    | [a, b] => a.upper == "ANY" && b.upper == "TYPE"
    | ps => match ps.reverse with
      | b :: a :: p :: rest => b.upper == "AGGREGATE" && a.upper == "NOT" &&
          match (p :: rest).reverse with
          | q :: qs => q.kind == .word && typeRest 0 qs
          | [] => false
      | _ => false

#guard ["int64", "any type", "array<int64> not aggregate"].all argumentType && !["any type options()", "int64 options()", "int64 not aggregate) returns int64 as (1", "not aggregate"].any argumentType
#guard ["return 1;", "a\\'''b", "''"].all quotedBody && !["'''", "a\n''';\ndelete from t where true;\nselect r'''"].any quotedBody
#guard ["int64", " STRING (10) ", "numeric(10, 2)", "array<struct<a int64, `b` string>>"].all typeText &&
  !["", "int64)", "int64 as x", "int64, b int64", "int64) as a) ; delete from t where true; select * from (select cast(null as int64", "int64 -- x\n", "array<int64", "a.b"].any typeText
/-- 題名: OPTIONS の値、型、名前、外部キーの参照先として受け付けた文字列は、どれも、書き入れる場所を終わらせない（`stands_alone` が当てはまる）

変数:
* `s` — 受け付けた文字列。例: `numeric(10, 2)` -/
theorem accepted_texts_alone {s : String} (h : optionValue s = true ∨ typeText s = true ∨ nameText s = true ∨ referenceText s = true) :
    GoogleSql.Lex.standsAlone s = true := by
  rcases h with h | h | h | h
  · unfold optionValue at h; exact (Bool.and_eq_true_iff.1 h).1
  · unfold typeText at h; exact (Bool.and_eq_true_iff.1 h).1
  · unfold nameText at h; exact (Bool.and_eq_true_iff.1 h).1
  · unfold referenceText at h; exact (Bool.and_eq_true_iff.1 h).1

/-- 題名: 引用符の間に書いてよいとした文字列は、前後の引用符と合わせて、ちょうど 1 つの文字列になる

変数:
* `q` — 引用符。例: `'`
* `s` — 受け付けた文字列。例: 暗号鍵の名前 -/
theorem quoted_once {q : Char} {s : String} (h : quotedOnce q s = true) :
    ∃ p, GoogleSql.Lex.lex (q :: s.toList ++ [q]) = [p] ∧ p.kind = .text := by
  unfold quotedOnce at h
  split at h
  · rename_i p hp; exact ⟨p, hp, beq_iff_eq.1 (Bool.and_eq_true_iff.1 h).1⟩
  · cases h

/-- 題名: 関数の本体として受け付けた文字列は、dbt が前後に書く引用符と合わせて、ちょうど 1 つの文字列になる

変数:
* `s` — 受け付けた文字列。例: `return 1;` -/
theorem quoted_body {s : String} (h : quotedBody s = true) :
    ∃ p, GoogleSql.Lex.lex ("r'''\n" ++ s ++ "\n    '''").toList = [p] ∧ p.kind = .text := by
  unfold quotedBody at h
  split at h
  · rename_i p hp; exact ⟨p, hp, by simpa using h⟩
  · cases h

/-- 意味: 関数の引数の型として受け付けた文字列は、書き入れる場所を終わらせない。 -/
theorem argumentType_alone {s : String} (h : argumentType s = true) : GoogleSql.Lex.standsAlone s = true := by
  unfold argumentType at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact accepted_texts_alone (.inr (.inl h))
  · exact (Bool.and_eq_true_iff.1 h).1

#guard optionValue "\"a) -- b\"" && optionValue "[('k', '''v''')]" && optionValue "INTERVAL '0-0 0 4:0:0' YEAR TO SECOND"
#guard !["", "1, x = 2", "1)", "1 -- a\n", "\"\"\"a\"b\"\"\") as select 2 as id union all --\""].any optionValue
#guard quotedOnce '\'' "projects/p/keys/k" && !["a'b", "a\\", "a\\q", "x\ny", "', b='"].any (quotedOnce '\'')
#guard referenceText "`p.d.t` (id, `k`)" && nameText "my-p.d.t" && !["``", "a.``"].any nameText && !["t(id) not null", "t(``)", "t", "t()", "t(id", "a b(id)", "t(id) -- x"].any referenceText

/-! ## What a reader delivers -/

/-- 意味: ノードについて、検証の対象になる内容のほかに読み取ったこと。成果物の中での識別名、
列の一覧（成果物が持つ場合）。 -/
structure NodeInfo where
  /-- 意味: ノードの名前（`RawNode.name` と同じ）。 -/
  name : String
  /-- 意味: 成果物の中での、このノードの識別名。dbt では `unique_id`。Dataform ではノードの名前。 -/
  id : String
  /-- 意味: 成果物に書かれた列の一覧（名前と、書かれていれば型）。成果物が列を持たない
  （Dataform）ときは「なし」。列の記述は利用者が書いたもので、SQL が実際に作る列とは限らない。 -/
  columns : Option (List (String × String))
  /-- 意味: このノードに宣言された設定と、その分類と理由。 -/
  settings : List DeclaredSetting := []
  deriving DecidableEq, Repr

/-- A warning of a reading: something the artifacts show that does not put anything
outside the supported range, but that the verification cannot settle and that therefore
has to be confirmed outside Flowtract.

意味: 読み取りの警告一つ。成果物から見えたことのうち、対応範囲の外にする理由ではないが、検証では
決められず、Flowtract の外で確認しなければならないこと。種類（決まった語）、何についてか（マクロの
識別名、ツールの版、ノードの名前など。書かれたまま）、外で確認すべきことの文からなる。警告は、
終了コードを変えない。警告があることは、その事項が成り立たないことを意味せず、警告が無いことは、
その事項が成り立つことを意味しない（読み取りが見分けられるものだけを挙げる）。

例: 種類 `macro_may_replace_builtin`、対象 `macro.shop.bigquery__get_merge_sql`、確認すべきこと
「このマクロが、テーブルを更新する文を標準のものから変えていないこと」。 -/
structure Warning where
  /-- 意味: 警告の種類を表す、決まった語。例: `version_not_confirmed`。 -/
  code : String
  /-- 意味: 何についての警告か（成果物に書かれたままの名前）。例: `macro.shop.get_merge_sql`。 -/
  subject : String
  /-- 意味: Flowtract の外で確認すべきこと。 -/
  confirm : String
  /-- 意味: 一つのノードだけについての警告なら、そのノードの名前。成果物の全体についての警告では空。 -/
  node : String := ""
  /-- 意味: 警告が一つのノードの SQL についてのもので、対象が決まっているときの、そのノードが対象の依存閉包にあるかどうか。そのほかの警告では、値なし。 -/
  inClosure : Option Bool := none
  deriving DecidableEq, Repr

/-- 意味: 警告の対象の名前。対象の依存閉包にあるかどうかが分かっていれば、それを書き添える。人が読む文に使う。 -/
def Warning.about (w : Warning) : String :=
  w.subject ++ match w.inClosure with
    | none => ""
    | some true => " (in the dependency closure of the target)"
    | some false => " (outside the dependency closure of the target)"

/-- The documentation of the function CHANGES: with this option set to TRUE, data manipulation statements over rows that were streamed recently fail.

意味: 変更の履歴を残し、実行をまたいで行を保つテーブルについての前提の文。 -/
def historyPremise : String :=
  "No rows were streamed into the table shortly before the run changes it: with enable_change_history, BigQuery refuses UPDATE, DELETE and MERGE over rows that were streamed recently."

/-- Observed with single statements on 2026-12-26 and 2026-12-27 (`GoogleSql.Tree.Pruned`).

意味: 分割の列だけに関わる条件でも、BigQuery が絞り込みと認めなかった形を述べる文。 -/
def refusedFilters : String :=
  "Not every such condition is a partition filter. BigQuery was seen to refuse DATETIME_TRUNC(c, …) and CAST(c AS DATE) of a DATETIME column (DATE(c) was accepted), SAFE_CAST(c AS DATE) and SAFE.DATE(c) of a TIMESTAMP column (CAST and DATE were accepted) and RANGE_BUCKET(c, …)."

/-- 意味: パーティションの列での絞り込みを必須にする設定が伴う、外で確認する事実。 -/
def filterPremise : String :=
  "Every query that reads this table has a condition that refers to the partitioning column only, among them the table's own incremental query, the statement that updates it and the SQL sent around it; a query without such a filter fails. " ++ refusedFilters

/-- 意味: 絞り込みを要求するテーブルについて、検証するノードがどれも絞っていると分かったときに、残る事実。 -/
def filterOutside : String :=
  "The queries of the verified nodes that read this table filter on the partitioning column. Every other query that reads it has to do so as well; without such a filter it fails. For BigQuery this includes a query on a view or a materialized view that reads this table."

/-- 意味: ノード `a` が、絞り込みを要求するテーブル `d` を読むことについての警告。 -/
def filterReader (a d : String) : Warning :=
  { code := "setting_premise", subject := a ++ ": reads " ++ d
    confirm := "The table that is read requires a partition filter. Where the SQL of this node reads it, it has a condition that refers to the partitioning column only; otherwise the query fails. A logical view that reads it without the filter leaves the filter to every query that reads the view. " ++ refusedFilters
    node := a }

/-- What no artifact says of a model that is run in batches, and what the verification of one batch needs in order to say something
about a run of dbt.

意味: `microbatch` のモデルについて、成果物に書かれていないことと、外で確認する事実。 -/
def Dbt.batchPremise : String :=
  "The artifact contains neither the filter on event_time that dbt puts around the tables a batch reads nor which batches a run has (that depends on begin, lookback, the clock, --event-time-start, --event-time-end and dbt retry). " ++
  "Verified is one batch, for every time span of the length batch_size that is aligned in UTC and starts before 9999-01-01, with the filter as dbt 1.12 writes it. To be confirmed outside Flowtract: " ++
  "(1) the project has no macro get_incremental_microbatch_sql of its own, and dbt puts this filter around every ref and source whose table declares event_time and changes nothing else in the SQL from batch to batch; " ++
  "(2) every batch of the run succeeded (dbt goes on after a failed batch and reports a partial success); " ++
  "(3) batches that run at the same time leave the table as if they had run one after another. The external inputs the model reads may change between two batches; what is proved of an input and this table then relates one batch to what this batch read, and not the whole table to one content of the input; " ++
  "(4) what the specification assumes about this table before a run holds before every batch, that is, also of the content the previous batch left. " ++
  "Not verified: that the batches that ran cover all the data (a row whose event_time is NULL is in no batch)."

/-- 意味: 1 つのバッチだけを検証したと述べる警告（`Dbt.batchPremise`）が挙げるノード。`microbatch` のモデルである。 -/
def batchNodes (ws : List Warning) : List String :=
  ((ws.filter (·.confirm == Dbt.batchPremise)).map (·.node)).eraseDups

/-- 意味: ノードの設定が伴う、外で確認する事実を、警告にしたもの。

例: 種類 `setting_premise`、対象 `p.mart.t: bigquery.partitionBy`。 -/
def settingWarnings (node : String) (ps : List (String × String)) : List Warning :=
  ps.map fun p => { code := "setting_premise", subject := node ++ ": " ++ p.1, confirm := p.2, node }

/-- A table of the project whose rows are loaded from a file and not computed by SQL (a dbt seed). It is an
external input: its columns are declared, and the declaration is compared with what the artifact says.

意味: プロジェクトのテーブルのうち、行が SQL の結果ではなく、ファイルから読み込まれるもの（dbt のシード）。名前、成果物に書かれた列の型
（列の名前と、書かれたままの型の名前）、ファイルの内容の識別値（成果物に記録されていれば）。

例: `p.raw.country_names`、列 `code` は `string`、ファイルの識別値は SHA-256。 -/
structure FileTable where
  /-- 意味: テーブルの完全な名前。 -/
  name : String
  /-- 意味: 成果物に書かれた、列の名前と型の名前。書かれていない列は、ここに無い。 -/
  types : List (String × String)
  /-- 意味: ツールが記録した、ファイルの内容の識別値。記録されていなければ「なし」。 -/
  checksum : Option String
  deriving DecidableEq, Repr

/-- What a reader delivers from the artifacts it is given.

意味: 読み取りの規則が、与えられた成果物から作るもの全体。検証の対象になる読み取り結果、成果物に
書かれた実行先、形式の版、ツールの版が確認済みかどうか、成果物が使えない理由、成果物全体に
ついて対応範囲の外にある理由、ノードごとの付帯情報、この読み取りに当てはまる注記。 -/
structure Reading where
  /-- 意味: 検証の対象になる読み取り結果（枠組み、ツールの名前と版、ノードとソース）。 -/
  extraction : Extraction
  /-- 意味: 成果物に書かれた実行先の名前（Dataform の `projectConfig.warehouse`、dbt の
  `metadata.adapter_type`）。書かれていなければ空。例: `bigquery`。 -/
  warehouse : String
  /-- 意味: 成果物の形式の版（dbt の `dbt_schema_version`）。Dataform の成果物には形式の版が
  無いので空。 -/
  formatVersion : String
  /-- 意味: 成果物を書いたツールの版が、読み取りの規則を作るときに実際に調べた版と一致するか
  どうか。偽のときは「互換性を仮定しているが、確認していない」。 -/
  versionConfirmed : Bool
  /-- 意味: 成果物が使えない理由の一覧（空なら、形の上では使える）。 -/
  malformed : List String
  /-- 意味: 成果物全体について、対応範囲の外にある理由の一覧（ノードやソースの名前（全体に
  ついてのものは空）、理由の名前、書かれた内容）。 -/
  unsupported : List (String × String × String)
  /-- 意味: ノードごとの付帯情報。 -/
  info : List NodeInfo
  /-- 意味: 増分更新のノードのうち、与えられた 2 つのコンパイル結果のコンパイル済みコードが同じ
  ものの名前（dbt。`Flowtract.Adapter.Dbt.sameBranches`）。1 つの成果物が両方のクエリを持つ
  Dataform では空。 -/
  sameBranches : List String
  /-- 意味: この読み取りに当てはまる注記（信頼境界など）。 -/
  notes : List String
  /-- 意味: この読み取りの警告の一覧（`Warning`）。外で確認すべきことを、対象ごとに挙げる。終了
  コードを変えない。 -/
  warnings : List Warning := []
  /-- 意味: 行がファイルから読み込まれるテーブル（dbt のシード）。どれも、名前は宣言されたソースの一覧にもある。 -/
  fileTables : List FileTable := []
  /-- 意味: 無効にされていて、どの実行も書き込まないテーブルの名前（Dataform の `disabled`）。どれも、宣言されたソースの一覧にもある。 -/
  restingTables : List String := []
  /-- 意味: ノードのテーブルのほかに、ツールが書くビューの名前と、もとのノードの名前（dbt の `latest_version_pointer`）。どのノードの名前でもないので、
  これを読むノードの依存先には現れない。例: `p.mart.orders` と `p.mart.orders_v2`。 -/
  pointers : List (String × String) := []
  /-- 意味: 成果物のすべての要素が送る SQL の文字列（`Writer`）。前後の文が書くほかのテーブルを、ほかにだれが書くかを調べるのに使う。 -/
  writers : List Writer
  /-- 意味: 成果物の述べる順序。先に終わる要素と、それを待つ要素の、名前の組。依存閉包の外の要素のものも含む。例: `p.mart.customers` と `p.mart.orders`。 -/
  order : List (String × String)
  deriving Repr

/-- 意味: プロジェクトの要素でありながら、入力テーブルとして読むものの名前。dbt のシードと、Dataform の無効なテーブル。 -/
def Reading.projectInputs (r : Reading) : List String := r.fileTables.map (·.name) ++ r.restingTables

/-- 意味: ノードのほかに、プロジェクトのためにツールが作るものの名前と、その種類の、文での書き方。最新の版のためのビュー（`pointers`）と、ファイルから読み込むテーブル（`fileTables`）。例: `p.mart.orders` と `VIEW`。 -/
def Reading.besides (r : Reading) : List (String × String) := r.pointers.map (·.1, "VIEW") ++ r.fileTables.map (·.name, "TABLE")

/-- 意味: 成果物に書かれた実行先から決まる、SQL の方言と実行エンジン。`bigquery` なら方言は
`googlesql`、エンジンは `bigquery`。それ以外の実行先では、方言は決められないので空とし、
エンジンは書かれたままとする（どの組合せとも一致しないので、処理は進まない）。成果物に書かれて
いない設定（書き込みが原子的かどうか）は作らず、偽とする。 -/
def Reading.config (r : Reading) : ExecConfig :=
  if r.warehouse = "bigquery" then ⟨false, supportedDialect, supportedEngine⟩
  else ⟨false, "", r.warehouse⟩

/-- 意味: 入れ子の値 `v` に、キーの表 `table` に照らして受け付けられないものがあること。オブジェクトで
ないか、表に無いキーを持つか、意味を定めていない機能のキーが既定値以外の値を持つか、キーの値の型が表の期待と違うか、必須のキーが無い。

例: 表に無いキー `region` を持つ `target`。 -/
def Unaccepted (table : List Field) (v : Json) : Prop :=
  v.isObj = false ∨ (∃ k x, (k, x) ∈ v.fields ∧ (findField table k = none ∨
    ∃ f defaults, findField table k = some f ∧ f.cls = .feature defaults ∧
      defaults.any x.same = false)) ∨
  ∃ f ∈ table, (v.get? f.key = none ∧ f.required = true) ∨ ∃ x, v.get? f.key = some x ∧ f.shape x = false

/-- 題名: 入れ子の値に、オブジェクトでない・知らないキー・使われている機能・型の違う値・必須のキーの欠けのどれかがあれば、分類は必ず理由を挙げる

補助定理: 入れ子の値に受け付けられないもの（`Unaccepted`）があれば、その分類は空でない。

変数:
* `table` — 入れ子のオブジェクトのキーの表。例: Dataform の `target` のキーの表
* `loc` — 報告に書く場所の名前。例: `target`
* `v` — 入れ子の値。例: `{"database": …, "region": "eu"}` -/
theorem classifyObject_unaccepted (table : List Field) (loc : String) (v : Json)
    (h : Unaccepted table v) : classifyObject table loc v ≠ [] := by
  intro hnil
  unfold classifyObject at hnil
  cases ho : v.isObj with
  | false => simp [ho] at hnil
  | true =>
    simp only [ho, ↓reduceIte] at hnil
    obtain ⟨hnil, hshape⟩ := List.append_eq_nil_iff.1 hnil
    rcases h with h | ⟨k, x, hkx, h⟩ | ⟨f, hf, h⟩
    · rw [ho] at h; cases h
    · obtain ⟨f, hf, hd⟩ := classify_nil _ _ _ hnil k x hkx
      rcases h with h | ⟨f', ds, hf', hc, hany⟩
      · rw [hf] at h; cases h
      · rw [hf] at hf'
        cases hf'
        rw [hd ds hc] at hany
        cases hany
    · have h1 := List.flatMap_eq_nil_iff.1 (List.map_eq_nil_iff.1 hshape) f hf
      rcases h with ⟨h2, h3⟩ | ⟨x, h2, h3⟩ <;> simp [h2, h3] at h1

end Flowtract.Adapter

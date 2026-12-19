import Flowtract.Adapter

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
* **feature** — the key declares something that has no formal meaning. With one of the
  listed default values (the values the tool writes when the feature is not used) nothing
  is declared; with any other value the node is outside the supported range, and the key
  and its value, as written, are reported (`classify_feature`);
* a key that is in no table is **unknown**: the node (or, for an object of the artifact as
  a whole, the artifact) is outside the supported range (`classify_unknown`).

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
（既定値の一覧つき）のいずれか。 -/
inductive FieldClass where
  /-- 意味: 読み取って、読み取り結果に入れるキー。 -/
  | read
  /-- 意味: ノードが計算する内容にも、テーブルの更新のしかたにも影響しないキー。 -/
  | noEffect
  /-- 意味: 形式的な意味を定めていない機能を宣言するキー。値が `defaults` のどれかなら、その機能は
  使われていない。それ以外の値なら、対応範囲の外。 -/
  | feature (defaults : List Json)

/-- 意味: キー一つの扱いの定義。キーの名前、扱い、値の型の検査（読み取るキーについて）。 -/
structure Field where
  /-- 意味: キーの名前。例: `incrementalQuery`。 -/
  key : String
  /-- 意味: このキーの扱い。 -/
  cls : FieldClass
  /-- 意味: 値が、規則の期待する型であるかの検査。型を問わないキーでは常に真。 -/
  shape : Json → Bool := fun _ => true
  /-- 意味: このキーが必ず無ければならないかどうか。 -/
  required : Bool := false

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

/-- 意味: 入れ子の値 `v`（場所の名前 `loc`）を、オブジェクトとしてキーの表に照らす。オブジェクトで
なければ、そのこと自体を、対応範囲の外にある理由として挙げる（読み飛ばさない）。 -/
def classifyObject (table : List Field) (loc : String) (v : Json) : List (String × String) :=
  if v.isObj then classify table (loc ++ ".") v else [("not an object: " ++ loc, v.render)]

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
  exact classify_unknown table _ v k x hkx hk

/-- The defects of shape of an object, by its table: a required key that is missing, and a
key whose value has not the expected type. `at` says where, for the message.

意味: オブジェクト `obj` の形の欠陥の一覧（キーの表に照らして）。必須のキーが無い、値の型が規則の
期待と違う。こうした成果物は「使えない」とし、そのキーが無いものとして読むことはしない。
`loc` は、メッセージに書く場所。

例: `protected` の値が文字列 `"yes"` なら、`… key protected has an unexpected type`。 -/
def shapeProblems (table : List Field) (loc : String) (obj : Json) : List String :=
  table.flatMap fun f =>
    match obj.get? f.key with
    | none => if f.required then [loc ++ ": required key " ++ f.key ++ " is missing"] else []
    | some v =>
      if f.shape v then [] else [loc ++ ": key " ++ f.key ++ " has an unexpected type"]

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

/-- 意味: 名前の一部（データベース、スキーマ、テーブルの名前）として、そのまま `.` でつないで
よい文字列であること。空でなく、`.` も逆引用符も含まない。そうでない名前は、つないだときに別の
名前と区別できなくなるので、受け付けない。 -/
def partOk (s : String) : Bool :=
  s != "" && s.toList.all fun c => c != '.' && c != '`'

/-- 意味: データベース・スキーマ・テーブルの名前から作る、ノードやソースの名前。3 つを `.` で
つないだもの。例: `flowtract-fixture.mart.valid_orders`。 -/
def qualified (database schema name : String) : String := database ++ "." ++ schema ++ "." ++ name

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
  deriving Repr

/-- 意味: 成果物に書かれた実行先から決まる、SQL の方言と実行エンジン。`bigquery` なら方言は
`googlesql`、エンジンは `bigquery`。それ以外の実行先では、方言は決められないので空とし、
エンジンは書かれたままとする（どの組合せとも一致しないので、処理は進まない）。成果物に書かれて
いない設定（書き込みが原子的かどうか）は作らず、偽とする。 -/
def Reading.config (r : Reading) : ExecConfig :=
  if r.warehouse = "bigquery" then ⟨false, supportedDialect, supportedEngine⟩
  else ⟨false, "", r.warehouse⟩

/-- 意味: 入れ子の値 `v` に、キーの表 `table` に照らして受け付けられないものがあること。オブジェクトで
ないか、表に無いキーを持つか、意味を定めていない機能のキーが既定値以外の値を持つ。

例: 表に無いキー `region` を持つ `target`。 -/
def Unaccepted (table : List Field) (v : Json) : Prop :=
  v.isObj = false ∨ ∃ k x, (k, x) ∈ v.fields ∧ (findField table k = none ∨
    ∃ f defaults, findField table k = some f ∧ f.cls = .feature defaults ∧
      defaults.any x.same = false)

/-- 題名: 入れ子の値に、オブジェクトでない・知らないキー・使われている機能のどれかがあれば、分類は必ず理由を挙げる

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
    rcases h with h | ⟨k, x, hkx, h⟩
    · rw [ho] at h; cases h
    · obtain ⟨f, hf, hd⟩ := classify_nil _ _ _ hnil k x hkx
      rcases h with h | ⟨f', ds, hf', hc, hany⟩
      · rw [hf] at h; cases h
      · rw [hf] at hf'
        cases hf'
        rw [hd ds hc] at hany
        cases hany

end Flowtract.Adapter

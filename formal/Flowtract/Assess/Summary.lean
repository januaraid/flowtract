import Flowtract.Assess.Run

/-!
# Flowtract.Assess.Summary — the summary without anything of the user's

The summary of a diagnosis exists so that people can say which features stand in the way
without showing their pipeline. It is **built from a closed type, not cleaned afterwards**:
`Summary` has no field that can hold a text, `Doc` — what is printed — has no constructor
that can, and the texts come from fixed lists (`toJson_fixed`). SQL, names of projects,
datasets, tables, columns, functions and models, literals, comments, paths and messages of
the analyzer have no way in.

What it does contain: how many nodes and tables there are and which publicly known features
they use. Whether that may leave an organisation is the decision of its people, not
Flowtract's; the output says so. `--summary presence` leaves the numbers out.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Json)

/-! ## What is counted -/

/-- 意味: 1 つの機能についての件数。使っているノード、そのうち字面だけから分かったもの、妨げになって
いるノード、その妨げを依存閉包に含む最終テーブル。 -/
structure FeatureCount where
  feature : Feature
  using_ : Nat
  syntaxOnly : Nat
  blocked : Nat
  finals : Nat

/-- The summary. No field can hold a text.

意味: 診断の集計。件数と、決まった語彙の値だけからなる。 -/
structure Summary where
  framework : Cli.Framework
  /-- Whether one target was named, or the whole project was diagnosed. -/
  oneTarget : Bool
  nodes : List (NodeSort × Nat)
  externalInputs : Nat
  externalInputsWithoutSchema : Nat
  targets : List (List Class × Nat)
  finals : List (List Class × Nat)
  features : List FeatureCount
  /-- The sets of features that stand in the way of a final table, with the number of tables. -/
  blockingSets : List (List Feature × Nat)

instance : Hashable Feature := ⟨fun f => hash f.name⟩

/-- 意味: 件数を数える。 -/
def tally {α : Type} [BEq α] [Hashable α] (xs : List α) : Std.HashMap α Nat :=
  xs.foldl (fun h x => h.insert x (h.getD x 0 + 1)) ∅

/-- 意味: 区分の組み合わせごとの件数。決まった順に並べ、0 件のものは除く。 -/
def classCounts (ts : List TargetReport) : List (List Class × Nat) :=
  let rec subsets : List Class → List (List Class)
    | [] => [[]]
    | c :: cs => (subsets cs).flatMap fun s => [s, c :: s]
  (subsets Class.all).filterMap fun s =>
    match (ts.filter fun t => t.classes = s).length with
    | 0 => none
    | n => some (s, n)

/-- 意味: 集計する対象。最終テーブル。対象が指定されていれば、その対象。 -/
def summarised {sha : ByteArray → String} (b : Base sha) (r : Result) : List TargetReport :=
  if b.target.isSome then r.targets else r.targets.filter (·.final)

/-- 意味: 診断の対象が読む外部の入力テーブル。 -/
def externalInputs {sha : ByteArray → String} (b : Base sha) : List String :=
  if b.target.isSome then
    ((b.nodes.flatMap (·.declaredDeps)).filter b.project.content.external).eraseDups
  else b.project.content.sources

/-- 意味: 診断の結果を集計する。テストは、テーブルを作らないので、妨げの件数に入れない。 -/
def summarise {sha : ByteArray → String} (b : Base sha) (r : Result) : Summary :=
  let nodes := r.nodes.filter (·.sort != .test)
  let finals := summarised b r
  let used := tally (nodes.flatMap (·.used))
  let syn := tally (nodes.flatMap fun n =>
    ((n.parts.filter (·.basis == .syntaxOnly)).flatMap (·.used)).eraseDups)
  let blocked := tally (nodes.flatMap fun n => (n.obstacles.map (·.feature)).eraseDups)
  let sets := finals.map fun t => (t.obstacles.map (·.feature)).eraseDups
  let blockedFinals := tally sets.flatten
  let inputs := externalInputs b
  { framework := b.reading.extraction.framework
    oneTarget := b.target.isSome
    nodes := NodeSort.all.filterMap fun s =>
      match (r.nodes.filter (·.sort == s)).length with
      | 0 => none
      | n => some (s, n)
    externalInputs := inputs.length
    externalInputsWithoutSchema := (inputs.filter fun s => (b.project.schemas[s]?).isNone).length
    targets := classCounts r.targets
    finals := classCounts finals
    features := Feature.all.filterMap fun f =>
      let c : FeatureCount := ⟨f, used.getD f 0, syn.getD f 0, blocked.getD f 0, blockedFinals.getD f 0⟩
      if c.using_ + c.blocked + c.finals = 0 then none else some c
    blockingSets :=
      let ordered := (sets.filter (!·.isEmpty)).map fun s => Feature.all.filter s.contains
      let counted := ordered.eraseDups.map fun s => (s, (ordered.filter (· == s)).length)
      counted.mergeSort fun x y => y.2 ≤ x.2 }

/-! ## What is printed -/

/-- 意味: 出力に現れる決まった文字（項目の名前と、決まった文）。 -/
inductive Label where
  | schema | schemaValue | message | messageText | decision | decisionText
  | verification | none_ | framework | dataform | dbt | scope | wholeProject | oneTarget
  | nodes | kind | count | externalInputs | total | withoutSchema
  | tables | finalTables | classes
  | features | feature | inSql | class_ | nodesUsing | nodesUsingSyntaxOnly | nodesBlocked | finalTablesBlocked
  | blockingSets | present | blocking
  deriving DecidableEq

def Label.all : List Label :=
  [.schema, .schemaValue, .message, .messageText, .decision, .decisionText, .verification, .none_,
    .framework, .dataform, .dbt, .scope, .wholeProject, .oneTarget, .nodes, .kind, .count, .externalInputs,
    .total, .withoutSchema, .tables, .finalTables, .classes, .features, .feature, .inSql, .class_,
    .nodesUsing, .nodesUsingSyntaxOnly, .nodesBlocked, .finalTablesBlocked, .blockingSets, .present, .blocking]

theorem Label.mem_all (l : Label) : l ∈ Label.all := by cases l <;> decide

def Label.text : Label → String
  | .schema => "schema"
  | .schemaValue => "flowtract-assess-summary/1"
  | .message => "message"
  | .messageText =>
    "SUMMARY OF A DIAGNOSIS; NOTHING WAS VERIFIED. \"within the technical range\" means that the conversion into the formal model delivers; it does not mean that a requirement can be proved."
  | .decision => "decision"
  | .decisionText =>
    "This summary is built from a fixed vocabulary and numbers only: no SQL, name, literal, comment, path or message can be in it. Whether it may leave your organisation is decided by you, not by Flowtract."
  | .verification => "verification"
  | .none_ => "none"
  | .framework => "framework"
  | .dataform => "dataform"
  | .dbt => "dbt"
  | .scope => "scope"
  | .wholeProject => "whole project"
  | .oneTarget => "one target with its dependency closure"
  | .nodes => "nodes"
  | .kind => "kind"
  | .count => "count"
  | .externalInputs => "externalInputs"
  | .total => "total"
  | .withoutSchema => "withoutSchema"
  | .tables => "tables"
  | .finalTables => "finalTables"
  | .classes => "classes"
  | .features => "features"
  | .feature => "feature"
  | .inSql => "inSql"
  | .class_ => "class"
  | .nodesUsing => "nodesUsing"
  | .nodesUsingSyntaxOnly => "nodesUsingFromSyntaxOnly"
  | .nodesBlocked => "nodesBlocked"
  | .finalTablesBlocked => "finalTablesBlocked"
  | .blockingSets => "blockingSets"
  | .present => "present"
  | .blocking => "blocking"

/-- One text of the output. Closed: no constructor carries a text.

意味: 出力に現れる文字 1 つ。どの構成子も文字を持たない。 -/
inductive Atom where
  | label (l : Label)
  | feature (f : Feature)
  /-- The words of SQL for a feature; empty where the fixed table has none. -/
  | inSql (f : Feature)
  | sort (s : NodeSort)
  | cls (c : Class)

def Atom.text : Atom → String
  | .label l => l.text
  | .feature f => f.name
  | .inSql f => f.words.getD ""
  | .sort s => s.name
  | .cls c => c.name

/-- The whole output of a summary, before it is written as JSON or as text.

意味: 集計の出力の全体。文字は `Atom` だけ、数は自然数だけ。 -/
inductive Doc where
  | text (a : Atom)
  | count (n : Nat)
  | flag (b : Bool)
  | arr (items : List Doc)
  | obj (fields : List (Label × Doc))

/-- 意味: 集計の出力。`presence` のときは、機能の有無だけで、件数を一つも持たない。 -/
def Summary.doc (s : Summary) (form : Cli.SummaryForm) : Doc :=
  let l (x : Label) : Doc := .text (.label x)
  let feature (f : Feature) : List (Label × Doc) :=
    [(.feature, .text (.feature f))] ++ (if f.words.isSome then [(.inSql, .text (.inSql f))] else [])
  -- the class is that of an obstacle: a feature that stands in no way has none
  let cls (c : FeatureCount) : List (Label × Doc) :=
    if 0 < c.blocked + c.finals then [(.class_, .text (.cls c.feature.cls))] else []
  let head : List (Label × Doc) :=
    [(.schema, l .schemaValue), (.message, l .messageText), (.decision, l .decisionText),
      (.verification, l .none_),
      (.framework, l (match s.framework with | .dataform => .dataform | .dbt => .dbt))]
  match form with
  | .presence =>
    .obj (head ++ [(.features, .arr (s.features.map fun c =>
      .obj (feature c.feature ++ cls c ++ [(.blocking, .flag (0 < c.blocked + c.finals))])))])
  | .counts =>
    let classes (xs : List (List Class × Nat)) : Doc := .arr (xs.map fun x =>
      .obj [(.classes, .arr (x.1.map fun c => .text (.cls c))), (.count, .count x.2)])
    .obj (head ++
      [(.scope, l (if s.oneTarget then .oneTarget else .wholeProject)),
        (.nodes, .arr (s.nodes.map fun x => .obj [(.kind, .text (.sort x.1)), (.count, .count x.2)])),
        (.externalInputs, .obj [(.total, .count s.externalInputs), (.withoutSchema, .count s.externalInputsWithoutSchema)]),
        (.tables, classes s.targets), (.finalTables, classes s.finals),
        (.features, .arr (s.features.map fun c => .obj (feature c.feature ++ cls c ++
          [(.nodesUsing, .count c.using_), (.nodesUsingSyntaxOnly, .count c.syntaxOnly),
            (.nodesBlocked, .count c.blocked), (.finalTablesBlocked, .count c.finals)]))),
        (.blockingSets, .arr (s.blockingSets.map fun x =>
          .obj [(.features, .arr (x.1.map fun f => .text (.feature f))), (.finalTables, .count x.2)]))])

mutual
/-- 意味: 出力を JSON の値にする。 -/
def Doc.toJson : Doc → Json
  | .text a => .str a.text
  | .count n => .num (toString n)
  | .flag b => .bool b
  | .arr xs => .arr (Doc.listJson xs)
  | .obj fs => .obj (Doc.fieldsJson fs)
def Doc.listJson : List Doc → List Json
  | [] => []
  | x :: xs => x.toJson :: Doc.listJson xs
def Doc.fieldsJson : List (Label × Doc) → List (String × Json)
  | [] => []
  | (l, d) :: rest => (l.text, d.toJson) :: Doc.fieldsJson rest
end

/-- 意味: 文字だけの並びを、1 行に書いたもの。文字でないものがあれば「なし」。 -/
def Doc.words? : List Doc → Option (List String)
  | [] => some []
  | .text a :: xs => (Doc.words? xs).map (a.text :: ·)
  | _ :: _ => none

mutual
/-- 意味: 出力を、字下げした文字にする。 -/
def Doc.lines (indent : String) : Doc → List String
  | .text a => [indent ++ a.text]
  | .count n => [indent ++ toString n]
  | .flag b => [indent ++ toString b]
  | .arr xs => match Doc.words? xs with
    | some ws => [indent ++ " + ".intercalate ws]
    | none => Doc.itemLines indent xs
  | .obj fs => Doc.fieldLines indent fs
def Doc.itemLines (indent : String) : List Doc → List String
  | [] => []
  | x :: xs =>
    (match x with
     | .obj ((_, d) :: rest) =>
       -- the first member of an entry is its name
       d.lines (indent ++ "- ") ++ Doc.fieldLines (indent ++ "    ") rest
     | d => d.lines (indent ++ "- ")) ++ Doc.itemLines indent xs
def Doc.fieldLines (indent : String) : List (Label × Doc) → List String
  | [] => []
  | (l, d) :: rest =>
    (match d with
     | .text a => [indent ++ l.text ++ ": " ++ a.text]
     | .count n => [indent ++ l.text ++ ": " ++ toString n]
     | .flag b => [indent ++ l.text ++ ": " ++ toString b]
     | .arr xs => match Doc.words? xs with
       | some ws => [indent ++ l.text ++ ": " ++ " + ".intercalate ws]
       | none => (indent ++ l.text ++ ":") :: Doc.itemLines (indent ++ "  ") xs
     | .obj fs => (indent ++ l.text ++ ":") :: Doc.fieldLines (indent ++ "  ") fs) ++ Doc.fieldLines indent rest
end

/-- 意味: 集計に現れうる文字の全体。パイプラインに依らない、決まった一覧。 -/
def fixedTexts : List String :=
  Label.all.map Label.text ++ Feature.all.map Feature.name ++
    Feature.all.map (fun f => f.words.getD "") ++ NodeSort.all.map NodeSort.name ++ Class.all.map Class.name

/-- Every text of a JSON value — keys and strings — is one of the fixed texts, and every number
is a natural number.

意味: JSON の値の文字（キーと文字列）がどれも決まった一覧にあり、数がどれも自然数であること。 -/
inductive FixedJson : Json → Prop where
  | str {s : String} (h : s ∈ fixedTexts) : FixedJson (.str s)
  | num (n : Nat) : FixedJson (.num (toString n))
  | bool (b : Bool) : FixedJson (.bool b)
  | arr {xs : List Json} (h : ∀ x ∈ xs, FixedJson x) : FixedJson (.arr xs)
  | obj {fs : List (String × Json)} (hk : ∀ f ∈ fs, f.1 ∈ fixedTexts)
      (h : ∀ f ∈ fs, FixedJson f.2) : FixedJson (.obj fs)

theorem Label.text_fixed (l : Label) : l.text ∈ fixedTexts := by
  unfold fixedTexts
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨l, l.mem_all, rfl⟩)))

theorem Atom.text_fixed (a : Atom) : a.text ∈ fixedTexts := by
  cases a with
  | label l => exact l.text_fixed
  | feature f =>
    unfold fixedTexts
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨f, f.mem_all, rfl⟩)))
  | inSql f =>
    unfold fixedTexts
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨f, f.mem_all, rfl⟩))
  | sort s =>
    unfold fixedTexts
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨s, s.mem_all, rfl⟩)
  | cls c =>
    unfold fixedTexts
    simp only [List.mem_append, List.mem_map]
    exact Or.inr ⟨c, c.mem_all, rfl⟩

theorem keys_fixed : ∀ (fs : List (Label × Doc)), ∀ f ∈ Doc.fieldsJson fs, f.1 ∈ fixedTexts
  | [], _, h => by cases h
  | (l, d) :: rest, f, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact l.text_fixed
    · exact keys_fixed rest f h

mutual
/-- 題名: 集計に現れる文字は、どれもパイプラインに依らない決まった一覧の中にある

**The summary contains nothing of the user's.** Every key and every string of the document is
in `fixedTexts`, a list that does not depend on the pipeline, and every number is a count.
So no SQL text, no name, no literal, no comment, no path and no message of the analyzer is in
it, whatever the pipeline contains.

変数:
* `d` — 出力。例: あるプロジェクトの診断の集計 -/
theorem toJson_fixed : ∀ d : Doc, FixedJson d.toJson
  | .text a => .str a.text_fixed
  | .count n => .num n
  | .flag b => .bool b
  | .arr xs => .arr (listJson_fixed xs)
  | .obj fs => .obj (keys_fixed fs) (fieldsJson_fixed fs)
theorem listJson_fixed : ∀ (xs : List Doc), ∀ x ∈ Doc.listJson xs, FixedJson x
  | [], _, h => by cases h
  | d :: ds, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact toJson_fixed d
    · exact listJson_fixed ds x h
theorem fieldsJson_fixed : ∀ (fs : List (Label × Doc)), ∀ f ∈ Doc.fieldsJson fs,
    FixedJson f.2
  | [], _, h => by cases h
  | (l, d) :: rest, f, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact toJson_fixed d
    · exact fieldsJson_fixed rest f h
end

mutual
/-- 意味: 出力に件数が一つも無いこと。 -/
def Doc.countFree : Doc → Bool
  | .count _ => false
  | .text _ | .flag _ => true
  | .arr xs => Doc.listFree xs
  | .obj fs => Doc.fieldsFree fs
def Doc.listFree : List Doc → Bool
  | [] => true
  | x :: xs => x.countFree && Doc.listFree xs
def Doc.fieldsFree : List (Label × Doc) → Bool
  | [] => true
  | (_, d) :: rest => d.countFree && Doc.fieldsFree rest
end

/-- 題名: 有無だけの集計には、件数が一つも無い

変数:
* `s` — 集計 -/
theorem presence_countFree (s : Summary) : (s.doc .presence).countFree = true := by
  have h : ∀ cs : List FeatureCount, Doc.listFree (cs.map fun c =>
      .obj ([(Label.feature, Doc.text (.feature c.feature))] ++
        (if c.feature.words.isSome then [(Label.inSql, Doc.text (.inSql c.feature))] else []) ++
        (if 0 < c.blocked + c.finals then [(Label.class_, Doc.text (.cls c.feature.cls))] else []) ++ [(Label.blocking, .flag (0 < c.blocked + c.finals))])) = true := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.map_cons, Doc.listFree, ih, Bool.and_true]
      cases hw : c.feature.words <;> by_cases hb : 0 < c.blocked + c.finals <;> simp [hb] <;> rfl
  unfold Summary.doc
  simp only [List.cons_append, List.nil_append, Doc.countFree, Doc.fieldsFree, Bool.true_and, Bool.and_true]
  exact h s.features

end Flowtract.Assess

import Flowtract.Assess.Summary

/-!
# Flowtract.Assess.Overview — the whole picture first, and what to do next

A diagnosis lists every obstacle. A reader first wants to know something else: of how many final
tables is what known, and what can be done now. Both are computed here from the diagnosis; no
priority is proposed, and nothing is guessed.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Json)

/-! ## Each table counted once -/

/-- Where a table stands, for the counts at the top: exactly one of these, while the classes of a
table can be several.

意味: 冒頭の件数のための、テーブルの位置づけ。区分はいくつも当てはまりうるが、位置づけは 1 つに決まる。 -/
inductive Standing where
  | within
  | outside
  | defective
  | undetermined
  | needsDefinition
  deriving DecidableEq, Repr

def Standing.all : List Standing := [.within, .needsDefinition, .outside, .undetermined, .defective]

/-- 題名: 位置づけの一覧には、どの位置づけも載っている -/
theorem Standing.mem_all (s : Standing) : s ∈ Standing.all := by cases s <;> decide

/-- 意味: 区分から位置づけを決める。対応していない機能が 1 つでも見つかっていれば、ほかに分からないことがあっても
「範囲外」。欠陥と情報の不足は、「追加の定義が必要」より先に見る。それらが残るうちは、定義だけで範囲に入るとは言えないからである。 -/
def standing (cs : List Class) : Standing :=
  if cs.contains .inRange then .within
  else if cs.contains .unsupported then .outside
  else if cs.contains .defectiveInput then .defective
  else if cs.contains .undetermined then .undetermined
  else .needsDefinition

def Standing.word : Standing → String
  | .within => "within"
  | .outside => "outside"
  | .defective => "defectiveInput"
  | .undetermined => "undetermined"
  | .needsDefinition => "needsDefinition"

def Standing.text : Standing → String
  | .within => "within the range: the SQL can be converted (nothing is proved by this)"
  | .needsDefinition => "within the range only after an external contract is declared for a function or a model"
  | .outside => "outside the range: a feature this version does not support was found (information can be missing besides)"
  | .undetermined => "cannot be determined yet: information is missing, or the SQL could not be analysed; no unsupported feature was found so far"
  | .defective => "not judged: the compiled project has a defect there"

/-- 意味: 位置づけが `s` である対象の数。 -/
def standingCount (ts : List TargetReport) (s : Standing) : Nat :=
  (ts.filter fun t => standing t.classes == s).length

/-- 題名: 位置づけごとの件数を足すと、対象の数にちょうど等しい。二重に数えられる対象も、抜ける対象も無い

**The counts at the top add up**: every table is in exactly one of them.

変数:
* `ts` — 数える対象。例: 最終テーブルのすべて -/
theorem standingCount_total (ts : List TargetReport) :
    (Standing.all.map (standingCount ts)).sum = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [Standing.all, standingCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.filter_cons, List.length_cons] at ih ⊢
    cases standing t.classes <;> simp <;> omega

/-- 題名: 冒頭で「範囲内」に数えられるのは、区分が「範囲内」の対象だけである

変数:
* `t` — 診断の対象 -/
theorem standing_within (t : TargetReport) : standing t.classes = .within ↔ .inRange ∈ t.classes := by
  unfold standing
  constructor
  · intro h
    split at h
    · rename_i hc
      simpa using hc
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
  · intro h
    simp [h]

/-! ## What to do next -/

/-- 意味: 名前が、問い合わせの文にそのまま書いてよい文字だけからなるか。成果物の名前は信頼できない入力なので、
それ以外の文字を含む名前を、実行される文に入れない。 -/
def plainName (s : String) : Bool :=
  !s.isEmpty && s.toList.all fun c => c.isAlphanum || c == '_' || c == '-'

/-- 意味: テーブルの完全な名前を、データセットとテーブルの名前に分ける。使ってよい文字だけの 3 つの部分でなければ「なし」。 -/
def datasetOf (table : String) : Option (String × String) :=
  match table.splitOn "." with
  | [p, d, t] => if plainName p && plainName d && plainName t then some (p ++ "." ++ d, t) else none
  | _ => none

/-- The statement that asks for the columns of the given tables; none if no name can be written
into it. It reads `INFORMATION_SCHEMA.COLUMNS` only, no row of a table.

意味: 挙げたテーブルの列を、`INFORMATION_SCHEMA.COLUMNS` から取り出す問い合わせの行。テーブルの行は読まない。名前を書ける
テーブルが無ければ空。Flowtract はこれを表示するだけで、実行しない。 -/
def metadataQuery (tables : List String) : List String :=
  let known := tables.filterMap datasetOf
  let sets := (known.map (·.1)).eraseDups
  sets.zipIdx.flatMap fun (d, k) =>
    (if k = 0 then [] else ["UNION ALL"]) ++
      ["SELECT table_catalog, table_schema, table_name, column_name, ordinal_position, is_nullable, data_type, collation_name",
       "FROM `" ++ d ++ ".INFORMATION_SCHEMA.COLUMNS`",
       "WHERE table_name IN (" ++ ", ".intercalate ((known.filter (·.1 == d)).map fun x => "'" ++ x.2 ++ "'") ++ ")"]

/-- A step the reader can take now.

意味: 診断の結果から決まる、次にできること。順序は優先順位ではなく、先に済ませないと次が分からない順である。 -/
inductive NextStep where
  /-- Nodes of the compiled project have a defect. -/
  | repair (nodes : List String)
  /-- Compile results of incremental models are missing. -/
  | compileResults (nodes : List String)
  /-- The columns of these external input tables are not known. -/
  | metadata (tables : List String)
  /-- Tables the SQL reads without the project declaring them. -/
  | declareSource (nodes : List String)
  | contract (nodes : List String)
  | unsupported (nodes : List String)
  | formalize (tables : List String)

def NextStep.word : NextStep → String
  | .repair _ => "repairProject"
  | .compileResults _ => "addCompileResults"
  | .metadata _ => "getMetadata"
  | .declareSource _ => "declareSource"
  | .contract _ => "declareContract"
  | .unsupported _ => "reportUnsupported"
  | .formalize _ => "canFormalize"

def NextStep.names : NextStep → List String
  | .repair ns | .compileResults ns | .metadata ns | .declareSource ns | .contract ns | .unsupported ns | .formalize ns => ns

def NextStep.text : NextStep → String
  | .repair _ => "The compiled project has nodes with a defect. Show them to the user; after the repair, compile again. Until then translate and verify refuse the whole project."
  | .compileResults _ => "These incremental models need the other compile results of dbt (--compiled-incremental, --compiled-full-refresh)."
  | .metadata _ => "The columns of these external input tables are not known. The conversion needs them for every declared dependency, and the SQL that reads such a table could not be analysed. With the user's permission, get their metadata (names and types of columns, no rows) and run the same command with --metadata <file>. This can settle what is not determined yet; a table counted as outside the range has a feature that metadata does not make supported."
  | .declareSource _ => "The SQL of these nodes reads a table that is neither built nor declared by the project. The details of the node name it; ask the user whether the declaration is missing."
  | .contract _ => "These nodes call a function or a model whose meaning is not known to Flowtract. What is known of each call is listed under contractsNeeded of the JSON form. Find out with the user, and from the documentation, what may be relied on; it is declared as an external contract in the Lean project (flowtract describe, rule contractSaysWhatIsKnown)."
  | .unsupported _ => "These nodes use a feature this version does not support; the details of each node say which. Report it. Do not rewrite the SQL only to get past it."
  | .formalize _ => "For these final tables requirements can be written now: flowtract init, then flowtract instruct --task formalize. Whether a requirement can be proved is not known yet."

/-- 意味: ノード自身の妨げか、対象の閉包の全体についての妨げに、`p` に当てはまるものがあるノードの名前。 -/
def nodesWhere (r : Result) (p : Obstacle → Bool) : List String :=
  ((r.nodes.filter fun n => n.counted.any p).map (·.name) ++ (r.targets.filter fun t => t.own.any p).map (·.name)).eraseDups

/-- 意味: 次にできることの一覧。当てはまるものだけを挙げる。未対応の機能も使うノードには、契約を求めない。契約だけでは範囲に入らないからである。 -/
def nextSteps {sha : ByteArray → String} (b : Base sha) (r : Result) : List NextStep :=
  let matter (ms : List Matter) (o : Obstacle) : Bool := ms.any fun m => o.feature == .matter m
  let unsupported := nodesWhere r (·.cls == .unsupported)
  [NextStep.repair (nodesWhere r fun o => o.cls == .defectiveInput && !matter [.defectiveDependency] o),
    .compileResults (nodesWhere r (matter [.missingCompileResult])),
    .metadata (withoutSchema b r),
    .declareSource (nodesWhere r (matter [.unknownTable])),
    .contract ((nodesWhere r (·.cls == .additionalDefinition)).filter fun n => !unsupported.contains n),
    .unsupported unsupported,
    .formalize (((summarised b r).filter (·.classes.contains .inRange)).map (·.name))].filter (!·.names.isEmpty)

/-- 題名: クエリが読むか依存先に宣言されているのに、スキーマの分からない外部の入力テーブルがあれば、そのすべての名前を挙げて、メタデータを求める手順が示される

**A missing schema always leads to a next step that names it.**

変数:
* `s` — テーブルの完全な名前。例: `my-project.raw.orders` -/
theorem missing_schema_asked {sha : ByteArray → String} (b : Base sha) (r : Result) (s : String) :
    s ∈ withoutSchema b r ↔ ∃ x ∈ nextSteps b r, ∃ ts, x = .metadata ts ∧ s ∈ ts := by
  constructor
  · intro h
    refine ⟨.metadata (withoutSchema b r), ?_, _, rfl, h⟩
    refine List.mem_filter.2 ⟨by simp, ?_⟩
    have : withoutSchema b r ≠ [] := List.ne_nil_of_mem h
    simpa [NextStep.names] using this
  · rintro ⟨x, hx, ts, rfl, hs⟩
    have := (List.mem_filter.1 hx).1
    simp only [List.mem_cons, reduceCtorEq, NextStep.metadata.injEq, false_or, List.not_mem_nil, or_false] at this
    exact this ▸ hs

/-! ## As a document and as text -/

def overviewJson (total : List TargetReport) : Json :=
  .obj (("total", Translate.nat total.length) ::
    Standing.all.map fun s => (s.word, Translate.nat (standingCount total s)))

def nextJson (x : NextStep) : Json :=
  .obj [("step", .str x.word), ("text", .str x.text), ("names", Translate.strs x.names)]

end Flowtract.Assess

import Flowtract.Assess.Defects
import Flowtract.Assess.Rests
import Flowtract.Assess.Roots
import Std.Data.HashSet

/-!
# Flowtract.Assess.Run — the operation `assess`

What the executable runs, in the order in which it runs it:

1. `invocation` and `proceed?`: the judgement of the command line and the limits of the run;
2. `begin`: the artifacts are read by the rules of `read`, the analyzer is compared with the
   pinned one, the schemas of the external input tables are taken from the Lean declarations
   (if a project is named) and from the metadata (if given). Input that is unusable as a whole
   ends the run (3); nodes with a defect are set apart and reported (`Flowtract.Assess.Defects`);
3. `Session`: the requests for the analyzer, round by round, and the diagnosis of every node
   (`Flowtract.Assess.Diagnosis`);
4. `result`: the diagnosis of every target. The verdict "within the range" is given
   only if the conversion of `translate` delivers for this very target, on the answers the diagnosis
   was made from (`inRange_translates`).

A diagnosis that was made is delivered with exit code 0, whatever it says; it verifies nothing.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (Content RawNode Json ReadInput)
open Flowtract.Translate (M Stop StepInput Final)

/-! ## The command line -/

/-- 意味: コマンドラインの判定。誤りは呼び出し方の誤り（2）。解析器に固定したメモリの上限より小さい
メモリの上限は、`translate` と同じく、使えない入力（3）として断る。 -/
def invocation (options : List (String × String)) : M Cli.Invocation :=
  match Cli.parse ⟨Cli.Operation.assess.name, options⟩ with
  | .error (.notApplicable o) =>
    .error (.stopped (.usage (.notApplicable o)) ("option --" ++ o.name ++ " cannot be used with assess"))
  | .error e => .error (.stopped (.usage e) (Translate.usageMessage e))
  | .ok inv =>
    if inv.limits.memoryMegabytes * Translate.megabyte < GoogleSql.Analyzer.pinnedRuntime.memoryLimit then
      Translate.stopInput ("option --" ++ Cli.Opt.memoryLimit.name ++ " " ++
        toString inv.limits.memoryMegabytes ++ " is below the fixed memory of the analyzer (" ++
        toString (GoogleSql.Analyzer.pinnedRuntime.memoryLimit / Translate.megabyte) ++
        " megabytes), which this version cannot lower: the limit cannot be applied")
    else .ok inv

/-- 意味: 資源の上限で止めた診断の終わり。終了コード 5。診断は何も出さない。 -/
def interruptedFinal (limits : Cli.Limits) (k : Cli.LimitKind) (seen : Cli.LimitSeen := .stopped) : Final :=
  ⟨Cli.exitCode (.interrupted k), "",
    Cli.limitText limits k seen ++
      "; no diagnosis was delivered. This is a technical interruption, not a result about the pipeline.\n", none⟩

/-- 意味: 終わり方 1 つを、終了コードと出力の文字にする。`readMessage` は、`read` の答えを述べる文
（`read` と `translate` が使うもの）。 -/
def stopFinal (readMessage : Adapter.Answer → String) (s : Stop) : Final :=
  match s with
  | .need _ _ => ⟨5, "", "failure of the tool: a request without a session\n", none⟩
  | s => (s.output.final? readMessage).getD ⟨5, "", "failure of the tool: an end without an answer\n", none⟩

/-- 意味: コマンドラインだけの判定と、実行の上限。 -/
def proceed? (readMessage : Adapter.Answer → String) (options : List (String × String)) : Except Final Translate.Proceed :=
  match invocation options with
  | .error s => .error (stopFinal readMessage s)
  | .ok inv =>
    .ok ⟨inv.limits, interruptedFinal inv.limits .time, interruptedFinal inv.limits .memory,
      interruptedFinal inv.limits .memory .buildFailed⟩

/-! ## The beginning -/

/-- What the shell hands over.

意味: シェルが渡すもの。打たれたままのオプション、成果物の内容、プロジェクトが宣言したスキーマの、定数の名前と
文書とその識別値（`--project` があるとき）、外部の処理の契約の、定数の名前と文書とその識別値（あるとき）、メタデータの値（`--metadata` があるとき。JSON として読めなければ、
その理由）、解析器の束と記述子集合。 -/
structure Input where
  options : List (String × String)
  read : ReadInput
  declared : Option (String × Json × String)
  contracts : Option (String × Json × String) := none
  metadata : Option (Except String Json)
  /-- `Project.collecting`. -/
  collects : Bool := false
  bundle : Translate.Bundle
  descriptor : ByteArray

/-- 意味: 対象 `target` についての `translate` の呼び出しのオプション。`--project` は、スキーマの
宣言の場所であり、変換の判定には使われない。指定が無ければ `.` とする。 -/
def translateOptions (inv : Cli.Invocation) (target : String) : List (String × String) :=
  [Cli.Opt.framework, .dialect, .engine, .compiled, .compiledIncremental, .compiledFullRefresh].filterMap
      (fun o => (inv.get o).map (o.name, ·)) ++
    [(Cli.Opt.project.name, (inv.get .project).getD "."), (Cli.Opt.target.name, target),
      (Cli.Opt.format.name, "json")]

/-- Where the schemas came from.

意味: 入力テーブルのスキーマの出所と、使わなかったメタデータ。 -/
structure SchemaUse where
  declared : List String := []
  metadata : List String := []
  /-- Entries of the metadata that could not be used, with the reason. -/
  refused : List (String × String) := []
  /-- Tables of the metadata that are neither nodes nor declared inputs. Where the SQL reads one all the same, its columns are used to look further (`known`). -/
  unrelated : List String := []
  /-- Tables of the metadata, used or not, of which the collation of a column is not known. -/
  collationUnknown : List String := []
  /-- What the metadata of a table say and its columns do not show (`Schema.notesOfTable`). -/
  notes : List (String × String) := []

/-- 意味: 欠陥のあるノードを除いた読み取り。欠陥が無ければ、読み取りそのもの。成果物が使えない理由のうち、
除いたノードの空の SQL についてのもの（`emptySqlMessages`）も除く。 -/
def withoutDefects (i : ReadInput) (r : Adapter.Reading) : Adapter.Reading :=
  let parts := split r.extraction.content
  if parts.defective.isEmpty then r
  else { r with
    extraction := { r.extraction with content := parts.healthy }
    malformed := if r.malformed.isEmpty then [] else r.malformed.filter fun m => !(emptySqlMessages i).contains m }

/-- 意味: 名前 `x` のノードと、宣言された依存をたどって着けるノードの全体（成果物の順）。循環や、
存在しない依存先があってもよい。 -/
def reachableNodes (t : Nodes) (e : Content) (x : String) : List String :=
  let fuel := (e.nodes.map fun n => n.declaredDeps.length + 1).sum + 1
  let seen := reachable (fun n => ((t.look n).map (·.declaredDeps)).getD []) fuel [x] ∅
  e.names.eraseDups.filter seen.contains

/-- What a run knows before it asks the analyzer anything.

意味: 解析器に聞く前に決まるもの。呼び出し、`translate` への引き渡しのひな形（対象と答えが空のもの）、
成果物の読み取り、欠陥のあるノードを除いた読み取り、それについて対象によらない共通の部分、診断の対象、
診断するノード（依存の順）、欠陥のあるノードの診断、すべてのノード、指定された対象。 -/
structure Base (sha : ByteArray → String) where
  inv : Cli.Invocation
  template : StepInput
  unsearched : template.made = []
  wantInc : Bool
  wantFr : Bool
  reading : Adapter.Reading
  recognised : Adapter.recognise template.read wantInc wantFr = .ok reading
  /-- The reading without the nodes that were set apart. -/
  healthy : Adapter.Reading
  healthy_eq : healthy = withoutDefects template.read reading
  shared : Shared
  shared_eq : shared = Shared.build sha template (.ok healthy)
  project : Project
  descriptors_eq : shared.descriptors = .ok project.descriptors
  nodes : List RawNode
  /-- The reports of the nodes that were set apart. -/
  defective : List NodeReport
  /-- Their queries were not given to the analyzer. -/
  defective_unexamined : ∀ r ∈ defective, r.examined = false
  /-- Every node of the artifact, by its name. -/
  given : Nodes
  given_eq : (Nodes.of reading.extraction.content = (given))
  target : Option String
  schemaUse : SchemaUse
  /-- Every node of the artifact is to be reported: each one, or each one the named target reaches. -/
  covers : ∀ n ∈ reading.extraction.content.nodes,
    (∀ t, target = some t → n.name ∈ reachableNodes given reading.extraction.content t) →
      n.name ∈ nodes.map (·.name) ∨ n.name ∈ defective.map (·.name)

/-- 意味: 読み取った内容の全体（欠陥のあるノードも含む）。 -/
def Base.content {sha : ByteArray → String} (b : Base sha) : Content := b.reading.extraction.content

/-- 意味: 名前 `x` のノードが、ビューの前後の文だけのノードなら、そのビューの名前。 -/
def Base.sentFor {sha : ByteArray → String} (b : Base sha) (x : String) : Option String := (b.given.look x).bind (·.sentFor)

/-- 意味: 名前 `x` のノードについて示す名前。ビューの前後の文だけのノードなら、ビューの名前。 -/
def Base.shown {sha : ByteArray → String} (b : Base sha) (x : String) : String := (b.sentFor x).getD x

/-- 意味: ノードの診断の並びのうち、ビューの前後の文だけのノードのものを、そのビューの診断にまとめたもの。ビューの診断が並びに無ければ、そのままにする。 -/
def joinSent (sentFor : String → Option String) (rs : List NodeReport) : List NodeReport :=
  let sent := rs.filterMap fun r => (sentFor r.name).map (·, r)
  if sent.isEmpty then rs else
  let views := Lookup.setOf ((rs.filter fun r => (sentFor r.name).isNone).map (·.name))
  (rs.filter fun r => !(sentFor r.name).any views.contains).map fun r =>
    if (sentFor r.name).isSome then r else r.withSent ((sent.filter (·.1 == r.name)).map (·.2))

/-- 題名: ビューの前後の文だけのノードの診断をビューの診断にまとめても、どのノードの診断も、同じ名前か、そのビューの名前で残り、妨げは 1 つも失われない

変数:
* `sentFor` — ノードの名前から、そのノードが前後の文だけを持つビューの名前。ほかのノードでは無い
* `rs` — ノードの診断の並び
* `r` — その 1 つ -/
theorem joinSent_keeps {sentFor : String → Option String} {rs : List NodeReport} {r : NodeReport} (h : r ∈ rs) :
    ∃ x ∈ joinSent sentFor rs, (x.name = r.name ∨ sentFor r.name = some x.name) ∧ ∀ o ∈ r.obstacles, o ∈ x.obstacles := by
  have hname : ∀ (r : NodeReport) ss, (r.withSent ss).name = r.name := fun r ss => by unfold NodeReport.withSent; split <;> rfl
  unfold joinSent
  dsimp only
  split
  · exact ⟨r, h, .inl rfl, fun _ h => h⟩
  cases hs : sentFor r.name with
  | none =>
    refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨h, by rw [hs]; rfl⟩), .inl ?_, fun o ho => ?_⟩
    · rw [hs]; exact hname _ _
    · rw [hs]; exact withSent_obstacles (.inl ho)
  | some v =>
    by_cases hv : v ∈ (rs.filter fun r => (sentFor r.name).isNone).map (·.name)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      obtain ⟨hw, hn⟩ := List.mem_filter.1 hw
      have hn : sentFor w.name = none := by simpa using hn
      refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hw, by rw [hn]; rfl⟩), .inr ?_, fun o ho => ?_⟩
      · rw [hn]; exact congrArg some (hname _ _).symm
      · rw [hn]
        exact withSent_obstacles (.inr ⟨r, List.mem_map.2 ⟨(w.name, r), List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨r, h, by rw [hs]; rfl⟩, by simp⟩, rfl⟩, ho⟩)
    · refine ⟨r, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨h, ?_⟩, by rw [hs]; rfl⟩, .inl rfl, fun _ h => h⟩
      rw [hs]
      simpa [Lookup.setOf_contains] using hv

/-- 意味: まとめた診断でも、仮の列で調べたという妨げは失われない。まとめた診断が読むテーブルは、もとの診断のどれかが読む。 -/
theorem joinSent_tells {sentFor : String → Option String} {rs : List NodeReport} (h : ∀ u ∈ rs, ∀ v ∈ rs, Tells u v) {u v : NodeReport}
    (hu : u ∈ joinSent sentFor rs) (hv : v ∈ joinSent sentFor rs) : Tells u v := by
  unfold joinSent at hu hv
  dsimp only at hu hv
  split at hu
  · rename_i he; rw [ite_eq_left he] at hv; exact h u hu v hv
  rename_i he
  rw [ite_eq_right he] at hv
  have same : ∀ (r : NodeReport) ss, (r.withSent ss).name = r.name ∧ (r.withSent ss).fromMetadata = r.fromMetadata ∧ (r.withSent ss).rests = r.rests := fun r ss => by
    unfold NodeReport.withSent; split <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  have hb := (List.mem_filter.1 hb).1
  have ha := (List.mem_filter.1 ha).1
  have hb' : ∀ w ss, Tells w b → Tells w (if (sentFor b.name).isSome then b else b.withSent ss) := fun w ss t => by
    split
    · exact t
    · intro x y z
      rw [(same b _).2.1, (same b _).2.2] at y
      rw [(same b _).1] at z ⊢
      exact t x y z
  refine hb' _ _ ?_
  split
  · exact h a ha b hb
  intro hx hm ht
  generalize hs : (List.map (fun x : String × NodeReport => x.2) _) = ss at hx ht ⊢
  have hin : ∀ s ∈ ss, s ∈ rs := fun s hm => by
    subst hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    obtain ⟨q, hq, hp⟩ := List.mem_filterMap.1 (List.mem_filter.1 hp).1
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact hq
  have hx : a.examined = true ∧ ∀ s ∈ ss, s.examined = true := by
    unfold NodeReport.withSent at hx
    split at hx
    · rename_i he; exact ⟨hx, fun s hs => by rw [List.isEmpty_iff.1 he] at hs; cases hs⟩
    · simpa using hx
  have key : b.name ∈ a.touched ∨ ∃ s ∈ ss, b.name ∈ s.touched := by
    unfold NodeReport.withSent at ht
    split at ht
    · exact .inl ht
    simp only [NodeReport.touched, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_filter] at ht ⊢
    rcases ht with ht | ⟨q, hq | ⟨s, hs, hq, -⟩, h⟩
    · exact .inl (.inl ht.1)
    · exact .inl (.inr ⟨q, hq, h⟩)
    · exact .inr ⟨s, hs, .inr ⟨q, hq, h⟩⟩
  rcases key with k | ⟨s, hs, k⟩
  · obtain ⟨o, ho, e⟩ := h a ha b hb hx.1 hm k
    exact ⟨o, withSent_obstacles (.inl ho), e⟩
  · obtain ⟨o, ho, e⟩ := h s (hin s hs) b hb (hx.2 s hs) hm k
    exact ⟨o, withSent_obstacles (.inr ⟨s, hs, ho⟩), e⟩

/-- 意味: まとめた診断の妨げは、もとの診断のどれかの妨げである。 -/
theorem joinSent_from {sentFor : String → Option String} {rs : List NodeReport} {x : NodeReport} (h : x ∈ joinSent sentFor rs) {o : Obstacle} (ho : o ∈ x.obstacles) :
    ∃ r ∈ rs, o ∈ r.obstacles := by
  unfold joinSent at h
  dsimp only at h
  split at h
  · exact ⟨x, h, ho⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
  have hr := (List.mem_filter.1 hr).1
  split at ho
  · exact ⟨r, hr, ho⟩
  rcases withSent_from ho with ho | ⟨s, hs, ho⟩
  · exact ⟨r, hr, ho⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
    obtain ⟨q, hq, hp⟩ := List.mem_filterMap.1 (List.mem_filter.1 hp).1
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨q, hq, ho⟩

/-- 意味: まとめた後の名前は `joinedName` で、妨げは失われない。 -/
theorem joinSent_joined {sentFor : String → Option String} {rs : List NodeReport} {names : String → Bool} (hn : ∀ v, names v = true ↔ v ∈ rs.map (·.name))
    {r : NodeReport} (h : r ∈ rs) : ∃ x ∈ joinSent sentFor rs, x.name = joinedName sentFor names r.name ∧ ∀ o ∈ r.obstacles, o ∈ x.obstacles := by
  have hname : ∀ (r : NodeReport) ss, (r.withSent ss).name = r.name := fun r ss => by unfold NodeReport.withSent; split <;> rfl
  have hviews : ∀ v, v ∈ (rs.filter fun r => (sentFor r.name).isNone).map (·.name) ↔ (names v && (sentFor v).isNone) = true := fun v => by
    rw [Bool.and_eq_true, hn, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨List.mem_map_of_mem (List.mem_filter.1 hw).1, (List.mem_filter.1 hw).2⟩
    · rintro ⟨hv, hs⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      exact ⟨w, List.mem_filter.2 ⟨hw, hs⟩, rfl⟩
  unfold joinSent joinedName
  dsimp only
  cases hs : sentFor r.name with
  | none =>
    split
    · exact ⟨r, h, rfl, fun _ h => h⟩
    refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨h, by rw [hs]; rfl⟩), ?_, fun o ho => ?_⟩
    · rw [hs]; exact hname _ _
    · rw [hs]; exact withSent_obstacles (.inl ho)
  | some v =>
    have hmem : (v, r) ∈ rs.filterMap fun r => (sentFor r.name).map (·, r) := List.mem_filterMap.2 ⟨r, h, by rw [hs]; rfl⟩
    split
    · rename_i he
      rw [List.isEmpty_iff.1 he] at hmem
      cases hmem
    by_cases hv : (names v && (sentFor v).isNone) = true
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ((hviews v).2 hv)
      obtain ⟨hw, hn⟩ := List.mem_filter.1 hw
      have hn : sentFor w.name = none := by simpa using hn
      refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hw, by rw [hn]; rfl⟩), ?_, fun o ho => ?_⟩
      · dsimp only; rw [hv, hn]; exact hname _ _
      · rw [hn]
        exact withSent_obstacles (.inr ⟨r, List.mem_map.2 ⟨(w.name, r), List.mem_filter.2 ⟨hmem, by simp⟩, rfl⟩, ho⟩)
    · refine ⟨r, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨h, ?_⟩, by rw [hs]; rfl⟩, by simp only [hv]; rfl, fun _ h => h⟩
      have := fun hx => hv ((hviews v).1 hx)
      rw [hs]
      simpa [Lookup.setOf_contains] using this

/-- 意味: 成果物に、欠陥のあるノードが無いか。 -/
def Base.sound {sha : ByteArray → String} (b : Base sha) : Bool := (split b.content).defective.isEmpty

/-- 意味: 文字列の中の、列の一覧を書かない CREATE EXTERNAL TABLE の、テーブルの名前。診断で、メタデータの列を使うかどうかを決めるためだけに使う。 -/
def unlistedFiles (sql : String) : List String :=
  (Adapter.suffixes (Adapter.wordsOf sql)).filterMap fun
    | e :: t :: ws =>
      if e.is "external" && t.is "table" then
        let ws := match ws with
          | i :: n :: x :: more => if i.is "if" && n.is "not" && x.is "exists" then more else ws
          | _ => ws
        match Adapter.pathAt ws with
        | some (_, .sign '(' :: _) | none => none
        | some (n, _) => some n
      else none
    | _ => none

/-- 意味: メタデータのテーブルを、宣言の無い入力テーブルのスキーマとして加える。宣言が優先する。同じ
テーブルが 2 度あれば、同じ内容なら 1 つとし、違えばあとのものを使わずに理由を残す。操作が、列の一覧を書かずに作る外部テーブルの列は、そのファイルの宣言
（`Translate.filesName`）として加える。 -/
def addMetadata (content : Content) (declared : List Schema.Table) (m : Metadata.Read) :
    List Schema.Table × Std.HashMap String Schema.Table × SchemaUse :=
  let declaredNames := declared.map (·.table)
  let isNode : Std.HashSet String := Std.HashSet.ofList content.names
  let isSource : Std.HashSet String := Std.HashSet.ofList content.sources
  let unlisted : List String := (content.nodes.filter (·.kind == .operation)).flatMap fun n =>
    (((Translate.jobsOf n [] .create).toOption.getD []).flatMap unlistedFiles).filter (· == n.name)
  let step (acc : List Schema.Table × Std.HashMap String Schema.Table × SchemaUse) (t : Schema.Table) :=
    let (used, nodes, use) := acc
    if !isSource.contains t.table || isNode.contains t.table then
      let use := if isNode.contains t.table then use else { use with unrelated := use.unrelated ++ [t.table] }
      let f : Schema.Table := { t with table := Translate.filesName t.table, columns := t.columns.filter (!·.pseudo) }
      if unlisted.contains t.table && !declaredNames.contains f.table && !used.any (·.table == f.table) && Schema.wellFormed [f] then
        (used ++ [f], nodes.insertIfNew t.table t, { use with metadata := use.metadata ++ [f.table] })
      else if Schema.wellFormed [t] then (used, nodes.insertIfNew t.table t, use)
      else (used, nodes, { use with refused := use.refused ++ [(t.table, "the columns are not well formed (" ++ Schema.wellFormedRule ++ ")")] })
    else if declaredNames.contains t.table then
      (used, nodes, { use with refused := use.refused ++ [(t.table, "the Lean project declares this table; the declaration is used" ++
        if t.external && declared.any fun d => d.table == t.table && !d.external then ". The metadata say that it is an external table, and the declaration does not: add external := true to it, and take REQUIRED out" else "")] })
    else if !Schema.wellFormed [t] then
      (used, nodes, { use with refused := use.refused ++ [(t.table, "the columns are not well formed (" ++ Schema.wellFormedRule ++ ")")] })
    else
      match used.find? (·.table == t.table) with
      | some u =>
        if u = t then acc
        else (used, nodes, { use with refused := use.refused ++ [(t.table, "the table is given twice with different columns; the first is used")] })
      | none => (used ++ [t], nodes, { use with metadata := use.metadata ++ [t.table] })
  m.tables.foldl step ([], ∅, { declared := declaredNames, refused := m.refused, collationUnknown := m.collationUnknown, notes := m.said })

/-- 意味: スキーマの文書と、その識別値（`translate` が確かめるもの）。 -/
def schemaDocument (sha : ByteArray → String) (tables : List Schema.Table) : Json × String :=
  (Schema.toJson tables, sha ((Schema.toJson tables).render ++ "\n").toUTF8)

theorem healthy_covers (i : ReadInput) (r : Adapter.Reading) (n : RawNode) (hn : n ∈ r.extraction.content.nodes) :
    n.name ∈ (withoutDefects i r).extraction.content.names ∨
      n.name ∈ (split r.extraction.content).defective.map (·.1.name) := by
  unfold withoutDefects
  dsimp only
  split
  · exact Or.inl (List.mem_map_of_mem hn)
  · exact split_complete _ n hn

theorem order_covers {sha : ByteArray → String} {t : StepInput} {h : Adapter.Reading} {S : List String}
    (ho : (Shared.build sha t (.ok h)).order = some S) (l : List String) {x : String} (hl : x ∈ S → x ∈ l)
    (hx : x ∈ h.extraction.content.names) :
    x ∈ (l.filterMap (Shared.build sha t (.ok h)).nodes.look).map (·.name) := by
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
  have hS := (Adapter.dependencyOrder_sound _ S ho).1 n hn
  have hlook : (Shared.build sha t (.ok h)).nodes.look n.name = h.extraction.content.nodes.find? (·.name == n.name) :=
    congrFun (Nodes.of_look _) n.name
  cases hf : h.extraction.content.nodes.find? (·.name == n.name) with
  | none => exact absurd (beq_self_eq_true n.name) (List.find?_eq_none.1 hf n hn)
  | some m =>
    exact List.mem_map.2 ⟨m, List.mem_filterMap.2 ⟨n.name, hl hS, hlook.trans hf⟩, by simpa using List.find?_some hf⟩

theorem named (contracts : List Translate.ContractDecl) (metadata : Std.HashMap String Schema.Table) {l : List (RawNode × Defect × List Defect)} {x : String}
    (h : x ∈ l.map (·.1.name)) : x ∈ (l.map (defectiveReport contracts metadata)).map (·.name) := by
  rw [List.map_map]
  exact h

/-- **The beginning of a diagnosis**: everything that can end the run before the analyzer is
asked.

意味: 診断の始まり。コマンドライン、成果物の読み取り（`read` の判定。成果物全体について対応範囲の外に
あるものは、診断を止めずに妨げとして残す）、解析器の束、スキーマの宣言とメタデータ、対象を確かめる。 -/
def begin (sha : ByteArray → String) (i : Input) : M (Base sha) :=
  match invocation i.options with
  | .error e => .error e
  | .ok inv =>
    let wantInc := (inv.get .compiledIncremental).isSome
    let wantFr := (inv.get .compiledFullRefresh).isSome
    let read : ReadInput := { i.read with options := translateOptions inv "", declared := (i.declared.map fun d => Translate.pastsIn d.2.1).getD [] }
    let bare : StepInput :=
      { framework := (inv.get .framework).getD "", dialect := (inv.get .dialect).getD ""
        engine := (inv.get .engine).getD "", target := "", format := "json", read
        schemas := .null, schemasSha256 := "", bundle := i.bundle, descriptor := i.descriptor
        responses := [], schemasConstant := (i.declared.map (·.1)).getD "", contracts := i.contracts }
    let recognised := Adapter.recognise read wantInc wantFr
    -- the nodes with a defect are set apart; what is left is judged by the rules of `read`
    let recognised' := recognised.map (withoutDefects read)
    let answer := readAnswer (Shared.build sha bare recognised')
      { operation := Cli.Operation.read.name
        options := (Translate.readOptions read.options).filter (·.1 != Cli.Opt.target.name)
        artifacts := read.artifacts, declared := read.declared }
    match hr : recognised, answer.outcome with
    | .error _, _ => .error (.refused answer)
    | .ok _, .usage _ | .ok _, .input _ | .ok _, .unsupported (.combination _) => .error (.refused answer)
    | .ok reading, _ =>
      let all := reading.extraction.content
      let given := Nodes.of all
      let parts := split all
      let content := parts.healthy
      match Translate.checkBundle sha bare with
      | .error e => .error e
      | .ok _ =>
        let declared : M (List Schema.Table) :=
          match i.declared with
          | none => .ok []
          | some (_, doc, digest) =>
            (Translate.declaredSchemas sha { bare with schemas := doc, schemasSha256 := digest } content).map (·.1)
        match declared, Translate.contractsOf sha bare with
        | .error e, _ | _, .error e => .error e
        | .ok declared, .ok contracts =>
          let metadata : M Metadata.Read :=
            match i.metadata with
            | none => .ok {}
            | some (.error e) => Translate.stopInput ("the file --metadata names cannot be used: " ++ e)
            | some (.ok j) => .ok (Metadata.ofJson j)
          match metadata with
          | .error e => .error e
          | .ok m =>
            let (added, nodeMetadata, schemaUse) := addMetadata content declared m
            let tables := declared ++ added
            if !Schema.wellFormed tables then
              Translate.stopInput ("the declared schemas and the metadata together are not well formed (" ++ Schema.wellFormedRule ++ ")")
            else
              let (doc, digest) := schemaDocument sha tables
              let template : StepInput := { bare with schemas := doc, schemasSha256 := digest }
              let healthy := withoutDefects read reading
              let shared := Shared.build sha template (.ok healthy)
              match ho : shared.order, hd : shared.descriptors with
              | some order, .ok descriptors =>
                let project : Project :=
                  { content, look := shared.nodes.look, order, descriptors
                    schemas := tables.foldl (fun h t => h.insert t.table t) ∅
                    versions := tables.filter fun t => GoogleSql.Tree.current t.table != t.table
                    contracts
                    nodeMetadata
                    collecting := i.collects
                    searching := searchingNodes contracts content.nodes
                    makers := Adapter.makers reading.writers content.nodes
                    hooked := Translate.hookFunctions reading.writers content.nodes
                    waits := Adapter.waitsOf content.nodes
                    turns := (reading.writers.filter fun w => w.first || w.last).map (·.name)
                    graph := { nodes := content.nodes.map (Adapter.RawNode.toNode (fun _ => []) fun _ => "")
                               sources := content.sources }
                    sights := .of content.nodes content.sources
                    writers := reading.writers
                    mentions := .ofList (content.nodes.map fun n =>
                      (n.name, (n.callers.flatMap (Adapter.namedIn fun t => t != n.name && !n.declaredDeps.contains t && shared.nodes.isNode t)).eraseDups)) }
                let done (names : List String) (defective : List (RawNode × Defect × List Defect))
                    (target : Option String)
                    (covers : ∀ n ∈ all.nodes, (∀ t, target = some t → n.name ∈ reachableNodes given all t) →
                      n.name ∈ (names.filterMap shared.nodes.look).map (·.name) ∨
                        n.name ∈ (defective.map (defectiveReport contracts nodeMetadata)).map (·.name)) : M (Base sha) :=
                  .ok { inv, template, unsearched := rfl, wantInc, wantFr, reading, recognised := hr, healthy, healthy_eq := rfl, shared, shared_eq := rfl, project
                        descriptors_eq := hd, nodes := names.filterMap shared.nodes.look
                        defective := defective.map (defectiveReport contracts nodeMetadata)
                        defective_unexamined := fun r hr => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hr; rfl
                        given, given_eq := rfl, target, schemaUse, covers }
                match inv.get .target with
                | none => done order parts.defective none fun n hn _ =>
                    (healthy_covers read reading n hn).imp (fun h => order_covers ho order id h) (named contracts nodeMetadata)
                | some t =>
                  match (all.candidates t).eraseDups with
                  | [] =>
                    Translate.stopInput ("target " ++ t ++ " does not name a node; a target is named by its full name (database.schema.name)")
                  | [x] =>
                    if ((given.look x).bind (·.sentFor)).isSome then Translate.stopInput (Adapter.sentTarget x)
                    else if given.isNode x then
                      let inside := Lookup.setOf (reachableNodes given all x)
                      done (order.filter inside.contains) (parts.defective.filter fun d => inside.contains d.1.name) (some x)
                        fun n hn hr =>
                          have hin : inside.contains n.name = true :=
                            (Lookup.setOf_contains _ _).trans (List.contains_iff_mem.2 (hr x rfl))
                          (healthy_covers read reading n hn).imp
                            (fun h => order_covers ho _ (fun hS => List.mem_filter.2 ⟨hS, hin⟩) h)
                            fun h => named contracts nodeMetadata (let ⟨d, hd, he⟩ := List.mem_map.1 h
                              List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, by rw [he]; exact hin⟩, he⟩)
                    else Translate.stopInput ("target " ++ x ++ " is an external input (a declared source; a dbt seed, whose rows are loaded from a file; or a disabled Dataform table, which no run writes), not a node of the pipeline: there is no SQL to verify. Name a table that reads it, and state what is needed of its rows as an assumption")
                  | cs => Translate.stopInput ("target " ++ t ++ " is ambiguous: " ++ ", ".intercalate cs)
              | none, _ => Translate.stopFailed "the nodes could not be ordered by their dependencies"
              | _, .error e => Translate.stopFailed ("the descriptor set cannot be read: " ++ e)

/-! ## The diagnosis of a target -/

/-- 意味: 変換が使った要求が、診断のあいだに実際に解析器へ送った要求と、バイト列として同じか（SHA-256 で
比べる）。違えば、答えは別の要求への答えであり、その変換は使わない。 -/
def asAsked (asked : Std.HashMap String String) (xs : List Translate.Exchange) : Bool :=
  xs.all fun x => asked[x.id]? == some x.requestSha256

/-- 意味: 対象 1 つの診断。名前、種類、ほかのノードに読まれない最終のテーブルか、依存閉包、閉包が読む
外部入力、対象そのものについての妨げ、閉包のノードの妨げ、変換が渡されたときは、その対象についての証明が何に頼ることになるか。 -/
structure TargetReport where
  name : String
  sort : NodeSort
  final : Bool
  closure : List String
  sources : List String
  own : List Obstacle
  /-- The obstacles of the nodes of the closure, with the node. -/
  below : List (String × Obstacle)
  /-- Given if and only if the conversion delivered. -/
  rests : Option Rests

def TargetReport.converted (r : TargetReport) : Bool := r.rests.isSome

/-- 意味: 対象に付ける印。変換されなかった対象には無い。 -/
def TargetReport.marks (r : TargetReport) : List Mark := (r.rests.map (·.marks)).getD []

def TargetReport.obstacles (r : TargetReport) : List Obstacle := r.own ++ r.below.map (·.2)

def TargetReport.classes (r : TargetReport) : List Class := classesOf r.converted r.obstacles

/-- The hand-over of `translate` for one target, with the answers that were collected.

意味: 対象 `t` についての `translate` への引き渡し。答えは、閉包 `C` のノードについて集めたもの。 -/
def targetInput {sha : ByteArray → String} (b : Base sha) (pool : Pool) (t : String) (C : List String) :
    StepInput :=
  let j : StepInput := { b.template with
    target := t
    read := { b.template.read with options := translateOptions b.inv t }
    responses := answersFor pool C }
  -- an answer that cannot be read has ended the run before (`Session.next` reads the same ones); without the shape the call would be refused
  if C.any b.project.searching.contains then j.searched.toOption.getD j else j

theorem targetInput_project {sha : ByteArray → String} (b : Base sha) (pool : Pool) (t : String) (C : List String) :
    SameProject b.template (targetInput b pool t C) := by
  unfold targetInput StepInput.searched
  dsimp only
  split
  · generalize Translate.searchesIn _ _ = r
    cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, b.unsearched⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, b.unsearched⟩

/-- 意味: 対象 `t` の変換が使う契約。プロジェクトの契約と、閉包 `C` の `VECTOR_SEARCH` の呼び出しについて作った契約。 -/
def targetContracts {sha : ByteArray → String} (b : Base sha) (pool : Pool) (t : String) (C : List String) : List Translate.ContractDecl :=
  Translate.withSearches b.project.contracts (targetInput b pool t C).made

/-- 意味: 閉包のノードの妨げ。テストとアサーションに依存していれば、それも閉包のノードなので、挙げる。`shown` は、ノードについて示す名前。 -/
def closureBelow (shown : String → String) (reports : Std.HashMap String NodeReport) (C : List String) : List (String × Obstacle) :=
  C.flatMap fun x =>
    match reports[x]? with
    | some r => r.obstacles.map (shown x, ·)
    | none => [(shown x, ⟨.matter .toolFailure, none, .artifact, "the node was not diagnosed", [], none⟩)]

/-- 意味: 対象 `x` の閉包のノード。対象かその依存先に欠陥があって閉包が定まらなければ、依存をたどって
着けるノード。 -/
def closureRawNodes {sha : ByteArray → String} (b : Base sha) (x : String) : List RawNode :=
  match targetClosure b.shared.nodes b.shared.order x with
  | some C => C.filterMap b.shared.nodes.look
  | none => (reachableNodes b.given b.content x).filterMap b.given.look

/-- 意味: 対象 `t` についての変換を試みる。`blocked`（すでに妨げがある）なら試みない。渡されれば、何に頼るか。断られれば、その理由。 -/
def tryTarget {sha : ByteArray → String} (b : Base sha) (once : Option (Converted sha b.shared)) (asked : Std.HashMap String String) (pool : Pool)
    (t : String) (C : List String) (blocked : Bool) : Option Rests × List Obstacle :=
  if blocked then (none, [])
  else match attempt sha b.shared once b.wantInc b.wantFr (targetInput b pool t C) with
    | .ok (_, _, T) =>
      if asAsked asked T.exchanges then (some (Rests.of (targetContracts b pool t C) T), [])
      else (none, [⟨.matter .toolFailure, none, .conversion,
        "the conversion of this target asks the analyzer something else than the diagnosis asked", [], none⟩])
    | .error s => (none, [ofStop none s])

theorem tryTarget_some {sha : ByteArray → String} {b : Base sha} {once : Option (Converted sha b.shared)} {asked : Std.HashMap String String}
    {pool : Pool} {t : String} {C : List String} {blocked : Bool} {r : Rests} (h : (tryTarget b once asked pool t C blocked).1 = some r) :
    ∃ f tf T, attempt sha b.shared once b.wantInc b.wantFr (targetInput b pool t C) = .ok (f, tf, T) ∧ asAsked asked T.exchanges = true ∧
      r = Rests.of (targetContracts b pool t C) T := by
  unfold tryTarget at h
  split at h
  · cases h
  · split at h
    · rename_i f tf T hT
      split at h
      · rename_i hs
        cases h
        exact ⟨f, tf, T, hT, hs, rfl⟩
      · cases h
    · cases h

/-- **The diagnosis of a target.** The conversion is tried when nothing stands in its way.

意味: 対象 1 つの診断。妨げが一つも無いときに、`translate` の変換（`attempt`）をこの対象について行い、渡されるときだけ
「変換できた」とし、何に頼るかを変換の結果から取り出す。断られれば、その理由を挙げる。`once` は、文ごとに 1 回だけ行った変換。 -/
def judgeOne {sha : ByteArray → String} (b : Base sha) (once : Option (Converted sha b.shared)) (asked : Std.HashMap String String) (pool : Pool)
    (reports : Std.HashMap String NodeReport) (final : Bool)
    (n : RawNode) : TargetReport :=
  let artifact := b.reading.unsupported.map fun u =>
    (⟨if u.2.1 = "node kind" then .matter .nodeKind else Feature.ofSetting u.2.1, none, .artifact,
      (if u.1 = "" then "" else u.1 ++ ": ") ++ u.2.1 ++ " = " ++ u.2.2, [], none⟩ : Obstacle)
  match targetClosure b.shared.nodes b.shared.order n.name with
  | none =>
    -- the target has a defect, or depends on a node with one: whatever can be reached is reported
    let C := reachableNodes b.given b.content n.name
    { name := n.name, sort := NodeSort.of n.kind, final, closure := C
      sources := (C.flatMap fun x => (((b.given.look x).map (·.declaredDeps)).getD []).filter b.given.external).eraseDups
      own := artifact, below := closureBelow b.shown reports C
      rests := none }
  | some C =>
    let below := closureBelow b.shown reports C
    let own := artifact
    let tried := tryTarget b once asked pool n.name C (!own.isEmpty || !below.isEmpty)
    { name := n.name, sort := NodeSort.of n.kind, final, closure := C
      sources := closureSources b.shared.nodes C, own := own ++ tried.2, below, rests := tried.1 }

/-- 題名: 対象が「範囲内」と診断されたなら、`translate` はその対象の変換を渡す

**"Within the range" is the conversion of the product.** If the diagnosis of a target
says so, the conversion delivers for the hand-over of this target with the answers of this run,
and it asked the analyzer exactly what the diagnosis asked. Where no node of the artifact has a
defect, that conversion is `Translate.step` — the function behind `flowtract translate`, and the
one the goals of `flowtract verify` are built from —, and what it hands over is the conversion of the trees of
the whole closure (`Translate.step_converts`), with which the preservation theorems speak about it. Where a node has a defect, `translate` refuses every target of the
artifact; the conversion is then that of the artifact without the nodes that were set apart.
Nothing is said about any requirement: whether one can be proved is a different question.

変数:
* `b` — 診断の始まりで決まったもの
* `once` — 文ごとに 1 回だけ行った変換
* `asked`、`pool` — 解析器への要求の識別値と、その答え
* `reports` — ノードの診断
* `final` — 最終のテーブルか
* `n` — 対象のノード。例: `mart.valid_orders` -/
theorem inRange_translates {sha : ByteArray → String} (b : Base sha) (once : Option (Converted sha b.shared)) (asked : Std.HashMap String String)
    (pool : Pool) (reports : Std.HashMap String NodeReport) (final : Bool) (n : RawNode)
    (h : .inRange ∈ (judgeOne b once asked pool reports final n).classes) :
    ∃ C format toFile T,
      targetClosure b.shared.nodes b.shared.order n.name = some C ∧
      attempt sha b.shared once b.wantInc b.wantFr (targetInput b pool n.name C) = .ok (format, toFile, T) ∧
      asAsked asked T.exchanges = true ∧
      (judgeOne b once asked pool reports final n).rests = some (Rests.of (targetContracts b pool n.name C) T) ∧
      (b.sound = true → Translate.step sha (targetInput b pool n.name C) = .done format toFile T ∧
        ∀ cs, Translate.contractsOf sha (targetInput b pool n.name C) = .ok cs →
          ∀ p, GoogleSql.Tree.Pipeline.conv (T.caseDecls cs p) (T.trees.nodes p) (T.trees.final T.target) = .ok (T.stages.closure p)) := by
  have hc := ((inRange_iff _ _).1 h).1
  have key : ∃ C f tf T, targetClosure b.shared.nodes b.shared.order n.name = some C ∧
      attempt sha b.shared once b.wantInc b.wantFr (targetInput b pool n.name C) = .ok (f, tf, T) ∧
      asAsked asked T.exchanges = true ∧
      (judgeOne b once asked pool reports final n).rests = some (Rests.of (targetContracts b pool n.name C) T) := by
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hc
    rw [hr]
    unfold judgeOne at hr
    dsimp only at hr
    split at hr
    · cases hr
    · rename_i C hC
      obtain ⟨f, tf, T, hT, hs, rfl⟩ := tryTarget_some hr
      exact ⟨C, f, tf, T, hC, hT, hs, rfl⟩
  obtain ⟨C, f, tf, T, hC, hT, hs, hr⟩ := key
  refine ⟨C, f, tf, T, hC, hT, hs, hr, fun hsound => ?_⟩
  have hw : b.shared = Shared.of sha b.template b.wantInc b.wantFr := by
    unfold Shared.of
    rw [b.shared_eq, b.healthy_eq, b.recognised]
    unfold withoutDefects
    have : (split b.reading.extraction.content).defective.isEmpty = true := hsound
    rw [ite_eq_left this]
  rw [attempt_of (j := targetInput b pool n.name C) hw once (targetInput_project b pool n.name C)] at hT
  have hstep : Translate.step sha (targetInput b pool n.name C) = .done f tf T := by
    unfold Translate.step; rw [hT]
  exact ⟨hstep, fun _ hc => Translate.step_converts hstep hc⟩

theorem judgeOne_below {sha : ByteArray → String} (b : Base sha) (once : Option (Converted sha b.shared)) (asked : Std.HashMap String String)
    (pool : Pool) (reports : Std.HashMap String NodeReport) (final : Bool)
    (n : RawNode) :
    (judgeOne b once asked pool reports final n).below =
      closureBelow b.shown reports (judgeOne b once asked pool reports final n).closure := by
  unfold judgeOne
  dsimp only
  split <;> rfl

/-- 題名: 閉包のノードの妨げは、どれも対象の妨げであり、その区分は対象の区分に現れる -/
theorem below_listed {sha : ByteArray → String} (b : Base sha) (once : Option (Converted sha b.shared)) (asked : Std.HashMap String String)
    (pool : Pool) (reports : Std.HashMap String NodeReport) (final : Bool)
    (n : RawNode) (x : String) (hx : x ∈ (judgeOne b once asked pool reports final n).closure)
    (r : NodeReport) (hr : reports[x]? = some r) (o : Obstacle) (ho : o ∈ r.obstacles) :
    (b.shown x, o) ∈ (judgeOne b once asked pool reports final n).below ∧
      o.cls ∈ (judgeOne b once asked pool reports final n).classes := by
  have hm : (b.shown x, o) ∈ (judgeOne b once asked pool reports final n).below := by
    rw [judgeOne_below]
    refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
    rw [hr]
    simp [ho]
  exact ⟨hm, obstacle_class_listed _ _ o
    (List.mem_append_right _ (List.mem_map.2 ⟨(b.shown x, o), hm, rfl⟩))⟩

/-! ## The whole result -/

/-- 意味: 診断の結果の全体。ノードの診断（依存の順）と、対象の診断。 -/
structure Result where
  nodes : List NodeReport
  targets : List TargetReport

/-- 意味: ノードが、テーブルかビューを作るものか。出力を宣言した操作（Dataform の `hasOutput`）も入る。操作が作るテーブルは、宣言から
しか分からない。 -/
def makesTable (n : RawNode) : Bool :=
  (NodeSort.of n.kind).buildsRelation || (n.kind == .operation && n.relation != "")

/-- 意味: 最終のテーブル: ほかのテーブルやビューを作るノードに読まれないもの。何を読むかは、SQL が挙げる
テーブルで決める（分からないノードでは、宣言された依存先のすべて）。実行の順だけを決める依存は、読む
ことにならない。索引だけを作る操作も、索引を付けるテーブルを読むことにならない。 -/
def isFinal (reports : Std.HashMap String NodeReport) (nodes : List RawNode) : String → Bool :=
  let read : Std.HashSet String := nodes.foldl (fun s n =>
    if (makesTable n && (reports[n.name]?.bind (·.apart)) != some .index) || NodeSort.of n.kind == .ephemeral then
      let reads := match reports[n.name]? with
        | some r => r.reads
        | none => n.declaredDeps
      reads.foldl (fun s d => if d == n.name then s else s.insert d) s else s) ∅
  fun x => !read.contains x

/-- 意味: 診断する対象。対象が指定されていればそのノード、いなければ、テーブルやビューを作るすべての
ノード（欠陥のあるノードも含み、ビューの前後の文だけのノードと、`reports` から、テーブルもビューも残さないと分かる操作と、前までの実行が残した内容や、順序の決まっていない読み取りが見る内容を表すノードは含まない）。答えを集めるだけの実行では、どの対象も診断しない。 -/
def targetsOf {sha : ByteArray → String} (b : Base sha) (reports : Std.HashMap String NodeReport) : List RawNode :=
  if b.project.collecting then [] else
  match b.target with
  | some t => (b.given.look t).toList
  | none => (b.nodes ++ b.defective.filterMap fun r => b.given.look r.name).filter fun n => (makesTable n && !Adapter.isPastName n.name && !Adapter.isSeenName n.name && (reports[n.name]?.bind (·.apart)).isNone) && (b.sentFor n.name).isNone

/-- 意味: 診断したノードの、作成のクエリか、送る文のすべてを、1 回ずつ読んで変換したもの。どの対象の変換にも使う。 -/
def Base.once {sha : ByteArray → String} (b : Base sha) (pool : Pool) : Option (Converted sha b.shared) :=
  Converted.of sha b.shared (b.project.schemas.toList.map (·.2)) (fun n => pool[Translate.namesId n]?) (fun n => pool[Translate.analyzeId n]?)
    (scriptAnswers pool) b.nodes

/-- The rounds finish a node when its answers are there, which is no order a reader knows.

意味: ノードの診断を、依存の順 `order` に並べたもの。`order` に無いもの（欠陥のあるノード）は、初めに、もとの順のまま置く。 -/
def inOrder (order : List String) (rs : List NodeReport) : List NodeReport :=
  let at_ := Lookup.places order
  let rank := fun r : NodeReport => (at_[r.name]?).elim 0 (· + 1)
  rs.mergeSort fun a b => rank a ≤ rank b

/-- Ordering drops no node, adds none and repeats none. -/
theorem inOrder_perm (order : List String) (rs : List NodeReport) : (inOrder order rs).Perm rs := List.mergeSort_perm _ _

theorem mem_inOrder {order : List String} {rs : List NodeReport} {r : NodeReport} : r ∈ inOrder order rs ↔ r ∈ rs := (inOrder_perm order rs).mem_iff

/-- 題名: ノードの診断は、依存の順に並ぶ。後のものが、依存の順で前のものより前になることは無い

変数:
* `order` — 依存の順に並べた名前
* `rs` — 終わった順に並んだ診断 -/
theorem inOrder_sorted (order : List String) (rs : List NodeReport) :
    (inOrder order rs).Pairwise fun a b => b.name ∈ order → a.name ∈ order → order.idxOf a.name ≤ order.idxOf b.name := by
  unfold inOrder
  dsimp only
  refine (List.pairwise_mergeSort (by simp only [decide_eq_true_eq]; exact fun a b c => Nat.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun a b => Nat.le_total _ _) rs).imp fun {a b} h hb ha => ?_
  simp only [decide_eq_true_eq, Lookup.places_get, List.contains_iff_mem, ha, hb, ite_true, Option.elim_some] at h
  omega

/-- 意味: ノードの診断を、名前で引く表。 -/
def byName (rs : List NodeReport) : Std.HashMap String NodeReport := .ofList (rs.map fun r => (r.name, r))

theorem byName_some {rs : List NodeReport} {n : String} {r : NodeReport} (h : (byName rs)[n]? = some r) : r ∈ rs ∧ r.name = n := by
  have key : ∀ (rs : List NodeReport) (m : Std.HashMap String NodeReport), (m.insertMany (rs.map fun r => (r.name, r)))[n]? = some r → m[n]? = some r ∨ r ∈ rs ∧ r.name = n := by
    intro rs
    induction rs with
    | nil => exact fun m h => .inl (by simpa using h)
    | cons x rs ih =>
      intro m h
      rw [List.map_cons, Std.HashMap.insertMany_cons] at h
      rcases ih _ h with h | h
      · rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i e
          cases h
          exact .inr ⟨List.mem_cons_self, beq_iff_eq.1 e⟩
        · exact .inl h
      · exact .inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  unfold byName at h
  rw [Std.HashMap.ofList_eq_insertMany_empty] at h
  exact (key rs ∅ h).resolve_left (by simp)

/-- 意味: ノードの診断がそろったあとの、結果。 -/
def result {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String) (pool : Pool)
    (s : State) : Result :=
  let final := isFinal s.done b.content.nodes
  -- without a target the statements are not converted
  let once := Thunk.mk fun _ => b.once pool
  let rs := settled b.sentFor (assumeAll s.finished.reverse)
  { nodes := joinSent b.sentFor (inOrder (b.nodes.map (·.name)) rs)
    targets := (targetsOf b (byName rs)).map fun n => judgeOne b once.get asked pool (byName rs) (final n.name) n }

/-- 題名: 渡された診断で、ほかの妨げの結果とされる妨げには、もとの妨げのあるノードが必ずその診断にあり、そこには、何の結果でもない妨げがある

**What the diagnosis does not count has a counted obstacle behind it**, in the same list, so that a reader who follows the names always arrives.

変数:
* `b` — 診断の始まりで決まったもの
* `asked`、`pool` — 解析器への要求の識別値と、その答え
* `s` — ノードの診断がそろった状態
* `r` — 結果の中の、ノードの診断
* `o` — その妨げ
* `x` — もとの場所とされたノード -/
theorem result_grounded {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String) (pool : Pool) (s : State) {r : NodeReport}
    (hr : r ∈ (result b asked pool s).nodes) {o : Obstacle} (ho : o ∈ r.obstacles) {x : String} (hx : x ∈ o.roots) :
    ∃ t ∈ (result b asked pool s).nodes, t.name = x ∧ ∃ p ∈ t.obstacles, p.roots = [] := by
  have hr' : r ∈ joinSent b.sentFor (inOrder (b.nodes.map (·.name)) (settled b.sentFor (assumeAll s.finished.reverse))) := hr
  obtain ⟨q, hq, hoq⟩ := joinSent_from hr' ho
  obtain ⟨t, ht, hn, p, hp, he⟩ := settled_grounded (mem_inOrder.1 hq) hoq hx
  have hv : ∀ v, (Lookup.setOf ((assumeAll s.finished.reverse).map (·.name))).contains v = true ↔
      v ∈ (inOrder (b.nodes.map (·.name)) (settled b.sentFor (assumeAll s.finished.reverse))).map (·.name) := fun v => by
    rw [Lookup.setOf_contains, List.contains_iff_mem, ((inOrder_perm _ _).map _).mem_iff, settled_names]
  obtain ⟨y, hy, hyn, hyo⟩ := joinSent_joined hv (mem_inOrder.2 ht)
  exact ⟨y, hy, hyn.trans hn, p, hyo p hp, he⟩

/-- 題名: 全体の診断で、テーブルを作るノードが対象の一覧に無いのは、テーブルを残しうる文を 1 つも送らない操作だけである。前までの実行が残した内容を表すために Flowtract が加えたノードは、含まない

**Only an operation without a statement that can leave a table is left out of the counts of tables.** What it makes is counted apart (`apartCounts`).

変数:
* `b` — 診断の始まりで決まったもの
* `asked`、`pool` — 解析器への要求の識別値と、その答え
* `s` — ノードの診断がそろった状態
* `n` — 欠陥の無いノード。例: 出力を宣言した、CREATE MODEL を送る操作
* `r` — 結果に載る、そのノードの診断 -/
theorem left_out_apart {sha : ByteArray → String} (b : Base sha) (asked : Std.HashMap String String) (pool : Pool) (s : State)
    (hb : b.target = none) (hc : b.project.collecting = false) {n : RawNode} (hn : n ∈ b.nodes) (hm : makesTable n = true)
    (hs : (b.sentFor n.name).isNone = true) (hp : Adapter.isPastName n.name = false) (hd : Adapter.isSeenName n.name = false) :
    (∃ t ∈ (result b asked pool s).targets, t.name = n.name) ∨ ∃ r ∈ settled b.sentFor (assumeAll s.finished.reverse), r.name = n.name ∧ ∃ a, r.apart = some a := by
  by_cases h : ((byName (settled b.sentFor (assumeAll s.finished.reverse)))[n.name]?.bind (·.apart)).isNone
  · refine .inl ⟨_, List.mem_map_of_mem (a := n) ?_, ?_⟩
    · unfold targetsOf
      rw [hc, hb]
      simp only [Bool.false_eq_true, ite_false]
      exact List.mem_filter.2 ⟨List.mem_append_left _ hn, by simp only [hm, h, hs, hp, hd, Bool.not_false, Bool.and_self]⟩
    · unfold judgeOne; dsimp only; split <;> rfl
  · cases hr : (byName (settled b.sentFor (assumeAll s.finished.reverse)))[n.name]? with
    | none => simp [hr] at h
    | some r =>
      cases ha : r.apart with
      | none => simp [hr, ha] at h
      | some a => exact .inr ⟨r, (byName_some hr).1, (byName_some hr).2, a, ha⟩

/-- 題名: 結果の中で「範囲内」とされた対象は、どれも、この実行のスキーマと解析器の答えのもとで変換が渡される。成果物に欠陥のあるノードが無ければ、その変換は `translate` のものである

**Every target within the range converts, with the schemas and the answers of this very run.** The
hand-over is `targetInput`: the artifacts, the schemas and the analyzer of the run, this target, and the
answers that were collected for its closure.

変数:
* `b` — 診断の始まりで決まったもの
* `asked`、`pool` — 解析器への要求の識別値と、その答え
* `s` — ノードの診断がそろった状態
* `t` — 結果の中の対象 -/
theorem result_inRange_translates {sha : ByteArray → String} (b : Base sha)
    (asked : Std.HashMap String String) (pool : Pool) (s : State) (t : TargetReport)
    (ht : t ∈ (result b asked pool s).targets) (h : .inRange ∈ t.classes) :
    ∃ format toFile T,
      attempt sha b.shared (b.once pool) b.wantInc b.wantFr (targetInput b pool t.name t.closure) = .ok (format, toFile, T) ∧
      asAsked asked T.exchanges = true ∧ t.rests = some (Rests.of (targetContracts b pool t.name t.closure) T) ∧
      (b.sound = true → Translate.step sha (targetInput b pool t.name t.closure) = .done format toFile T ∧
        ∀ cs, Translate.contractsOf sha (targetInput b pool t.name t.closure) = .ok cs →
          ∀ p, GoogleSql.Tree.Pipeline.conv (T.caseDecls cs p) (T.trees.nodes p) (T.trees.final T.target) = .ok (T.stages.closure p)) := by
  obtain ⟨n, _, rfl⟩ := List.mem_map.1 ht
  simp only [Thunk.get] at h ⊢
  obtain ⟨C, f, tf, T, hC, hT, hs, hr, he⟩ := inRange_translates b (b.once pool) asked pool _ _ n h
  have hname : ∀ rs f, (judgeOne b (b.once pool) asked pool rs f n).name = n.name ∧
      (judgeOne b (b.once pool) asked pool rs f n).closure = C := by
    intro rs f
    unfold judgeOne
    rw [hC]
    exact ⟨rfl, rfl⟩
  rw [(hname _ _).1, (hname _ _).2]
  exact ⟨f, tf, T, hT, hs, hr, he⟩

/-- 題名: 「範囲内」の対象の依存閉包のどこかで、契約のある外部の処理が呼ばれるか、条件に守られない式があるか、データによって上限を超えうる呼び出しがあるか、対象がテーブルを読む論理ビューかマテリアライズドビューであるか、実行の前からあるテーブルの列、既定のタイムゾーン、テーブルの過去の時点の内容、文について外で確かめることに頼るなら、その対象には必ずその印が付く

**A target that rests on an external contract is never shown without the mark**, also when only a table upstream makes the
call. The same holds for every kind of premise Flowtract generates for the target, and for every statement of the closure with a subquery or an
external call that a condition does not protect (`Scan.unprotected`), for a call that fails for data beyond a limit of BigQuery (`DataLimit`), and for a view that is read after its tables were built
(each text of `Translate.readingTexts`). It holds also for a table whose content is there before the run (`Translate.Delivered.states`), for the
default time zone (`GoogleSql.Tree.zonePremise`), for a table that is read at an earlier point in time (`Translate.versionPremise`), for what the
conversion states about single statements, where a possible demand of an input table for a partition filter has a mark of its own, and for a node whose rows have to satisfy a declared key (`Translate.Delivered.keyed`). The marks are what the JSON form, the text form
and the summary show.

変数:
* `b` — 診断の始まりで決まったもの
* `asked`、`pool` — 解析器への要求の識別値と、その答え
* `s` — ノードの診断がそろった状態
* `t` — 結果の中の対象 -/
theorem contract_marked {sha : ByteArray → String} (b : Base sha)
    (asked : Std.HashMap String String) (pool : Pool) (s : State) (t : TargetReport)
    (ht : t ∈ (result b asked pool s).targets) (h : .inRange ∈ t.classes) :
    ∃ format toFile T,
      attempt sha b.shared (b.once pool) b.wantInc b.wantFr (targetInput b pool t.name t.closure) = .ok (format, toFile, T) ∧
      (∀ n ∈ T.nodes, ∀ f ∈ n.calls, (∃ r, t.rests = some r ∧ f ∈ r.contracts) ∧
        ((∃ c ∈ targetContracts b pool t.name t.closure, c.made = true ∧ c.callee = f) → .documented ∈ t.marks) ∧
        ((¬∃ c ∈ targetContracts b pool t.name t.closure, c.made = true ∧ c.callee = f) → .contract ∈ t.marks)) ∧
      (∀ p ∈ T.premises, .size p.1 ∈ t.marks) ∧
      (T.clockNodes ≠ [] → .clock ∈ t.marks) ∧
      (∀ x ∈ T.stages, ∀ q ∈ x.2.queries, (q.uses (GoogleSql.Core.Fn.variesBy .moment) = true → .moment ∈ t.marks) ∧
        (q.uses (GoogleSql.Core.Fn.variesBy .session) = true → .session ∈ t.marks)) ∧
      (∀ n ∈ T.nodes, n.source.unprotected (Translate.treeDecls [] (targetContracts b pool t.name t.closure)) = true → .unprotected ∈ t.marks) ∧
      (∀ n ∈ T.nodes, ∀ k ∈ n.source.dataLimits (Translate.treeDecls [] (targetContracts b pool t.name t.closure)), .limit k ∈ t.marks) ∧
      (∀ p ∈ Translate.readingTexts, p ∈ T.readingPremises → .laterRead ∈ t.marks) ∧
      (∀ u ∈ T.states, .state ∈ t.marks) ∧
      (GoogleSql.Tree.zonePremise ∈ T.readingPremises ∨ GoogleSql.Tree.stampPremise ∈ T.readingPremises → .zone ∈ t.marks) ∧
      (GoogleSql.Tree.datetimePremise ∈ T.readingPremises → .datetime ∈ t.marks) ∧
      (∀ q ∈ T.statementPremises, (if GoogleSql.Tree.isOpenInput q.2 then .openInput else .statements) ∈ t.marks) ∧
      (T.keyed ≠ [] → .keys ∈ t.marks) ∧
      (Translate.versionPremise ∈ T.readingPremises → .earlier ∈ t.marks) := by
  obtain ⟨f, tf, T, hT, _, hr, _⟩ := result_inRange_translates b asked pool s t ht h
  refine ⟨f, tf, T, hT, fun n hn g hg => ?_, fun p hp => ?_, fun hc => ?_, fun x hx q hq => ?_, fun n hn hu => ?_, fun n hn k hk => ?_, fun p hp hv => ?_,
    fun u hu => ?_, fun hz => ?_, fun hd => ?_, fun q hq => ?_, fun hk => ?_, fun he => ?_⟩
  · have hm := Rests.mem_contracts (cs := targetContracts b pool t.name t.closure).2 ⟨n, hn, hg⟩
    have hk := Rests.contract_marked hm
    have hd := Rests.mem_documented (cs := targetContracts b pool t.name t.closure) (T := T) (f := g)
    refine ⟨⟨_, hr, hm⟩, fun h => ?_, fun h => ?_⟩ <;> rw [TargetReport.marks, hr]
    · rwa [ite_eq_left (hd.2 ⟨⟨n, hn, hg⟩, h⟩)] at hk
    · rwa [ite_eq_right fun x => h (hd.1 x).2] at hk
  · rw [TargetReport.marks, hr]; exact Rests.size_marked hp
  · rw [TargetReport.marks, hr]; exact Rests.clock_marked hc
  · rw [TargetReport.marks, hr]; exact Rests.varying_marked hx hq
  · rw [TargetReport.marks, hr]; exact Rests.unprotected_marked hn hu
  · rw [TargetReport.marks, hr]; exact Rests.dataLimit_marked hn hk
  · rw [TargetReport.marks, hr]; exact Rests.laterRead_marked hp hv
  · rw [TargetReport.marks, hr]; exact Rests.state_marked hu
  · rw [TargetReport.marks, hr]; exact Rests.zone_marked hz
  · rw [TargetReport.marks, hr]; exact Rests.datetime_marked hd
  · rw [TargetReport.marks, hr]; exact Rests.statements_marked hq
  · rw [TargetReport.marks, hr]; exact Rests.keys_marked hk
  · rw [TargetReport.marks, hr]; exact Rests.earlier_marked he

/-! ## The session -/

/-- 意味: 解析器とのやりとりの途中。要求の識別値（SHA-256）、これまでの答え、ノードの診断の状態。 -/
structure Session (sha : ByteArray → String) where
  base : Base sha
  asked : Std.HashMap String String := ∅
  pool : Pool := ∅
  state : State
  /-- 意味: これまでの答えの中の、契約の無い `VECTOR_SEARCH` の呼び出しの形。 -/
  made : List Translate.Searched := []

/-- 意味: 診断の始めの状態。欠陥のあるノードの診断は、もう済んでいる。 -/
def State.start (nodes : List RawNode) (defective : List NodeReport) : State :=
  { waiting := nodes, finished := defective.reverse
    done := defective.foldl (fun h r => h.insert r.name r) ∅ }

/-- 意味: 1 段の答え。解析器への要求か、結果か、終わり。 -/
inductive Turn where
  | need (requests : List Translate.Request)
  | done (r : Result)
  | failed (message : String)

/-- 意味: 要求を送ったことを書き留める。名前には、最初に送った要求の識別値が残る。同じ名前で別の要求を送っても、前の答えがその要求への答えに見えることはない。 -/
def Session.ask {sha : ByteArray → String} (s : Session sha) (rs : List Translate.Request) : Session sha :=
  { s with asked := rs.foldl (fun h r => h.insertIfNew r.id (sha r.payload)) s.asked }

/-- **A name keeps the digest of the request it was first asked with.** `Session.next` takes one answer per name, so the digest and the answer
belong together as long as the shell answers every request of a step. -/
theorem Session.ask_first {sha : ByteArray → String} {s : Session sha} {x d : String} (h : s.asked[x]? = some d) :
    ∀ rs : List Translate.Request, (s.ask rs).asked[x]? = some d := by
  intro rs
  unfold Session.ask
  dsimp only
  generalize s.asked = m at h
  induction rs generalizing m with
  | nil => exact h
  | cons r rs ih =>
    refine ih _ ?_
    have hm : x ∈ m := Std.HashMap.mem_iff_isSome_getElem?.2 (by rw [h]; rfl)
    rw [Std.HashMap.getElem?_insertIfNew, ite_eq_right (fun e => e.2 (by rw [show r.id = x by simpa using e.1]; exact hm)), h]

/-- 意味: いまある答えで進めるだけ進め、次の要求か結果を返す。 -/
def Session.advance {sha : ByteArray → String} (s : Session sha) : Session sha × Turn :=
  let (state, requests) := round (s.base.project.with s.made) s.pool s.state
  let s := { s with state }
  if requests.isEmpty then
    if state.waiting.isEmpty then (s, .done (result s.base s.asked s.pool state))
    else (s, .failed "a node could be neither diagnosed nor asked for")
  else (s.ask requests, .need requests)

/-- 意味: 診断の最初の段。すべてのクエリについて、読むテーブルの名前をまとめて求める。 -/
def Session.start {sha : ByteArray → String} (b : Base sha) : Session sha × Turn :=
  let s : Session sha := { base := b, state := State.start b.nodes b.defective }
  match firstRequests b.project b.nodes with
  | [] => s.advance
  | rs => (s.ask rs, .need rs)

/-- 意味: 答えを受け取って進める。求めていない要求への答えと、形を調べるときに読めない答え（`Translate.searchesOf`）は、道具の失敗とする。 -/
def Session.next {sha : ByteArray → String} (s : Session sha) (answers : List Translate.Response) :
    Session sha × Turn :=
  match answers.find? fun a => (s.asked[a.id]?).isNone || (s.pool[a.id]?).isSome with
  | some a => (s, .failed ("an answer to the request " ++ a.id ++ ", which was not asked or was answered before"))
  | none =>
    match if s.base.project.searching.isEmpty then .ok [] else
      Translate.searchesIn s.base.template.descriptor (answers.filterMap fun a => match a.reply with | .answer 0 p => some p | _ => none) with
    | .error e => (s, .failed e)
    | .ok found => Session.advance { s with pool := answers.foldl (fun h a => h.insert a.id a.reply) s.pool, made := (s.made ++ found).eraseDups }

/-- 意味: `s` から答えを受け取って到達しうる状態。 -/
inductive Reachable {sha : ByteArray → String} (b : Base sha) : Session sha × Turn → Prop where
  | start : Reachable b (Session.start b)
  | next (x : Session sha × Turn) (answers : List Translate.Response) (h : Reachable b x) :
      Reachable b (x.1.next answers)

/-- 意味: 診断に現れるべきノードの名前。診断するノードと、欠陥のあるノード。 -/
def Base.names {sha : ByteArray → String} (b : Base sha) : List String :=
  b.nodes.map (·.name) ++ b.defective.map (·.name)

private def Covers {sha : ByteArray → String} (b : Base sha) (s : Session sha) : Prop :=
  s.base = b ∧ ∀ x ∈ b.names, x ∈ s.state.waiting.map (·.name) ∨ x ∈ s.state.finished.map (·.name)

private theorem advance_covers {sha : ByteArray → String} {b : Base sha} {s : Session sha} (h : Covers b s) :
    Covers b s.advance.1 ∧ ∀ r, s.advance.2 = .done r →
      (∀ n ∈ b.names, ∃ x ∈ r.nodes, x.name = n ∨ b.sentFor n = some x.name) ∧ ∃ asked pool st, r = result b asked pool st := by
  have hk : ∀ n ∈ b.names,
      n ∈ (round (s.base.project.with s.made) s.pool s.state).1.waiting.map (·.name) ∨
        n ∈ (round (s.base.project.with s.made) s.pool s.state).1.finished.map (·.name) := by
    intro n hn
    apply advance_keeps
    rcases h.2 n hn with hw | hf
    · exact Or.inl hw
    · exact Or.inr (Or.inr hf)
  unfold Session.advance
  dsimp only
  split
  · split
    · rename_i hw
      refine ⟨⟨h.1, hk⟩, ?_⟩
      intro r hr
      cases hr
      refine ⟨fun n hn => ?_, _, _, _, by rw [← h.1]⟩
      rcases hk n hn with hx | hx
      · rw [List.isEmpty_iff.1 hw] at hx; cases hx
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (settled_names s.base.sentFor _ ▸ assumeAll_names _ ▸ List.map_reverse ▸ List.mem_reverse.2 hx)
        obtain ⟨y, hy, he, -⟩ := joinSent_keeps (sentFor := s.base.sentFor) (mem_inOrder.2 hq)
        exact ⟨y, hy, by rw [← h.1]; exact he⟩
    · exact ⟨⟨h.1, hk⟩, fun r hr => by cases hr⟩
  · exact ⟨⟨h.1, hk⟩, fun r hr => by cases hr⟩

private theorem done_covers {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn)
    (h : Reachable b x) (r : Result) (hr : x.2 = .done r) :
    (∀ n ∈ b.names, ∃ x ∈ r.nodes, x.name = n ∨ b.sentFor n = some x.name) ∧ ∃ asked pool st, r = result b asked pool st := by
  have key : Covers b x.1 ∧ ∀ r, x.2 = .done r →
      (∀ n ∈ b.names, ∃ x ∈ r.nodes, x.name = n ∨ b.sentFor n = some x.name) ∧ ∃ asked pool st, r = result b asked pool st := by
    clear hr r
    induction h with
    | start =>
      have h0 : Covers b ({ base := b, state := State.start b.nodes b.defective } : Session sha) :=
        ⟨rfl, fun x hx => (List.mem_append.1 hx).imp id fun h => by simpa [State.start] using h⟩
      unfold Session.start
      dsimp only
      split
      · exact advance_covers h0
      · exact ⟨h0, fun r hr => by cases hr⟩
    | next x answers _ ih =>
      unfold Session.next
      split
      · exact ⟨ih.1, fun r hr => by cases hr⟩
      · split
        · exact ⟨ih.1, fun r hr => by cases hr⟩
        · exact advance_covers ⟨ih.1.1, ih.1.2⟩
  exact key.2 r hr

/-- 意味: まとめた診断 `u` のもとになった診断 `ss`。どれも、`u` と同じ名前のノードか、`u` のビューの前後の文だけのノードのもので、`u` が挙げるクエリと、先に調べたテーブルは、そのどれかにあり、妨げは失われない。 -/
theorem joinSent_sources {sentFor : String → Option String} {rs : List NodeReport} {u : NodeReport} (hu : u ∈ joinSent sentFor rs) :
    ∃ ss : List NodeReport, (∀ s ∈ ss, s ∈ rs ∧ (s.name = u.name ∨ sentFor s.name = some u.name) ∧ (u.examined = true → s.examined = true) ∧ ∀ o ∈ s.obstacles, o ∈ u.obstacles) ∧
      (∀ q ∈ u.parts, ∃ s ∈ ss, q ∈ s.parts) ∧ ∀ d ∈ u.early, ∃ s ∈ ss, d ∈ s.early := by
  have alone : ∀ u ∈ rs, ∃ ss : List NodeReport, (∀ s ∈ ss, s ∈ rs ∧ (s.name = u.name ∨ sentFor s.name = some u.name) ∧ (u.examined = true → s.examined = true) ∧ ∀ o ∈ s.obstacles, o ∈ u.obstacles) ∧
      (∀ q ∈ u.parts, ∃ s ∈ ss, q ∈ s.parts) ∧ ∀ d ∈ u.early, ∃ s ∈ ss, d ∈ s.early := fun u hu =>
    ⟨[u], fun s hs => by cases List.mem_singleton.1 hs; exact ⟨hu, .inl rfl, id, fun _ h => h⟩,
      fun q hq => ⟨u, List.mem_singleton.2 rfl, hq⟩, fun d hd => ⟨u, List.mem_singleton.2 rfl, hd⟩⟩
  unfold joinSent at hu
  dsimp only at hu
  split at hu
  · exact alone u hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  have ha := (List.mem_filter.1 ha).1
  split
  · exact alone a ha
  generalize hs : (List.map (fun x : String × NodeReport => x.2) _) = ss
  have hin : ∀ s ∈ ss, s ∈ rs ∧ sentFor s.name = some a.name := fun s hm => by
    subst hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hp, hn⟩ := List.mem_filter.1 hp
    obtain ⟨q, hq, hp⟩ := List.mem_filterMap.1 hp
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨hq, hv.trans (congrArg some (by simpa using hn))⟩
  have hname : (a.withSent ss).name = a.name := by unfold NodeReport.withSent; split <;> rfl
  refine ⟨a :: ss, fun s hs => ?_, fun q hq => ?_, fun d hd => ?_⟩
  · rw [hname]
    have he : (a.withSent ss).examined = true → a.examined = true ∧ ∀ s ∈ ss, s.examined = true := by
      unfold NodeReport.withSent
      split
      · rename_i h; exact fun hx => ⟨hx, fun s hs => by rw [List.isEmpty_iff.1 h] at hs; cases hs⟩
      · intro h; simpa using h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨ha, .inl rfl, fun h => (he h).1, fun o ho => withSent_obstacles (.inl ho)⟩
    · exact ⟨(hin s hs).1, .inr (hin s hs).2, fun h => (he h).2 s hs, fun o ho => withSent_obstacles (.inr ⟨s, hs, ho⟩)⟩
  · unfold NodeReport.withSent at hq
    split at hq
    · exact ⟨a, List.mem_cons_self, hq⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact ⟨a, List.mem_cons_self, hq⟩
    · obtain ⟨s, hs, hq⟩ := List.mem_flatMap.1 hq
      exact ⟨s, List.mem_cons_of_mem _ hs, (List.mem_filter.1 hq).1⟩
  · unfold NodeReport.withSent at hd
    split at hd
    · exact ⟨a, List.mem_cons_self, hd⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact ⟨a, List.mem_cons_self, hd⟩
    · obtain ⟨s, hs, hd⟩ := List.mem_flatMap.1 hd
      exact ⟨s, List.mem_cons_of_mem _ hs, hd⟩

/-- 意味: やりとりの状態 `s` で、ノード `n` の診断が、`earlier` の診断がすべて済んだ直後に済み、クエリの診断 `q` は、それが挙げるクエリのもの（種類と、読むテーブルが同じ）であること。

例: 上流のノード 2 つの後に診断した `m.orders` の、作成のクエリ。 -/
def Session.Asks {sha : ByteArray → String} (s : Session sha) (n : RawNode) (earlier : List NodeReport) (q : PartReport) : Prop :=
  ∃ later a, s.state.finished = later ++ a :: earlier ∧ a.name = n.name ∧ ∃ q' ∈ a.parts, q'.part = q.part ∧ q'.reads = q.reads

/-- 意味: 済んだ診断の、調べたものはどれも、読むテーブルについて `ReadsTold` を満たし、先に調べたテーブルは、読むテーブルのうちである。 -/
private def Good {sha : ByteArray → String} (b : Base sha) (r : NodeReport) : Prop :=
  ReadsTold b.project b.nodes r ∧ (r.examined = true → ∀ d ∈ r.early, d ∈ r.touched)

/-- 意味: 調べた診断 `r` は、`b` のノードのどれかのもので、その読むテーブルのうち、先に済んだ診断 `earlier` に無く、メタデータのあるプロジェクトのほかのテーブルを、残らず記録している。 -/
private def After {sha : ByteArray → String} (b : Base sha) (r : NodeReport) (earlier : List NodeReport) : Prop :=
  r.examined = true → ∃ n ∈ b.nodes, n.name = r.name ∧ ∀ q ∈ r.parts, ∀ d ∈ q.reads, d ∉ earlier.map NodeReport.name → d ≠ n.name →
    (b.project.look d).isSome = true → (b.project.nodeMetadata[d]?).isSome = true → d ∈ r.early

private theorem start_done (l : List NodeReport) (h : Std.HashMap String NodeReport) (d : String) (hd : d ∉ l.map NodeReport.name) (h0 : h[d]? = none) :
    (l.foldl (fun h r => h.insert r.name r) h)[d]? = none := by
  induction l generalizing h with
  | nil => exact h0
  | cons a l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hd
    refine ih _ hd.2 ?_
    rw [Std.HashMap.getElem?_insert, ite_eq_right (by simpa using fun h => hd.1 h.symm)]
    exact h0

private theorem done_good {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn) (h : Reachable b x) (r : Result) (hr : x.2 = .done r) :
    (∃ asked pool, r = result b asked pool x.1.state) ∧ (∀ y ∈ x.1.state.finished, Good b y) ∧ EachAfter (After b) x.1.state.finished := by
  let Fine (s : Session sha) : Prop := s.base = b ∧ (∀ n ∈ s.state.waiting, n ∈ b.nodes) ∧ (∀ y ∈ s.state.finished, Good b y) ∧
    (∀ d, d ∉ s.state.finished.map NodeReport.name → s.state.done[d]? = none) ∧ EachAfter (After b) s.state.finished
  have step : ∀ s, Fine s → Fine s.advance.1 ∧ ∀ r, s.advance.2 = .done r → ∃ asked pool, r = result b asked pool s.advance.1.state := by
    intro s hs
    have hk : _ ∧ _ := advance_all (p := s.base.project.with s.made) (pool := s.pool) (P := Good b) (ns := b.nodes)
      (fun n hn done r hd => by
        rw [hs.1] at hd
        refine ⟨diagnoseNode_reads hd hn, fun _ d hd' => ?_⟩
        unfold diagnoseNode at hd
        simp only at hd
        split at hd
        · cases hd
        split at hd
        · cases hd
        cases hd
        exact (List.mem_filter.1 hd').1)
      ∅ s.state.waiting { s.state with waiting := [] } [] hs.2.1 (fun n hn => by cases hn) hs.2.2.1
    have ha : _ ∧ _ := advance_after (p := s.base.project.with s.made) (pool := s.pool) (P := After b) (ns := b.nodes)
      (fun n hn done finished r hf hd he => by
        rw [hs.1] at hd
        refine ⟨n, hn, ?_, fun q hq d hdq hne hself hp hm => early_recorded hd ⟨q, hq, hdq⟩ (hf d hne) hself hp hm⟩
        unfold diagnoseNode at hd
        simp only at hd
        split at hd
        · cases hd
        split at hd
        · cases hd
        cases hd; rfl)
      ∅ s.state.waiting { s.state with waiting := [] } [] hs.2.1 hs.2.2.2.1 hs.2.2.2.2
    unfold Session.advance
    dsimp only
    split
    · split
      · exact ⟨⟨hs.1, hk.1, hk.2, ha⟩, fun r hr => by cases hr; exact ⟨s.asked, s.pool, by rw [← hs.1]⟩⟩
      · exact ⟨⟨hs.1, hk.1, hk.2, ha⟩, fun r hr => by cases hr⟩
    · exact ⟨⟨hs.1, hk.1, hk.2, ha⟩, fun r hr => by cases hr⟩
  have key : Fine x.1 ∧ ∀ r, x.2 = .done r → ∃ asked pool, r = result b asked pool x.1.state := by
    clear hr r
    induction h with
    | start =>
      have h0 : Fine { base := b, state := State.start b.nodes b.defective } := by
        refine ⟨rfl, fun n hn => hn, fun y hy => ?_, fun d hd => start_done _ _ d (fun h => hd ?_) (by simp), fun later a earlier e he => ?_⟩
        · have hy := b.defective_unexamined y (List.mem_reverse.1 hy)
          exact ⟨fun h => (Bool.false_ne_true (hy.symm.trans h)).elim, fun h => (Bool.false_ne_true (hy.symm.trans h)).elim⟩
        · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
          exact List.mem_map.2 ⟨y, List.mem_reverse.2 hy, e⟩
        · have hy : a ∈ b.defective.reverse := by
            have e : b.defective.reverse = later ++ a :: earlier := e
            rw [e]; exact List.mem_append_right _ List.mem_cons_self
          exact (Bool.false_ne_true ((b.defective_unexamined a (List.mem_reverse.1 hy)).symm.trans he)).elim
      unfold Session.start
      dsimp only
      split
      · exact step _ h0
      · exact ⟨h0, fun r hr => by cases hr⟩
    | next x answers _ ih =>
      unfold Session.next
      split
      · exact ⟨ih.1, fun r hr => by cases hr⟩
      · split
        · exact ⟨ih.1, fun r hr => by cases hr⟩
        · exact step _ ih.1
  exact ⟨key.2 r hr, key.1.2.2.1, key.1.2.2.2.2⟩

private theorem sources {sha : ByteArray → String} {b : Base sha} {st : State} {u : NodeReport}
    (hu : u ∈ joinSent b.sentFor (inOrder (b.nodes.map (·.name)) (settled b.sentFor (assumeAll st.finished.reverse)))) :
    ∃ ss : List NodeReport, (∀ s ∈ ss, (∃ a ∈ st.finished, Keeps (a.told (resting st.finished.reverse) (leaning st.finished.reverse)) s ∧ Keeps a s) ∧ (s.name = u.name ∨ b.sentFor s.name = some u.name) ∧
        (u.examined = true → s.examined = true) ∧ ∀ o ∈ s.obstacles, o ∈ u.obstacles) ∧
      (∀ q ∈ u.parts, ∃ s ∈ ss, q ∈ s.parts) ∧ ∀ d ∈ u.early, ∃ s ∈ ss, d ∈ s.early := by
  obtain ⟨ss, h1, h2⟩ := joinSent_sources hu
  refine ⟨ss, fun s hs => ⟨?_, (h1 s hs).2⟩, h2⟩
  obtain ⟨a, ha, k⟩ := settled_from (mem_inOrder.1 (h1 s hs).1)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
  exact ⟨c, List.mem_reverse.1 hc, k, (c.told_keeps _ _).trans k⟩

/-- 意味: 渡される診断で、列が契約の無い関数の型に頼るとされるノードは、`leaning` にある。 -/
private theorem leans_marked {sentFor : String → Option String} {names : List String} {rs : List NodeReport} {v : NodeReport}
    (hv : v ∈ joinSent sentFor (inOrder names (settled sentFor (assumeAll rs)))) (hm : v.leans = true) : (leaning rs).contains v.name = true := by
  have key : ∀ w ∈ settled sentFor (assumeAll rs), w.leans = true → (leaning rs).contains w.name = true := by
    intro w hw hl
    unfold settled at hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    obtain ⟨a, ia, f, -, rfl⟩ := shareLists_from ha
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 ia
    exact hl
  unfold joinSent at hv
  dsimp only at hv
  split at hv
  · exact key v (mem_inOrder.1 hv) hm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  have hc := key c (mem_inOrder.1 (List.mem_filter.1 hc).1)
  have same : ∀ ss, (c.withSent ss).name = c.name ∧ (c.withSent ss).leans = c.leans := fun ss => by
    unfold NodeReport.withSent; split <;> exact ⟨rfl, rfl⟩
  by_cases h : (sentFor c.name).isSome = true
  · simp only [h, ite_true] at hm ⊢
    exact hc hm
  · simp only [h, ite_false, (same _).1, (same _).2, Bool.false_eq_true] at hm ⊢
    exact hc hm

/-- 題名: 渡された診断で、調べたノードのクエリが読むテーブルは、どれも、そのクエリを持つノードの宣言された依存先にあるか、増分クエリの読む自分のテーブルか、そのテーブルについての妨げが挙がっているかのどれかである

**No undeclared read is passed over in the delivered result.** The statements around a query are not among these queries: they are refused by the conversion for what they read.
The statements around a view are a node of their own, told in the diagnosis of the view. What counts is what the node declares whose query it is (`Session.Asks`).

変数:
* `b` — 診断の始まりで決まったもの
* `x` — やりとりを重ねて到達した状態
* `r` — 渡された結果
* `u` — その中の、調べたノードの診断
* `q` — そのクエリの 1 つの診断
* `t` — クエリが読むテーブル -/
theorem undeclared_reported {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn) (h : Reachable b x) (r : Result) (hr : x.2 = .done r)
    {u : NodeReport} (hu : u ∈ r.nodes) (he : u.examined = true) {q : PartReport} (hq : q ∈ u.parts) (hs : q.part ≠ .statements) {t : String} (ht : t ∈ q.reads) :
    ∃ n ∈ b.nodes, (n.name = u.name ∨ b.sentFor n.name = some u.name) ∧ (∃ earlier, x.1.Asks n earlier q) ∧
      (t ∈ n.declaredDeps ∨ (t = n.name ∧ q.part = .incremental) ∨
        ∃ part, ∃ o ∈ u.obstacles, o.feature = (b.project.reference n part t).feature ∧ o.detail = (b.project.reference n part t).detail) := by
  obtain ⟨⟨asked, pool, rfl⟩, hg, -⟩ := done_good b x h r hr
  obtain ⟨ss, h1, h2, -⟩ := sources hu
  obtain ⟨s, hs', hq⟩ := h2 q hq
  obtain ⟨⟨a, ha, -, k⟩, hw, hx, ho⟩ := h1 s hs'
  obtain ⟨n, hn, e, hr⟩ := ((hg a ha).1.keeps k) (hx he) q hq hs t ht
  obtain ⟨later, earlier, hf⟩ := List.append_of_mem ha
  refine ⟨n, hn, by rw [e]; exact hw, ⟨earlier, later, a, hf, k.name.symm.trans e.symm, k.parts q hq⟩, hr.imp id (Or.imp id ?_)⟩
  rintro ⟨part, o, h3, h4⟩
  exact ⟨part, o, ho o h3, h4⟩

/-- 題名: 渡された診断で、調べたノードのクエリが、先に診断の済んでいた中に無いプロジェクトのほかのテーブルを読み、そのメタデータが渡されていれば、仮の列で調べたという妨げが、そのテーブルごとに挙がっている

**No table read ahead of its own diagnosis is passed over in the delivered result.** Which diagnoses came first is read from the state the exchange ended in (`Session.Asks`).

変数:
* `b` — 診断の始まりで決まったもの
* `x` — やりとりを重ねて到達した状態
* `r` — 渡された結果
* `u` — その中の、調べたノードの診断
* `q` — そのクエリの 1 つの診断
* `n` — そのクエリを持つノード
* `earlier` — `n` より先に済んだ診断
* `d` — クエリが読むテーブル。例: 依存先に宣言せずに読んだ、後の順番のテーブル -/
theorem early_reported {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn) (h : Reachable b x) (r : Result) (hr : x.2 = .done r)
    {u : NodeReport} (hu : u ∈ r.nodes) (he : u.examined = true) {q : PartReport} (hq : q ∈ u.parts) :
    ∃ n ∈ b.nodes, (n.name = u.name ∨ b.sentFor n.name = some u.name) ∧ ∃ earlier, x.1.Asks n earlier q ∧
      ∀ d ∈ q.reads, d ∉ earlier.map NodeReport.name → d ≠ n.name → (b.project.look d).isSome = true → (b.project.nodeMetadata[d]?).isSome = true →
        ∃ o ∈ u.obstacles, o.feature = .matter .assumedColumns ∧ o.detail = (assumedObstacle (d, d)).detail := by
  obtain ⟨⟨asked, pool, rfl⟩, hg, hl⟩ := done_good b x h r hr
  obtain ⟨ss, h1, h2, -⟩ := sources hu
  obtain ⟨s, hs, hq⟩ := h2 q hq
  obtain ⟨⟨a, ha, k, k'⟩, hw, hx, ho⟩ := h1 s hs
  have hea : a.examined = true := k'.examined ▸ hx he
  obtain ⟨later, earlier, hf⟩ := List.append_of_mem ha
  obtain ⟨n, hn, e, hrec⟩ := hl later a earlier hf hea
  obtain ⟨q', hq', e1, e2⟩ := k'.parts q hq
  refine ⟨n, hn, by rw [e, ← k'.name]; exact hw, earlier, ⟨later, a, hf, e.symm, q', hq', e1, e2⟩, fun d hd hne hself hp hm => ?_⟩
  have hd := hrec q' hq' d (e2 ▸ hd) hne hself hp hm
  obtain ⟨o, h3, h4⟩ := ((told_early _ _ a ((hg a ha).2 hea)).keeps k) (hx he) d (k'.early ▸ hd)
  exact ⟨o, ho o h3, h4⟩

/-- 題名: 渡された診断の、調べたノードのどれについても、依存先に宣言したテーブルか、クエリの読むテーブル（自分のテーブルも含む）の列が、直接に、またはほかのテーブルを通してメタデータによるものなら、仮の列で調べたという妨げが挙がっている

**No assumed column is passed over in the delivered result.** The node may read its own table, or the table of a node with a defect. A node with a defect itself is not examined.

変数:
* `b` — 診断の始まりで決まったもの
* `x` — やりとりを重ねて到達した状態
* `r` — 渡された結果
* `u` — その中の、調べたノードの診断
* `v` — その中の、列がメタデータによるテーブルの診断 -/
theorem assumed_reported {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn) (h : Reachable b x) (r : Result) (hr : x.2 = .done r)
    {u v : NodeReport} (hu : u ∈ r.nodes) (hv : v ∈ r.nodes) (he : u.examined = true) (hm : v.fromMetadata = true ∨ v.rests = true)
    (ht : v.name ∈ u.deps ∨ ∃ q ∈ u.parts, v.name ∈ q.reads) :
    ∃ o ∈ u.obstacles, o.feature = .matter .assumedColumns ∧ o.detail = (assumedObstacle (v.name, v.name)).detail := by
  obtain ⟨-, asked, pool, st, rfl⟩ := done_covers b x h r hr
  have h1 : ∀ u ∈ inOrder (b.nodes.map (·.name)) (settled b.sentFor (assumeAll st.finished.reverse)),
      ∀ v ∈ inOrder (b.nodes.map (·.name)) (settled b.sentFor (assumeAll st.finished.reverse)), Tells u v :=
    fun u hu v hv => settled_tells (fun _ hu _ hv => assumeAll_tells hu hv) (mem_inOrder.1 hu) (mem_inOrder.1 hv)
  refine joinSent_tells h1 hu hv he hm (List.mem_eraseDups.2 (List.mem_append.2 (ht.imp id fun ⟨q, hq, h⟩ => List.mem_flatMap.2 ⟨q, hq, h⟩)))

/-- 題名: 渡された診断で、調べたノードのクエリが読むほかのテーブルの列が、直接に、またはほかのテーブルを通して、契約の無い関数の型に頼るなら、そのことの妨げが挙がっている

**No column that rests on the type a statement writes for a function without a contract is passed on unmarked.**

変数:
* `b` — 診断の始まりで決まったもの
* `x` — やりとりを重ねて到達した状態
* `r` — 渡された結果
* `u` — その中の、調べたノードの診断
* `q` — そのクエリの 1 つの診断
* `v` — その中の、列が契約の無い関数の型に頼るテーブルの診断 -/
theorem stated_reported {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn) (h : Reachable b x) (r : Result) (hr : x.2 = .done r)
    {u v : NodeReport} (hu : u ∈ r.nodes) (hv : v ∈ r.nodes) (he : u.examined = true) (hm : v.leans = true) {q : PartReport} (hq : q ∈ u.parts) (ht : v.name ∈ q.reads)
    (hn : b.sentFor v.name = none) (hne : v.name ≠ u.name) :
    ∃ o ∈ u.obstacles, o.feature = .matter .statedColumns ∧ o.detail = (statedObstacle v.name).detail := by
  obtain ⟨⟨asked, pool, rfl⟩, -, -⟩ := done_good b x h r hr
  have hv := leans_marked hv hm
  obtain ⟨ss, h1, h2, -⟩ := sources hu
  obtain ⟨s, hs, hq⟩ := h2 q hq
  obtain ⟨⟨a, ha, k, k'⟩, hw, hx, ho⟩ := h1 s hs
  obtain ⟨q', hq', -, e2⟩ := k'.parts q hq
  have hsv : v.name ≠ a.name := by
    rw [← k'.name]
    rintro e
    rcases hw with hw | hw
    · exact hne (e.trans hw)
    · rw [← e, hn] at hw; cases hw
  obtain ⟨o, h3, h4, h5⟩ := told_stated (resting _) _ a (k'.examined ▸ hx he) hq' (e2 ▸ ht) hv hsv
  obtain ⟨o', h6, h7, h8⟩ := k.obstacles o h3
  exact ⟨o', ho o' h6, h7.trans h4, h8.trans h5⟩

/-- 題名: 渡された診断には、診断の対象にしたノードがすべて現れる。ビューの前後の文だけのノードは、そのビューの診断にまとめられて現れることがある

**No node is lost.** Whatever the analyzer answered, a delivered diagnosis has every node
that was to be diagnosed, those with a defect in the artifact among them: the whole project, or
what the named target depends on (`begin`).

変数:
* `b` — 診断の始まりで決まったもの
* `x` — やりとりを重ねて到達した状態
* `r` — 渡された結果 -/
theorem all_nodes_reported {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn)
    (h : Reachable b x) (r : Result) (hr : x.2 = .done r) :
    ∀ n ∈ b.names, ∃ x ∈ r.nodes, x.name = n ∨ b.sentFor n = some x.name :=
  (done_covers b x h r hr).1

/-- 題名: 成果物のどのノードも、渡された診断に現れる。対象を指定したときは、対象とその依存先のすべてが現れる。ビューの前後の文だけのノードは、そのビューの名前で現れることがある

**Every node of the artifact is reported**: diagnosed, or named with its defect. With a named target,
every node the target reaches by declared dependencies.

変数:
* `b` — 診断の始まりで決まったもの
* `x` — やりとりを重ねて到達した状態
* `r` — 渡された結果
* `n` — 成果物のノードの一つ -/
theorem every_node_reported {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn)
    (h : Reachable b x) (r : Result) (hr : x.2 = .done r) (n : RawNode) (hn : n ∈ b.content.nodes)
    (ht : ∀ t, b.target = some t → n.name ∈ reachableNodes b.given b.content t) :
    ∃ x ∈ r.nodes, x.name = n.name ∨ b.sentFor n.name = some x.name :=
  all_nodes_reported b x h r hr n.name (List.mem_append.2 (b.covers n hn ht))

/-- 題名: プロジェクト全体の診断では、どの対象にも、同じ名前のノードの診断がある -/
theorem targets_reported {sha : ByteArray → String} (b : Base sha) (x : Session sha × Turn)
    (h : Reachable b x) (r : Result) (hr : x.2 = .done r) (hb : b.target = none) (t : TargetReport) (ht : t ∈ r.targets) :
    t.name ∈ r.nodes.map (·.name) := by
  obtain ⟨hall, asked, pool, st, rfl⟩ := done_covers b x h r hr
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ht
  have hname : ∀ rs f, (judgeOne b (b.once pool) asked pool rs f n).name = n.name := by
    intro rs f; unfold judgeOne; dsimp only; split <;> rfl
  simp only [Thunk.get]
  rw [hname]
  have key : n.name ∈ b.names → (b.sentFor n.name).isNone = true → n.name ∈ (result b asked pool st).nodes.map (·.name) := fun h1 h2 => by
    obtain ⟨y, hy, he⟩ := hall _ h1
    rcases he with he | he
    · exact List.mem_map.2 ⟨y, hy, he⟩
    · rw [he] at h2; cases h2
  suffices h : n.name ∈ b.names ∧ (b.sentFor n.name).isNone = true from key h.1 h.2
  unfold targetsOf at hn
  split at hn
  · cases hn
  rw [hb] at hn
  refine ⟨?_, (Bool.and_eq_true_iff.1 (List.mem_filter.1 hn).2).2⟩
  rcases List.mem_append.1 (List.mem_filter.1 hn).1 with hn | hn
  · exact List.mem_append_left _ (List.mem_map_of_mem hn)
  · obtain ⟨d, hd, hl⟩ := List.mem_filterMap.1 hn
    rw [← b.given_eq, Nodes.of_look] at hl
    have : n.name = d.name := by simpa using List.find?_some hl
    exact List.mem_append_right _ (List.mem_map.2 ⟨d, hd, this.symm⟩)

end Flowtract.Assess

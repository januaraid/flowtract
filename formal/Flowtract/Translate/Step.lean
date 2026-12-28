import Flowtract.Translate.Notices
import Flowtract.Translate.HandedOver
import Flowtract.Translate.SwapCheck
import Flowtract.Translate.SpanCheck
import Flowtract.Translate.BesideCheck
import Flowtract.Translate.Dropped
import Flowtract.Translate.Render
import Flowtract.Translate.Scripts
import Flowtract.Translate.HookMade
import Flowtract.Translate.BranchCheck
import Flowtract.Translate.Readings
import Flowtract.Translate.Evaluations
import Flowtract.Translate.FormsWritten
import Flowtract.GoogleSql.Tree.PipelineSim
import Flowtract.GoogleSql.Core.Exact
import Flowtract.GoogleSql.Core.ViewReads
import Flowtract.GoogleSql.Tree.Mentions
import Flowtract.GoogleSql.Tree.Pruned
import Flowtract.GoogleSql.Tree.Answered
import Flowtract.GoogleSql.Tree.SignedAll
import Flowtract.GoogleSql.Tree.Script.Plan
import Flowtract.GoogleSql.Tree.Script.Lone
import Flowtract.GoogleSql.Tree.Script.Shared
import Flowtract.GoogleSql.Tree.Script.CopyLaid
import Flowtract.GoogleSql.Tree.Script.Shown
import Flowtract.GoogleSql.PartitionBy

/-!
# Flowtract.Translate.Step — the operation `translate`, one step at a time

`translate` converts the compiled SQL of one target and of its dependency closure into the formal
model. The pinned analyzer module, which the shell runs, analyses SQL. Everything else — what is asked
of the analyzer, what its answers mean, and the whole judgement with its exit code — is the function
`step` of this file, run as it is by the executable `flowtract-translate`.

`step` is pure and keeps no state. The shell calls it with everything it has: the command line as typed
and the content of the compiled artifacts, the declared schemas and contracts, what it observed of the
analyzer and its runtime, the descriptor set, and the answers to every request so far. `step` answers with
the requests it still needs (`need`) or with the end of the run.

## The number of rounds

Every `need` states `roundsLeft`, an upper bound of the number of further ones: `requestLimit` without the answers given
so far (`step_need`). A round answers at least one request, so the value falls from one `need` to the next and the rounds
end (`rounds_fall`). How many rounds a pipeline takes is not known in advance: what a script asks for depends on its
statements. A `need` whose `roundsLeft` is not smaller than that of the one before is a failure of the tool (5); the shell
checks it.

## The order of the judgement

0. Before the first step the shell asks for the judgement of the command line alone (`proceed?`) and
   obtains the schemas and contracts from the Lean project (`flowtract-model`). A project the generator
   cannot use ends the run there; that end is decided by the shell from the exit code of the generator.
1. **The command line** (`invocation`, `checkHandOver`): wrong use is 2.
2. **The reading of the artifacts**, unchanged (`Adapter.readAnswer`): what `read` refuses is refused here
   with the same outcome.
3. **The analyzer, its runtime and the descriptor set** must be the pinned ones: otherwise 5.
4. **The declared schemas and contracts**: the documents must be readable and have the digest stated for
   them (5: our own program wrote them); a type nested too deeply is 4; declarations must be well formed,
   every external input needs one and no node of the project may have one (3). A declared version of a table of the closure or of an
   input (`Tree.Past`) is an input, too (`versionsOf`); a statement that reads a version without a declaration is 4, in step 7.
   A wildcard table that a table of the closure belongs to is 4 (`checkWildcards`).
   A dbt seed is an external input; a declaration that contradicts the artifact is 3 (`checkSeeds`).
5. **The kinds of the nodes** (`checkKinds`): a logical or materialized view with an update or a column that is NOT NULL is 4. Other SQL beside the
   query of a view is judged in step 7 (`viewStep`): it is 4 unless it changes neither rows nor columns.
   A table that a program makes, without SQL, needs an external contract (`queryOf`): without one it is 4, and one that does not fit is 3.
   With one, a query written from the contract and the declared dependencies takes the place of the missing SQL (`standIn`).
6. **The tables each query mentions** (`roundA`): the declared dependencies and the tables the SQL mentions
   must agree (`Dependency.checkClosure`), otherwise 3. A dependency on a Dataform assertion orders the runs only
   and takes no part. A name of one part in the query of a node of several statements is a temporary table that an earlier
   statement makes, and a table that the statements around the query make anew before they use it is theirs too; both are left to step 7 (`Mentioned.refs`).
7. **Each node, in dependency order** (`nodeStep`). The request holds the declared schemas, the outputs of the
   nodes before it, and the declarations made of the contracts (`ask`; a declaration that cannot be made
   is 3, one the analyzer does not take is 4). A statement the analyzer rejects is 4 with its message
   verbatim: whether the SQL is invalid or this build does not accept it cannot be told apart. A trap, a
   failure or an unreadable answer is 5. The answer is read as a tree (`Tree.read`) and converted
   (`Tree.Stmt.conv`), so that a node that cannot be handled ends the run at once, with every reason found in it
   (`Tree.Stmt.reasons`); the message says that there can be more.
8. **The whole pipeline** is converted once more, as one value, by `Tree.Pipeline.conv` (`finished`). The result
   of the run is the result of this one function, which the theorems are about. A materialized view whose stored rows could differ
   from its query is 4 (`cachedFault?`).

## A dependency that is no table

A model, or a routine that is an external function, can be a declared dependency. The analyzer does not
list it among the tables of the statement. If a contract names it and it is no node of the project, it
is no table to declare; that the statement calls it is checked on the converted query. A model
that a node of the project creates belongs to the closure, and such a node is outside the supported range.

## Resource limits

The limits of the invocation are stated to the shell before anything is started (`proceed?`), with the end of
the run for each (`interruptedFinal`: 5, nothing translated, no file). The memory of the analyzer is
the fixed limit of the pinned runtime, which the option does not change; a smaller limit is refused (3) rather
than ignored. Enforcing the limits is done by the shell and is not proved.

## Proved and trusted

Proved about `step`: `Flowtract.Translate.StepSound`, `Faithful` and `Refusal`. An answer of the analyzer repeats
neither the SQL nor the catalog, so it is matched with its request by the identifier the shell returns with
it, and by nothing else. That the shell sent the bytes of the request, returned those of the answer, and
hands the same answers to every call of a run is trusted (`trustStatements`).
-/

namespace Flowtract.GoogleSql.Core

/-- 題名: ビューをその場所に置いた計画が外部の処理を呼び出すのは、問い合わせ自身か、読むビューが呼び出すときである -/
theorem Rel.callees_inline : ∀ (q : Rel) (v : String → Option Rel),
    (q.inline v).callees ≠ [] ↔ q.callees ≠ [] ∨ ∃ n ∈ q.tables, ∃ r, v n = some r ∧ r.callees ≠ []
  | .scan n, v => by
    show ((v n).getD (.scan n)).callees ≠ [] ↔ _
    cases h : v n <;> simp [Rel.callees, Rel.tables, h]
  | .values .., _ => by simp [Rel.inline, Rel.callees, Rel.tables]
  | .filter _ q, v | .project _ q, v | .agg _ _ q, v | .window _ _ _ _ q, v | .unnest _ _ q, v | .distinct q, v | .limit _ _ q, v => by
    simp only [Rel.inline, Rel.callees, Rel.tables, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not, Rel.callees_inline q, or_assoc]
  | .call _ _ _ q, v | .rowwise _ _ _ _ q, v | .table _ _ q, v => by simp [Rel.inline, Rel.callees]
  | .join _ _ _ _ l r, v | .union l r, v | .apply _ _ l r, v => by
    simp only [Rel.inline, Rel.callees, Rel.tables, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not, List.mem_append, Rel.callees_inline l,
      Rel.callees_inline r, or_and_right, exists_or]
    simp only [or_assoc, or_left_comm]
  | .recur _ l r, v => by
    simp only [Rel.inline, Rel.callees, Rel.tables, ne_eq, List.append_eq_nil_iff, Classical.not_and_iff_not_or_not, List.mem_append, Rel.callees_inline l,
      Rel.callees_inline r, recur_reads (P := fun q => q.callees ≠ []) r, or_and_right, exists_or]
    simp only [or_assoc, or_left_comm]

end Flowtract.GoogleSql.Core

namespace Flowtract.Translate

open Flowtract.Adapter (Json Answer RawNode Content)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Core (SqlType Rel Callee Closure)
open Flowtract.GoogleSql.Tree (ReadRefusal Refusals)

/-! ## The contracts of the project -/

/-- 意味: 契約の文書を読み、識別値を計算し直して確かめる。契約の無い `VECTOR_SEARCH` の呼び出しがあれば、その契約を加える。 -/
def contractsOf (sha : ByteArray → String) (i : StepInput) : M (List ContractDecl) :=
  match i.contracts with
  | none => .ok (withSearches [] i.made)
  | some (_, doc, digest) =>
    match contractsOfJson doc with
    | .error e =>
      if e = Schema.nestedTooDeeply then stopUnsupported "" "contract" ("a type is nested deeper than " ++ toString Schema.maxDepth ++ " levels")
      else stopFailed ("the document of the contracts cannot be read: " ++ e)
    | .ok cs =>
      if sha ((contractsJson cs).render ++ "\n").toUTF8 ≠ digest then stopFailed "the contracts handed over do not have the digest stated for them"
      else .ok (withSearches cs i.made)


/-- 意味: 解析器の答えを見る前に決まること。`external` は、契約が名前を挙げる、表でない依存先（モデルとルーチン）。 -/
structure Fixed where
  static : Static
  contracts : List ContractDecl
  external : List String
  /-- The declared tables, whether the closure reads them or not (`StepInput.declared`). -/
  declared : List Schema.Table

/-- 意味: 宣言のうち、行が期限で消えるもの（`StepInput.ages`）。 -/
def Fixed.ages (f : Fixed) : List Schema.Table := agesOf f.declared

/-- Without the dependencies that are no tables. -/
def tablesOnly (external : List String) (n : RawNode) : RawNode := { n with declaredDeps := n.declaredDeps.filter (¬ external.contains ·) }

/-- Steps 1 to 5, with the contracts. -/
def fixed (sha : ByteArray → String) (i : StepInput) : M Fixed := do
  let inv ← invocation i.read.options
  checkHandOver i inv
  let (report, tr) ← targetReading i
  let content := report.reading.extraction.content
  checkBundle sha i
  let (declared, schemasDigest) ← declaredSchemas sha i content
  let cs ← contractsOf sha i
  let external := tr.sources.filter fun n => isExternal cs n && !declared.any (·.table = n)
  let sources ← sourcesOf declared (tr.sources.filter (¬ external.contains ·))
  checkWildcards sources tr.closure
  let nodes ← closureNodes content tr.closure
  checkKinds nodes
  let sqls ← nodeSqls cs nodes
  let sources := (sources ++ versionsOf declared tr.sources tr.closure).map (aged (agesOf declared))
  checkSeeds report.reading.fileTables sources
  pure ⟨⟨inv, report, tr, schemasDigest, sources, sqls⟩, cs, external, declared⟩

/-- Step 6: round A, and the declared dependencies against the tables the SQL mentions. -/
def prepared (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (f : Fixed) : M (List Mentioned × Dependency.Graph) := do
  checkResponses (f.static.sqls.map (·.1)) responses
  let asked ← namesRequests ds f.static.sqls
  let mentioned ← roundA ds responses f.static.sqls asked
  let content := { f.static.content with nodes := f.static.content.nodes.map (tablesOnly f.external) }
  let g := graphOf sha content mentioned
  if !Dependency.checkClosure g f.static.tr.name f.static.tr.closure then stopInput (closureDiagnosis (seenIn f.static.content) g f.static.tr.closure)
  pure (mentioned, g)

/-! ## The names of the output columns -/

/-- 意味: 出力の列の名前を断る理由。名前が無いか解析器が付けた名前、BigQuery が列の名前に使わせない文字を含む名前（`Schema.columnName`）、BigQuery が表で予約している名前、
大文字と小文字だけが違う重複（`É` と `é` のような、ASCII の外の文字も含む）。 -/
def nameFault? : List String → Option String
  | [] => none
  | n :: ns =>
    if n = "" ∨ n.startsWith "$" then some "an output column has no name of its own"
    else if !Schema.columnName n then
      some ("the output column name " ++ n ++ " cannot be the name of a column of a BigQuery table: by the documentation a name has at most 300 characters, each a letter or digit of any language, a space or one of _ - & % = + : ' < > # |")
    else if Schema.reservedName n then
      some ("the output column name " ++ n ++ " begins like a name BigQuery reserves")
    else if ns.any (fold · = fold n) then some ("two output columns are named " ++ n ++ " (letter case ignored)")
    else match ns.find? fun m => LetterCase.letterKey m = LetterCase.letterKey n with
      | some m => some ("the output columns " ++ n ++ " and " ++ m ++ " differ at most in the case of letters: BigQuery finds them as two columns in a query, and refuses a table that has both")
      | none => nameFault? ns

/-- 意味: 並びの名前を `fold` と `letterKey` でそろえた形の集まりと、`nameFault?` の答え。後ろから 1 度だけたどり、そろえた形は、列ごとに 1 度だけ作る。 -/
def nameScan : List String → Std.HashSet String × Std.HashSet (List Char) × Option String
  | [] => (∅, ∅, none)
  | n :: ns =>
    let (a, b, later) := nameScan ns
    let f := fold n
    let k := LetterCase.letterKey n
    (a.insert f, b.insert k,
      if n = "" ∨ n.startsWith "$" then some "an output column has no name of its own"
      else if !Schema.columnName n then
        some ("the output column name " ++ n ++ " cannot be the name of a column of a BigQuery table: by the documentation a name has at most 300 characters, each a letter or digit of any language, a space or one of _ - & % = + : ' < > # |")
      else if Schema.reservedName n then
        some ("the output column name " ++ n ++ " begins like a name BigQuery reserves")
      else if a.contains f then some ("two output columns are named " ++ n ++ " (letter case ignored)")
      else if b.contains k then nameFault? (n :: ns)
      else later)

theorem nameScan_eq : ∀ l : List String,
    (∀ x, (nameScan l).1.contains x = (l.map fold).contains x) ∧ (∀ x, (nameScan l).2.1.contains x = (l.map LetterCase.letterKey).contains x) ∧
      (nameScan l).2.2 = nameFault? l
  | [] => ⟨fun x => by simp [nameScan], fun x => by simp [nameScan], rfl⟩
  | n :: ns => by
    obtain ⟨ha, hb, hr⟩ := nameScan_eq ns
    refine ⟨fun x => ?_, fun x => ?_, ?_⟩
    · show ((nameScan ns).1.insert (fold n)).contains x = _
      rw [Std.HashSet.contains_insert, ha, List.map_cons, List.contains_cons, Bool.beq_comm]
    · show ((nameScan ns).2.1.insert (LetterCase.letterKey n)).contains x = _
      rw [Std.HashSet.contains_insert, hb, List.map_cons, List.contains_cons, Bool.beq_comm]
    · have ha : (nameScan ns).1.contains (fold n) = ns.any (fold · = fold n) := by
        rw [ha, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map, List.any_eq_true]; simp only [decide_eq_true_eq]
      show (if _ then _ else if _ then _ else if _ then _ else if _ then _ else if _ then _ else (nameScan ns).2.2) = _
      rw [ha, hr]
      by_cases h : (nameScan ns).2.1.contains (LetterCase.letterKey n) = true
      · rw [ite_eq_left h]; unfold nameFault?; repeat' split
        all_goals first | rfl | contradiction
      · have hf : ns.find? (fun m => LetterCase.letterKey m = LetterCase.letterKey n) = none := List.find?_eq_none.2 fun m hm => by
          rw [hb, List.contains_iff_mem, List.mem_map] at h
          simpa using fun e => h ⟨m, hm, e⟩
        rw [ite_eq_right h, nameFault?, hf]

/-- `nameFault?` in one pass over the names. -/
def nameFaultOnce? (l : List String) : Option String := (nameScan l).2.2

/-- The compiled form. `assess` asks for the names of every node of every closure, and for those of each suffix of the columns of a refused statement (`Walk.nameFaults`). -/
@[csimp] theorem nameFault_once : @nameFault? = @nameFaultOnce? := funext fun l => (nameScan_eq l).2.2.symm

/-- 意味: 出力の列を断る理由。名前のほか、テーブルに保存できない型。 -/
def columnFault? (cols : List (String × SqlType)) : Option String :=
  match nameFault? (cols.map (·.1)) with
  | some f => some f
  | none => (cols.find? (!·.2.exists)).map fun c => "the output column " ++ c.1 ++ " has the type " ++ c.2.text ++ ", which BigQuery cannot store"

/-- 意味: どの名前も、BigQuery の列の名前に書ける文字だけからなり、どの 2 つも、大文字と小文字の違いを除いても異なること。 -/
def NamesFit (l : List String) : Prop :=
  (∀ n ∈ l, n ≠ "" ∧ Schema.columnName n = true) ∧ (l.map fold).Nodup ∧ (l.map LetterCase.letterKey).Nodup

/-- What a list of names without a fault is. -/
theorem nameFault_none : ∀ {l : List String}, nameFault? l = none → NamesFit l
  | [], _ => ⟨nofun, List.nodup_nil, List.nodup_nil⟩
  | n :: ns, h => by
    unfold nameFault? at h
    split at h; · cases h
    rename_i h1
    split at h; · cases h
    rename_i h2
    split at h; · cases h
    split at h; · cases h
    rename_i h4
    split at h; · cases h
    rename_i h5
    obtain ⟨i1, i2, i3⟩ := nameFault_none h
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨fun e => h1 (.inl e), by simpa using h2⟩
      · exact i1 m hm
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => h4 ?_, i2⟩
      obtain ⟨m, hm, e⟩ := List.mem_map.1 hm
      exact List.any_eq_true.2 ⟨m, hm, by simpa using e⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, i3⟩
      obtain ⟨m, hm, e⟩ := List.mem_map.1 hm
      exact absurd (decide_eq_true e) (List.find?_eq_none.1 h5 m hm)

/-- 意味: 出力の列を断る理由（`columnFault?`）。`files` は、外部テーブルであること。そのときは、最後の列が疑似列 `_FILE_NAME` であってよい。 -/
def writtenFault? (files : Bool) (cols : List (String × SqlType)) : Option String :=
  if files = true ∧ (cols.map (·.1)).getLast? = some fileNameColumn then
    match columnFault? cols.dropLast with
    | some t => some t
    | none =>
      if (((cols.map (·.1)).map fold).Nodup ∧ ((cols.map (·.1)).map LetterCase.letterKey).Nodup) ∧ cols.all (·.2.exists) then none
      else some ("two columns are named " ++ fileNameColumn)
  else columnFault? cols

theorem columnFault_none {cols : List (String × SqlType)} (h : columnFault? cols = none) : NamesFit (cols.map (·.1)) := by
  unfold columnFault? at h
  split at h
  · cases h
  · rename_i h1; exact nameFault_none h1

theorem writtenFault_none {files : Bool} {cols : List (String × SqlType)} (h : writtenFault? files cols = none) : NamesFit (cols.map (·.1)) := by
  unfold writtenFault? at h
  split at h
  · rename_i hl
    split at h
    · cases h
    · rename_i h1
      split at h
      · rename_i h2
        refine ⟨fun n hn => ?_, h2.1⟩
        obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.1 hl.2
        have hd : (cols.map (·.1)).dropLast = ys := by rw [hy, List.dropLast_concat]
        rw [hy, ← hd] at hn
        rcases List.mem_append.1 hn with hn | hn
        · exact (columnFault_none h1).1 n (by rw [List.map_dropLast]; exact hn)
        · cases List.mem_singleton.1 hn; decide +kernel
      · cases h
  · exact columnFault_none h

theorem writtenFault_types {files : Bool} {cols : List (String × SqlType)} (h : writtenFault? files cols = none) : ∀ c ∈ cols, c.2.exists = true := by
  intro c hc
  unfold writtenFault? at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i h2; exact List.all_eq_true.1 h2.2 c hc
      · cases h
  · unfold columnFault? at h
    split at h
    · cases h
    · simpa using List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) c hc

/-! ## Tables at an earlier point in time (`Tree.Past`) -/

/-- 意味: `runsOf` の問い合わせに、それを持つノードの名前を付けたもの。マテリアライズドビューの 2 度の計算は、別の名前にする。 -/
def namedRuns : GoogleSql.Core.Stage → List (List (String × Rel))
  | .result q _ | .view q _ => [[("", q)]]
  | .cached q _ => [[("kept", q), ("", q)]]
  | .script s _ => [s.map fun x => (x.1, x.2.1)]
  | .update u => [u.create, u.update, u.refresh.getD []].map (·.map fun x => (x.1, x.2.1))

/-- 意味: 名前 `n` のテーブルを読む文の、ノードの 1 回の実行での数の最大。1 つの文のいくつかの問い合わせ（`Tree.statementOf`）は、1 つに数える。問い合わせが読む
テーブルは、`reads` が答える。 -/
def readers (reads : Rel → List String) (n : String) (x : GoogleSql.Core.Stage) : Nat :=
  ((namedRuns x).map fun qs => ((qs.filter fun q => (reads q.2).contains n).map fun q => GoogleSql.Tree.statementOf q.1).eraseDups.length).foldl max 0

/-- 意味: 名前 `n` が書かれている文の数。論理ビューの定義も数える。 -/
def writtenIn (n : String) (es : GoogleSql.Core.Stages) : Nat := (es.map fun x => readers Rel.tables n x.2).foldl (· + ·) 0

/-- 意味: パイプラインの 1 回の実行で、名前 `n` のテーブルを読む文の数。論理ビューは、それを読む文の中で読む。マテリアライズドビューは、作成と更新のとき、読まれるとき、
それを読む文の中で読む。 -/
def readIn (n : String) : GoogleSql.Core.Views → GoogleSql.Core.Stages → Nat
  | _, [] => 0
  | vs, (m, .view q _) :: es => readIn n ((m, vs.plan q) :: vs) es
  | vs, (m, .cached q cs) :: es => readers (fun q => (vs.plan q).tables) n (.cached q cs) + readIn n ((m, vs.plan q) :: vs) es
  | vs, (_, x) :: es => readers (fun q => (vs.plan q).tables) n x + readIn n vs es

/-- 意味: `readIn` と同じ数を、どのビューも 1 回だけ開いて求めたもの。`ms` は、ビューのもとのテーブルの名前。 -/
def readInBy (n : String) : GoogleSql.Core.ViewBases → GoogleSql.Core.Stages → Nat
  | _, [] => 0
  | ms, (m, .view q _) :: es => readInBy n ((m, q.bases ms) :: ms) es
  | ms, (m, .cached q cs) :: es => readers (·.bases ms) n (.cached q cs) + readInBy n ((m, q.bases ms) :: ms) es
  | ms, (_, x) :: es => readers (·.bases ms) n x + readInBy n ms es

theorem readers_bases {vs : GoogleSql.Core.Views} {ms : GoogleSql.Core.ViewBases} (h : vs.RestOn ms) (n : String) (x : GoogleSql.Core.Stage) :
    readers (·.bases ms) n x = readers (fun q => (vs.plan q).tables) n x := by
  have e : ∀ q : Rel, (q.bases ms).contains n = (vs.plan q).tables.contains n := fun q => by
    rw [Rel.bases_eq h, Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_eraseDups]
  have e : (fun q : String × Rel => (q.2.bases ms).contains n) = fun q => (vs.plan q.2).tables.contains n := funext fun q => e q.2
  unfold readers
  rw [e]

theorem readInBy_eq (n : String) : ∀ (es : GoogleSql.Core.Stages) {vs : GoogleSql.Core.Views} {ms : GoogleSql.Core.ViewBases}, vs.RestOn ms →
    readInBy n ms es = readIn n vs es
  | [], _, _, _ => rfl
  | (m, .view q _) :: es, _, _, h => readInBy_eq n es (h.cons m q)
  | (m, .cached q _) :: es, _, _, h => by simp only [readInBy, readIn, readers_bases h, readInBy_eq n es (h.cons m q)]
  | (_, .result ..) :: es, _, _, h | (_, .script ..) :: es, _, _, h | (_, .update _) :: es, _, _, h => by
    simp only [readInBy, readIn, readers_bases h, readInBy_eq n es h]

/-- 意味: 過去の版の名前 `n` が、パイプラインの 1 回の実行の中で、ただ 1 つの時点を指すこと。時点が名前に入っているか、
書かれているのが 1 つの文だけで、それを読む文も 1 つだけのとき。 -/
def oneMoment (es : GoogleSql.Core.Stages) (n : String) : Bool :=
  n != GoogleSql.Tree.current n ++ String.ofList GoogleSql.Tree.pastMark || (writtenIn n es ≤ 1 && readIn n [] es ≤ 1)

/-- 意味: `oneMoment` と同じ判定。どのビューも 1 回だけ開く。 -/
def oneMomentBy (es : GoogleSql.Core.Stages) (n : String) : Bool :=
  n != GoogleSql.Tree.current n ++ String.ofList GoogleSql.Tree.pastMark || (writtenIn n es ≤ 1 && readInBy n [] es ≤ 1)

/-- 題名: どのビューも 1 回だけ開く、過去の版がただ 1 つの時点を指すかの判定は、定義どおりの判定と同じである -/
@[csimp] theorem oneMoment_eq_by : @oneMoment = @oneMomentBy := by
  funext es n; unfold oneMoment oneMomentBy; rw [readInBy_eq n es .nil]

/-- 意味: 内容の名前 `n` の、もとのテーブル。過去の版と、パイプラインの処理の後の内容から、印を除く。 -/
def heldBy (moved : List String) (n : String) : String := (moved.find? fun m => GoogleSql.Core.after m == n).getD (GoogleSql.Tree.current n)

/-- 意味: 名前 `names` のうち、もとのテーブルが同じで時点の違うものが 2 つ以上あり、問い合わせ `q` にその両方は書かれていない、過去の版の、もとのテーブル。無ければ「なし」。 -/
def momentsAmong (moved : List String) (q : Rel) (names : List String) : Option String :=
  (names.find? fun n => GoogleSql.Tree.current n != n &&
    names.any fun m => m != n && heldBy moved m == GoogleSql.Tree.current n && !(q.tables.contains m && q.tables.contains n)).map GoogleSql.Tree.current

/-- 意味: 問い合わせ `q` が、書かれた名前だけなら 1 つの時点で読むのに、ビュー `vs` を開くと 2 つ以上の時点で読むテーブル。無ければ「なし」。 -/
def momentsOf (moved : List String) (vs : GoogleSql.Core.Views) (q : Rel) : Option String :=
  momentsAmong moved q (vs.plan q).tables.eraseDups

/-- **One statement that reaches a table at more than one point in time, through a view.** Written in one statement, this is not possible: "a single query
statement cannot refer to a single table at more than one point in time, including the current time" (the section FOR SYSTEM_TIME AS OF of the query syntax).
What BigQuery does where one of the reads stands in a view is not stated there, so such a statement is refused.

意味: ビューを開くと、同じテーブルを 2 つ以上の時点で読む文のあるノードと、そのテーブル。無ければ「なし」。 -/
def momentsIn (moved : List String) : GoogleSql.Core.Views → GoogleSql.Core.Stages → Option (String × String)
  | _, [] => none
  | vs, (n, x) :: es => ((runsOf x).flatten.findSome? (momentsOf moved vs)).map (n, ·) |>.or <| match x with
    | .view q _ | .cached q _ => momentsIn moved ((n, vs.plan q) :: vs) es
    | _ => momentsIn moved vs es

/-- 意味: `momentsIn` と同じ答えを、どのビューも 1 回だけ開いて求めたもの。`ms` は、ビューのもとのテーブルの名前。 -/
def momentsInBy (moved : List String) : GoogleSql.Core.ViewBases → GoogleSql.Core.Stages → Option (String × String)
  | _, [] => none
  | ms, (n, x) :: es => ((runsOf x).flatten.findSome? fun q => momentsAmong moved q (q.bases ms)).map (n, ·) |>.or <| match x with
    | .view q _ | .cached q _ => momentsInBy moved ((n, q.bases ms) :: ms) es
    | _ => momentsInBy moved ms es

/-- 題名: どのビューも 1 回だけ開いて求めた、同じテーブルを 2 つ以上の時点で読むノードは、定義どおりのものと同じである -/
theorem momentsInBy_eq (moved : List String) : ∀ (es : GoogleSql.Core.Stages) {vs : GoogleSql.Core.Views} {ms : GoogleSql.Core.ViewBases}, vs.RestOn ms →
    momentsInBy moved ms es = momentsIn moved vs es
  | [], _, _, _ => rfl
  | (n, x) :: es, vs, ms, h => by
    have e : (fun q => momentsAmong moved q (q.bases ms)) = momentsOf moved vs := funext fun q => by rw [momentsOf, Rel.bases_eq h]
    unfold momentsInBy momentsIn
    rw [e]
    cases x with
    | view q _ | cached q _ => exact congrArg _ (momentsInBy_eq moved es (h.cons n q))
    | _ => exact congrArg _ (momentsInBy_eq moved es h)

/-- 意味: ノードの並びの後で開けるビュー。`vs` は、その前に開けるもの。 -/
def viewsAfter : GoogleSql.Core.Views → GoogleSql.Core.Stages → GoogleSql.Core.Views
  | vs, [] => vs
  | vs, (n, .view q _) :: es | vs, (n, .cached q _) :: es => viewsAfter ((n, vs.plan q) :: vs) es
  | vs, _ :: es => viewsAfter vs es

theorem momentsIn_none {moved : List String} {n : String} {x : GoogleSql.Core.Stage} {post : GoogleSql.Core.Stages} :
    ∀ {pre : GoogleSql.Core.Stages} {vs : GoogleSql.Core.Views}, momentsIn moved vs (pre ++ (n, x) :: post) = none →
      ∀ q ∈ (runsOf x).flatten, momentsOf moved (viewsAfter vs pre) q = none
  | [], vs, h => by
    simp only [List.nil_append, momentsIn, Option.or_eq_none_iff, Option.map_eq_none_iff, List.findSome?_eq_none_iff] at h
    exact h.1
  | (m, y) :: pre, vs, h => by
    simp only [List.cons_append, momentsIn, Option.or_eq_none_iff] at h
    have h := h.2
    cases y <;> exact momentsIn_none (pre := pre) h

theorem momentsOf_none {moved : List String} {vs : GoogleSql.Core.Views} {q : Rel} (h : momentsOf moved vs q = none) {a b : String}
    (ha : a ∈ (vs.plan q).tables) (hb : b ∈ (vs.plan q).tables) (hv : GoogleSql.Tree.current a ≠ a) (he : heldBy moved b = GoogleSql.Tree.current a) :
    b = a ∨ b ∈ q.tables ∧ a ∈ q.tables := by
  have h1 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) a (List.mem_eraseDups.2 ha)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hv, not_false_eq_true, true_and, List.any_eq_true, not_exists, not_and] at h1
  by_cases hn : b = a
  · exact .inl hn
  · simpa [he, hn, hb] using h1 b (List.mem_eraseDups.2 hb)

/-- 意味: 過去の版 `n` の宣言が、もとのテーブルと同じ列を、同じ型と順序で持つこと。`SELECT *` は、いまの列の名前で展開されるので、これが要る。 -/
def versionColumns (tables : List Schema.Table) (n : String) : Bool :=
  match tables.find? (·.table = n), tables.find? (·.table = GoogleSql.Tree.current n) with
  | some a, some b => (layout a).names == (layout b).names && (layout a).types == (layout b).types && (layout a).pos == (layout b).pos
  | _, _ => false

/-- 意味: 過去の版 `n` が、パイプラインの論理ビューかマテリアライズドビューの版であること。そのような版を読むと、ビューの問い合わせがその時点の内容で実行され、
失敗することもあるので、入力テーブルとしては扱えない。 -/
def versionOfView (es : GoogleSql.Core.Stages) (n : String) : Bool :=
  es.any fun x => x.1 == GoogleSql.Tree.current n && match x.2 with
    | .view .. | .cached .. => true
    | _ => false

/-- 意味: 変換したパイプラインの、過去の版の読み方を断る理由と、そのノード。論理ビューの版であるか、列が違うか、1 つの名前が 2 つ以上の時点を指しうるか、
1 つの文が、ビューを通して、同じテーブルを 2 つ以上の時点で読むとき。

`inputs` は入力テーブルと、操作が自分の名前のほかに残すテーブル、`nodes` はノードの名前と列と処理。 -/
def pastFault? (inputs : List Schema.Table) (nodes : List (String × List (String × SqlType) × GoogleSql.Core.Stage)) : Option (String × String) :=
  ((momentsInBy (inputs.map (·.table) ++ nodes.map (·.1)) [] (nodes.map fun y => (y.1, y.2.2))).map fun x =>
    (x.1, "a statement reads " ++ x.2 ++ " at more than one point in time (FOR SYSTEM_TIME AS OF, or the current rows), one of them through a view; BigQuery " ++
      "documents no meaning for this; store the rows of one point in time in a table and read this table instead")).or <| nodes.findSome? fun x => (pastReads x.2.2).findSome? fun n =>
    if versionOfView (nodes.map fun y => (y.1, y.2.2)) n then
      some (x.1, GoogleSql.Tree.current n ++ " is a view of the pipeline; reading a view at an earlier point in time (FOR SYSTEM_TIME AS OF) runs its query on earlier rows, " ++
        "which is not modelled; read the tables of the view at that time, or store its rows in a table")
    else if !versionColumns (inputs ++ nodes.map fun y => outputTable y.1 y.2.1) n then
      some (x.1, "the schema declared for " ++ n ++ " has not the same columns, types and order as " ++ GoogleSql.Tree.current n ++
        "; a table is read at an earlier point in time (FOR SYSTEM_TIME AS OF) only with the columns it has now")
    else if !oneMoment (nodes.map fun y => (y.1, y.2.2)) n then
      some (x.1, "more than one statement may read " ++ GoogleSql.Tree.current n ++
        " at an earlier point in time that is no TIMESTAMP constant, each at another moment; store that version in one table and read this table instead")
    else none

theorem pastFault?_none {inputs : List Schema.Table} {nodes : List (String × List (String × SqlType) × GoogleSql.Core.Stage)}
    (h : pastFault? inputs nodes = none) : momentsIn (inputs.map (·.table) ++ nodes.map (·.1)) [] (nodes.map fun y => (y.1, y.2.2)) = none ∧ ∀ x ∈ nodes, ∀ n ∈ pastReads x.2.2,
      versionColumns (inputs ++ nodes.map fun y => outputTable y.1 y.2.1) n = true ∧ oneMoment (nodes.map fun y => (y.1, y.2.2)) n = true ∧
        versionOfView (nodes.map fun y => (y.1, y.2.2)) n = false := by
  simp only [pastFault?, Option.or_eq_none_iff, Option.map_eq_none_iff, List.findSome?_eq_none_iff] at h
  refine ⟨(momentsInBy_eq _ _ .nil).symm.trans h.1, fun x hx n hn => ?_⟩
  replace h := h.2
  have h := h x hx n hn
  split at h
  · cases h
  · rename_i h0
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        exact ⟨by simpa using h1, by simpa using h2, Bool.eq_false_iff.2 h0⟩

/-! ## One node -/

/-- 意味: 解析木を得たノード。`tables` は、解析のときに宣言した表。`reads` は、そのうち、文が名前で挙げるもの。参照されない WITH の中の表も含み、過去の時点の内容を読む表は、もとの名前で入る。
`versions` は、文が名前で挙げる過去の版（`p.raw.orders@past`）。`source` は、ノードの処理の木。`notes` は、モデルの外で確かめることの文で、
実行環境の全体についてのもの（`Tree.environmentPremises`）も含む。`plain` は、1 つの問い合わせのノードで、期限で行が消えることか、マテリアライズドビューの保存した値と計算した値の違いを書き加えた（`rewrites`）とき、書き加える前の
問い合わせの計画。`fading` は、操作の文が分割の期限を設定したテーブルで、どの行も、いつ消えてもよい。`leaves` は、
スクリプトの後に見えるテーブルと、その列の制限と既定の値。`assumed` は、LIKE、COPY、CLONE の元のうち、スクリプトから見えないもの（`GoogleSql.Tree.Scope.inherited`）。`replaced` は、
スクリプトの前から在るかもしれないまま CREATE OR REPLACE TABLE で置き換えるテーブルと、文が求める分割とクラスタ化（`GoogleSql.Tree.Scope.replacing`）。`made` は、文が作る、本体を読める関数と、手続きの名前、
`unread` は、本体を読まない関数の名前と、それを作った文。`bodies` は、本体を読める関数も含めて、残る関数の名前と、本体に書かれた名前。`answered` は、契約の述べる効果で置き換えた処理の、契約を引いたときの名前。
`visits` は、読むか変えるテーブルの、文に書かれた名前と、その文（`GoogleSql.Tree.Scope.visitsOf`）。`met` は、文の並びを送るノードの、どの文の使うものも、その文より前に確かに作られたものとともに挙げる（`GoogleSql.Tree.Scope.met`）。
`begun` は、前までの実行が残した内容を読むテーブルのうち、送るどのスクリプトも、読む前に、無ければ作るもの（`GoogleSql.Tree.Scope.beginOf`）。
`form` は、問い合わせ 1 つで作るテーブルの、分割とクラスタ化。分からないか、スクリプトのノードなら「なし」。
`commands` は、スクリプトの文のすることのすべて。 -/
structure Done where
  raw : RawNode
  sql : String
  tables : List Schema.Table
  source : GoogleSql.Tree.Stage
  calls : List Callee
  reads : List String
  versions : List String
  notes : List String
  plain : Option Rel := none
  fading : List String := []
  leaves : List GoogleSql.Tree.ScopeTable := []
  assumed : List GoogleSql.Tree.Taken := []
  kinds : List (String × String) := []
  replaced : List (String × Option GoogleSql.Tree.SplitForm) := []
  made : List String
  answered : List String
  unread : List (String × Option String)
  keys : List (List (String × GoogleSql.Tree.KeyFact))
  visits : List (String × GoogleSql.Tree.Command) := []
  bodies : Bodies := []
  met : List (GoogleSql.Tree.Needed × List String) := []
  begun : List String := []
  form : Option GoogleSql.Tree.SplitForm := none
  commands : List GoogleSql.Tree.Command := []
  /-- The models that its statements make (`GoogleSql.Tree.Scope.modelNames`). -/
  models : List String
  /-- Those of `models` that are not there after its statements (`GoogleSql.Tree.Scope.goneModels`). -/
  gone : List String := []
  /-- The models that its statements change or write out, and so need (`GoogleSql.Tree.Scope.altered`). -/
  altered : List String := []

/-- 意味: スクリプトの文が書くか、作るか、消すテーブルの名前（`GoogleSql.Tree.Command.touched`）。 -/
def Done.touched (d : Done) : List String := d.commands.flatMap GoogleSql.Tree.Command.touched

/-- 意味: スクリプトの、書かれた 1 つの文を、読んだものでは、落とす行の上の計算と、その文との、2 つ以上に分けてあること（`GoogleSql.Tree.Command.isBeside`）。 -/
def Done.splits (d : Done) : Bool := d.commands.any (·.isBeside)

/-- 意味: どのスクリプトの後でも、前までの実行が残した内容を読むテーブルのうち、無ければ作ってあるもの。 -/
def begunIn : List GoogleSql.Tree.Scope → List String
  | [] => []
  | s :: ss => s.begun.filter fun t => ss.all (·.begun.contains t)

/-- 意味: 解析器の答え `m` が、問い合わせからテーブルを作る文 1 つのものなら、その分割とクラスタ化（`GoogleSql.Tree.SplitForm`）。実行ごとに違いうるなら「なし」。 -/
def formWritten (m : Msg) : Option GoogleSql.Tree.SplitForm :=
  match GoogleSql.Tree.alone GoogleSql.Tree.createdPath (GoogleSql.Tree.uncompared m) with
  | none => none
  | some (.mk _ fs) =>
    let part (n : String) : List Msg := (fs.filter (·.1 == n)).flatMap fun f => f.2.filterMap fun | .msg x => some x | _ => none
    let ps := part "partition_by_list"
    let cs := part "cluster_by_list"
    if (ps ++ cs).all fun k => GoogleSql.Tree.queryFree k && (GoogleSql.Tree.nowKinds k).isEmpty then
      some ((ps.map fun k => ⟨GoogleSql.Tree.unnumbered k⟩, cs.map fun k => ⟨GoogleSql.Tree.unnumbered k⟩), none)
    else none

/-- 意味: ノードのクエリの結果を、読んだ時点で写し取るもの。論理ビューなら、行は、読む問い合わせに見える値のまま（`Tree.Stmt.read`）。
マテリアライズドビューなら、保存される値になる。 -/
def Done.atReading (d : Done) : Done :=
  match d.source with
  | .single true s => { d with source := .single false s.read }
  | .cached s => { d with source := .single false s }
  | _ => d

/-- What the readers of a node find under its name. The kind that the artifact gives does not say it: an operation can make a view or an external table. So after the statements are read, this is asked and not `RawNode.kind`.

意味: ノードの名前で、ほかのノードの文に見えるもの。

* `rows` — 書かれて残る行。テーブル
* `query` — 読む文の中で、名前の所に置かれる問い合わせ。論理ビューとマテリアライズドビュー
* `files` — 外にあるファイルの行。外部テーブル -/
inductive SeenAs where
  | rows
  | query
  | files
  deriving DecidableEq, Repr

/-- 意味: 読み終えたノード `d` の名前で、ほかのノードの文に見えるもの。操作については、読んだ文が残すものによる。 -/
def Done.seenAs (d : Done) : SeenAs := match d.raw.kind with
  | .view | .materializedView => .query
  | .operation => match d.source with
    | .single .. => if (filesOf? d.raw.name d.source).isSome then .files else .query
    | .cached _ | .script .. | .update .. => .rows
  | .table | .incremental | .other _ => .rows

/-- 意味: ノードが、ビューかマテリアライズドビューであること。ビューを作る操作も入る。外部テーブルを作る操作は入らない。 -/
def Done.shown (d : Done) : Bool := d.seenAs == .query

theorem Done.shown_kind {d : Done} (h : d.shown = true) : d.raw.kind.computed = true ∨ d.raw.kind = .operation := by
  unfold Done.shown Done.seenAs at h
  cases hk : d.raw.kind <;> rw [hk] at h <;> first | exact .inl rfl | exact .inr rfl | cases h

/-- 意味: ノードが、ビューかマテリアライズドビューなら、読む文の中でその名前の所に置かれる問い合わせ。 -/
def Done.asked? (d : Done) : Option GoogleSql.Tree.Stmt := if d.shown then match d.source with
    | .single _ s | .cached s => some s
    | .script .. | .update .. => none
  else none

/-- A node that makes a view or an external table runs no statement in which the check of a key could stand, although the artifact calls it an operation.

意味: ノード `d` が、最初の文の前に確かめるキー（`RawNode.readKeys`）。ビューと、外部テーブルには、無い。 -/
def Done.firstKeys (d : Done) : List (String × GoogleSql.TableKey) := match d.seenAs with
  | .rows => d.raw.readKeys
  | .query | .files => []

theorem Done.firstKeys_raw {d : Done} {x : String × GoogleSql.TableKey} (h : x ∈ d.firstKeys) : x ∈ d.raw.readKeys := by
  unfold Done.firstKeys at h
  split at h <;> first | exact h | cases h

/-- **A target that is a logical view over tables of the pipeline** is read after the tables were built. The model has it as a
last table: the rows of the query of the view, evaluated once, at a time of its own, on the tables the run left. A logical view stores
nothing: its rows are the values another query sees, a NULL array among them (`Row.give`). That the external inputs the view reads itself are still those of the
run is a premise (`viewReadingPremise`). A view over views stays a view. A target that is a materialized view is always read so.

意味: 対象が、テーブルの上の論理ビューか、マテリアライズドビューであるとき、その対象を、読んだ時点の結果を写し取ったテーブルとしたノードの並び。 -/
def settled (target : String) (ds : List Done) : List Done :=
  if ds.any (!·.source.isView) then ds.map fun d => if d.raw.name = target ∧ d.shown = true then d.atReading else d else ds

/-- 意味: 読んだ時点の結果としてモデルに載せる対象のノード `n` について、外部で確認する前提の文。 -/
def targetPremise (n : RawNode) : String :=
  match n.kind with
  | .materializedView => if n.serves = .current then materializedReadingPremise else staleReadingPremise
  | _ => viewReadingPremise

theorem targetPremise_mem (n : RawNode) : targetPremise n ∈ readingTexts := by
  unfold targetPremise readingTexts
  split
  · split <;> simp
  · simp

/-- 意味: 種別 `k` のノードの、1 つの問い合わせ `s` からなる処理。テーブル、論理ビュー、マテリアライズドビューのどれか。
マテリアライズドビューの、保存すると値が変わりうる列は、保存した値でも計算した値でもよいものにする（`Stmt.answered`）。 -/
def queryStage (k : Dependency.NodeKind) (s : GoogleSql.Tree.Stmt) : GoogleSql.Tree.Stage :=
  match k with
  | .view => .single true s
  | .materializedView => .cached s.answered
  | _ => .single false s

/-- 意味: 実行の途中の状態。`decls` は、次のノードの文から見える名前。`tables` は、宣言されたソースと、読み終えたノードが残すテーブル。
操作が書いたテーブルは、同じ名前のソースの宣言より前にある。テーブルを残さない操作は、列の無いテーブルとして載り、終わったことだけを示す。
`moved` は、実行の前の状態を持つノードの名前と、操作が自分の名前のほかに書いたテーブルの名前。後のノードは、
その後の内容（`after`）を読む。 -/
structure Progress where
  decls : GoogleSql.Tree.Decls
  tables : List Schema.Table
  moved : List String := []
  done : List Done := []
  needed : List Request := []
  exchanges : List Exchange := []

def Progress.settled (p : Progress) (target : String) : Progress := { p with done := Translate.settled target p.done }

/-- 意味: 後のノードが読む、テーブルの内容の名前。再帰の作業テーブルの名前（`Core.workName`）は、テーブルの名前ではないので、変わらない。 -/
def now (moved : List String) (n : String) : String := if n != GoogleSql.Core.workName && moved.contains n then GoogleSql.Core.after n else n

/-- 意味: 名前の並び `ns` のうち、過去の版の名前（`Tree.Past`）。 -/
def versionsIn (ns : List String) : List String := (ns.filter fun n => GoogleSql.Tree.current n != n).eraseDups

/-- The statement the tool sends for a node of one query is analysed as a whole (`RawNode.wholeText`): a setting that is no valid SQL fails here as it does in BigQuery.

意味: ノードについて解析を求める文。 -/
def Mentioned.sent (x : Mentioned) : String := x.node.wholeText x.sql

/-- The request for the analysis of one node. -/
def request (ds : Descriptors) (tables : List Schema.Table) (cs : List ContractDecl) (node sql : String) : M Request :=
  match ask (GoogleSql.Tree.scriptSettings GoogleSql.Analyzer.settings) tables cs sql with
  | .ok m => encodeAnalysis ds (analyzeId node) "" m
  | .error l => stopAsk node l

/-- 題名: ノードの文の解析の要求は、その文の解析と、その文の構文木を求める、2 つの呼び出しになる

変数:
* `ds` — メッセージの型の一覧
* `tables` — 宣言したテーブル
* `cs` — 契約
* `node` — ノードの名前
* `sql` — 文
* `r` — 要求 -/
theorem request_text {ds : Descriptors} {tables : List Schema.Table} {cs : List ContractDecl} {node sql : String} {r : Request} (h : request ds tables cs node sql = .ok r) :
    ∃ m a s, m.get? "sql_statement" = some [.str sql] ∧ Proto.encode ds m = .ok a ∧ Proto.encode ds (GoogleSql.Analyzer.scriptRequest GoogleSql.Analyzer.settings sql) = .ok s ∧
      r.calls = [⟨meaningId (analyzeId node), .analyze, a⟩, ⟨syntaxId (analyzeId node), .parseScript, s⟩] := by
  unfold request at h
  split at h
  · rename_i m hm
    obtain ⟨-, -, q, a, s, hq, ha, hs, hr⟩ := encodeAnalysis_ok h
    rw [ask_statement hm] at hq
    cases hq
    exact ⟨m, a, s, ask_statement hm, ha, by rwa [String.append_empty] at hs, hr⟩
  · exact absurd h stopAsk_ne

/-- 意味: 答えを木として読み、変換できることを確かめる。解析器の計算が確かでない定数は、先に、書かれた文字列の呼び出しにする（`Tree.stated`）。
答えが、テーブルを作る文のものなら、その問い合わせだけを読む（`Tree.createdQuery`）。最後に、クエリの列を、強制される契約の列と比べる（`Tree.dbtReasons`）。結果は、木、出力の列、実行計画。 -/
def understood (D : GoogleSql.Tree.Decls) (node sql : String) (whole : Msg) : M (GoogleSql.Tree.Stmt × List (String × SqlType) × Rel) :=
  let m := GoogleSql.Tree.stated D.blind sql false (GoogleSql.Tree.createdQuery whole)
  match GoogleSql.Tree.read D.env sql m with
  | .error r => let x := GoogleSql.Tree.unreadReasons D sql m r; stopReasons node x.1 (nameFault? x.2).toList
  | .ok s =>
    match s.conv D with
    | .error r => stopReasons node (s.reasons D r) (nameFault? (s.output.map (·.1))).toList
    | .ok (cols, q) =>
      match columnFault? cols with
      | some f => stopUnsupported node "SQL" f
      | none => match GoogleSql.Tree.dbtReasons sql whole with
        | [] => .ok (s, cols, q)
        | r :: rs => stopReasons node ⟨r, rs⟩

/-- What the plan `q` reads is asked first, because it is known; the names in the tree itself decide, so that no scan is left out that the plan does not have.

意味: 文が、実行の前の状態を持つノードを読むなら、その後の内容を読むように名前を替えたもの。 -/
def reading (moved : List String) (q : Rel) (s : GoogleSql.Tree.Stmt) : GoogleSql.Tree.Stmt :=
  if q.tables.any moved.contains || !s.scan.only (fun n => now moved n == n) then s.rename (now moved) else s

/-! ## Tables that lose rows by age -/

/-- 意味: 宣言 1 つの、消えうる行。値の意味を持たない列には、解析木の型を付けない。期限が無ければ「なし」。 -/
def fadingOf (t : Schema.Table) : Option GoogleSql.Tree.Fading :=
  GoogleSql.Tree.Fading.of t.table (t.columns.map fun c => (c.name, ((columnType? c).map GoogleSql.Tree.plainTy).getD (.simple ""))) t.expires

/-- 意味: 宣言のうち、古い分割の行が期限で消えるテーブルと、消えうる行。 -/
def expiring (tables : List Schema.Table) : List GoogleSql.Tree.Fading := tables.filterMap fadingOf

/-- 意味: 宣言 `tables` による、テーブル `n` の消えうる行。宣言が無いか、期限が無ければ「なし」。 -/
def fadingIn (tables : List Schema.Table) (n : String) : Option GoogleSql.Tree.Fading := (expiring tables).find? (·.table == n)

/-- 意味: ノードが作るテーブルか、読めるテーブルのどれかの行が、期限で消えること。 -/
def loses (n : RawNode) (tables : List Schema.Table) : Bool := n.expires.loses || tables.any (·.expires.loses)

/-- **The rows that an expiration can take away, written into the query of a node.**

意味: ノードの問い合わせ文の、行が期限で消えるテーブルを読む走査のそれぞれを、消えうる行が欠けていてもよいものに替えたもの（`Stmt.lossy`）。ノードが自分の
テーブルに期限を設定するなら、結果も、消えうる行が欠けていてもよいものにする（`Stmt.loseRows`）。 -/
def losing (n : RawNode) (tables : List Schema.Table) (s : GoogleSql.Tree.Stmt) : GoogleSql.Tree.Stmt :=
  (s.lossy (expiring tables)).loseRows n.expires

/-- 題名: 期限で行が消えるテーブルを、ノードが作りも読みもしなければ、問い合わせ文は解析器の答えのままである

変数:
* `n` — ノード。例: `p.mart.sales`
* `tables` — ノードの SQL が挙げる、宣言された依存先のテーブル
* `s` — 解析器の答えを読んだ問い合わせ文 -/
theorem losing_same {n : RawNode} {tables : List Schema.Table} (h : loses n tables = false) (s : GoogleSql.Tree.Stmt) : losing n tables s = s := by
  unfold loses at h
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
  have never : ∀ {e : Schema.Expiry}, e.loses = false → e = .never := fun {e} h => by simpa [Schema.Expiry.loses] using h
  have h3 : expiring tables = [] := List.filterMap_eq_nil_iff.2 fun t ht => by
    rw [fadingOf, never (Bool.eq_false_iff.2 (List.any_eq_false.1 h2 t ht))]; rfl
  rw [losing, h3, GoogleSql.Tree.Stmt.lossy_nil, never h1]; rfl

/-- 意味: 変換が、ノードの問い合わせ文に、SQL に無いものを書き加えること。期限で行が消えることか、マテリアライズドビューの保存した値と計算した値の違い。 -/
def rewrites (n : RawNode) (tables : List Schema.Table) (s : GoogleSql.Tree.Stmt) : Bool :=
  loses n tables || (n.kind == .materializedView && !s.steady)

/-- 意味: ノードの出力を、それを読む文の解析のために宣言した表。`outputTable` に、ノードが行の消える期限を設定するかを加えたもの。 -/
def nodeTable (n : RawNode) (cols : List (String × SqlType)) : Schema.Table := { outputTable n.name cols with expires := n.expires }

/-- 意味: テーブル `t` の期限。文が分割の期限を設定したテーブル（`fading`）では、どの行も消えうるとする。ほかは `e`。 -/
def fadingExpiry (fading : List String) (t : String) (e : Schema.Expiry) : Schema.Expiry := if fading.contains t then .anyRow else e

/-- 意味: 表 `t` を、期限について `fadingExpiry` のとおりにしたもの。 -/
def faded (fading : List String) (t : Schema.Table) : Schema.Table := { t with expires := fadingExpiry fading t.table t.expires }

/-- What the look at one node gives.

意味: ノード 1 つを見た結果。`wait` は、まだ要る要求。`done` は、読み終えたノードと、その列と、やり取りの記録。 -/
inductive Looked where
  | wait (requests : List Request)
  | done (d : Done) (cols : List (String × SqlType)) (exchanges : List Exchange)

/-- 意味: 操作が書いたテーブル `o` を加えた宣言。`o` は、テーブルと、その最後の版の名前の組で、どちらの名前も加わる。 -/
def wrote (s : GoogleSql.Tree.Stage) (D : GoogleSql.Tree.Decls) (o : String × String) : GoogleSql.Tree.Decls :=
  let cols := s.columnsOf o.2
  (D.add o.1 (cols.map (·.1)) (cols.map (·.2))).add o.2 (cols.map (·.1)) (cols.map (·.2))

/-- 意味: 読み終えたノードの後の文から見える宣言。更新するノードには、その後の内容の名前も加わる。操作が書いたほかのテーブルも加わる。 -/
def seen (D : GoogleSql.Tree.Decls) (d : Done) (cols : List (String × SqlType)) : GoogleSql.Tree.Decls :=
  let D := (d.source.others d.raw.name).foldl (wrote d.source) D
  let D := D.add d.raw.name (cols.map (·.1)) (cols.map (·.2))
  if d.source.isUpdate then D.add (GoogleSql.Core.after d.raw.name) (cols.map (·.1)) (cols.map (·.2)) else D

/-- 意味: ノード `n` の処理が、自分の名前のほかに残すテーブル。列は、最後の版の列。 -/
def leftTables (n : String) (s : GoogleSql.Tree.Stage) : List Schema.Table := (s.others n).map fun o => outputTable o.1 (s.columnsOf o.2)

/-- 意味: 作り直したテーブル `t` に、宣言の並び `ts` にある同じ名前のテーブルの期限を持たせたもの。無ければ `t` のまま。 -/
def inherited (ts : List Schema.Table) (t : Schema.Table) : Schema.Table := { t with expires := ((ts.find? (·.table = t.table)).map (·.expires)).getD t.expires }

/-- The declaration of a source that an operation makes says how long its rows stay, and the statements do not say otherwise: whether a table that is
made anew takes the default expiration of its dataset is not stated in the documentation. So the declared expiration holds for the table that is left.

意味: 読み終えたノードの後の、後のノードの文を解析するときに宣言するテーブル。行が期限で消えるテーブルは、その期限も持つ。操作が書いたほかのテーブルは、同じ名前のソースの宣言の代わりに
なるように、前に置く。その宣言に期限があれば、書いたテーブルも、その期限を持つ。 -/
def tablesAfter (ts : List Schema.Table) (d : Done) (cols : List (String × SqlType)) : List Schema.Table :=
  (leftTables d.raw.name d.source).map (faded d.fading ∘ inherited ts) ++ ts ++ [faded d.fading (nodeTable d.raw cols)]

/-- 意味: 宣言の並び `ts` に、入力テーブル `t` の名前のテーブルがあり、`t` の期限か、どの行も消えうるという期限を持つこと。 -/
def Keeping (ts : List Schema.Table) (t : Schema.Table) : Prop :=
  ∃ u, ts.find? (·.table = t.table) = some u ∧ (u.expires = t.expires ∨ u.expires = .anyRow)

/-- 題名: 宣言された期限は、どのノードの後でも失われない

操作が、期限つきで宣言されたテーブルを作っても、後のノードに見えるテーブルは、その期限か、どの行も消えうるという期限を持つ。

変数:
* `ts` — ノードの前に見えるテーブル
* `t` — 入力テーブルの宣言。例: 期限つきの `p.raw.orders`
* `d` — 読み終えたノード。例: `p.raw.orders` を作り直す操作
* `cols` — その出力の列 -/
theorem tablesAfter_keeps {ts : List Schema.Table} {t : Schema.Table} (h : Keeping ts t) (d : Done) (cols : List (String × SqlType)) :
    Keeping (tablesAfter ts d cols) t := by
  obtain ⟨u, hu, he⟩ := h
  unfold Keeping tablesAfter
  rw [List.find?_append, List.find?_append]
  cases hl : ((leftTables d.raw.name d.source).map (faded d.fading ∘ inherited ts)).find? (·.table = t.table) with
  | none => exact ⟨u, by simp [hu], he⟩
  | some v =>
    refine ⟨v, rfl, ?_⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hl)
    have hn : w.table = t.table := by simpa [faded, inherited] using List.find?_some hl
    have hu' : ts.find? (·.table = w.table) = some u := by rw [hn]; exact hu
    simp only [Function.comp_apply, faded, inherited, hu', Option.map_some, Option.getD_some, fadingExpiry]
    split
    · exact .inr rfl
    · exact he

/-- 意味: 読み終えたノードの後の、`Progress.moved`。 -/
def movedAfter (moved : List String) (d : Done) : List String :=
  if d.source.isUpdate then moved ++ [d.raw.name] else moved ++ (d.source.others d.raw.name).map (·.1)

/-- 意味: 名前 `d` のテーブルの宣言。無いときと、列が無いとき（テーブルを残さない操作）は「なし」。 -/
def foundTable (ts : List Schema.Table) (d : String) : Option Schema.Table :=
  match ts.find? (·.table = d) with
  | some t => if t.columns.isEmpty then none else some t
  | none => none

/-- 意味: 1 つのノードを見た後の状態。 -/
def Progress.next (p : Progress) : Looked → Progress
  | .wait rs => { p with needed := p.needed ++ rs }
  | .done d cols ex =>
    { p with
      decls := seen p.decls d cols
      tables := tablesAfter p.tables d cols
      moved := movedAfter p.moved d
      done := p.done ++ [d]
      exchanges := p.exchanges ++ ex }

def exchange (sha : ByteArray → String) (r : Request) (payload : ByteArray) : Exchange := ⟨r.id, r.entry.name, sha r.payload, sha payload, []⟩

/-- 意味: プログラムが作るノード `n` のために Flowtract が書いた文が、依存先の行を契約に渡すと確かめられなかったとき（`handsOver`）の文。 -/
def handsText (n : String) : String :=
  "the query that Flowtract wrote for the contract node:" ++ n ++ " could not be shown to hand the rows of the declared dependencies to it. This is a failure of Flowtract; no statement or declaration of the project is the cause"

/-- A node whose run is one query. The analyzer is given the declared dependencies the SQL mentions (`tables`); one that is declared
and not read is no part of the request. For a table a program makes, the resolved statement has to hand exactly the rows of the dependencies to the contract (`handsOver`),
and a contract that declares another type than the column has is refused (`typeFault?`). -/
def queryStep (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (f : Fixed) (D : GoogleSql.Tree.Decls)
    (moved : List String) (tables : List Schema.Table) (x : Mentioned) : M Looked :=
  match typeFault? f.contracts x.node tables with
  | some t => stopUnsupported x.node.name "external contract" t
  | none =>
  match request ds tables f.contracts x.node.name x.sent with
  | .error e => .error e
  | .ok r =>
    match answerOf ds responses x.node.name r (queryPlaces x.node x.sql) with
    | .error e => .error e
    | .ok none => .ok (.wait [r])
    | .ok (some (m, payload)) =>
      match understood D x.node.name x.sent m with
      | .error e => .error e
      | .ok (s, cols, q) =>
        let named := q.tables ++ s.scan.mentions
        let reads := (named.map GoogleSql.Tree.current).eraseDups
        if !reads.all ((tables.map (·.table)).contains ·) then
          stopFailed ("node " ++ x.node.name ++ ": the converted query reads a table the analyzer did not list for the statement")
        else if handsOver f.contracts x.node tables (now moved) (loses x.node tables) s (reading moved q (losing x.node tables s)) = false then
          stopFailed (handsText x.node.name)
        else .ok (.done { models := [], raw := x.node, sql := x.sql, tables, source := queryStage x.node.kind (reading moved q (losing x.node tables s))
                          calls := q.callees.eraseDups, reads, versions := versionsIn named
                          made := [], answered := [], unread := [], keys := []
                          visits := s.scan.mentions.eraseDups.map (·, .query false s)
                          form := formWritten m
                          notes := GoogleSql.Tree.environmentNotes x.sent (GoogleSql.Tree.createdQuery m) ++ D.env.claims (GoogleSql.Tree.createdQuery m) ++ externalNotes x.node
                          plain := if rewrites x.node tables s then some q else none } cols
          [exchange sha x.request x.payload, exchange sha r payload])

/-! ## A node of several statements -/

/-- 意味: 文の並びを順に変換した、それぞれの列と実行計画。断られた文があれば、その理由。 -/
def convertedAll (node : String) : GoogleSql.Tree.Decls → List GoogleSql.Tree.Node → M (List (List (String × SqlType) × Rel))
  | _, [] => .ok []
  | D, x :: xs =>
    match x.stmt.conv D with
    | .error r => stopReasons node (x.stmt.reasons D r)
    | .ok (cols, q) =>
      match convertedAll node (D.add x.name (cols.map (·.1)) (cols.map (·.2))) xs with
      | .error e => .error e
      | .ok rest => .ok ((cols, q) :: rest)

/-- 意味: 出力の列 `d` が、分割かクラスタ化の句が挙げる列 `c` であること。名前が、大文字と小文字を区別せずに同じで、型が、句の受け付けるものである。 -/
def carries (c : Adapter.LayoutColumn) (d : String × SqlType) : Bool :=
  fold d.1 == fold c.name && c.types.contains (match d.2 with | .range _ => "RANGE" | t => t.text)

/-- What the nodes of a script are made from.

意味: スクリプトを直すのに渡すもの。

* `path` — 実行の種類
* `texts` — ジョブの文字列
* `before` — 最初の文の前に見えるもの
* `start` — スクリプトの前に分かっていること
* `helpers` — 書いてよい、ほかのテーブル
* `final` — 対象の最後の版の名前
* `expires` — 対象のテーブルの期限で、どの行が消えうるか
* `there` — 最初の文の前の対象とその列。前に在ると分かっていなければ「なし」
* `dynamic` — 更新の文が `EXECUTE IMMEDIATE` で実行されるときの、その文が読む途中のテーブル
* `own` — 作成の後のテーブル。作成そのもののスクリプトでは「なし」
* `staged` — ツールが既存のテーブルと列を比べる途中のテーブルと、型も比べるかどうか
* `layout` — 対象を作る文の、分割とクラスタ化の句が挙げる列
* `asked` — ツールが対象の列を途中で読んで文を書くときの、対象が決まった列を持たなければならないところまでのジョブの数
* `source` — 分割を複製のジョブで置き換えるときの、複製の元になる中間テーブルの名前
* `first` — 最初の文の前に、外部キーを確かめる ASSERT（`GoogleSql.Tree.Scope.firstChecks`）
* `late` — プロジェクトのほかの要素が宣言するキーのうち、最後の文の後に確かめるもの（`GoogleSql.Tree.Scope.lastChecks`）
* `swap` — 更新が、新しい行の属する分割を置き換えるときの、分割の宣言 -/
structure Script where
  path : String
  texts : List String
  before : GoogleSql.Tree.Scope
  start : GoogleSql.Tree.Names
  helpers : List String
  final : String
  expires : Schema.Expiry
  there : Option GoogleSql.Tree.Target
  dynamic : Option String
  own : Option GoogleSql.Tree.ScopeTable
  staged : Option (String × Bool)
  layout : List Adapter.LayoutColumn
  asked : Option Nat
  source : Option String
  shared : List String
  first : List GoogleSql.Tree.Command
  late : List (String × GoogleSql.TableKey)
  swap : Option Adapter.PartitionSpec

/-- 意味: `EXECUTE IMMEDIATE` で実行される文 `c` が、スクリプトの変数を読むこと。そこからは、ツールが渡すもののほかは見えない。 -/
def Script.leaks (w : Script) (c : GoogleSql.Tree.Command) : Bool :=
  w.dynamic.any fun t => c.leaks t (w.before.varTable Adapter.dataformPassed)

/-- With a schema change setting other than IGNORE a difference of the columns stops the update or changes the table, at every run.

意味: ツールが列を比べるとき、途中のテーブルを作る文が在り、途中のテーブルか対象を作る文がどれも、作成の後のテーブルと同じ列を作ること。 -/
def Script.keepsColumns (w : Script) (cs : List GoogleSql.Tree.Command) : Bool :=
  match w.own, w.staged with
  | some own, some (t, types) =>
    (cs.any fun c => c.makes?.any fun m => m.1 == t) &&
      cs.all fun c => c.makes?.all fun m => !(m.1 == t || m.1 == w.before.target) || GoogleSql.Tree.sameColumns types own.cols m.2
  | _, _ => true

/-- **The columns that are in the text are those the tool reads.** dbt asks for the columns of the table after the pre-hooks.

意味: ツールが対象の列を途中で読んで文を書くスクリプト（`asked`）で、そこまでのジョブの後に対象のテーブルが在り、文を書くのに使った列（作成の後のテーブルのもの。作成のスクリプトでは、
最後に残るテーブルのもの）と、同じ名前の列を持つこと。名前は、大文字と小文字を区別し、順序は比べない。ほかのスクリプトでは真。`s` は、最後の文の後に見えるもの。 -/
def Script.readsSame (w : Script) (t : Desk) (s : GoogleSql.Tree.Scope) : Bool :=
  w.asked.all fun k => match t.jobs 0 w.before (w.texts.take k) with
    | .ok (.read _ m _) => (w.own.or (s.table? w.before.target)).all fun own =>
        (m.table? w.before.target).any fun x => GoogleSql.Tree.sameColumns false own.cols x.cols
    | _ => false

/-- **The partitions that are copied have the columns of the target.** A copy job converts nothing: it takes the schema of its source.

意味: 分割を複製のジョブで置き換えるスクリプト（`source`）で、中間テーブルを作るジョブの後に、中間テーブルと対象のテーブルがどちらも在り、同じ列を、同じ型、同じ制限（NOT NULL、長さ、桁数、丸め方。列の中の欄と要素のものも）で、
同じ順に持つこと。そのときの対象の分割とクラスタ化が、作成の後のテーブルと同じこと。ほかのスクリプトでは真。 -/
def Script.copiesColumns (w : Script) (t : Desk) : Bool :=
  w.source.all fun source => match t.jobs 0 w.before (w.texts.take (w.asked.getD 0 + 1)) with
    | .ok (.read _ m _) => (m.table? w.before.target).any fun x => ((m.table? source).any fun y => decide (x.cols = y.cols) && decide (x.limited = y.limited)) &&
      w.own.all fun own => decide (x.form = own.form)
    | _ => false

/-- **The statements in place of the copy jobs are read as they are written.** Flowtract writes them itself, so nothing is taken for granted about how they are read.

意味: 分割を複製のジョブで置き換えるスクリプト（`source`）で、中間テーブルを作るジョブの次の 1 つのジョブから読んだ文が、分割を置き換える文の決まった形（`GoogleSql.Tree.copyForm?`）で
あり、置き換える分割が、対象のテーブルの分割と同じ（`GoogleSql.Tree.CopyKey.divides`）こと。ほかのスクリプトでは真。 -/
def Script.copiesForm (w : Script) (t : Desk) : Bool :=
  w.source.all fun source => match t.jobs 0 w.before (w.texts.take (w.asked.getD 0 + 1)) with
    | .ok (.read _ m _) => match t.jobs (w.asked.getD 0 + 1) m ((w.texts.drop (w.asked.getD 0 + 1)).take 1) with
      | .ok (.read cs _ _) => (GoogleSql.Tree.copyForm? t.env w.before.target source cs).any fun k => (m.table? w.before.target).any k.divides
      | _ => false
    | _ => false

/-- 意味: 分割を複製のジョブで置き換えるスクリプトで、中間テーブルが対象と同じ列を持ち（`Script.copiesColumns`）、複製の代わりの文が、決まった形に読めること（`Script.copiesForm`）。 -/
def Script.copiesAlike (w : Script) (t : Desk) : Bool := w.copiesColumns t && w.copiesForm t

/-- 意味: スクリプトの後の対象のテーブルが、作成の後と同じ列に、同じ制限（NOT NULL、長さ、桁数、丸め方。列の中の欄と要素のものも）を持ち、既定の丸め方も同じこと。`s` は、最後の文の後に見えるもの。 -/
def Script.keepsLimits (w : Script) (s : GoogleSql.Tree.Scope) : Bool :=
  w.own.all fun own => (s.table? w.before.target).any fun t => decide (t.limited = own.limited ∧ t.even = own.even)

/-- **BigQuery looks at the clauses when it creates the table**, before a later statement changes the columns.

意味: スクリプトの文 `cs` のうち、対象のテーブルを作るもののどれかが、句の挙げる列を、句の受け付ける型では作らないとき、その最初の列。 -/
def Script.unlaid? (w : Script) (cs : List GoogleSql.Tree.Command) : Option Adapter.LayoutColumn :=
  w.layout.find? fun l => cs.any fun c => c.makes?.any fun m => m.1 == w.before.target && !m.2.any fun x => x.2.sql?.any fun t => carries l (x.1, t)

/-- The message for a column of a clause that a statement creating the table does not make. -/
def layoutText (c : Adapter.LayoutColumn) : String :=
  "the table is declared to be partitioned or clustered by " ++ c.name ++ ", and a statement that makes it gives it no column of this name with a type this takes (" ++
    ", ".intercalate c.types ++ "): BigQuery refuses to create it, or takes an expression that its documentation does not list. For a TIMESTAMP column write TIMESTAMP_TRUNC, not DATE_TRUNC"

/-- The message for columns that differ. -/
def Script.columnsText (w : Script) (cs : List GoogleSql.Tree.Command) : String :=
  let names (l : List (String × GoogleSql.Tree.Ty)) : String := ", ".intercalate (l.map (·.1))
  let made := (cs.filterMap (·.makes?)).filter fun m => w.staged.any (·.1 == m.1) || m.1 == w.before.target
  "the columns of the query that creates the table (" ++ names ((w.own.map (·.cols)).getD []) ++
    ") are not those of the query that updates it (" ++ "; ".intercalate (made.map fun m => names m.2) ++
    "): names are compared with letter case, and for dbt the types too. With this schema change setting every such run fails or changes the columns of the table; give both queries the same columns, or set onSchemaChange to IGNORE (dbt: on_schema_change to ignore)"

/-- The message for columns that the tool does not read as they are written here. -/
def Script.readText (w : Script) (t : Desk) (s : GoogleSql.Tree.Scope) : String :=
  let names (x : Option GoogleSql.Tree.ScopeTable) : String := (x.map fun x => ", ".intercalate (x.cols.map (·.1))).getD "no table"
  let there := match t.jobs 0 w.before (w.texts.take (w.asked.getD 0)) with
    | .ok (.read _ m _) => names (m.table? w.before.target)
    | _ => "not known"
  let left := names (w.own.or (s.table? w.before.target))
  if w.own.isSome then
    "dbt reads the columns of the table after the pre-hooks and writes the statement that changes the table with them. After the pre-hooks the table has the columns (" ++ there ++
      "), and the creation leaves it with (" ++ left ++ "), so that the statement dbt sends is not the one that is read here. Do not change the columns of the table in a pre-hook; write them in the query"
  else
    "the statement that creates the snapshot makes the columns (" ++ there ++ "), and the statements after it leave the table with (" ++ left ++
      "). The next run would start from other columns than the statements read here: dbt adds a column of the query that the table lacks, and with the strategy check on all columns it then takes every row for changed. Do not change the columns of the table in a hook; write them in the query"

/-- 意味: スクリプト `w` の、要求のある文を読むときに見えるテーブルの分割とクラスタ化が、作成の後のものと違うこと。断る文を選ぶのに使う。 -/
def Script.movedForm (w : Script) (t : Desk) : Bool :=
  match t.jobs 0 w.before (w.texts.take (w.asked.getD 0 + 1)) with
  | .ok (.read _ m _) => (m.table? w.before.target).any fun x => w.own.any fun own => decide (x.form ≠ own.form)
  | _ => false

/-- The message for copied partitions with other columns than the target. -/
def Script.copiesText (w : Script) (t : Desk) : String :=
  let said (x : Option GoogleSql.Tree.ScopeTable) : String :=
    (x.map fun x => ", ".intercalate (x.cols.map fun c => c.1 ++ " " ++ c.2.show) ++ (if x.limited.isEmpty then "" else "; " ++ ", ".intercalate x.limitTexts)).getD "not known"
  let (target, source) := match t.jobs 0 w.before (w.texts.take (w.asked.getD 0 + 1)) with
    | .ok (.read _ m _) => (said (m.table? w.before.target), said (w.source.bind m.table?))
    | _ => (said none, said none)
  if w.movedForm t then
    "with copy_partitions dbt copies partitions into the table, and a statement before the copy jobs leaves it with another partitioning or clustering than its creation, or with one that is not known. Do not make the table anew in a hook or in sql_header"
  else if w.copiesColumns t then
    "with copy_partitions dbt replaces the partitions with copy jobs, and Flowtract writes statements in their place: the list of the partitions of the intermediate table, and a MERGE that replaces the partitions of the list. The analyzer's answer about them is not of the one form whose meaning is proved, or the partitions they replace are not those of the partitioning the table was created with, so it is not certain that exactly these partitions are replaced. Partition the table by a column of type DATE, DATETIME or TIMESTAMP with the granularity hour, day, month or year, declare no contract for the date functions, ARRAY_AGG or IN UNNEST, or remove copy_partitions from partition_by: dbt then replaces the partitions with a MERGE of its own"
  else "with copy_partitions dbt overwrites the partitions with copy jobs, which convert nothing and take the columns of the intermediate table. When they start, the table has the columns (" ++ target ++
    ") and the intermediate table, made from the query of the update, has (" ++ source ++
    "). Give both queries of the model the same columns, with the same types, the same NOT NULL, lengths and precisions, and in the same order, and do not change the columns in a hook: BigQuery refuses the copy where a limit of one table is missing in the other, whichever of the two is stricter"

/-- The message for limits that differ. -/
def Script.limitsText (w : Script) (s : GoogleSql.Tree.Scope) : String :=
  let said (t : Option GoogleSql.Tree.ScopeTable) : String :=
    let ls := (t.map (·.limitTexts)).getD []
    if ls.isEmpty then "none" else ", ".intercalate ls
  let mode (t : Option GoogleSql.Tree.ScopeTable) : String := match t.bind (·.even) with
    | none => "no default rounding mode"
    | some e => "the default rounding mode " ++ if e then "ROUND_HALF_EVEN" else "ROUND_HALF_AWAY_FROM_ZERO"
  let there := s.table? w.before.target
  if there.any fun t => w.own.any fun own => decide (t.limited = own.limited) then
    "the run leaves the table with another default rounding mode than its creation (" ++ mode there ++ ", not " ++ mode w.own ++ "); write the same OPTIONS in every statement that creates it"
  else "the run leaves the table with other NOT NULL columns, lengths or precisions (" ++ said (s.table? w.before.target) ++ ") than its creation (" ++ said w.own ++
    "), or without the table; write the same limits in the statements that create it"

/-- 意味: 期限で行が消えるテーブルを、`shared` のテーブルの写し（`GoogleSql.Tree.copyName`）にも同じ期限があるとして、挙げたもの。 -/
def expiringCopies (shared : List String) (tables : List Schema.Table) : List GoogleSql.Tree.Fading :=
  expiring (tables ++ (tables.filter fun t => shared.contains t.table).map fun t => { t with table := GoogleSql.Tree.copyName t.table })

/-- 意味: スクリプトの読んだ文のすべて。`cs` の前に外部キーの確認 `w.first`、後に、ほかの要素が宣言するキー `w.late` の確認がある。`s` は、最後の文の後に見えるもの。 -/
def Script.all (w : Script) (s : GoogleSql.Tree.Scope) (cs : List GoogleSql.Tree.Command) : List GoogleSql.Tree.Command := w.first ++ (cs ++ s.lastChecks w.late)

/-- 意味: 宣言 `tables` による、テーブル `n` の期限。宣言が無いか、期限が無ければ、消えない。 -/
def ageIn (tables : List Schema.Table) (n : String) : Schema.Expiry := ((tables.find? fun x => x.table == n && x.expires.loses).map (·.expires)).getD .never

/-- 意味: 文 `c` が、テーブル `n` に、在ればそのままにする `CREATE TABLE IF NOT EXISTS` のほかのことをすること。 -/
def alters (n : String) (c : GoogleSql.Tree.Command) : Bool := c.touches n && !c.creates.any fun x => x.1 == n && x.2.1 == .keep

/-- 意味: 期限つきで宣言され、ほかの要素が書かず、スクリプトの読んだ文 `cs` のどれかが書くか消すテーブル。 -/
def Script.aging (w : Script) (t : Desk) (cs : List GoogleSql.Tree.Command) : List String :=
  (t.tables.filter fun x => x.expires.loses && !w.shared.contains x.table && cs.any (·.touches x.table)).map (·.table)

/-- **The declared tables that lose rows by age and that this script changes.** What the script did to them stays, less the rows that can go, as for the table of the node.

意味: スクリプトの読んだ文 `cs` が行を変える、期限つきで宣言されたテーブル。ほかの要素も書くもの（`w.shared`）を除く。 -/
def Script.changing (w : Script) (t : Desk) (cs : List GoogleSql.Tree.Command) : List String := (w.aging t cs).filter fun n => cs.any (alters n)

/-- **The tables beside the target whose content between two statements is not the script's alone**: those other entries write. One that expires and that the script only creates where it is missing is listed
with them: the script leaves nothing in it, so there is nothing to keep.

意味: スクリプトの文が書いてよいテーブルのうち、書いた内容を、後の文に渡さないもの。ほかの要素も書くもの（`w.shared`）と、期限つきで宣言され、文が `CREATE TABLE IF NOT EXISTS` を送るだけのもの。 -/
def Script.loose (w : Script) (t : Desk) (cs : List GoogleSql.Tree.Command) : List String := w.shared ++ (w.aging t cs).filter fun n => !cs.any (alters n)

/-- 意味: スクリプトの間に、期限で行が消えることを書き加えるテーブル。対象と、`w.changing`。 -/
def Script.names (w : Script) (t : Desk) (cs : List GoogleSql.Tree.Command) : List String := w.before.target :: w.changing t cs

/-- 意味: スクリプトのテーブル `n` の期限。対象では、ノードの設定、ほかでは、宣言による。 -/
def Script.age (w : Script) (t : Desk) (n : String) : Schema.Expiry := if n = w.before.target then w.expires else ageIn t.tables n

/-- 意味: 最初の文の前に在ると分かっている、スクリプトの変えるテーブル。対象では `w.there`、`w.changing` では、宣言された列を持つもの。 -/
def Script.table (w : Script) (t : Desk) (cs : List GoogleSql.Tree.Command) (n : String) : Option GoogleSql.Tree.Target :=
  if n = w.before.target then w.there
  else if (w.changing t cs).contains n then (w.before.table? n).map fun s => ⟨n, GoogleSql.Tree.fresh 1 (s.cols.map fun c => GoogleSql.Tree.Build.new 0 c.1 c.2), []⟩
  else none

/-- **The copies are tables of their own**: no table and no statement of the script has the name of one.

意味: 書いた内容を後の文に渡さないテーブル `w.loose` の写しの名前（`GoogleSql.Tree.copyName`）を、対象も、依存先のテーブルも、`w.loose` のテーブルも、読んだ文 `cs` のどれも使わないこと。対象は、`w.loose` のテーブルではない。どのテーブルも、
再帰の作業テーブルの名前（`Core.workName`）を持たない。 -/
def Script.copiesApart (w : Script) (t : Desk) (cs : List GoogleSql.Tree.Command) : Bool :=
  (w.before.target :: t.tables.map (·.table)).all (fun n => n != GoogleSql.Core.workName && GoogleSql.Tree.noCopy (w.loose t cs) n) && !(w.loose t cs).contains w.before.target &&
    GoogleSql.Tree.noCopy (w.loose t cs) GoogleSql.Core.workName && !(w.loose t cs).contains GoogleSql.Core.workName && (w.loose t cs).all (GoogleSql.Tree.noCopy (w.loose t cs)) && cs.all (·.leavesCopies (w.loose t cs))

/-- 意味: `Script.copiesApart` が偽のときの、断る理由の文。 -/
def Script.copiesApartText (w : Script) (t : Desk) (cs : List GoogleSql.Tree.Command) : String :=
  "a statement that changes a table which other SQL of the project writes too works on a copy of the table in the model" ++
    ((((w.loose t cs).find? fun v => !GoogleSql.Tree.noCopy [v] w.before.target || (t.tables.any fun x => !GoogleSql.Tree.noCopy [v] x.table) || !cs.all (·.leavesCopies [v])).map fun v =>
      ", and the name of the copy, " ++ GoogleSql.Tree.copyName v ++ ", is already used by a table or a statement; rename that table").getD
      ", and a table that the statements around the query write has the name of the target, of such a copy or of the working table of a recursive query; give it another name")

/-- **The statements of a script, on tables that others write and with the rows that an expiration can take away** (`GoogleSql.Tree.plannedOf`). A statement that changes a table
that somebody else in the project writes too works on a copy of the rows found at that moment (`GoogleSql.Tree.onCopies`). A table that expires loses rows for each
scan of a query by itself; from the table of the node, and from every declared table that the script changes and nobody else in the project writes, rows go also before the first statement, if the table is there, and after every one.

意味: 外部キーの確認 `w.first` の後に、読んだ文 `cs` を続け、ほかの要素が宣言するキー `w.late` の確認を終わりに加えて、次のように書き換えたもの。`s` は、最後の文の後に見えるもの。プロジェクトのほかの要素も書くテーブル `shared` の行を変える文は、その時点の行の写しを変えるものにする。期限のあるテーブルを読む走査は、対象を読むものも、消えうる行が欠けていてもよいものにする。対象と、
スクリプトだけが変える宣言されたテーブル（`w.changing`）に期限があれば、さらに、それが在る間、最初の文の前と文のそれぞれの後に、消えうる行のどれを消してもよい DELETE を挟む。どれも無ければ、`cs` の前と後に、キーの確認を加えただけのもの（`commands_same`）。 -/
def Script.commands (w : Script) (t : Desk) (s : GoogleSql.Tree.Scope) (cs : List GoogleSql.Tree.Command) : List GoogleSql.Tree.Command :=
  let cs := w.all s cs
  GoogleSql.Tree.plannedOf (w.loose t cs) (w.names t cs) (w.age t) (expiringCopies (w.loose t cs) t.tables) (.first (w.table t cs) (w.start.has.lookup ·)) cs

/-- **What `Script.commands` adds is enough**, whatever rows go and whenever: the check under which `step_meanwhile` holds.

意味: 読んだ文 `cs` に、消えうる行のことを書き加えるだけで、行がどこで消えてもよい実行のすべてを言えること。(1) 文のどれもが `GoogleSql.Tree.planFits` のとおりである。(2) 対象が最初の文の前に在ることと、その列が分かっていることが、合っている。
(3) 期限つきで宣言された、文が行を変えるテーブル（`w.changing`）は、最初の文の前に在り、列が分かっていて、どの文も、その行を変えるか、`CREATE TABLE IF NOT EXISTS` を送るほかのことをしない。(4) 1 つのテーブルの宣言は、期限について 1 つのことを言い、対象は、宣言された依存先ではない。
(5) 期限のある対象が、最初の文の前に在るかどうか分からなければ、どの文も、作るより前には読まない（`GoogleSql.Tree.unseen`）。 -/
def Script.placed (w : Script) (t : Desk) (cs : List GoogleSql.Tree.Command) : Bool :=
  GoogleSql.Tree.planFits (w.loose t cs) (w.names t cs) (w.age t) (expiringCopies (w.loose t cs) t.tables) (w.start.has.lookup ·) (.first (w.table t cs) (w.start.has.lookup ·)) cs &&
    (GoogleSql.Tree.addedFirst (w.names t cs) (w.age t) (w.table t cs)).all (·.1.sound) &&
    (w.there.isNone || w.start.has.lookup w.before.target == some true) && (w.there.isSome || w.expires == .never || w.start.has.lookup w.before.target != some true) &&
    (w.changing t cs).all (fun n => (w.table t cs n).isSome && w.start.has.lookup n == some true && cs.all fun c => !alters n c || c.target?.any (·.name == n)) && decide (w.names t cs).Nodup &&
    (expiringCopies (w.loose t cs) t.tables).all (fun f => !GoogleSql.Tree.noCopy (w.loose t cs) f.table || fadingIn t.tables f.table == some f) && (fadingIn t.tables w.before.target).isNone &&
    (w.there.isSome || w.expires == .never || w.start.has.lookup w.before.target == some false || GoogleSql.Tree.unseen w.before.target cs)

/-- 題名: 期限で行が消えるテーブルを、スクリプトが作りも読みもせず、ほかの者も書くテーブルを変えなければ、文の並びは、読んだものの前と後に、キーを確かめる文を加えただけのものである

変数:
* `w` — スクリプト
* `t` — 依存先のテーブル
* `s` — 最後の文の後に見えるもの
* `cs` — 読んだ文の並び -/
theorem Script.commands_same {w : Script} {t : Desk} {s : GoogleSql.Tree.Scope} (h1 : w.expires = .never) (h2 : expiring t.tables = []) (h3 : w.shared = []) (cs : List GoogleSql.Tree.Command) :
    w.commands t s cs = w.all s cs := by
  have h4 : expiringCopies [] t.tables = [] := by
    unfold expiringCopies
    rw [List.filter_eq_nil_iff.2 fun _ _ => by simp, List.map_nil, List.append_nil, h2]
  have h0 : ∀ x ∈ t.tables, x.expires.loses = false := fun x hx => by
    have := List.filterMap_eq_nil_iff.1 h2 x hx
    have : x.expires = .never := by
      unfold fadingOf GoogleSql.Tree.Fading.of at this
      split at this <;> first | assumption | cases this
    simp [this, Schema.Expiry.loses]
  have h7 : ∀ cs, w.aging t cs = [] := fun cs => by
    rw [Script.aging, List.filter_eq_nil_iff.2 fun x hx => by simp [h0 x hx], List.map_nil]
  have h8 : ∀ cs, w.loose t cs = [] := fun cs => by rw [Script.loose, h3, h7]; rfl
  have h9 : ∀ cs, w.names t cs = [w.before.target] := fun cs => by rw [Script.names, Script.changing, h7]; rfl
  rw [Script.commands, h8, h9, h4]
  exact GoogleSql.Tree.plannedOf_never (fun n hn => by rw [List.mem_singleton.1 hn, Script.age, ite_eq_left rfl, h1]) _ _

/-- 意味: 操作が作るか変えるテーブル `x` の期限。文が分割の期限を設定するテーブル `fading` では、分割を読まないので、どの行も消えうる。ほかは、当たる宣言 `ages` の期限か、`x` がノードのテーブルなら、ノードの設定する期限。 -/
def operationAge (ages : List Schema.Table) (n : RawNode) (fading : List String) (x : String) : Schema.Expiry :=
  if fading.contains x then .anyRow else if (declaredExpiry ages x).loses then declaredExpiry ages x else if x = n.name then n.expires else .never

/-- 意味: 操作の文 `cs` が書くか、期限を設定するテーブルのうち、行が期限で消えうるもの。 -/
def operationNames (ages : List Schema.Table) (n : RawNode) (fading : List String) (cs : List GoogleSql.Tree.Command) : List String :=
  (cs.flatMap (·.writes) ++ fading).eraseDups.filter fun x => (operationAge ages n fading x).loses

/-- 意味: 操作の読んだ文の並び `cs` のそれぞれに、書き加えるもの（`GoogleSql.Tree.planOf`）。 -/
def operationFrames (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) (cs : List GoogleSql.Tree.Command) : List GoogleSql.Tree.Frame :=
  GoogleSql.Tree.planOf [] (operationNames ages n fading cs) (operationAge ages n fading) (expiring tables) ⟨fun _ => none, fun _ => false, fun _ => none⟩ cs

/-- **The statements of an operation, with the rows that an expiration can take away.** `fading` are the tables to which the statements give an
expiration of partitions (`GoogleSql.Tree.Scope.fading`), and `ages` the tables that the project declares with one. The partitioning is not read there, so every row of such a table can go: for each scan by
itself, and from the table after every statement while the script has it. That the table had no expiration before the statement that sets it is not used.

意味: 操作の文の並び `cs` に、期限で行が消えることを書き加えたもの。`tables` のうち期限のあるテーブルを読む走査は、文がそのテーブルを書くか消すまで、消えうる行が欠けていてもよいものにする。操作が作るか変えたテーブルに期限があれば（`operationAge`）、
その後の走査でも、文のそれぞれの後でも、その期限で消えうる行が消えてもよいとする。どれも無ければ、`cs` のまま（`operationCommands_same`）。 -/
def operationCommands (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) (cs : List GoogleSql.Tree.Command) :
    List GoogleSql.Tree.Command := (operationFrames ages n tables fading cs).flatMap GoogleSql.Tree.Frame.written

/-- **What `operationCommands` adds is enough**, whatever rows go and whenever.

意味: 操作の読んだ文 `cs` に、消えうる行のことを書き加えるだけで、行がどこで消えてもよい実行のすべてを言えること。(1) 文のどれもが `GoogleSql.Tree.planFits` のとおりである。(2) 期限のあるテーブルは、操作が作る前に在ると分かっておらず、在るかもしれなければ、期限つきで宣言された依存先でないかぎり、どの文も、作るより前には読まない（`GoogleSql.Tree.unseen`）。(3) 1 つのテーブルの宣言は、期限について 1 つのことを言う。
`has` は、操作の前にテーブルが在るかどうか。 -/
def operationPlaced (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) (has : String → Option Bool) (cs : List GoogleSql.Tree.Command) : Bool :=
  GoogleSql.Tree.planFits [] (operationNames ages n fading cs) (operationAge ages n fading) (expiring tables) has ⟨fun _ => none, fun _ => false, has⟩ cs &&
    (operationNames ages n fading cs).all (fun x => x != GoogleSql.Core.workName && has x != some true && (has x == some false || (fadingIn tables x).isSome || GoogleSql.Tree.unseen x cs)) && (expiring tables).all fun f => f.table != GoogleSql.Core.workName && fadingIn tables f.table == some f

/-- 題名: 期限で行が消えるテーブルを、操作が作りも読みもしなければ、文の並びは、読んだもののままである

変数:
* `n` — 操作。期限で行が消えるテーブルの宣言は、プロジェクトに 1 つも無い
* `tables` — 依存先のテーブル
* `cs` — 読んだ文の並び -/
theorem operationCommands_same {n : RawNode} {tables : List Schema.Table} (h1 : n.expires = .never) (h2 : expiring tables = [])
    (cs : List GoogleSql.Tree.Command) : operationCommands [] n tables [] cs = cs := by
  have h3 : operationNames [] n [] cs = [] := List.filter_eq_nil_iff.2 fun x _ => by simp [operationAge, declaredExpiry, Schema.Expiry.loses, h1]
  rw [operationCommands, operationFrames, h2, h3, GoogleSql.Tree.planOf_none]

/-- 意味: 書き加えることだけでは、行が期限で消えることを言い尽くせないとき（`Script.placed`、`operationPlaced`）の、断る理由の文。原因と、直し方を言う。`own` は、宣言されたテーブルのうち、文が行を変えるもの、`names` は、
スクリプトか操作が作るか変えるテーブルのうち、期限のあるもの、`has` は、最初の文の前にテーブルが在るかどうか。 -/
def lossText (tables : List Schema.Table) (own names : List String) (has : String → Option Bool) (cs : List GoogleSql.Tree.Command) : String :=
  let unknown := names.filter fun n => has n != some true && has n != some false
  let keeps (n : String) := cs.any fun c => c.creates.any fun x => x.1 == n && x.2.1 == .keep
  match own.find? fun n => cs.any fun c => alters n c && !c.target?.any (·.name == n) with
  | some n => "a statement around the query replaces or drops " ++ n ++ ", which is declared with an expiration (expires): which expiration a table made in its place has is not known, so the next run may not find the declared table. " ++
      "Change only its rows (TRUNCATE TABLE and INSERT instead of CREATE OR REPLACE TABLE), or make the table once, outside this node. If its rows do not expire, declare it without expires"
  | none =>
  match unknown.find? keeps with
  | some n => "CREATE TABLE IF NOT EXISTS is sent for " ++ n ++ ", whose rows expire, and whether the table is there before the node runs is not known, so it is not known which rows there can be gone. " ++
      "Write CREATE OR REPLACE TABLE, or make the table once, outside this node, and declare it"
  | none =>
  match unknown.find? fun n => !GoogleSql.Tree.unseen n cs with
  | some n => "a statement reads " ++ n ++ ", whose rows expire, before a statement of the node makes it, and whether the table is there then is not known. " ++
      "Send that statement after the one that makes the table, make the node an incremental one, or declare no expiration for it if its rows do not expire"
  | none =>
  match (expiring tables).find? fun f => fadingIn tables f.table != some f with
  | some f => f.table ++ " is declared twice, with different expirations (expires). Declare it once"
  | none => "a statement uses a table whose rows expire" ++ (match names ++ (expiring tables).map (·.table) with | [] => "" | ns => " (" ++ ", ".intercalate ns.eraseDups ++ ")") ++
      " in a way for which Flowtract cannot say at which places its rows can be gone. Supported are INSERT, UPDATE, DELETE, MERGE and TRUNCATE on such a table, reading it, and CREATE TABLE IF NOT EXISTS where it is known whether the table is there. " ++
      "Do anything else to it outside this node, and give no variable the name of the table"

/-- 意味: スクリプトについての `lossText`。 -/
def Script.lossText (w : Script) (t : Desk) (cs : List GoogleSql.Tree.Command) : String :=
  Translate.lossText t.tables (w.changing t cs) (if w.expires.loses then w.names t cs else w.changing t cs) (w.start.has.lookup ·) cs

/-- 意味: 新しい行の属する分割を置き換えるスクリプト（`swap`）の、読んだ文 `cs` が、宣言した分割をそのとおりに置き換える文を含むこと（`swapOf`）。ほかのスクリプトでは真。 -/
def Script.swapsRight (w : Script) (cs : List GoogleSql.Tree.Command) : Bool :=
  w.swap.all fun p => (swapOf w.before.target ((w.own.map fun t => t.cols.map (·.1)).getD []) p cs).isSome

/-- 意味: `swapsRight` でないときの、断る理由。 -/
def Script.swapText (w : Script) : String :=
  "the statements that Flowtract wrote for the replacement of the partitions of the new rows (partition column " ++ (w.swap.map (·.field)).getD "" ++
    ") could not be shown to replace exactly these partitions"

/-- 意味: 文の並び `ns` のうち、対象の最後の版を作るものの列の名前が、最後の文の後に見えるもの `s` にある対象のテーブルの列の名前と、順序まで同じであること。ツールが書く更新の文は、
`s` の列の名前で、列を指す。 -/
def Script.namesColumns (w : Script) (ns : List GoogleSql.Tree.Node) (s : GoogleSql.Tree.Scope) : Bool :=
  (s.table? w.before.target).all fun t => ns.all fun y => y.name != w.final || y.stmt.output.map (·.1) == t.cols.map (·.1)

/-- **Which end a refused check has.** A check that fails because of a form the project's SQL or its declaration has ends as unsupported (4) and names it: `Desk.follows`, whose message names the
statement of the script. A check of what Flowtract wrote itself, or of its own conversion, ends as a failure of its own (5), because nothing in the project is wrong or unsupported: `Script.swapsRight`, `Script.namesColumns`,
`handsOver`, `spanned`, `besided`, `Delivered.Checked`. Neither delivers a translation.
`Script.copiesForm` looks at statements Flowtract wrote as well, and ends as unsupported because the partitions of the project's table can be the cause.
Four of these checks recognise the form of statements by what the reader made of them: `Script.swapsRight`, `Script.copiesForm`, `handsOver` and `spanned`. `Flowtract.Translate.OwnForms` runs the reader and them on
these statements while Flowtract is built, so that a change of the reader they do not follow ends the build.

意味: スクリプトを、パイプラインの文の並びに直したもの。3 つ目は、最後の文の後に見えるもの。 -/
def Script.read (w : Script) (desk : String → Desk) (sha : ByteArray → String) :
    M (List Request ⊕ (List GoogleSql.Tree.Node × GoogleSql.Tree.Scope × List Exchange)) := do
  match ← (desk w.path).jobs 0 w.before w.texts with
  | .wait rs => .ok (.inl rs)
  | .read cs s ex =>
    if !(desk w.path).follows w.before w.texts then stopUnsupported (desk w.path).node "script" ((desk w.path).branchesText w.before w.texts)
    else if !w.readsSame (desk w.path) s then stopUnsupported (desk w.path).node "update" (w.readText (desk w.path) s)
    else if !w.copiesAlike (desk w.path) then stopUnsupported (desk w.path).node "update" (w.copiesText (desk w.path))
    else if cs.any w.leaks then
      stopUnsupported (desk w.path).node "update" "with onSchemaChange other than IGNORE Dataform sends the update through EXECUTE IMMEDIATE, where the variables of the script are not visible, and a condition of the update reads one"
    else if !w.keepsColumns cs then stopUnsupported (desk w.path).node "schema change" (w.columnsText cs)
    else if !w.keepsLimits s then stopUnsupported (desk w.path).node "update" (w.limitsText s)
    else match w.unlaid? cs with
    | some l => stopUnsupported (desk w.path).node "SQL" (layoutText l)
    | none =>
      if !w.swapsRight cs then stopFailed ("node " ++ (desk w.path).node ++ ": " ++ w.swapText)
      else if !w.copiesApart (desk w.path) (w.all s cs) then stopUnsupported (desk w.path).node "name" (w.copiesApartText (desk w.path) (w.all s cs))
      else match GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands (desk w.path) s cs) with
      | .error r => stopReasons (desk w.path).node r
      | .ok (ns, _) =>
        if !w.namesColumns ns s then stopFailed ("node " ++ (desk w.path).node ++ ": its statements do not make the names of the columns that are known of its table")
        else if !w.placed (desk w.path) (w.all s cs) then stopUnsupported (desk w.path).node "partition expiration" (w.lossText (desk w.path) (w.all s cs))
        else .ok (.inr (ns, s, ex.map fun x => { exchange sha x.1 x.2.1 with writes := x.2.2 }))

/-- 意味: 文の並び `ns` が、スクリプトのジョブの文字列を、文に切り、文ごとの答えを読み、期限で行が消えることを書き加えて（`Script.commands`）直したもので、`s` が、最後の文の後に見えるもので
あること。`EXECUTE IMMEDIATE` で実行される文は、そこから見えない変数を読まない。作成の後のテーブルが分かっているときは、列の制限と既定の丸め方が変わらず、
ツールが列を比べるなら、列も変わらない。対象を作るどの文も、分割とクラスタ化の句が挙げる列を、句の受け付ける型で作る。ツールが対象の列を途中で読んで文を書くなら、そのときの列は、文を書くのに使ったものである
（`Script.readsSame`）。複製のジョブで分割を置き換えるなら、複製の元は、対象と同じ列を持ち、対象の分割は、作成の後と同じである（`Script.copiesAlike`）。
分岐のために書いた文の並びは、検査を通る（`Desk.follows`）。写しの名前を、ほかのどれも使わない（`Script.copiesApart`）。書き加えたことは、足りている（`Script.placed`）。
新しい行の属する分割を置き換えるスクリプトは、宣言した分割をそのとおりに置き換える文を含む（`Script.swapsRight`）。対象の列の名前は、最後の文の後に見えるものである（`Script.namesColumns`）。 -/
def Script.Ends (w : Script) (desk : String → Desk) (ns : List GoogleSql.Tree.Node) (s : GoogleSql.Tree.Scope) : Prop :=
  ∃ cs ms, Jobs (desk w.path) 0 w.before w.texts cs s ∧ GoogleSql.Tree.Script.nodes w.helpers w.start w.before.target w.final (w.commands (desk w.path) s cs) = .ok (ns, ms) ∧
    cs.any w.leaks = false ∧ w.keepsColumns cs = true ∧ w.keepsLimits s = true ∧ w.unlaid? cs = none ∧ w.readsSame (desk w.path) s = true ∧ w.copiesAlike (desk w.path) = true ∧
    (desk w.path).follows w.before w.texts = true ∧ w.swapsRight cs = true ∧ w.copiesApart (desk w.path) (w.all s cs) = true ∧ w.placed (desk w.path) (w.all s cs) = true ∧ w.namesColumns ns s = true

/-- 意味: 文の並び `ns` が、スクリプトを読んで直したものであること（`Script.Ends`）。 -/
def Script.Gives (w : Script) (desk : String → Desk) (ns : List GoogleSql.Tree.Node) : Prop := ∃ s, w.Ends desk ns s

/-- The jobs of a node, or the reason why they cannot be written. -/
def jobsOf (n : RawNode) (columns : List String) (path : Adapter.RunPath) : M (List String) :=
  match n.snapshotFault? columns path with
  | some why => stopUnsupported n.name "update" why
  | none =>
    match n.jobs (n.destination columns) path with
    | some js => .ok js
    | none => stopUnsupported n.name "update" "the statements the tool sends cannot be written from what the artifact declares"

/-- 題名: 更新の文を正確に書けない列を持つ snapshot は、文を作らずに断る

変数:
* `n` — ノード。例: 列 `dbt_valid_to` を出力する `snapshot`
* `columns` — 作られるテーブルの列
* `path` — 実行の種類。例: 増分更新
* `why` — その理由
* `js` — ジョブの文字列の並び -/
theorem snapshot_fault_refused {n : RawNode} {columns : List String} {path : Adapter.RunPath} {why : String}
    (h : n.snapshotFault? columns path = some why) (js : List String) : jobsOf n columns path ≠ .ok js := by
  have h2 : jobsOf n columns path = stopUnsupported n.name "update" why := by
    simp only [jobsOf, h]
  rw [h2]
  unfold stopUnsupported
  intro hj
  cases hj

/-- 意味: `Script.there` の値。`cs` は、最初の文の前に在ると分かっている、ノードのテーブルの列。 -/
def tableOf (n : RawNode) (cs : List (String × GoogleSql.Tree.Ty)) : GoogleSql.Tree.Target :=
  ⟨n.name, GoogleSql.Tree.fresh 1 (cs.map fun c => GoogleSql.Tree.Build.new 0 c.1 c.2), []⟩

mutual
/-- 意味: 型の中の STRUCT に、NOT NULL の項目があること。 -/
def requiredInside : Schema.ColType → Bool
  | .struct fs => requiredField fs
  | _ => false
/-- 意味: 項目の並びに、NOT NULL の項目があること。項目の型の中も見る。 -/
def requiredField : List Schema.Field → Bool
  | [] => false
  | .mk _ t m :: fs => decide (m = .required) || requiredInside t || requiredField fs
end

/-- **The columns of a declared table that a script may write**, as the statements see them. An array column is left to the refusal (`besideText?`): its
rows would have to be shown to be stored as they are.

意味: 前後の文が書くほかのテーブル `t` が、最初の文の前に在るときの、文から見えるもの。列と制限は宣言から来る。既定の値は無いとし、
それを使う文があれば、そのことが前提になる（`GoogleSql.Tree.Scope.relies`）。NOT NULL の列では、既定の値は分からないとし、値を与えない文を断る。NULL になるとすれば、いつも失敗することになるからである。どの列も、
値の意味を持ち、配列を含まない型で、疑似列でも、NOT NULL の項目を持つ STRUCT でもないときに限る。 -/
def writable? (t : Schema.Table) : Option GoogleSql.Tree.ScopeTable :=
  if t.columns.all fun c => !c.pseudo && !requiredInside c.type && (columnType? c).any (·.storedAsIs) then
    some { name := t.table, cols := (modelColumns t).map fun c => (c.1.name, GoogleSql.Tree.plainTy c.2)
           limits := t.columns.map fun c =>
             let l : GoogleSql.Tree.Limit := { required := decide (c.mode = .required) }
             match c.type, c.params with
             | .string, [n] | .bytes, [n] => { l with length := some n }
             | .numeric, p :: s | .bignumeric, p :: s => { l with digits := some (p, s.head?.map (·)) }
             | _, _ => l
           defaults := t.columns.map fun c => if c.mode = .required then .unknown "it is declared NOT NULL, and the declaration does not say with which default value" else .none
           laid := (([], []), some t.table) }
  else none

/-- 意味: ノード `n` の前後の文が書くほかのテーブルのうち、宣言されていて、最初の文の前に在るもの。 -/
def besideTables (n : RawNode) (tables : List Schema.Table) : List GoogleSql.Tree.ScopeTable :=
  (tables.filter fun t => n.beside.contains t.table).filterMap writable?

/-- How such a table is partitioned is not in its declaration, so nothing is known of it. -/
theorem besideTables_form {n : RawNode} {tables : List Schema.Table} {t : GoogleSql.Tree.ScopeTable} (h : t ∈ besideTables n tables) : t.name ∈ n.beside ∧ t.form = none := by
  obtain ⟨u, hu, hw⟩ := List.mem_filterMap.1 h
  unfold writable? at hw
  split at hw
  · cases hw
    exact ⟨List.contains_iff_mem.1 (List.mem_filter.1 hu).2, rfl⟩
  · cases hw

/-- 意味: ノード `n` の文が、対象のほかのテーブルについて見るもの。書いてよいもの（`besideTables`）、宣言された依存先 `tables` の列、強制される契約の外部キーのうち、指すテーブルとその列が `tables` に在るもの、最初の文の前から在るかもしれないキー。 -/
def aroundTables (n : RawNode) (tables : List Schema.Table) : GoogleSql.Tree.Surroundings where
  writes := besideTables n tables
  seen := tables.map seenColumns
  owed := n.foreign.filterMap fun k => (tables.find? (·.table == k.to)).bind fun t =>
    let cols := (seenColumns t).2
    (k.refers.mapM fun c => cols.findIdx? fun x => GoogleSql.Tree.sameColumn x.1 c).map fun places =>
      let types := cols.map fun c => (c.1, c.2.bind (·.sql?))
      (k.columns, k.to, places.map Int.ofNat, places.map fun i => (types[i]?).bind (·.2), some types)
  known := n.knownFirst
  stands := n.standing
  opening := n.past.filterMap fun t => (tables.find? (·.table == Adapter.pastName t)).map fun d => ⟨t, d.table, (seenColumns d).2⟩
  anytime := n.anytime
  replacing := n.copySource.isSome
where
  seenColumns (t : Schema.Table) : String × List (String × Option GoogleSql.Tree.Ty) := (t.table, t.columns.map fun c => (c.name, (columnType? c).map GoogleSql.Tree.plainTy))

/-- 意味: スクリプトの前に分かっていること。`names` は、依存先の名前と、文が書いてよい、前からあるテーブルの名前。`there` は、文が、対象のほかのテーブルについて見るもの。 -/
structure Start where
  names : GoogleSql.Tree.Names
  there : GoogleSql.Tree.Surroundings := {}

/-- 意味: 最初の文の前に確かめるキー（`GoogleSql.Tree.Scope.firstChecks`）。`existing` は、最初の文の前に在ると分かっている、ノード `n` のテーブル。これで足りることは、`step_keys_first` が述べる。 -/
def Start.first (start : Start) (n : RawNode) (existing : Option GoogleSql.Tree.ScopeTable) : List GoogleSql.Tree.Command :=
  (GoogleSql.Tree.Scope.start n.name existing start.there).firstChecks n.rewritten n.readKeys

/-- 意味: キーの並び `ks`（テーブルとの組）のうち、文 `cs` が、そのテーブルも、キーの指すテーブルも、書かず、消さないもの。 -/
def untouched (cs : List GoogleSql.Tree.Command) (ks : List (String × GoogleSql.TableKey)) : List (String × GoogleSql.TableKey) :=
  ks.filter fun x => !(cs.flatMap (·.touched)).contains x.1 && x.2.refers.all fun r => !(cs.flatMap (·.touched)).contains r.1

/-- The other tables that an operation writes are known from its statements alone (`Adapter.RawNode.beside` has none of them), so a table that it names as a dependency and makes anew counts there as one that it only reads.

意味: 操作 `n` で、読んだ文 `cs` の書くか消すテーブルにかかわるキーを、最初の文の前に確かめるもの（`RawNode.readKeys`）から除いたもの。その確認は、書く前の内容を読むことになる。書いた後のキーは、文の後で確かめる。 -/
def operationReads (n : RawNode) (cs : List GoogleSql.Tree.Command) : RawNode := { n with readKeys := untouched cs n.readKeys }

/-- **What an operation is asked, and where.** An operation runs through no `Script`, so its checks stand here: those before its first statement are the same as for every script (`Start.first`), but for the keys of the tables that it writes itself (`operationReads`), and nothing else puts them there.

意味: 操作 `n` の読んだ文 `cs` の前に、最初の文の前に確かめるキーの確認を、後に、ほかの要素が宣言するキーの確認を加えた並び。`ws` は、自分の名前のほかに書くテーブル、`s` は、最後の文の後に見えるもの。 -/
def operationAll (n : RawNode) (start : Start) (ws : List String) (s : GoogleSql.Tree.Scope) (cs : List GoogleSql.Tree.Command) : List GoogleSql.Tree.Command :=
  start.first (operationReads n cs) none ++ (cs ++ s.lastChecks (n.lateOn ws))

/-- 意味: 実行の前の状態に応じて変わらないノードの、スクリプト。 -/
def tableScript (n : RawNode) (start : Start) (texts : List String) : Script :=
  ⟨"create", texts, .start n.name none start.there, start.names, n.helpers ++ n.beside, n.name, n.expires, none, none, none, none, n.layout, none, none, n.shared, start.first n none, n.late, none⟩

/-- 意味: 自分のテーブルの前の内容を持ち越さない操作 `n` を、スクリプトの形に書いたもの。`cs` は、`texts` を読んだ文である。それに加える確認（`Script.all`）は、`operationAll` と同じである。送る並びは、`Script.commands` ではなく `operationCommands` が作る。 -/
def operationScript (n : RawNode) (start : Start) (ws texts : List String) (cs : List GoogleSql.Tree.Command) : Script :=
  { tableScript n start texts with first := start.first (operationReads n cs) none, late := n.lateOn ws }

/-- 意味: 更新するノードの、テーブルが無いときのスクリプト。 -/
def createScript (n : RawNode) (start : Start) (texts : List String) : Script :=
  ⟨"create", texts, .start n.name none start.there, { start.names with has := (n.name, false) :: start.names.has }, n.helpers ++ n.beside, GoogleSql.Core.after n.name, n.expires, none, none, none, none, n.layout, n.asked .create, none, n.shared, start.first n none, n.late, none⟩

/-- 意味: 更新するノードの、テーブルが在るときのスクリプト。`own` は、作成の後のテーブル。 -/
def updateScript (n : RawNode) (start : Start) (own : GoogleSql.Tree.ScopeTable) (texts : List String) : Script :=
  let before : GoogleSql.Tree.Scope := .start n.name (some own) start.there
  let names := before.names n.name
  let known := start.names
  ⟨"incremental", texts, before, ⟨names.cur ++ known.cur, names.has ++ known.has, known.temps, names.types ++ known.types, names.used ++ known.used, names.made ++ known.made⟩,
    n.helpers ++ n.beside, GoogleSql.Core.after n.name, n.expires, some (tableOf n own.cols), n.dynamicSource, some own, n.staging?, n.layout, n.asked .incremental, n.copySource, n.shared, start.first n (some own), n.late, n.swapped⟩

/-- 意味: 全件更新のスクリプト。テーブルは、在ることも無いこともある。在るときの行は、どの文も読めないので、期限で消えることは最初の文の後から書き加える。送る文字列が作成のときと同じなら、同じ要求の答えを使う。
`own` は、作成の後のテーブル。 -/
def refreshScript (n : RawNode) (start : Start) (own : GoogleSql.Tree.ScopeTable) (created texts : List String) : Script :=
  ⟨if texts = created then "create" else "refresh", texts, .start n.name none start.there, start.names, n.helpers ++ n.beside, GoogleSql.Core.after n.name, n.expires, none, none, some own, none, n.layout, none, none, n.shared, start.first n none, n.late, none⟩

/-- 意味: スクリプトの前に分かっている、依存先の名前。 -/
def startNames (moved deps : List String) : GoogleSql.Tree.Names :=
  let changed := deps.filter moved.contains
  { cur := changed.map fun d => (d, GoogleSql.Core.after d), used := changed.map GoogleSql.Core.after }

/-- 意味: 依存先の名前に、文が書いてよい、前からあるテーブル `there` を加えたもの。その前の内容は、同じ名前の外部の入力テーブルが持つ。 -/
def besideNames (there : List GoogleSql.Tree.ScopeTable) (s : GoogleSql.Tree.Names) : GoogleSql.Tree.Names :=
  { s with cur := there.map (fun t => (t.name, t.name)) ++ s.cur, has := there.map (fun t => (t.name, true)) ++ s.has
           types := there.map (fun t => (t.name, t.cols.filterMap (·.2.sql?))) ++ s.types, used := there.map (·.name) ++ s.used }

/-- 意味: ノード `n` のスクリプトの前に分かっていること。`moved` は、更新した後の内容を読むノード、`tables` は、宣言された依存先。 -/
def startOf (n : RawNode) (moved : List String) (tables : List Schema.Table) : Start :=
  ⟨besideNames (besideTables n tables) (startNames moved (tables.map (·.table))), aroundTables n tables⟩

/-- 意味: ノードが自分の書いたほかのテーブル `w` を後で読むとき、実行の間にほかの誰もそれを書かず、書いた行と値が実行するアカウントから隠されていないという、
外部で確認する前提の文。`unseen` は、プロジェクトのほかの要素のうち、実行するもののすべては成果物から分からないものの名前。 -/
def aloneText (unseen : List String) (w : String) : String :=
  "While this node runs, nobody else writes the table " ++ w ++ ": Flowtract takes it that every statement of the node which reads it finds the rows that were there before the node, with exactly what the node itself did to them until then (and, if the table is declared with an expiration, less the rows it can have removed). " ++
    "That is about every other writer: another run of this project at the same time, other projects and tools, and manual changes. " ++
    "In the SQL that the artifact shows of the other entries of this project, those outside the closure and the hooks of the project included, the name of the table was found nowhere but where the table is only read, where the name is one of a column, or where the rows of the table stay as they are (GRANT or REVOKE, CREATE TABLE IF NOT EXISTS without a query). " ++
    "Macros are not read: SQL that a macro runs by itself while dbt renders a model (run_query, call statement) is not seen, so confirm that none of them writes the table. " ++
    (if unseen.isEmpty then "" else "Not all that these entries run can be seen in the artifact, so confirm it of each of them: " ++ ", ".intercalate unseen ++ ". ") ++
    "The account that runs the node also sees every row it wrote there with its real values: no row access policy and no data masking of the table hides them from it."

/-- 意味: 前後の文が CREATE OR REPLACE TABLE で作り直すほかのテーブル `w` が、前から在れば、置き換えられるものであるという、外部で確認する前提の文。 -/
def replaceableText (w : String) : String :=
  "If there is something under the name " ++ w ++ " when this node starts, whether it was there before the run or an earlier entry of the run made it, it is a table, and no view, with the partitioning and the clustering that the first statement replacing it writes. " ++
    "BigQuery refuses to replace a table with one that is partitioned or clustered in another way, and the run fails."

/-- 意味: 前後の文が行を変えるほかのテーブル `w` について、同時の変更のために失敗しないという、外部で確認する前提の文。`unseen` は、プロジェクトのほかの要素のうち、
実行するもののすべては成果物から分からないものの名前。 -/
def conflictText (unseen : List String) (w : String) : String :=
  "While this node runs, no UPDATE, DELETE or MERGE of it on the table " ++ w ++ " fails because of another change of the table at the same time: BigQuery can end a statement with an error " ++
    "when another one, of this project, of another project or by hand, changes the same table meanwhile. " ++
    (if unseen.isEmpty then "" else "Not all that these entries of this project run can be seen in the artifact, so ask it of each of them as well: " ++ ", ".intercalate unseen ++ ". ") ++
    "Which rows the statement finds is left open: Flowtract takes any rows of the declared columns."

/-- 意味: ノード `n` の処理 `s` に、テーブル `w` の写しの行を、加えるのとは違うしかたで変える文があること。 -/
def changesCopy (n : String) (s : GoogleSql.Tree.Stage) (w : String) : Bool :=
  let own := GoogleSql.Tree.copyName w :: versionsLeft n s (GoogleSql.Tree.copyName w)
  (s.sequences n).any fun xs => xs.any fun x => writtenTable n xs x == GoogleSql.Tree.copyName w && !appends own x && (namedIn x).any own.contains

/-- 意味: ノード `n` の処理 `s` に、テーブル `w` の、文の前からある行を、加えるのとは違うしかたで変える文があること。ほかの要素も書くテーブルでは、写しを変える文を見る。 -/
def changesRows (n : String) (s : GoogleSql.Tree.Stage) (w : String) : Bool :=
  let own := w :: versionsLeft n s w
  changesCopy n s w || (s.branches n).any fun b => b.2.any fun x => writtenTable n b.2 x == w && !x.stmt.isLoss && !appends own x && (namedIn x).any (w :: openings n b.2 w).contains

/-- 意味: 要素 `x` の送る処理のうち、効果を契約が述べるものが、契約によれば書くテーブル。要素の文に、書くテーブルの名前は無い。 -/
def declaredWrites (cs : List ContractDecl) (x : Adapter.Writer) : List String :=
  (cs.filterMap (·.effect)).filterMap fun e =>
    if if isText e.statement then x.texts.any fun t => (t.splitOn e.statement).length > 1
      else x.runs.any fun t => (Adapter.calledPaths t).any (GoogleSql.mayName e.statement)
    then e.gives.table? else none

/-- 意味: 契約が述べる書き込みを、書かれた文と同じに見えるように加えた要素。読み取りの説明（`Adapter.writersBeside`）にだけ使う。 -/
def withDeclaredWrites (cs : List ContractDecl) (x : Adapter.Writer) : Adapter.Writer :=
  match declaredWrites cs x with
  | [] => x
  | ts => { x with texts := x.texts ++ ts.map fun t => "INSERT INTO `" ++ t ++ "` SELECT 1" }

/-- 意味: 閉包の外の要素が、契約によれば、閉包のノードの使うか書くテーブルを書くことの警告。要素の文にテーブルの名前は無いので、契約の `gives` から名前を挙げる。 -/
def writtenByContract (ws : List Adapter.Writer) (cs : List ContractDecl) (closure : List String) (done : List Done) : List Adapter.Warning :=
  (ws.filter fun x => !closure.contains x.name).flatMap fun x => (declaredWrites cs x).eraseDups.flatMap fun t =>
    done.filterMap fun d =>
      if x.name != d.raw.origin && (d.raw.name :: d.raw.declaredDeps ++ d.raw.beside).any (GoogleSql.mayName t) then
        some { code := "table_written_by_contract", subject := t ++ ", used or written by " ++ d.raw.name ++ ", written by " ++ x.name, node := d.raw.name
               confirm := "The named entry of the project, which is not verified together with this node, calls processing that writes this table, as a contract of the project says. To be confirmed outside Flowtract: whenever this node reads the table, its rows satisfy what the specification states of them and are those the report speaks about, also in the first run and when both run at the same time." }
      else none

/-- 意味: ノード `n` の前後の文が書くほかのテーブルについて、外部で確認する前提の文。`source` は、読み終えた処理、`scopes` は、スクリプトの後に見えるもの。
作り直すテーブルが、どのスクリプトの後にも残っても、最初の実行の前に手で作られたものや、閉包の外の要素が作ったものがありうるので、前提にする。 -/
def besideNotes (n : RawNode) (source : GoogleSql.Tree.Stage) (scopes : List GoogleSql.Tree.Scope) : List String :=
  (n.beside.filter fun w => relies n.name source w).map (aloneText n.unseen) ++
    ((n.beside.filter fun w => scopes.any fun s => s.replaced.any (·.1 == w)).map replaceableText ++
      (n.beside.filter fun w => changesRows n.name source w).map (conflictText n.unseen))

/-- 意味: 読み終えたスクリプトのノード。`parts` は、実行の種類ごとの、文から見える宣言と文の並びで、最初のものが作成。列は、作成の
文のうち、ノードのテーブルを作るものの列である。`plain` と `fading` は、`Done` のもの。`scopes` は、スクリプトの後に見えるもの。 -/
def scripted (sha : ByteArray → String) (moved : List String) (tables : List Schema.Table) (x : Mentioned) (source : GoogleSql.Tree.Stage)
    (parts : List (GoogleSql.Tree.Decls × List GoogleSql.Tree.Node)) (notes : List String) (ex : List Exchange)
    (plain : Option Rel := none) (fading : List String := []) (scopes : List GoogleSql.Tree.Scope := []) : M Looked := do
  let conv ← parts.mapM fun part => convertedAll x.node.name part.1 part.2
  let out := if source.isUpdate then GoogleSql.Core.after x.node.name else x.node.name
  match ((parts.flatMap (·.2)).zip conv.flatten).find? (·.1.name == out) with
  | none => stopFailed ("node " ++ x.node.name ++ ": a script without a statement that makes the table")
  | some (_, cols, _) =>
    let plans := conv.flatten.map (·.2)
    let read := plans.flatMap (·.tables) ++ (parts.flatMap (·.2)).flatMap namedIn
    let versions := versionsIn read
    let past := versions.map GoogleSql.Tree.current
    let deps := (tables.map (·.table)).filter fun d => read.contains (now moved d) || past.contains d
    .ok (.done ⟨x.node, x.sql, tables, source, (plans.flatMap (·.callees)).eraseDups, deps, versions, (notes ++ besideNotes x.node source scopes).eraseDups, plain, fading, scopes.flatMap (·.tables),
      (scopes.flatMap (·.assumed)).eraseDups, (scopes.flatMap (·.kinds)).eraseDups, scopes.flatMap (·.replaced), (scopes.flatMap (·.routines)).eraseDups, (scopes.flatMap (·.answered)).eraseDups, (scopes.flatMap (·.unread)).eraseDups, scopes.map (·.keys), scopes.flatMap (·.visits), scopes.flatMap (·.bodies), (scopes.flatMap (·.met)).eraseDups, begunIn scopes, none, scopes.flatMap (·.commands), (scopes.flatMap (·.modelNames)).eraseDups, (scopes.flatMap (·.goneModels)).eraseDups, (scopes.flatMap (·.altered)).eraseDups⟩ cols (exchange sha x.request x.payload :: ex))

/-- 意味: スクリプトの読み取りの、まだ要る要求。 -/
def waiting {α : Type} (l : List (List Request ⊕ α)) : List Request := l.flatMap fun | .inl rs => rs | .inr _ => []

/-- 意味: 全件更新のスクリプト。宣言が許さなければ、無い。 -/
def refreshScripts (n : RawNode) (start : Start) (own : GoogleSql.Tree.ScopeTable) (creation columns : List String) (inc : Adapter.RawIncremental) :
    M (List Script) :=
  if inc.fullRefresh = .allowed then (jobsOf n columns .refresh).map fun ts => [refreshScript n start own creation ts] else .ok []

/-- 意味: LIKE、COPY、CLONE の元のテーブルのうち、新しいテーブルが引き継ぐものを、読み取りが無いものとしている（`GoogleSql.Tree.Scope.inherited`）最初の
ものと、その理由。古い分割の行が消える期限を持つもの（ノード `n` 自身のテーブルを含む）と、宣言されたスキーマに NOT NULL の列か項目、または、長さや桁の
指定のある列を持つもの。 -/
def copiedLimit (n : RawNode) (tables : List Schema.Table) (s : GoogleSql.Tree.Scope) : Option String :=
  s.copied.findSome? fun name =>
    if n.expires.loses && name == n.name then some (name ++ ", which this node gives a partition expiration, so that it loses rows by age")
    else (tables.find? (·.table == name)).bind fun t =>
      if t.expires.loses then some (name ++ ", which loses rows by age (a partition expiration)")
      else (t.columns.find? fun c => decide (c.mode = .required) || requiredInside c.type || !c.params.isEmpty).map fun c =>
        name ++ ", whose column " ++ c.name ++ " is declared NOT NULL, or with a NOT NULL field, a length or a precision"

/-- 意味: スクリプトが定義した、残る関数のうち、読み取りがノードの文字列に見つけなかったもの（`Adapter.definedFunctions`）。別のノードも同じ関数を
定義していないことを、読み取りが見つけた名前で確かめるので（`checkKinds`）、見つけていないものは断る。 -/
def unlisted? (n : RawNode) (s : GoogleSql.Tree.Scope) : Option String :=
  let listed := (n.runs.sqls.map (·.2)).eraseDups.flatMap Adapter.definedFunctions
  s.functions.find? fun f => (GoogleSql.Tree.lastingParts? f).isSome && !listed.contains f

def unlistedText (f : String) : String :=
  "the statements define the function " ++ f ++ " in a form that is not found in the text (for example with EXECUTE IMMEDIATE); write CREATE OR REPLACE FUNCTION project.dataset.name as a statement of its own"

/-- 意味: LIKE、COPY、CLONE の元になったテーブルのうち、期限つきの宣言 `ages` が当たるもの。操作が自分で作ったテーブルも含む。新しいテーブルが期限を引き継ぎうるので、
`copiedLimit` が断る。 -/
def copiedAges (ages : List Schema.Table) (s : GoogleSql.Tree.Scope) : List Schema.Table :=
  (s.copied.filter fun t => (declaredExpiry ages t).loses).map fun t => { table := t, columns := [], expires := declaredExpiry ages t }

/-- **The copy jobs of the next run write into the table that this run leaves.** The statement of the tool that creates the table has the partitioning of the settings, and
what it asks of a table that it may replace is recorded (`GoogleSql.Tree.Scope.replaced`). A hook can make the table anew.

意味: 分割を複製のジョブで置き換えるノード（`copySource`）で、どのスクリプト `scopes` も、作成の後のテーブル `own` と同じ分割とクラスタ化のテーブルを残し、それが、ツールの作成の文（`scopes` の初めのスクリプトの中）が
書くものと同じだと分かっていること。ほかのノードでは真。 -/
def copiesFit (n : RawNode) (own : Option GoogleSql.Tree.ScopeTable) (scopes : List GoogleSql.Tree.Scope) : Bool :=
  n.copySource.isNone || own.any fun own => own.steady && !own.laid.1.1.isEmpty && (scopes.head?.any fun s => s.replaced.any (·.1 == n.name)) &&
    scopes.all fun s => ((s.table? n.name).any fun t => decide (t.form = own.form)) && s.replaced.all fun x => x.1 != n.name || decide (x.2 = own.form)

/-- 意味: スクリプトの後に見えるもの `s` のテーブルに在るかもしれない外部キーと、ほかの要素が宣言する、列のそろった外部キーのうち、指すテーブルが見えないもの。テーブルと、指すテーブルの組。無ければ「なし」。 -/
def keyUnseen? (n : RawNode) (s : GoogleSql.Tree.Scope) : Option (String × String) :=
  s.unseenRefs.head?.or ((n.lateOn (s.tables.map (·.name))).findSome? fun x => ((s.table? x.1).filter (·.hasColumns x.2.columns)).bind fun _ => x.2.refers.bind fun r =>
    if (s.columns? r.1).isSome then none else some (x.1, r.1))

/-- **What a script leaves is what the next one was told.** `own` is the table after its creation: an update reads it as the table that is there
before the run, so that no run may leave another default value.

意味: スクリプトの後に見えるもの `scopes` の確認。LIKE、COPY、CLONE の元に、引き継がれる制限と、分割の期限が無いこと。`own`（作成の後のテーブル）で分かっている
既定の値が、どのスクリプトの後でも同じであること。複製のジョブを送るノードでは、分割も同じであること（`copiesFit`）。契約の述べる処理が書くテーブルに、代わりの文が残っていないこと（残れば、そのキーを確かめていない）。残すテーブルのどのキーも、ほかの要素が宣言するものも、確かめられること（`keyUnseen?`）。操作のほかのノードでは、文が分割の期限を設定しないこと。操作では、その期限で行が消えることを文に書き加える（`operationCommands`）。 -/
def checkScopes (n : RawNode) (tables : List Schema.Table) (own : Option GoogleSql.Tree.ScopeTable) (scopes : List GoogleSql.Tree.Scope) : M Unit :=
  match scopes.findSome? (unlisted? n) with
  | some f => stopUnsupported n.name "CREATE FUNCTION" (unlistedText f)
  | none =>
  if n.kind != .operation && scopes.any (!·.fading.isEmpty) then
    stopUnsupported n.name "partition expiration" ("a statement around the query sets partition_expiration_days of " ++ ", ".intercalate (scopes.flatMap (·.fading)).eraseDups ++
      "; set the expiration in the configuration of the node instead (Dataform: partitionExpirationDays; dbt: partition_expiration_days)")
  else if (n.kind != .operation || own.isSome) && scopes.any (·.shows) then
    stopUnsupported n.name "CREATE EXTERNAL TABLE or CREATE VIEW" "beside a table or a view of the same node; put it into an operation of its own"
  else match scopes.findSome? (copiedLimit n tables) with
  | some x => stopUnsupported n.name "CREATE TABLE LIKE, COPY or CLONE" ("of " ++ x ++
      ": the new table takes this over. Write the columns of the new table, or CREATE TABLE with a query, instead")
  | none =>
  match GoogleSql.Tree.touchedKey? scopes with
  | some x => stopUnsupported n.name "ALTER TABLE" ("a statement drops, renames or converts the column " ++ x.2 ++ " of " ++ x.1 ++ ", which can still have the key of an earlier run on this column; write DROP PRIMARY KEY IF EXISTS, or DROP CONSTRAINT IF EXISTS, before it")
  | none =>
    match own.bind fun own => scopes.findSome? fun s => (s.table? n.name).bind own.difference with
    | some c => stopUnsupported n.name "update" ("a run leaves another default value of the column " ++ c ++
        " than the creation of the table, so that the next run would not find what was read. Write the same default value in the statements that create the table")
    | none => if copiesFit n own scopes then (if scopes.all (·.given.isEmpty) then
        match scopes.findSome? (keyUnseen? n) with
        | some x => stopUnsupported n.name "FOREIGN KEY" ((GoogleSql.Tree.unseenRefText x).1 ++ "; write " ++ (GoogleSql.Tree.unseenRefText x).2)
        | none => .ok ()
      else stopFailed ("node " ++ n.name ++ ": the statements for a contract leave out a table that it writes, so that its keys were not asked")) else stopUnsupported n.name "update"
      "with copy_partitions dbt copies partitions into the table, so it has to keep the partitioning and the clustering that the settings declare. A statement around the query drops the table or makes it before the tool does, or leaves it with another partitioning or clustering, or with one that is not known. Neither drop the table nor make it anew in a hook"

/-- 題名: 読み終えたスクリプトが定義した残る関数は、どれも、読み取りがノードの文字列に見つけたものである

変数:
* `n` — ノード
* `scopes` — それぞれのスクリプトの後に見えるもの
* `f` — 関数の名前。例: `p.d.f` -/
theorem checkScopes_functions {n : RawNode} {tables : List Schema.Table} {own : Option GoogleSql.Tree.ScopeTable} {scopes : List GoogleSql.Tree.Scope}
    (h : checkScopes n tables own scopes = .ok ()) {s : GoogleSql.Tree.Scope} (hs : s ∈ scopes) {f : String} (hf : f ∈ s.functions)
    (hl : (GoogleSql.Tree.lastingParts? f).isSome) : ∃ x ∈ n.runs.sqls, f ∈ Adapter.definedFunctions x.2 := by
  unfold checkScopes at h
  split at h
  · cases h
  · rename_i h1
    have h2 := List.find?_eq_none.1 (List.findSome?_eq_none_iff.1 h1 s hs) f hf
    simp only [hl, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, List.contains_eq_mem, decide_eq_true_eq, List.mem_flatMap,
      List.mem_eraseDups, List.mem_map] at h2
    obtain ⟨_, ⟨x, hx, rfl⟩, h3⟩ := h2
    exact ⟨x, hx, h3⟩

/-- 意味: 作成の文の並び `c` のうち、テーブルを作るものの列の型が、作成の後に見えるもの `own` の列の型と同じであること。更新の文は、`own` の列の
テーブルを読む。 -/
def madeAs (n : String) (own : GoogleSql.Tree.ScopeTable) (c : List GoogleSql.Tree.Node) : Bool :=
  c.all fun y => y.name != GoogleSql.Core.after n || y.stmt.types == own.cols.filterMap (·.2.sql?)

/-- **The update of a table that exists**: the update and the full refresh are read when the creation is, because the statements
that the tools write name its columns. -/
def updateStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (x : Mentioned)
    (start : Start) (creation : List String) (inc : Adapter.RawIncremental) : M Looked := do
  let n := x.node
  let tables := (desk "").tables
  match ← (createScript n start creation).read desk sha with
  | .inl rs => .ok (.wait rs)
  | .inr (c, s, ex) =>
    match s.table? n.name with
    | none => stopFailed ("node " ++ n.name ++ ": its creation leaves no table")
    | some own =>
      if !madeAs n.name own c then stopFailed ("node " ++ n.name ++ ": its creation does not make the columns that are known of it")
      let columns := own.cols.map (·.1)
      let update := updateScript n start own (← jobsOf n columns .incremental)
      let refresh ← refreshScripts n start own creation columns inc
      let read ← (update :: refresh).mapM (·.read desk sha)
      checkScopes n tables (some own) (s :: read.filterMap fun
        | .inr (_, s, _) => some s
        | .inl _ => none)
      if !(waiting read).isEmpty then .ok (.wait (waiting read))
      else
        let seen := D.add n.name columns (own.cols.filterMap (·.2.sql?))
        match read with
        | [.inr (u, s1, ex1)] => scripted sha moved tables x (.update c u none) [(D, c), (seen, u)] (own.limitNotes ++ s.notes ++ s1.notes) (ex ++ ex1) none [] [s, s1]
        | [.inr (u, s1, ex1), .inr (r, s2, ex2)] =>
          scripted sha moved tables x (.update c u (some r)) [(D, c), (seen, u), (D, r)] (own.limitNotes ++ s.notes ++ s1.notes ++ s2.notes) (ex ++ ex1 ++ ex2.filter fun e => !ex.any (·.id == e.id))
            none [] [s, s1, s2]
        | _ => stopFailed ("node " ++ n.name ++ ": a script was not read")

/-- 意味: Flowtract が決めた、途中のテーブルの名前を、ノードの SQL もプロジェクトも使っていず、プロジェクトのワイルドカードテーブルにも合わないことと、
読むテーブルの列 `columns` に、Flowtract が加える変数と同じ名前（大文字と小文字は区別しない）が無いことの確認。同じ名前なら、変数の位置で列が読まれる。 -/
def namesFree (names columns : List String) (n : RawNode) : M Unit :=
  match n.taken? with
  | some t => stopUnsupported n.name "SQL" ("the text contains " ++ t ++ ", a name that the statements of the tool use")
  | none =>
    match n.helpers.find? fun x => names.any fun s => s == x || Schema.Table.covers { table := s, columns := [] } x with
    | some h => stopUnsupported n.name "update" ("the project has a table " ++ h ++ ", or a wildcard table whose name matches it, and this is the intermediate table of the tool")
    | none =>
      match columns.find? fun c => Adapter.addedVariables.any fun v => v == c.toLower with
      | some c => stopUnsupported n.name "SQL" ("a table the node reads has a column " ++ c ++ ", a name that Flowtract uses for a variable")
      | none => .ok ()

/-- 題名: 途中のテーブルの名前とプロジェクトのテーブルの名前は重ならず、読むテーブルの列は Flowtract が加える変数の名前を持たない -/
theorem namesFree_ok {names columns : List String} {n : RawNode} (h : namesFree names columns n = .ok ()) :
    (∀ x ∈ n.helpers, ∀ s ∈ names, s ≠ x ∧ Schema.Table.covers { table := s, columns := [] } x = false) ∧
      ∀ c ∈ columns, c.toLower ∉ Adapter.addedVariables := by
  unfold namesFree at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hf
      split at h
      · cases h
      · rename_i hv
        refine ⟨fun x hx s hs => ?_, fun c hc hm => ?_⟩
        · have := List.find?_eq_none.1 hf x hx
          simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, not_exists, not_and, not_or, Bool.not_eq_true] at this
          exact this s hs
        · exact List.find?_eq_none.1 hv c hc (List.any_eq_true.2 ⟨_, hm, beq_self_eq_true _⟩)

theorem namesFree_taken {names columns : List String} {n : RawNode} (h : namesFree names columns n = .ok ()) : n.taken? = none := by
  unfold namesFree at h
  split at h
  · cases h
  · assumption

/-- 意味: スクリプトが書くテーブルを確かめるときに見る、ノードのまわりのもの。

* `nodes` — プロジェクトのノードの名前
* `helpers` — ツールが使う、途中のテーブルの名前
* `sources` — 宣言されたソースの名前
* `closure` — 依存閉包のノードの名前と、宣言された依存先。依存の順
* `operations` — 依存閉包のノードのうち、操作の名前
* `target` — 検証の対象の名前
* `declared` — 宣言されたテーブル（`StepInput.declared`） -/
structure Around where
  nodes : List String
  helpers : List String
  sources : List String
  closure : List (String × List String) := []
  operations : List String := []
  target : Option String := none
  declared : List Schema.Table := []

/-- 意味: 宣言されたテーブルのうち、行が期限で消えるもの。 -/
def Around.ages (a : Around) : List Schema.Table := agesOf a.declared

/-- 意味: プロジェクトのテーブルの名前。 -/
def Around.names (a : Around) : List String := a.nodes ++ a.sources

/-- 意味: 検証の対象 1 つを変換するときの、ノードのまわりのもの。 -/
def Fixed.around (f : Fixed) : Around where
  nodes := f.static.content.nodes.map (·.name)
  helpers := f.static.content.nodes.flatMap (·.helpers)
  sources := f.static.content.sources
  closure := f.static.sqls.map fun x => (x.1.name, x.1.declaredDeps)
  operations := (f.static.sqls.filter fun x => x.1.kind == .operation).map (·.1.name)
  target := some f.static.tr.name
  declared := f.declared

/-! ## An operation -/

/-- 意味: 操作が作ると宣言しているテーブルの名前。宣言（`hasOutput`）が無ければ「なし」。 -/
def ownName? (n : RawNode) : Option String := if n.relation = "" then none else some n.name

/-- 意味: 操作の後に残りうるテーブルと、その最後の版の名前。`ws` は、自分の名前のほかに書くテーブル。その最後の版には、更新するテーブルの更新後と
同じ形の名前（`after`）を付ける。もとの名前は、宣言されたソースの内容を指す名前でありうるからである。 -/
def operationOuts (n : RawNode) (ws : List String) : List (String × String) :=
  ((ownName? n).toList.map fun o => (o, o)) ++ ws.map fun w => (w, GoogleSql.Core.after w)

/-- 意味: 操作 `n` が、自分の名前のほかにテーブル `w` を書くことを断る理由。`ws` は、書くテーブルのすべて、`moved` は、それまでのノードが
書いたテーブルを含む名前の一覧。テーブルの名前の大文字と小文字は、データセットの設定によって区別されないことがあるので、それだけが違う名前は同じものかも
しれないとする。 -/
def writeFault? (a : Around) (moved : List String) (n : RawNode) (ws : List String) (w : String) : Option String :=
  let like (x : String) : Bool := fold x == fold w
  if w = n.name then
    some ("it writes the table " ++ w ++ " of its own name and does not declare it; set hasOutput: true, so that the nodes that depend on it can read this table")
  else if (w.splitOn ".").length ≠ 3 then
    some ("it writes " ++ w ++ ", which is not written as project.dataset.table; which table this is depends on settings the artifact does not have")
  else if (a.nodes ++ a.helpers).any like || like n.name then
    some ("it writes " ++ w ++ ", the table of another node of the project, or one whose name differs in letter case only; the model has one writer for every table")
  else if ws.any fun x => x != w && like x then
    some ("it writes " ++ w ++ " and another table whose name differs in letter case only")
  else if a.sources.any fun x => x != w && like x then
    some ("it writes " ++ w ++ ", and a declaration has a name that differs in letter case only")
  else if moved.any like then
    some ("it writes " ++ w ++ ", which another operation of the closure writes too; the model has one writer for every table")
  else match a.closure.find? fun x => x.2.any fun d => d != w && Schema.Table.covers { table := d, columns := [] } w with
    | some x => some ("it writes " ++ w ++ ", whose name matches a wildcard table that " ++ x.1 ++ " depends on")
    | none =>
      match a.closure.find? fun x => x.2.contains w && !(waiters n.name a.closure).contains x.1 with
      | some x => some ("it writes " ++ w ++ ", which " ++ x.1 ++ " depends on without waiting for the operation; declare the operation as a dependency of " ++ x.1)
      | none => none

/-- 意味: 操作の後に残るテーブル `outs` が、宣言と合わないことの理由。`ws` は、自分の名前のほかに書くテーブル。

文の終わりに残らないテーブル（作業用に作って消すもの、消すだけのもの）は、`outs` にも、後のノードが見る一覧（`Progress.moved`）にも入らない。どちらが先に
終わるか決まっていない別の操作が同じ名前を使うと、片方がもう片方の行を読みうるが、モデルにその実行は無い。ここでは、別の操作が何を書くかはまだ
分からないので、そのような操作が閉包にあれば、名前によらず断る。 -/
def leftFault? (a : Around) (n : RawNode) (ws : List String) (outs : List (String × String)) : Option String :=
  if (outs.lookup n.name).any fun v => ownName? n != some v then some ("it leaves a table of its own name and does not declare it; set hasOutput: true")
  else if a.target = some n.name ∧ outs.lookup n.name = none then
    some ("its statements leave no table " ++ n.name ++ ", so that there are no rows a requirement could be about; name a table or a view as the target, or write CREATE OR REPLACE TABLE of this name")
  else match a.closure.find? fun x => x.2.any fun d => ws.contains d && !outs.any (·.1 == d) with
    | some x => some ("after its statements a table that " ++ x.1 ++ " depends on is not there, or it is not known what it holds")
    | none =>
      match ws.find? fun w => !outs.any (·.1 == w) with
      | none => none
      | some w =>
        match a.operations.find? fun m => m != n.name && !(waiters n.name a.closure).contains m && !(waiters m a.closure).contains n.name with
        | some m => some ("the table " ++ w ++ ", which it creates or drops, is not there after its statements, and the operation " ++ m ++
            " may run at the same time: whether both use this table is not known here; create it with CREATE TEMP TABLE, or declare one of the two operations as a dependency of the other")
        | none => none

/-- An operation that declares its output and leaves no table of this name (it makes an index, for example) is no fault: later nodes find no table there,
and one that reads its name as a table is refused by the analysis. -/
theorem leftFault_none {a : Around} {n : RawNode} {ws : List String} {outs : List (String × String)} (h : leftFault? a n ws outs = none) :
    ∀ v, outs.lookup n.name = some v → ownName? n = some v := by
  unfold leftFault? at h
  split at h
  · cases h
  · rename_i h1
    intro v hv
    simpa [hv] using h1

/-- 意味: 断る理由の題のうち、外部テーブルの列を、文もプロジェクトも書いていないこと。情報の不足であり、対応していない構文ではない。 -/
def undeclaredFiles : String := "columns of an external table"

/-- **The columns of an external table.** The statement lists them, or the project declares them under the name of the files, as it declares the columns of any
external input; where both speak, they have to agree. NOT NULL, a length or a precision in such a declaration gives no premise.

意味: 文が列 `written` を書いた外部テーブル `n` の列。文が列を書かないときは、プロジェクトが、ファイルの名前（`filesName`）で宣言した列。どちらも無いか、値の意味を持たない
型の列か、行の期限が宣言にあれば断る。両方があって、名前・型・順序が違えば、入力の誤りとする。`parts` は、`written` の終わりに並ぶ、WITH PARTITION COLUMNS の列の数。それがあれば、
BigQuery がそれらを置く位置は公式の文書に無いので、宣言を求め、順序は宣言のものとする。 -/
def filesColumns (declared : List Schema.Table) (n : String) (written : List GoogleSql.Tree.Col) (parts : Nat) : M (List GoogleSql.Tree.Col) :=
  if let some c := written.find? (Schema.reservedName ·.name) then
    stopUnsupported n "operation" ("CREATE EXTERNAL TABLE with the column " ++ c.name ++ ", whose name begins like one BigQuery reserves")
  else match declared.find? (·.table == filesName n) with
  | none =>
    if written.isEmpty then stopUnsupported n undeclaredFiles ("CREATE EXTERNAL TABLE writes no list of columns; BigQuery takes them from the files, which are not known here. Write the list after the name, or declare a schema for " ++
      filesName n ++ " in the Lean project, with the columns of the external table in their order")
    else if parts ≠ 0 then stopUnsupported n undeclaredFiles ("the documentation does not say where BigQuery places the columns of WITH PARTITION COLUMNS among the others. Declare a schema for " ++ filesName n ++
      " in the Lean project, with all columns in the order in which SELECT * gives them")
    else .ok written
  | some t =>
    let cols := (modelColumns t).zipIdx.map fun c => (⟨c.2 + 1, n, c.1.1.name, GoogleSql.Tree.plainTy c.1.2⟩ : GoogleSql.Tree.Col)
    if t.columns.any (·.pseudo) || cols.length ≠ t.columns.length then
      stopUnsupported n "operation" ("the schema declared for " ++ t.table ++ " has a pseudo column, or a column of a type whose values the model does not have")
    else if t.expires.loses then
      stopUnsupported n "operation" ("the schema declared for " ++ t.table ++ " has an expiration (expires), and the rows of files are not partitions of BigQuery. Which rows the files hold is open in the goals: leave expires out")
    else if written.isEmpty then .ok cols
    else if parts ≠ 0 ∧ (written.map fun c => (c.name, c.type.sql?)).isPerm (cols.map fun c => (c.name, c.type.sql?)) = true then .ok cols
    else if written.map (fun c => (c.name, c.type.sql?)) = cols.map (fun c => (c.name, c.type.sql?)) then .ok written
    else stopInput ("the columns declared for " ++ t.table ++ " are not those that CREATE EXTERNAL TABLE writes for " ++ n ++ ". Declared: " ++
      ", ".intercalate (t.columns.map (·.text)) ++ ". Written: " ++ ", ".intercalate ((filesTable n written).columns.map (·.text)) ++ ". Names, types and order have to agree")

/-- The documentation names the column and says that it holds the path of the file of the row; it is an input as the other columns are, and no premise is added about it.

意味: 外部テーブル `n` の列 `cols` に、`named` なら、疑似列 `_FILE_NAME` を加えたもの。 -/
def withFileName (n : String) (named : Bool) (cols : List GoogleSql.Tree.Col) : List GoogleSql.Tree.Col :=
  if named then cols ++ [⟨(cols.map (·.id)).foldl max 0 + 1, n, fileNameColumn, .simple "STRING"⟩] else cols

/-- **An operation that makes an external table.** The table is a node for the order of the run. Its rows are those of an input of its own (`filesTable`), which every
statement that reads the table reads anew, as a view is read: two statements can find different rows. Nothing else may be left of the statements: a statement
beside it would run before or after the table is made, and a node is a view or a script, not both.

意味: 外部テーブルを作る操作を、読み終える。`s` は、文の後に見えるもの。外部テーブルのほかに、実行する文や、行を持たないものが残れば断る。 -/
def filesStep (sha : ByteArray → String) (a : Around) (tables : List Schema.Table) (x : Mentioned) (cs : List GoogleSql.Tree.Command) (s : GoogleSql.Tree.Scope)
    (ex : List Exchange) : M Looked :=
  let n := x.node
  let refused (t : String) : M Looked := stopUnsupported n.name "operation" ("CREATE EXTERNAL TABLE" ++ t)
  if a.target = some n.name then
    refused ": the rows of an external table are an input, which no statement makes, so that there is nothing to verify; name a table or a view that reads it as the target"
  else match cs, s.present with
  | [], [⟨name, .files written parts named, _⟩] =>
    if name ≠ n.name ∨ ownName? n = none then
      refused (" " ++ name ++ " under a name that the operation does not declare; give the operation the name of the table and set hasOutput: true, so that the nodes that read the table wait for it")
    else do
      checkScopes n tables none [s]
      let cols := withFileName n.name named (← filesColumns a.declared n.name written parts)
      let conv ← convertedAll n.name (treeDecls [filesTable n.name cols] []) [⟨n.name, true, filesQuery n.name cols, none⟩]
      .ok (.done { models := s.modelNames, gone := s.goneModels, altered := s.altered, raw := n, sql := x.sql, tables, source := .single true (filesQuery n.name cols), calls := [], reads := [], versions := []
                   notes := (operationPremise :: s.notes).eraseDups, fading := s.fading, leaves := s.tables, assumed := s.assumed, kinds := s.kinds, replaced := s.replaced
                   made := s.routines.eraseDups, answered := s.answered, unread := s.unread, keys := [s.keys], visits := s.visits, bodies := s.bodies, met := s.met.eraseDups, commands := s.commands }
        (conv.flatMap (·.1)) (exchange sha x.request x.payload :: ex))
  | _, _ => refused " together with other statements that run, or with a model or another external table; put the external table into an operation of its own"

/-- 意味: 操作 `n` の文の並び `cs` が、自分のテーブルの前の内容を持ち越すこと。出力を宣言していて、`cs` のうちそのテーブルを作るか、変えるか、消す
最初の文が、`CREATE TABLE IF NOT EXISTS` であることによる。 -/
def keepsOwn (n : RawNode) (cs : List GoogleSql.Tree.Command) : Bool :=
  (ownName? n).isSome && ((cs.find? fun c => (GoogleSql.Tree.Script.outside [] [c]).contains n.name).bind (·.creates)).any (·.2.1 == .keep)

/-- **An operation that makes a logical view.** Nothing but the query of the view may be left of its statements, as for a view with other SQL beside it (`viewStep`): what a view shows is
computed by every statement that reads it, and what the operation does is done once.

`operationPlaced` is not asked here. It looks at the places after the statements, for tables that a statement makes, changes or drops: there the rows that go have to be taken away by a statement of
their own. Nothing of the kind passes this step: no statement writes a table (`Script.outside`), none sets an expiration (`s.fading`), and what is left is one query. All that an expiration can do to
it is to take rows out of the scans of its query, and `operationCommands` writes that into every scan of a table declared with one. What is asked instead is that the query can be found among the
statements as they were read (`GoogleSql.Tree.loneQuery?`): it is the first statement that makes something, and what is dropped before it is no table that loses rows. `Translate.step_meanwhile`
and `Translate.Origin.shown_permitted` say that this is enough.

意味: ビューを作る操作を、読み終える。`cs` は文の並び、`s` は、文の後に見えるもの。ビューのほかに、実行する文や、行を持たないものが残れば断る。 -/
def shownStep (sha : ByteArray → String) (ages : List Schema.Table) (D : GoogleSql.Tree.Decls) (moved : List String) (tables : List Schema.Table) (x : Mentioned) (start : Start)
    (cs : List GoogleSql.Tree.Command) (s : GoogleSql.Tree.Scope) (ex : List Exchange) : M Looked :=
  let n := x.node
  let refused (t : String) : M Looked := stopUnsupported n.name "operation" ("CREATE VIEW " ++ t)
  if s.present.map (·.name) ≠ [n.name] ∨ ownName? n = none then
    refused ("of " ++ ", ".intercalate s.viewNames ++ " under a name that the operation does not declare, or together with a model or another view; give the operation the name of the view and set hasOutput: true, so that the nodes that read the view wait for it")
  else if !s.fading.isEmpty || keepsOwn n cs || (GoogleSql.Tree.Script.outside [] cs).any (· != n.name) then
    refused "together with an expiration of partitions, which a view does not have, or with statements that write a table; put them into an operation of their own"
  else
    match GoogleSql.Tree.Script.tables [] start.names n.name (operationCommands ages n tables s.fading (cs ++ s.lastChecks (n.lateOn []))) with
    | .error r => stopReasons n.name r
    | .ok (ns, _, _) => match ns with
      | [c] =>
        if (c.name ≠ n.name ∨ c.gate ≠ none) ∨ (filesOf? n.name (.single true c.stmt)).isSome then refused "on some paths only; write it outside of IF and CASE"
        else match GoogleSql.Tree.loneQuery? (expiring tables) start.names.there (cs ++ s.lastChecks (n.lateOn [])) with
        | none => refused "after a statement that does something else than dropping what stood there before; put CREATE VIEW first, or the other statement into an operation of its own"
        | some q => do
          checkScopes n tables none [s]
          let plain ← if loses n tables then
              match (q.rename start.names.now).conv D with
              | .ok (_, p) => .ok (some p)
              | .error r => stopReasons n.name ((q.rename start.names.now).reasons D r)
            else .ok none
          scripted sha moved tables x (.single true c.stmt) [(D, [c])] (operationPremise :: s.notes) ex plain [] [s]
      | _ => refused "together with other statements that run; put the view into an operation of its own"

/-- 意味: 読み終えた操作。`ns` は、文の並びを直したもの、`outs` は、後に残るテーブルと、その最後の版の名前。読む依存先のうちに、
操作が書くテーブルがあれば断る。その行は、操作の前の内容で、モデルが知らないからである。書くテーブルを、過去の時点の内容で読むことは断らない。その版は、
別の入力テーブルで、操作の前の内容とも、書いた内容とも関係づけない。`fading` は、文が分割の期限を設定したテーブル。 -/
def operated (sha : ByteArray → String) (D : GoogleSql.Tree.Decls) (moved : List String) (tables : List Schema.Table) (x : Mentioned)
    (ns : List GoogleSql.Tree.Node) (outs : List (String × String)) (notes : List String) (ex : List Exchange)
    (fading : List String) (scopes : List GoogleSql.Tree.Scope := []) : M Looked := do
  let conv ← convertedAll x.node.name D ns
  let read := conv.flatMap (·.2.tables) ++ ns.flatMap namedIn
  let versions := versionsIn read
  let past := versions.map GoogleSql.Tree.current
  let deps := (tables.map (·.table)).filter fun d => read.contains (now moved d) || past.contains d && !outs.any (·.1 == d)
  match outs.findSome? fun o => (columnFault? ((GoogleSql.Tree.Stage.script ns outs).columnsOf o.2)).map (o.1 ++ ": " ++ ·) with
  | some t => stopUnsupported x.node.name "SQL" t
  | none =>
    match deps.find? fun d => outs.any (·.1 == d) with
    | some d =>
      stopUnsupported x.node.name "operation" ("it reads the table " ++ d ++ " before it writes it; what the table held before the run is not part of the model")
    | none =>
      .ok (.done ⟨x.node, x.sql, tables, .script ns outs, (conv.flatMap (·.2.callees)).eraseDups, deps, versions, (operationPremise :: notes).eraseDups, none, fading,
          scopes.flatMap (·.tables), (scopes.flatMap (·.assumed)).eraseDups, (scopes.flatMap (·.kinds)).eraseDups, scopes.flatMap (·.replaced), (scopes.flatMap (·.routines)).eraseDups, (scopes.flatMap (·.answered)).eraseDups, (scopes.flatMap (·.unread)).eraseDups, scopes.map (·.keys), scopes.flatMap (·.visits), scopes.flatMap (·.bodies), (scopes.flatMap (·.met)).eraseDups, begunIn scopes, none, scopes.flatMap (·.commands), (scopes.flatMap (·.modelNames)).eraseDups, (scopes.flatMap (·.goneModels)).eraseDups, (scopes.flatMap (·.altered)).eraseDups⟩
        ((GoogleSql.Tree.Stage.script ns outs).columnsOf x.node.name) (exchange sha x.request x.payload :: ex))

/-- 意味: 文が分割の期限を設定したテーブル `fading` に自分のテーブルがあれば、その期限を持つものとしたノード。スクリプトを読むときにだけ使う。 -/
def fadingNode (fading : List String) (n : RawNode) : RawNode := { n with expires := fadingExpiry fading n.name n.expires }

/-- **An operation that keeps the content of its own table**: `CREATE TABLE IF NOT EXISTS`, then statements that change the table. A run that finds no
table makes it, a later run finds what the last one left. So the node is one that updates its table: the same statements are read once as if the table were
not there, and once with the table there that this creation leaves. There is no full refresh: the framework sends an operation the same SQL in every run.

意味: 自分のテーブルの前の内容を持ち越す操作を、読み終えるか、要求を出す。同じ文の並び `texts` を、テーブルが無いときと、作成が残すテーブルが在るときの
それぞれについて読む。文が自分のテーブルに分割の期限を設定するなら、前からある行も含めて、どの行も、いつ消えてもよいとする。 -/
def keptStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (tables : List Schema.Table) (x : Mentioned)
    (start : Start) (texts : List String) (fading : List String) : M Looked := do
  let n := fadingNode fading x.node
  match ← (createScript n start texts).read desk sha with
  | .inl rs => .ok (.wait rs)
  | .inr (c, s, ex) =>
    match s.table? n.name with
    | none => stopFailed ("node " ++ n.name ++ ": its creation leaves no table")
    | some own =>
      if madeAs n.name own c then
        match ← (updateScript n start own texts).read desk sha with
        | .inl rs => .ok (.wait rs)
        | .inr (u, s1, ex1) =>
          checkScopes n tables (some own) [s, s1]
          if (s.fading ++ s1.fading).any (!fading.contains ·) then stopFailed ("node " ++ n.name ++ ": its statements set another expiration than was read before")
          else if (s.fading ++ s1.fading).any (· != n.name) then
            stopUnsupported n.name "partition expiration" "a statement sets partition_expiration_days of a temporary table; its rows are gone with the job, so leave the option out"
          else
            scripted sha moved tables x (.update c u none) [(D, c), (D.add n.name (own.cols.map (·.1)) (own.cols.filterMap (·.2.sql?)), u)]
              (operationPremise :: keptNote n.name :: own.limitNotes ++ s.notes ++ s1.notes) (ex ++ ex1) none fading [s, s1]
      else stopFailed ("node " ++ n.name ++ ": its creation does not make the columns that are known of it")

/-- 意味: 文が作るテーブルと同じ名前のモデル。その文は、BigQuery では失敗する。 -/
def modelClash? (cs : List GoogleSql.Tree.Command) (s : GoogleSql.Tree.Scope) : Option String :=
  (s.present.map (·.name)).find? (GoogleSql.Tree.Script.outside [] cs).contains

/-- **An operation**: SQL the author wrote, sent as one job. Every table it creates that is no temporary one is looked at, whether it is declared
or not (`GoogleSql.Tree.Script.outside`): a table of another node, a table that a node of the closure reads without waiting, and a name that cannot be told are
refused. Later nodes read its own table under its name and the other ones under the names that a declaration of the project has for them. An operation that keeps
the content of its own table is read by `keptStep`; it may write no other table. Rows that an expiration takes away, of a table it reads or of one it makes, are
written into the statements (`operationCommands`), after the checks of the keys that other entries declare on the tables it writes. -/
def operationStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (a : Around)
    (tables : List Schema.Table) (x : Mentioned) (start : Start) (texts : List String) : M Looked :=
  let n := x.node
  if a.target = some n.name ∧ ownName? n = none then
    stopUnsupported n.name "operation" "it declares no output (hasOutput), so that there is no table to verify"
  else do
  match ← (desk "create").jobs 0 (.start n.name none start.there) texts with
  | .wait rs => .ok (.wait rs)
  | .read cs s ex =>
    if !(desk "create").follows (.start n.name none start.there) texts then stopUnsupported n.name "script" ((desk "create").branchesText (.start n.name none start.there) texts) else
    if s.outer then filesStep sha a tables x cs s (ex.map fun x => { exchange sha x.1 x.2.1 with writes := x.2.2 }) else
    if !s.viewNames.isEmpty then shownStep sha a.ages D moved tables x start cs s (ex.map fun x => { exchange sha x.1 x.2.1 with writes := x.2.2 }) else
    if let some m := modelClash? cs s then stopUnsupported n.name "operation" ("it makes the model " ++ m ++ " and a table of the same name") else
    let ws := (GoogleSql.Tree.Script.outside [] cs).filter fun w => some w != ownName? n
    match ws.findSome? (writeFault? a moved n ws) with
    | some t => stopUnsupported n.name "operation" t
    | none =>
      if keepsOwn n cs then
        match ws with
        | [] =>
          if cs.all fun c => (!c.writes.contains n.name || c.creates.any (·.2.1 == .keep)) && !c.dropped.contains n.name then
            stopUnsupported n.name "operation" ("it creates its table " ++ n.name ++ " with CREATE TABLE IF NOT EXISTS and has no statement that writes it afterwards, so that a run that finds the table " ++
              "leaves it as it is, whatever is in it; add the statements that write its rows, or write CREATE OR REPLACE TABLE")
          else keptStep sha desk D moved tables x start texts s.fading
        | w :: _ => stopUnsupported n.name "operation" ("it keeps the content of its table " ++ n.name ++ " between the runs (CREATE TABLE IF NOT EXISTS) and writes " ++ w ++
            " too; write this table in an operation of its own, or create it with CREATE TEMP TABLE")
      else match GoogleSql.Tree.Script.tables (ws.map fun w => (w, GoogleSql.Core.after w)) start.names n.name (operationCommands a.ages n tables s.fading (operationAll n start ws s cs)) with
      | .error r => stopReasons n.name r
      | .ok (ns, _, t) =>
        match leftFault? a n ws (t.kept (operationOuts n ws)) with
        | some t => stopUnsupported n.name "operation" t
        | none => do
          if !operationPlaced a.ages n tables s.fading (start.names.has.lookup ·) (operationAll n start ws s cs) then stopUnsupported n.name "partition expiration" (lossText tables [] (operationNames a.ages n s.fading (operationAll n start ws s cs)) (start.names.has.lookup ·) (operationAll n start ws s cs)) else
          checkScopes n (tables ++ copiedAges a.ages s) none [s]
          operated sha D moved tables x ns (t.kept (operationOuts n ws)) s.notes (ex.map fun x => { exchange sha x.1 x.2.1 with writes := x.2.2 }) s.fading [s]

/-- 意味: ほかの SQL も送るビューの、期限で行が消えることを書き加える前の、問い合わせの計画（`Done.plain`）。同じ文を、どのテーブルにも期限が無いものとして
読む。答えが足りなければ、まだ要る要求。 -/
def lastingPlan (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (tables : List Schema.Table) (n : RawNode)
    (start : Start) (texts : List String) : M (List Request ⊕ Rel) := do
  match ← (tableScript { n with expires := .never } start texts).read (fun path => { desk path with tables := tables.map fun t => { t with expires := .never } }) sha with
  | .inl rs => .ok (.inl rs)
  | .inr ([c], _, _) =>
    match c.stmt.conv D with
    | .ok (_, q) => .ok (.inr q)
    | .error r => stopReasons n.name (c.stmt.reasons D r)
  | .inr _ => stopFailed ("node " ++ n.name ++ ": the statements of the view are not one query when no table loses rows")

/-- **A logical or materialized view with other SQL beside its query.** Its jobs are read as those of a table, that is, as if the query were stored under the
name of the view. They are accepted if nothing but the query is left of them: a statement that writes a table, queries, sets a variable or checks something
gives a node of its own (`GoogleSql.Tree.Command.nodes`); GRANT and an ALTER of descriptions (`Scope.passOver`) and DROP VIEW IF EXISTS of a logical view before it is
made give none (from the second run on, the view of the run before stands there, so that DROP TABLE of its name fails, also with IF EXISTS, and `kindFault?` refuses it), and neither does CREATE OR REPLACE FUNCTION of a function that stays. CREATE TEMP FUNCTION gives none either and is refused here, because BigQuery creates no view in a job that has one, used or not (observed 2026-12-26). The query is then the
definition of the view, which is computed when the view is read. Statements that write a table such as a log are not seen here: they are a node of their own (`Adapter.RawNode.apart`). The columns of a contract are written for a table only. -/
def viewStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (tables : List Schema.Table) (x : Mentioned)
    (start : Start) : M Looked := do
  let texts ← jobsOf { x.node with contract := [] } [] .create
  match ← (tableScript x.node start texts).read desk sha with
  | .inl rs => .ok (.wait rs)
  | .inr (ns, s, ex) =>
    if let some f := unlisted? x.node s then stopUnsupported x.node.name "CREATE FUNCTION" (unlistedText f)
    else if (s.functions.any fun f => (GoogleSql.Tree.lastingParts? f).isNone) then
      stopUnsupported x.node.name "statements around a view"
        ("the statements of the view create the temporary function " ++ ", ".intercalate (s.functions.filter fun f => (GoogleSql.Tree.lastingParts? f).isNone) ++ "; BigQuery creates no view in a job that has a temporary function, also where the view does not use it")
    else match ns with
    | [c] => do
      checkScopes x.node tables none [s]
      if rewrites x.node tables c.stmt then
        match ← lastingPlan sha desk D tables x.node start texts with
        | .inl rs => .ok (.wait rs)
        | .inr q => scripted sha moved tables x (queryStage x.node.kind c.stmt) [(D, [c])] s.notes ex (some q) [] [s]
      else scripted sha moved tables x (queryStage x.node.kind c.stmt) [(D, [c])] s.notes ex none [] [s]
    | _ =>
      stopUnsupported x.node.name "statements around a view"
        "what a view shows is computed when it is read, and the SQL sent before and after its query is run when it is created; beside the query of a view only statements that change neither rows nor columns are supported (GRANT, ALTER … SET OPTIONS of descriptions and labels), and statements that write a table project.dataset.table which no node makes, such as a log, if they do not name the view and have no function, call, computed text, transaction or @@variable"

/-- **What a table is that is made by the statements `ns`.** Where nothing but the query that makes the table is left of them, the node is the same as one that
sends this query alone (`tableStage_nodes`), and its goals are written in the same form: a GRANT beside a query changes no goal. A table that can lose rows by
age, itself or through a table it reads, stays a script.

意味: スクリプトの文 `ns` が作り直すテーブルの、モデルに載る形。残る文が、テーブルを作る問い合わせ 1 つだけなら、その問い合わせだけを送るノードと同じ形にする。
期限で行が消えうるときと、ほかの文が残るときは、スクリプトのまま。

例: クエリの後に `GRANT` だけを送るテーブルは `single`。クエリの後に `INSERT` を送るテーブルは `script`。 -/
def tableStage (n : RawNode) (tables : List Schema.Table) (ns : List GoogleSql.Tree.Node) : GoogleSql.Tree.Stage :=
  match ns with
  | [c] => if c.name = n.name ∧ c.isView = false ∧ c.stmt.asRead = false ∧ c.gate = none ∧ loses n tables = false then .single false c.stmt else .script [c] [(n.name, n.name)]
  | _ => .script ns [(n.name, n.name)]

theorem tableStage_cases (n : RawNode) (tables : List Schema.Table) (ns : List GoogleSql.Tree.Node) :
    tableStage n tables ns = .script ns [(n.name, n.name)] ∨ ∃ s, ns = [⟨n.name, false, s, none⟩] ∧ tableStage n tables ns = .single false s := by
  unfold tableStage
  split
  · split
    · rename_i c h
      obtain ⟨name, isView, s, g⟩ := c
      obtain ⟨rfl, rfl, -, rfl, -⟩ := h
      exact .inr ⟨s, rfl, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- The form changes nothing: the statements of every case are the ones that were read. -/
theorem tableStage_nodes (n : RawNode) (tables : List Schema.Table) (ns : List GoogleSql.Tree.Node) (b : GoogleSql.Core.Branch) :
    (tableStage n tables ns).nodes n.name b = ns := by
  rcases tableStage_cases n tables ns with e | ⟨s, rfl, e⟩ <;> rw [e] <;> rfl

/-- 意味: 前後の文が書くほかのテーブルの宣言のどれもが、文から見えるものとして表せること（`writable?`）の確認。 -/
def besideFree (tables : List Schema.Table) (n : RawNode) : M Unit :=
  match tables.find? fun t => n.beside.contains t.table && (writable? t).isNone with
  | some t => stopUnsupported n.name "SQL" ("a statement around the query writes " ++ t.table ++
      ", whose declaration has a column of an ARRAY type (also inside a STRUCT), of a type without values in the model, a pseudo column, or a STRUCT with a NOT NULL field; write the table with CREATE OR REPLACE TABLE in the same statement, or move the statement to an operation that no verified table depends on (it is then outside the verification)")
  | none => .ok ()

/-- A node that sends more than one query, or that updates its table. The analyzer is given all its declared dependencies. -/
def scriptStep (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (cs : List ContractDecl) (a : Around) (D : GoogleSql.Tree.Decls)
    (moved : List String) (tables : List Schema.Table) (x : Mentioned) : M Looked := do
  let n := x.node
  let desk (path : String) : Desk := ⟨ds, responses, tables, cs, D.env, n.name, path, jobPlaces n path, n.creations, authored n, n.ordering⟩
  namesFree a.names (tables.flatMap fun t => t.columns.map (·.name)) n
  besideFree tables n
  let start := startOf n moved tables
  let creation ← jobsOf n [] .create
  match n.incremental with
  | some inc => updateStep sha desk D moved x start creation inc
  | none =>
    if n.kind == .operation then operationStep sha desk D moved a tables x start creation
    else if n.kind.computed then viewStep sha desk D moved tables x start
    else
      match ← (tableScript n start creation).read desk sha with
      | .inl rs => .ok (.wait rs)
      | .inr (ns, s, ex) =>
        checkScopes n tables none [s]
        scripted sha moved tables x (tableStage n tables ns) [(D, ns)] s.notes ex none [] [s]

/-- 意味: `entry` が、ある要素の作る手続きを呼ぶもの（`Adapter.callerOf`）の名前なら、手続きを作る要素の名前。`keyed` は、`RawNode.keyedBy`。 -/
def makerOf? {α : Type} (keyed : List (String × α)) (entry : String) : Option String := (keyed.find? fun x => Adapter.callerOf x.1 == entry).map (·.1)

/-- 意味: ノードの文を 1 つずつ読む理由が、ほかの要素の宣言するキー（`RawNode.late`）だけのとき、断る文に添える、その要素の名前。ほかでは空。 -/
def lateText (n : RawNode) : String :=
  if n.late.isEmpty || n.incremental.isSome || !n.runs.onlyMain || !n.contract.isEmpty then "" else
    " (the statements of " ++ n.name ++ " are read one by one, which has narrower limits, only because a key is declared on its table by " ++
      ", ".intercalate (n.keyedBy.filterMap fun x => if n.late.contains x.2 && x.1 != n.sentFor.getD n.name then some (match makerOf? n.keyedBy x.1 with | some m => "a procedure that " ++ m ++ " makes, and that any entry may call" | none => x.1) else none).eraseDups ++ ")"

/-- 意味: 文を 1 つずつ読んだ結果 `m`。範囲の外として断るなら、理由に、そう読むことになった要素の名前（`lateText`）を添える。 -/
def namingLate {α : Type} (n : RawNode) (m : M α) : M α := m.mapError fun e =>
  match e with
  | .stopped (.unsupported (.artifact ds)) text => .stopped (.unsupported (.artifact (ds.map fun d => (d.1, d.2.1, d.2.2 ++ lateText n)))) (text ++ lateText n)
  | e => e

/-- 題名: 断る理由に要素の名前を添えても、読み終えた結果は変わらない -/
theorem namingLate_ok {α : Type} {n : RawNode} {m : M α} {a : α} : namingLate n m = .ok a ↔ m = .ok a := by
  cases m <;> simp [namingLate, Except.mapError]

/-- Steps 7 and 8 for one node: skipped while a node it depends on is not done, whether the SQL mentions it or not, because an operation may write what the
node reads under another name; asked for when an answer is missing; otherwise read. -/
def nodeStep (sha : ByteArray → String) (ds : Descriptors) (responses : List Response) (f : Fixed) (g : Dependency.Graph)
    (p : Progress) (x : Mentioned) : M Progress :=
  let declared := x.node.declaredDeps.filter (¬ f.external.contains ·)
  let deps := if queryOnly x.node then declared.filter (x.reads.filterMap g.resolve).contains else declared
  if !declared.all fun d => p.tables.any (·.table = d) then .ok p
  else
    let tables := deps.filterMap (foundTable p.tables)
    (if queryOnly x.node then queryStep sha ds responses f p.decls p.moved tables x
      else namingLate x.node (scriptStep sha ds responses f.contracts f.around p.decls p.moved tables x)).map p.next

/-! ## The result -/

/-- 意味: 閉包が呼ぶ契約。 -/
def usedContracts (cs : List ContractDecl) (done : List Done) : List ContractDecl := cs.filter fun c => done.any (·.calls.contains c.callee)

/-- 意味: 終わったノードの、名前と処理の並び。 -/
def treesOf (done : List Done) : GoogleSql.Tree.Stages := done.map fun d => (d.raw.name, d.source)

/-- 意味: ノードの文が、テーブル `t` を名前で挙げること（`usesTable`）。 -/
def Done.uses (d : Done) (t : String) : Bool := usesTable d.reads d.versions (d.raw.name :: (d.source.others d.raw.name).map (·.1)) t

/-- 意味: 外部テーブルを作るノードの、そのファイルの行を表す入力テーブル。 -/
def Done.outer (d : Done) : List Schema.Table := ((filesOf? d.raw.name d.source).map (filesTable d.raw.name)).toList

/-- **The external input tables a premise is stated about.** A dependency may be declared only to order the execution; the pipeline then says
nothing about its table, and a premise about it would be one about a table no SQL reads. A declared table that an operation of the closure leaves is none
either: the nodes after the operation read what it leaves (`GoogleSql.Core.after`), and the operation itself does not read what was there before (`operated`),
so that nothing of the model depends on the rows before the run. An operation that keeps such rows (CREATE TABLE IF NOT EXISTS, DML on a table it did not
make) is refused where the table is not its own.

A version of a table at an earlier point in time (`Tree.Past`) is an input of its own. It stays one where an operation of the closure writes the table: nothing relates
the rows of the version to those the operation finds or leaves.

意味: 閉包の文が名前で挙げる、外部の入力テーブルと、その過去の版。過去の版だけを読む文があれば、列を比べるもとのテーブルも入る。実行の順序のためだけに宣言されたものと、
閉包の操作が残すものは入らない。操作が残すテーブルでも、その過去の版は入る。閉包の操作が作る外部テーブルの、ファイルの行を表すものも入る。 -/
def usedInputs (f : Fixed) (done : List Done) : List Schema.Table :=
  (f.static.sources.filter fun t => done.any (·.uses t.table) && !(treesOf done).leaves.contains t.table) ++ done.flatMap (·.outer)

/-- 意味: 閉包に、分割の期限の宣言があるかどうか。入力の表の宣言、ノードの設定、操作の文、ノードが読む表のどれかにあれば真。操作は、読まない表も
作り、その表の宣言にも期限がありうるので、操作があれば、期限つきの宣言 `ages` が 1 つでもあれば真とする。 -/
def declaresExpiry (ages inputs : List Schema.Table) (done : List Done) : Bool :=
  inputs.any (·.expires.loses) || done.any fun d => d.raw.expires.loses || !d.fading.isEmpty || d.tables.any (·.expires.loses) || (d.raw.kind == .operation && !ages.isEmpty)

/-- 意味: 宣言されたテーブル `t` の列が、文の作る列 `cols` と、名前・型・順序のとおりに同じこと。BigQuery と同じく、列の名前の大文字と小文字は区別しない。
値の意味を持たない型の列と、照合順序のある列は、どの列とも同じでない。REQUIRED、長さ、桁は比べない。宣言のそれらは、文が作るテーブルについては、前提に
使わない。 -/
def declaredAs (t : Schema.Table) (cols : List (String × SqlType)) : Bool :=
  t.columns.map (fun c => (fold c.name, columnType? c)) == cols.map fun c => (fold c.1, some c.2)

example : declaredAs { table := "p.d.t", columns := [{ name := "Id", type := .int64 }] } [("id", .int64)] = true ∧
    declaredAs { table := "p.d.t", columns := [{ name := "id", type := .int64 }] } [("id", .string)] = false ∧
    declaredAs { table := "p.d.t", columns := [{ name := "id", type := .int64 }, { name := "g", type := .geography }] } [("id", .int64)] = false := by decide +kernel

/-- 意味: 操作 `op` が、宣言されたテーブル `t` を、宣言と違う列 `cols` で作ることを述べる文。 -/
def declaredText (op : String) (t : Schema.Table) (cols : List (String × SqlType)) : String :=
  "the operation " ++ op ++ " makes the table " ++ t.table ++ " with other columns than are declared for it. Made: " ++
    ", ".intercalate ((outputTable t.table cols).columns.map (·.text)) ++ ". Declared: " ++ ", ".intercalate (t.columns.map (·.text)) ++
    ". Names, types and order have to agree; correct the declaration in the Lean project, or the SQL"

/-- 意味: 外部テーブルのファイルを表す入力テーブルの名前（`filesName`）が、ほかの入力か、ノードか、ファイルから作るテーブルの名前と同じであることの理由。 -/
def outerFault? (f : Fixed) (done : List Done) : Option String :=
  let ns := (done.flatMap (·.outer)).map (·.table)
  if ns.Nodup ∧ ∀ n ∈ ns, n ∉ f.static.sources.map (·.table) ∧ n ∉ done.map (·.raw.name) ∧ n ∉ f.static.files then
    if ∀ d ∈ done, GoogleSql.Core.fromFiles d.raw.name = false then none
    else some ("a node of the project has a name with @@files, which stands for the files of an external table; rename it")
  else some ("a table of the project or of the declared schemas has a name that is needed for the files of an external table (" ++ ", ".intercalate ns ++ "); rename it")

theorem outerFault_none {f : Fixed} {done : List Done} (h : outerFault? f done = none) : ((done.flatMap (·.outer)).map (·.table)).Nodup ∧
    ∀ n ∈ (done.flatMap (·.outer)).map (·.table), n ∉ f.static.sources.map (·.table) ∧ n ∉ done.map (·.raw.name) ∧ n ∉ f.static.files := by
  unfold outerFault? at h
  dsimp only at h
  split at h
  · assumption
  · cases h

/-- 題名: 読み終えたノードの名前は、外部テーブルのファイルの行を表す名前ではない -/
theorem outerFault_plain {f : Fixed} {done : List Done} (h : outerFault? f done = none) : ∀ d ∈ done, GoogleSql.Core.fromFiles d.raw.name = false := by
  unfold outerFault? at h
  dsimp only at h
  split at h
  · split at h
    · assumption
    · cases h
  · cases h

/-- 意味: 宣言されたテーブルを操作が作るとき、宣言した列が、操作の作る列と違うことの理由。または、`outerFault?` の理由。 -/
def declaredFault? (f : Fixed) (done : List Done) : Option String :=
  ((treesOf done).findSome? fun x => (x.2.others x.1).findSome? fun o =>
    (f.static.sources.find? fun t => t.table == o.1 && !declaredAs t (x.2.columnsOf o.2)).map fun t => declaredText x.1 t (x.2.columnsOf o.2)).or (outerFault? f done)

theorem declaredFault_none {f : Fixed} {done : List Done} (h : declaredFault? f done = none) : ∀ x ∈ treesOf done, ∀ o ∈ x.2.others x.1,
    ∀ t ∈ f.static.sources, t.table = o.1 → declaredAs t (x.2.columnsOf o.2) = true := by
  intro x hx o ho t ht he
  have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).1 x hx) o ho
  have h2 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) t ht
  simpa [he] using h2

/-- 意味: 閉包の全体の変換が使う宣言。入力テーブルは、文が名前で挙げるものだけ、契約は、閉包が呼ぶものだけ。 -/
def finalDecls (f : Fixed) (done : List Done) : GoogleSql.Tree.Decls :=
  { treeDecls (usedInputs f done) f.contracts with contracts := (usedContracts f.contracts done).map (·.contract) }

/-- One converted node with what is known of it. -/
def coreNode (sha : ByteArray → String) (d : Done) (x : GoogleSql.Tree.Converted) : CoreNode :=
  { name := d.raw.name
    definitionDigest := sha d.raw.identityText.toUTF8
    kind := Adapter.kindName d.raw.kind
    stage := x.stage
    columns := x.cols
    dependencies := d.raw.declaredDeps
    reads := d.reads
    versions := d.versions
    calls := d.calls
    source := d.source
    starts := d.begun }

/-- 意味: 読んだ成果物のファイル。渡したオプション、名前、内容の SHA-256。 -/
def artifactsOf (r : Adapter.ReadInput) : List (String × String × String) :=
  r.artifacts.flatMap fun a => a.files.map (fun x => (a.option, x.name, x.sha256)) ++ a.texts.map (fun t => (a.option, t.path, t.sha256))

/-- 意味: ノード `x` のスクリプトが、スクリプトの外のテーブル `t` を、LIKE、COPY、CLONE の元にすること。 -/
def Done.copies (x : Done) (t : String) : Bool := x.assumed.any fun s => s.1 == t && s.2.2.isEmpty

/-- 意味: ノード `x` が、`d` のテーブルの名前 `t` を、`d` の分割の列で絞ってだけ読むか、`d` のテーブルを元にするノードなら、COPY か CLONE の元としてだけ読むこと。 -/
def Done.filters (x d : Done) (t : String) : Bool :=
  if x.copies d.raw.name then x.source.onlyCopies t else x.source.pruned t d.raw.filterOn

/-- 意味: ノード `n` のテーブルの、モデルの中での名前のすべて。 -/
def statesOf (n : String) : List String := [n, GoogleSql.Core.after n, GoogleSql.Core.refreshOf n]

/-- 意味: `viewReads` の 1 段。`d` のテーブルを絞らずに読むビューの一覧 `vs` に、次のノード `x` がビューなら、それを加えたもの。 -/
def addViewReads (d : Done) (vs : List (String × List (List String))) (x : Done) : List (String × List (List String)) := match x.asked? with
  | some s => (x.raw.name, ((statesOf d.raw.name).flatMap (s.openColumns · (d.raw.filterOn.map ([·.toLower]))) ++ vs.flatMap fun v => v.2.flatMap fun ks => s.openColumns v.1 (some ks)).eraseDups) :: vs
  | none => vs

/-- **A view is looked into like a subquery.** BigQuery refused a read through a view without a filter, and accepted one with a filter on the column that the view passes on (2026-12-28, once each); so it did for a materialized view, which it let be created without a filter.

意味: `ds` の論理ビューとマテリアライズドビュー（操作の作るビューも入る）ごとに、`d` のテーブルを絞らずに読むところ（ビューのビューを通すものも）と、その 1 つずつの、分割の列を持つビューの列の名前。読み手が、それらの列のどれかを絞らなければ、その読み取りは絞られない。`ds` は、依存先が先に並ぶ。 -/
def viewReads (d : Done) (ds : List Done) : List (String × List (List String)) := ds.foldl (addViewReads d) []

theorem viewReads_last {d x : Done} {ds : List Done} : viewReads d (ds ++ [x]) = addViewReads d (viewReads d ds) x := by simp [viewReads]

theorem viewReads_keeps {d x : Done} {ds : List Done} {p : String × List (List String)} (h : p ∈ viewReads d ds) : p ∈ viewReads d (ds ++ [x]) := by
  rw [viewReads_last]
  unfold addViewReads
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem viewReads_table {d x : Done} {ds : List Done} {s : GoogleSql.Tree.Stmt} {ks : List String} {m : String} (hs : x.asked? = some s) (hm : m ∈ statesOf d.raw.name) (hk : ks ∈ s.openColumns m (d.raw.filterOn.map ([·.toLower]))) :
    ∃ rs, (x.raw.name, rs) ∈ viewReads d (ds ++ [x]) ∧ ks ∈ rs := by
  rw [viewReads_last, addViewReads, hs]
  exact ⟨_, List.mem_cons_self, List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨m, hm, hk⟩))⟩

theorem viewReads_view {d x : Done} {ds : List Done} {s : GoogleSql.Tree.Stmt} {ks ks' : List String} {v : String × List (List String)} (hv : v ∈ viewReads d ds) (hks : ks ∈ v.2) (hs : x.asked? = some s)
    (hk : ks' ∈ s.openColumns v.1 (some ks)) : ∃ rs, (x.raw.name, rs) ∈ viewReads d (ds ++ [x]) ∧ ks' ∈ rs := by
  rw [viewReads_last, addViewReads, hs]
  exact ⟨_, List.mem_cons_self, List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨v, hv, List.mem_flatMap.2 ⟨ks, hks, hk⟩⟩))⟩

/-- 意味: `ds` の論理ビューとマテリアライズドビューごとに、読み手がその列だけを絞れば、ビューの中の `d` のテーブルの読み取りが、どれも、絞っていると分かる（`Scan.pruned`）列の名前。 -/
def viewPasses (d : Done) (ds : List Done) : List (String × List String) :=
  ds.foldl (fun vs x => match x.asked? with
    | some s => (x.raw.name, (s.output.filter fun o => (statesOf d.raw.name).all (s.scan.pruned · d.raw.filterOn [o.2.id]) &&
        vs.all fun v => s.scan.pruned v.1 none [] || v.2.any fun c => s.scan.pruned v.1 (some c) [o.2.id]).map (·.1.toLower)) :: vs
    | none => vs) []

/-- 意味: ノード `x` のどの文も、ビュー `v` を、`passes` が挙げるその列のどれかで絞って読むこと。 -/
def Done.narrows (passes : List (String × List String)) (x : Done) (v : String) : Bool :=
  (passes.lookup v).any fun cs => x.visits.all fun a => a.1 != v || cs.any fun c => a.2.sure [] v (some c)

/-- 意味: `d` のテーブルが要求する絞り込みをしていないノードの一覧 `out` に、次のノード `x` を加えたもの。`x` が、`d` のテーブルを分割の列で絞ってだけ読むか、元にする
文のほかでは読まず、`out` のノードを、読まないか、絞ってだけ読むビューとして読めば（`Done.narrows`）、変えない。`d` のテーブルを元にするノードでは、絞った読み取りも、ほかの読み取りに数える。
`d` のテーブルの過去の版を読むノードは、いつも加える。 -/
def addUnfiltered (d : Done) (passes : List (String × List String)) (out : List String) (x : Done) : List String :=
  if x.raw.name = d.raw.name ∨
      ((statesOf d.raw.name).all (x.filters d) ∧
        (out.all fun v => x.source.pruned v none || x.narrows passes v) ∧ x.tables.all fun t => GoogleSql.Tree.current t.table = t.table ∨ GoogleSql.Tree.current t.table ≠ d.raw.name) then out
  else out ++ [x.raw.name]

/-- 意味: ノード `d` のテーブルが要求する絞り込みを、していると分からないノードの名前。`ds` は、依存先が先に並ぶ、変換したすべてのノード。
絞らずに読むビューも、ここに入る。そのビューを読むノードは、ビューの渡す分割の列を絞っていると分かれば、入らない。 -/
def unfiltered (d : Done) (ds : List Done) : List String := ds.foldl (addUnfiltered d (viewPasses d ds)) []

/-- 意味: `d` のテーブルの、分割の列を名指す句。分割の列が分からなければ空。 -/
def columnText (d : Done) : String := match d.raw.filterOn with
  | some c => " (partitioning column " ++ c ++ ")"
  | none => ""

/-- 意味: `done` のビュー（論理ビューとマテリアライズドビュー）の名前と、その列のうち、テーブルの列から計算したものの名前。ビューが読むビューも、その問い合わせの中を見る。行がテーブルの行から作られると分からなければ、列は「なし」。
`done` は、依存先が先に並ぶ。 -/
def viewColumns (done : List Done) : List (String × Option (List String)) :=
  done.foldl (fun vs x => match x.source with
    | .single true s | .cached s => (x.raw.name, s.tableOutput vs) :: vs
    | _ => vs) []

/-- 意味: ノード `x` が、論理ビューであること。 -/
def Done.isView (x : Done) : Bool := match x.source with
  | .single v _ => v
  | _ => false

/-- 意味: ノード `x` が、読み手に絞り込みを任せられるもの、つまり論理ビューかマテリアライズドビューであること。 -/
def Done.passesOn (x : Done) : Bool := x.isView || x.source.isCached

/-- 意味: `d` のテーブルを絞らずに読む、論理ビューとマテリアライズドビューの名前。`ds` は、変換したすべてのノード。 -/
def openViews (ds : List Done) (d : Done) : List String := (ds.filter fun v => v.passesOn && (unfiltered d ds).contains v.raw.name).map (·.raw.name)

/-- 意味: 文 `a`（文に書かれたテーブルの名前と、文）が、`d` のテーブルかその過去の版を、またはそれを絞らずに読むビューを、絞っていると分からない（`GoogleSql.Tree.Command.sure`）形で読むか変えること。 -/
def leftOpen (ds : List Done) (d : Done) (a : String × GoogleSql.Tree.Command) : Bool :=
  GoogleSql.Tree.current a.1 == d.raw.name && !(a.1 == d.raw.name && a.2.sure (viewColumns ds) a.1 d.raw.filterOn) ||
    (openViews ds d).contains a.1 && !((viewPasses d ds).lookup a.1).any fun cs => cs.any fun c => a.2.sure [] a.1 (some c)

/-- 意味: 文の一覧 `visits` のうち、`on` のテーブルを読むか変えるものに、その何番目の文かと、全部の数を付けたもの。1 つの文が、そのようなテーブルを 2 つ挙げても、1 つと数える。 -/
def countedOn (on : String → Bool) (visits : List (String × GoogleSql.Tree.Command)) : List (String × String × GoogleSql.Tree.Command) :=
  let mine := visits.filter (on ·.1)
  let first (a : String × GoogleSql.Tree.Command) : Bool := a.2.mentions.eraseDups.find? on == some a.1
  mine.zipIdx.map fun a => ("statement " ++ toString ((mine.take (a.2 + 1)).countP first) ++ " of " ++ toString (mine.countP first), a.1)

/-- 意味: ビュー `v` を、その種類とともに名指す句。 -/
def throughText (ds : List Done) (v : String) : String :=
  ", through the " ++ (if ds.any fun x => x.raw.name == v && x.source.isCached then "materialized view " else "view ") ++ v

/-- 意味: `d` のテーブルを、直接に、または絞らずに読むビューを通して読むか変える、ノード `x` の文のうち、絞っていると分からないもの（`leftOpen`）を名指す文の一覧。何番目の文かは、そのような文の中で数える。 -/
def Done.unsettled (ds : List Done) (x d : Done) : List String :=
  ((countedOn (fun n => GoogleSql.Tree.current n == d.raw.name || (openViews ds d).contains n) x.visits).filter fun a => leftOpen ds d a.2).map fun a =>
    a.1 ++ " that read or change it, " ++ a.2.2.kindText ++
      (if (openViews ds d).contains a.2.1 then throughText ds a.2.1 else if a.2.1 == d.raw.name then "" else ", an earlier state of it")

/-- The general sentence of the setting does not say where to look, so the subject of the premise does.

意味: 絞っていると分からない文を、ノード `xs` ごとに名指す句。`ds` は、変換したすべてのノード。無ければ空。 -/
def unsettledText (ds : List Done) (d : Done) (xs : List Done) : String :=
  if xs.isEmpty then "" else " (Flowtract does not know whether the filter is enough in: " ++ "; ".intercalate (xs.map fun x => x.raw.name ++ ": " ++ match x.unsettled ds d with
    | [] => "no single statement was found without a filter, but it is not known that what the statements do together has one"
    | ts => ", ".intercalate ts) ++ ")"

/-- **A demanded partition filter is a premise only where the statements do not show it.** A statement without any filter that Flowtract recognises is refused before (`openFault?`).

意味: 読み取りの警告 `w` を、文から分かることに合わせたもの。検証するノードが、要求された絞り込みをしていると分かれば、そのノードについての
警告は無くなり、要求するテーブルについての警告は、検証しない問い合わせについてだけのものになる。残る警告には、分割の列の名前と、絞っていると分からない文を添える。 -/
def filterSettled (ds : List Done) (w : Adapter.Warning) : Option Adapter.Warning :=
  match ds.find? fun d => d.raw.filterOn.isSome && (w == Adapter.filterReader w.node d.raw.name || w.node == d.raw.name && w.code == "setting_premise" && w.confirm == Adapter.filterPremise) with
  | none => some w
  | some d =>
    let named (w : Adapter.Warning) (xs : List Done) := { w with subject := w.subject ++ columnText d ++ unsettledText ds d xs }
    if w.confirm = Adapter.filterPremise then
      let xs := ds.filter fun x => (unfiltered d ds).contains x.raw.name || x.raw.name == d.raw.name && !(x.unsettled ds d).isEmpty
      some (named (if xs.isEmpty then { w with confirm := Adapter.filterOutside } else w) xs)
    else if (ds.map (·.raw.name)).contains w.node && !(unfiltered d ds).contains w.node then none else some (named w (ds.filter (·.raw.name == w.node)))

/-- 題名: 絞り込みについての警告が無くなるのは、そのノードの文が、分割の列で絞っているときだけである

変数:
* `ds` — 変換したすべてのノード
* `w` — 読み取りの警告。例: 対象が `p.mart.daily: reads p.mart.events` の警告
* `d` — 絞り込みを要求するテーブルのノード。例: `p.mart.events` -/
theorem filterSettled_none {ds : List Done} {w : Adapter.Warning} (h : filterSettled ds w = none) :
    ∃ d ∈ ds, d.raw.filterOn.isSome = true ∧ w = Adapter.filterReader w.node d.raw.name ∧ ∃ x ∈ ds, x.raw.name = w.node ∧ w.node ∉ unfiltered d ds := by
  unfold filterSettled at h
  split at h
  · cases h
  · rename_i d hd
    have hp := List.find?_some hd
    split at h
    · cases h
    · rename_i hw
      split at h
      · rename_i hx
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
        simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map] at hx
        obtain ⟨⟨x, hm, e⟩, hn⟩ := hx
        exact ⟨d, List.mem_of_find?_eq_some hd, hp.1, hp.2.resolve_right fun q => hw q.2, x, hm, e, hn⟩
      · cases h

/-- 題名: 絞っていないと挙がらないノードは、絞り込みを要求するテーブルを、分割の列で絞ってだけ読むか、COPY か CLONE の元としてだけ読む

変数:
* `d` — 絞り込みを要求するテーブルのノード。例: `p.mart.events`
* `ds` — 変換したすべてのノード
* `x` — その 1 つ。例: `p.mart.daily` -/
theorem pruned_of_filtered {d : Done} {ds : List Done} {x : Done} (hx : x ∈ ds) (hn : x.raw.name ≠ d.raw.name) (h : x.raw.name ∉ unfiltered d ds) :
    x.source.pruned d.raw.name d.raw.filterOn = true ∨ x.source.onlyCopies d.raw.name = true := by
  have mono : ∀ (l : List Done) (out : List String), x.raw.name ∈ out → x.raw.name ∈ l.foldl (addUnfiltered d (viewPasses d ds)) out := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons y l ih => exact fun out h => ih _ (by unfold addUnfiltered; split; exact h; exact List.mem_append_left _ h)
  have key : ∀ (l : List Done) (out : List String), x ∈ l → x.raw.name ∉ l.foldl (addUnfiltered d (viewPasses d ds)) out →
      x.source.pruned d.raw.name d.raw.filterOn = true ∨ x.source.onlyCopies d.raw.name = true := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons y l ih =>
      intro out hm ho
      rcases List.mem_cons.1 hm with rfl | hm
      · rw [List.foldl_cons, addUnfiltered] at ho
        split at ho
        · rename_i c
          have k := List.all_eq_true.1 (c.resolve_left hn).1 _ List.mem_cons_self
          unfold Done.filters at k
          split at k
          · exact .inr k
          · exact .inl k
        · exact absurd (mono l _ (List.mem_append_right _ List.mem_cons_self)) ho
      · exact ih _ hm ho
  exact key ds [] hx h

/-- 意味: 文の出力の列のどれかの型が、文字列を持つこと。 -/
def hasTextColumn (s : GoogleSql.Tree.Stmt) : Bool := s.output.any fun c => c.2.type.sql?.any (·.hasText)

/-- 意味: ノードの処理のどれかの文の結果に、文字列を持つ列があること。途中のテーブル、後で消すテーブル、テンポラリテーブル、変数を作る文も数える。 -/
def _root_.Flowtract.GoogleSql.Tree.Stage.storesText : GoogleSql.Tree.Stage → Bool
  | .single _ s | .cached s => hasTextColumn s
  | .script s _ => s.any (hasTextColumn ·.stmt)
  | .update c u r => (GoogleSql.Tree.everyCase c u r).any (hasTextColumn ·.stmt)

/-- 意味: どの場合に実行するどの文の結果に文字列の列があっても、`Stage.storesText` は真である。 -/
theorem storesText_nodes {n : String} {b : GoogleSql.Core.Branch} {s : GoogleSql.Tree.Stage} {x : GoogleSql.Tree.Node} (hx : x ∈ s.nodes n b)
    (h : hasTextColumn x.stmt = true) : s.storesText = true := by
  cases s with
  | single v s => simp only [GoogleSql.Tree.Stage.nodes, List.mem_singleton] at hx; subst hx; exact h
  | cached s =>
    simp only [GoogleSql.Tree.Stage.nodes, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact h
  | script s outs => exact List.any_eq_true.2 ⟨x, hx, h⟩
  | update c u r =>
    refine List.any_eq_true.2 ⟨x, ?_, h⟩
    simp only [GoogleSql.Tree.Stage.nodes] at hx
    simp only [List.mem_append]
    have usual : x ∈ (if b.present then u else c) → (x ∈ c ∨ x ∈ u) ∨ x ∈ r.getD [] := fun h => by
      split at h
      · exact .inl (.inr h)
      · exact .inl (.inl h)
    split at hx
    · cases r with
      | none => exact usual hx
      | some r => exact .inr hx
    · exact usual hx
/-! ### What CREATE TABLE LIKE, COPY and CLONE take over

The new table gets limits, default values, an expiration and the demand for a partition filter from its source. A source that the script does not make is read as if it
had none of them (`GoogleSql.Tree.Scope.inherited`, `Done.assumed`). For a table that a node of the pipeline makes, the project says whether that is so. -/

/-- **A premise is left out only for this very table.** BigQuery tells the names of tables apart by letter case, so that a node that makes `p.d.Src` says nothing of `p.d.src`. What refuses
(`Done.handsOn`, `Done.breaksNeed`) folds the case, which is safe there.

意味: ノード `e` が、テーブル `s` を作ること。名前は、大文字と小文字を区別して比べる。前提を挙げなくてよいテーブルを決めるのに使う。 -/
def Done.makes (e : Done) (s : String) : Bool := e.raw.name == s || e.leaves.any (·.name == s)

/-- 意味: ノード `e` が作るテーブル `s` から、LIKE、COPY、CLONE で作るテーブルが引き継ぐもの。無いか、`e` が `s` を作らないなら、「なし」。`own` は、新しいテーブルを作る文が、既定の丸め方を自分で書くこと。
分割とクラスタ化は、`unfitText?` が見る。名前は、大文字と小文字を区別せずに比べる。期限は、依存閉包のテーブルが実行の終わりまで残るという前提（`Adapter.expirationPremise`）に入るので、ここでは見ない。 -/
def Done.handsOn (e : Done) (s : String) (own : Bool) : Option String :=
  let over (why : String) := why ++ ": the new table takes this over. Write the columns of the new table, or CREATE TABLE with a query, instead"
  if fold e.raw.name == fold s && e.shown then some "which is a view: the documentation asks for a table as the source. Write CREATE TABLE with a query on the view instead"
  else if fold e.raw.name == fold s && e.raw.rounds && !own then some (over "which has a default rounding mode")
  else (e.leaves.filter fun t => fold t.name == fold s).findSome? fun t => match t with
  -- every field is named, so that a new one does not compile before it is decided here
  -- the demand for a partition filter: `demandsFilter`
  | ⟨_name, _cols, _limits, _made, defaults, even, _filtered, _expires, _laid, _steady, _drawn⟩ =>
    if even.isSome && !own then some (over "which has a default rounding mode")
    else if !t.limited.isEmpty then some (over ("whose columns have limits: " ++ ", ".intercalate t.limitTexts))
    else if defaults.any fun d => match d with
      | .none => false
      | _ => true then some (over "whose columns have default values")
    else none

/-- 意味: パイプラインが作るテーブル `s` が、パーティションの条件を要求すること。設定か文に書かれているか、高々 `k` 回の LIKE、COPY、CLONE で引き継いだもの。FALSE と書いた文のテーブルは、引き継がない。名前は、大文字と小文字を区別せずに比べる。 -/
def demandsFilter (done : List Done) : Nat → String → Bool
  | 0, _ => false
  | k + 1, s => done.any fun e => fold e.raw.name == fold s && e.raw.filterOn.isSome || e.leaves.any fun t => fold t.name == fold s && t.filtered.getD (t.laid.2.any (demandsFilter done k))

/-- 意味: ノード `d` のスクリプトの後に残るテーブルのうち、テーブル `s` の分割と、パーティションの条件の要求を引き継いだものの名前。 -/
def Done.takers (d : Done) (s : String) : List String := (d.leaves.filter fun t => t.laid.2 == some s && t.filtered.isNone).map (·.name)

/-- 意味: 元のテーブル `s` が、パーティションの条件を要求するのに、それを引き継ぐ `d` のテーブルが、スクリプトの後に残っていないために、変換を断る理由。新しいテーブルごとに調べる。それが残っていれば、要求は前提に挙げる（`takenPremises`）。文が要求を FALSE と書いて外すなら、断らない。無ければ「なし」。 -/
def lostFilter? (done : List Done) (d : Done) (s : GoogleSql.Tree.Taken) : Option String :=
  if s.2.2.isEmpty && demandsFilter done (done.length + 1) s.1 && s.2.1.2.any (!(d.takers s.1).contains ·) then
    some "which demands a partition filter: the new table takes this over, and it does not stay after the script, or has a partitioning of its own. Write the columns of the new table, CREATE TABLE with a query, or OPTIONS(require_partition_filter = FALSE)"
  else none

/-! The partitioning and the clustering can come from a table that took them over itself, made by another node; so the need is followed from table to table. -/

/-- 意味: 分割とクラスタ化 `w` を書いたか、スクリプトの中のテーブルから引き継いだテーブルが、その残りを別のテーブルから引き継ぐとき、必要 `n` が、そのテーブルにも及ぶなら、その必要。分割が分かっているなら、分割についての必要は及ばない。 -/
def passedOn (n : GoogleSql.Tree.Need) (w : List GoogleSql.Tree.Kept × List GoogleSql.Tree.Kept) : Option GoogleSql.Tree.Need :=
  match n with
  | .free _ false => some n
  | .free _ true | .split _ => if w.1.isEmpty then some n else none

/-- 意味: 分割とクラスタ化 `laid` のうち、分かっている部分が、必要 `n` に反すること。引き継いだ部分は、ここでは分からない。 -/
def breaks (laid : GoogleSql.Tree.SplitForm) : GoogleSql.Tree.Need → Bool
  | .free c converts => GoogleSql.Tree.usedIn laid.1 c converts
  | .split timed => laid.1.1.isEmpty && laid.2.isNone || timed && laid.1.1.any (·.isRange)

/-- 意味: 設定が宣言する、分割とクラスタ化の列 `layout` が、必要 `n` に反すること。 -/
def layoutBreaks (layout : List Adapter.LayoutColumn) : GoogleSql.Tree.Need → Bool
  | .free c converts => layout.any fun l => GoogleSql.Tree.sameName l.name c && (!converts || l.splits.isSome)
  | .split timed => !layout.any fun l => if timed then l.splits == some true else l.splits.isSome

/-- The leaves of a node with a script have what the settings declare (`Adapter.RawNode.clauses` stands in the statement that is read). A node whose statements are not read has
no leaves, and there the settings are asked; what a program makes is not known.

意味: ノード `e` が作るテーブル `x.1` が、必要 `x.2` に反すること。スクリプトが残すテーブルか、スクリプトの無いノードでは設定を見る。名前は、大文字と小文字を区別せずに比べる。 -/
def Done.breaksNeed (e : Done) (x : String × GoogleSql.Tree.Need) : Bool :=
  (e.leaves.any fun t => fold t.name == fold x.1 && breaks t.laid x.2) ||
    (fold e.raw.name == fold x.1 && !(e.leaves.any fun t => fold t.name == fold x.1) && (e.raw.external.isSome || layoutBreaks e.raw.layout x.2))

/-- 意味: テーブルとその必要 `x` から、そのテーブルを作るノードが分割とクラスタ化を引き継いだテーブルに及ぶ必要の一覧。 -/
def needsOn (done : List Done) (x : String × GoogleSql.Tree.Need) : List (String × GoogleSql.Tree.Need) :=
  done.flatMap fun e => (e.leaves.filter fun t => fold t.name == fold x.1).filterMap fun t => t.laid.2.bind fun s => (passedOn x.2 t.laid.1).map (s, ·)

/-- 意味: 一覧 `R` に、そこから及ぶ必要を、新しいものが無くなるまで、高々 `k` 回加えたもの。 -/
def allNeeds (done : List Done) : Nat → List (String × GoogleSql.Tree.Need) → List (String × GoogleSql.Tree.Need)
  | 0, R => R
  | k + 1, R => match ((R.flatMap (needsOn done)).filter fun x => !R.contains x).eraseDups with
    | [] => R
    | new => allNeeds done k (R ++ new)

/-- 意味: 元のテーブル `x.1` とその必要 `x.2.2` から及ぶ必要のすべて。1 つのノードは、高々 1 回引き継ぐので、ノードの数だけ加えれば足りる。足りなければ `unfitText?` が断る。 -/
def needsOf (done : List Done) (x : GoogleSql.Tree.Taken) : List (String × GoogleSql.Tree.Need) := allNeeds done done.length (x.2.2.map (x.1, ·))

/-- dbt loads a seed into a table without partitions, whatever its settings say (`Adapter.Dbt.seedConfigFields`).

意味: 必要 `x` が、ファイルから作るテーブル（dbt の seed）`files` のどれかに、分割を求めること。そのようなテーブルは、分割されない。名前は、大文字と小文字を区別せずに比べる。 -/
def filesBreak (files : List String) (x : String × GoogleSql.Tree.Need) : Bool := match x.2 with
  | .split _ => files.any (fold · == fold x.1)
  | .free .. => false

/-- 意味: 必要 `x` に反するテーブルについての、断る理由の文。 -/
def breakText : String × GoogleSql.Tree.Need → String
  | (s, .free c _) => s ++ " is partitioned or clustered by " ++ c ++ ": the new table takes this over, and a later ALTER TABLE drops, renames or converts that column, which BigQuery refuses. Write both PARTITION BY and CLUSTER BY for the new table, with other columns, or make it with a query"
  | (s, .split false) => s ++ " is not partitioned, or how it is stored is not known, and the new table takes this over: BigQuery refuses require_partition_filter for it. Leave the option out"
  | (s, .split true) => s ++ " is not partitioned by a date or a time, or how it is stored is not known, and the new table takes this over: BigQuery refuses partition_expiration_days for it. Leave the option out"

/-- 意味: スクリプトが、引き継ぐ元 `x` の分割とクラスタ化に求めることに、それをもともと書いたノードのテーブルが反するために、変換を断る理由。引き継ぎは、ノードからノードへ、最初に書いたものまでたどる。
たどり切れないときも断る。無ければ「なし」。`files` は、ファイルから作るテーブルの名前。 -/
def unfitText? (files : List String) (done : List Done) (x : GoogleSql.Tree.Taken) : Option String :=
  let R := needsOf done x
  if R.any fun y => (needsOn done y).any fun z => !R.contains z then some "whose partitioning and clustering could not be followed to the statement that writes them"
  else (R.find? fun y => filesBreak files y || done.any (·.breaksNeed y)).map fun y => "whose partitioning and clustering do not fit the statements: " ++ breakText y

/-- 意味: LIKE、COPY、CLONE の元が、パイプラインのノードが作るテーブルで、新しいテーブルに引き継ぐものを持つか、分割とクラスタ化が、文の求めることに反するか、元を同じノードが後から作るために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。
同じノードが後から作る元では、引き継ぐのは実行の前からあるテーブルのもので、後に残るテーブルからは分からない。 -/
def takenFault? (files : List String) (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => d.assumed.findSome? fun s => ((if d.makes s.1 then some "which the same SQL makes later: the new table takes over what was there before the run, which is not part of the model. Make the source first, or write the columns of the new table" else none).or
    ((done.findSome? (·.handsOn s.1 s.2.1.1)).or ((unfitText? files done s).or (lostFilter? done d s)))).map fun why =>
    (d.raw.name, "CREATE TABLE LIKE, COPY or CLONE", "of " ++ s.1 ++ ", " ++ why)

/-- 意味: ノード `d` が LIKE、COPY、CLONE の元にする、宣言されたテーブルのうち、どのノードも作らず、どの文も行を読まないもの。その列は、入力の一覧（`usedInputs`）に挙がらないので、前提が挙げる（`takenColumnsNote`）。 -/
def unlistedTaken (done : List Done) (d : Done) : List Schema.Table :=
  d.tables.filter fun t => d.assumed.any (fun s => s.1 == t.table && s.2.2.isEmpty) && !done.any (·.makes t.table) && !done.any (·.uses t.table)

/-- 意味: パイプラインのどのノードも作らないテーブルについての前提。ノードの名前との組。LIKE、COPY、CLONE の元に、引き継ぐものが無いこと（`takenNote`）と、行を読まない元の列が宣言のとおりであること（`takenColumnsNote`）と、文が分割を求める設定を付けるとき、
分割をもともと持つテーブルが分割されていること（`splitNote`）。パイプラインのテーブルが元で、パーティションの条件の要求を引き継ぐときは、新しいテーブルがそれを要求すること（`GoogleSql.Tree.filterNote`）も挙げる。ALTER が列を変えるために加わったものについては、その ALTER の前提（`GoogleSql.Tree.alterNote`）が言うので、ここには挙げない。 -/
def takenPremises (done : List Done) : List (String × String) :=
  done.flatMap fun d => ((d.assumed.filter fun s => s.2.2.isEmpty && !done.any (·.makes s.1)).map fun s => (d.raw.name, takenNote s.1 s.2.1.1 s.2.1.2.isSome)) ++
    (unlistedTaken done d).map (fun t => (d.raw.name, takenColumnsNote t)) ++
    (d.assumed.flatMap fun s => (needsOf done s).filterMap fun y => match y.2 with
      | .split timed => if done.any (·.makes y.1) then none else some (d.raw.name, splitNote y.1 timed)
      | .free .. => none) ++
    (d.assumed.filter fun s => s.2.2.isEmpty && demandsFilter done (done.length + 1) s.1).filterMap fun s => s.2.1.2.map fun n => (d.raw.name, GoogleSql.Tree.filterNote n)

/-- 意味: 宣言されたテーブルの列の、名前と型。値の意味を持たない型なら、型は「なし」。 -/
def referable (t : Schema.Table) : List (String × Option GoogleSql.Core.SqlType) :=
  t.columns.map fun c => (c.name, ((modelColumns t).find? (·.1.name == c.name)).map (·.2))

/-- 意味: ノード `d` の文が外部キーで指す、テーブルの名前、列の番号、キーの列の型、テーブルの列（分からなければ「なし」）。 -/
def Done.references (d : Done) : List (String × List Int × List (Option GoogleSql.Core.SqlType) × Option (List (String × Option GoogleSql.Core.SqlType))) :=
  (d.keys.flatten.filterMap fun
    | (_, .refers to places types cols) => some (to, places, types, cols.or ((d.tables.find? (·.table == to)).map referable))
    | _ => none).eraseDups

/-- 意味: ノード `e` が残すテーブル `t` の主キーについて、実行の種類ごとに分かること（`GoogleSql.Tree.primaryOf?`）。問い合わせだけを送るテーブルとビューには、無い。プログラムが作るなら、分からない。 -/
def Done.primaries (e : Done) (t : String) : List (Option (Option (List String))) :=
  if e.raw.external.isSome then [none]
  else if e.raw.name == t && (e.keys.isEmpty || e.shown) then [some none]
  else e.keys.map (GoogleSql.Tree.primaryOf? t)

/-- 意味: 契約に書かれた型の、長さと桁数を除いた名前を、解析器の型の名前にしたもの。表に無い型（ARRAY、STRUCT など）では「なし」。 -/
def contractType? (written : String) : Option String :=
  [("INT64", "INT64"), ("INT", "INT64"), ("INTEGER", "INT64"), ("BIGINT", "INT64"), ("SMALLINT", "INT64"), ("TINYINT", "INT64"), ("BYTEINT", "INT64"), ("FLOAT64", "DOUBLE"),
    ("STRING", "STRING"), ("BOOL", "BOOL"), ("BOOLEAN", "BOOL"), ("NUMERIC", "NUMERIC"), ("DECIMAL", "NUMERIC"), ("BIGNUMERIC", "BIGNUMERIC"), ("BIGDECIMAL", "BIGNUMERIC"),
    ("DATE", "DATE"), ("DATETIME", "DATETIME"), ("TIME", "TIME"), ("TIMESTAMP", "TIMESTAMP"), ("BYTES", "BYTES"), ("JSON", "JSON"), ("GEOGRAPHY", "GEOGRAPHY"), ("INTERVAL", "INTERVAL")].lookup
      (String.ofList ((written.toList.takeWhile (· != '(')).filter (!·.isWhitespace))).toUpper

/-- 意味: 文が加える外部キーが、パイプラインのほかのノードの、その列の主キーが無いと分かるテーブルか、数か型の違う列を指すために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。 -/
def referenceFault? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => d.references.findSome? fun (to, places, types, cols) =>
    ((match cols with
      | none => some ("a foreign key to " ++ to ++ ", whose columns are not known here")
      | some cols => (none :: ((done.filter fun e : Done => e.raw.name != d.raw.name && e.makes to).flatMap fun e : Done => e.primaries to)).findSome? (GoogleSql.Tree.referenceFault? to cols places types)).map fun why =>
        (d.raw.name, "ALTER TABLE", why ++ "; declare the primary key in the node that makes the table, in every run that makes it anew"))

/-- 意味: ノード `e` が作るテーブル `t` の列の、名前と型。スクリプトが残すものか、強制される契約のもの。どちらも無ければ「なし」。 -/
def Done.keyColumns? (e : Done) (t : String) : Option (List (String × Option GoogleSql.Core.SqlType)) :=
  ((e.leaves.find? (·.name == t)).map fun l => l.cols.map fun c => (c.1, c.2.sql?)).or
    (if e.raw.name == t && !e.raw.contract.isEmpty then
      some (e.raw.contract.map fun c => (String.ofList (c.name.toList.filter (· != '`')), (contractType? c.dataType).bind fun k => (GoogleSql.Tree.Ty.simple k).sql?))
    else none)

/-- The statement that is analysed does not show these keys, so that they are judged here, by the rules for a key that a statement adds (`GoogleSql.Tree.keyStep`).

意味: ノード `d` の強制される契約の外部キー `k` を、BigQuery が受け付けないと分かる理由。無ければ「なし」。 -/
def contractKey? (done : List Done) (d : Done) (k : Adapter.ForeignKey) : Option String :=
  let cols := (d.keyColumns? d.raw.name).getD []
  let types := k.columns.map fun c => (cols.find? fun x => GoogleSql.Tree.sameColumn x.1 c).bind (·.2)
  let bare := "a foreign key to " ++ k.to ++ ", which has no primary key then"
  (GoogleSql.Tree.foreignFault? d.raw.name k.to).or ((GoogleSql.Tree.keyColumnFault? cols k.columns).or
    (if k.columns.length ≠ k.refers.length then some ("a foreign key with another number of columns than those of " ++ k.to ++ " it refers to")
    else ((d.tables.find? (·.table == k.to)).bind fun t =>
      let tcols := referable t
      GoogleSql.Tree.referenceFault? k.to tcols (k.refers.map fun c => ((tcols.findIdx? fun x => GoogleSql.Tree.sameColumn x.1 c).map Int.ofNat).getD (-1)) types none).or <|
      (done.filter (·.makes k.to)).findSome? fun e => match e.keyColumns? k.to with
      | none => if (e.primaries k.to).contains (some none) then some bare else none
      | some tcols =>
        let places := k.refers.map fun c => match tcols.findIdx? (fun x => GoogleSql.Tree.sameColumn x.1 c) with
          | some i => Int.ofNat i
          | none => -1
        (none :: e.primaries k.to).findSome? (GoogleSql.Tree.referenceFault? k.to tcols places types)))

/-- 意味: ノード `e` が残すテーブル `t` に在ると分かるキーの、名前と列を、実行の種類ごとに並べたもの。強制される契約の外部キーを含む（名前は、空の文字列とする）。 -/
def Done.bound (e : Done) (t : String) : List (List (Option String × List String)) :=
  let own := if e.raw.name == t then e.raw.foreign.map fun k => (some "", k.columns) else []
  if e.keys.isEmpty then [own] else e.keys.map fun ks => GoogleSql.Tree.keyedBy t [] ks ++ own

/-- 意味: ノード `e` が残すテーブル `t` のキーが、どの実行でも、すべて分かること。問い合わせだけを送るテーブルとビューには、契約のもののほかに無い。プログラムが作るなら、分からない。 -/
def Done.surelyBound (e : Done) (t : String) : Bool :=
  e.raw.external.isNone && if e.keys.isEmpty || (e.raw.name == t && e.shown) then e.raw.name == t && e.raw.keys.isEmpty else e.keys.all (GoogleSql.Tree.knowsTaken t)

/-- 意味: ノードの文が、LIKE、COPY、CLONE で引き継いだと分かる、主キーか外部キーの列を、消すか、名前か型を変えるために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。 -/
def movedKey? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => (d.keys.flatMap GoogleSql.Tree.movedTaken).findSome? fun (t, c, source, absent) =>
    if (done.filter (·.makes source)).any fun e => (e.bound source).any fun ks => ks.any fun k => !absent.contains k.1 && k.2.any (GoogleSql.Tree.sameColumn c) then
      some (d.raw.name, "ALTER TABLE", "drops, renames or converts the column " ++ c ++ " of " ++ t ++ ", which is a column of a key taken over from " ++ source ++ "; write DROP PRIMARY KEY or DROP CONSTRAINT before")
    else none

/-- 意味: 名前に書かれたプロジェクトが違うこと。 -/
def otherProject (a b : String) : Bool := match GoogleSql.Analyzer.nameParts? a, GoogleSql.Analyzer.nameParts? b with
  | some (p, _), some (q, _) => LetterCase.letterKey p != LetterCase.letterKey q
  | _, _ => false

/-- 意味: ノードの文が、外部キーの在ると分かるテーブルから、別のプロジェクトに LIKE、COPY、CLONE でテーブルを作るために、変換を断る理由（ノード、見出し、文）。外部キーは、同じプロジェクトのテーブルしか指せない。無ければ「なし」。 -/
def strandedKey? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => ((d.keys.flatMap GoogleSql.Tree.tookForeign) ++
      (d.keys.flatMap (GoogleSql.Tree.tookKeys false)).filter fun x => (done.filter (·.makes x.2)).any fun e => (e.bound x.2).any (·.any (·.1.isSome))).findSome? fun x =>
    if otherProject x.1 x.2 then
      some (d.raw.name, "CREATE TABLE LIKE, COPY or CLONE", x.1 ++ " takes over a foreign key of " ++ x.2 ++ ", which is in another project; BigQuery has no foreign key to a table of another project. Write CREATE TABLE with a query instead")
    else none

/-- 意味: パイプラインのノードが、どの実行でもテーブル `to` に主キーを残すと分かること。 -/
def keyKept (done : List Done) (to : String) : Bool :=
  (done.filter (·.makes to)).any fun e => let ps := e.primaries to; !ps.isEmpty && ps.all fun p => (p.bind id).isSome

/-- 意味: パイプラインのノードが作るテーブル `t` のキーが、どの実行でも、すべて分かること。 -/
def keysSure (done : List Done) (t : String) : Bool :=
  let es := done.filter (·.makes t)
  !es.isEmpty && es.all (·.surelyBound t)

/-- 意味: パイプラインのノードが作るテーブル `t` に、どの実行でも、主キーも外部キーも無いと分かること。 -/
def keyless (done : List Done) (t : String) : Bool := keysSure done t && (done.filter (·.makes t)).all fun e => (e.bound t).all (·.isEmpty)

/-- 意味: ノード `d` の文から、テーブル `t` の列が見えること。宣言された依存先か、スクリプトが残すテーブルである。 -/
def Done.sees (d : Done) (t : String) : Bool := d.tables.any (·.table == t) || d.leaves.any (·.name == t)

/-- 意味: 知っている事実が `ks` に終わるスクリプトの終わりに、ノード `e` が、残すテーブル `t` の行がキー `k` を守ることを確かめること。文の後に確かめるか、最後に確かめる（`GoogleSql.Tree.Scope.lastChecks`）。 -/
def Done.asksIn (e : Done) (t : String) (k : GoogleSql.TableKey) (ks : List (String × GoogleSql.Tree.KeyFact)) : Bool :=
  let left := e.leaves.filter (·.name == t)
  ((if e.raw.kind == .operation then e.raw.lateOn [t] else e.raw.late).contains (t, k) && !left.isEmpty && left.all (·.hasColumns k.columns)) ||
    (GoogleSql.Tree.keysOf e.raw.knownFirst true t [] [] ks).contains k

/-- 意味: ノード `e` が、どの実行でも、残すテーブル `t` の行がキー `k` を守ることを確かめること（`Done.asksIn`）。 -/
def Done.asks (e : Done) (t : String) (k : GoogleSql.TableKey) : Bool :=
  k.refers.all (e.sees ·.1) && !e.keys.isEmpty && e.keys.all (e.asksIn t k)

/-- 意味: ノード `e` が作るテーブル `t` に、キー `k` が在りえないこと。`t` がビューか、`e` の文が残す `t` に、キーの列がそろっていない。後者では、キーを宣言する文が失敗する。 -/
def Done.barsKey (e : Done) (t : String) (k : GoogleSql.TableKey) : Bool :=
  (e.raw.name == t && e.shown) || (let left := e.leaves.filter (·.name == t); !left.isEmpty && left.all fun l => !l.hasColumns k.columns)

/-- 意味: 依存閉包の外の要素が、パイプラインの読むか作るテーブルに宣言するキー。要素、テーブル、キーの組。 -/
def outsideKeys (done : List Done) : List (String × String × GoogleSql.TableKey) :=
  let inside := done.flatMap fun d => d.raw.name :: d.raw.sentFor.toList
  ((done.head?.map (·.raw.keyedBy)).getD []).filter fun x => !inside.contains x.1 && done.any fun d => d.makes x.2.1 || d.tables.any (·.table == x.2.1)

/-- 意味: 要素か、手続きを呼ぶもの（`Adapter.callerOf`）の名前 `entry` を、文の主語に書いたもの。手続きは、依存閉包の中の要素が作ることもある。 -/
def declarer (done : List Done) (entry : String) : String :=
  match makerOf? ((done.head?.map (·.raw.keyedBy)).getD []) entry with
  | some x => "A procedure that the entry " ++ x ++ " of the project makes, and that any entry may call,"
  | none => "The entry " ++ entry ++ " of the project, which is outside the dependency closure,"

/-- 意味: テーブル `t` をパイプラインが作り、それを作るどのノードも、残る行がキー `k` を守ることを確かめるか、そのキーが在りえないこと。 -/
def keyCovered (done : List Done) (t : String) (k : GoogleSql.TableKey) : Bool :=
  let es := done.filter (·.makes t)
  !es.isEmpty && es.all fun e => e.asks t k || e.barsKey t k

/-- 意味: ノード `e` の文が、テーブル `t` を作るか、行を書きうること。 -/
def Done.writesTo (e : Done) (t : String) : Bool := e.makes t || e.raw.beside.contains t

/-- 意味: 読むだけのノード `d` が、テーブル `t` のキー `k` を、最初の文の前に確かめること（`Done.firstKeys`）。`t` も、キーの指すテーブルも、名前で読み、どの文も書かず、消さない。
このとき、渡された変換の送る並びの初めに、その確認が在る（`step_keys_asked`）。 -/
def Done.asksFirst (d : Done) (t : String) (k : GoogleSql.TableKey) : Bool :=
  (untouched d.commands d.firstKeys).contains (t, k) && d.tables.any (·.table == t) && k.refers.all fun r => !d.writesTo r.1 && d.tables.any (·.table == r.1)

/-- **Named from what is there, never from what should be there.**

意味: ノード `d` の文の並びのうち、宣言されたキーを確かめるノードで、テーブル `t` を読むものの名前。`t` のほかのキーや、`t` を指すキーを確かめるものも含む。`t` を読む `GoogleSql.Tree.Node.keyedIn` の、答えを確かめるもの（`GoogleSql.Tree.keyMark`）である。 -/
def Done.keyedOn (d : Done) (t : String) : List String :=
  let xs := d.source.every d.raw.name
  (xs.filterMap fun x => if x.keyedIn xs && x.stmt.scan.mentions.any fun m => m == t || (t ++ "@").toList.isPrefixOf m.toList then some (x.name ++ GoogleSql.Tree.keyMark) else none).eraseDups

/-- 意味: ほかの要素が宣言するテーブル `t` のキー `k` を確かめるノードのうち、宣言されたキーを確かめて `t` を読むもの（`Done.keyedOn`）の名前。`t` を作るノードと、最初の文の前に確かめるノード（`Done.asksFirst`）の、文の並びから取る。 -/
def askedAt (done : List Done) (t : String) (k : GoogleSql.TableKey) : List String :=
  ((done.filter fun d => d.asksFirst t k || d.asks t k).flatMap (·.keyedOn t)).eraseDups

/-- 意味: `outsideKeys` のうち、テーブルを作るノードか、読むノード（`Done.asksFirst`）が確かめるもの（`checked`）か、確かめないもの。依存閉包の中の要素も宣言するキーは、確かめるものから除く。在りえないキー（`Done.barsKey`）は、どちらにも入らない。
前提を挙げるノード、要素、テーブル、キーの組。確かめないものは、パイプラインの SQL が作らないテーブルのもので、パイプラインの作るテーブルを指さない（`strayKey?`、`strayKeys_outside`）。 -/
def strayKeys (checked : Bool) (done : List Done) : List (String × String × String × GoogleSql.TableKey) :=
  let inside := done.flatMap fun d => d.raw.name :: d.raw.sentFor.toList
  let all := (done.head?.map (·.raw.keyedBy)).getD []
  (outsideKeys done).filterMap fun (entry, t, k) =>
    if checked && done.any (·.asksFirst t k) then (done.find? (·.asksFirst t k)).map fun d => (d.raw.name, entry, t, k)
    else if keyCovered done t k != checked || (checked && !done.any fun e => e.makes t && e.asks t k) || (checked && all.any fun x => x.2 == (t, k) && inside.contains x.1) ||
      (!checked && k.refers.any fun r => done.any (·.makes r.1)) then none
    else (done.find? fun d => d.makes t || d.tables.any (·.table == t)).map fun d => (d.raw.name, entry, t, k)

/-- 意味: 名前が、テーブルの前までの内容（`Adapter.pastName`）か、順序の決まっていない読み取りの見る内容（`Adapter.seenName`）を表すこと。 -/
def standsIn (n : String) : Bool := Adapter.isPastName n || Adapter.isSeenName n

/-- **The statement reads the table itself.** `t (before)` and `t (seen by r)` are names of the model; what BigQuery reads is `t`, with the keys that are declared on `t`.

意味: ノード `d` の文が名前で読むテーブル。前までの内容か、順序の決まっていない読み取りの見る内容なら、もとのテーブルも加える。それらを表すノード自身には、加えない。 -/
def Done.readNames (d : Done) : List String :=
  if standsIn d.raw.name then d.tables.map (·.table) else (d.tables.map (·.table)).flatMap fun n => if standsIn n then [n, Adapter.pastTable n] else [n]

theorem Done.tables_named {d : Done} {t : Schema.Table} (h : t ∈ d.tables) : t.table ∈ d.readNames := by
  unfold Done.readNames
  split
  · exact List.mem_map_of_mem h
  · exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem h, by split <;> exact List.mem_cons_self⟩

/-- 意味: `acc` に、そこにある `views` のビューの読むもの（`Done.readNames`）を加えたもの。 -/
def onceThrough (views : List Done) (acc : List String) : List String :=
  (acc ++ (views.filter fun v => acc.contains v.raw.name).flatMap (·.readNames)).eraseDups

/-- BigQuery puts the query of a view in the place of its name, so that a query that reads a view reads the tables of the view.

意味: 名前が `names` のテーブルかビューを読む文が、読むことになるテーブルとビュー。ビューは、その問い合わせが読むものに、たどれるだけたどる。 -/
def readThrough (done : List Done) (names : List String) : List String :=
  let views := done.filter (·.shown)
  views.foldl (fun acc _ => onceThrough views acc) names

/-- 意味: `views` のうちのビューを 0 個以上通して、名前 `n` から、テーブルかビュー `t` に至ること。 -/
inductive Passing (views : List Done) (n : String) : String → Prop
  | here : Passing views n n
  | through {v : Done} {t : String} : Passing views n v.raw.name → v ∈ views → t ∈ v.readNames → Passing views n t

private def Kept (views : List Done) (acc : List String) : Prop := ∀ v ∈ views, v.raw.name ∈ acc → ∀ t ∈ v.readNames, t ∈ acc

private theorem once_mem {views : List Done} {acc : List String} {x : String} :
    x ∈ onceThrough views acc ↔ x ∈ acc ∨ ∃ v ∈ views, v.raw.name ∈ acc ∧ x ∈ v.readNames := by
  simp only [onceThrough, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_filter, List.contains_iff_mem, and_assoc]

private theorem kept_once {views : List Done} {acc : List String} (h : Kept views acc) : Kept views (onceThrough views acc) := fun v hv hn t ht => by
  have back : ∀ x ∈ onceThrough views acc, x ∈ acc := fun x hx => (once_mem.1 hx).elim id fun ⟨w, hw, h1, hu⟩ => h w hw h1 _ hu
  exact once_mem.2 (.inl (h v hv (back _ hn) t ht))

private def missing (views : List Done) (acc : List String) : Nat := (views.filter fun v => !acc.contains v.raw.name).length

private theorem narrower {p q : Done → Bool} (l : List Done) (h : ∀ v ∈ l, p v = true → q v = true) : (l.filter p).Sublist (l.filter q) := by
  rw [show l.filter p = (l.filter q).filter p by
    rw [List.filter_filter]; exact List.filter_congr fun v hv => by cases e : p v <;> simp [e, h v hv]]
  exact List.filter_sublist

private theorem missing_le {views : List Done} {a b : List String} (h : a ⊆ b) : missing views b ≤ missing views a := by
  unfold missing
  refine (narrower views fun v _ hv => ?_).length_le
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hv ⊢
  exact fun hm => hv (h hm)

private theorem once_fewer {views : List Done} {acc : List String} (h : ¬ Kept views (onceThrough views acc)) : missing views (onceThrough views acc) < missing views acc := by
  have hs : acc ⊆ onceThrough views acc := fun _ hx => once_mem.2 (.inl hx)
  refine Nat.lt_of_le_of_ne (missing_le hs) fun he => h fun v hv hn t ht => ?_
  refine once_mem.2 (.inr ⟨v, hv, Classical.byContradiction fun hm => ?_, ht⟩)
  have e : views.filter (fun v => !(onceThrough views acc).contains v.raw.name) = views.filter fun v => !acc.contains v.raw.name :=
    (narrower views fun v _ hv => by
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hv ⊢
      exact fun hm => hv (hs hm)).eq_of_length he
  have h1 : v ∈ views.filter fun v => !acc.contains v.raw.name := List.mem_filter.2 ⟨hv, by simpa using hm⟩
  rw [← e] at h1
  simp [hn] at h1

private theorem rounds_keep {views : List Done} : ∀ (l : List Done) {acc : List String}, Kept views acc ∨ missing views acc < l.length →
    Kept views (l.foldl (fun acc _ => onceThrough views acc) acc)
  | [], _, h => h.elim id fun h => absurd h (Nat.not_lt_zero _)
  | _ :: l, acc, h => rounds_keep l <| by
    show Kept views (onceThrough views acc) ∨ missing views (onceThrough views acc) < l.length
    refine Classical.or_iff_not_imp_left.2 fun hn => ?_
    have h1 := once_fewer hn
    rcases h with h | h
    · exact absurd (kept_once h) hn
    · simp only [List.length_cons] at h; omega

/-- **Every table behind a view is among those that a reader of the view touches**, however many views stand between them.

題名: 並べたテーブルとビューのどれかから、ビューを何段通して読むテーブルも、`readThrough` の答えに入る

変数:
* `done` — 読み終えたノード
* `names` — 文が名前で挙げるテーブルとビュー
* `n` — その 1 つ
* `t` — ビューを通して読むテーブル -/
theorem readThrough_all {done : List Done} {names : List String} {n t : String} (hn : n ∈ names) (h : Passing (done.filter (·.shown)) n t) : t ∈ readThrough done names := by
  have base : ∀ (l : List Done) (acc : List String), acc ⊆ l.foldl (fun acc _ => onceThrough (done.filter (·.shown)) acc) acc := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons _ l ih => exact fun acc _ hx => ih _ (once_mem.2 (.inl hx))
  have kept : Kept (done.filter (·.shown)) (readThrough done names) := by
    refine rounds_keep _ (Classical.or_iff_not_imp_left.2 fun hk => ?_)
    obtain ⟨v, hv⟩ := Classical.not_forall.1 hk
    obtain ⟨hv, h1⟩ := Classical.not_imp.1 hv
    have hm := (Classical.not_imp.1 h1).1
    refine Nat.lt_of_le_of_ne (List.length_filter_le ..) fun e => ?_
    have := (List.length_filter_eq_length_iff.1 e) v hv
    simp [hm] at this
  induction h with
  | here => exact base _ _ hn
  | through _ hv ht ih => exact kept _ hv ih _ ht

/-- 意味: ノード `d` の文が、読むか書くテーブルとビュー。ビューを通して読むもの（`readThrough`）を含む。 -/
def Done.touchable (done : List Done) (d : Done) : List String := readThrough done (d.raw.name :: d.raw.beside ++ d.readNames)

/-- 意味: ノード `d` の文が、ビューを通すものも含めて、この実行の書いたものでないかもしれない内容（`standsIn`）を読む、もとのテーブル。そのような内容を表すノード自身については、無い。 -/
def Done.olds (done : List Done) (d : Done) : List String :=
  if standsIn d.raw.name then [] else ((readThrough done d.readNames).filter standsIn).map Adapter.pastTable

/-- **What the pipeline makes itself is never left to a premise.** A key on a table that only outside processing fills, or that the pipeline only reads, says something of an outside input, unless it refers to a table that the pipeline makes.
BigQuery can rely on such a key only where one query reads both tables, so every node that reads both asks it before its first statement (`Done.asksFirst`).

意味: 依存閉包の外の要素が宣言するキーのために、変換を断る理由（ノード、見出し、文）。在りうるキーで、テーブルを作るどれかのノードが確かめないもの。テーブルを、契約の述べるプログラムが作るか、パイプラインが読むだけなら、
外部キーで、パイプラインの作るテーブルを指し、両方のテーブルを読むどれかのノードが確かめないもの（ビュー、契約の述べるプログラム、ビューを通して読むノード、どちらかのテーブルを自分で書くノード）。無ければ「なし」。 -/
def strayKey? (done : List Done) : Option (String × String × String) :=
  (outsideKeys done).findSome? fun (entry, t, k) =>
    let es := done.filter (·.makes t)
    let why (w : String) := (((done.find? fun d => d.makes t || d.tables.any (·.table == t)).map (·.raw.name)).getD t, "a key that another entry declares",
      declarer done entry ++ " declares on the table " ++ t ++ " " ++ k.shown ++ ", and " ++ w)
    if keyCovered done t k then none
    else if es.any (·.raw.external.isNone) then
      some (why "the rows that the node writes cannot be checked against it here. Declare the table the key refers to as a dependency of the node, or declare the key in the statements of the node itself")
    else k.refers.bind fun r => if !done.any (·.makes r.1) then none else
      (done.find? fun d => !d.asksFirst t k && (d.touchable done).contains t && (d.touchable done).contains r.1).map fun d =>
        why ("whether the values occur there depends on what the pipeline writes. Flowtract checks that before the first statement of a table or an operation that reads both tables by their names and writes neither of them. " ++
          match done.find? fun e => e.makes r.1 && !done.any (·.raw.name == r.1) && !done.any (·.raw.beside.contains r.1) with
          | some e => "But " ++ r.1 ++ " is made by the statements of " ++ e.raw.name ++ " and is no output of a node by its own name, so " ++ d.raw.name ++ " cannot be given this check. Make " ++ r.1 ++ " the output of an operation or a table of its own"
          | none => d.raw.name ++ " reads both in another way: it is a view, a program with a contract or a node that writes one of them, or it reads them through a view. Read both tables by their names in a table of their own")

/-- 意味: 最初の文の前から在りうる、ノード `d` の文が書くテーブル。 -/
def Done.there (d : Done) : List String := (if d.source.isUpdate then [d.raw.name] else []) ++ d.raw.beside.filter fun t => d.tables.any (·.table == t)

/-- 意味: ノード `d` のどの文も、テーブル `t` の行を読まないこと（`GoogleSql.Tree.Command.leavesUnread`）。`t` を読むビューも、読まない。 -/
def Done.leavesUnread (done : List Done) (d : Done) (t : String) : Bool :=
  d.visits.all (·.2.leavesUnread t) && !(d.olds done).contains t && !(readThrough done (d.readNames.filter (· != t))).contains t

/-- 意味: どれかのノードの文が、テーブル `t` に残すと分かるキー。文字列の中には見つからないものも含む。 -/
def keysLeft (done : List Done) (t : String) : List GoogleSql.TableKey := done.flatMap fun e => e.keys.flatMap (GoogleSql.Tree.keysOf e.raw.known true t [] [])

/-- A key that is found only by computing the text of a statement is not known before that statement. On a table that stays from run to run it can be there from the first statement on.

Where no statement of the node reads the table, BigQuery has nothing to rely on the key for before the statement that declares it, and after that one it is asked like any other.

意味: 前の実行から残るテーブルか、LIKE、COPY、CLONE の元に、どれかのノードの文が、プロジェクトの文字列の中には見つからないキーを残すために、変換を断る理由（ノード、見出し、文）。前の実行から残るテーブルでは、
このノードのどの文もその行を読まず（`Done.leavesUnread`）、どの実行も、残る行がキーを守ることを確かめるなら、断らない。無ければ「なし」。 -/
def lateKey? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => ((d.there ++ (d.keys.flatMap (GoogleSql.Tree.tookKeys true)).map (·.2))).findSome? fun t =>
    ((keysLeft done t).find? fun k => !(d.raw.known.contains (t, k) || (d.asks t k && d.leavesUnread done t && !(d.keys.flatMap (GoogleSql.Tree.tookKeys true)).any (·.2 == t)))).map fun k =>
      (d.raw.name, "ALTER TABLE", "a statement declares on " ++ t ++ " " ++ k.shown ++ ", and Flowtract does not find it in the texts of the project without computing them. The table can have this key before that statement, from an earlier run or through a copy, and the rows would not be checked against it until then. Write the statement, or the text of EXECUTE IMMEDIATE, as a constant")

/-- 意味: 前の実行から残るテーブルに、最初の文の前から在りうる外部キーの指すテーブルの列が、ノードの文から見えないために、変換を断る理由（ノード、見出し、文）。最初の文の前の確認（`GoogleSql.Tree.Scope.firstChecks`）を作れない。無ければ「なし」。 -/
def hiddenKey? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => d.raw.knownFirst.findSome? fun x => if !d.there.contains x.1 then none else x.2.refers.bind fun r =>
    if d.sees r.1 then none else some (d.raw.name, "FOREIGN KEY", "a foreign key of " ++ x.1 ++ " to " ++ r.1 ++ ", declared by some statement of the project. " ++ x.1 ++ " keeps its rows from run to run, so the key is checked before the first statement of this node; but " ++ r.1 ++ " is no declared dependency of the node, and the statements cannot see it. Declare the dependency on " ++ r.1 ++ " in this node (Dataform: ref or dependencies; dbt: ref or a depends_on comment). This is a limit of Flowtract for now, also where one operation declares all keys of the project")

/-- 意味: パイプラインが作るテーブル `to` を作るどのノードも、列が `cols` の主キーを行が守ることを確かめること。 -/
def primaryAsked (done : List Done) (to : String) (cols : List String) : Bool :=
  let es := done.filter (·.makes to)
  !es.isEmpty && ((done.flatMap (·.raw.known)).any fun x => x.1 == to && x.2.refers.isNone && x.2.columns.length == cols.length && x.2.columns.all (fun c => cols.any (GoogleSql.Tree.sameColumn c)) && es.all (·.asks to x.2))

/-- 意味: ノード `d` の文と強制される契約の外部キーの、宣言するもの、指すテーブル、参照先の列。 -/
def Done.refersTo (d : Done) : List (String × String × List String) :=
  d.references.map (fun (to, places, _, cols) => ("that a statement of " ++ d.raw.name ++ " declares", to, ((cols.bind fun cs => GoogleSql.Tree.columnsAt? cs places).getD []).map (·.1))) ++
    d.raw.foreign.map fun k => ("(" ++ ", ".intercalate k.columns ++ ")", k.to, k.refers)

/-- 意味: 外部キーのために、変換を断る理由（ノード、見出し、文）。強制される契約の外部キーの指すテーブルが、ノードの依存先でない。または、パイプラインの SQL がそのテーブルを作り、その主キーを行が守ることを、どの実行でも確かめるとは分からない。無ければ「なし」。 -/
def referredKey? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => ((d.raw.foreign.find? fun k => !d.sees k.to).map fun k =>
      (d.raw.name, "constraint in an enforced contract", "a foreign key to " ++ k.to ++ ", which is no declared dependency of the node, so that the rows cannot be checked against it. Declare the dependency (dbt: a depends_on comment with ref)")).or <|
    d.refersTo.findSome? fun (_, to, cols) => if keyKept done to || primaryAsked done to cols || !(done.any fun e => e.makes to && e.raw.external.isNone) then none else
      some (d.raw.name, "FOREIGN KEY", "a foreign key to " ++ to ++ ", of which it is not known that every run leaves it with the primary key (" ++ ", ".intercalate cols ++ ") and that its rows were checked against that key. Declare this primary key in the node that makes the table, in every run, with a constant text")

/-- 意味: 依存閉包の外の要素の文のうち、キーか行の期限について読み切れないか、ここで読まないもの（`RawNode.keysUnread`）で、パイプラインの読むか作るテーブルに関わりうるもの。前提を挙げるノードと、前提の文の組。
すること全体が分からないものは、1 つの前提にまとめる。ほかは、文ごとに 1 つ。 -/
def unreadKeys (done : List Done) : List (String × String) :=
  let inside := done.flatMap fun d => d.raw.name :: d.raw.sentFor.toList
  done.getLast?.toList.flatMap fun d =>
    let open? := d.raw.keysUnread.filter fun x => !inside.contains x.entry && (x.tables.isEmpty || x.tables.any fun t => done.any fun e => e.makes t || e.tables.any (·.table == t))
    let cut := GoogleSql.Tree.clipped false 160
    let shown (t : String) (p : Adapter.UnreadStatement → Bool) :=
      let xs := open?.filter fun x => x.statement == t && p x
      GoogleSql.entriesShown (cut t != t) (xs.map (·.entry)).eraseDups ((xs.filter (·.always)).map (·.entry)).eraseDups
    let these (k : GoogleSql.Unread) := ((open?.filter (·.kind == k)).map (·.statement)).eraseDups
    let hidden := (these .hidden).map fun t => (t, ((open?.filter fun x => x.kind == .hidden && x.statement == t).map (·.entry)).eraseDups)
    let rest := ((open?.filter fun x => x.kind != .text && x.kind != .hidden).map fun x => (x.kind, x.statement, x.tables)).eraseDups
    ((if hidden.isEmpty && (these .text).isEmpty then [] else [GoogleSql.unreadListText ((these .text).map fun t => (cut t, shown t (·.kind == .text))) hidden]) ++
      rest.map fun u => GoogleSql.unreadText (shown u.2.1 fun x => (x.kind, x.tables) == (u.1, u.2.2)) u.1 (cut u.2.1) u.2.2).map (d.raw.name, ·)

/-- 意味: テーブル `p` の行が、期限で消えうること。期限は、ノードの設定、文、入力の宣言のどれかが決める。 -/
def agesIn (done : List Done) (p : String) : Bool :=
  done.any fun d => (d.raw.name == p && d.raw.expires.loses) || d.fading.contains p || d.tables.any fun t => t.table == p && t.expires.loses

/-- 意味: パイプラインの読むか作るテーブルに在りうるキーの、テーブルとの組。 -/
def keysMet (done : List Done) : List (String × GoogleSql.TableKey) :=
  (done.flatMap (·.raw.known) ++ (done.flatMap fun d => d.leaves.map (·.name)).eraseDups.flatMap fun t => (keysLeft done t).map (t, ·)).eraseDups

/-- 意味: ノード `d` が読むか書くテーブルのすべて。ビューを通して読むものも含む。 -/
def Done.nears (done : List Done) (d : Done) : List String := d.touchable done ++ d.leaves.map (·.name)

/-- BigQuery can rely on a key only where it reads the table of the key and, for a foreign key, the table it refers to. A node that only writes the table is counted too: that is more than is needed.

意味: `near` のテーブルを読むか書くノードの文が、テーブル `t` のキー `k` に頼りうること。`t` と、キーの指すテーブルの、両方がそこにあること。`t` に書くだけのノードも、数える。 -/
def leansOn (near : List String) (t : String) (k : GoogleSql.TableKey) : Bool :=
  near.contains t && k.refers.all (near.contains ·.1)

/-- Rows of the table referred to that expired before in the same script are not covered by what is proved of a script (`GoogleSql.Tree.SteadyParent`).

意味: テーブル `t` を書くノード `d` のスクリプトで、証明したこと（`HoldsMeanwhile`）が、`t` のキー `k` に及ぶこと。行が期限で消えうるもの（`ages`）として、指すテーブルも書くときは「いいえ」。`t` が、ほかの要素も書く、どのノードのものでもないテーブルのときも「いいえ」。 -/
def Done.reaches (ages : String → Bool) (d : Done) (t : String) (k : GoogleSql.TableKey) : Bool :=
  !(d.raw.beside.contains t && d.raw.rewritten.contains t) && k.refers.all fun r => !(ages r.1 && d.writesTo r.1)

/-- 意味: ノード `d` の実行の途中か、その前に、指すテーブルが作り直されるか、消されるか、主キーを失うために、無くなると扱う外部キーの、テーブルと、指すテーブルの組。順序の分からない要素が宣言するもの（`RawNode.anytime`）は、無くなるとは扱わず、ずっと確かめるので、入れない。このそれぞれについて、`GoogleSql.endedText` の前提を挙げる（`keyPremises`）。 -/
def Done.endedKeys (d : Done) : List (String × String) :=
  ((d.keys.flatMap fun ks => (ks.map (·.1) ++ d.there).eraseDups.flatMap fun t =>
      let now := GoogleSql.Tree.keysOf d.raw.known true t [] [] ks
      ((GoogleSql.Tree.keysOf d.raw.known false t [] [] ks).filter fun k => !now.contains k && !d.raw.anytime.contains (t, k)).filterMap fun k => k.refers.map (t, ·.1)) ++
    if d.source.isUpdate then d.raw.gone.filterMap fun k => k.refers.map (d.raw.name, ·.1) else []).eraseDups

/-- **A key that is not there at the end.** The rows of a table that stays need not satisfy it, and nothing asks them to, until a statement declares it. Where it was there before and ended because the table it refers to was made anew,
that is what BigQuery was seen to do, so it counts only where the premise is told.

意味: 知っている事実が `ks` に終わるスクリプトの終わりに、ノード `e` のテーブル `t` に、キー `k` が無いこと。プロジェクトの宣言するキー `k` が、スクリプトの始まりに在りうるもの（`RawNode.knownFirst`）としても、スクリプトの文が残すキーとしても、数えられず、ほかのどの要素も `k` を宣言しない。始まりに無いと扱うのが、指すテーブルが先に作り直されたためなら（`RawNode.gone`）、そのことが前提として挙がる（`Done.endedKeys`）。`t` を、契約の述べる処理は書いていない。

例: 作成が外部キーを宣言せず、増分更新が宣言するテーブルでは、作成の道筋の終わりに、そのキーは無い。 -/
def Done.endsIn (e : Done) (t : String) (k : GoogleSql.TableKey) (ks : List (String × GoogleSql.Tree.KeyFact)) : Bool :=
  e.raw.known.contains (t, k) && !(GoogleSql.Tree.keysOf e.raw.knownFirst true t [] [] ks).contains k && !ks.contains (t, .unsure) && (e.raw.keyedBy.all fun x => x.2 != (t, k) || x.1 == e.raw.origin) &&
    (!(e.raw.name == t && e.raw.gone.contains k) || k.refers.any fun r => e.endedKeys.contains (t, r.1))

/-- 意味: ノード `e` のどの実行の終わりにも、残すテーブル `t` の行がキー `k` を守ることを確かめてある（`Done.asksIn`）か、`k` が無い（`Done.endsIn`）こと。 -/
def Done.settles (e : Done) (t : String) (k : GoogleSql.TableKey) : Bool :=
  k.refers.all (e.sees ·.1) && !e.keys.isEmpty && e.keys.all fun ks => e.asksIn t k ks || e.endsIn t k ks

/-- **The last word on a key before a reading.** The nodes are given from the one before the reader back to the first one.

意味: 前へさかのぼって、テーブル `t` を最後に書いたノードが、どの実行でも、終わりに、行がキー `k` を守ることを確かめてあるか、`k` がもう無い（`Done.settles`、`Done.reaches`）か、そのノードの残す `t` に `k` が在りえず（`Done.barsKey`）、その後のどのノードも、キーの指すテーブルを書かないこと。 -/
def askedLast (ages : String → Bool) (t : String) (k : GoogleSql.TableKey) : List Done → Bool
  | [] => false
  | a :: before =>
    if a.writesTo t then a.barsKey t k || (a.settles t k && a.reaches ages t k)
    else (k.refers.all fun r => !a.writesTo r.1) && askedLast ages t k before

/-- 意味: ノード `e` の文が、テーブル `t` のキー `k` に頼りうるどの所でも、キーを確かめてあること。`before` は、`e` より前のノード。`e` が `t` を書くなら、`e` のスクリプトが、破りうる文のたびに確かめる。1 つの問い合わせで作り直すテーブルのキーは、そこでなくなる。契約の述べるプログラムが書くテーブルに残るキーは、ここでは見ない（後で読むノードについては、`askedLast` が断る）。
書かないなら、最初の文の前に自分で確かめる（`Done.asksFirst`）か、前のノードが確かめてあり（`askedLast`）、`e` も、キーの指すテーブルを書かない。 -/
def keyAsked (ages : String → Bool) (before : List Done) (e : Done) (t : String) (k : GoogleSql.TableKey) : Bool :=
  if e.writesTo t then e.reaches ages t k else e.asksFirst t k || (k.refers.all (fun r => !e.writesTo r.1) && askedLast ages t k before.reverse)

/-- 意味: テーブル `t` を、パイプラインの SQL が書くか、キー `k` の指すテーブルを、パイプラインが作ること。どちらでもなければ、キーは、外部の入力についてのものである。 -/
def pipelined (done : List Done) (t : String) (k : GoogleSql.TableKey) : Bool :=
  (done.any fun e => e.writesTo t && e.raw.external.isNone) || k.refers.any fun r => done.any (·.writesTo r.1)

/-- 意味: ノード `a` が書くテーブル `t` のキー `k` に、スクリプトについて証明したことが及ばない（`Done.reaches`）原因。 -/
def Done.unreached (a : Done) (t : String) : GoogleSql.LooseCause :=
  if a.raw.beside.contains t && a.raw.rewritten.contains t then .shared a.raw.name else .both a.raw.name

/-- 意味: `askedLast` が「いいえ」である原因。ノードは、読むノードの 1 つ前から、最初のノードまで、さかのぼって並べる。 -/
def lastCause (t : String) (k : GoogleSql.TableKey) : List Done → GoogleSql.LooseCause
  | [] => .unwritten
  | a :: before =>
    if a.writesTo t then if a.settles t k then a.unreached t else .unasked a.raw.name
    else if k.refers.any fun r => a.writesTo r.1 then .later a.raw.name else lastCause t k before

/-- 意味: `keyAsked` が「いいえ」である原因。 -/
def looseCause (before : List Done) (e : Done) (t : String) (k : GoogleSql.TableKey) : GoogleSql.LooseCause :=
  if e.writesTo t then e.unreached t else if k.refers.any fun r => e.writesTo r.1 then .later e.raw.name else lastCause t k before.reverse

/-- **A key says nothing of older rows.** The rows a node finds in `t` before this run writes `t` were checked, if at all, against what an earlier run left in the table referred to; this run may have changed that table since, while the key still stands.

意味: `olds` のテーブルの、前までの内容を読む文が、テーブル `t` のキー `k` に頼りうること。`t` か、キーの指すテーブルが、そこにあること。 -/
def leansOnOld (olds : List String) (t : String) (k : GoogleSql.TableKey) : Bool := olds.contains t || k.refers.any (olds.contains ·.1)

/-- A stopgap: what is refused here is unfinished, not left out (docs/completion-plan.md 5.17). **What the pipeline writes is never left to a premise.**

意味: パイプラインの書くテーブルに関わるキーに、どれかのノードの文が頼りうるのに、読む前に確かめたと言えないために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。 -/
def looseKey? (done : List Done) : Option (String × String × String) :=
  let rows := (done.map fun d => (d, d.nears done, d.olds done)).zipIdx
  let ages := agesIn done
  (keysMet done).findSome? fun (t, k) => if !pipelined done t k then none else
    (rows.find? fun x => (leansOnOld x.1.2.2 t k || !keyAsked ages (done.take x.2) x.1.1 t k) && leansOn x.1.2.1 t k).map fun x =>
      (x.1.1.raw.name, "a declared key", GoogleSql.looseText t k (if leansOnOld x.1.2.2 t k then .older else looseCause (done.take x.2) x.1.1 t k))

/-- 意味: ノードのキーのために、変換を断る理由（ノード、見出し、文）。文が加える外部キー（`referenceFault?`）、強制される契約の外部キー（`contractKey?`）、引き継いだキーの列を変える文（`movedKey?`）、別のプロジェクトへ引き継ぐ外部キー（`strandedKey?`）、行が守ることを確かめられないキー（`strayKey?`、`lateKey?`、`hiddenKey?`、`referredKey?`、`looseKey?`）を調べる。無ければ「なし」。 -/
def keyFault? (done : List Done) : Option (String × String × String) :=
  (referenceFault? done).or ((done.findSome? fun d =>
    (if d.raw.foreign.length > 64 then some "more than 64 foreign keys" else d.raw.foreign.findSome? (contractKey? done d)).map fun why =>
      (d.raw.name, "constraint in an enforced contract", why)).or ((movedKey? done).or ((strandedKey? done).or ((strayKey? done).or ((lateKey? done).or ((hiddenKey? done).or ((referredKey? done).or (looseKey? done))))))))

/-- What is said here is about outside data alone: both tables are inputs (`looseKey?` refuses the rest).

意味: パイプラインが読むだけのテーブルに在りうる外部キーのうち、指すテーブルも読むだけで、その行が期限で消ええて、どれかのノードが両方のテーブルを読むもの。ノードと、前提の文の組。 -/
def agedPremises (done : List Done) : List (String × String) :=
  (keysMet done).filterMap fun (t, k) => k.refers.bind fun r => if pipelined done t k || !agesIn done r.1 then none else
    (done.find? fun d => leansOn (d.nears done) t k).map fun d => (d.raw.name, GoogleSql.agedText t k r.1)

/-- That the rows satisfy a key is checked in the model after the statements that add or change rows (`GoogleSql.Tree.Scope.keyChecks`), also for a key that some entry of the project declares and
that can be there before the first statement (`Adapter.RawNode.known`). **What the SQL of the pipeline writes is always checked there, and refused where it cannot be** (`GoogleSql.Tree.Scope.unseenRefs`,
`strayKey?`, `lateKey?`, `referredKey?`). What is told here is about outside inputs, about the state before the run, and about which keys there are.

意味: キーについての前提。ノードの名前との組。

* 外部キーの指すテーブルに主キーが在ること。パイプラインのノードが、どの実行でもその主キーを残すと分かるなら無い。その行が主キーを守ることは、パイプラインの SQL が作らないテーブルについてだけ
* 実行の前の行を持ち越すテーブルにキーが在りうるとき、その行がだれの書いたものか（`GoogleSql.earlierText`）
* 指すテーブルが作り直されると外部キーがなくなること（`GoogleSql.endedText`）
* 依存閉包の外の要素が宣言するキーのうち、パイプラインの SQL が作らないテーブルのものと、確かめるもの（`strayKeys`）と、読み切れない文（`unreadKeys`）
* LIKE、COPY、CLONE の元に、見つけたもののほかのキーが無いこと。元のキーがどれも分かっているときは無い
* 外部キーの指すテーブルの行が、確認の後、読む前に期限で消えないこと。どちらのテーブルも、パイプラインが書かないものだけ（`agedPremises`） -/
def keyPremises (done : List Done) : List (String × String) :=
  (strayKeys false done).map (fun x => (x.1, GoogleSql.strayText (declarer done x.2.1) x.2.2.1 x.2.2.2)) ++ (strayKeys true done).map (fun x => (x.1, GoogleSql.askedText (declarer done x.2.1) x.2.2.1 x.2.2.2 ((done.filter (·.asksFirst x.2.2.1 x.2.2.2)).map (·.raw.name)) (askedAt done x.2.2.1 x.2.2.2))) ++ unreadKeys done ++ agedPremises done ++ done.flatMap fun d =>
    let known (t : String) := d.raw.known.filterMap fun x => if x.1 = t then some x.2 else none
    ((d.refersTo.filter fun x => !keyKept done x.2.1).map fun x => (d.raw.name, GoogleSql.foreignText x.1 x.2.1 x.2.2 (primaryAsked done x.2.1 x.2.2))) ++
    ((d.there.filter fun t => !(known t).isEmpty).map fun t => (d.raw.name, GoogleSql.earlierText t)) ++
    (d.endedKeys.map fun x => (d.raw.name, GoogleSql.endedText x.1 x.2)) ++
    (((d.keys.flatMap (GoogleSql.Tree.tookKeys true)).eraseDups.filter fun x => !keysSure done x.2).map fun x =>
      (d.raw.name, GoogleSql.tookText x.1 x.2 (otherProject x.1 x.2) ((d.keys.flatMap GoogleSql.Tree.movedTaken).filterMap fun m => if m.1 = x.1 then some m.2.1 else none).eraseDups))

/-- 題名: 渡せるノードの並びでは、外部キーの指すテーブルの列は分かっていて、キーの列と数も型も同じであり、それを作るほかのノードのどれについても、その列の主キーが無いとは分かっていない

変数:
* `done` — 読み終えたノード。例: `[顧客のテーブル, 注文のテーブル]`
* `d` — その 1 つで、外部キーを加える文のあるもの
* `r` — 文が指すテーブルの名前、列の番号、キーの列の型、テーブルの列
* `cols` — そのテーブルの列
* `e` — そのテーブルを作る、ほかのノード
* `p` — 実行の種類の 1 つで、主キーについて分かっていること -/
theorem references_fit {done : List Done} (h : keyFault? done = none) {d : Done} (hd : d ∈ done) {r} (hr : r ∈ d.references) :
    ∃ cols, r.2.2.2 = some cols ∧ GoogleSql.Tree.referenceFault? r.1 cols r.2.1 r.2.2.1 none = none ∧
      ∀ e ∈ done, e.raw.name ≠ d.raw.name → e.makes r.1 = true → ∀ p ∈ e.primaries r.1, GoogleSql.Tree.referenceFault? r.1 cols r.2.1 r.2.2.1 p = none := by
  have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).1 d hd) r hr
  obtain ⟨to, places, types, cols⟩ := r
  dsimp only at h1 ⊢
  cases cols with
  | none => cases h1
  | some cols =>
    have h2 := List.findSome?_eq_none_iff.1 (Option.map_eq_none_iff.1 h1)
    refine ⟨cols, rfl, h2 _ (List.mem_cons_self ..), fun e he hn hm p hp => h2 p (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, hp⟩))⟩
    simp [hn, hm]

/-- 意味: 計算できない文字列の EXECUTE IMMEDIATE に契約が答えるノードがあり、パイプラインが関数か手続き `made` を作るときの、外部で確認する前提の文。 -/
def textCallsNote (made : List String) : String :=
  "The text of an EXECUTE IMMEDIATE that this node runs is not known, and a contract states what it does. The pipeline makes these functions and procedures itself: [" ++
    ", ".intercalate made ++ "]. Confirm outside that the text calls none of them, or that the contract is right although it does."

/-- 意味: 契約が、書かれたままの EXECUTE IMMEDIATE の文に答えるノードについての前提（`textCallsNote`）。閉包が関数も手続きも作らなければ無い。 -/
def textPremises (done : List Done) : List (String × String) :=
  let made := (done.flatMap fun d => d.made ++ d.unread.map (·.1)).eraseDups
  if made.isEmpty then [] else (done.filter (·.answered.any isText)).map fun d => (d.raw.name, textCallsNote made)

/-- 意味: 残る関数の名前と、本体に書かれた名前。読み終えたノードの文が作るものと、フックが先に作るもの。 -/
def bodiesOf (hs : List HookFunction) (done : List Done) : Bodies := done.flatMap (·.bodies) ++ hs.map fun h => (h.name, some h.names)

/-- 意味: 契約 `c` の相手が、フックが先に作る関数 `h` でありうるか、本体の呼び出しをたどってそれに着くこと。 -/
def usesHook (bs : Bodies) (c : ContractDecl) (h : HookFunction) : Bool := GoogleSql.mayName c.callee.fn h.name || (reached bs c.callee.fn).any (GoogleSql.mayName · h.name)

/-- 意味: フックが先に作る関数を（本体の呼び出しを通しても）契約で使うノードについての前提。実行でフックが動くこと（`hookNote`）と、その本体の読むもの（`GoogleSql.Tree.bodyNotes`）。ノードの名前との組。することのすべては文字列に無い要素については、
変換の警告が述べる（`Adapter.makerWarnings`）。 -/
def hookPremises (ws : List Adapter.Writer) (nodes : List RawNode) (cs : List ContractDecl) (done : List Done) : List (String × String) :=
  let used := usedContracts cs done
  if used.isEmpty then [] else
  let hs := hookFunctions ws nodes
  let bs := bodiesOf hs done
  done.flatMap fun d =>
    let mine := used.filter fun c => d.calls.contains c.callee
    (hs.filter fun h => mine.any (usesHook bs · h)).flatMap fun h => (d.raw.name, hookNote h.hook h.name) :: (GoogleSql.Tree.bodyNotes h.name h.names).map (d.raw.name, ·)

/-- 題名: 契約の相手が、フックが先に作る関数でありうるなら、実行でフックが動くことを、外部で確認する前提として述べる

変数:
* `ws` — 成果物の要素が送る SQL
* `nodes` — プロジェクトのノード
* `cs` — プロジェクトの契約
* `done` — 読み終えたノードのすべて
* `d` — 呼ぶノード
* `c` — 使った契約
* `h` — フックが先に作る関数 -/
theorem hook_told {ws : List Adapter.Writer} {nodes : List RawNode} {cs : List ContractDecl} {done : List Done} {d : Done} (hd : d ∈ done) {c : ContractDecl} (hc : c ∈ cs)
    (hu : c.callee ∈ d.calls) {h : HookFunction} (hh : h ∈ hookFunctions ws nodes) (hn : GoogleSql.mayName c.callee.fn h.name = true) :
    (d.raw.name, hookNote h.hook h.name) ∈ hookPremises ws nodes cs done := by
  have hm : c ∈ usedContracts cs done := List.mem_filter.2 ⟨hc, List.any_eq_true.2 ⟨d, hd, List.contains_iff_mem.2 hu⟩⟩
  unfold hookPremises
  dsimp only
  rw [ite_eq_right (by simpa using List.ne_nil_of_mem hm)]
  exact List.mem_flatMap.2 ⟨d, hd, List.mem_flatMap.2 ⟨h, List.mem_filter.2 ⟨hh, List.any_eq_true.2
    ⟨c, List.mem_filter.2 ⟨hm, List.contains_iff_mem.2 hu⟩, by simp [usesHook, hn]⟩⟩, .head _⟩⟩

/-- BigQuery partitions a table by a column of type DATE, DATETIME or TIMESTAMP, by the time of ingestion, or by a range of an INT64 column. A condition on an INT64 column is mostly one
on an identifier, so it does not silence the premise.

意味: 入力テーブル `t` のありうる分割と、それぞれで分割を表す列の名前。宣言に分割の期限があり、列が書かれていれば、その列の分割だけ。取り込みの時刻の疑似列が宣言されていれば、取り込みの時刻の分割だけ。
どちらも無ければ、DATE、DATETIME、TIMESTAMP のどの列の分割も。取り込みの時刻の分割を表す名前は 2 つ（`GoogleSql.ingestionColumns`）、ほかの分割では、その列の 1 つである。INT64 の範囲の分割は、数えない。 -/
def splitColumns (t : Schema.Table) : List (List String) :=
  let ingested := GoogleSql.ingestionColumns.rule
  match t.expires with
  | .partitions c .. => [if GoogleSql.isIngestionColumn c then ingested else [c]]
  | _ => if t.columns.any fun c => c.pseudo && GoogleSql.isIngestionColumn c.name then [ingested]
    else (t.columns.filter fun c => [Schema.ColType.date, .datetime, .timestamp].contains c.type && c.mode != .repeated).map ([·.name])

/-- 意味: ノード `x` のほかのノードのスクリプトが、テーブル `t` を作って残すこと。 -/
def handed (done : List Done) (x : Done) (t : String) : Bool := done.any fun e => e.raw.name != x.raw.name && e.leaves.any fun u => u.name == t && u.made

/-- 意味: ノード `x` の文のうち、テーブル `t` かその過去の版を、読むか変えるものと、文に書かれた名前。`x` のスクリプトが作った後の `t` を読む文と、ほかのノードが作った `t` を読む文は、除く。 -/
def Done.visitsTo (done : List Done) (x : Done) (t : String) : List (String × GoogleSql.Tree.Command) :=
  x.visits.filter fun a => GoogleSql.Tree.current a.1 == t && (a.1 != t || !handed done x t)

/-- 意味: ノード `x` の、入力テーブル `t` を読むか変えるどの文も、`t` の同じ 1 つのありうる分割を表す列を絞っているか、条件が要らないこと（`GoogleSql.Tree.Command.sure`）。 -/
def Done.sureOf (vs : List (String × Option (List String))) (done : List Done) (x : Done) (t : Schema.Table) : Bool :=
  let open_ := (x.visitsTo done (GoogleSql.Tree.current t.table)).filter fun a => !a.2.sure vs a.1 none
  open_.isEmpty || (splitColumns t).any fun cs => open_.all fun a => cs.any fun c => a.2.sure vs a.1 (some c)

/-- 意味: 入力テーブル `t` の宣言から、分割の列が分かること。分割の期限があるか、取り込みの時刻の疑似列がある。ほかでは、`splitColumns` は、ありうる列を並べただけである。 -/
def splitStated (t : Schema.Table) : Bool := match t.expires with
  | .partitions .. => true
  | _ => t.columns.any fun c => c.pseudo && GoogleSql.isIngestionColumn c.name

/-- 意味: 宣言から分割の列が分からない入力テーブル `t` の、条件の要るどの文でもノード `x` が絞っている列の名前。そのどれかが分割の列なら、絞り込みの要求は満たされる。条件の要る文が無ければ空。 -/
def Done.takenAs (vs : List (String × Option (List String))) (done : List Done) (x : Done) (t : Schema.Table) : List String :=
  let open_ := (x.visitsTo done (GoogleSql.Tree.current t.table)).filter fun a => !a.2.sure vs a.1 none
  if splitStated t || open_.isEmpty then [] else ((splitColumns t).filter fun cs => open_.all fun a => cs.any fun c => a.2.sure vs a.1 (some c)).flatten

/-- 意味: ノード `x` の文が、`n` という名前のテーブルかビューを、名前で挙げること。 -/
def Done.names (x : Done) (n : String) : Bool := x.visits.any (·.1 == n)

/-- A view leaves the demand to its readers. A condition around the view is not looked at (as in `addUnfiltered`).

意味: 入力テーブル `t` を、絞り込みの要求を満たすと分からない形で読むノードの一覧 `out` に、次のノード `x` を加えたもの。`x` 自身がそう読むか、`out` のビュー（`done` の論理ビューかマテリアライズドビュー）を読むときに加える。 -/
def addOpen (vs : List (String × Option (List String))) (done : List Done) (t : Schema.Table) (out : List String) (x : Done) : List String :=
  if x.sureOf vs done t && !(out.any fun v => x.names v && done.any fun e => e.passesOn && e.raw.name == v) then out else out ++ [x.raw.name]

/-- 意味: 入力テーブル `t` を、絞り込みの要求を満たすと分からない形で、自分で、またはビューを通して読むか変えるノードの名前。`done` は、依存先が先に並ぶ、変換したすべてのノード。 -/
def openReaders (vs : List (String × Option (List String))) (done : List Done) (t : Schema.Table) : List String := done.foldl (addOpen vs done t) []

/-- 意味: パイプラインのノードが読む、宣言されたテーブルのうち、ノードのテーブルでないもの。`files` は、ファイルから作るテーブル（dbt の seed）で、分割されない。`INFORMATION_SCHEMA` のビューも除く。 -/
def outerTables (files : List String) (done : List Done) : List Schema.Table :=
  let made (n : String) := files.contains n || done.any (·.raw.name == n)
  (done.flatMap (·.tables)).eraseDups.filter fun t => !made (GoogleSql.Tree.current t.table) && !(t.table.splitOn ".").contains "INFORMATION_SCHEMA"

/-- 意味: パイプラインの作らないテーブルの名前と、それを、絞り込みの要求を満たすと分からない形で読むか変えるノードの名前（`openReaders`）の組。 -/
def openTables (files : List String) (done : List Done) : List (String × List String) :=
  let vs := viewColumns done
  (outerTables files done).map fun t => (GoogleSql.Tree.current t.table, openReaders vs done t)

/-- 意味: ノード `x` の前提が挙げる入力テーブル。`opens` は、テーブルと、それを開いて読むノードの組（`openTables`）。絞り込みの要求を満たすと分からない形で読むか変えるもの。ほかのノードが読むビューでは、読むノードの前提が挙げるので、無い。 -/
def openInputs (opens : List (String × List String)) (done : List Done) (x : Done) : List String :=
  if x.isView && done.any (·.names x.raw.name) then [] else
    ((opens.filter (·.2.contains x.raw.name)).map (·.1)).eraseDups

/-- 意味: 宣言から分割の列が分からない入力テーブルを、日付か時刻の列で絞ってだけ読むか変えるとき、その列が分割の列であることについての前提（`columnInputNote`）。ノードごとに 1 つで、テーブルと列を並べる。 -/
def columnPremises (files : List String) (done : List Done) : List (String × String) :=
  let vs := viewColumns done
  (done.map fun x => (x.raw.name, (((outerTables files done).filter fun t => !(x.takenAs vs done t).isEmpty).map fun t =>
    GoogleSql.Tree.columnInput (GoogleSql.Tree.current t.table) (x.takenAs vs done t)).eraseDups)).filterMap fun p => if p.2.isEmpty then none else some (p.1, GoogleSql.Tree.columnInputNote p.2)

/-- 意味: 入力テーブルが、パーティションの条件を求めないことについての前提と、絞っている列が分割の列であることについての前提（`columnPremises`）。どちらもノードごとに 1 つで、テーブルを並べる。宣言には、それを書く所が無い。 -/
def openPremises (files : List String) (done : List Done) : List (String × String) :=
  let opens := openTables files done
  (done.map fun x => (x.raw.name, openInputs opens done x)).filterMap (fun p => if p.2.isEmpty then none else some (p.1, GoogleSql.Tree.openInputNote p.2)) ++ columnPremises files done

/-- 題名: 宣言から分割の列が分からない入力テーブルを、条件の要るどの文でもある列で絞っているノードについては、その列の名前が、前提に挙がる

変数:
* `files` — ファイルから作るテーブルの名前
* `done` — 読み終えたノード
* `x` — その 1 つ
* `t` — パイプラインの作らないテーブルの宣言
* `cs` — ありうる分割の 1 つを表す列の名前。例: `cancelled_on` だけ
* `a` — 条件の要る文と、文に書かれたテーブルの名前 -/
theorem taken_columns_named {files : List String} {done : List Done} {x : Done} (hx : x ∈ done) {t : Schema.Table} (ht : t ∈ outerTables files done) (hs : splitStated t = false)
    {cs : List String} (hc : cs ∈ splitColumns t) {a : String × GoogleSql.Tree.Command}
    (ha : a ∈ (x.visitsTo done (GoogleSql.Tree.current t.table)).filter fun a => !a.2.sure (viewColumns done) a.1 none)
    (h : ((x.visitsTo done (GoogleSql.Tree.current t.table)).filter fun a => !a.2.sure (viewColumns done) a.1 none).all (fun a => cs.any fun c => a.2.sure (viewColumns done) a.1 (some c)) = true) :
    ∃ ts bs, (∀ c ∈ cs, c ∈ bs) ∧ GoogleSql.Tree.columnInput (GoogleSql.Tree.current t.table) bs ∈ ts ∧ (x.raw.name, GoogleSql.Tree.columnInputNote ts) ∈ openPremises files done := by
  have hb : ∀ c ∈ cs, c ∈ x.takenAs (viewColumns done) done t := by
    intro c hm
    have he : ((x.visitsTo done (GoogleSql.Tree.current t.table)).filter fun a => !a.2.sure (viewColumns done) a.1 none).isEmpty = false := by
      cases e : ((x.visitsTo done (GoogleSql.Tree.current t.table)).filter fun a => !a.2.sure (viewColumns done) a.1 none) with
      | nil => rw [e] at ha; cases ha
      | cons => rfl
    unfold Done.takenAs
    simp only [hs, he, Bool.or_self, Bool.false_eq_true, ite_false]
    exact List.mem_flatten.2 ⟨cs, List.mem_filter.2 ⟨hc, h⟩, hm⟩
  obtain ⟨c, hm, -⟩ := List.any_eq_true.1 (List.all_eq_true.1 h a ha)
  have hn : (!(x.takenAs (viewColumns done) done t).isEmpty) = true := by
    cases e : x.takenAs (viewColumns done) done t with
    | nil => have := hb c hm; rw [e] at this; cases this
    | cons => rfl
  have hin := List.mem_eraseDups.2 (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, hn⟩, rfl⟩ :
    GoogleSql.Tree.columnInput (GoogleSql.Tree.current t.table) (x.takenAs (viewColumns done) done t) ∈
      ((outerTables files done).filter fun t => !(x.takenAs (viewColumns done) done t).isEmpty).map fun t => GoogleSql.Tree.columnInput (GoogleSql.Tree.current t.table) (x.takenAs (viewColumns done) done t))
  refine ⟨_, _, hb, hin, List.mem_append_right _ (List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩)⟩
  refine ite_eq_right fun he => ?_
  exact absurd (List.isEmpty_iff.1 he) (List.ne_nil_of_mem hin)

theorem open_added {vs : List (String × Option (List String))} {done a b : List Done} {y : Done} {t : Schema.Table} (e : done = a ++ y :: b)
    (h : (y.sureOf vs done t && !((a.foldl (addOpen vs done t) []).any fun v => y.names v && done.any fun e => e.passesOn && e.raw.name == v)) = false) :
    y.raw.name ∈ openReaders vs done t := by
  have kept : ∀ (l : List Done) (out : List String), y.raw.name ∈ out → y.raw.name ∈ l.foldl (addOpen vs done t) out := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons z l ih => exact fun out h => ih _ (by unfold addOpen; split; exact h; exact List.mem_append_left _ h)
  have step : y.raw.name ∈ addOpen vs done t (a.foldl (addOpen vs done t) []) y := by
    unfold addOpen at h ⊢
    rw [h]
    exact List.mem_append_right _ List.mem_cons_self
  have := kept b _ step
  rw [← List.foldl_cons, ← List.foldl_append, ← e] at this
  exact this

/-- 題名: 絞り込みの要求を満たすと分からない形で入力テーブルを読むビューを、後のノードが読めば、そのノードも、そのように読むものに数える

変数:
* `vs` — ビューと、その列のうち、テーブルの列から計算したもの
* `done` — 読み終えたノード。依存先が先に並ぶ
* `a` — `y` より前のもの
* `y` — ビューを読むノード
* `b` — `y` より後のもの
* `t` — 入力テーブルの宣言
* `v` — ビュー -/
theorem open_through_view {vs : List (String × Option (List String))} {done a b : List Done} {y v : Done} {t : Schema.Table} (e : done = a ++ y :: b) (hv : v ∈ done) (h1 : v.passesOn = true)
    (h2 : v.raw.name ∈ a.foldl (addOpen vs done t) []) (h3 : y.names v.raw.name = true) : y.raw.name ∈ openReaders vs done t := by
  refine open_added e ?_
  rw [Bool.and_eq_false_iff, Bool.not_eq_false']
  exact .inr (List.any_eq_true.2 ⟨_, h2, by rw [h3, Bool.true_and]; exact List.any_eq_true.2 ⟨v, hv, by simp [h1]⟩⟩)

/-- 題名: ノードの前提が挙げない入力テーブルについては、ノードがほかのノードの読むビューであるか、ノードのどの文も、分割の列でありうる同じ 1 つの列を絞っている

変数:
* `files` — ファイルから作るテーブルの名前
* `done` — 読み終えたノード
* `x` — その 1 つ
* `t` — パイプラインの作らないテーブルの宣言 -/
theorem open_inputs_sound {files : List String} {done : List Done} {x : Done} (hx : x ∈ done) {t : Schema.Table} (ht : t ∈ outerTables files done)
    (h : GoogleSql.Tree.current t.table ∉ openInputs (openTables files done) done x) :
    (x.isView = true ∧ ∃ y ∈ done, y.names x.raw.name = true) ∨ x.sureOf (viewColumns done) done t = true := by
  unfold openInputs at h
  split at h
  · rename_i hv
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hv
    exact .inl ⟨h1, List.any_eq_true.1 h2⟩
  refine .inr ?_
  have ho : x.raw.name ∉ openReaders (viewColumns done) done t := fun hc =>
    h (List.mem_eraseDups.2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_map.2 ⟨t, ht, rfl⟩, List.contains_iff_mem.2 hc⟩, rfl⟩))
  obtain ⟨a, b, e⟩ := List.append_of_mem hx
  cases hs : x.sureOf (viewColumns done) done t with
  | true => rfl
  | false => exact absurd (open_added e (by rw [hs, Bool.false_and])) ho

theorem taken_apart {files : List String} {done : List Done} (h : takenFault? files done = none) {d : Done} (hd : d ∈ done) {s : GoogleSql.Tree.Taken} (hs : s ∈ d.assumed) :
    d.makes s.1 = false := by
  have := (Option.or_eq_none_iff.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h d hd) s hs))).1
  cases hm : d.makes s.1 with
  | false => rfl
  | true => simp [hm] at this

/-- **Nothing that a copy takes over is left unsaid**, apart from its partitioning and clustering (`needs_sound`).

題名: LIKE、COPY、CLONE の元のうちスクリプトから見えないものは、同じノードが作るテーブルではなく、制限も、既定の値も、既定の丸め方も引き継がせないと分かっている、パイプラインのほかのノードのテーブルか、それが前提として挙がっているテーブルである

前提は、パイプラインの外のテーブルについてだけ挙げる。プロジェクトから決まることは、前提にしない。分割とクラスタ化に求めることは、`needs_sound` が述べる。パーティションの条件の要求を引き継ぐことは、`taken_filter` が述べる。

述べていないこと: ノードの成果物とスクリプトから読んだこと（`Done.leaves`）が、BigQuery のテーブルのとおりであること。元のテーブルが分割の期限を持つこと（別の検査 `copiedLimit` が断る）と、テーブルの期限。

変数:
* `files` — ファイルから作るテーブルの名前
* `done` — 読み終えたノード
* `d` — その 1 つ。例: `CREATE TABLE t LIKE s` を送るノード
* `s` — 元のテーブルと、新しいテーブルを作る文が既定の丸め方を自分で書くか。文が元の分割とクラスタ化に求めることを挙げる組ではないもの -/
theorem taken_sound {files : List String} {done : List Done} (h : takenFault? files done = none) {d : Done} (hd : d ∈ done) {s : GoogleSql.Tree.Taken} (hs : s ∈ d.assumed) (hn : s.2.2 = []) :
    d.makes s.1 = false ∧ ((∃ e ∈ done, e.makes s.1 = true ∧ ∀ e' ∈ done, e'.handsOn s.1 s.2.1.1 = none) ∨
      ((∀ e ∈ done, e.makes s.1 = false) ∧ (d.raw.name, takenNote s.1 s.2.1.1 s.2.1.2.isSome) ∈ takenPremises done)) := by
  refine ⟨taken_apart h hd hs, ?_⟩
  cases hm : done.any (·.makes s.1) with
  | true =>
    obtain ⟨e, he, hm⟩ := List.any_eq_true.1 hm
    have := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h d hd) s hs
    exact .inl ⟨e, he, hm, List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.map_eq_none_iff.1 this)).2).1⟩
  | false =>
    exact .inr ⟨fun e he => Bool.eq_false_iff.2 (List.any_eq_false.1 hm e he),
      List.mem_flatMap.2 ⟨d, hd, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, by rw [hm, hn]; rfl⟩, rfl⟩)))⟩⟩

/-- **The declared columns that a copy takes over are shown to the user.**

題名: LIKE、COPY、CLONE の元のうち、スクリプトから見えない、宣言されたテーブルは、同じノードが作るものではなく、ほかのノードが作るか、どれかのノードの文が読むか、宣言された列が前提として挙がっている

文が読むテーブルの列は、入力テーブルの一覧に挙がる。

変数:
* `files` — ファイルから作るテーブルの名前
* `done` — 読み終えたノード
* `d` — その 1 つ。例: `CREATE TABLE t LIKE s` を送るノード
* `s` — 元のテーブルと、新しいテーブルを作る文が既定の丸め方を自分で書くか
* `t` — 元のテーブルの宣言 -/
theorem taken_columns {files : List String} {done : List Done} (h : takenFault? files done = none) {d : Done} (hd : d ∈ done) {s : GoogleSql.Tree.Taken} (hs : s ∈ d.assumed) (hn : s.2.2 = [])
    {t : Schema.Table} (ht : t ∈ d.tables) (hk : t.table = s.1) :
    d.makes s.1 = false ∧ ((∃ e ∈ done, e.makes s.1 = true) ∨ (∃ e ∈ done, e.uses t.table = true) ∨ (d.raw.name, takenColumnsNote t) ∈ takenPremises done) := by
  refine ⟨taken_apart h hd hs, ?_⟩
  cases hm : done.any (·.makes s.1) with
  | true => exact .inl (List.any_eq_true.1 hm)
  | false =>
  refine .inr ?_
  cases hu : done.any (·.uses t.table) with
  | true => exact .inl (List.any_eq_true.1 hu)
  | false =>
    have h1 : d.assumed.any (fun s => s.1 == t.table && s.2.2.isEmpty) = true := List.any_eq_true.2 ⟨s, hs, by simp [hk, hn]⟩
    have h2 : done.any (·.makes t.table) = false := by rw [hk, hm]
    exact .inr (List.mem_flatMap.2 ⟨d, hd, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by rw [h1, h2, hu]; rfl⟩, rfl⟩)))⟩)

/-- 題名: LIKE、COPY、CLONE の元が、パーティションの条件を要求する、パイプラインのテーブルなら、そこから作るどの新しいテーブルも、文が要求を FALSE と書いて外していないかぎり、要求を引き継いだままスクリプトの後に残っており、要求が前提として挙がっている

変数:
* `files` — ファイルから作るテーブルの名前
* `done` — 読み終えたノード
* `d` — その 1 つ。例: `CREATE TABLE t COPY s` を送るノード
* `s` — 元のテーブルと、新しいテーブルを作る文が既定の丸め方を自分で書くか -/
theorem taken_filter {files : List String} {done : List Done} (h : takenFault? files done = none) {d : Done} (hd : d ∈ done) {s : GoogleSql.Tree.Taken} (hs : s ∈ d.assumed) (hn : s.2.2 = [])
    (hf : demandsFilter done (done.length + 1) s.1 = true) :
    ∀ n, s.2.1.2 = some n → n ∈ d.takers s.1 ∧ (d.raw.name, GoogleSql.Tree.filterNote n) ∈ takenPremises done := by
  have h1 := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h d hd) s hs))).2).2).2
  refine fun n ho => ⟨?_, List.mem_flatMap.2 ⟨d, hd, List.mem_append_right _ (List.mem_filterMap.2 ⟨s, List.mem_filter.2 ⟨hs, by rw [hn, hf]; rfl⟩, by rw [ho]; rfl⟩)⟩⟩
  simpa [lostFilter?, hn, hf, ho] using h1

/-- 意味: 必要 `x` から、LIKE、COPY、CLONE の引き継ぎを 0 回以上たどって、必要 `y` に及ぶこと。 -/
inductive Follows (done : List Done) (x : String × GoogleSql.Tree.Need) : String × GoogleSql.Tree.Need → Prop where
  | here : Follows done x x
  | next {y z : String × GoogleSql.Tree.Need} (h : Follows done x y) (hz : z ∈ needsOn done y) : Follows done x z

theorem allNeeds_mem {done : List Done} {x : String × GoogleSql.Tree.Need} : ∀ {k R}, x ∈ R → x ∈ allNeeds done k R
  | 0, _, h => h
  | k + 1, R, h => by
    unfold allNeeds
    split
    · exact h
    · exact allNeeds_mem (List.mem_append_left _ h)

/-- **What a statement needs of a partitioning it takes over holds of the table that has it in its own right, over any number of copies.**

題名: 文が、引き継ぐ元の分割とクラスタ化に求めることに、引き継ぎをどれだけたどった先でも、パイプラインのノードのテーブルは反しない。先が、分割を求められる、パイプラインの外のテーブルなら、それが前提として挙がっている

求めることは、ALTER が変える列が使われていないことか、分割されていることである（`GoogleSql.Tree.Need`）。テーブルを作るノードが、分割とクラスタ化を別のテーブルから引き継いでいれば、そのテーブルにも同じことを求め、
それを書いた文か設定までたどる。

述べていないこと: ノードの成果物とスクリプトから読んだこと（`Done.leaves`、`RawNode.layout`）が、BigQuery のテーブルのとおりであること。たどった先が外のテーブルで、ALTER が列を変えるとき、その列が使われていないこと。
これは、その ALTER の前提（`GoogleSql.Tree.alterNote`）が言う。

変数:
* `files` — ファイルから作るテーブルの名前。例: dbt の seed
* `done` — 読み終えたノード
* `d` — その 1 つ。例: `CREATE TABLE t LIKE s; ALTER TABLE t DROP COLUMN a` を送るノード
* `s` — 元のテーブルと、求めることの一覧
* `n` — 求めることの 1 つ。例: 列 `a` が使われていないこと
* `y` — たどった先のテーブルと、そこで求めること -/
theorem needs_sound {files : List String} {done : List Done} (h : takenFault? files done = none) {d : Done} (hd : d ∈ done) {s : GoogleSql.Tree.Taken} (hs : s ∈ d.assumed)
    {n : GoogleSql.Tree.Need} (hn : n ∈ s.2.2) {y : String × GoogleSql.Tree.Need} (hy : Follows done (s.1, n) y) :
    filesBreak files y = false ∧ (∀ e ∈ done, e.breaksNeed y = false) ∧
      ∀ timed, y.2 = .split timed → (∀ e ∈ done, e.makes y.1 = false) → (d.raw.name, splitNote y.1 timed) ∈ takenPremises done := by
  have h1 := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h d hd) s hs))).2).2).1
  unfold unfitText? at h1
  dsimp only at h1
  split at h1
  · cases h1
  rename_i hc
  have hm : y ∈ needsOf done s := by
    induction hy with
    | here => exact allNeeds_mem (List.mem_map_of_mem hn)
    | @next y z _ hz ih =>
      refine Classical.byContradiction fun hz' => hc (List.any_eq_true.2 ⟨y, ih, List.any_eq_true.2 ⟨z, hz, ?_⟩⟩)
      simpa using hz'
  have key := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) y hm
  rw [Bool.or_eq_true, not_or] at key
  refine ⟨Bool.eq_false_iff.2 key.1, fun e he => Bool.eq_false_iff.2 fun hb => key.2 (List.any_eq_true.2 ⟨e, he, hb⟩), fun timed ht hno => ?_⟩
  · refine List.mem_flatMap.2 ⟨d, hd, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, List.mem_filterMap.2 ⟨y, hm, ?_⟩⟩))⟩
    have hf : done.any (·.makes y.1) = false := List.any_eq_false.2 fun e he => by simp [hno e he]
    simp only [ht, hf]
    rfl

/-! ### Putting a run together -/

/-- 意味: 読み終えたノードのうち、文が前提 `ps` のどれかに頼る、論理ビューとマテリアライズドビュー。そのようなビューを読むビューも含む。 -/
def viewsNoting (ps : List String) (done : List Done) : List String := done.foldl (fun vs d =>
  if d.shown && (ps.any d.notes.contains || d.reads.any vs.contains) then vs ++ [d.raw.name] else vs) []

/-- 意味: 契約の述べる処理 `whats` の後の文が、値が既定のタイムゾーンによりうるビュー `view` を読むときの、外部で確認する前提の文。 -/
def viewKeptNote (view : String) (whats : List String) : String :=
  "A statement reads the view " ++ view ++ ", whose value can depend on the default time zone, after outside processing, which is among [" ++ ", ".intercalate whats ++
    "]. Confirm outside that none of it sets @@time_zone."

/-- After a `SET` in the script itself the same reading is refused (`zoneFault?`); what outside processing sets is not known.

意味: 契約の述べる処理の後で、値が既定のタイムゾーンによりうるビューを読むノードについての前提（`viewKeptNote`）。 -/
def viewPremises (done : List Done) : List (String × String) :=
  let vs := viewsNoting GoogleSql.Tree.zonePremises done
  done.flatMap fun d => (vs.filter fun v => d.notes.contains (GoogleSql.Tree.behindOutside v)).map fun v => (d.raw.name, viewKeptNote v d.answered.eraseDups)

/-- 意味: 名前で指定した対象が、論理ビューかマテリアライズドビューで、値が既定のタイムゾーンの設定によりうるか。そのようなビューを読むときも、そうである。 -/
def readInZone (target : String) (done : List Done) : Bool :=
  done.any fun d => d.raw.name == target && d.shown &&
    (GoogleSql.Tree.environmentPremises.any d.notes.contains || d.reads.any (viewsNoting GoogleSql.Tree.environmentPremises done).contains)

/-- 意味: 前までの実行が残した内容を読むノードがあるとき、その内容ごとの前提。順序の決まっていない読み取りには、読むノードごとの前提（`seenNote`）。`drops` は、ツールが、分割かクラスタ化の違う自分のテーブルを、作る前に消すこと。 -/
def earlierPremises (drops : Bool) (done : List Done) : List (String × String) :=
  (done.filter (Adapter.isSeenName ·.raw.name)).map (fun d =>
    let t := Adapter.pastTable d.raw.name
    let split := if drops then (done.find? (·.raw.name == t)).map fun e => let c := e.raw.clauses.trimAscii.toString; if c.isEmpty then "none" else c else none
    (d.raw.name, seenNote d.raw.name t (done.any fun p => p.raw.name == Adapter.pastName t && p.raw.begun) d.raw.mayWrite split (untied (done.map fun d => (d.raw.name, d.raw.declaredDeps)) d.raw.name))) ++
  (done.filter fun d => Adapter.isPastName d.raw.name && !d.raw.unsure).map fun d => (d.raw.name, earlierNote (Adapter.pastTable d.raw.name) d.raw.begun d.raw.mayWrite (d.raw.between.filter fun b => !done.any (·.raw.name == b)))

/-- The translation of a finished run, from the converted nodes `cs`. -/
def assembled (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Progress) (cs : List GoogleSql.Tree.Converted) : Delivered :=
  { framework := i.framework
    target := f.static.tr.name
    nodes := List.zipWith (coreNode sha) p.done cs
    inputs := usedInputs f p.done
    contracts := usedContracts f.contracts p.done
    unusedContracts := f.contracts.filter fun c => !p.done.any (·.calls.contains c.callee)
    constants := ⟨i.schemasConstant, f.static.schemasDigest, i.contracts.map (·.1), i.contracts.map (·.2.2)⟩
    ordering := p.done.flatMap fun d => d.raw.ordering.map (⟨d.raw.name, ·⟩)
    bundle := i.bundle
    settings := GoogleSql.Analyzer.settings
    artifacts := artifactsOf i.read
    exchanges := p.exchanges
    -- What is said of the full-refresh flag of a model outside the closure bears on nothing here (`step_flag_warned`).
    warnings := (f.static.report.reading.warnings.filter fun w =>
        (w.node.isEmpty && !(Adapter.flagCodes.contains w.code && !f.static.tr.closure.contains w.subject) || f.static.tr.closure.contains w.node || (f.static.tr.sources ++ (f.static.sources.map (·.table) ++ (usedInputs f p.done).map (·.table))).contains w.node) &&
          -- A disabled table that an operation of the closure writes is no input: what is said of the rows before the run does not apply.
          !(w.code == "disabled_table_is_input" && (treesOf p.done).leaves.contains w.node)).filterMap (fun w =>
          if (usedInputs f p.done).any (·.table == w.node) then some w else (filterSettled p.done w).map (·.placed f.static.tr.closure)) ++
      (f.static.report.reading.projectInputs.filter fun t =>
        !(usedInputs f p.done).any (·.table == t) && (usedInputs f p.done).any (·.covers t)).map (fun t =>
        ({ code := "wildcard_covers_input", subject := t, node := t
           confirm := "the name of this table of the project (a dbt seed, or a disabled Dataform table), which the closure does not read by its name, matches a wildcard table the closure reads: confirm that the rows of the wildcard table with this table satisfy the stated premises whenever a statement of the closure reads them; between two statements these rows may change" } : Adapter.Warning)) ++
      (writtenByContract f.static.report.reading.writers f.contracts f.static.tr.closure p.done ++ (f.static.content.nodes.filter fun n => !f.static.tr.closure.contains n.name && (usedInputs f p.done).any (·.covers n.name)).map fun n =>
        ({ code := "wildcard_covers_node", subject := n.name, node := n.name
           confirm := "the name of this node of the project, which is outside the dependency closure, matches a wildcard table the closure reads: confirm that the rows of the wildcard table with this table satisfy the stated premises whenever a statement of the closure reads them; between two statements these rows may change" } : Adapter.Warning))
    statementPremises := (p.done.flatMap fun d => (d.notes.filter GoogleSql.Tree.toConfirm).map (d.raw.name, ·)) ++ (takenPremises p.done ++ (textPremises p.done ++ (hookPremises f.static.report.reading.writers f.static.content.nodes f.contracts p.done ++ (keyPremises p.done ++ (earlierPremises f.static.drops p.done ++ viewPremises p.done ++ (openPremises f.static.files p.done ++ (evaluationPremises (usedContracts f.contracts p.done) (cs.map fun x => (x.name, x.stage)) ++
      writtenEvaluations f.contracts (usedContracts f.contracts p.done) (treesOf p.done) (cs.map fun x => (x.name, x.stage)))))))))
    readingPremises := (Adapter.closurePremises f.static.report.reading (p.done.map (·.raw)) (declaresExpiry f.ages (usedInputs f p.done) p.done) ++
        ((GoogleSql.Tree.environmentPremises.filter fun t => p.done.any (·.notes.contains t)) ++
          ((if readInZone f.static.tr.name p.done then [zoneReadingPremise] else []) ++
            if cs.any (fun x => !(pastReads x.stage).isEmpty) then [versionPremise] else []))) ++
      ((p.done.filter fun d => d.shown && !d.source.isRead).map fun d => targetPremise d.raw) ++
      ((if p.done.any (fun d => d.raw.kind != .view && d.source.storesText) then [defaultCollationPremise] else []) ++
        if (droppingNodes f.contracts (treesOf p.done) (cs.map fun x => (x.name, x.stage))).isEmpty then [] else [droppedPremise])
    premiseNodes := Adapter.concernedNodes f.static.report.reading (p.done.map (·.raw)) ++
      (match (cs.filter fun x => !(pastReads x.stage).isEmpty).map (·.name) with
      | [] => []
      | ns => [(versionPremise, ns)]) ++
      match droppingNodes f.contracts (treesOf p.done) (cs.map fun x => (x.name, x.stage)) with
      | [] => []
      | ns => [(droppedPremise, ns)]

    notAnalysed := f.static.tr.outside
    sharedBy := Adapter.writersBeside (f.static.report.reading.writers.map (withDeclaredWrites f.contracts)) f.static.content.nodes f.static.tr.closure (((f.static.sources ++ p.done.flatMap (·.outer)).map fun t => GoogleSql.Tree.current t.table).eraseDups) GoogleSql.Tree.readerName
    fading := p.done.flatMap (·.fading)
    steady := p.done.flatMap fun d => d.raw.beside.filter fun w => d.raw.kind != .operation && (ofStatements d.source && relies d.raw.name d.source w) }

/-- 意味: 変換したノードの、出力の列を断る理由。列そのもの（`columnFault?`）のほか、分割かクラスタ化の句が挙げる列が、句の受け付ける型では、
作成の後のテーブルに無いこと。 -/
def outputFault? (f : Fixed) (x : GoogleSql.Tree.Converted) : Option String :=
  match writtenFault? (f.static.content.nodes.any fun n => n.name == x.name && n.kind == .operation && n.incremental.isNone && x.stage.isView) x.cols with
  | some t => some t
  | none =>
    ((f.static.content.nodes.find? fun n => n.name == x.name).bind fun n =>
      n.layout.find? fun c => !x.cols.any (carries c)).map fun c =>
        layoutText c

theorem outputFault_none {f : Fixed} {x : GoogleSql.Tree.Converted} (h : outputFault? f x = none) : NamesFit (x.cols.map (·.1)) := by
  unfold outputFault? at h
  split at h
  · cases h
  · rename_i h1; exact writtenFault_none h1

/-- 意味: 断られなかったノードのテーブルには、分割とクラスタ化の句が挙げる列が、どれも、句の受け付ける型で在る。 -/
theorem outputFault_types {f : Fixed} {x : GoogleSql.Tree.Converted} (h : outputFault? f x = none) : ∀ c ∈ x.cols, c.2.exists = true := by
  unfold outputFault? at h
  split at h
  · cases h
  · rename_i h1; exact writtenFault_types h1

theorem outputFault_layout {f : Fixed} {x : GoogleSql.Tree.Converted} (h : outputFault? f x = none) {n : RawNode}
    (hn : (f.static.content.nodes.find? fun n => n.name == x.name) = some n) : ∀ c ∈ n.layout, ∃ d ∈ x.cols, carries c d = true := by
  unfold outputFault? at h
  split at h
  · cases h
  · intro c hc
    simp only [hn, Option.bind_some, Option.map_eq_none_iff] at h
    have h1 := List.find?_eq_none.1 h c hc
    cases hq : x.cols.any (carries c) with
    | true =>
      obtain ⟨d, hd, he⟩ := List.any_eq_true.1 hq
      exact ⟨d, hd, he⟩
    | false => exact (h1 (by simp only [hq, Bool.not_false])).elim

/-! ### Materialized views inside the closure

A reader may get rows that BigQuery stored, rows it computes again, or both. Storing changes a NULL array and the FLOAT64 -0.0; the model lets every reading find
either value (`Tree.Stmt.answered`). Beyond that the two are the same only where computing twice gives the same. -/

/-- 意味: 保存した行と計算した行が違いえて、その違いをモデルに書けない型の列を持つマテリアライズドビューを断る文。 -/
def storedDiffers : String :=
  "a materialized view with an array or a FLOAT64 value inside a STRUCT or an array: a stored NULL array is read as an empty one and a stored -0.0 as 0.0, computed ones are not, and an answer can hold rows of both kinds. This is supported for a column that is itself a FLOAT64 value or an array of other values. Make the node a logical view or a table, or leave the column out"

/-- 意味: 現在の日付か時刻を求める関数か、値の決まり方が分からない関数であること。 -/
def uncertain (f : GoogleSql.Core.Fn) : Bool := f.readsClock || f.isOpen

/-- 意味: 依存閉包の中のマテリアライズドビュー `d` を断る理由。`calls` は、外部の処理を呼び出すか、`differs` は、`uncertain` の関数を呼び出すか、`cols` は、列の型。 -/
def cachedReasonOf? (d : Done) (calls differs : Bool) (cols : List SqlType) : Option (String × String) :=
  if !cols.all GoogleSql.Tree.answerable then
    some ("materialized view", storedDiffers)
  else if calls then
    some ("materialized view", "a materialized view that calls an external function: whether a reader gets the stored answer or a new one is not known. Make the node a table")
  else if differs then
    some ("materialized view", "a materialized view that uses the current time, or a function of which only facts are known (a conversion with a time zone written in the call is one): stored and computed rows can differ. Make the node a logical view or a table, or compute the value in the node that reads it")
  else if d.raw.serves != Adapter.Freshness.current then
    some ("materialized view", "a materialized view inside the closure that may answer with older rows (max_staleness, allow_non_incremental_definition): a node that reads it can combine them with present rows, also where every run creates the view again. Drop the option, or make the node a table or a logical view")
  else none

/-- 意味: 依存閉包の中のマテリアライズドビューを断る理由。`q` は、論理ビューを開いた後の問い合わせの計画、`cols` は、その列の型。
分かっている事実だけを述べた関数は、何に依るか（`BuiltinFn.rests`）を問わず、すべて断る。保存した行と計算し直した行が同じであることを、
別の事実から示す必要が無いようにするためである。 -/
def cachedReason? (d : Done) (q : Rel) (cols : List SqlType) : Option (String × String) :=
  cachedReasonOf? d (!q.callees.isEmpty) (q.uses uncertain) cols

/-- 意味: 最後に読む対象のマテリアライズドビューを、列の型 `cols` のために断る理由。 -/
def readingReason? (d : Done) (cols : List SqlType) : Option (String × String) :=
  if d.raw.kind == .materializedView && !cols.all GoogleSql.Tree.answerable then some ("materialized view", storedDiffers) else none

/-- **The plan of a view as its SQL says it**, without the rows that an expiration takes away. What the conversion writes for them reads the clock, or a value of
which nothing is known, but it is no part of the SQL, and it does not make a materialized view uncertain: each reading of the view may lack the
rows that can be gone, or have them. So a reader that gets stored rows, whose base rows were deleted since, and one that gets rows computed again are
both among the results of the model.

意味: ビューの問い合わせの計画 `q` から、期限で行が消えることを書き加える前のもの。書き加えていなければ、`q` のまま。 -/
def Done.asWritten (d : Done) (q : Rel) : Rel := d.plain.getD q

/-- 意味: 後のノードが問い合わせの代わりに読む計画の並び `vs` に、変換したノード `x` を加えたもの。テーブルなら、変わらない。計画は、期限で行が消えることを
書き加える前のもの（`Done.asWritten`）。 -/
def shown (vs : GoogleSql.Core.Views) (x : Done × GoogleSql.Tree.Converted) : GoogleSql.Core.Views :=
  match x.2.stage with
  | .view q _ | .cached q _ => (x.2.name, vs.plan (x.1.asWritten q)) :: vs
  | _ => vs

/-- 意味: ノードを順にたどり、最初に断られるマテリアライズドビューの、名前と理由。 -/
def cachedFaults : GoogleSql.Core.Views → List Done → List GoogleSql.Tree.Converted → Option (String × String × String)
  | vs, d :: ds, x :: xs =>
    match (match x.stage with | .cached q cols => cachedReason? d (vs.plan (d.asWritten q)) cols | .result _ r => readingReason? d r.types | _ => none) with
    | some t => some (x.name, t)
    | none => cachedFaults (shown vs (d, x)) ds xs
  | _, _, _ => none

theorem callees_plan {vs : GoogleSql.Core.Views} {us : GoogleSql.Core.ViewMarks} (h : vs.Marked (fun q => !q.callees.isEmpty) us) (q : Rel) :
    (!(vs.plan q).callees.isEmpty) = q.marked us (!q.callees.isEmpty) := by
  have e : ∀ q : Rel, (!q.callees.isEmpty) = true ↔ q.callees ≠ [] := fun q => by simp
  refine Bool.eq_iff_iff.2 ((e _).trans ((Rel.callees_inline q _).trans (.trans ?_ (Rel.marked_iff h q).symm)))
  simp only [e]

/-- 意味: `cachedFaults` と同じ答えを、どのビューも 1 回だけ調べて求めたもの。`cs` と `us` は、前のビューが、外部の処理を呼び出すかと、`uncertain` の関数を呼び出すか。 -/
def cachedFaultsBy : GoogleSql.Core.ViewMarks → GoogleSql.Core.ViewMarks → List Done → List GoogleSql.Tree.Converted → Option (String × String × String)
  | cs, us, d :: ds, x :: xs =>
    let calls := fun q : Rel => (d.asWritten q).marked cs (!(d.asWritten q).callees.isEmpty)
    let differs := fun q : Rel => (d.asWritten q).usesOver uncertain us
    match (match x.stage with | .cached q cols => cachedReasonOf? d (calls q) (differs q) cols | .result _ r => readingReason? d r.types | _ => none) with
    | some t => some (x.name, t)
    | none => match x.stage with
      | .view q _ | .cached q _ => cachedFaultsBy ((x.name, calls q) :: cs) ((x.name, differs q) :: us) ds xs
      | _ => cachedFaultsBy cs us ds xs
  | _, _, _, _ => none

/-- 題名: どのビューも 1 回だけ調べて求めた、断るマテリアライズドビューは、定義どおりのものと同じである -/
theorem cachedFaultsBy_eq : ∀ (ds : List Done) (xs : List GoogleSql.Tree.Converted) {vs : GoogleSql.Core.Views} {cs us : GoogleSql.Core.ViewMarks},
    vs.Marked (fun q => !q.callees.isEmpty) cs → vs.Marked (Rel.uses uncertain) us → cachedFaultsBy cs us ds xs = cachedFaults vs ds xs
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl
  | d :: ds, x :: xs, vs, cs, us, h1, h2 => by
    have e1 := fun q : Rel => callees_plan h1 (d.asWritten q)
    have e2 := fun q : Rel => Rel.uses_plan h2 (d.asWritten q)
    unfold cachedFaultsBy cachedFaults shown
    simp only [← e1, ← e2, cachedReason?]
    cases x.stage with
    | view q _ | cached q _ => simp only [cachedFaultsBy_eq ds xs (h1.cons x.name rfl) (h2.cons x.name rfl)]
    | _ => simp only [cachedFaultsBy_eq ds xs h1 h2]

/-! ### A target that may answer with older rows

A goal speaks of one content of every table. An answer that mixes contents of different moments is covered only if some admissible input yields
it: always, if the view rests on external inputs alone (whatever they contributed is an input), and if it rests on one table of the pipeline whose every
content was left by a complete run. -/

/-- 意味: 名前 `reads` のうちのビューを、それが読むものに開いた、もとのテーブルの名前。`m` は、前のノードのビューについて求めたもの。 -/
def opened (m : List (String × List String)) (reads : List String) : List String := (reads.flatMap fun n => (m.lookup n).getD [n]).eraseDups

/-- 意味: ノードの並びのビューごとの、もとのテーブルの名前。 -/
def viewBases (done : List Done) : List (String × List String) :=
  done.foldl (fun m d => if d.source.isView || d.source.isCached then (d.raw.name, opened m d.reads) :: m else m) []

/-- Batches of a `microbatch` model are written one after another, and SQL beside the query writes more than once. How a program or an operation
writes its table is not known here.

意味: ノードのテーブルを、1 回の実行が 1 つの文で書くこと。そのとき、どの時点の内容も、最後まで終わった 1 回の実行が残したものである。 -/
def writtenOnce (n : RawNode) : Bool :=
  n.runs.onlyMain && match n.incremental with
    | none => n.kind == .table && n.external.isNone
    | some inc => match inc.statement with
      | .dbt u => u.declarations.isEmpty
      | .unknown _ => false
      | _ => true

/-- 意味: 古い行を返してよいと宣言された対象のマテリアライズドビュー `d` が、もとのテーブルの、どの時点の内容の組み合わせで答えても、前提を満たすある
入力での結果であると言えるか。もとのテーブルが外部の入力だけ（操作が書くものは含まない）か、分割されていないビューの、1 回で書かれるただ 1 つのテーブルであるとき。 -/
def staleCovered (done : List Done) (d : Done) : Bool :=
  let bases := opened (viewBases done) d.reads
  ((done.all fun b => !bases.contains b.raw.name) && !bases.any (treesOf done).leaves.contains) ||
    (d.raw.serves == .older && done.any fun b => bases == [b.raw.name] && writtenOnce b.raw)

/-- 意味: 古い行を返してよい対象のマテリアライズドビューのうち、断るもの。 -/
def staleFault? (done : List Done) : Option Done :=
  done.find? fun d => d.raw.serves != .current && !d.source.isCached && !staleCovered done d

/-- dbt replaces a materialized view through relations named `<view>__dbt_tmp` and `<view>__dbt_backup`, and drops what it finds there.

意味: マテリアライズドビューがあるために変換を断る理由。ノードの名前、特徴、文。`inputs` は、外部の入力テーブルの名前。 -/
def cachedFault? (inputs : List String) (done : List Done) (cs : List GoogleSql.Tree.Converted) : Option (String × String × String) :=
  let names := inputs ++ done.map (·.raw.name)
  match done.findSome? fun d =>
      if d.raw.kind == .materializedView then
        (names.find? fun m => m = d.raw.name ++ "__dbt_tmp" || m = d.raw.name ++ "__dbt_backup").map (d.raw.name, ·)
      else none with
  | some (n, m) => some (n, "materialized view", "the pipeline has a table " ++ m ++ ", a name that dbt uses and drops when it replaces this materialized view. Rename that table")
  | none =>
    match staleFault? done with
    | some d => some (d.raw.name, "materialized view", "a materialized view that may answer with older rows (max_staleness, allow_non_incremental_definition) and rests on tables of the pipeline: an answer can combine contents of different moments that no single run leaves, and a requirement of it speaks of one run. Supported are such a view over external inputs only, and an unpartitioned one over a single table that a run writes with one statement. Drop the option, or make the node a table or a logical view")
    | none => cachedFaultsBy [] [] done cs

theorem cachedReason?_none {d : Done} {q : Rel} {cols : List SqlType} (h : cachedReason? d q cols = none) :
    cols.all GoogleSql.Tree.answerable = true ∧ q.callees = [] ∧ (q.uses fun f => f.readsClock || f.isOpen) = false ∧ d.raw.serves = .current := by
  unfold cachedReason? cachedReasonOf? at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  rename_i h4
  exact ⟨by simpa using h1, by simpa using h2, show q.uses uncertain = false by simpa using h3, by simpa using h4⟩

theorem cachedFaults_none : ∀ {ds : List Done} {xs : List GoogleSql.Tree.Converted} {k : Nat} {vs : GoogleSql.Core.Views} {d : Done} {x : GoogleSql.Tree.Converted}
    {q : Rel} {cols : List SqlType}, cachedFaults vs ds xs = none → ds[k]? = some d → xs[k]? = some x → x.stage = .cached q cols →
    cachedReason? d ((((ds.zip xs).take k).foldl shown vs).plan (d.asWritten q)) cols = none
  | [], _, _, _, _, _, _, _, _, hd, _, _ => by simp at hd
  | _ :: _, [], _, _, _, _, _, _, _, _, hx, _ => by simp at hx
  | d' :: ds, x' :: xs, 0, vs, d, x, q, cols, h, hd, hx, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hx
    subst hd; subst hx
    simp only [cachedFaults, hs] at h
    split at h
    · cases h
    · rename_i h1; exact h1
  | d' :: ds, x' :: xs, k + 1, vs, d, x, q, cols, h, hd, hx, hs => by
    simp only [cachedFaults] at h
    split at h
    · cases h
    · simp only [List.zip_cons_cons, List.take_succ_cons, List.foldl_cons]
      exact cachedFaults_none h (by simpa using hd) (by simpa using hx) hs

theorem cachedFaults_reading : ∀ {ds : List Done} {xs : List GoogleSql.Tree.Converted} {k : Nat} {vs : GoogleSql.Core.Views} {d : Done} {x : GoogleSql.Tree.Converted}
    {q : Rel} {r : GoogleSql.Core.Delivery}, cachedFaults vs ds xs = none → ds[k]? = some d → xs[k]? = some x → x.stage = .result q r →
    readingReason? d r.types = none
  | [], _, _, _, _, _, _, _, _, hd, _, _ => by simp at hd
  | _ :: _, [], _, _, _, _, _, _, _, _, hx, _ => by simp at hx
  | d' :: ds, x' :: xs, 0, vs, d, x, q, r, h, hd, hx, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hx
    subst hd; subst hx
    simp only [cachedFaults, hs] at h
    split at h
    · cases h
    · rename_i h1; exact h1
  | d' :: ds, x' :: xs, k + 1, vs, d, x, q, r, h, hd, hx, hs => by
    simp only [cachedFaults] at h
    split at h
    · cases h
    · exact cachedFaults_reading h (by simpa using hd) (by simpa using hx) hs

/-- 題名: 変換が断られなかった対象のマテリアライズドビューの列は、保存した値と計算した値の違いをモデルに書ける型である

そのような違いは、NULL の配列と空の配列、FLOAT64 の -0.0 と 0.0 である。行を読んだときの値は、どちらでもよいものとしてモデルに載る（`Tree.eitherCol_ev`）。断られるのは、STRUCT か配列の中に、配列か FLOAT64 の値がある列である。

述べていないこと: BigQuery が保存した行と計算した行が、ほかの点でも同じであること。

変数:
* `inputs` — 外部の入力テーブルの名前
* `done` — 読み終えたノードの並び
* `cs` — その変換の並び
* `k` — 並びの中の位置
* `d`、`x` — その位置のノードと、その変換
* `q`、`r` — 対象の問い合わせの計画と、結果の行の渡し方 -/
theorem cachedFault?_reading {inputs : List String} {done : List Done} {cs : List GoogleSql.Tree.Converted} (h : cachedFault? inputs done cs = none)
    {k : Nat} {d : Done} {x : GoogleSql.Tree.Converted} {q : Rel} {r : GoogleSql.Core.Delivery} (hd : done[k]? = some d) (hx : cs[k]? = some x)
    (hs : x.stage = .result q r) (hk : d.raw.kind = .materializedView) : r.types.all GoogleSql.Tree.answerable = true := by
  unfold cachedFault? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · have h1 := cachedFaults_reading ((cachedFaultsBy_eq _ _ .nil .nil).symm.trans h) hd hx hs
      simpa [readingReason?, hk] using h1

/-- 題名: 変換が断られなかった依存閉包の中のマテリアライズドビューは、STRUCT や配列の中に配列か FLOAT64 の値がある列を持たず、外部の処理も、時刻も、事実だけが分かっている関数も使わず、古い行を返してよいという宣言を持たない

時刻と、事実だけが分かっている関数については、期限で行が消えることや、保存した値と計算した値の違いを変換が書き加える前の問い合わせ（`Done.asWritten`）について述べる。期限のあるテーブルを読むマテリアライズドビューでは、
消えうる行が、読む場所ごとに欠けていてもよく、残っていてもよい。

述べていないこと: そのようなマテリアライズドビューについて、BigQuery が保存した行と計算した行が、NULL の配列と FLOAT64 の -0.0 のほかは同じであること。

変数:
* `inputs` — 外部の入力テーブルの名前
* `done` — 読み終えたノードの並び
* `cs` — その変換の並び
* `k` — 並びの中の位置
* `d`、`x` — その位置のノードと、その変換
* `q`、`cols` — マテリアライズドビューの問い合わせの計画と、列の型 -/
theorem cachedFault?_sound {inputs : List String} {done : List Done} {cs : List GoogleSql.Tree.Converted} (h : cachedFault? inputs done cs = none)
    {k : Nat} {d : Done} {x : GoogleSql.Tree.Converted} {q : Rel} {cols : List SqlType} (hd : done[k]? = some d) (hx : cs[k]? = some x)
    (hs : x.stage = .cached q cols) :
    cols.all GoogleSql.Tree.answerable = true ∧ ((((done.zip cs).take k).foldl shown []).plan (d.asWritten q)).callees = [] ∧
      (((((done.zip cs).take k).foldl shown []).plan (d.asWritten q)).uses fun f => f.readsClock || f.isOpen) = false ∧ d.raw.serves = .current := by
  unfold cachedFault? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact cachedReason?_none (cachedFaults_none ((cachedFaultsBy_eq _ _ .nil .nil).symm.trans h) hd hx hs)

/-- 題名: 変換が断られなかった、古い行を返してよい対象のマテリアライズドビューは、どのノードも作らず、どの操作も書かない、外部の入力テーブルだけにもとづくか、分割されておらず、1 回の実行が 1 つの文で書くただ 1 つのテーブルにもとづく

述べていないこと: BigQuery の答えが、公式文書の述べる範囲に収まること。

変数:
* `inputs` — 外部の入力テーブルの名前
* `done` — 読み終えたノードの並び
* `cs` — その変換の並び
* `d` — 対象のマテリアライズドビュー
* `b` — もとのテーブルを作るノード
* `t` — もとのテーブルの名前 -/
theorem cachedFault?_stale {inputs : List String} {done : List Done} {cs : List GoogleSql.Tree.Converted} (h : cachedFault? inputs done cs = none)
    {d : Done} (hd : d ∈ done) (ho : d.raw.serves ≠ .current) (hc : d.source.isCached = false) :
    ((∀ b ∈ done, b.raw.name ∉ opened (viewBases done) d.reads) ∧ ∀ t ∈ opened (viewBases done) d.reads, t ∉ (treesOf done).leaves) ∨
      (d.raw.serves = .older ∧ ∃ b ∈ done, opened (viewBases done) d.reads = [b.raw.name] ∧ writtenOnce b.raw = true) := by
  unfold cachedFault? at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hf
      have h1 := List.find?_eq_none.1 hf d hd
      simp only [hc, Bool.not_false, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq, ho, not_false_eq_true, true_and, Bool.not_eq_true',
        Bool.not_eq_false] at h1
      unfold staleCovered at h1
      simpa using h1

/-- **A view that depends on the default time zone is read behind no `SET @@time_zone`.** The query of a view runs as a part of the statement that reads it. The documents
do not say whether it then uses the zone that the script set.

意味: 値が既定のタイムゾーンによりうるビューを、`SET @@time_zone` の後の文で読むノードを断る理由（ノード、見出し、文）。無ければ「なし」。文の文字列ではなく、文の前に
見えるもの（`Scope.zone`）から決まる。`EXECUTE IMMEDIATE` が計算した文字列の `SET` も数える。
ビューのノード自身のスクリプトが、値が既定のタイムゾーンによりうる文の前にタイムゾーンを決めるときも、断る。ビューの問い合わせは、読む側の文の一部として動くので、その `SET` は及ばない。 -/
def zoneFault? (done : List Done) : Option (String × String × String) :=
  match done.find? fun d => d.shown && d.notes.contains GoogleSql.Tree.zoneAsked with
  | some d => some (d.raw.name, "SQL", "the SQL of this view sets @@time_zone before a query whose value depends on the default time zone. A view is computed by the statement that reads it, so that zone does not hold there. Write the time zone in every constant with a time, and in every conversion, in place of the SET")
  | none =>
    let vs := viewsNoting [GoogleSql.Tree.zonePremise] done
    let read (d : Done) : Option String := vs.find? fun v => d.notes.contains (GoogleSql.Tree.underZone v)
    (done.find? fun d => (read d).isSome).map fun d =>
      (d.raw.name, "SQL", "the script sets @@time_zone and then reads the view " ++ (read d).getD "" ++
        ", whose value depends on the default time zone: in its query, in a function that it calls, or in a view that it reads. The documents do not say whether a view uses the time zone that the script sets. Write the time zone in every constant with a time, and in a logical view, or in the body of the function, in every conversion. A materialized view is refused with a conversion that names a zone: let it keep the TIMESTAMP and compute the value in the statement that reads it, or make it a logical view")

/-- 意味: 関数の値が、文の実行が始まる時刻によりうること。値を定めきっていない関数では、分かっている事実がそう述べること（年を書かない `CAST … FORMAT` など）。 -/
def atMoment : GoogleSql.Core.Fn → Bool
  | .builtin b => b.restsOn.any (·.1 == .moment)
  | f => f.readsClock

/-- 意味: 読み終えたノードのうちのビューごとの、値が実行の時刻によりうるか。読んでいるビューの分も含む。どのビューも 1 回だけ調べる。`us` は、前のビューについての答え。 -/
def momentViews : GoogleSql.Core.ViewMarks → List Done → List GoogleSql.Tree.Converted → GoogleSql.Core.ViewMarks
  | us, d :: ds, x :: xs => match x.stage with
    | .view q _ | .cached q _ => momentViews ((x.name, (d.asWritten q).usesOver atMoment us) :: us) ds xs
    | _ => momentViews us ds xs
  | us, _, _ => us

/-- **A view that uses the current time is read in no transaction.** In a transaction CURRENT_TIMESTAMP gives the time at which the transaction began and CURRENT_DATETIME
the time at which the statement begins (`GoogleSql.Tree.NowKind`), and what a view uses is not seen where the script is read.

意味: 現在の時刻を使うビューを読むノードのうち、SQL がトランザクションを開くものを断る理由（ノード、見出し、文）。時刻を使うかは、ビューの SQL の文字列ではなく、変換した計画が
述べる（`momentViews`）。無ければ「なし」。`cs` は、変換したノード。 -/
def clockFault? (done : List Done) (cs : List GoogleSql.Tree.Converted) : Option (String × String × String) :=
  let vs := (momentViews [] done cs).filterMap fun x => if x.2 then some x.1 else none
  (done.find? fun d => d.notes.contains GoogleSql.Tree.transactionNote && d.reads.any vs.contains).map fun d =>
    (d.raw.name, "SQL", "the script opens a transaction and reads the view " ++ ((d.reads.find? vs.contains).getD "") ++
      ", whose query may use the current time. In a transaction some functions give the time at which it began and others the time at which the statement begins; compute the time in the script, or read the view outside the transaction")

/-- 意味: スクリプトがビューを読むために、変換を断る理由。無ければ「なし」。 -/
def viewFault? (done : List Done) (cs : List GoogleSql.Tree.Converted) : Option (String × String × String) := (zoneFault? done).or (clockFault? done cs)

/-! ### Tables written beside the pipeline's own

A statement around the query of a node can write a table that no node makes (`Adapter.RawNode.beside`), a log for example. The statements of that node see
what it wrote, if no other entry of the project writes the table; where the table is declared with an expiration, less the rows that can have gone (`Script.changing`). If another entry writes it (`Adapter.RawNode.shared`), every statement that changes the table works on a copy of the rows found at that moment
(`GoogleSql.Tree.onCopies`), and every reading of the table finds any rows of the declared columns. No other node may read the table without writing it, and several nodes of the closure
may write it only if none leaves a content of its own to the statements after it: a statement that makes the table does. One that does nothing but create the table where it is missing, and does not read it,
stands beside every other one: that the table is there before the run, with the declared columns, is among the premises about the statements of every node that writes or creates it
(`GoogleSql.Tree.ScopeTable.thereNotes`, `Translate.step_there`). It is no hypothesis of a goal, unless a statement reads rows of the table. -/

/-- 意味: ノード `d` のどの場合のどの文も、テーブル `w` の新しい内容を、後の文に渡さないこと。`w` の行を変える文は、写しだけを変える。 -/
def Done.leavesOpen (d : Done) (w : String) : Bool := (versionsLeft d.raw.name d.source w).isEmpty

/-- 意味: ノードの文が、テーブル `w` も、その写しも変えず、`w` を読まないこと。前後の文が `w` を名指しするなら、残るのは、在るテーブルをそのままにする `CREATE TABLE IF NOT EXISTS` だけである。 -/
def CoreNode.leavesAlone (n : CoreNode) (w : String) : Bool :=
  (versionsLeft n.name n.source w).isEmpty && (versionsLeft n.name n.source (GoogleSql.Tree.copyName w)).isEmpty && !n.uses w

/-- 意味: ノード `d` の文が、テーブル `w` も、その写しも変えず、`w` を読まないこと（`CoreNode.leavesAlone`）。 -/
def Done.leavesAlone (d : Done) (w : String) : Bool :=
  (versionsLeft d.raw.name d.source w).isEmpty && (versionsLeft d.raw.name d.source (GoogleSql.Tree.copyName w)).isEmpty && !d.uses w

/-- 意味: ノード `d` のどのスクリプトの後にも、テーブル `t` が、宣言された列と制限のまま残り、列に既定の値が付いていないこと。 -/
def Done.keepsBeside (d : Done) (t : GoogleSql.Tree.ScopeTable) : Bool :=
  let left := d.leaves.filter (·.name == t.name)
  left.length == (d.leaves.filter (·.name == d.raw.name)).length && left.all fun u => u.cols == t.cols && u.limits == t.limits && (t.difference u).isNone

/-- 意味: ノード `d` の前後の文が書くほかのテーブル `w` のために、変換を断る理由。`all` は、終わったノードのすべて。
自分だけが書くことによるなら（`relies`）、閉包の外も含めて、プロジェクトのほかのどの要素も、それを書かないことを求める（`Adapter.RawNode.shared`）。 -/
def besideText? (all : List Done) (d : Done) (w : String) : Option String :=
  let others := all.filter fun e => e.raw.name != d.raw.name
  if (treesOf all).names.contains w then some "which is a name of a node's own"
  else match others.find? fun e => e.makes w && !e.raw.beside.contains w with
  | some e => some ("which " ++ e.raw.name ++ " makes")
  | none =>
  match others.find? fun e => e.uses w && !e.raw.beside.contains w with
  | some e => some ("which " ++ e.raw.name ++ " reads: what it finds there depends on the write. Make the table a node of the project")
  | none =>
  match (all.flatMap fun e => e.tables.filter fun t => e.reads.contains t.table).find? (·.covers w) with
  | some t => some ("whose name matches the wildcard table " ++ t.table ++ ", which the pipeline reads")
  | none =>
  match others.find? fun e => e.raw.beside.contains w && !(e.leavesOpen w && d.leavesOpen w || d.leavesAlone w || e.leavesAlone w) with
  | some e => some ("which " ++ e.raw.name ++ " writes or creates too. That is supported where both nodes only change its rows (INSERT, UPDATE, DELETE, MERGE), or where one of them does nothing with it but create it if it is missing (CREATE TABLE IF NOT EXISTS) and does not read it; it is not supported where one of them gives the table a new content (CREATE OR REPLACE TABLE, or a TRUNCATE TABLE that its later statements rely on). Make it once, outside these nodes, and declare it")
  | none =>
  if relies d.raw.name d.source w && d.raw.shared.contains w then
    some ("which it gives a new content (CREATE OR REPLACE TABLE, or TRUNCATE TABLE) and reads after that, while others (entries of the project, or whoever calls a procedure that it makes, also one that this node makes) write it too, create it where it is missing, or name it in a place that Flowtract cannot tell from a write: " ++
      shownNames (((d.raw.sharedBy.lookup w).getD []).filter (· != d.raw.name)) ++ ". The rows found need not be those this node left. Make the table once, outside the nodes that write it, and declare it")
  else if d.raw.unlike.contains w then
    some "which another entry of the project replaces with another partitioning or clustering: BigQuery refuses to replace a table with one that is partitioned or clustered in another way, so one of the two fails. Write the same PARTITION BY and CLUSTER BY in both"
  else match d.tables.find? (·.table == w) with
  | none => none
  | some t =>
    if ((besideTables d.raw [t]).any fun s => !d.keepsBeside s) then some "which is dropped or gets other columns, limits or default values, so that the next run does not find the declared table"
    else none

/-- 意味: ほかの要素も書くテーブルについて、実行の間に、書いたノードのほかに誰も変えないことに、どれかのノードの翻訳がよる（`relies`）ために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。 -/
def looseFault? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => (d.raw.shared.find? fun w => done.any fun e => e.raw.beside.contains w && relies e.raw.name e.source w).map fun w =>
    (d.raw.name, "SQL", "a statement around the query writes " ++ w ++ ", which others (entries of the project, or whoever calls a procedure that it makes) write too, and " ++
      shownNames ((done.filter fun e => e.raw.beside.contains w && relies e.raw.name e.source w).map (·.raw.name)) ++
      " reads it after writing it: the rows found then need not be those it left. Write the table in one node only, or read it in a node that runs after all that write it")

/-- 意味: 前後の文が書くほかのテーブルのために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。 -/
def besideFault? (done : List Done) : Option (String × String × String) :=
  (done.findSome? fun d => d.raw.beside.findSome? fun w => (besideText? done d w).map fun why =>
    (d.raw.name, "SQL", "a statement around the query writes " ++ w ++ ", " ++ why)).or (looseFault? done)

/-- 題名: ほかの要素も書くテーブルについて、ほかに誰も変えないことに、どのノードの翻訳もよらない

変数:
* `done` — 読み終えたノード
* `d` — そのテーブルを書くノード。`e`: ほかの、または同じノード
* `w` — そのテーブル。例: `p.log.runs` -/
theorem besideFault_loose {done : List Done} (h : besideFault? done = none) {d e : Done} (hd : d ∈ done) (he : e ∈ done) {w : String} (hw : w ∈ d.raw.shared) (hb : w ∈ e.raw.beside) :
    relies e.raw.name e.source w = false := by
  have h1 := List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).2 d hd
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) w hw
  simp only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, not_exists, not_and, Bool.not_eq_true] at this
  exact this e he hb

/-- 題名: 前後の文が書くほかのテーブルは、パイプラインのどの処理の名前でもなく、それを書かないほかのノードは、読みも作りもしない

変数:
* `done` — 読み終えたノード
* `d` — 前後に文を送るノード
* `w` — その文が書くテーブル。例: `p.log.audit`
* `e` — ほかのノード -/
theorem besideFault_none {done : List Done} (h : besideFault? done = none) {d : Done} (hd : d ∈ done) {w : String} (hw : w ∈ d.raw.beside) :
    w ∉ (treesOf done).names ∧ ∀ e ∈ done, e.raw.name ≠ d.raw.name → w ∉ e.raw.beside → e.uses w = false ∧ e.makes w = false := by
  have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).1 d hd) w hw
  rw [Option.map_eq_none_iff] at h1
  unfold besideText? at h1
  dsimp only at h1
  split at h1
  · cases h1
  · rename_i hn
    refine ⟨by simpa using hn, fun e he hne hb => ?_⟩
    have ho : e ∈ done.filter fun e => e.raw.name != d.raw.name := List.mem_filter.2 ⟨he, by simpa using hne⟩
    split at h1
    · cases h1
    · rename_i h2
      split at h1
      · cases h1
      · rename_i h3
        have h2 := List.find?_eq_none.1 h2 e ho
        have h3 := List.find?_eq_none.1 h3 e ho
        have hb : e.raw.beside.contains w = false := by simpa using hb
        simp only [hb, Bool.not_false, Bool.and_true, Bool.not_eq_true] at h2 h3
        exact ⟨h3, h2⟩

/-- **Of two nodes that name one table beside their own in what they write, none hands a content of it on, or one of them neither changes nor reads it.** In the first case each statement
that changes it works on a copy of its own.

題名: 2 つのノードが同じほかのテーブルを書くか作るときは、どちらのどの文も、そのテーブルの新しい内容を後の文に渡さないか、どちらかは、それを変えも読みもしない

変数:
* `done` — 読み終えたノード
* `d`、`e` — 同じテーブルを書く 2 つのノード
* `w` — そのテーブル。例: `p.log.runs` -/
theorem besideFault_open {done : List Done} (h : besideFault? done = none) {d e : Done} (hd : d ∈ done) (he : e ∈ done) (hne : e.raw.name ≠ d.raw.name)
    {w : String} (hw : w ∈ d.raw.beside) (hw' : w ∈ e.raw.beside) :
    (d.leavesOpen w = true ∧ e.leavesOpen w = true) ∨ d.leavesAlone w = true ∨ e.leavesAlone w = true := by
  have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).1 d hd) w hw
  rw [Option.map_eq_none_iff] at h1
  unfold besideText? at h1
  dsimp only at h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  · rename_i h2
    have h2 := List.find?_eq_none.1 h2 e (List.mem_filter.2 ⟨he, by simpa using hne⟩)
    simp only [List.contains_iff_mem.2 hw', Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true] at h2
    exact h2.elim (·.imp And.symm .inl) fun h => .inr (.inr h)

/-- **A node that finds what it wrote beside its own table is the only entry of the project that writes it**, as far as the texts of the artifact show
(`Adapter.looked_entries`). And no other entry replaces a table of this node with another layout.

題名: 自分の書いたほかのテーブルの内容を後で読むノードがあれば、プロジェクトのほかの要素が書くテーブルに、それは無い。分割とクラスタ化の違う作り直しのあるテーブルも無い

述べていないこと: 文字列から見つけられない書き込み（EXECUTE IMMEDIATE、手続きの中の文）、ほかのプロジェクトや手作業の書き込み。外部で確認する前提にする（`aloneText`）。

変数:
* `done` — 読み終えたノード
* `d` — 前後に文を送るノード
* `w` — その文が書くテーブル。例: `p.log.seq` -/
theorem besideFault_alone {done : List Done} (h : besideFault? done = none) {d : Done} (hd : d ∈ done) {w : String} (hw : w ∈ d.raw.beside) :
    (relies d.raw.name d.source w = true → w ∉ d.raw.shared) ∧ w ∉ d.raw.unlike := by
  have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).1 d hd) w hw
  rw [Option.map_eq_none_iff] at h1
  unfold besideText? at h1
  dsimp only at h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  split at h1
  · cases h1
  · rename_i h2 h3
    exact ⟨fun hr hs => h2 (by rw [hr, List.contains_iff_mem.2 hs]; rfl), fun hs => h3 (List.contains_iff_mem.2 hs)⟩

/-- 意味: ノードを作る実行で、ツールが自分のテーブルを作る文より前には、何も送らないこと。そのとき、自分のテーブルについて最初に求めるのは、その文である。 -/
def Done.opens (d : Done) : Bool := [Adapter.RunPath.create, .refresh].all fun p => match (d.raw.runs.on p).flatten with
  | .main :: _ => true
  | _ => false

/-- 意味: ノードのスクリプトが、始まるときに在るテーブルについて求める、分割とクラスタ化。CREATE OR REPLACE TABLE が置き換えるテーブルのもの（`Done.replaced`）と、前の内容を
持ち越すノードでは、更新の文を読むときに在るとした、自分のテーブルのもの。後の方は、スクリプトの後に見える自分のテーブルの、分かっているもののすべてで、どれも同じでなければならない。
`target` は、対象の名前、`drops` は、ツールが、分割かクラスタ化の違う自分のテーブルを、作る前に消すこと（dbt）。そのとき、ツールが自分のテーブルを作る文は、何も求めない。ツールが消すのは前のフックの後なので、
その前に何かを送るノード（`Done.opens`）では、自分のテーブルについて求めるものも、すべて残す。 -/
def Done.expects (drops : Bool) (d : Done) : List (String × Option GoogleSql.Tree.SplitForm) :=
  (d.replaced.filter fun r => !(drops && d.opens && r.1 == d.raw.name)) ++
    if d.source.isUpdate then (d.leaves.filter fun t => t.name == d.raw.name && t.split.isSome).map fun t => (t.name, t.form) else []

/-- A node that only says `CREATE TABLE IF NOT EXISTS` beside its query has the premise that this table is there before the run (`GoogleSql.Tree.ScopeTable.thereNotes`), so it leaves what it finds.

意味: ノード `d` のスクリプトの後に見えるテーブル `t` が、前後の文の書くほかのテーブルで、始まるときに在ったまま、行も作り方も変えていないものであること。 -/
def Done.passes (d : Done) (t : GoogleSql.Tree.ScopeTable) : Bool := !t.made && d.raw.beside.contains t.name && d.leavesAlone t.name

/-- **The next run finds what this one leaves.** `CREATE OR REPLACE TABLE t … PARTITION BY a; DROP TABLE t; CREATE TABLE t … PARTITION BY b` succeeds once and fails in the
next run, whose first statement replaces a table partitioned by `b`. The second table may as well be left by another operation. A table with a partitioning that can differ
from run to run, copied by another node, makes the copy differ too; so such a copy is refused as well.

意味: 1 回の実行が残すテーブルの分割とクラスタ化が、次の実行のどれかの文が求めるものと違うか、実行ごとに違いうるために、変換を断る理由（ノード、見出し、文）。残すのが、求めるノードとは別の
ノードでもよい。始まるときに在るテーブルの分割とクラスタ化が、求めるとおりであることを、求めるノードが前提に挙げている（`replaceableText`）なら、見つけたテーブルをそのままにするだけのノード（`Done.passes`）は、残すものに数えない。テーブルの名前は、大文字と小文字を区別しないデータセットもあるので、区別せずに比べる。無ければ「なし」。 -/
def splitFault? (drops : Bool) (done : List Done) : Option (String × String × String) :=
  let left := done.flatMap (·.leaves)
  (done.findSome? fun d => ((d.expects drops).find? fun r => done.any fun e => e.leaves.any fun t => fold t.name == fold r.1 && !(e.passes t && d.notes.contains (replaceableText r.1)) && (r.2.isNone || decide (t.form ≠ r.2))).map fun r =>
    (d.raw.name, "CREATE TABLE", r.1 ++ " with another partitioning or clustering at the end of a run than the statements ask for at the start of the next one, or with one that can differ from run to run " ++
      "(a variable or the current time in the clause): the next run can fail, because BigQuery refuses to replace a table by one with another partitioning or clustering. Write the same PARTITION BY and CLUSTER BY, or DROP TABLE IF EXISTS before the first statement that makes the table")).or
  (done.findSome? fun d => (d.assumed.find? fun x => left.any fun t => fold t.name == fold x.1 && t.form.isNone).map fun x =>
    (d.raw.name, "CREATE TABLE", "LIKE, COPY or CLONE of " ++ x.1 ++ ", whose partitioning or clustering can differ from run to run (a variable or the current time in the clause). Write constants there"))

/-- **What a run leaves is what the next one asks for.**

題名: 1 回の実行がテーブルを残すなら、その分割とクラスタ化は、どのノードの CREATE OR REPLACE TABLE が次の実行の始まりに求めるものとも同じで、実行ごとに違いうるものでもない。残すノードが、見つけたテーブルをそのままにしただけなら、求めるノードが、見つけるテーブルの分割とクラスタ化を前提に挙げていてもよい

テーブルの名前は、大文字と小文字を区別せずに比べる。違えば、変換は断る。スクリプトの外のテーブルから引き継いだ分割とクラスタ化は、元が同じテーブルなら、同じとする。

前の内容を持ち越すノードでは、残る自分のテーブルの分割とクラスタ化は、どのスクリプトの後でも、分かっているなら同じである。

述べていないこと: `d.leaves` が、スクリプトの後のテーブルのとおりであること。比べるのは、文に書かれた分割とクラスタ化で、設定の句は、ツールの文に書かれたものとして入る（`Adapter.creation_stored`）。引き継いだ元のテーブルの分割が、実行と実行の間に変わらないこと。ほかの誰かが、その間にテーブルを
作り直さないこと。dbt が、前のフックの後に、自分のテーブルを比べて消すこと（`drops`）。

変数:
* `drops` — ツールが、分割かクラスタ化の違う自分のテーブルを、作る前に消すこと
* `done` — 読み終えたノード
* `d` — 求めるノード。例: `CREATE OR REPLACE TABLE t … PARTITION BY a` を送る操作
* `d'` — 残すノード。`d` と同じでもよい
* `r` — 始まるときに在るテーブルと、求める分割とクラスタ化
* `t` — `d'` のスクリプトの後に見える、同じ名前のテーブル -/
theorem split_sound {drops : Bool} {done : List Done} (h : splitFault? drops done = none) {d d' : Done} (hd : d ∈ done) (hd' : d' ∈ done)
    {r : String × Option GoogleSql.Tree.SplitForm} (hr : r ∈ d.expects drops) {t : GoogleSql.Tree.ScopeTable} (ht : t ∈ d'.leaves) (hn : fold t.name = fold r.1) :
    (t.form = r.2 ∧ r.2.isSome = true) ∨ (d'.passes t = true ∧ replaceableText r.1 ∈ d.notes) := by
  by_cases hq : (d'.passes t && d.notes.contains (replaceableText r.1)) = true
  · exact .inr ⟨(Bool.and_eq_true_iff.1 hq).1, List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 hq).2⟩
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).1 d hd)) r hr
  simp only [List.any_eq_true, not_exists, not_and] at this
  have := this d' hd' t ht
  simp only [hn, beq_self_eq_true, Bool.eq_false_iff.2 hq, Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, not_or, Decidable.not_not] at this
  exact .inl ⟨this.2, Option.isSome_iff_ne_none.2 this.1⟩

/-! ### A contract never stands in the place of a definition -/

/-- 意味: 閉包で、契約が答えたものの名前。呼び出しを契約が受けた関数と、契約の述べる効果で置き換えた処理（`Done.answered`）。 -/
def answeredBy (cs : List ContractDecl) (done : List Done) : List String :=
  (usedContracts cs done).map (·.callee.fn) ++ done.flatMap (·.answered)

/-- 意味: 契約が答えたものが、閉包のどれかのノードが定義するもの（`Done.made`）でありうるために、変換を断る理由（ノード、見出し、文）。
無ければ「なし」。`cs` は、プロジェクトの契約。 -/
def twofoldFault? (cs : List ContractDecl) (done : List Done) : Option (String × String × String) :=
  (answeredBy cs done).findSome? fun n => done.findSome? fun d => (d.made.find? fun f => GoogleSql.mayName n f).map fun f =>
    (d.raw.name, "external contract", "of " ++ n ++ ": the statements of this node define " ++ f ++
      ", so that a contract cannot stand in its place. For a function, remove the contract, write its full name in the call, and put its definition in an operation that does nothing but define functions; a definition in a hook or beside other statements is not known to other nodes. For a procedure, make it in the script that calls it, under the name of the call")

/-- **What a contract answers is made by no statement of the closure.** The names are compared for every default project, because no artifact says which
project runs the statements. Nothing is asked of the form of a name: `answered` has the names as the contracts are looked up by (`Tree.effectPieces_declared`).

題名: 契約が答えた関数の呼び出しと、契約の効果で置き換えた手続きの呼び出しは、既定のプロジェクトが何であっても、閉包のどの文が定義するもの（本体を読める関数と、手続き）とも違う

述べていないこと: 本体を読めない関数（SQL でない言語、本体の中の問い合わせ）と同じ関数の契約があること。その定義が契約を満たすことは、契約の前提として、
外部で確認する。閉包の外の操作が、同じ名前の関数を作ること（`makers_ordered`、`contract_waits`）。計算できない文字列の EXECUTE IMMEDIATE が、閉包の作る関数や手続きを
呼ぶこと（`textPremises`）。

変数:
* `cs` — プロジェクトの契約
* `done` — 読み終えたノードのすべて
* `d` — 関数か手続きを定義するノード
* `f` — その名前。例: `p.mart.f`
* `p`、`q` — それぞれの文を実行するプロジェクト -/
theorem contract_apart {cs : List ContractDecl} {done : List Done} (h : twofoldFault? cs done = none) {d : Done} (hd : d ∈ done) {f : String} (hf : f ∈ d.made)
    (p q : String) :
    (∀ c ∈ cs, ∀ e ∈ done, c.callee ∈ e.calls → GoogleSql.resolved p c.callee.fn ≠ GoogleSql.resolved q f) ∧
    ∀ e ∈ done, ∀ n ∈ e.answered, GoogleSql.resolved p n ≠ GoogleSql.resolved q f := by
  have key : ∀ n ∈ answeredBy cs done, GoogleSql.resolved p n ≠ GoogleSql.resolved q f := fun n hn he => by
    have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h n hn) d hd
    exact List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) f hf (GoogleSql.mayName_iff.2 (.inr ⟨p, q, he⟩))
  exact ⟨fun c hc e he hu => key _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hc, List.any_eq_true.2 ⟨e, he, List.contains_iff_mem.2 hu⟩⟩))),
    fun e he n hn => key n (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hn⟩))⟩

/-! ### A contract of a function that the closure makes is about that definition -/

/-- 意味: プロジェクトのノードが書くテーブルとビューの名前。操作が出力として宣言したもの、ノードのほかに書かれるテーブルと、`done` のスクリプトが残すテーブルも入る。 -/
def writtenTables (nodes : List RawNode) (done : List Done) : List String :=
  (nodes.flatMap fun n => n.name :: n.aliases ++ n.helpers ++ n.beside) ++ done.flatMap fun d => d.raw.name :: (d.source.others d.raw.name).map (·.1) ++ (d.leaves.filter (·.made)).map (·.name)

/-- 意味: 解析器の答えから取った、文の使うもの `u` が指しうる、プロジェクトの作るもの。`views` は、プロジェクトのビューの名前。スクリプトとともに消える一時的な関数（使う文と同じスクリプトが、先に作る。`Translate.step_called`）と、
組み込みの関数（`Adapter.builtIn`）と、ビューでないテーブルには、無い。名前を読めないテーブルは、どのビューでもありうる。 -/
def madeOf (views : Std.HashSet String) : GoogleSql.Tree.Needed → List Adapter.Made
  | .script n => if (GoogleSql.Tree.lastingParts? n).isSome then [.routine n] else []
  | .outside n => if n.startsWith "temp:" || Adapter.builtIn n then [] else [.answered n]
  | .model n => [.model n]
  | .table n => if n = GoogleSql.Tree.unknownName then views.toList.map .view else if views.contains (GoogleSql.Tree.current n) then [.view (GoogleSql.Tree.current n)] else []
  | .body code => (Adapter.dottedIn code).map .routine

/-- 意味: 読み終えたノードが使う、文の答えが挙げる関数、手続き、モデル。ALTER MODEL と EXPORT MODEL の対象と、契約が答えたものと、文の並びのどの文の使うもの（`Done.met`）も。スクリプトの作る一時的な関数（`Tree.tempCallee`）と、組み込みの関数（`Adapter.builtIn`）は除く。 -/
def Done.answers (d : Done) : List Adapter.Made :=
  let fns := (d.calls.map (·.fn)).filter (!·.startsWith "temp:") ++ d.answered
  let os : List Adapter.Made := (fns.filter (!Adapter.builtIn ·)).map .answered ++ (d.calls.flatMap (·.model.toList) ++ d.altered).map .model ++ (d.met.map (·.1)).eraseDups.flatMap (madeOf {})
  os.eraseDups

/-- 意味: 読み終えたノードの名前ごとの、文の答えが挙げる、使うもの。 -/
def answersOf (done : List Done) (name : String) : List Adapter.Made := (done.filter (·.raw.name == name)).flatMap (·.answers)

/-- 意味: 読み終えたノードの名前ごとの、文が作るか消すモデルの名前と、文の後に在ること（消されていて無いと分かっていないこと）。 -/
def modelsOf (done : List Done) (name : String) : List (String × Bool) := (done.filter (·.raw.name == name)).flatMap fun d => d.models.map fun m => (m, !d.gone.contains m)

/-- 意味: 変換が知る、プロジェクトの作り手のすべて（`Adapter.makers`）。 -/
def makersOf (writers : List Adapter.Writer) (nodes : List RawNode) (done : List Done) : List Adapter.Maker := Adapter.makers writers nodes (answersOf done) (modelsOf done)

/-! ### The kind of an object that a statement names

A name stands for one kind of object after every run that succeeded, and that object is what the statements of the next run meet. **DROP of another kind fails there, also with
IF EXISTS**: `DROP VIEW IF EXISTS` on a table ends with "has type TABLE. A view was expected", and so do DROP TABLE and DROP MATERIALIZED VIEW on a view, DROP EXTERNAL TABLE and DROP
MATERIALIZED VIEW on a table (observed 2026-12-28, each once; the documentation says of IF EXISTS only that no error occurs if the object does not exist). CREATE does not put an object in the
place of another kind either. So a script that names two kinds under one name can succeed in the first run only, and no premise can repair that: the run before is the pipeline's own.

The documentation of ALTER TABLE and ALTER VIEW speaks of a table and of a view with that name, and GRANT names the type of the resource. It does not say what happens
when the object is of another kind.

All these statements are refused where the project says which kind the object is; elsewhere the premise names the kind. -/

/-- A snapshot and a table of a Python model that the reading does not support keep the kind the artifact gives them; they are tables all the same.

意味: 種別 `k` のノードが、自分の名前に残すものの種類の、文での書き方。種別だけからは分からなければ「なし」（操作、Dataform のアサーションなど）。 -/
def kindSaid? : Dependency.NodeKind → Option String
  | .view => some "VIEW"
  | .materializedView => some "MATERIALIZED VIEW"
  | .table | .incremental => some "TABLE"
  | .other k => if k == "snapshot" || k.startsWith "model/table/" || k.startsWith "model/incremental/" then some "TABLE" else none
  | .operation => none

/-- 意味: `name` という名前で、実行の後に在るものの、プロジェクトから分かる種類。`besides` は、ツールがノードのほかに作るもの（`Adapter.Reading.besides`）。`nodes` は、依存閉包の外のものも含む、プロジェクトのノード。
操作については、読み終えた文（`done`）が残すものにより、モデルは、作り手 `ms` の作るもの（`Adapter.modelsMade`）のうち、同じ名前と分かるもの（`Adapter.Made.spelt`）による。分からなければ「なし」。 -/
def kindOf? (besides : List (String × String)) (nodes : List RawNode) (ms : List Adapter.Maker) (done : List Done) (name : String) : Option String :=
  match ((nodes.find? (·.name == name)).bind (kindSaid? ·.kind)).or (besides.lookup name) with
  | some k => some k
  | none =>
    if done.any fun d => d.raw.name == name && d.seenAs == .files then some "EXTERNAL TABLE"
    else if done.any fun d => d.raw.name == name && d.shown then some "VIEW"
    else if done.any fun d => d.leaves.any (·.name == name) then some "TABLE"
    else if (Adapter.modelsMade ms).any (Adapter.Made.model name).spelt then some "MODEL" else none

/-- 意味: モデルの名前 `m` と同じものを指しうる名前の、モデルでないもの。ノード自身のテーブルかビュー（読んでいない操作のものも）、ツールがノードのほかに作るもの（`besides`）、作り手 `ms` の作るテーブルとビュー（`Adapter.tablesOf`）、読み終えた文が残すテーブル。 -/
def otherThan? (besides : List (String × String)) (nodes : List RawNode) (ms : List Adapter.Maker) (done : List Done) (m : String) : Option String :=
  (nodes.filterMap ownName? ++ besides.map (·.1) ++ Adapter.tablesOf ms nodes ++ (done.flatMap (·.leaves.map (·.name))).filter (·.toList.contains '.')).find? (Adapter.Made.model m).named

/-- 意味: 文が、対象を、プロジェクトから分かる種類と違う種類で呼ぶために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。 -/
def kindFault? (besides : List (String × String)) (nodes : List RawNode) (ms : List Adapter.Maker) (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => d.kinds.findSome? fun x => (((kindOf? besides nodes ms done x.1).filter (· != x.2)).map fun k =>
    (d.raw.name, "a statement for another kind of object", x.2 ++ " " ++ x.1 ++ ": the project makes it a " ++ k ++ ", and that is what the statement meets, at the latest in the run after the first. " ++
      "DROP " ++ x.2 ++ " fails on a " ++ k ++ ", also with IF EXISTS; CREATE does not take the place of another kind; for GRANT and ALTER the documentation does not say that BigQuery accepts them. " ++
      "Write the statement for a " ++ k ++ ", or take it out; to change the kind of what is there, drop it once, outside the pipeline" ++
      (if k = "VIEW" then " (the options of a view can be set; to change its columns, defaults or keys is for tables only)" else "") ++
      (if k = "MATERIALIZED VIEW" then " (of the statements for a materialized view only ALTER MATERIALIZED VIEW SET OPTIONS is read here; set the rest in the settings of the node or outside the pipeline)" else ""))).or
    (if x.2 = "MODEL" then (otherThan? besides nodes ms done x.1).map fun t => (d.raw.name, "a statement for another kind of object", "MODEL " ++ x.1 ++ ": the project makes " ++ t ++
      ", which can be the same name, as a table or a view. A name stands for one object: give the model another name") else none)

/-- **A statement names the kind of its object rightly, as far as the project tells it.**

題名: 文が書く対象の種類は、プロジェクトから種類が分かるなら、その種類である。モデルとして書く名前は、プロジェクトのテーブルやビューの名前ではない

DROP、GRANT、ALTER、索引の文と、ビュー、外部テーブル、モデルを作る文についてである。CREATE TABLE では、ノード自身の名前でないものについてだけである（自分の名前のテーブルを作る、ビューのノードの文は、`viewStep` と `shownStep` が断る）。分からないもの（宣言された外部のテーブルなど）では、種類が合うことを、その文の前提が挙げる。

述べていないこと: ノードの種類が、BigQuery にあるもののとおりであること。

変数:
* `besides` — ツールがノードのほかに作るものの名前と種類。例: `p.mart.orders` と `VIEW`
* `nodes` — プロジェクトのノード
* `ms` — プロジェクトの作り手
* `done` — 読み終えたノード
* `d` — その 1 つ
* `x` — 対象の名前と、文に書かれた種類。例: `p.d.t` と `VIEW` -/
theorem kinds_sound {besides : List (String × String)} {nodes : List RawNode} {ms : List Adapter.Maker} {done : List Done} (h : kindFault? besides nodes ms done = none) {d : Done} (hd : d ∈ done) {x : String × String}
    (hx : x ∈ d.kinds) : (∀ k, kindOf? besides nodes ms done x.1 = some k → x.2 = k) ∧ (x.2 = "MODEL" → otherThan? besides nodes ms done x.1 = none) := by
  obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h d hd) x hx)
  refine ⟨fun k hk => ?_, fun e => ?_⟩
  · rw [hk] at h1
    by_cases e : k = x.2
    · exact e.symm
    · simp [Option.filter, e] at h1
  · rw [ite_eq_left e] at h2
    exact Option.map_eq_none_iff.1 h2

/-- 意味: 作り手 `ms` のうち、依存閉包のノードのものでなく、`o` を作るか、変えるか、消しうるものの名前。`hs` は、フックから受け付ける関数で、それを作るだけの作り手（`accepted`）は除く。無ければ「なし」。 -/
def strangerFor? (hs : List HookFunction) (done : List Done) (ms : List Adapter.Maker) (o : Adapter.Made) : Option String :=
  (ms.find? fun x => x.makes o && !done.any (·.raw.origin == x.entry.name) && !accepted hs x.entry o).map (·.entry.name)

theorem stranger_none {hs : List HookFunction} {done : List Done} {ms : List Adapter.Maker} {o : Adapter.Made} (h : strangerFor? hs done ms o = none) (hl : ∀ x ∈ ms, x.lists = x.entry.wordLists)
    {x : Adapter.Maker} (hx : x ∈ ms) (hm : x.Makes o) (ho : ∀ e ∈ done, e.raw.origin ≠ x.entry.name) : accepted hs x.entry o = true := by
  have h := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) x hx
  have h2 : done.any (·.raw.origin == x.entry.name) = false := by simpa using ho
  simpa [Adapter.Maker.makes_of (hl x hx) hm, h2] using h

/-- 意味: ノード `d` の文が作る、本体を読まない関数と、それを作った文。`d` が契約 `c` の相手を呼ぶなら、フックが先に作る関数（`hookFunctions`）も。 -/
def Done.unreadFor (hs : List HookFunction) (d : Done) (c : ContractDecl) : List (String × Option String) :=
  d.unread ++ if d.calls.contains c.callee then hs.map fun h => (h.name, some h.text) else []

/-- 意味: 契約の相手 `n` を、依存閉包の外の要素 `maker` が作るか、変えるか、消しうるときの、断る文。`hook` は、それがプロジェクト全体のフックであること。 -/
def elsewhereText (n maker : String) (hook : Bool) : String :=
  "of " ++ n ++ ": the SQL of " ++ maker ++ " of this project can make, change or drop it, and " ++ maker ++ " is not among the nodes that are verified with this one, so that Flowtract did not compare the contract with the statement that makes it, nor see which tables it reads. For a function: " ++
    (if hook then "no node can wait for a hook of the whole project. Flowtract takes the function from a hook on-run-start whose SQL is rendered in the artifact and is a plain list of statements (no BEGIN, no computed text), that makes it with CREATE OR REPLACE FUNCTION, and only if nothing else of the project can make, change or drop a function of this name and every compile result that was given has the same text of that statement (a hook whose text differs between the creation, the incremental update and the full refresh counts as several makers); otherwise make it in a node of the project that this one waits for"
      else "declare " ++ maker ++ " as a dependency of this node") ++
    ". For a procedure: write CREATE OR REPLACE PROCEDURE into the script that calls it, before the call (in dbt, both into the text of one hook of the model); there is no other way yet, because Flowtract does not compare the effects that a contract states with the body that the project gives the procedure"

/-- The artifact has the statement that makes the function, so its body is none that cannot be seen; but it is not among the nodes that are read. `makerFault?` asks only that a maker ends before the user, which a
hook or an operation behind an assertion does as well; that the contract says what the maker leaves is asked here. With the dependency, the statement is compared with the contract, and its body is looked into,
like that of any other. A procedure has no such way: a contract states its effects, and nothing here compares them with the body that the project gives it.

意味: 閉包のノードが、契約で読む関数か手続きで、依存閉包の外の要素が作りうるもの（`strangerFor?`）。呼ぶノード、見出し、断る文。無ければ「なし」。 -/
def elsewhereFault? (ws : List Adapter.Writer) (nodes : List RawNode) (done : List Done) : Option (String × String × String) :=
  if done.all fun d => (d.calls.map (·.fn) ++ d.answered).isEmpty then none else
  let ms := makersOf ws nodes done
  let hs := hookFunctions ws nodes
  done.findSome? fun d => (((d.calls.map (·.fn)).findSome? fun n => (strangerFor? hs done ms (.answered n)).map (n, ·)).or
      (d.answered.findSome? fun n => (strangerFor? [] done ms (.answered n)).map (n, ·))).map fun x =>
    (d.raw.name, "external contract", elsewhereText x.1 x.2 (ws.any fun w => w.name == x.2 && (w.first || w.last)))

/-- 題名: 契約で読む関数と、契約の効果で置き換えた手続きを、依存閉包の外の作り手が作るか、変えるか、消しうることは無い。例外は、受け付けるフックの関数を作るだけのフックである

作りうることは、断るときと同じ、探し方によらない述べ方による（`Adapter.Maker.Makes`）。作り手には、成果物のどの要素も、どのノードもある（`Adapter.makers_cover`）。

述べていないこと: 要素の文字列に無い作り方（`Adapter.Writer.unclear`）。それは、変換の警告が、要素の名前を挙げる（`step_told`）。ほかのプロジェクトが作るもの。

変数:
* `ws` — 成果物の要素が送る SQL
* `nodes` — プロジェクトのノード
* `done` — 読み終えたノードのすべて
* `d` — 呼ぶノード
* `n` — 呼ばれる関数か手続きの名前
* `x` — 作り手。例: `CREATE FUNCTION p.d.f` を送る操作
* `e` — 読み終えたノードの 1 つ -/
theorem contract_waits {ws : List Adapter.Writer} {nodes : List RawNode} {done : List Done} (h : elsewhereFault? ws nodes done = none) {d : Done} (hd : d ∈ done) {n : String}
    (hn : n ∈ d.calls.map (·.fn) ∨ n ∈ d.answered) {x : Adapter.Maker} (hx : x ∈ makersOf ws nodes done) (hm : x.Makes (.answered n)) (ho : ∀ e ∈ done, e.raw.origin ≠ x.entry.name) :
    n ∈ d.calls.map (·.fn) ∧ accepted (hookFunctions ws nodes) x.entry (.answered n) = true := by
  unfold elsewhereFault? at h
  dsimp only at h
  split at h
  · rename_i h1
    have hn := List.mem_append.2 hn
    rw [List.isEmpty_iff.1 (List.all_eq_true.1 h1 d hd)] at hn; cases hn
  · obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h d hd))
    rcases hn with hn | hn
    · exact ⟨hn, stranger_none (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h1 n hn)) Adapter.makers_lists hx hm ho⟩
    · have := stranger_none (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h2 n hn)) Adapter.makers_lists hx hm ho
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 this
      obtain ⟨g, hg, h5⟩ := List.any_eq_true.1 h3
      have h6 := List.all_eq_true.1 h4 g hg
      simp [h5] at h6

/-- 意味: 使った契約のうち、閉包のノードの文が作る関数のもので、その関数の本体が（呼ぶ関数を通しても）、プロジェクトのノードが書くテーブルかビューを読むか、何を読むかが決まらないもの（`bodyFault?`）。
作るノード、見出し、断る文。無ければ「なし」。 -/
def readingFault? (ws : List Adapter.Writer) (nodes : List RawNode) (cs : List ContractDecl) (done : List Done) : Option (String × String × String) :=
  let hs := hookFunctions ws nodes
  let bs := bodiesOf hs done
  let ms := makersOf ws nodes done
  let outside (g : String) := strangerFor? hs done ms (.routine g)
  let made (g : String) := (ms.find? (·.makes (.routine g))).map (·.entry.name)
  (usedContracts cs done).findSome? fun c => done.findSome? fun d =>
    ((d.unreadFor hs c).findSome? fun f => if GoogleSql.mayName c.callee.fn f.1 then
      (if bs.any (·.1 == f.1) then bodyFault? (writtenTables nodes done) made outside bs c.callee.fn
        else some ("what the body of the function " ++ f.1 ++ " reads is not known" ++ bodyWay)) else none).map fun t => (d.raw.name, "external contract", "of " ++ c.callee.fn ++ ": " ++ t)

/-- **No contract is used for a function of the closure that reads what the project writes.**

題名: 使った契約の相手が、閉包の文が作る、本体を読まない関数と同じでありうるなら、その関数と、呼ぶ関数を何段でもたどって着くどの関数についても、閉包の文が作る定義の本体は、何を読むかが決まり、プロジェクトのノードが書くテーブルやビューを読まず、閉包の外の作り手が作るか、変えるか、消しうる関数を呼ばない。例外は、受け付けるフックの関数である

述べていないこと: SQL でない言語の関数やリモートの関数が読むもの。プロジェクトの外で作られた関数が読むもの。どちらも、契約の前提として外部で確認する。

変数:
* `ws` — 成果物の要素が送る SQL
* `nodes` — プロジェクトのノード
* `cs` — プロジェクトの契約
* `done` — 読み終えたノードのすべて
* `d` — 関数を作る文のあるノード
* `f` — 関数の名前と、作った文
* `c` — 使った契約
* `e` — 契約の相手を呼ぶノード
* `g` — 着く関数
* `b` — その定義
* `ns` — 定義の本体に書かれた名前
* `t` — 本体に書かれたテーブルの名前
* `w` — ノードが書くテーブル
* `k` — 本体が呼ぶ関数
* `x` — 閉包の外の作り手 -/
theorem contract_reads {ws : List Adapter.Writer} {nodes : List RawNode} {cs : List ContractDecl} {done : List Done} (h : readingFault? ws nodes cs done = none) {d : Done} (hd : d ∈ done)
    {f : String × Option String} {c : ContractDecl} (hf : f ∈ d.unreadFor (hookFunctions ws nodes) c) (hc : c ∈ cs) {e : Done} (he : e ∈ done) (hu : c.callee ∈ e.calls)
    (hn : GoogleSql.mayName c.callee.fn f.1 = true) :
    (∃ b ∈ bodiesOf (hookFunctions ws nodes) done, b.1 = f.1) ∧ ∀ g, Reached (bodiesOf (hookFunctions ws nodes) done) c.callee.fn g → ∀ b ∈ bodiesOf (hookFunctions ws nodes) done, GoogleSql.mayName g b.1 = true →
      ∃ ns, b.2 = some ns ∧ GoogleSql.Tree.unclear? ns = none ∧ (∀ t ∈ GoogleSql.Tree.bodyTables ns, ∀ w ∈ writtenTables nodes done, mayRead t w = false) ∧
        ∀ k ∈ GoogleSql.Tree.routineNames ns, ∀ x ∈ makersOf ws nodes done, x.Makes (.routine k) → (∀ e ∈ done, e.raw.origin ≠ x.entry.name) → accepted (hookFunctions ws nodes) x.entry (.routine k) = true := by
  have h1 := List.findSome?_eq_none_iff.1 h c (List.mem_filter.2 ⟨hc, List.any_eq_true.2 ⟨e, he, List.contains_iff_mem.2 hu⟩⟩)
  have h2 := List.findSome?_eq_none_iff.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h1 d hd)) f hf
  rw [ite_eq_left hn] at h2
  split at h2
  · rename_i hb
    obtain ⟨b, hb, hx⟩ := List.any_eq_true.1 hb
    refine ⟨⟨b, hb, by simpa using hx⟩, fun g hg b' hb' hn' => ?_⟩
    obtain ⟨ns, a1, a2, a3, a4⟩ := reached_apart h2 hg b' hb' hn'
    exact ⟨ns, a1, a2, a3, fun k hk x hx hm ho => stranger_none (a4 k hk) Adapter.makers_lists hx hm ho⟩
  · cases h2

/-- 意味: 契約が、本体を読まない関数 `f` のものでありうるのに、それを作る文 `text` を述べていないときの、断る文。`maker` は、作るもの。 -/
def definitionText (maker : String) (c : ContractDecl) (f : String) (text : Option String) : String :=
  maker ++ " makes the function " ++ f ++ ", and the external contract about " ++ c.callee.fn ++
    (if (definitionOf? c.callee.variant).isSome then " was written for another statement" else " does not state the statement it was written for") ++
    ". Confirm that the function as this statement makes it does what the contract says, and write the statement into the contract: the line `definition`, and behind it the statement as it stands there" ++
    (text.elim "" definitionPart) ++
    ". Where a function has several contracts, put a word of its own and a space before `definition` in each"

/-- 意味: 関数 `f` を、ノードの実行の種類によって違う文が作るときの、断る文。契約が述べる文は 1 つなので、どの文を述べても足りない。 -/
def severalText (c : ContractDecl) (f : String) (n : Nat) : String :=
  "the statements of this node make the function " ++ f ++ " in " ++ toString n ++ " different ways (its creation, its update and its full refresh, or the SQL before and after its query, do not send the same CREATE statement), and the external contract about " ++
    c.callee.fn ++ " can state one statement only. Write one definition, the same in every case, for example in an operation that this node waits for"

/-- 意味: 契約が文 `text` を述べているのに、契約の形が、その文の作る関数の種類と違うとき（`formFits`）の、断る文。 -/
def formText (c : ContractDecl) (f : String) : String :=
  "the external contract about " ++ c.callee.fn ++ " has a form that does not fit the statement that makes " ++ f ++
    ": a function made by CREATE FUNCTION takes the form scalar, one made by CREATE AGGREGATE FUNCTION the form aggregate (with OVER: window), one made by CREATE TABLE FUNCTION a form that gives a table"

/-- 意味: 契約 `c` が文 `text` を述べているのに、文の書いた型と合わないとき（`TypesStated`）の、断る文。 -/
def typesText (c : ContractDecl) (f text : String) : String :=
  "the external contract about " ++ c.callee.fn ++ match signature? text with
    | none => " states the statement that makes " ++ f ++ ", and Flowtract cannot read the types that this statement writes, so that it cannot compare them with the contract. It reads the types of BigQuery, TABLE<...> with a name for every column, and ANY TYPE for a parameter. A type with a length or a number of digits, such as STRING(5) or NUMERIC(10, 2), is not read: BigQuery documents these for columns and for variables of a script, not for the parameters or the result of a function; write the type without them"
    | some s => " does not have the types that the statement that makes " ++ f ++ " writes: " ++ s.show ++ ". The contract has to state the same number of parameters, their types, the type of the result (for a table function: the names, the types and the order of the columns of every table, `inputs` included, and in `consts` the other parameters), and no `same` if the statement says NOT DETERMINISTIC. A contract that adds columns to the rows it is given (rowwise) cannot be compared with RETURNS TABLE, which lists all columns of the result: state the whole result (the form table), or leave RETURNS TABLE out"

/-- 意味: 使った契約のうち、閉包のノードの文が作る、本体を読まない関数のものでありうるのに、その文を述べていないか、形がその関数の種類と違うか、文の書いた型と合わないもの。作るノード、見出し、断る文。無ければ「なし」。 -/
def otherDefinition? (hs : List HookFunction) (cs : List ContractDecl) (done : List Done) : Option (String × String × String) :=
  (usedContracts cs done).findSome? fun c => done.findSome? fun d =>
    ((d.unreadFor hs c).find? fun f => GoogleSql.mayName c.callee.fn f.1 && (f.2.isNone || definitionOf? c.callee.variant != f.2 || !formFits c.form (f.2.getD "") || !decide (TypesStated c (f.2.getD "")))).map fun f =>
      let ways := ((d.unread.filter (·.1 == f.1)).map (·.2)).eraseDups
      let maker := if d.unread.contains f then "a statement of this node, or of an operation it waits for," else
        ((hs.find? (·.name == f.1)).map fun h => "the hook " ++ h.hook ++ ", which dbt runs before the models,").getD "a hook"
      (d.raw.name, "external contract", if 1 < ways.length then severalText c f.1 ways.length else if f.2.isSome && definitionOf? c.callee.variant == f.2 then (if formFits c.form (f.2.getD "") then typesText c f.1 (f.2.getD "") else formText c f.1) else definitionText maker c f.1 f.2)

/-- 意味: 使った契約のうち、関数を作る文を述べているのに、閉包のどの文も、その関数を作らないもの。呼ぶノード、見出し、断る文。スクリプトの一時的な関数の契約は除く。無ければ「なし」。 -/
def lostDefinition? (hs : List HookFunction) (cs : List ContractDecl) (done : List Done) : Option (String × String × String) :=
  (usedContracts cs done).findSome? fun c =>
    if isTempFunction c.callee.fn || (definitionOf? c.callee.variant).isNone || done.any (·.unread.any fun f => GoogleSql.mayName c.callee.fn f.1) || hs.any (GoogleSql.mayName c.callee.fn ·.name) then none else
      (done.find? (·.calls.contains c.callee)).map fun d => (d.raw.name, "external contract", "the external contract about " ++ c.callee.fn ++
        " states the statement that makes the function, and no statement of the dependency closure makes it, so that the two cannot be compared. If an operation of the project makes the function, declare it as a dependency of this node; if the project does not make it, remove the statement from the variant of the contract, which is then tied to the name only")

/-- **A contract that is used is about the function as the closure makes it.** The names are compared for every default project.

題名: 使った契約の相手が、既定のプロジェクトが何であれ、閉包の文が作る、本体を読まない関数と同じなら、契約は、その関数を作った文そのものを述べていて、契約の形はその関数の種類に合い、契約の型は文の書いた型のすべてと合う。フックが先に作る関数についても同じである

述べていないこと: 関数がその文のとおりに契約を満たすこと。文の本体が呼ぶ別の関数や、読むテーブルが変わったこと。閉包の外の操作が同じ名前の関数を作るときは、`elsewhereFault?` が断る。

変数:
* `hs` — フックが先に作る関数
* `cs` — プロジェクトの契約
* `done` — 読み終えたノードのすべて
* `d` — 関数を作る文のあるノード
* `f` — 関数の名前と、作った文
* `e` — 契約の相手を呼ぶノード
* `p`、`q` — それぞれの文を実行するプロジェクト -/
theorem contract_defined {hs : List HookFunction} {cs : List ContractDecl} {done : List Done} (h : otherDefinition? hs cs done = none) {d : Done} (hd : d ∈ done) {f : String × Option String} {c : ContractDecl}
    (hf : f ∈ d.unreadFor hs c) (hc : c ∈ cs) {e : Done} (he : e ∈ done) (hu : c.callee ∈ e.calls) {p q : String} (hn : GoogleSql.resolved p c.callee.fn = GoogleSql.resolved q f.1) :
    ∃ text, f.2 = some text ∧ definitionOf? c.callee.variant = some text ∧ formFits c.form text = true ∧ TypesStated c text := by
  have h1 := List.findSome?_eq_none_iff.1 h c (List.mem_filter.2 ⟨hc, List.any_eq_true.2 ⟨e, he, List.contains_iff_mem.2 hu⟩⟩)
  have h2 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h1 d hd)) f hf
  have h3 := GoogleSql.mayName_iff.2 (.inr ⟨p, q, hn⟩)
  obtain ⟨n, t⟩ := f
  cases t with
  | none => simp_all
  | some t => exact ⟨t, rfl, by simpa [h3, and_assoc] using h2⟩

/-- 題名: 関数を作る文を述べる契約を使ったなら、閉包のどれかの文が、その名前でありうる関数を作る

変数:
* `cs` — プロジェクトの契約
* `done` — 読み終えたノードのすべて
* `c` — 使った契約
* `e` — 契約の相手を呼ぶノード -/
theorem definition_present {hs : List HookFunction} {cs : List ContractDecl} {done : List Done} (h : lostDefinition? hs cs done = none) {c : ContractDecl} (hc : c ∈ cs) {e : Done} (he : e ∈ done)
    (hu : c.callee ∈ e.calls) (ht : isTempFunction c.callee.fn = false) (hv : (definitionOf? c.callee.variant).isSome) :
    (∃ d ∈ done, ∃ f ∈ d.unread, GoogleSql.mayName c.callee.fn f.1 = true) ∨ ∃ x ∈ hs, GoogleSql.mayName c.callee.fn x.name = true := by
  have hm := List.contains_iff_mem.2 hu
  have h1 := List.findSome?_eq_none_iff.1 h c (List.mem_filter.2 ⟨hc, List.any_eq_true.2 ⟨e, he, hm⟩⟩)
  split at h1
  · rename_i h2
    simp only [ht, Bool.false_or, Bool.or_eq_true, Option.isNone_iff_eq_none] at h2
    rcases h2 with (h2 | h2) | h2
    · rw [h2] at hv; cases hv
    · obtain ⟨d, hd, h3⟩ := List.any_eq_true.1 h2
      obtain ⟨f, hf, h4⟩ := List.any_eq_true.1 h3
      exact .inl ⟨d, hd, f, hf, h4⟩
    · exact .inr (List.any_eq_true.1 h2)
  · exact absurd hm (by simpa using List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) e he)

/-- 意味: 文 `a`（文に書かれたテーブルの名前と、文）が、`d` のテーブルの要求する絞り込みを、していないこと。テーブルを直接に読むか変えるなら `Command.unfiltered` で、ビューを通すなら、
ビューの中の絞らない読み取りのどれか（`viewReads`）の、分割の列を絞らないこと。 -/
def breaksDemand (done : List Done) (d : Done) (a : String × GoogleSql.Tree.Command) : Bool :=
  a.1 == d.raw.name && a.2.unfiltered d.raw.name d.raw.filterOn ||
    (viewReads d done).any fun v => v.1 == a.1 && v.2.any fun ks => !(a.2.openReads a.1 (some ks)).isEmpty

/-- BigQuery refuses a query over a table with `require_partition_filter` that has no condition on the partitioning column. Refused here is only a statement of which this is known
or in which Flowtract recognises no filter (`Command.unfiltered`); where it recognises one, at a place of which no trial was made, the premise stays and names the statement (`filterSettled`). A view, also a materialized one, may leave the condition to its reader, which is refused if it has none (`viewReads`). A node may also make its own table and then read or change it.

意味: 設定が絞り込みを要求するテーブルを、BigQuery が断るとみなす形で読むか変えるノードと、断る理由。無ければ「なし」。 -/
def openFault? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => if d.raw.filterOn.isNone then none else
    (done.find? fun x => !x.shown && x.visits.any fun a => breaksDemand done d a).map fun x =>
      let which := ((countedOn (fun n => n == d.raw.name || ((viewReads d done).lookup n).any (!·.isEmpty)) x.visits).find? fun a => breaksDemand done d a.2).map fun a =>
        a.1 ++ " that read or change " ++ d.raw.name ++ ", " ++ a.2.2.kindText ++ (if a.2.1 == d.raw.name then "," else throughText done a.2.1 ++ ",")
      (x.raw.name, "SQL", which.getD "a statement" ++ " has no filter on the partitioning column" ++
        (match d.raw.filterOn with | some c => " " ++ c | none => "") ++ " of " ++ d.raw.name ++ " that Flowtract recognises there. The settings of the table demand one (require_partition_filter), and BigQuery refused statements of this form, or the form was not tried. Write " ++ GoogleSql.Tree.filterAdvice ++
        ". In a MERGE that the tool writes, bigquery.updatePartitionFilter or bigquery.incrementalPredicates add a condition to ON")

/-- 意味: 2 つの列の並びが、名前（大文字と小文字は区別しない）と型の、順も含めて同じこと。 -/
def sameColumns (a b : List (String × SqlType)) : Bool := (a.map fun c => (fold c.1, c.2)) == b.map fun c => (fold c.1, c.2)

/-- What earlier runs left in a table has a name of its own in the model, tied to nothing the pipeline makes. Where the table keeps its content, the goals say that it is the
state its own statements start from (`Delivered.tied`). The columns the author declared are compared with those the table has after this run.

意味: 前までの実行が残した内容を読むノードがあるとき、閉包の中でそのテーブルを作るノードのために断る理由。操作が書くか、作る列が、宣言された列と違うこと。 -/
def earlierFault? (done : List Done) (cs : List GoogleSql.Tree.Converted) : Option (String × String × String) :=
  done.findSome? fun d => if !Adapter.isPastName d.raw.name then none else
    let t := Adapter.pastTable d.raw.name
    match cs.find? fun x => x.name == t || x.name == d.raw.name && (treesOf done).leaves.contains t with
    | none => none
    | some x =>
      if x.name = d.raw.name then
        some (d.raw.name, "the contents of earlier runs", "an operation of the pipeline writes " ++ t ++ ", whose earlier contents a node reads: this is not supported yet")
      else if cs.any fun y => y.name == d.raw.name && sameColumns y.cols x.cols then none
      else some (d.raw.name, "the contents of earlier runs", "the table " ++ t ++ " is made with other columns than those declared for what earlier runs left in it. Correct the declaration, or the SQL")

/-- 意味: `vs` か、前までの実行が残した内容を読むビューであること。 -/
def showsEarlier (vs : List String) (d : Done) : Bool :=
  d.shown && d.reads.any fun r => Adapter.isPastName r || vs.contains r

/-- The target is read when the run is over. A view that reads what earlier runs left would then read what this run made.

意味: 対象のビューが、直接か、ほかのビューを通して、前までの実行が残した内容を読むために断る理由。`target` は、対象の名前。 -/
def shownFault? (target : String) (done : List Done) : Option (String × String × String) :=
  let vs := done.foldl (fun vs d => if showsEarlier vs d then vs ++ [d.raw.name] else vs) []
  if !vs.contains target && done.all (fun d => !showsEarlier vs d || vs.contains d.raw.name) then none
  else some (target, "the contents of earlier runs",
    "the target is a view and reads, itself or through a view, what earlier runs left in a table that this run writes later. The target is read when the run is over and then finds what this run made. " ++
      "Declare the dependency on that table, or store the rows in a table")

/-- 意味: 並び `done` のうち、テーブル `t` が無ければ作る文を、自分か、宣言された依存をたどって必ず先に終わるノードが送るもの（`Done.begun`）の名前。並びは、依存先が先に来る。 -/
def begunBy (t : String) (done : List Done) : List String :=
  done.foldl (fun vs d => if d.begun.contains t || (Adapter.awaited d.raw.name d.raw.declaredDeps).any vs.contains then vs ++ [d.raw.name] else vs) []

/-- 意味: 読み終えたノードの文が、ほかのノードのテーブル `t` を読むこと。結果に残らない文が読むもの（`Done.visits`）も数える。 -/
def Done.touches (x : Done) (t : String) : Bool := x.reads.contains t || (x.raw.name != t && x.visits.any fun v => GoogleSql.Tree.current v.1 == t)

/-- 意味: テーブル `t` に、順序の決まっていない読み取りがあり、`e` が、それを読むノードか、`t` を作るノードであること。 -/
def drawnOf (t : String) (done : List Done) (e : Done) : Bool :=
  let mine (n : String) : Bool := Adapter.isSeenName n && Adapter.pastTable n == t
  !Adapter.isSeenName e.raw.name && (e.raw.declaredDeps.any mine || (e.raw.name == t && done.any fun s => mine s.raw.name))

/-- **The first run finds a table without rows only if every reader is behind the statement that makes it.** The text of the project proposed this when the node for the earlier contents was
made (`Adapter.pastNodes`); here it is compared with what the statements do. The node that makes the table replaces the one that the statement made, which BigQuery refuses for another partitioning.
The scripts of that node are compared by `splitFault?`; a node of one query has its form in `Done.form`.

意味: 前までの実行が残した内容を、最初の実行では行の無いテーブルとしたのに、読むノードのどれかの前に、テーブルを作る文が必ず動くとは言えないこと。順序の決まっていない読み取りがあれば、テーブルを作るノードの前についても、同じである。テーブルを作るノードが、それを違う分割かクラスタ化で作ること。
逆に、作る文があるのに、最初の実行にはテーブルが無いとしたこと。どれも、断る理由になる。 -/
def begunFault? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => if !Adapter.isPastName d.raw.name then none else
    let t := Adapter.pastTable d.raw.name
    let vs := begunBy t done
    if !d.raw.begun then
      (done.find? (·.begun.contains t)).map fun e => (e.raw.name, "the contents of earlier runs", "CREATE TABLE IF NOT EXISTS of " ++ t ++
        " in a statement that was not found when the project was read. Write it as one statement with the name of the dataset and of the table")
    else ((done.find? fun e => drawnOf t done e && !vs.contains e.raw.name).map fun e =>
        (e.raw.name, "a read without an order", "no declared order says whether " ++ t ++ " is made before or after it is read, and the CREATE TABLE IF NOT EXISTS of that table is not sure to run before " ++ e.raw.name ++
          ". Make both the reader and the node that makes the table depend on the node that begins with it")).or <|
      ((done.find? fun e => !Adapter.isSeenName e.raw.name && e.touches d.raw.name && !vs.contains e.raw.name).map fun e =>
        (e.raw.name, "the contents of earlier runs", "it reads what earlier runs left in " ++ t ++ ", and no CREATE TABLE IF NOT EXISTS of that table is sure to run before the read in every run, " ++
          "although the project has such a statement. Write it before the first statement of this node that reads the table, outside IF and outside a transaction, or make this node depend on one that begins with it")).or
      ((done.find? fun e => e.raw.name == t && queryOnly e.raw && done.any fun a => a.replaced.any fun r => r.1 == t && (r.2.isNone || decide (e.form ≠ r.2))).map fun e =>
        (e.raw.name, "CREATE TABLE", "with another partitioning or clustering than the CREATE TABLE IF NOT EXISTS that makes the table before the first run, or with one that is not known: BigQuery refuses to replace it. " ++
          "Write the same PARTITION BY and CLUSTER BY there"))

/-- **The first run of an ordered reader.** Where a reader that surely comes before the maker reads the earlier contents as well, a first run fails there, and the node for these contents says so (`Adapter.missingQuery`). This
is right only as long as that reader belongs to what is verified: without it a first run can end.

意味: 順序の決まっていない読み取り `d` の前までの内容が、テーブルの無い実行では必ず失敗するとしてあるのに、それを先に読むノードが、閉包に無いこと。 -/
def loneMissing (done : List Done) (d : Done) : Bool :=
  let b := Adapter.pastName (Adapter.pastTable d.raw.name)
  (done.any fun p => p.raw.name == b && !p.raw.unsure && !p.raw.begun) && !done.any fun e => !Adapter.isSeenName e.raw.name && e.raw.name != b && e.touches b

/-- **Two contents and no third.** The project was read as if the maker and the reader sent one query each (`Adapter.drawnFault?`); here it is compared with what is sent, after the functions they call and the keys that
others declare were added.

意味: 順序の決まっていない読み取りの、読むノードかテーブルを作るノードが、1 つのクエリの結果を書くだけではないために断る理由。読むノードのほかに、同じ内容を先に読むノードが閉包の外にある（`loneMissing`）ときも断る。 -/
def seenFault? (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => if !Adapter.isSeenName d.raw.name then none else
    let t := Adapter.pastTable d.raw.name
    ((done.find? fun e => (e.raw.name == t || e.raw.declaredDeps.contains d.raw.name) && !queryOnly e.raw).map fun e =>
      (e.raw.name, "a read without an order", "no declared order says whether " ++ t ++ " is made before or after it is read (" ++ d.raw.name ++ "), and this node sends more than one query, " ++
        "a function that it calls or a key that another element declares among it. This is not supported here. Declare the dependency on " ++ t)
    ).or ((done.find? fun e => !Adapter.isSeenName e.raw.name && e.raw.declaredDeps.contains d.raw.name && loneMissing done d).map fun e =>
      (e.raw.name, "a read without an order", "another node outside the closure of the target reads what earlier runs left in " ++ t ++ " before the table is made, so that a first run fails there, and a run of this closure alone need not. " ++
        "This is not supported here. Declare the dependency on " ++ t))

/-- **No view of a node before `e` shows a table that a script of `e` writes**, so that evaluating a view when it is read gives what it gave before the script (`GoogleSql.Tree.still_of_apart`).

意味: 読み終えたノード `done` のうち、`e` より前のどのノードのビューも、`e` のスクリプトが書くか、作るか、消すテーブルを指さないこと。 -/
def viewsBefore (done : List Done) (e : Done) : Bool := GoogleSql.Tree.viewsApart ((treesOf done).takeWhile (·.1 != e.raw.name)) e.touched

/-- BigQuery evaluates a view when it is read, while a goal gives the view the rows it had before the statements of a later node. The two differ where such a statement writes a table that the view reads, so such a node is refused.

意味: 前のノードのビューが読むテーブルを書くノードと、断る理由。無ければ「なし」。 -/
def viewsFault? (done : List Done) : Option (String × String × String) :=
  (done.find? fun e => !viewsBefore done e).map fun e =>
    let views := (treesOf done).takeWhile (·.1 != e.raw.name) |>.filter fun x => !GoogleSql.Tree.viewsApart [x] e.touched
    (e.raw.name, "SQL", "a view of an earlier node (" ++ ", ".intercalate (views.map (·.1)) ++ ") reads a table that the statements of this node write. BigQuery evaluates a view when it is read, so that a later statement " ++
      "that reads the view finds what this node wrote, and Flowtract cannot express that yet. Read the table itself instead of the view, build the earlier node as a table, or write another table here")

/-- 意味: ノードが自分の書いたほかのテーブルを後で読むとき、プロジェクトのほかの要素の呼び出す処理が、契約によれば同じテーブルを書くために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。 -/
def calledFault? (ws : List Adapter.Writer) (cs : List ContractDecl) (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => (d.raw.beside.filter fun w => relies d.raw.name d.source w).findSome? fun w =>
    (ws.find? fun x => x.name != d.raw.origin && (declaredWrites cs x).any (GoogleSql.mayName w)).map fun x =>
      (d.raw.name, "SQL", "a statement around the query writes " ++ w ++ " and a later one reads it, while " ++ x.name ++
        " of the project calls processing that writes the same table, as a contract of the project says: the rows found need not be those this node left. Write the table in one node only, or read it in a node that runs after all that write it")

/-- **Who else may make a table that keeps its content.** The tool asks whether the table is there before it chooses between creating and updating, and CREATE TABLE IF NOT EXISTS of the node itself does nothing where
the table is there. So an entry that makes the table before the node takes the case "the table is absent" away from the first run: the node then updates a table whose columns nobody derived from its query. Neither
the goals for the absent table nor those for the table of earlier runs are about such a run. An entry whose node is in the closure is left out: its statements are read, and what they do to the table is part of
the model or refused (`Done.begun`, `begunFault?`).

意味: 実行をまたいで中身を持つノード（`cs` で増分更新になったもの）のテーブルを、閉包の外の要素が、必ずそのノードの後に動くとは言えないのに、無ければ作りうる（`Adapter.Writer.mayMake`）ために断る理由。`CREATE TABLE IF NOT EXISTS` も、行を入れて作る文も数える。
毎回作り直すテーブルには、言わない。

例: 増分モデル `p.mart.final` の前に、`on-run-start` のフックが `CREATE TABLE IF NOT EXISTS p.mart.final (id INT64)` を送るとき。 -/
def aheadFault? (ws : List Adapter.Writer) (nodes : List RawNode) (done : List Done) (cs : List GoogleSql.Tree.Converted) : Option (String × String × String) :=
  let kept := done.filter fun d => cs.any fun c => c.name == d.raw.name && c.stage matches .update _
  let turns := Adapter.NodeTurns.of nodes
  let mine := done.map (·.raw.origin)
  let all := if kept.isEmpty then [] else (Adapter.senders ws).map Adapter.Writer.spread
  kept.findSome? fun d => (all.find? fun x => !mine.contains x.1.name && Adapter.mayMakeIn d.raw.name x.2 && Adapter.turnOf (turns.at d.raw) x.1 != .after).map fun x =>
    (d.raw.name, "a table that another element makes first", x.1.name ++ " of the project can make this table where it is missing, and nothing says that it runs after the node. The table keeps its rows between runs, and the node creates it " ++
      "in a first run. With the table of " ++ x.1.name ++ " there, the first run updates it instead, with columns that need not be those of the query, and no part of this verification is about such a run. Remove the statement from " ++ x.1.name ++
      " (the node makes its table itself), or let it run after the node")

theorem aheadFault?_none {ws : List Adapter.Writer} {nodes : List RawNode} {done : List Done} {cs : List GoogleSql.Tree.Converted} (h : aheadFault? ws nodes done cs = none) {d : Done} (hd : d ∈ done)
    {c : GoogleSql.Tree.Converted} (hc : c ∈ cs) (hn : c.name = d.raw.name) {u : GoogleSql.Core.Update} (hu : c.stage = .update u) {x : Adapter.Writer} (hx : x ∈ Adapter.senders ws) (ho : ∀ e ∈ done, e.raw.origin ≠ x.name)
    (hw : x.mayMake d.raw.name = true) : Adapter.After nodes d.raw x := by
  have hk : d ∈ done.filter fun d => cs.any fun c => c.name == d.raw.name && c.stage matches .update _ := List.mem_filter.2 ⟨hd, List.any_eq_true.2 ⟨c, hc, by simp [hn, hu]⟩⟩
  unfold aheadFault? at h
  have h1 := List.findSome?_eq_none_iff.1 h d hk
  rw [ite_eq_right (by rw [List.isEmpty_iff]; exact List.ne_nil_of_mem hk)] at h1
  have h2 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h1) (x.spread) (List.mem_map_of_mem hx)
  refine Adapter.turn_after ?_
  have h3 : Adapter.mayMakeIn d.raw.name x.spread.2 = true := hw
  rw [show (!(done.map (·.raw.origin)).contains x.spread.1.name) = true by simpa [Adapter.Writer.spread] using ho, h3, Bool.true_and, Bool.true_and] at h2
  simpa [Adapter.Writer.spread] using h2

/-- 意味: いくつかのノードを合わせて初めて分かる、変換を断る理由（ノード、見出し、文）。`files` は、ファイルから作るテーブルの名前、`ws` は、成果物の要素が送る SQL、`besides` は、ツールがノードのほかに作るもの、`nodes` は、プロジェクトのノード。`contracts` は、プロジェクトの契約、`target` は、対象の名前、`drops` は、ツールが、分割かクラスタ化の
違う自分のテーブルを、作る前に消すこと。無ければ「なし」。 -/
def crossFault? (target : String) (drops : Bool) (files : List String) (ws : List Adapter.Writer) (besides : List (String × String)) (nodes : List RawNode) (contracts : List ContractDecl) (done : List Done) (cs : List GoogleSql.Tree.Converted) : Option (String × String × String) :=
  ((((((viewFault? done cs).or (splitFault? drops done)).or (takenFault? files done)).or (kindFault? besides nodes (makersOf ws nodes done) done)).or (twofoldFault? contracts done)).or (besideFault? done)).or ((openFault? done).or ((keyFault? done).or ((elsewhereFault? ws nodes done).or ((readingFault? ws nodes contracts done).or ((otherDefinition? (hookFunctions ws nodes) contracts done).or ((lostDefinition? (hookFunctions ws nodes) contracts done).or (((earlierFault? done cs).or (((shownFault? target done).or (seenFault? done)).or ((begunFault? done).or (aheadFault? ws nodes done cs)))).or ((viewsFault? done).or (calledFault? ws contracts done)))))))))

/-! ### What a node uses is made before it -/

/-- 意味: 読み終えたノードが直接に使うもの。文の答えが挙げるもの、SQL の字面が挙げるもの、読むビュー。 -/
def Done.usesNow (nodes : List RawNode) (done : List Done) (d : Done) : List Adapter.Made :=
  let views := Adapter.viewNames nodes
  d.raw.usesOf views (answersOf done) ++ (d.met.map (·.1)).eraseDups.flatMap (madeOf views)

/-- 意味: 読み終えたノードの使うもののそれぞれと、使う文より前に、同じ実行の中で、どの道でも作った関数と手続きの名前。文の並びを送るノードでは、解析器の答えから、文ごとに取る（`Done.met`）。1 つの問い合わせだけのノードには、前の文は無い。 -/
def Done.meets (nodes : List RawNode) (done : List Done) (d : Done) : List (Adapter.Made × List String) :=
  if queryOnly d.raw then (d.usesNow nodes done).map (·, []) else d.met.flatMap fun u => (madeOf (Adapter.viewNames nodes) u.1).map (·, u.2)

/-- 意味: プロジェクトの外で作り、契約で述べるものについて、確かめることの説明。`Adapter.noInterferencePremise` が求めることと同じ。 -/
def madeOutsideText : String :=
  ". It then has to be there before every run, the first included, must not be replaced, altered or dropped during a run or while a view of the closure is read, nor may what it uses in turn, and every version of it, each retrained model included, has to satisfy the contract: the output columns, the types and whatever else the contract promises"

/-- 意味: 使うものを作る要素が、ノードより先に終わると決まっていないことの説明。 -/
def lateMakerText (o : Adapter.Made) (name : String) (t : Adapter.Turn) : String := (match t with
  | .after => o.shown ++ ", which the node uses (itself, or through a view it reads or a function it calls), can be made, changed or dropped by " ++ name ++ " of the project, which runs after the node. " ++
      "In a first run the object is not there unless somebody made it beforehand, and in a later run the node uses the one that the run before left. Neither is what this verification speaks about. Make the object before the node, and declare the dependency"
  | _ => o.shown ++ ", which the node uses (itself, or through a view it reads or a function it calls), can be made, changed or dropped by " ++ name ++
      " of the project, and no declared dependency says which of the two runs first. In the first run the object may not be there, and in a later run it may be the one of an earlier run. Declare " ++ name ++ " as a dependency of the node (Dataform: dependencies; dbt: depends_on)") ++
  match o with
  | .model _ => ". An operation that makes a model can be converted as a node of its own; what a function answers with the model still needs a contract" ++ madeOutsideText
  | _ => ""

/-- 意味: ノード自身の文が作りうるものを、それより前の文が確かに作ったと分からない文が使うことの説明。 -/
def ownMakerText (o : Adapter.Made) : String :=
  o.shown ++ ", which a statement of the node uses (itself, or through a view it reads or a function it calls), can be made, changed or dropped by a statement of the node itself, and no statement before that use surely makes it in the same run. " ++
    "In a first run the object is not there unless somebody made it beforehand, and in a later run the node uses the one that the run before left. Neither is what this verification speaks about. " ++ (match o with
    | .model _ => "Make the model outside the node, before it"
    | .view _ => "Read the view in another node, after this one"
    | _ => "Put CREATE OR REPLACE FUNCTION (or CREATE PROCEDURE) with this very name (also in letter case, and with the project and the dataset), outside IF, loops and CASE, before the first use, in every kind of run that uses it " ++
      "(Dataform: pre_operations, for the creation and for the incremental run; dbt: pre-hook, not under is_incremental()), or into an operation of its own that the node depends on")

/-- 意味: 使うものの作り手が、ノードより先に終わるが、どの種類の実行でも作るとは分からないことの説明。 -/
def looseMakerText (o : Adapter.Made) (name : String) : String :=
  o.shown ++ ", which the node uses (itself, or through a view it reads or a function it calls), is made, changed or dropped by " ++ name ++ " of the project before the node, but it does not follow from the statements of " ++ name ++
    " that every kind of its run (creation, full refresh, incremental update; a dbt hook is read from the compile result of each) makes it: for that, CREATE or CREATE OR REPLACE with this very name (also in letter case, and with the dataset) has to stand outside IF, CASE, loops, BEGIN blocks and procedures (closed blocks before it are no matter), " ++
    "without IF NOT EXISTS; no statement before it may contain RETURN or an EXCEPTION handler, and nothing after it may change or drop the object. Otherwise the node can meet the object of an earlier run, or none in a first run. " ++
      (match o with | .model _ => "Behind the CREATE, ALTER MODEL may only set description, friendly_name and labels, to constants; write every other option into the OPTIONS of CREATE MODEL. " | _ => "") ++ "Make it with an unconditional CREATE OR REPLACE, in an operation of its own or in every kind of run (an on-run-start hook: CREATE OR REPLACE as a statement of its own, and no DROP behind it), or make it outside the project and state it in a contract" ++ madeOutsideText

/-- 意味: 閉包のノードの作るか読むテーブルと、大文字と小文字だけが違う名前のテーブルを、プロジェクトの別のノードが作り、データセットを `is_case_insensitive` を真にして作る文が、成果物に在るために断る理由。無ければ「なし」。 -/
def caseFault? (writers : List Adapter.Writer) (nodes : List RawNode) (done : List Done) : Option (String × String × String) :=
  if !writers.any (fun x => x.texts.any fun t => Adapter.anyPlace (fun _ w r => w.is "is_case_insensitive" && !(match r with | .sign '=' :: v :: _ => v.is "false" | _ => false)) [] (Adapter.wordsOf t)) then none else
  done.findSome? fun d => (d.raw.name :: d.raw.declaredDeps).findSome? fun t => (nodes.find? fun n => n.name != t && n.name.toLower == t.toLower).map fun n =>
    (d.raw.name, "name", t ++ " and " ++ n.name ++ " differ in letter case only, and a statement of the project makes a dataset that does not tell letter case apart (is_case_insensitive), in which the two are one table. Give one of them another name")

/-- 意味: テーブルかビューと、モデルとが、1 つの名前を持つことになることの説明。 -/
def twoKindsText (m t : String) : String :=
  "the project makes the table or view " ++ t ++ ", and a model of this name, " ++ m ++ ", is used here or made by the project. BigQuery keeps no table beside a model of the same name in one dataset, so that a statement that makes " ++
    "one of the two fails, or the other object is what a node meets. For a table this was observed; for a view it was not tried, and the refusal is a precaution. Give one of them another name"

/-- 意味: 閉包のノードの使うことになりうる関数、手続き、モデルを、プロジェクトの別の要素が作りえて、それがノードより先に終わると、宣言された依存から決まらないか、先に終わるその要素が、どの種類の実行でも作るとは分からないか、ノード自身の文が作りうるものを、それより前の文が確かに作ったと分からない文が使うか、テーブルかビューと、モデルとが、1 つの名前を持つことになる（`Adapter.twoKinds?`）ために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。 -/
def makerFault? (writers : List Adapter.Writer) (nodes : List RawNode) (done : List Done) : Option (String × String × String) :=
  let ms := makersOf writers nodes done
  let made := Adapter.indexOf ms (Std.HashSet.ofList (done.flatMap (·.usesNow nodes done) ++ ms.flatMap (·.uses))).toList
  let links := Adapter.waitLinks nodes
  let turns := Adapter.NodeTurns.of nodes
  let tables := Adapter.tablesOf ms nodes
  let models := Adapter.modelsMade ms
  let loose := Adapter.looseMakers made nodes (Std.HashSet.ofList (done.flatMap fun d => Adapter.usedOf made (d.usesNow nodes done))).toList
  ((caseFault? writers nodes done).or (done.findSome? fun d => (Adapter.twoKinds? made tables models d.raw (d.usesNow nodes done)).map fun x => (d.raw.name, "name", twoKindsText x.1 x.2))).or <|
    Option.or (done.findSome? fun d => (Adapter.lateMaker? made links d.raw (d.usesNow nodes done)).map fun x =>
    (d.raw.name, "dependency", match x.2 with
      | some m => lateMakerText x.1 m.entry.name (Adapter.turnOf (turns.at d.raw) m.entry)
      | none => "Flowtract could not follow what " ++ x.1.shown ++ " uses to its end")) <|
    Option.or (done.findSome? fun d => (made.ownLate? d.raw (d.meets nodes done)).map fun o => (d.raw.name, "dependency", ownMakerText o)) <|
    done.findSome? fun d => (loose.find? fun x => x.2.entry.name != d.raw.origin && (Adapter.usedOf made (d.usesNow nodes done)).contains x.1).map fun x =>
      (d.raw.name, "dependency", looseMakerText x.1 x.2.entry.name)

/-- **What a node uses is not made after it, nor at an undeclared time, by the project itself.** An external contract states what an object is; it does not state that the object is there before the node
runs. Where the artifact shows that the project makes the object, this has to follow from the declared dependencies.

題名: 断る理由が無ければ、読み終えたどのノードの使うことになりうる関数、手続き、モデル、ビューについても、それを作りうるプロジェクトのほかのどの要素も、先に終わり、どの種類の実行でも作る。ノード自身が作りうるものは、それを使うどの文についても、前の文が確かに作ったものの中にある

「使うことになりうるもの」は、使う関数の本体や、読むビューが、また使うものを含む。深さは問わない（`Adapter.Uses`）。ノード自身の文については、使うものを、文ごとに、解析器の答えから取る（`Done.meets`）。先に終わる要素については、作成、全件更新、増分更新の
どれでも作ることによる（`Adapter.Provides`）。どの種類の実行どうしが一緒に起こるかは、分からないためである。

述べていないこと: 作りうることが文字列から分からない要素（`Adapter.Writer.unclear`）と、プロジェクトの外の誰かが、それを変えないこと。先に作られるものが、契約の述べるとおりのものであること。

変数:
* `writers` — 成果物のすべての要素が送る SQL
* `nodes` — プロジェクトのノード
* `done` — 読み終えたノード
* `d` — 使うノード
* `o` — 使うことになりうるもの。例: モデル `p.ml.churn`
* `x` — 作り手。例: `CREATE OR REPLACE MODEL p.ml.churn` を送る操作 -/
theorem makers_ordered {writers : List Adapter.Writer} {nodes : List RawNode} {done : List Done} (h : makerFault? writers nodes done = none) {d : Done} (hd : d ∈ done)
    {o : Adapter.Made} {x : Adapter.Maker} (hx : x ∈ makersOf writers nodes done) (hm : x.Makes o) :
    (x.entry.name ≠ d.raw.origin → Adapter.Uses (makersOf writers nodes done) (d.usesNow nodes done) o → Adapter.Before nodes d.raw x ∧ Adapter.Provides nodes x o) ∧
      (x.entry.name = d.raw.origin → ∀ u ∈ d.meets nodes done, Adapter.Uses (Adapter.others (makersOf writers nodes done) d.raw) [u.1] o → o.among u.2 = true) := by
  obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 h).2
  obtain ⟨h3, h2⟩ := Option.or_eq_none_iff.1 h2
  refine ⟨fun hn ho => ⟨Adapter.makers_before (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h1 d hd)) Adapter.makers_lists ho hx hm hn, ?_⟩, fun hn u hu ho => ?_⟩
  · exact Adapter.loose_none (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h2 d hd)) (fun o ho => by simpa using ⟨d, hd, ho⟩) Adapter.makers_lists ho hx hm hn
  · exact Adapter.ownLate_none Adapter.makers_lists (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h3 d hd)) hu ho hx hn hm

theorem made_names_apart {writers : List Adapter.Writer} {nodes : List RawNode} {done : List Done} (h : makerFault? writers nodes done = none) {d : Done} (hd : d ∈ done) :
    (∀ m, Adapter.Uses (makersOf writers nodes done) (d.usesNow nodes done) (.model m) → ∀ t ∈ Adapter.tablesOf (makersOf writers nodes done) nodes, (Adapter.Made.model m).named t = false) ∧
      ∀ t ∈ d.raw.tablesMade, ∀ m ∈ Adapter.modelsMade (makersOf writers nodes done), (Adapter.Made.model t).named m = false :=
  Adapter.kinds_apart (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 h).1).2 d hd)) Adapter.makers_lists

/-! ### Readings of an input at different moments

An input is outside the pipeline, and somebody may write it while the pipeline runs. So two statements that read it may find different rows. The
goals are about one database, in which every such reading has a name of its own (`Tree.Stages.split_same`). -/

/-- 意味: 渡された変換の、変換に使った宣言。`cs` はプロジェクトの契約の全体。 -/
def Delivered.treeDecls (d : Delivered) (cs : List ContractDecl) : GoogleSql.Tree.Decls :=
  { Translate.treeDecls d.inputs cs with contracts := d.contracts.map (·.contract) }

/-- 意味: 渡された変換の、読み取りの名前。 -/
def Delivered.readers (d : Delivered) : GoogleSql.Tree.Readers := (readers? d.steady (d.inputs.map (·.table)) d.trees d.target).getD []

/-- 意味: 行が宣言されたキーを守ることを、文の後で確かめる（`GoogleSql.Tree.isKeyed`）パイプラインのノードの名前。 -/
def Delivered.keyed (d : Delivered) : List String := (d.trees.filter fun x => (x.2.every x.1).any (GoogleSql.Tree.isKeyed ·.name)).map (·.1)

/-- 意味: 証明目標に置くノード。`rs` の名前で書き直したパイプラインと、その変換 `L` から作る。ビューの写しは、もとのビューの記録を持つ。 -/
def Delivered.goalNodes (d : Delivered) (rs : GoogleSql.Tree.Readers) (L : List GoogleSql.Tree.Converted) : List CoreNode :=
  List.zipWith (fun (x : CoreNode × String × GoogleSql.Tree.Stage) (c : GoogleSql.Tree.Converted) =>
    { x.1 with name := x.2.1, source := x.2.2, stage := c.stage, columns := c.cols })
    (d.nodes.flatMap fun n => (n.source.splitFor rs (d.trees.readerNames rs d.target) d.target n.name).map fun e => (n, e)) L

/-- 意味: 証明目標に置く入力テーブル。もとの入力と、名前を分けた読み取り。どれも、もとの入力の宣言を持つ。 -/
def Delivered.goalInputs (d : Delivered) (rs : GoogleSql.Tree.Readers) : List Schema.Table :=
  d.inputs.flatMap fun t => t :: (((rs.added.filter (·.1 == t.table)).map (·.2)).eraseDups.map fun x => { t with table := x })

/-- 意味: 名前を分けた読み取りのある入力と、その名前の一覧。 -/
def Delivered.goalAmong (d : Delivered) (rs : GoogleSql.Tree.Readers) : List (String × List String) :=
  d.inputs.filterMap fun t =>
    let ns := ((rs.added.filter (·.1 == t.table)).map (·.2)).eraseDups
    if ns.isEmpty then none else some (t.table, ns)

/-- 意味: 読み取りの名前が決まらないときの、断る文。 -/
def readingsUnclear : String :=
  "an input that several statements read cannot be given a name for every reading: two readings would have the same name, or a name of the pipeline. A node or an input " ++
    "with \"@\" or \"/\" in its name can be the cause; rename it, or read the input once and store its rows in a table that the others read"

/-- 意味: 変換したノード `n` の、`branch` 番目の場合のスクリプトの文のうち、テーブル `w` を書くものの、最初の行の並び。全件更新が作成と同じ文なら、作成のもの。 -/
def Delivered.lines (d : Delivered) (n : String) (branch : Nat) (w : String) : List String :=
  let of (path : String) := (d.exchanges.filter fun x => ("statement:" ++ n ++ ":" ++ path ++ ":").isPrefixOf x.id).flatMap (·.writes)
  let ws := match branch with
    | 0 => of "create"
    | 1 => of "incremental"
    | _ => if (of "refresh").isEmpty then of "create" else of "refresh"
  (ws.filter (·.1 == w)).map (·.2)

/-- 意味: ノード `n` が、宣言された依存を通して待つ、閉包のほかのノード。直接のものも、間接のものも。依存先のノードは、前後の文も含めて、`n` が始まる前に終わっている。 -/
def Delivered.waits (d : Delivered) (n : String) : List String :=
  ((d.nodes.foldl (fun (acc : List (String × List String)) x =>
    (x.name, (((Adapter.awaited x.name x.dependencies).flatMap fun y => y :: (acc.lookup y).getD []).filter (· != x.name)).eraseDups) :: acc) []).lookup n).getD []

/-- 意味: 変換 `d` の読み取りを説明するのに使う事実。 -/
def Delivered.around (d : Delivered) : ReadContext :=
  { waits := d.waits, lines := d.lines
    outside := fun n w => let xs := (d.sharedBy.filter fun x => x.1 == n && x.2.table == w).map (·.2); (xs.flatMap (·.before), xs.flatMap (·.perhaps))
    unseen := fun n w => (d.sharedBy.filter fun x => x.1 == n && x.2.table == w).flatMap (·.2.unseen)
    others := fun w => ((d.sharedBy.filter (·.2.table == w)).flatMap (·.2.names)).eraseDups }

/-- 意味: 証明目標に置く入力テーブルの名前が、どれも、渡された変換の入力テーブルを指すこと。 -/
def Delivered.named (d : Delivered) : Bool := d.goal.inputs.all fun t => (d.inputs.map (·.table)).contains (inputNamed d.readings t.table)

/-- 意味: `TO_JSON_STRING` の引数の書き換えに漏れがあるときの、断る文。 -/
def signsUnclear : String :=
  "in this pipeline a call of TO_JSON_STRING has an argument in which Flowtract cannot confirm that it allowed for both ways in which BigQuery can write a FLOAT64 -0.0"

/-- **The names of the readings, and the goals with them.** Where every input is read by one statement, nothing is converted again.

意味: 確かめた変換 `d` に、読み取りの名前と、名前を分けたノードと入力を加えたもの。`TO_JSON_STRING` の引数の書き換えに漏れがあれば断る。書き直したパイプラインを、同じ変換で、もう一度変換する。 -/
def separated (cs : List ContractDecl) (d : Delivered) : M Delivered :=
  let names := d.inputs.map (·.table)
  if !d.trees.bothZeros then stopUnsupported d.target "TO_JSON_STRING" signsUnclear else
  match readers? d.steady names d.trees d.target with
  | none => stopUnsupported d.target "SQL" readingsUnclear
  | some rs =>
    if rs.added.isEmpty then
      let d' := { d with readings := namesOf d.around d.steady names d.trees d.target }
      if d'.named then .ok d' else stopFailed "a name of a reading stands for no input"
    else
      match (d.trees.splitFor rs d.target).conv (({ d with inputs := d.goalInputs rs } : Delivered).treeDecls cs) d.target with
      | .error r => stopReasons d.target r
      | .ok L =>
        let d' := { d with readings := namesOf d.around d.steady names d.trees d.target, apart := some (d.goalNodes rs L, d.goalInputs rs, d.goalAmong rs) }
        if d'.named ∧ d'.goal.Fit ∧ ((d'.goal.inputs ++ d'.goal.states).map (·.table)).Nodup ∧ d'.goal.states = d.states ∧ ∀ a ∈ rs.added, a.2 ∉ (d.inputs ++ d.states).map (·.table) ∧
              (a.1 ∈ (d.inputs ++ d.states).map (·.table) → varies d.steady names a.1 = true) then .ok d'
        else stopFailed "the pipeline with the names of the readings does not pass its own checks"

/-- The last check: the statements Flowtract wrote for the time span of a batch are in the pipeline of the goals as the plans they are meant to be.

意味: `microbatch` のモデル（`done` のうちのもの）の、バッチの期間を引く文が、証明目標のパイプラインで、宣言された大きさの期間を引く計画になっていることを確かめる。
なっていなければ、何も届けない。 -/
def spanned (done : List Done) : M Delivered → M Delivered
  | .ok d => if done.all fun e => e.raw.spansIn (d.goal.nodes.map fun n => (n.name, n.stage)) then .ok d
    else stopFailed "the statements that draw the time span of a batch were not converted into the plans they stand for"
  | .error e => .error e

/-- No node but the ones that write a table beside the pipeline reads it in the goals, under any name.

意味: 前後の文が書くほかのテーブルを、それを書かないノードが、証明目標のパイプラインで、どの名前でも読まないことを確かめる（`Delivered.keepsBeside`）。`done` は、読み終えたノード。 -/
def besided (done : List Done) : M Delivered → M Delivered
  | .ok d => if d.keepsBeside (done.map fun e => (e.raw.name, e.raw.beside)) then .ok d
    else stopFailed "a table that statements around a query write is read by another node of the converted pipeline"
  | .error e => .error e

/-- 意味: ノード `n` がスクリプトを送るときに、Flowtract が、キーの確認のほかの文を書き加えうること。期限で行が消えるテーブル、ほかの要素も書くテーブル、文の設定する分割の期限のどれかがあるときである。
`tables` は依存先、`ages` は期限つきで宣言されたテーブル、`fading` は文が分割の期限を設定したテーブル。操作では、書くテーブルを見ずに、多めに数える。キーの確認は、最初の文の前と最後の文の後に置く ASSERT で、何も変えず、
スクリプトについての証明が及ぶ（`Translate.step_branches_run`）ので、数えない。 -/
def mayAdd (ages : List Schema.Table) (n : RawNode) (tables : List Schema.Table) (fading : List String) : Bool :=
  !queryOnly n && !(n.expires == .never && (expiring tables).isEmpty && n.shared.isEmpty && fading.isEmpty && (n.kind != .operation || ages.isEmpty))

/-- 意味: `addedNotice` を載せる警告。 -/
def addedWarning (n : String) : Adapter.Warning := { code := "statements_added", subject := n, confirm := addedNotice, node := n }

/-- 意味: `heldNotice` を載せる警告。`n` はノード、`w` はテーブル。 -/
def heldWarning (n w : String) : Adapter.Warning := { code := "earlier_content_read", subject := n ++ ": reads " ++ w, confirm := heldNotice, node := n }

/-- 意味: `jobsNotice` を載せる警告。 -/
def jobsWarning (n : String) : Adapter.Warning := { code := "several_jobs", subject := n, confirm := jobsNotice, node := n }

/-- 意味: ノードの並び `es` のうち、後のノードがその名前を、書いた後の内容の名前に読み替えるもの。実行の前の内容を持ち越すノードの名前と、操作が自分の名前のほかに残すテーブルの名前。 -/
def movedBefore (es : GoogleSql.Tree.Stages) : List String := es.flatMap fun x => if x.2.isUpdate then [x.1] else (x.2.others x.1).map (·.1)

/-- 意味: `copyNotice` を載せる警告。 -/
def copyWarning (n : String) : Adapter.Warning := { code := "works_on_copy", subject := n, confirm := copyNotice, node := n }

/-- 意味: `splitNotice` を載せる警告。 -/
def splitWarning (n : String) : Adapter.Warning := { code := "statement_in_parts", subject := n, confirm := splitNotice, node := n }

/-- 意味: `aloneNotice` を載せる警告。`n` はノード、`w` はテーブル。 -/
def aloneWarning (n w : String) : Adapter.Warning := { code := "written_alone", subject := n ++ ": writes " ++ w, confirm := aloneNotice, node := n }

/-- 意味: 読み終えたノード `e` の文が書く、前からあるほかのテーブルのうち、ほかの誰も同時に書かないことが、外部で確認する前提（`aloneText`）に載っていないもの。 -/
def Done.aloneToo (e : Done) : List String := (besideTables e.raw e.tables).map (·.name) |>.filter fun w => !(e.raw.kind != .operation && ofStatements e.source && e.raw.beside.contains w && relies e.raw.name e.source w)

/-- 意味: 読み終えたノード `e` のスクリプトが、テーブルの写しで働きうること。ほかの者も書くテーブルがあるか、期限つきで宣言された依存先のどれかを、文が書くか、作るか、消すときである。 -/
def Done.onCopy (e : Done) : Bool := !e.raw.shared.isEmpty || e.tables.any fun t => t.expires.loses && e.touched.contains t.table

/-- **What every table that expires holds before the script is known by its form**: it was made by an earlier node with the columns the script was read with, or it is an input with this declaration.

意味: ノード `raw` に見える、期限つきのどのテーブル `tables` も、スクリプトの前に、宣言した列の行を持つと分かること。ノードの文が書いてよいテーブルか、前のノード `es` のどれかが同じ数の列で作り、列がどれも値の意味を持つか、
入力 `inputs` に、同じ列の宣言がある。 -/
def wearsKnown (inputs : List Schema.Table) (es : GoogleSql.Tree.Stages) (raw : RawNode) (tables : List Schema.Table) : Bool :=
  tables.all fun t => !t.expires.loses || t.table != raw.name &&
    let m := (startOf raw (movedBefore es) tables).names.now t.table
    ((raw.beside.contains t.table && m == t.table) ||
      ((es.any fun x => (x.2.left x.1).contains m) && (t.columns.all fun c => (columnType? c).isSome) &&
        es.all fun x => (x.2.every x.1).all fun y => y.name != m || y.stmt.output.length == t.columns.length) ||
      ((inputs.any fun u => u.table == m && u.columns == t.columns) && es.all fun x => !(x.2.names x.1).contains m))

/-- 意味: 読み終えたノード `e` に、`copyWarning` を載せること。`done` は読み終えたノードのすべて。 -/
def Delivered.copies (d : Delivered) (done : List Done) (e : Done) : Bool :=
  !queryOnly e.raw && (e.onCopy || !wearsKnown d.inputs ((treesOf done).takeWhile (·.1 != e.raw.name)) e.raw e.tables)

/-- What is known of a translation only when it is put together: for which nodes the theorems about the statements of a script do not speak, and which tables beside the pipeline are read.

意味: 渡す変換 `d` に加える警告。`ages` は期限つきで宣言されたテーブル、`done` は読み終えたノード。 -/
def Delivered.notices (ages : List Schema.Table) (done : List Done) (d : Delivered) : List Adapter.Warning :=
  ((done.filter fun e => mayAdd ages e.raw e.tables e.fading).map fun e => addedWarning e.raw.name) ++
    ((done.flatMap fun e => (e.raw.beside.filter fun w => d.goal.nodes.any fun m => m.name == e.raw.name && !m.stage.keepsOut (d.besideNames w)).map (heldWarning e.raw.name)) ++
      ((done.filter (·.raw.manyJobs)).map (fun e => jobsWarning e.raw.name) ++ ((done.filter (d.copies done)).map (fun e => copyWarning e.raw.name) ++
        ((done.filter (·.splits)).map (fun e => splitWarning e.raw.name) ++ done.flatMap fun e => e.aloneToo.map (aloneWarning e.raw.name)))))

/-- A stopgap: what is refused here is unfinished, not left out (docs/completion-plan.md 5.17). An operation takes such an expiration from the declarations (`operationAge`), a table that is there before the first statement brings it along (`Script.age`).
A table that the statements around a query make anew is neither, and the rows that can go would be missing without a word.

意味: ノードの前後の文が作り直し、後の文が読むテーブルについて、行が期限で消えうると、プロジェクトが宣言しているのに、変換がその期限を使っていないために、変換を断る理由（ノード、見出し、文）。無ければ「なし」。 -/
def agedBeside? (ages : List Schema.Table) (done : List Done) : Option (String × String × String) :=
  done.findSome? fun d => (d.raw.beside.find? fun w => (declaredExpiry ages w).loses && relies d.raw.name d.source w && !d.tables.any fun t => t.table == w && t.expires.loses).map fun w =>
    (d.raw.name, "partition expiration", "a statement around the query makes the table " ++ w ++ " anew and a later one reads it, and the project declares that rows of this table go away by age (expires); rows that go in between have no rule here. " ++
      "Declare the table as a dependency of the node and write TRUNCATE TABLE and INSERT instead of making it anew, or send all these statements in an operation")

/-- 意味: 変換に、`Delivered.notices` の警告を加えたもの。宣言された期限を使っていなければ（`agedBeside?`）、断る。 -/
def noticed (ages : List Schema.Table) (done : List Done) : M Delivered → M Delivered
  | .ok d => match agedBeside? ages done with
    | some (n, c, t) => stopUnsupported n c t
    | none => .ok { d with warnings := d.warnings ++ d.notices ages done }
  | .error e => .error e

/-- The end of the rounds: the requests still needed, or the conversion of the whole pipeline. -/
def finished (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Progress) : M Delivered :=
  if !p.needed.isEmpty then stopNeed i.responses p.needed
  else if p.done.length ≠ f.static.sqls.length then stopFailed "a node of the closure could be neither converted nor asked for"
  else match declaredFault? f p.done with
  | some t => stopInput t
  | none =>
    match GoogleSql.Tree.Stages.conv (finalDecls f p.done) (treesOf p.done) f.static.tr.name with
    | .error r => stopReasons f.static.tr.name r
    | .ok cs =>
      match (cs.findSome? fun x => (outputFault? f x).map (x.name, ·)).or
          (pastFault? (usedInputs f p.done ++ p.done.flatMap fun d => leftTables d.raw.name d.source) (cs.map fun x => (x.name, x.cols, x.stage))) with
      | some (n, t) => stopUnsupported n "SQL" t
      | none =>
        match (cachedFault? (f.static.sources.map (·.table)) p.done cs).or ((crossFault? f.static.tr.name f.static.drops f.static.files f.static.report.reading.writers f.static.report.reading.besides f.static.content.nodes f.contracts p.done cs).or (makerFault? f.static.report.reading.writers f.static.content.nodes p.done)) with
        | some (n, c, t) => stopUnsupported n c t
        | none =>
          let d := assembled sha i f p cs
          if d.Checked then noticed f.ages p.done (besided p.done (spanned p.done (separated f.contracts d))) else stopFailed "the converted pipeline does not pass its own checks"

/-- 意味: 1 段の判定。成功した変換か、それ以外の終わり。 -/
def run (sha : ByteArray → String) (i : StepInput) : M (Cli.Format × Bool × Delivered) :=
  match fixed sha i with
  | .error e => .error e
  | .ok f =>
    match Descriptors.ofFileDescriptorSet i.descriptor with
    | .error e => stopFailed ("the descriptor set cannot be read: " ++ e)
    | .ok ds =>
      match prepared sha ds i.responses f with
      | .error e => .error e
      | .ok mg =>
        match mg.1.foldlM (nodeStep sha ds i.responses f mg.2) ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], [], []⟩ with
        | .error e => .error e
        | .ok p =>
          match finished sha i f (p.settled f.static.tr.name) with
          | .error e => .error e
          | .ok d => .ok (f.static.inv.format, (f.static.inv.get .out).isSome, d)

/-! ## The answer of a step -/

/-- 意味: 1 段の答え。解析器への要求（`need`）、`read` の規則による拒否（その結果のまま）、変換の
規則による終了（結果と文）、成功した変換、のいずれか。 -/
inductive StepOutput where
  /-- The requests still needed; never empty. `roundsLeft` is an upper bound of the number
  of further `need` answers of the run once these requests are answered. -/
  | need (requests : List Request) (roundsLeft : Nat)
  /-- The reading refused: the answer of `read`, unchanged. -/
  | refused (answer : Answer)
  /-- The translation ends without a result. -/
  | stopped (outcome : Cli.Outcome) (message : String)
  /-- The translation succeeded. `toFile` says whether an output directory was named. -/
  | done (format : Cli.Format) (toFile : Bool) (result : Delivered)

/-- 意味: 終了の結果（要求のときは「なし」）。終了コードはここから決まる。 -/
def StepOutput.outcome? : StepOutput → Option Cli.Outcome
  | .need _ _ => none
  | .refused a => some a.outcome
  | .stopped o _ => some o
  | .done _ _ _ => some .delivered

/-- **The end of a run, as the shell prints it.** A successful translation is written to
the standard output; in the Lean format the first statement goes to the standard error,
because the standard output is Lean source. With `--out`, the translation is written
instead as the one file `outputFileName` into the named directory (the write is subject
to `Flowtract.Effects.allowed`: the directory is none the invocation reads, and an
existing file is replaced only with `--overwrite yes`), nothing goes to the standard
output and the first statement goes to the standard error. A run that does not end with
exit code 0 writes no file (`final_file_only_on_success`).
Every other end prints one line on the standard error and nothing on the standard
output. `readMessage` is the one-line text of a refusal of the reading, the same text
`flowtract read` prints.

意味: 実行の終わりにシェルが出すもの。成功した変換は標準出力に書く（Lean の形式では、最初の文は
標準エラーに出す）。`--out` があるときは、標準出力の代わりに、指定されたディレクトリの決まった名前の
ファイル 1 つに書き、最初の文は標準エラーに出す。それ以外の終了は、標準エラーに 1 行だけ出し、標準
出力には何も出さない。終了コードが 0 でない実行は、ファイルを書かない。 -/
def StepOutput.final? (readMessage : Answer → String) : StepOutput → Option Final
  | .need _ _ => none
  | .refused a => some ⟨Cli.exitCode a.outcome, "", readMessage a ++ "\n", none⟩
  | .stopped o m => some ⟨Cli.exitCode o, "", m ++ "\n", none⟩
  | .done f true t =>
    some ⟨0, "", t.message ++ "\n",
      some (outputFileName f, match f with
        | .lean => t.render
        | _ => renderJson t.toJson ++ "\n")⟩
  | .done .lean false t => some ⟨0, t.render, t.message ++ "\n", none⟩
  | .done _ false t => some ⟨0, renderJson t.toJson ++ "\n", "", none⟩

/-- 題名: 変換の実行の終わりが書くファイルを持つなら、終了コードは 0 である

A run that does not end with exit code 0 names no file to write.

意味: 終了コードが 0 でない実行は、書くファイルを持たない。 -/
theorem final_file_only_on_success (readMessage : Answer → String) (o : StepOutput) (f : Final)
    (h : o.final? readMessage = some f) (hf : f.file.isSome) : f.exit = 0 := by
  cases o with
  | need => cases h
  | refused a => cases h; cases hf
  | stopped o m => cases h; cases hf
  | done fmt toFile t =>
    cases toFile <;> cases fmt <;> simp only [StepOutput.final?, Option.some.injEq] at h <;>
      subst h <;> first | rfl | cases hf

def Stop.output : Stop → StepOutput
  | .need requests roundsLeft => .need requests roundsLeft
  | .refused answer => .refused answer
  | .stopped outcome message => .stopped outcome message

/-- The end of a run that the command line alone decides, if it decides one. The shell may
ask for it before it starts anything else; `step` makes the same judgement first.

意味: コマンドラインだけで決まる実行の終わり（あれば）。シェルは、ほかの何かを始める前にこれを
求めてよい。`step` も最初に同じ判定をする。 -/
def invocationFault? (options : List (String × String)) : Option StepOutput :=
  match invocation options with
  | .ok _ => none
  | .error o => some o.output

/-- **The judgement of the command line alone, with the limits of the run.** Either the end
of the run (`invocationFault?`), or the limits the shell applies to everything it starts
and the two ends for a run a limit stops.

意味: コマンドラインだけの判定と、実行の上限。実行の終わり（あれば）か、シェルが起動するものすべてに
課す上限と、上限で止めたときの 2 通りの実行の終わり。 -/
def proceed? (options : List (String × String)) : Except StepOutput Proceed :=
  match invocation options with
  | .error o => .error o.output
  | .ok inv =>
    .ok ⟨inv.limits, interruptedFinal inv.limits .time, interruptedFinal inv.limits .memory,
      interruptedFinal inv.limits .memory .buildFailed⟩

/-- **One step of the operation `translate`.** `sha` computes the SHA-256 of bytes, in lower-case hexadecimal.

意味: 操作 `translate` の 1 段。シェルが渡したものから、解析器への次の要求か、実行の終わりを決める。状態を持たず、同じ入力には
同じ答えを返す。 -/
def step (sha : ByteArray → String) (i : StepInput) : StepOutput :=
  match run sha i with
  | .ok (format, toFile, d) => .done format toFile d
  | .error e => e.output

theorem step_done {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}
    (h : step sha i = .done format toFile d) : run sha i = .ok (format, toFile, d) := by
  unfold step at h
  split at h
  · cases h; assumption
  · rename_i e _; cases e <;> cases h

end Flowtract.Translate

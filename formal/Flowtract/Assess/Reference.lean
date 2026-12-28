import Flowtract.Adapter.Order
import Flowtract.Assess.Feature

/-!
# Flowtract.Assess.Reference — what a table is that the SQL reads and the node does not declare

A read of a table that is not among the declared dependencies has different causes, and each has a remedy of its own. The order in which the nodes run is that of
`Flowtract.Adapter.Order`; here only the reads that remain are told apart:

* the table of a node that waits for the reader, or for which no order is declared;
* the table of the node itself, read by the query that creates it (`SelfRead`);
* a view in which BigQuery describes tables or jobs;
* a name that is neither a node nor a declared source.

**What the artifact does not say is not claimed.** Whether a table is there before a run cannot be seen in it. The texts say what happens in a run without the table and in a run with it, never which of
the two will be the case. No text advises that a node be declared a dependency of itself: no tool accepts it.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (RawNode Writer RunPath Piece wordsOf createdAt? pathAt)

/-! ## A query that creates a table and reads it -/

/-- What makes the table of a node before the query that creates it reads it.

意味: ノードのテーブルを作るクエリが、自分のテーブルを読むとき、その前にテーブルを作るものがあるか。 -/
inductive SelfRead where
  /-- 意味: 同じノードの、前の文が作る。SQL の誤りではない。 -/
  | madeFirst
  /-- 意味: 作るものが、成果物のどこにも見つからない。テーブルの無い実行では、必ず失敗する。 -/
  | absentFails
  /-- 意味: 作るかもしれないものがあり、成果物からは決まらない。`candidates` は、それを述べた句。 -/
  | undecided (candidates : List String)
  deriving DecidableEq, Repr

/-- 意味: 語の並びの、文の初めになる所から後の部分。`start` は、文の初めにいるか。 -/
def statementStarts : (start : Bool) → List Adapter.Word → List (List Adapter.Word)
  | _, [] => []
  | start, w :: ws => (if start then [w :: ws] else []) ++ statementStarts w.opens ws

/-- 意味: SQL の文字列に、テーブル `own` を作る文（一時テーブルを作る文は除く）があること。名前は、大文字と小文字を区別せず、書かれていない部分は合うものとする。 -/
def createsTable (own text : String) : Bool :=
  (statementStarts true (wordsOf text)).any fun ws => ((createdAt? ws []).bind pathAt).any fun p =>
    GoogleSql.mayName p.1.toLower own.toLower || (!p.1.contains '.' && (Adapter.Word.name own).parts.getLast? == (Adapter.Word.name p.1).parts.getLast?)

/-- 意味: 文の初めの語のうち、その文が何を作るかが、または、中の文が実行されるかが、文字列からは決まらないものと、その呼び方。 -/
def openWords : List (String × String) :=
  [("call", "a CALL"), ("execute", "an EXECUTE IMMEDIATE"), ("if", "an IF statement"), ("case", "a CASE statement"), ("loop", "a loop"), ("while", "a loop"), ("for", "a loop"), ("repeat", "a loop")]

/-- 意味: SQL の文字列の文のうち、何を作るかが文字列からは決まらないものの呼び方。 -/
def openStatements (text : String) : List String :=
  ((statementStarts true (wordsOf text)).filterMap fun ws => ws.head?.bind fun w => (openWords.find? fun x => w.is x.1).map (·.2)).eraseDups

/-- 意味: 実行 `path` で、ノードのクエリより前に送る SQL。 -/
def textsBefore (n : RawNode) (path : RunPath) : List String :=
  ((n.runs.on path).flatten.takeWhile (· != .main)).filterMap fun | .sql _ t => some t | .main => none

/-- 意味: ノード `n` のテーブルを、実行 `path` でクエリが読む前に作るもの。`others` は、プロジェクトのほかの要素の文。 -/
def selfRead (others : List Writer) (n : RawNode) (path : RunPath) : SelfRead :=
  let before := textsBefore n path
  let unsure := (before.flatMap openStatements).eraseDups
  if before.any (createsTable n.name) && unsure.isEmpty then .madeFirst else
  match (unsure.map (· ++ " that this node sends before the query")) ++
      (others.filter fun w => w.name != n.name && w.texts.any (createsTable n.name)).map fun w => "the SQL of " ++ w.name with
  | [] => .absentFails
  | cs => .undecided cs

/-- 題名: 「テーブルの無い実行では必ず失敗する」と述べるのは、クエリより前に送る文にも、ほかの要素の文にも、そのテーブルを作る文が見つからず、何を作るかの決まらない文も無いときだけである

変数:
* `others` — プロジェクトのほかの要素の文
* `n` — ノード
* `path` — 実行の種類 -/
theorem absentFails_only {others : List Writer} {n : RawNode} {path : RunPath} (h : selfRead others n path = .absentFails) :
    (∀ t ∈ textsBefore n path, createsTable n.name t = false ∧ openStatements t = []) ∧
      ∀ w ∈ others, w.name ≠ n.name → ∀ t ∈ w.texts, createsTable n.name t = false := by
  unfold selfRead at h
  dsimp only at h
  split at h
  · cases h
  rename_i hm
  split at h
  · rename_i hc
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 hc
    have h1 := List.map_eq_nil_iff.1 h1
    have h2 := List.map_eq_nil_iff.1 h2
    have hu : ∀ t ∈ textsBefore n path, openStatements t = [] := fun t ht => List.eq_nil_iff_forall_not_mem.2 fun x hx =>
      List.not_mem_nil (h1 ▸ List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨t, ht, hx⟩))
    refine ⟨fun t ht => ⟨?_, hu t ht⟩, fun w hw hn t ht => ?_⟩
    · cases e : createsTable n.name t with
      | false => rfl
      | true => exact absurd (by rw [h1]; simpa using ⟨t, ht, e⟩) hm
    · cases e : createsTable n.name t with
      | false => rfl
      | true => exact absurd (List.mem_filter.2 ⟨hw, by simpa using ⟨hn, t, ht, e⟩⟩) (h2 ▸ List.not_mem_nil)
  · cases h

/-- 意味: 自分のテーブルを読むクエリの直し方。 -/
def selfRemedy (n : RawNode) : String :=
  (if n.kind == .incremental then
    " If only the update is meant to read the earlier rows, put the part that reads them inside ${when(incremental(), ...)} (dbt: is_incremental()); not so if a full refresh has to keep the earlier rows."
   else "") ++
  " If the query itself has to read them, make the table before the query (CREATE TABLE IF NOT EXISTS with the same columns, partitioning and clustering); Flowtract does not follow this form in a creation query yet."

/-- 意味: 自分のテーブルを読むクエリについて、分かること。 -/
def selfText (n : RawNode) (c : SelfRead) : String :=
  let reads := "the query that creates " ++ n.name ++ " reads this table itself"
  if n.kind == .view then reads ++ ": a view cannot be defined by itself, so the statement is refused" else
  match c with
  | .madeFirst => reads ++ ". An earlier statement of the same node makes the table, so this is no error of the SQL; Flowtract does not follow such a creation query yet"
  | .absentFails => reads ++ ", and nothing in the artifact is seen to make the table first. " ++
      (if n.incremental.any (·.fullRefresh == .never) then "The project never rebuilds the table, so this query runs only when the table is absent, and then it fails."
       else "In a run without the table it always fails; where the table is there, " ++ (if n.kind == .incremental then "a full refresh" else "the run") ++ " reads the rows of earlier runs. Whether the table exists is not known from the artifact.") ++ selfRemedy n
  | .undecided cs => reads ++ ". Whether the table is there by then cannot be told from the artifact; it may be made by " ++ "; or by ".intercalate cs ++
      ". Look whether one of these makes the table in every run in which it is absent. If none does, the first run fails." ++ selfRemedy n

/-- 意味: 自分のテーブルを読むことの、妨げの種類。 -/
def SelfRead.matter : SelfRead → Matter
  | .madeFirst => .ownTableMade
  | .absentFails => .ownTableAbsent
  | .undecided _ => .ownTableUnsure

/-- 意味: ノードがクエリの前後に送る文が自分のテーブルを読むことの、妨げの種類。どの文が先かは、ここでは分からない。 -/
def SelfRead.statement : SelfRead → Matter
  | .absentFails => .ownTableAbsent
  | _ => .ownTableUnsure

/-- 意味: ノードがクエリの前後に送る文が、まだ在ると分からない所で自分のテーブルを読むか変えることについて、分かること。 -/
def ownStatementText (n : RawNode) (c : SelfRead) : String :=
  "a statement that is sent before or after the query of " ++ n.name ++ " reads or changes this table itself, " ++
    (match c with
    | .absentFails => "and nothing in the artifact is seen to make the table first. In a run without the table it always fails; where the table is there, it finds the rows of earlier runs. Whether the table exists is not known from the artifact."
    | .madeFirst => "and whether the table is there by then cannot be told: another statement of the node makes it, and Flowtract does not follow the statements to that point."
    | .undecided cs => "and whether the table is there by then cannot be told from the artifact; it may be made by " ++ "; or by ".intercalate cs ++ ".") ++
    " A statement that is meant for the update only belongs inside ${when(incremental(), ...)} (dbt: a hook that does nothing unless is_incremental()); one that every run needs has to follow a CREATE TABLE IF NOT EXISTS with the columns, partitioning and clustering of the table"

/-- 意味: 自分のテーブルを、まだ在ると分からない所で読むことについての妨げか。 -/
def Feature.ownRead (f : Feature) : Bool := [Matter.ownTableMade, .ownTableAbsent, .ownTableUnsure].any fun m => f == .matter m

/-! ## A name nobody declares -/

/-- 意味: ノードにもソースにも無い名前 `t` に似た、宣言された名前。大文字と小文字だけが違うものと、テーブルの名前が同じもの。 -/
def nearNames (names : List String) (t : String) : List String :=
  let last (s : String) : Option String := (s.toLower.splitOn ".").getLast?
  match names.filter fun x => x != t && x.toLower == t.toLower with
  | [] => (names.filter fun x => x != t && last x == last t).take 3
  | xs => xs

theorem nearNames_known {names : List String} {t x : String} (h : x ∈ nearNames names t) : x ∈ names ∧ x ≠ t := by
  unfold nearNames at h
  dsimp only at h
  split at h
  · have := (List.mem_filter.1 (List.mem_of_mem_take h)).2
    exact ⟨(List.mem_filter.1 (List.mem_of_mem_take h)).1, by simp at this; exact this.1⟩
  · have := (List.mem_filter.1 h).2
    exact ⟨(List.mem_filter.1 h).1, by simp at this; exact this.1⟩

/-- 意味: ノードにもソースにも無い名前 `t` について、分かること。 -/
def unknownText (names : List String) (t : String) : String :=
  "the SQL reads " ++ t ++ ", which is neither a node nor a declared source of the project" ++
    match nearNames names t with
    | [] => ". Declare it as a source, if it is made outside the project"
    | xs => ". The project has " ++ ", ".intercalate xs ++ ": look whether that table is meant (a table is named by its full name, in the same letter case); otherwise declare " ++ t ++ " as a source"

/-- 意味: BigQuery が、テーブルやジョブについての情報を答えるビュー `t` について、分かること。 -/
def metadataText (t : String) : String :=
  "the SQL reads " ++ t ++ ", in which BigQuery describes tables or jobs. Its rows follow from what was run, and Flowtract does not derive them. " ++
    (if Schema.metadataNameOk t then "It can be declared as a source with its columns, and is then an external input about whose rows only stated premises are known"
     else "To be declared as a source it has to be named in full, with the project")

end Flowtract.Assess

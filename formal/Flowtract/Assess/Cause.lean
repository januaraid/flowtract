import Flowtract.Assess.Refused

/-!
# Flowtract.Assess.Cause — whose limit an obstacle is, how sure that is, and what to do

An obstacle says what was found. Its cause says whether this is a defect of the project, information that was not given, a contract that is missing, or a limit of
Flowtract — and only as firmly as the evidence allows. A statement that the analyzer refuses can have several causes that nothing in the input tells apart: they are given as
candidates, with how to tell. What was seen only in the words of the SQL, or under an assumed type, is a candidate too.

**Never claimed**: that the cause shown is the only one, or that a table is within the range once it is repaired.
-/

namespace Flowtract.Assess

/-- 意味: 妨げが、何の限界か。直す人も、ここから決まる。 -/
inductive Limit where
  | project
  | information
  | contract
  | flowtract
  deriving DecidableEq, Repr

def Limit.word : Limit → String
  | .project => "project"
  | .information => "missingInformation"
  | .contract => "contract"
  | .flowtract => "flowtract"

/-- What it is, and who repairs it. -/
def Limit.text : Limit → String
  | .project => "a defect of the project, repaired there"
  | .information => "information that was not given: the user gives it"
  | .contract => "an external contract, declared or corrected in the Lean project"
  | .flowtract => "a limit of Flowtract: write the SQL in another way, or report it"

/-- 意味: 原因が、どこまで分かっているか。 -/
inductive Certainty where
  | confirmed
  | candidates
  | unknown
  deriving DecidableEq, Repr

def Certainty.word : Certainty → String
  | .confirmed => "confirmed"
  | .candidates => "candidates"
  | .unknown => "unknown"

/-- 意味: 原因 1 つ。何の限界か。候補なら、そうであるときの見分け方。 -/
structure Candidate where
  limit : Limit
  tell : String := ""
  deriving DecidableEq, Repr

/-- 意味: 妨げの原因。どこまで分かっているかと、その原因か候補。 -/
structure Cause where
  certainty : Certainty
  of : List Candidate
  deriving DecidableEq, Repr

/-- 意味: 解析の結果か、成果物か、変換から分かったことか。SQL の字面だけや、型か列を仮定した解析から分かったことは、入らない。契約の無い関数を、それを作る文の書いた型で宣言した解析も、入らない。呼び出しと、作る文のどちらが違うのかは、決まらないためである。 -/
def Basis.seen : Basis → Bool
  | .artifact | .analysis | .conversion => true
  | .syntaxOnly | .provisional | .statedType | .assumedColumns => false

/-- 意味: 原因が 1 つに決まっている妨げの、その原因。`seen` でなければ、候補とする。 -/
def Cause.one (b : Basis) (l : Limit) : Cause :=
  if b.seen then ⟨.confirmed, [⟨l, ""⟩]⟩
  else ⟨.candidates, [⟨l, match b with
    | .provisional => "seen in an analysis with an assumed type of an unknown function; another type can give another result"
    | .statedType => "seen in an analysis in which a function without an external contract has the result type that the project writes for it; the calls were compared with the argument types of that statement, except for ANY TYPE, so either the call or the statement can be what is wrong"
    | .assumedColumns => "seen in an analysis with the columns that the metadata state for a table of the project; other columns can give another result"
    | _ => "seen in the words of the SQL only; the statement was not analysed"⟩]⟩

/-- 意味: 種別 `kind` のノードの妨げ `o` の原因。 -/
def cause (kind : String) (o : Obstacle) : Cause :=
  if (refusal? kind o).isSome then .one o.basis .project else
  match o.feature with
  | .matter .rejected => ⟨.candidates, [
      ⟨.project, "the SQL is not valid: BigQuery refuses it too, with a message of the same content"⟩,
      ⟨.information, "a declared schema or the given metadata differ from the real table: compare the names and types in the message with the table"⟩,
      ⟨.flowtract, "BigQuery runs the statement and the columns are right: the analyzer build does not know the feature"⟩]⟩
  | .matter .unorderedRead => ⟨.candidates, [
      ⟨.project, "the rows of the same run are meant: the dependency has to be declared"⟩,
      ⟨.flowtract, "the rows of earlier runs are meant: this is not supported in this place"⟩]⟩
  | .matter .ownTableUnsure => ⟨.candidates, [
      ⟨.project, "nothing makes the table in a run in which it is absent: the first run fails"⟩,
      ⟨.flowtract, "something makes the table first: this is not followed yet"⟩]⟩
  | .matter .unknownTable => ⟨.candidates, [
      ⟨.project, "the name is misspelt, or names a table that is not there"⟩,
      ⟨.information, "the table is made outside the project: declare it as a source"⟩]⟩
  | .matter .dependencies => ⟨.candidates, [⟨.project, "the declared dependencies do not cover what the SQL reads: see the text"⟩]⟩
  | .userFunction | .unknownFunction => ⟨.candidates, [
      ⟨.project, "there is no function of this name: it is misspelt, or its definition is missing"⟩,
      ⟨if o.cls = .additionalDefinition then .contract else .flowtract, "BigQuery has the function, or it is defined outside the project"⟩]⟩
  | .matter .notExamined | .matter .toolFailure | .matter .unusableInput | .matter .upstreamColumns | .matter .assumedColumns | .matter .statedColumns => ⟨.unknown, []⟩
  | .matter .contractList | .matter .contractMismatch => .one o.basis .contract
  | f =>
    if f.lacks then .one o.basis .information else
    match f.cls with
    | .additionalDefinition => .one o.basis .contract
    | .defectiveInput => .one o.basis .project
    | .unsupported => .one o.basis .flowtract
    | _ => ⟨.unknown, []⟩

/-- 題名: 「確定」とされる原因はちょうど 1 つで、成果物の記載か、解析か、変換の結果に基づく。解析器が文を断ったこと、調べられなかったこと、道具の失敗の原因は、「確定」とされない

**A cause is asserted only from what the artifact, the analysis of the statement or the conversion shows.** Whether it is the only cause is not claimed.

変数:
* `kind` — ノードの種別
* `o` — 妨げ -/
theorem confirmed_seen {kind : String} {o : Obstacle} (h : (cause kind o).certainty = .confirmed) :
    o.basis.seen = true ∧ (∃ c, (cause kind o).of = [c]) ∧
      (refusal? kind o = none → ∀ m ∈ [Matter.rejected, .notExamined, .toolFailure, .upstreamColumns, .assumedColumns, .statedColumns, .unorderedRead, .ownTableUnsure, .unknownTable], o.feature ≠ .matter m) := by
  have one : ∀ {b l}, (Cause.one b l).certainty = .confirmed → b.seen = true ∧ ∃ c, (Cause.one b l).of = [c] := by
    intro b l h
    unfold Cause.one at h ⊢
    split at h
    · rename_i hb
      exact ⟨hb, by simp [hb]⟩
    · cases h
  have key : (cause kind o).certainty = .confirmed → ∃ l, cause kind o = .one o.basis l := by
    unfold cause
    repeat' split
    all_goals first | exact fun _ => ⟨_, rfl⟩ | exact fun h => nomatch h
  obtain ⟨l, hl⟩ := key h
  have hs := one (hl ▸ h)
  refine ⟨hs.1, hl ▸ hs.2, fun hr m hm hf => ?_⟩
  unfold cause at h
  simp only [hr, Option.isSome_none, Bool.false_eq_true, ite_false] at h
  rw [hf] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h

/-- 意味: 原因について書く文。 -/
def Cause.text (c : Cause) : String :=
  match c.certainty with
  | .confirmed => "cause: " ++ "; ".intercalate (c.of.map (·.limit.text))
  | .candidates => "possible causes: " ++ "; or ".intercalate (c.of.map fun x => x.limit.text ++ " (" ++ x.tell ++ ")")
  | .unknown => "whose limit this is, is not known"

/-- 意味: 種別 `kind` のノードの妨げ `o` について、もとの妨げのある場所か、原因を述べた文。ほかの妨げの結果にすぎないものには、原因を書かない。もとの所に書いてある。 -/
def causeText (kind : String) (o : Obstacle) : String :=
  if o.roots.isEmpty then (cause kind o).text
  else "not counted again: it comes from " ++ ", ".intercalate o.roots ++ "; see the obstacles there"

end Flowtract.Assess

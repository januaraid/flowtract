import Flowtract.Translate
import Flowtract.Assess.Lookup

/-!
# Flowtract.Assess.Kept — requests, digests and answers of round A, once per run

The conversion of a target encodes two requests for each node of its closure, reads one answer, and takes four
SHA-256 values. For the other targets of the same run all of this is the same. What is kept here carries the proof
that the definition of `Translate` it stands for gives it; where a kept value is about something else, that
definition is run. So **every function here is equal to the one of `Translate`**, for whatever was kept.
-/

namespace Flowtract.Assess

open Flowtract.Adapter (RawNode)
open Flowtract.Translate (M ContractDecl Response Mentioned)

/-- 意味: 2 つのバイト列が等しいか。同じ値を指していれば、中身を比べずに済む。 -/
def sameBytes (a b : ByteArray) : Bool := withPtrEq a b (fun _ => decide (a = b)) (by intro h; simp [h])

theorem sameBytes_iff {a b : ByteArray} : sameBytes a b = true ↔ a = b := by
  simp [sameBytes, withPtrEq]

/-! ## Digests -/

/-- 意味: バイト列と、その SHA-256。 -/
structure Digest (sha : ByteArray → String) where
  bytes : ByteArray
  value : String
  same : value = sha bytes

def Digest.of (sha : ByteArray → String) (b : ByteArray) : Digest sha := ⟨b, sha b, rfl⟩

/-- 意味: SHA-256。すでに求めたものがこのバイト列についてのものなら、それを使う。 -/
def digest (sha : ByteArray → String) (k : Option (Digest sha)) (b : ByteArray) : String :=
  match k with
  | some d => if sameBytes d.bytes b then d.value else sha b
  | none => sha b

theorem digest_eq (sha : ByteArray → String) (k : Option (Digest sha)) (b : ByteArray) : digest sha k b = sha b := by
  unfold digest
  split
  · rename_i d
    split
    · rename_i h; rw [d.same, sameBytes_iff.1 h]
    · rfl
  · rfl

/-! ## What is kept of a node -/

/-- 意味: 1 つのノードについて、第 A 段の要求と答え、第 B 段の要求と、それぞれの SHA-256。`sql` は第 A 段で名前を調べる文、`sent` は第 B 段で解析する文（ツールが設定から
書き足す句を持つので、`sql` と違うことがある）。証明は、`translate` の関数が同じ値を
返すこと。 -/
structure Kept (sha : ByteArray → String) (ds : Proto.Descriptors) (cs : List ContractDecl) where
  node : String
  sql : String
  asked : Translate.Request
  askedOk : Translate.encodeRequest ds (Translate.namesId node) .extractTableNames
    (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings sql) = .ok asked
  answer : ByteArray
  tree : Proto.Msg
  names : List String
  decoded : Proto.decode ds asked.entry.responseType answer = .ok tree
  listed : GoogleSql.Analyzer.tableNames? tree = some names
  tables : List Schema.Table
  sent : String
  request : Translate.Request
  requestOk : Translate.request ds tables cs node sent = .ok request
  askedDigest : Digest sha
  answerDigest : Digest sha
  requestDigest : Digest sha
  replyDigest : Digest sha

/-- 意味: ノード 1 つの要求と答えを、1 回だけ計算する。`sql` と `sent` は 2 つの段の文、`answer` は第 A 段の答え、`reply` は第 B 段の答え、`tables` は文の解析のときに宣言する表。 -/
def Kept.of (sha : ByteArray → String) (ds : Proto.Descriptors) (cs : List ContractDecl) (node sql sent : String) (answer reply : ByteArray)
    (tables : List Schema.Table) : Option (Kept sha ds cs) :=
  match h1 : Translate.encodeRequest ds (Translate.namesId node) .extractTableNames
      (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings sql) with
  | .error _ => none
  | .ok asked =>
    match h2 : Proto.decode ds asked.entry.responseType answer with
    | .error _ => none
    | .ok tree =>
      match h3 : GoogleSql.Analyzer.tableNames? tree, h4 : Translate.request ds tables cs node sent with
      | some names, .ok request =>
        some { node, sql, asked, askedOk := h1, answer, tree, names, decoded := h2, listed := h3, tables, sent, request, requestOk := h4
               askedDigest := .of sha asked.payload, answerDigest := .of sha answer
               requestDigest := .of sha request.payload, replyDigest := .of sha reply }
      | _, _ => none

section
variable {sha : ByteArray → String} {ds : Proto.Descriptors} {cs : List ContractDecl}

/-- `Translate.request`, with what was kept. -/
def request (k : Option (Kept sha ds cs)) (tables : List Schema.Table) (node sql : String) : M Translate.Request :=
  match k with
  | some k => if k.node = node ∧ k.sent = sql ∧ k.tables = tables then .ok k.request else Translate.request ds tables cs node sql
  | none => Translate.request ds tables cs node sql

theorem request_eq (k : Option (Kept sha ds cs)) (tables : List Schema.Table) (node sql : String) :
    request k tables node sql = Translate.request ds tables cs node sql := by
  unfold request
  split
  · rename_i k
    split
    · rename_i h; obtain ⟨rfl, rfl, rfl⟩ := h; exact k.requestOk.symm
    · rfl
  · rfl

/-- `Translate.namesRequests`, with what was kept. -/
def namesRequests (keep : String → Option (Kept sha ds cs)) (sqls : List (RawNode × String)) : M (List Translate.Request) :=
  sqls.mapM fun x =>
    let plain := fun _ : Unit => Translate.encodeRequest ds (Translate.namesId x.1.name) .extractTableNames
      (GoogleSql.Analyzer.extractRequest GoogleSql.Analyzer.settings (Translate.namesText x))
    match keep x.1.name with
    | some k => if k.node = x.1.name ∧ k.sql = Translate.namesText x then .ok k.asked else plain ()
    | none => plain ()

theorem namesRequests_eq (keep : String → Option (Kept sha ds cs)) (sqls : List (RawNode × String)) :
    namesRequests keep sqls = Translate.namesRequests ds sqls := by
  unfold namesRequests Translate.namesRequests
  congr 1
  funext x
  dsimp only
  split
  · rename_i k _
    split
    · rename_i h; rw [← h.1, ← h.2]; exact k.askedOk.symm
    · rfl
  · rfl

/-! ## Round A -/

/-- 意味: 第 A 段の答え 1 つ。`look` は、要求の識別名から答えを引くもの。 -/
def namesAnswer (ds : Proto.Descriptors) (responses : List Response) (node : String) (r : Translate.Request) (say : String → String) : M (Option (List String × ByteArray)) := do
  match ← Translate.answerOf ds responses node r say with
  | none => pure none
  | some (m, payload) =>
    match GoogleSql.Analyzer.tableNames? m with
    | some names => pure (some (names, payload))
    | none => Translate.stopFailed ("request " ++ r.id ++ ": the answer is not a list of table names")

def namesAnswer' (keep : String → Option (Kept sha ds cs)) (look : String → Option Response) (responses : List Response) (node : String) (r : Translate.Request)
    (say : String → String) : M (Option (List String × ByteArray)) :=
  match keep node, look r.id with
  | some k, some ⟨_, .answer 0 payload⟩ =>
    if sameBytes k.answer payload = true ∧ r.entry = k.asked.entry then .ok (some (k.names, k.answer)) else namesAnswer ds responses node r say
  | _, _ => namesAnswer ds responses node r say

theorem answerOf_ok {responses : List Response} {node : String} {r : Translate.Request} {say : String → String} {id : String} {payload : ByteArray} {m : Proto.Msg}
    (hr : responses.find? (·.id == r.id) = some ⟨id, .answer 0 payload⟩) (hm : Proto.decode ds r.entry.responseType payload = .ok m) :
    Translate.answerOf ds responses node r say = .ok (some (m, payload)) := by
  unfold Translate.answerOf
  rw [hr]; dsimp only
  split
  · rename_i h; cases h
  · rename_i h; cases h; rw [hm]
  all_goals first | exact absurd rfl (by assumption) | (rename_i h; cases h; done) | (rename_i h; cases h; exact absurd rfl (by assumption))

theorem namesAnswer_eq (keep : String → Option (Kept sha ds cs)) {look : String → Option Response} {responses : List Response}
    (hl : ∀ id, look id = responses.find? (·.id == id)) (node : String) (r : Translate.Request) (say : String → String) :
    namesAnswer' keep look responses node r say = namesAnswer ds responses node r say := by
  unfold namesAnswer'
  split
  · rename_i k id payload _ hr
    split
    · rename_i h
      obtain ⟨h1, h2⟩ := h
      have h1 := sameBytes_iff.1 h1
      rw [hl] at hr
      unfold namesAnswer
      rw [answerOf_ok (m := k.tree) hr (by rw [h2, ← h1]; exact k.decoded)]
      simp only [bind, Except.bind, k.listed, h1]
      rfl
    · rfl
  · rfl

/-- `Translate.roundA`, with what was kept. -/
def roundA (keep : String → Option (Kept sha ds cs)) (look : String → Option Response) (responses : List Response) (sqls : List (RawNode × String))
    (asked : List Translate.Request) : M (List Mentioned) := do
  let namesAnswers ← (sqls.zip asked).mapM fun ((n, sql), r) =>
    match namesAnswer' keep look responses n.name r (Translate.alonePlaces n sql) with
    | .error e => .error e
    | .ok a => .ok (n, sql, r, a)
  let missing := namesAnswers.filterMap fun (_, _, r, a) => if a.isNone then some r else none
  if !missing.isEmpty then Translate.stopNeed responses missing
  let _ ← namesAnswers.mapM fun (n, _, _, a) => Translate.readsNoAssertion n (a.map (·.1))
  pure (namesAnswers.filterMap fun (n, sql, r, a) =>
    a.map fun (names, payload) => ⟨n, sql, r, names, payload⟩)

theorem roundA_eq (keep : String → Option (Kept sha ds cs)) {look : String → Option Response} {responses : List Response}
    (hl : ∀ id, look id = responses.find? (·.id == id)) (sqls : List (RawNode × String)) (asked : List Translate.Request) :
    roundA keep look responses sqls asked = Translate.roundA ds responses sqls asked := by
  unfold roundA Translate.roundA
  congr 2
  funext x
  obtain ⟨⟨n, sql⟩, r⟩ := x
  dsimp only
  rw [namesAnswer_eq keep hl]
  unfold namesAnswer
  cases Translate.answerOf ds responses n.name r (Translate.alonePlaces n sql) with
  | error e => rfl
  | ok a =>
    cases a with
    | none => rfl
    | some a =>
      simp only [bind, Except.bind]
      cases GoogleSql.Analyzer.tableNames? a.1 <;> rfl

/-- `Translate.checkResponses`, by tables. -/
def checkResponses (nodes : List RawNode) (responses : List Response) : M Unit := do
  let known := Lookup.setOf (nodes.flatMap fun n => [Translate.namesId n.name, Translate.analyzeId n.name])
  let scripts := (nodes.filter (!Translate.queryOnly ·)).flatMap fun n => ["parse:" ++ n.name ++ ":", "statement:" ++ n.name ++ ":"]
  if let some r := responses.find? fun r => !known.contains r.id && !scripts.any (r.id.startsWith ·) then
    Translate.stopFailed ("an answer to the request " ++ r.id ++ ", which was not asked")
  if !Lookup.distinct (responses.map (·.id)) then Translate.stopFailed "two answers to one request"

theorem checkResponses_eq (nodes : List RawNode) (responses : List Response) :
    checkResponses nodes responses = Translate.checkResponses nodes responses := by
  unfold checkResponses Translate.checkResponses
  simp only [Lookup.setOf_contains, Lookup.distinct_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  rfl

end
end Flowtract.Assess

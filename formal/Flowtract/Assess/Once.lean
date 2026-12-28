import Flowtract.Translate
import Std.Data.HashMap
import Flowtract.GoogleSql.Tree.Extend
import Flowtract.Assess.Kept
import Flowtract.Assess.Scripts

/-!
# Flowtract.Assess.Once — the query of a node is read and converted once per run

A node stands in the closure of many targets, and `Translate.run` reads and converts it for each of them. Within
one run nothing about it differs: the SQL, the answer of the analyzer, the contracts, the columns of what it reads.
`Once` holds what the statement of a node became, with the proof that the functions `translate` runs give the same;
`nodeStep` and `finished` are those of `Translate` with this result put in where it fits (`nodeStep_eq`,
`finished_eq`). Nothing is kept from one run to the next.

A node with an update or with SQL beside its query is read once too (`OnceStep`): what `Translate.scriptStep` gives for it stays the same with
more answers and more declarations (`scriptStep_keeps`). An operation is the exception: which tables it may write depends on the closure of the
target, so its statements are read again for every target. Converted again for every target whose closure has them, in `finished` only, are the
statements of such a node, a query that reads a table with a state before the run, whose tables get other names there, and a materialized view. A
query that reads or makes a table whose rows expire is converted once more with these rows written in (`Written`).
-/

namespace Flowtract.Assess

open Flowtract.GoogleSql (Keeps)
open Flowtract.GoogleSql.Tree (Stmt Layout Refusals)
open Flowtract.GoogleSql.Core (SqlType Rel Callee Views Closure)
open Flowtract.Translate (M ContractDecl Response Done Mentioned Exchange Fixed StepInput)

deriving instance DecidableEq for Layout
deriving instance DecidableEq for GoogleSql.Tree.Fading

def tableOf (l : List (String × Layout)) (n : String) : Option Layout := l.lookup n

/-- 意味: 変換が使う宣言。文から見えるテーブルは `tables`、契約は、`cs` のうち相手が `uses` に当たるもの。 -/
def declared (cs : List ContractDecl) (tables : String → Option Layout) (uses : Callee → Bool) : GoogleSql.Tree.Decls :=
  { Translate.treeDecls [] cs with tables, contracts := (cs.filter fun c => uses c.callee).map (·.contract) }

/-- 意味: 文 1 つの答え `m` について、外部で確認する前提の文。`translate` が加えるものと同じ。 -/
def notesOf (cs : List ContractDecl) (sql : String) (m : Proto.Msg) : List String :=
  GoogleSql.Tree.environmentNotes sql (GoogleSql.Tree.createdQuery m) ++ (Translate.treeDecls [] cs).env.claims (GoogleSql.Tree.createdQuery m)

theorem declared_contract (cs : List ContractDecl) (tables : String → Option Layout) (uses : Callee → Bool) (f : Callee) :
    (declared cs tables uses).core.contract? f = if uses f then (cs.map (·.contract)).find? (·.callee = f) else none := by
  unfold declared GoogleSql.Tree.Decls.core GoogleSql.Core.Decls.contract?
  dsimp only
  induction cs with
  | nil => cases uses f <;> rfl
  | cons c cs ih =>
    have hc : c.contract.callee = c.callee := rfl
    by_cases h : c.callee = f
    · cases hu : uses c.callee
      · rw [← h, hu] at ih ⊢
        simpa [hu] using ih
      · simp [hu, ← h, hc]
    · cases hu : uses c.callee <;> simp [hu, hc, h] <;> simpa using ih

/-- 意味: 文 `stmt` を 1 回変換した結果。列と計画と、変換が読んだテーブルの列。`cs` は契約。最後の 1 つは、`translate` の関数が同じ結果を返すことの証明。 -/
structure Turned (cs : List ContractDecl) where
  stmt : Stmt
  columns : List (String × SqlType)
  plan : Rel
  layouts : List (String × Layout)
  converted : stmt.conv (declared cs (tableOf layouts) plan.callees.contains) = .ok (columns, plan)

/-- The rows that an expiration can take away are written into the query before `finished` converts it (`Translate.losing`).

意味: 文 `s` に、期限で消えうる行を書き加えたものを、1 回変換した結果。`fades` は、行が消えるテーブル、`own` は、ノードが自分のテーブルに設定する期限。 -/
structure Written (cs : List ContractDecl) (s : Stmt) where
  fades : List GoogleSql.Tree.Fading
  own : Schema.Expiry
  turned : Turned cs
  same : turned.stmt = (s.lossy fades).loseRows own

/-- 意味: 文 `sql` の答え `m` を `translate` が読むときに、答えが挙げているテーブルの名前。 -/
def answerNames (sql : String) (m : Proto.Msg) : List String :=
  GoogleSql.Tree.scannedNames (GoogleSql.Tree.mapUnless (fun _ => false) (GoogleSql.Tree.statedMsg sql false) (GoogleSql.Tree.withoutSyntax (GoogleSql.Tree.createdQuery m)))

/-- What the statement of one node became in this run.

意味: この実行で、ノード 1 つの文が何になったか。解析器の答え、その木、変換の結果（列と計画）と、変換が読んだテーブルの列。`cs` は契約、
`ds` は記述子集合、`sql` は文、`written` は、期限で消えうる行を書き加えた文の変換（あれば）。`listed` は、答えの挙げるどのテーブルの列も `layouts` に在ることの証明。`noted`、`decoded`、`understood` は、`translate` の関数が同じ結果を返すことの証明。 -/
structure Once (ds : Proto.Descriptors) (cs : List ContractDecl) extends Turned cs where
  sql : String
  payload : ByteArray
  tree : Proto.Msg
  notes : List String
  noted : notes = notesOf cs sql tree
  form : Option GoogleSql.Tree.SplitForm
  formed : form = Translate.formWritten tree
  decoded : GoogleSql.Analyzer.Entry.analyze.decode ds payload = .ok tree
  listed : ∀ n ∈ answerNames sql tree, (tableOf layouts n).isSome = true
  understood : ∀ node, Translate.understood (declared cs (tableOf layouts) plan.callees.contains) node sql tree = .ok (stmt, columns, plan)
  written : Option (Written cs stmt) := none

namespace Turned
variable {cs : List ContractDecl}

/-- 意味: 宣言が、変換が読んだテーブルの列と、呼んだ契約を、同じ内容で述べているか。 -/
def fits (o : Turned cs) (tables : String → Option Layout) (uses : Callee → Bool) : Bool :=
  o.layouts.all (fun x => decide (tables x.1 = some x.2)) && o.plan.callees.all uses

theorem within_of {tables tables' : String → Option Layout} {uses uses' : Callee → Bool} (ht : ∀ n l, tables n = some l → tables' n = some l)
    (hu : ∀ f, uses f = true → uses' f = true) : (declared cs tables uses).Within (declared cs tables' uses') := by
  refine ⟨ht, fun f c hc => ?_, rfl, rfl, rfl⟩
  rw [declared_contract] at hc ⊢
  split at hc
  · rename_i h; rw [hu f h]; exact hc
  · cases hc

theorem tableOf_mem {n : String} {l : Layout} : ∀ {xs : List (String × Layout)}, tableOf xs n = some l → (n, l) ∈ xs
  | [], h => by cases h
  | (m, k) :: xs, h => by
    unfold tableOf at h
    by_cases e : n = m
    · subst e; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.2 e] at h; exact List.mem_cons_of_mem _ (tableOf_mem h)

theorem within {o : Turned cs} {tables : String → Option Layout} {uses : Callee → Bool} (h : o.fits tables uses = true) :
    (declared cs (tableOf o.layouts) o.plan.callees.contains).Within (declared cs tables uses) := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact within_of (fun n l hl => h.1 (n, l) (tableOf_mem hl)) fun f hf => h.2 f (List.contains_iff_mem.1 hf)

theorem conv_eq {o : Turned cs} {tables : String → Option Layout} {uses : Callee → Bool} (h : o.fits tables uses = true) :
    o.stmt.conv (declared cs tables uses) = .ok (o.columns, o.plan) := GoogleSql.Tree.Stmt.conv_within (within h) _ _ o.converted

/-- 意味: 文 `s` を変換した結果。`tables` は、文が読んでよいテーブルとその列。断られれば「なし」。 -/
def of (cs : List ContractDecl) (s : Stmt) (tables : List (String × Layout)) : Option { t : Turned cs // t.stmt = s } :=
  match hu : s.conv (declared cs (tableOf tables) fun _ => true) with
  | .error _ => none
  | .ok (cols, q) =>
    match hc : s.conv (declared cs (tableOf tables) q.callees.contains) with
    | .error _ => none
    | .ok x => some ⟨⟨s, cols, q, tables, by
        rw [hc, ← GoogleSql.Tree.Stmt.conv_within (within_of (fun _ _ h => h) fun _ _ => rfl) s x hc, hu]⟩, rfl⟩

end Turned

namespace Once
variable {ds : Proto.Descriptors} {cs : List ContractDecl}

/-- `Translate.understood` reads the declarations in the conversion, and for the columns without values. -/
theorem understood_of {D D' : GoogleSql.Tree.Decls} {node sql : String} {m : Proto.Msg} {x : Stmt × List (String × SqlType) × Rel}
    (he : D'.env = D.env) (hb : ∀ n ∈ answerNames sql m, D'.blind n = D.blind n) (h : Translate.understood D node sql m = .ok x) (hc : x.1.conv D' = .ok x.2) :
    ∀ node', Translate.understood D' node' sql m = .ok x := by
  intro node'
  unfold Translate.understood at h ⊢
  rw [he, GoogleSql.Tree.stated_congr hb]
  dsimp only at h ⊢
  split at h
  · unfold Translate.stopReasons at h; dsimp only at h; split at h <;> cases h
  · rename_i s hs
    split at h
    · unfold Translate.stopReasons at h; dsimp only at h; split at h <;> cases h
    · rename_i cols q hq
      split at h
      · cases h
      · rename_i hf
        split at h
        · rename_i hr
          cases h
          dsimp only at hc ⊢
          rw [hc]; dsimp only; rw [hf]
        · unfold Translate.stopReasons at h; dsimp only at h; split at h <;> cases h

theorem blind_eq {o : Once ds cs} {tables : String → Option Layout} {uses : Callee → Bool} (h : o.fits tables uses = true) :
    ∀ n ∈ answerNames o.sql o.tree, (declared cs tables uses).blind n = (declared cs (tableOf o.layouts) o.plan.callees.contains).blind n := by
  intro n hn
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (o.listed n hn)
  have h2 : tables n = some l := (Turned.within h).1 n l hl
  show ((tables n).map Layout.blind).getD [] = ((tableOf o.layouts n).map Layout.blind).getD []
  rw [h2, hl]

theorem understood_eq {o : Once ds cs} {tables : String → Option Layout} {uses : Callee → Bool} (h : o.fits tables uses = true) (node : String) :
    Translate.understood (declared cs tables uses) node o.sql o.tree = .ok (o.stmt, o.columns, o.plan) :=
  understood_of (D := declared cs (tableOf o.layouts) o.plan.callees.contains) (D' := declared cs tables uses) rfl (blind_eq h) (o.understood "") (Turned.conv_eq h) node

theorem converted_of {D : GoogleSql.Tree.Decls} {node sql : String} {m : Proto.Msg} {x : Stmt × List (String × SqlType) × Rel}
    (h : Translate.understood D node sql m = .ok x) : x.1.conv D = .ok x.2 := by
  unfold Translate.understood at h
  dsimp only at h
  split at h
  · unfold Translate.stopReasons at h; dsimp only at h; split at h <;> cases h
  · split at h
    · unfold Translate.stopReasons at h; dsimp only at h; split at h <;> cases h
    · rename_i hq
      split at h
      · cases h
      · split at h
        · cases h
          exact hq
        · unfold Translate.stopReasons at h; dsimp only at h; split at h <;> cases h

/-- 意味: ノード 1 つの文を読んで変換した結果。`payload` は解析器の答え、`tables` は、文が読んでよいテーブルとその列。どこかで
断られれば「なし」。
`fading` は、変換した文と計画から、行が消えるテーブルと、ノードが設定する期限を求めるもの。どの行も消えないなら「なし」を返す。 -/
def of (ds : Proto.Descriptors) (cs : List ContractDecl) (sql : String) (payload : ByteArray) (tables : List (String × Layout))
    (fading : Stmt → Rel → Option (List GoogleSql.Tree.Fading × Schema.Expiry)) : Option (Once ds cs) :=
  match hd : GoogleSql.Analyzer.Entry.analyze.decode ds payload with
  | .error _ => none
  | .ok m =>
    match hu : Translate.understood (declared cs (tableOf tables) fun _ => true) "" sql m with
    | .error _ => none
    | .ok (s, cols, q) =>
      match hc : s.conv (declared cs (tableOf tables) q.callees.contains) with
      | .error _ => none
      | .ok x =>
        have hx : x = (cols, q) := by
          have := GoogleSql.Tree.Stmt.conv_within (Turned.within_of (fun _ _ h => h) fun _ _ => rfl) s x hc
          rw [converted_of hu] at this
          cases this; rfl
        if hl : (answerNames sql m).all (fun n => (tableOf tables n).isSome) = true then
        some { sql, payload, tree := m, stmt := s, columns := cols, plan := q, layouts := tables
               notes := notesOf cs sql m
               form := Translate.formWritten m, formed := rfl
               noted := rfl, decoded := hd, listed := List.all_eq_true.1 hl
               understood := understood_of (D := declared cs (tableOf tables) fun _ => true) rfl (fun _ _ => rfl) hu (hx ▸ hc), converted := hx ▸ hc
               written := (fading s q).bind fun (fades, own) => (Turned.of cs ((s.lossy fades).loseRows own) tables).map fun t => ⟨fades, own, t.1, t.2⟩ }
        else none

end Once

/-! ## A node of several statements -/

/-- 意味: 2 つのノードが等しいか。同じ値を指していれば、中身を比べずに済む。 -/
def sameNode (a b : Adapter.RawNode) : Bool := withPtrEq a b (fun _ => decide (a = b)) (by intro h; simp [h])

theorem sameNode_iff {a b : Adapter.RawNode} : sameNode a b = true ↔ a = b := by simp [sameNode, withPtrEq]

def sameMentioned (a b : Mentioned) : Bool :=
  sameNode a.node b.node && a.sql == b.sql && a.request.id == b.request.id && decide (a.request.entry = b.request.entry) &&
    sameBytes a.request.payload b.request.payload && a.names == b.names && sameBytes a.payload b.payload

theorem sameMentioned_eq {a b : Mentioned} (h : sameMentioned a b = true) : a = b := by
  obtain ⟨n, s, ⟨i, e, p⟩, l, y⟩ := a
  obtain ⟨n', s', ⟨i', e', p'⟩, l', y'⟩ := b
  simp only [sameMentioned, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, sameNode_iff, sameBytes_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- 意味: 引いた答えが、`r` と同じ答えか。解析器が失敗した答えは、「同じ」としない（そのときは、ふつうの手順で読み直す）。 -/
def sameResponse : Option Response → Response → Bool
  | some ⟨i, .answer s p⟩, ⟨i', .answer s' p'⟩ => i == i' && s == s' && sameBytes p p'
  | _, _ => false

theorem sameResponse_eq {a : Option Response} {r : Response} (h : sameResponse a r = true) : a = some r := by
  unfold sameResponse at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, sameBytes_iff] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  · cases h

/-- 意味: まわりに何も無いこと。1 回だけ読むときに使う。 -/
def alone : Translate.Around := ⟨[], [], [], [], [], none, []⟩

/-- What the statements of one node became in this run, for a node that sends more than one.

意味: この実行で、文をいくつも送るノード 1 つが何になったか。`ages` は期限つきの宣言、`seen` はノードと、その SQL が挙げる名前、`tables` は依存先のテーブル、`moved` は、
そのうち実行の前の状態を持つもの、`layouts` は文から見えるテーブルの列、`responses` は、このノードについての解析器の答え。最後の 1 つは、
`translate` の関数がこの結果を返すことの証明。 -/
structure OnceStep (sha : ByteArray → String) (ds : Proto.Descriptors) (cs : List ContractDecl) where
  ages : List Schema.Table
  seen : Mentioned
  tables : List Schema.Table
  moved : List String
  layouts : List (String × Layout)
  responses : List Response
  done : Done
  columns : List (String × SqlType)
  exchanges : List Exchange
  read : Translate.scriptStep sha ds responses cs { alone with ages := ages } (declared cs (tableOf layouts) fun _ => true) moved tables seen = .ok (.done done columns exchanges)

namespace OnceStep
variable {sha : ByteArray → String} {ds : Proto.Descriptors} {cs : List ContractDecl}

/-- 意味: ノード 1 つの文をすべて読んで変換した結果。答えが足りないか、どこかで断られれば「なし」。 -/
def of (sha : ByteArray → String) (ds : Proto.Descriptors) (cs : List ContractDecl) (ages : List Schema.Table) (responses : List Response) (seen : Mentioned)
    (tables : List Schema.Table) (moved : List String) (layouts : List (String × Layout)) : Option (OnceStep sha ds cs) :=
  match h : Translate.scriptStep sha ds responses cs { alone with ages := ages } (declared cs (tableOf layouts) fun _ => true) moved tables seen with
  | .ok (.done done columns exchanges) => some ⟨ages, seen, tables, moved, layouts, responses, done, columns, exchanges, h⟩
  | _ => none

/-- 意味: いま見ているノードが、結果を求めたノードと同じで、読んだ答えと、読んだテーブルの列がいまも同じか。`a` は、プロジェクトの
テーブル。操作は、書いてよいテーブルが対象の閉包によって違うので、いつも「合わない」とし、対象ごとに読み直す。 -/
def fits (o : OnceStep sha ds cs) (look : String → Option Response) (a : Translate.Around) (visible : String → Option Layout) (moved : List String)
    (tables : List Schema.Table) (x : Mentioned) : Bool :=
  sameMentioned o.seen x && decide (o.tables = tables) && o.layouts.all (fun l => decide (visible l.1 = some l.2)) &&
    tables.all (fun t => o.moved.contains t.table == moved.contains t.table) && o.responses.all (fun r => sameResponse (look r.id) r) &&
    (clash a.names x.node).isNone && x.node.kind != .operation && decide (a.ages = o.ages)

theorem step_eq {o : OnceStep sha ds cs} {look : String → Option Response} {responses : List Response}
    (hl : ∀ id, look id = responses.find? (·.id == id)) {a : Translate.Around} {visible : String → Option Layout} {moved : List String}
    {tables : List Schema.Table} {x : Mentioned} (h : o.fits look a visible moved tables x = true) :
    Translate.scriptStep sha ds responses cs a (declared cs visible fun _ => true) moved tables x = .ok (.done o.done o.columns o.exchanges) := by
  unfold fits at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have h1 := sameMentioned_eq h1
  have h2 := of_decide_eq_true h2
  subst h1
  subst h2
  refine scriptStep_keeps o.read (bne_iff_ne.1 h7) ?_ ?_ rfl ?_ ?_ (of_decide_eq_true h8)
  · intro id r hf
    have hi : r.id = id := by simpa using List.find?_some hf
    subst hi
    exact (hl r.id).symm.trans (sameResponse_eq (List.all_eq_true.1 h5 r (List.mem_of_find?_eq_some hf)))
  · exact Turned.within_of (fun n l hn => of_decide_eq_true (List.all_eq_true.1 h3 (n, l) (Turned.tableOf_mem hn))) fun _ hf => hf
  · exact Option.isNone_iff_eq_none.1 h6
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact beq_iff_eq.1 (List.all_eq_true.1 h4 u hu)

end OnceStep

/-! ## The steps of `translate` with it -/

section
variable {ds : Proto.Descriptors} {cs : List ContractDecl}

/-- 意味: 変換を終えたノードと、そのために使った、1 回だけ行った変換（あれば）。 -/
structure Ready (ds : Proto.Descriptors) (cs : List ContractDecl) where
  done : Done
  once : Option (Turned cs)
  same : ∀ o ∈ once, (∃ v k, done.source = .single v { o.stmt with asRead := k }) ∨ done.source = .cached o.stmt

/-- `Translate.Progress` with what was converted once. -/
structure Partial (ds : Proto.Descriptors) (cs : List ContractDecl) where
  visible : String → Option Layout
  tables : List Schema.Table
  moved : List String := []
  done : List (Ready ds cs) := []
  needed : List Translate.Request := []
  exchanges : List Exchange := []

def Partial.plain (p : Partial ds cs) : Translate.Progress :=
  ⟨declared cs p.visible fun _ => true, p.tables, p.moved, p.done.map (·.done), p.needed, p.exchanges⟩

/-- `Translate.Done.atReading`; what was converted once is kept. -/
def Ready.atReading (y : Ready ds cs) : Ready ds cs :=
  ⟨y.done.atReading, y.once, fun o ho => by
    have := y.same o ho
    unfold Translate.Done.atReading
    generalize hs : y.done.source = s at this ⊢
    rcases this with ⟨v, k, rfl⟩ | rfl
    · cases v with
      | true => exact .inl ⟨_, true, rfl⟩
      | false => dsimp only; rw [hs]; exact .inl ⟨_, k, rfl⟩
    · exact .inl ⟨_, o.stmt.asRead, rfl⟩⟩

/-- `Translate.Progress.settled`. -/
def Partial.settled (p : Partial ds cs) (target : String) : Partial ds cs :=
  { p with done := if p.done.any (!·.done.source.isView) then p.done.map fun y => if y.done.raw.name = target then y.atReading else y else p.done }

theorem Partial.settled_plain (p : Partial ds cs) (target : String) : (p.settled target).plain = p.plain.settled target := by
  unfold Partial.settled Translate.Progress.settled Translate.settled Partial.plain
  simp only [List.any_map, Function.comp_def]
  congr 1
  split
  · simp only [List.map_map]
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply]
    split <;> rfl
  · rfl

/-- 意味: 1 つの文についての答えと変換の結果。答えのバイト列、木、列、計画と、使った 1 回だけの変換。 -/
structure Answered (ds : Proto.Descriptors) (cs : List ContractDecl) where
  payload : ByteArray
  stmt : Stmt
  columns : List (String × SqlType)
  plan : Rel
  notes : List String
  form : Option GoogleSql.Tree.SplitForm
  once : Option (Once ds cs)
  same : ∀ o ∈ once, o.stmt = stmt

/-- 意味: 答えを `translate` の関数で読み、変換したもの。 -/
def plainly (responses : List Response) (visible : String → Option Layout) (node sql : String) (r : Translate.Request) (say : String → String) : M (Option (Answered ds cs)) :=
  match Translate.answerOf ds responses node r say with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some (m, payload)) =>
    match Translate.understood (declared cs visible fun _ => true) node sql m with
    | .error e => .error e
    | .ok (s, cols, q) => .ok (some ⟨payload, s, cols, q, notesOf cs sql m, Translate.formWritten m, none, by simp⟩)

/-- 意味: ノードについて 1 回だけ行った変換が、同じ SQL と同じ答えについてのもので、いま見えるテーブルに合うなら、それを使う。そうでなければ、
`translate` の関数で読んで変換する。 -/
def answered (once : String → Option (Once ds cs)) (look : String → Option Response) (responses : List Response) (visible : String → Option Layout) (node sql : String) (r : Translate.Request) (say : String → String) :
    M (Option (Answered ds cs)) :=
  match once node, look r.id with
  | some o, some ⟨_, .answer 0 payload⟩ =>
    if sameBytes o.payload payload = true ∧ o.sql = sql ∧ r.entry = .analyze ∧ o.fits visible (fun _ => true) = true then
      .ok (some ⟨o.payload, o.stmt, o.columns, o.plan, o.notes, o.form, some o, by simp⟩)
    else plainly responses visible node sql r say
  | _, _ => plainly responses visible node sql r say

/-- What of an answer the conversion uses. -/
def Answered.said (a : Answered ds cs) : ByteArray × Stmt × List (String × SqlType) × Rel × List String × Option GoogleSql.Tree.SplitForm :=
  (a.payload, a.stmt, a.columns, a.plan, a.notes, a.form)

theorem answered_eq (once : String → Option (Once ds cs)) {look : String → Option Response} {responses : List Response}
    (hl : ∀ id, look id = responses.find? (·.id == id)) (visible : String → Option Layout) (node sql : String) (r : Translate.Request) (say : String → String) :
    (answered once look responses visible node sql r say).map (·.map (·.said)) =
      (plainly (ds := ds) (cs := cs) responses visible node sql r say).map (·.map (·.said)) := by
  unfold answered
  split
  · rename_i o id payload _ hr
    split
    · rename_i h
      rw [hl] at hr
      obtain ⟨h1, h2, h3, h4⟩ := h
      have h1 := sameBytes_iff.1 h1
      have : Translate.answerOf ds responses node r say = .ok (some (o.tree, o.payload)) :=
        answerOf_ok (h1 ▸ hr) (by rw [h3]; exact o.decoded)
      unfold plainly
      rw [this]; dsimp only
      rw [← h2, Once.understood_eq h4]
      simp only [Except.map, Option.map, Answered.said, ← o.noted, ← o.formed]
    · rfl
  · rfl

/-- What `translate` computes in each of the three cases. -/
theorem answered_says (once : String → Option (Once ds cs)) {look : String → Option Response} {responses : List Response}
    (hl : ∀ id, look id = responses.find? (·.id == id)) (visible : String → Option Layout) (node sql : String) (r : Translate.Request) (say : String → String) :
    match answered once look responses visible node sql r say with
    | .error e => Translate.answerOf ds responses node r say = .error e ∨ ∃ m payload,
        Translate.answerOf ds responses node r say = .ok (some (m, payload)) ∧ Translate.understood (declared cs visible fun _ => true) node sql m = .error e
    | .ok none => Translate.answerOf ds responses node r say = .ok none
    | .ok (some a) => ∃ m, Translate.answerOf ds responses node r say = .ok (some (m, a.payload)) ∧
        Translate.understood (declared cs visible fun _ => true) node sql m = .ok (a.stmt, a.columns, a.plan) ∧
        a.notes = notesOf cs sql m ∧ a.form = Translate.formWritten m := by
  have key := answered_eq once hl visible node sql r say
  revert key
  generalize answered once look responses visible node sql r say = y
  unfold plainly
  cases h : Translate.answerOf ds responses node r say with
  | error e => match y with
    | .error _ => intro key; cases key; exact .inl rfl
    | .ok _ => intro key; cases key
  | ok z =>
    cases z with
    | none => match y with
      | .error _ => intro key; cases key
      | .ok none => intro _; rfl
      | .ok (some _) => intro key; cases key
    | some z =>
      obtain ⟨m, payload⟩ := z
      dsimp only
      cases h' : Translate.understood (declared cs visible fun _ => true) node sql m with
      | error e => match y with
        | .error _ => intro key; cases key; exact .inr ⟨m, payload, rfl, h'⟩
        | .ok _ => intro key; cases key
      | ok z =>
        obtain ⟨s, cols, q⟩ := z
        match y with
        | .error _ => intro key; cases key
        | .ok none => intro key; cases key
        | .ok (some a) =>
          intro key
          simp only [Except.map, Option.map, Answered.said, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at key
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key
          exact ⟨m, by rw [h1], by rw [h', h2, h3, h4], h5, h6⟩

/-- `Translate.Looked`, with the conversion that was used. -/
inductive Seen (ds : Proto.Descriptors) (cs : List ContractDecl) where
  | wait (requests : List Translate.Request)
  | done (y : Ready ds cs) (cols : List (String × SqlType)) (exchanges : List Exchange)

def Seen.plain : Seen ds cs → Translate.Looked
  | .wait rs => .wait rs
  | .done y cols ex => .done y.done cols ex

/-- 意味: `Translate.Looked` に、使った変換を持たせたもの。1 つの問い合わせでないノードには、無い。 -/
def Seen.of : Translate.Looked → Seen ds cs
  | .wait rs => .wait rs
  | .done d cols ex => .done ⟨d, none, by simp⟩ cols ex

def Partial.next (p : Partial ds cs) : Seen ds cs → Partial ds cs
  | .wait rs => { p with needed := p.needed ++ rs }
  | .done y cols ex =>
    { visible := (Translate.seen (declared cs p.visible fun _ => true) y.done cols).tables
      tables := Translate.tablesAfter p.tables y.done cols
      moved := Translate.movedAfter p.moved y.done
      done := p.done ++ [y]
      needed := p.needed
      exchanges := p.exchanges ++ ex }

theorem wrote_declared (s : GoogleSql.Tree.Stage) : ∀ (l : List (String × String)) (v : String → Option Layout),
    ∃ w, l.foldl (Translate.wrote s) (declared cs v fun _ => true) = declared cs w fun _ => true
  | [], v => ⟨v, rfl⟩
  | o :: l, v => by
    obtain ⟨w, hw⟩ := wrote_declared s l (Translate.wrote s (declared cs v fun _ => true) o).tables
    have e : Translate.wrote s (declared cs v fun _ => true) o = declared cs (Translate.wrote s (declared cs v fun _ => true) o).tables fun _ => true := rfl
    exact ⟨w, (congrArg (fun D => l.foldl (Translate.wrote s) D) e).trans hw⟩

theorem seen_declared (v : String → Option Layout) (d : Translate.Done) (cols : List (String × SqlType)) :
    (declared cs (Translate.seen (declared cs v fun _ => true) d cols).tables fun _ => true) = Translate.seen (declared cs v fun _ => true) d cols := by
  obtain ⟨w, hw⟩ := wrote_declared (cs := cs) d.source (d.source.others d.raw.name) v
  simp only [Translate.seen, hw]
  split <;> rfl

theorem next_plain (p : Partial ds cs) (l : Seen ds cs) : (p.next l).plain = p.plain.next l.plain := by
  cases l with
  | wait rs => rfl
  | done y cols ex =>
    simp only [Partial.next, Partial.plain, Seen.plain, Translate.Progress.next, List.map_append, List.map_cons, List.map_nil,
      Translate.Progress.mk.injEq, and_true]
    exact seen_declared _ _ _

/-- 意味: 使った変換が、`translate` が最後に変換する木（`Translate.reading`、`Translate.losing`）のものなら、それを残す。期限で消えうる行を書き加える文では、
同じ行について書き加えて 1 回変換したもの（`Written`）を残す。文が、実行の前の状態を持つノードを読むなら、残さない。 -/
def Answered.kept (a : Answered ds cs) (n : Adapter.RawNode) (tables : List Schema.Table) (moved : List String) : Option (Turned cs) :=
  if a.plan.tables.any moved.contains then none
  else Option.filter (fun o => o.stmt.scan.only fun m => Translate.now moved m == m) <|
    if Translate.rewrites n tables a.stmt then
      match a.once with
      | some o => match o.written with
        | some w => if w.fades = Translate.expiring tables ∧ w.own = n.expires ∧ n.kind ≠ .materializedView then some w.turned else none
        | none => none
      | none => none
    else a.once.map (·.toTurned)

theorem Answered.kept_stmt (a : Answered ds cs) (n : Adapter.RawNode) (tables : List Schema.Table) (moved : List String) :
    ∀ o ∈ a.kept n tables moved, Translate.reading moved a.plan (Translate.losing n tables a.stmt) = o.stmt ∧
      (n.kind = .materializedView → o.stmt.answered = o.stmt) := by
  intro o ho
  unfold Answered.kept at ho
  split at ho
  · cases ho
  · rename_i h
    obtain ⟨ho, hr⟩ := Option.filter_eq_some_iff.1 ho
    suffices key : Translate.losing n tables a.stmt = o.stmt ∧ (n.kind = .materializedView → o.stmt.answered = o.stmt) by
      refine ⟨?_, key.2⟩
      unfold Translate.reading
      rw [key.1, hr, ite_eq_right (by simpa using h)]
    clear hr
    split at ho
    · split at ho
      · rename_i u hu
        split at ho
        · rename_i w _
          split at ho
          · rename_i hk
            cases ho
            exact ⟨by rw [w.same, hk.1, hk.2.1, a.same u hu]; rfl, fun h => absurd h hk.2.2⟩
          · cases ho
        · cases ho
      · cases ho
    · rename_i hl
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ho
      obtain ⟨hl, hk⟩ := Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 hl)
      exact ⟨by rw [a.same u hu, Translate.losing_same hl], fun h => GoogleSql.Tree.Stmt.answered_same (by rw [a.same u hu]; simpa [h] using hk)⟩

/-- 意味: ノードの処理。`o` は、残した変換（あれば）。そのときは、書き加えた文を作り直さない。 -/
def Answered.stage (a : Answered ds cs) (n : Adapter.RawNode) (tables : List Schema.Table) (moved : List String) (o : Option (Turned cs)) : GoogleSql.Tree.Stage :=
  match o with
  | some o => Translate.queryStage n.kind o.stmt
  | none => Translate.queryStage n.kind (Translate.reading moved a.plan (Translate.losing n tables a.stmt))

theorem Answered.stage_eq (a : Answered ds cs) (n : Adapter.RawNode) (tables : List Schema.Table) (moved : List String) :
    a.stage n tables moved (a.kept n tables moved) = Translate.queryStage n.kind (Translate.reading moved a.plan (Translate.losing n tables a.stmt)) := by
  unfold Answered.stage
  split
  · rename_i o ho; rw [(a.kept_stmt n tables moved o ho).1]
  · rfl

theorem Answered.kept_same (a : Answered ds cs) (n : Adapter.RawNode) (tables : List Schema.Table) (moved : List String) :
    ∀ o ∈ a.kept n tables moved, (∃ v r, a.stage n tables moved (a.kept n tables moved) = .single v { o.stmt with asRead := r }) ∨
      a.stage n tables moved (a.kept n tables moved) = .cached o.stmt := by
  intro o ho
  obtain ⟨e, ha⟩ := a.kept_stmt n tables moved o ho
  rw [a.stage_eq, e]
  cases h : n.kind <;> first | exact .inl ⟨_, o.stmt.asRead, rfl⟩ | exact .inr (congrArg GoogleSql.Tree.Stage.cached (ha h))

/-- `Translate.queryStep`, with the statements that were converted once. -/
def queryStep {sha : ByteArray → String} (once : String → Option (Once ds cs)) (keep : String → Option (Kept sha ds cs)) (look : String → Option Response)
    (responses : List Response) (p : Partial ds cs) (tables : List Schema.Table) (x : Mentioned) : M (Seen ds cs) :=
  let k := keep x.node.name
  match Translate.typeFault? cs x.node tables with
  | some t => Translate.stopUnsupported x.node.name "external contract" t
  | none =>
  match request k tables x.node.name x.sent with
  | .error e => .error e
  | .ok r =>
    match answered once look responses p.visible x.node.name x.sent r (Translate.queryPlaces x.node x.sql) with
    | .error e => .error e
    | .ok none => .ok (.wait [r])
    | .ok (some a) =>
        let named := a.plan.tables ++ a.stmt.scan.mentions
        let reads := (named.map GoogleSql.Tree.current).eraseDups
        if !reads.all ((tables.map (·.table)).contains ·) then
          Translate.stopFailed ("node " ++ x.node.name ++ ": the converted query reads a table the analyzer did not list for the statement")
        else if Translate.handsOver cs x.node tables (Translate.now p.moved) (Translate.loses x.node tables) a.stmt (Translate.reading p.moved a.plan (Translate.losing x.node tables a.stmt)) = false then
          Translate.stopFailed (Translate.handsText x.node.name)
        else .ok (.done
            { done := { raw := x.node, sql := x.sql, tables
                        source := a.stage x.node tables p.moved (a.kept x.node tables p.moved)
                        calls := a.plan.callees.eraseDups, reads, versions := Translate.versionsIn named, notes := a.notes ++ Translate.externalNotes x.node, form := a.form
                        made := [], answered := [], unread := [], keys := []
                        visits := a.stmt.scan.mentions.eraseDups.map (·, .query false a.stmt)
                        plain := if Translate.rewrites x.node tables a.stmt then some a.plan else none }
              once := a.kept x.node tables p.moved, same := a.kept_same x.node tables p.moved } a.columns
            [⟨x.request.id, x.request.entry.name, digest sha (k.map (·.askedDigest)) x.request.payload, digest sha (k.map (·.answerDigest)) x.payload, []⟩, 
              ⟨r.id, r.entry.name, digest sha (k.map (·.requestDigest)) r.payload, digest sha (k.map (·.replyDigest)) a.payload, []⟩])

theorem queryStep_eq {sha : ByteArray → String} (once : String → Option (Once ds cs)) (keep : String → Option (Kept sha ds cs)) {look : String → Option Response}
    {responses : List Response} (hl : ∀ id, look id = responses.find? (·.id == id)) (f : Fixed) (hf : f.contracts = cs)
    (p : Partial ds cs) (tables : List Schema.Table) (x : Mentioned) :
    (queryStep once keep look responses p tables x).map (·.plain) = Translate.queryStep sha ds responses f p.plain.decls p.moved tables x := by
  unfold queryStep Translate.queryStep
  dsimp only [Partial.plain]
  simp only [request_eq, digest_eq]
  rw [hf]
  cases Translate.typeFault? cs x.node tables with
  | some t => rfl
  | none =>
  dsimp only
  cases Translate.request ds tables cs x.node.name x.sent with
  | error e => rfl
  | ok r =>
    dsimp only
    have key := answered_says once hl p.visible x.node.name x.sent r (Translate.queryPlaces x.node x.sql)
    revert key
    cases answered once look responses p.visible x.node.name x.sent r (Translate.queryPlaces x.node x.sql) with
    | error e =>
      rintro (h | ⟨m, payload, h, h'⟩)
      · rw [h]; rfl
      · rw [h]; dsimp only; rw [h']; rfl
    | ok y =>
      cases y with
      | none => intro h; rw [show Translate.answerOf ds responses x.node.name r (Translate.queryPlaces x.node x.sql) = .ok none from h]; rfl
      | some a =>
        rintro ⟨m, h, h', hn, hf'⟩
        rw [h]; dsimp only; rw [h']; dsimp only; rw [hn, hf']
        split
        · rfl
        · split
          · rfl
          · simp only [Except.map, Seen.plain, a.stage_eq]; rfl

/-- `Translate.scriptStep`, with the scripts that were read once. -/
def scriptStep {sha : ByteArray → String} (steps : String → Option (OnceStep sha ds cs)) (look : String → Option Response)
    (responses : List Response) (f : Fixed) (p : Partial ds cs) (tables : List Schema.Table) (x : Mentioned) : M Translate.Looked :=
  let plain := fun _ : Unit => Translate.scriptStep sha ds responses cs f.around (declared cs p.visible fun _ => true) p.moved tables x
  match steps x.node.name with
  | some o => if o.fits look f.around p.visible p.moved tables x then .ok (.done o.done o.columns o.exchanges) else plain ()
  | none => plain ()

theorem scriptStep_eq {sha : ByteArray → String} (steps : String → Option (OnceStep sha ds cs)) {look : String → Option Response}
    {responses : List Response} (hl : ∀ id, look id = responses.find? (·.id == id)) (f : Fixed) (hf : f.contracts = cs)
    (p : Partial ds cs) (tables : List Schema.Table) (x : Mentioned) :
    scriptStep steps look responses f p tables x =
      Translate.scriptStep sha ds responses f.contracts f.around (declared cs p.visible fun _ => true) p.moved tables x := by
  unfold scriptStep
  rw [hf]
  dsimp only
  split
  · split
    · rename_i h; exact (OnceStep.step_eq hl h).symm
    · rfl
  · rfl

/-- `Translate.nodeStep`, with what was read and converted once. -/
def nodeStep {sha : ByteArray → String} (once : String → Option (Once ds cs)) (keep : String → Option (Kept sha ds cs))
    (steps : String → Option (OnceStep sha ds cs)) (look : String → Option Response)
    (responses : List Response) (f : Fixed) (resolve : String → Option String) (p : Partial ds cs) (x : Mentioned) : M (Partial ds cs) :=
  let declaredDeps := x.node.declaredDeps.filter (¬ f.external.contains ·)
  let deps := if Translate.queryOnly x.node then declaredDeps.filter (x.reads.filterMap resolve).contains else declaredDeps
  if !declaredDeps.all fun d => p.tables.any (·.table = d) then .ok p
  else
    let tables := deps.filterMap (Translate.foundTable p.tables)
    if Translate.queryOnly x.node then (queryStep once keep look responses p tables x).map p.next
    else (Translate.namingLate x.node (scriptStep steps look responses f p tables x)).map fun l => p.next (.of l)

theorem nodeStep_eq {sha : ByteArray → String} (once : String → Option (Once ds cs)) (keep : String → Option (Kept sha ds cs))
    (steps : String → Option (OnceStep sha ds cs)) {look : String → Option Response}
    {responses : List Response} (hl : ∀ id, look id = responses.find? (·.id == id)) (f : Fixed) (hf : f.contracts = cs)
    (g : Dependency.Graph) (p : Partial ds cs) (x : Mentioned) :
    (nodeStep once keep steps look responses f g.resolve p x).map (·.plain) = Translate.nodeStep sha ds responses f g p.plain x := by
  unfold nodeStep Translate.nodeStep
  dsimp only
  generalize (if Translate.queryOnly x.node then _ else _ : List String) = deps
  have hp : p.plain.tables = p.tables := rfl
  rw [hp]
  split
  · rfl
  · cases Translate.queryOnly x.node with
    | true =>
      simp only [ite_true]
      rw [show p.plain.moved = p.moved from rfl, ← queryStep_eq once keep hl f hf]
      cases queryStep once keep look responses p _ x with
      | error e => rfl
      | ok l => exact congrArg Except.ok (next_plain p l)
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [scriptStep_eq steps hl f hf]
      rw [show p.plain.moved = p.moved from rfl, show p.plain.decls = declared cs p.visible fun _ => true from rfl]
      cases Translate.scriptStep sha ds responses f.contracts f.around (declared cs p.visible fun _ => true) p.moved _ x with
      | error e => rfl
      | ok l => refine congrArg Except.ok ((next_plain p _).trans ?_); cases l <;> rfl

theorem steps_eq {sha : ByteArray → String} (once : String → Option (Once ds cs)) (keep : String → Option (Kept sha ds cs))
    (steps : String → Option (OnceStep sha ds cs)) {look : String → Option Response}
    {responses : List Response} (hl : ∀ id, look id = responses.find? (·.id == id)) (f : Fixed) (hf : f.contracts = cs)
    (g : Dependency.Graph) : ∀ (xs : List Mentioned) (p : Partial ds cs),
    (xs.foldlM (nodeStep once keep steps look responses f g.resolve) p).map (·.plain) = xs.foldlM (Translate.nodeStep sha ds responses f g) p.plain
  | [], _ => rfl
  | x :: xs, p => by
    simp only [List.foldlM_cons, ← nodeStep_eq once keep steps hl f hf g p x]
    cases nodeStep once keep steps look responses f g.resolve p x with
    | error e => rfl
    | ok p' => exact steps_eq once keep steps hl f hf g xs p'

/-! ### The conversion of the whole pipeline -/

/-- 意味: 1 つの問い合わせのノードの変換。`found` と `r` は、その文の変換の結果。`v` は、論理ビューか、`k` は、行を値を変えずに渡すか。 -/
def singleConv (C : GoogleSql.Core.Decls) (vs : Views) (taken : Bool) (n : String) (v k : Bool) (names : List String) (found : List (String × SqlType)) (r : Rel) :
    GoogleSql.Tree.V GoogleSql.Tree.Converted := do
  if taken then GoogleSql.Tree.bad "pipeline" s!"two tables have the name {n}"
  let ts := found.map (·.2)
  let plan := vs.plan r
  if plan.type? C [] ≠ some ts then GoogleSql.Tree.bad "pipeline" s!"the types of {n} differ with the views in place"
  if !plan.tables.all fun n => decide (n ≠ GoogleSql.Core.workName) && (C.tables n).isSome then GoogleSql.Tree.bad "pipeline" s!"{n} reads a table that is not there"
  let cols := names.zip ts
  if cols.map (·.2) ≠ ts ∨ cols.map (·.1) ≠ names then GoogleSql.Tree.bad "pipeline" s!"the columns of {n}"
  .ok ⟨n, cols, [(n, cols)], if v then .view r ts else .result r ⟨ts, k, none⟩⟩

/-- 意味: 1 つのノードの変換。 -/
def stageConv (D : GoogleSql.Tree.Decls) (C : GoogleSql.Core.Decls) (vs : Views) (x : String × GoogleSql.Tree.Stage) : GoogleSql.Tree.V GoogleSql.Tree.Converted :=
  (GoogleSql.Tree.stagesConv D C vs [x]) >>= fun
    | [c] => .ok c
    | _ => GoogleSql.Tree.bad "pipeline" x.1

/-- 意味: ノードの変換。1 回だけ行った変換が合えば、その結果を使う。 -/
def readyConv (uses : Callee → Bool) (visible : String → Option Layout) (C : GoogleSql.Core.Decls) (vs : Views) (y : Ready ds cs) :
    GoogleSql.Tree.V GoogleSql.Tree.Converted :=
  match y.once with
  | some o =>
    if o.fits visible uses && !y.done.source.isCached then
      singleConv C vs (visible y.done.raw.name).isSome y.done.raw.name y.done.source.isView y.done.source.asRead (o.stmt.output.map (·.1)) o.columns o.plan
    else stageConv (declared cs visible uses) C vs (y.done.raw.name, y.done.source)
  | none => stageConv (declared cs visible uses) C vs (y.done.raw.name, y.done.source)

/-- `Tree.stagesConv`, with the statements that were converted once. -/
def stagesConv (uses : Callee → Bool) (visible : String → Option Layout) (C : GoogleSql.Core.Decls) (vs : Views) :
    List (Ready ds cs) → GoogleSql.Tree.V (List GoogleSql.Tree.Converted)
  | [] => .ok []
  | y :: rest => do
    let c ← readyConv uses visible C vs y
    let visible' := ((declared cs visible uses).grow c.outs).tables
    match c.stage with
    | .view r _ | .cached r _ => .ok (c :: (← stagesConv uses visible' C ((c.name, vs.plan r) :: vs) rest))
    | .result _ ⟨_, true, _⟩ => .ok (c :: (← stagesConv uses visible' C vs rest))
    | _ => .ok (c :: (← stagesConv uses visible' (GoogleSql.Tree.growTables C c.outs) vs rest))

theorem stageConv_single {D : GoogleSql.Tree.Decls} {C : GoogleSql.Core.Decls} {vs : Views} {n : String} {v : Bool} {s : Stmt} {found r}
    (h : s.conv D = .ok (found, r)) : stageConv D C vs (n, .single v s) = singleConv C vs (D.tables n).isSome n v s.asRead (s.output.map (·.1)) found r := by
  unfold stageConv singleConv
  simp only [GoogleSql.Tree.stagesConv, GoogleSql.Tree.nodesConv, h]
  by_cases h1 : (D.tables n).isSome = true
  · simp only [h1, ↓reduceIte]; rfl
  simp only [h1, bind, Except.bind]
  by_cases h3 : (vs.plan r).type? C [] = some (found.map (·.2))
  · generalize (vs.plan r).tables.all (fun n => decide (n ≠ GoogleSql.Core.workName) && (C.tables n).isSome) = there
    cases there
    · cases v <;> simp [h3, GoogleSql.Tree.Node.gated] <;> rfl
    · by_cases h5 : List.map (·.2) ((s.output.map (·.1)).zip (found.map (·.2))) ≠ found.map (·.2) ∨
        List.map (·.1) ((s.output.map (·.1)).zip (found.map (·.2))) ≠ s.output.map (·.1)
      · cases v <;> simp [h3, h5, GoogleSql.Tree.Node.gated] <;> rfl
      · cases v <;> simp [h3, h5, GoogleSql.Tree.Node.gated] <;> rfl
  · cases v <;> simp [h3, GoogleSql.Tree.Node.gated] <;> rfl

theorem readyConv_eq (uses : Callee → Bool) (visible : String → Option Layout) (C : GoogleSql.Core.Decls) (vs : Views) (y : Ready ds cs) :
    readyConv uses visible C vs y = stageConv (declared cs visible uses) C vs (y.done.raw.name, y.done.source) := by
  unfold readyConv
  split
  · rename_i o ho
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases y.same o ho with ⟨v, k, e⟩ | e
      · rw [e, stageConv_single (s := { o.stmt with asRead := k }) (Turned.conv_eq h.1)]; rfl
      · rw [e] at h; cases h.2
    · rfl
  · rfl

/-- The conversion of the stages goes node by node. -/
theorem stagesConv_cons (D : GoogleSql.Tree.Decls) (C : GoogleSql.Core.Decls) (vs : Views) (x : String × GoogleSql.Tree.Stage) (rest : GoogleSql.Tree.Stages) :
    GoogleSql.Tree.stagesConv D C vs (x :: rest) = stageConv D C vs x >>= fun c =>
      match c.stage with
      | .view r _ | .cached r _ => GoogleSql.Tree.stagesConv (D.grow c.outs) C ((c.name, vs.plan r) :: vs) rest >>= fun l => .ok (c :: l)
      | .result _ ⟨_, true, _⟩ => GoogleSql.Tree.stagesConv (D.grow c.outs) C vs rest >>= fun l => .ok (c :: l)
      | _ => GoogleSql.Tree.stagesConv (D.grow c.outs) (GoogleSql.Tree.growTables C c.outs) vs rest >>= fun l => .ok (c :: l) := by
  obtain ⟨n, x⟩ := x
  unfold stageConv
  cases x with
  | single v s =>
    simp only [GoogleSql.Tree.stagesConv]
    cases GoogleSql.Tree.nodesConv D C vs [⟨n, v, s, none⟩] with
    | error e => rfl
    | ok cl =>
      simp only [bind, Except.bind]
      split
      · split <;> rfl
      · split
        · rfl
        · rename_i r ts k g h
          have h := Decidable.not_not.1 (not_or.1 h).1
          cases k with
          | true => rfl
          | false =>
            simp only [GoogleSql.Tree.growTables, List.foldl_cons, List.foldl_nil, GoogleSql.Tree.leaveTable_stored]
            rw [h]; rfl
      · rfl
  | cached s =>
    simp only [GoogleSql.Tree.stagesConv]
    cases GoogleSql.Tree.nodesConv D C vs [⟨n, true, s, none⟩] with
    | error e => rfl
    | ok cl =>
      simp only [bind, Except.bind]
      split
      · split <;> rfl
      · rfl
  | script s outs =>
    simp only [GoogleSql.Tree.stagesConv]
    cases GoogleSql.Tree.scriptConv D C vs n s outs with
    | error e => rfl
    | ok r => obtain ⟨seg, made⟩ := r; rfl
  | update c u r =>
    simp only [GoogleSql.Tree.stagesConv]
    cases GoogleSql.Tree.segmentConv D C vs (GoogleSql.Core.after n) c with
    | error e => rfl
    | ok a =>
      obtain ⟨create, cols⟩ := a
      simp only [bind, Except.bind]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl

/-- What later nodes read is declared in the tables alone. -/
theorem declared_grow (uses : Callee → Bool) : ∀ (outs : List (String × List (String × SqlType))) (visible : String → Option Layout),
    declared cs ((declared cs visible uses).grow outs).tables uses = (declared cs visible uses).grow outs
  | [], _ => rfl
  | o :: outs, visible => declared_grow uses outs ((declared cs visible uses).addCols o.1 o.2).tables

theorem stagesConv_eq (uses : Callee → Bool) : ∀ (ys : List (Ready ds cs)) (visible : String → Option Layout) (C : GoogleSql.Core.Decls) (vs : Views),
    stagesConv uses visible C vs ys = GoogleSql.Tree.stagesConv (declared cs visible uses) C vs (ys.map fun y => (y.done.raw.name, y.done.source))
  | [], _, _, _ => rfl
  | y :: ys, visible, C, vs => by
    rw [List.map_cons, stagesConv_cons, stagesConv, readyConv_eq]
    congr 1; funext c
    dsimp only
    split <;> · rw [stagesConv_eq uses ys, declared_grow] <;> rfl

/-! #### With the types of the views found once -/

/-- `singleConv`, with the columns `ks` of the views. -/
def singleBy (C : GoogleSql.Core.Decls) (vs : Views) (ks : GoogleSql.Core.ViewCols) (taken : Bool) (n : String) (v k : Bool) (names : List String)
    (found : List (String × SqlType)) (r : Rel) : GoogleSql.Tree.V GoogleSql.Tree.Converted :=
  if r.readsWork then singleConv C vs taken n v k names found r else do
  if taken then GoogleSql.Tree.bad "pipeline" s!"two tables have the name {n}"
  let ts := found.map (·.2)
  if r.type? (C.over ks) [] ≠ some ts then GoogleSql.Tree.bad "pipeline" s!"the types of {n} differ with the views in place"
  let cols := names.zip ts
  if cols.map (·.2) ≠ ts ∨ cols.map (·.1) ≠ names then GoogleSql.Tree.bad "pipeline" s!"the columns of {n}"
  .ok ⟨n, cols, [(n, cols)], if v then .view r ts else .result r ⟨ts, k, none⟩⟩

theorem singleBy_eq {C : GoogleSql.Core.Decls} {vs : Views} {ks : GoogleSql.Core.ViewCols} (h : vs.Typed C ks) (taken : Bool) (n : String) (v k : Bool)
    (names : List String) (found : List (String × SqlType)) (r : Rel) : singleBy C vs ks taken n v k names found r = singleConv C vs taken n v k names found r := by
  unfold singleBy
  split
  · rfl
  rename_i hw
  have hw := h.plan_work (Bool.eq_false_iff.2 hw)
  unfold singleConv
  cases taken with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    rw [← Rel.type_plan h r []]
    by_cases ht : (vs.plan r).type? C [] = some (found.map (·.2))
    · rw [ite_eq_right (Decidable.not_not.2 ht), ite_eq_right (Decidable.not_not.2 ht), GoogleSql.Tree.reads_declared ht hw]; rfl
    · rw [ite_eq_left ht, ite_eq_left ht]; rfl

/-- `stageConv`, with the columns `ks` of the views. -/
def stageBy (D : GoogleSql.Tree.Decls) (C : GoogleSql.Core.Decls) (vs : Views) (ks : GoogleSql.Core.ViewCols) (x : String × GoogleSql.Tree.Stage) :
    GoogleSql.Tree.V GoogleSql.Tree.Converted :=
  (GoogleSql.Tree.stagesBy D C vs ks [x]) >>= fun
    | [c] => .ok c
    | _ => GoogleSql.Tree.bad "pipeline" x.1

/-- `readyConv`, with the columns `ks` of the views. -/
def readyBy (uses : Callee → Bool) (visible : String → Option Layout) (C : GoogleSql.Core.Decls) (vs : Views) (ks : GoogleSql.Core.ViewCols) (y : Ready ds cs) :
    GoogleSql.Tree.V GoogleSql.Tree.Converted :=
  match y.once with
  | some o =>
    if o.fits visible uses && !y.done.source.isCached then
      singleBy C vs ks (visible y.done.raw.name).isSome y.done.raw.name y.done.source.isView y.done.source.asRead (o.stmt.output.map (·.1)) o.columns o.plan
    else stageBy (declared cs visible uses) C vs ks (y.done.raw.name, y.done.source)
  | none => stageBy (declared cs visible uses) C vs ks (y.done.raw.name, y.done.source)

theorem readyBy_eq (uses : Callee → Bool) (visible : String → Option Layout) {C : GoogleSql.Core.Decls} {vs : Views} {ks : GoogleSql.Core.ViewCols}
    (h : vs.Typed C ks) (y : Ready ds cs) : readyBy uses visible C vs ks y = readyConv uses visible C vs y := by
  unfold readyBy readyConv stageBy stageConv
  simp only [singleBy_eq h, GoogleSql.Tree.stagesBy_eq _ h]

/-- 意味: `stagesConv` と同じ変換。`ks` は、ビュー `vs` の列の型。後で作るテーブルが前のものと同じ名前を持つところからは、`stagesConv` で続ける。 -/
def stagesOnce (uses : Callee → Bool) (visible : String → Option Layout) (C : GoogleSql.Core.Decls) (vs : Views) (ks : GoogleSql.Core.ViewCols) :
    List (Ready ds cs) → GoogleSql.Tree.V (List GoogleSql.Tree.Converted)
  | [] => .ok []
  | y :: rest => do
    let c ← readyBy uses visible C vs ks y
    let visible' := ((declared cs visible uses).grow c.outs).tables
    match c.stage with
    | .view r ts | .cached r ts =>
      if r.type? (C.over ks) [] = some ts ∧ r.readsWork = false then .ok (c :: (← stagesOnce uses visible' C ((c.name, vs.plan r) :: vs) ((c.name, ts) :: ks) rest))
      else .ok (c :: (← stagesConv uses visible' C ((c.name, vs.plan r) :: vs) rest))
    | .result _ ⟨_, true, _⟩ => .ok (c :: (← stagesOnce uses visible' C vs ks rest))
    | _ =>
      if GoogleSql.Tree.newTables C c.outs then .ok (c :: (← stagesOnce uses visible' (GoogleSql.Tree.growTables C c.outs) vs ks rest))
      else .ok (c :: (← stagesConv uses visible' (GoogleSql.Tree.growTables C c.outs) vs rest))

theorem stagesOnce_eq (uses : Callee → Bool) : ∀ (ys : List (Ready ds cs)) (visible : String → Option Layout) {C : GoogleSql.Core.Decls} {vs : Views}
    {ks : GoogleSql.Core.ViewCols}, vs.Typed C ks → stagesOnce uses visible C vs ks ys = stagesConv uses visible C vs ys
  | [], _, _, _, _, _ => rfl
  | y :: ys, visible, C, vs, ks, h => by
    rw [stagesOnce, stagesConv, readyBy_eq uses visible h]
    congr 1; funext c
    dsimp only
    split
    iterate 2
      · split
        · rename_i ht; rw [stagesOnce_eq uses ys _ (h.cons ht.2 ((Rel.type_plan h _ _).trans ht.1))]
        · rfl
    · rw [stagesOnce_eq uses ys _ h]
    · split
      · rename_i hn; rw [stagesOnce_eq uses ys _ (h.within (GoogleSql.Tree.newTables_within hn))]
      · rfl

/-- `Translate.finished`, with the statements that were converted once. -/
def finished (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Partial ds cs) : M Translate.Delivered :=
  if !p.needed.isEmpty then Translate.stopNeed i.responses p.needed
  else if p.done.length ≠ f.static.sqls.length then Translate.stopFailed "a node of the closure could be neither converted nor asked for"
  else match Translate.declaredFault? f p.plain.done with
  | some t => Translate.stopInput t
  | none =>
    let visible := (Translate.treeDecls (Translate.usedInputs f p.plain.done) cs).tables
    let uses := fun c => p.done.any (·.done.calls.contains c)
    let es : GoogleSql.Tree.Stages := p.done.map fun y => (y.done.raw.name, y.done.source)
    let conv : GoogleSql.Tree.V (List GoogleSql.Tree.Converted) := do
      GoogleSql.Tree.Stages.fits (declared cs visible uses) es f.static.tr.name
      stagesOnce uses visible (declared cs visible uses).core [] [] p.done
    match conv with
    | .error r => Translate.stopReasons f.static.tr.name r
    | .ok cl =>
      match (cl.findSome? fun x => (Translate.outputFault? f x).map (x.name, ·)).or
          (Translate.pastFault? (Translate.usedInputs f p.plain.done ++ p.plain.done.flatMap fun d => Translate.leftTables d.raw.name d.source) (cl.map fun x => (x.name, x.cols, x.stage))) with
      | some (n, t) => Translate.stopUnsupported n "SQL" t
      | none =>
        match (Translate.cachedFault? (f.static.sources.map (·.table)) p.plain.done cl).or ((Translate.crossFault? f.ages f.static.tr.name f.static.drops f.static.files f.static.report.reading.writers f.static.content.nodes f.contracts p.plain.done cl).or (Translate.makerFault? f.static.report.reading.writers f.static.content.nodes p.plain.done)) with
        | some (n, c, t) => Translate.stopUnsupported n c t
        | none =>
          let d := Translate.assembled sha i f p.plain cl
          if d.Checked then Translate.noticed f.ages p.plain.done (Translate.besided p.plain.done (Translate.spanned p.plain.done (Translate.separated cs d))) else Translate.stopFailed "the converted pipeline does not pass its own checks"

theorem finished_eq (sha : ByteArray → String) (i : StepInput) (f : Fixed) (hf : f.contracts = cs) (p : Partial ds cs) :
    finished sha i f p = Translate.finished sha i f p.plain := by
  subst hf
  unfold finished Translate.finished
  have hd : Translate.finalDecls f p.plain.done =
      declared f.contracts (Translate.treeDecls (Translate.usedInputs f p.plain.done) f.contracts).tables fun c => p.done.any (·.done.calls.contains c) := by
    unfold Translate.finalDecls declared Translate.usedContracts Partial.plain
    simp only [List.any_map]
    rfl
  have hn : Translate.treesOf p.plain.done = p.done.map fun y => (y.done.raw.name, y.done.source) := by simp [Translate.treesOf, Partial.plain]
  have hl : p.plain.done.length = p.done.length := by simp [Partial.plain]
  rw [hd, hn, hl]
  dsimp only
  simp only [stagesOnce_eq _ _ _ .nil, stagesConv_eq]
  rfl

theorem declared_all (tables : List Schema.Table) (cs : List ContractDecl) :
    declared cs (Translate.treeDecls tables cs).tables (fun _ => true) = Translate.treeDecls tables cs := by
  have h : cs.filter (fun _ => true) = cs := List.filter_eq_self.2 fun _ _ => rfl
  show { Translate.treeDecls tables cs with contracts := (cs.filter fun _ => true).map ContractDecl.contract } = _
  rw [h]
  rfl

/-- 意味: ノードの文から 1 回だけ計算したもの。1 つの問い合わせの変換、要求と答え、文をいくつも送るノードを読んだ結果。 -/
structure Stock (sha : ByteArray → String) (ds : Proto.Descriptors) (cs : List ContractDecl) where
  once : Std.HashMap String (Once ds cs) := ∅
  kept : Std.HashMap String (Kept sha ds cs) := ∅
  steps : Std.HashMap String (OnceStep sha ds cs) := ∅

/-- 意味: ノードを依存の順にたどり、それぞれの文を 1 回だけ読んで変換した表。`tables` は、入力テーブル、`names` と `replies` は、ノードの
名前から解析器の 2 つの答えを引くもの、`ages` は、期限つきの宣言、`scripts` は、文をいくつも送るノードの、文ごとの答え。答えが無いか、断られるノードは、表に入らない。 -/
def convertedOnce (sha : ByteArray → String) (ds : Proto.Descriptors) (cs : List ContractDecl) (ages : List Schema.Table) (tables : Std.HashMap String Schema.Table)
    (names replies : String → Option Translate.Reply) (scripts : String → List Response) (nodes : List Adapter.RawNode) : Stock sha ds cs :=
  (nodes.foldl (fun (layouts, tables, acc) n =>
    let found := n.declaredDeps.filterMap fun d => (tables[d]?).filter (!·.columns.isEmpty)
    let see := fun (deps : List String) => deps.filterMap fun d => (layouts[d]?).map (d, ·)
    let keep := fun (sql sent : String) (reply : ByteArray) =>
      match names n.name with
      | some (.answer 0 answer) => Kept.of sha ds cs n.name sql sent answer reply found
      | _ => none
    let layout := fun (cols : List (String × SqlType)) => (⟨cols.map (·.1), cols.map (·.2), (List.range cols.length).map some⟩ : Layout)
    if Translate.queryOnly n then
      match Translate.queryOf cs n, replies n.name with
      | .ok sql, some (.answer 0 payload) =>
        -- the tables of `Translate.nodeStep` are those the statement mentions; where the two differ, `Answered.kept` keeps nothing
        let fading := fun (s : Stmt) (q : Rel) =>
          let named := (q.tables ++ s.scan.mentions).map GoogleSql.Tree.current
          let read := found.filter fun t => named.contains t.table
          if Translate.loses n read then some (Translate.expiring read, n.expires) else none
        match Once.of ds cs (n.wholeText sql) payload (see n.declaredDeps) fading with
        | some o =>
          let kept := match keep (Translate.namesText (n, sql)) (n.wholeText sql) payload with
            | some k => acc.kept.insert n.name k
            | none => acc.kept
          (layouts.insert n.name (layout o.columns), tables.insert n.name (Translate.nodeTable n o.columns),
            { acc with once := acc.once.insert n.name o, kept })
        | none => (layouts, tables, acc)
      | _, _ => (layouts, tables, acc)
    else
      -- of `k` only the part of round A is used: `translate` asks nothing about the compiled query of such a node alone
      match n.compiledSql.bind fun sql => (keep (Translate.namesText (n, sql)) (Translate.namesText (n, sql)) ByteArray.empty).map (sql, ·) with
      | none => (layouts, tables, acc)
      | some (sql, k) =>
        let moved := n.declaredDeps.filter fun d => layouts.contains (GoogleSql.Core.after d)
        match OnceStep.of sha ds cs ages (scripts n.name) ⟨n, sql, k.asked, k.names, k.answer⟩ found moved
            (see (n.declaredDeps ++ moved.map GoogleSql.Core.after)) with
        | none => (layouts, tables, acc)
        | some o =>
          -- the other tables of an operation, as in `Translate.seen` and `Translate.tablesAfter`
          let others := (o.done.source.others n.name).map fun x => (x, o.done.source.columnsOf x.2)
          let layouts := others.foldl (fun l x => (l.insert x.1.1 (layout x.2)).insert x.1.2 (layout x.2)) layouts
          let tables := others.foldl (fun l x =>
            let made := Translate.outputTable x.1.1 x.2
            l.insert x.1.1 (Translate.faded o.done.fading { made with expires := ((l[x.1.1]?).map (·.expires)).getD made.expires })) tables
          let visible := layouts.insert n.name (layout o.columns)
          (if o.done.source.isUpdate then visible.insert (GoogleSql.Core.after n.name) (layout o.columns) else visible,
            tables.insert n.name (Translate.faded o.done.fading (Translate.nodeTable n o.columns)),
            { acc with kept := acc.kept.insert n.name k, steps := acc.steps.insert n.name o }))
    (tables.map fun _ => Translate.layout, tables, ({} : Stock sha ds cs))).2.2

end
end Flowtract.Assess

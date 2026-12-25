import Flowtract.Translate
import Std.Data.HashMap
import Flowtract.GoogleSql.Tree.Extend
import Flowtract.Assess.Kept

/-!
# Flowtract.Assess.Once — every statement is read and converted once per run

A node stands in the closure of many targets, and `Translate.run` reads and converts it for each of them. Within
one run nothing about it differs: the SQL, the answer of the analyzer, the contracts, the columns of what it reads.
`Once` holds what the statement of a node became, with the proof that the functions `translate` runs give the same;
`nodeStep` and `finished` are those of `Translate` with this result put in where it fits (`nodeStep_eq`,
`finished_eq`). Nothing is kept from one run to the next.
-/

namespace Flowtract.Assess

open Flowtract.GoogleSql (Keeps)
open Flowtract.GoogleSql.Tree (Stmt Layout Refusals)
open Flowtract.GoogleSql.Core (SqlType Rel Callee Views Closure)
open Flowtract.Translate (M ContractDecl Response Done Mentioned Exchange Fixed StepInput)

deriving instance DecidableEq for Layout

def tableOf (l : List (String × Layout)) (n : String) : Option Layout := l.lookup n

/-- 意味: 変換が使う宣言。文から見えるテーブルは `tables`、契約は、`cs` のうち相手が `uses` に当たるもの。 -/
def declared (cs : List ContractDecl) (tables : String → Option Layout) (uses : Callee → Bool) : GoogleSql.Tree.Decls :=
  { Translate.treeDecls [] cs with tables, contracts := (cs.filter fun c => uses c.callee).map (·.contract) }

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

/-- What the statement of one node became in this run.

意味: この実行で、ノード 1 つの文が何になったか。解析器の答え、その木、変換の結果（列と計画）と、変換が読んだテーブルの列。`cs` は契約、
`ds` は記述子集合、`sql` は文。最後の 2 つは、`translate` の関数が同じ結果を返すことの証明。 -/
structure Once (ds : Proto.Descriptors) (cs : List ContractDecl) where
  sql : String
  payload : ByteArray
  tree : Proto.Msg
  stmt : Stmt
  columns : List (String × SqlType)
  plan : Rel
  layouts : List (String × Layout)
  decoded : Proto.decode ds GoogleSql.Analyzer.Entry.analyze.responseType payload = .ok tree
  understood : ∀ node, Translate.understood (declared cs (tableOf layouts) plan.callees.contains) node sql tree = .ok (stmt, columns, plan)
  converted : stmt.conv (declared cs (tableOf layouts) plan.callees.contains) = .ok (columns, plan)

namespace Once
variable {ds : Proto.Descriptors} {cs : List ContractDecl}

/-- 意味: 宣言が、変換が読んだテーブルの列と、呼んだ契約を、同じ内容で述べているか。 -/
def fits (o : Once ds cs) (tables : String → Option Layout) (uses : Callee → Bool) : Bool :=
  o.layouts.all (fun x => decide (tables x.1 = some x.2)) && o.plan.callees.all uses

theorem within_of {tables tables' : String → Option Layout} {uses uses' : Callee → Bool} (ht : ∀ n l, tables n = some l → tables' n = some l)
    (hu : ∀ f, uses f = true → uses' f = true) : (declared cs tables uses).Within (declared cs tables' uses') := by
  refine ⟨ht, fun f c hc => ?_, rfl, rfl⟩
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

theorem within {o : Once ds cs} {tables : String → Option Layout} {uses : Callee → Bool} (h : o.fits tables uses = true) :
    (declared cs (tableOf o.layouts) o.plan.callees.contains).Within (declared cs tables uses) := by
  simp only [fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact within_of (fun n l hl => h.1 (n, l) (tableOf_mem hl)) fun f hf => h.2 f (List.contains_iff_mem.1 hf)

theorem conv_eq {o : Once ds cs} {tables : String → Option Layout} {uses : Callee → Bool} (h : o.fits tables uses = true) :
    o.stmt.conv (declared cs tables uses) = .ok (o.columns, o.plan) := GoogleSql.Tree.Stmt.conv_within (within h) _ _ o.converted

/-- `Translate.understood` reads the declarations in the conversion only. -/
theorem understood_of {D D' : GoogleSql.Tree.Decls} {node sql : String} {m : Proto.Msg} {x : Stmt × List (String × SqlType) × Rel}
    (he : D'.env = D.env) (h : Translate.understood D node sql m = .ok x) (hc : x.1.conv D' = .ok x.2) :
    ∀ node', Translate.understood D' node' sql m = .ok x := by
  intro node'
  unfold Translate.understood at h ⊢
  rw [he]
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
        · cases h
        · rename_i hn
          cases h
          dsimp only at hc ⊢
          rw [hc]; dsimp only; rw [hf]; dsimp only; rw [hn]

theorem understood_eq {o : Once ds cs} {tables : String → Option Layout} {uses : Callee → Bool} (h : o.fits tables uses = true) (node : String) :
    Translate.understood (declared cs tables uses) node o.sql o.tree = .ok (o.stmt, o.columns, o.plan) :=
  understood_of (D := declared cs (tableOf o.layouts) o.plan.callees.contains) (D' := declared cs tables uses) rfl (o.understood "") (conv_eq h) node

theorem converted_of {D : GoogleSql.Tree.Decls} {node sql : String} {m : Proto.Msg} {x : Stmt × List (String × SqlType) × Rel}
    (h : Translate.understood D node sql m = .ok x) : x.1.conv D = .ok x.2 := by
  unfold Translate.understood at h
  split at h
  · unfold Translate.stopReasons at h; dsimp only at h; split at h <;> cases h
  · split at h
    · unfold Translate.stopReasons at h; dsimp only at h; split at h <;> cases h
    · rename_i hq
      split at h
      · cases h
      · split at h <;> cases h
        exact hq

/-- 意味: ノード 1 つの文を読んで変換した結果。`payload` は解析器の答え、`tables` は、文が読んでよいテーブルとその列。どこかで
断られれば「なし」。 -/
def of (ds : Proto.Descriptors) (cs : List ContractDecl) (sql : String) (payload : ByteArray) (tables : List (String × Layout)) : Option (Once ds cs) :=
  match hd : Proto.decode ds GoogleSql.Analyzer.Entry.analyze.responseType payload with
  | .error _ => none
  | .ok m =>
    match hu : Translate.understood (declared cs (tableOf tables) fun _ => true) "" sql m with
    | .error _ => none
    | .ok (s, cols, q) =>
      match hc : s.conv (declared cs (tableOf tables) q.callees.contains) with
      | .error _ => none
      | .ok x =>
        have hx : x = (cols, q) := by
          have := GoogleSql.Tree.Stmt.conv_within (within_of (fun _ _ h => h) fun _ _ => rfl) s x hc
          rw [converted_of hu] at this
          cases this; rfl
        some { sql, payload, tree := m, stmt := s, columns := cols, plan := q, layouts := tables, decoded := hd
               understood := understood_of (D := declared cs (tableOf tables) fun _ => true) rfl hu (hx ▸ hc), converted := hx ▸ hc }

end Once

/-! ## The steps of `translate` with it -/

section
variable {ds : Proto.Descriptors} {cs : List ContractDecl}

/-- 意味: 変換を終えたノードと、そのために使った、1 回だけ行った変換（あれば）。 -/
structure Ready (ds : Proto.Descriptors) (cs : List ContractDecl) where
  done : Done
  once : Option (Once ds cs)
  same : ∀ o ∈ once, o.stmt = done.stmt

/-- `Translate.Progress` with what was converted once. -/
structure Partial (ds : Proto.Descriptors) (cs : List ContractDecl) where
  visible : String → Option Layout
  tables : List Schema.Table
  done : List (Ready ds cs) := []
  needed : List Translate.Request := []
  exchanges : List Exchange := []

def Partial.plain (p : Partial ds cs) : Translate.Progress :=
  ⟨declared cs p.visible fun _ => true, p.tables, p.done.map (·.done), p.needed, p.exchanges⟩

/-- 意味: 1 つの文についての答えと変換の結果。答えのバイト列、木、列、計画と、使った 1 回だけの変換。 -/
structure Answered (ds : Proto.Descriptors) (cs : List ContractDecl) where
  payload : ByteArray
  stmt : Stmt
  columns : List (String × SqlType)
  plan : Rel
  once : Option (Once ds cs)
  same : ∀ o ∈ once, o.stmt = stmt

/-- 意味: 答えを `translate` の関数で読み、変換したもの。 -/
def plainly (responses : List Response) (visible : String → Option Layout) (node sql : String) (r : Translate.Request) : M (Option (Answered ds cs)) :=
  match Translate.answerOf ds responses node r with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some (m, payload)) =>
    match Translate.understood (declared cs visible fun _ => true) node sql m with
    | .error e => .error e
    | .ok (s, cols, q) => .ok (some ⟨payload, s, cols, q, none, by simp⟩)

/-- 意味: ノードについて 1 回だけ行った変換が、同じ SQL と同じ答えについてのもので、いま見えるテーブルに合うなら、それを使う。そうでなければ、
`translate` の関数で読んで変換する。 -/
def answered (once : String → Option (Once ds cs)) (look : String → Option Response) (responses : List Response) (visible : String → Option Layout) (node sql : String) (r : Translate.Request) :
    M (Option (Answered ds cs)) :=
  match once node, look r.id with
  | some o, some ⟨_, .answer 0 payload⟩ =>
    if sameBytes o.payload payload = true ∧ o.sql = sql ∧ r.entry = .analyze ∧ o.fits visible (fun _ => true) = true then
      .ok (some ⟨o.payload, o.stmt, o.columns, o.plan, some o, by simp⟩)
    else plainly responses visible node sql r
  | _, _ => plainly responses visible node sql r

/-- What of an answer the conversion uses. -/
def Answered.said (a : Answered ds cs) : ByteArray × Stmt × List (String × SqlType) × Rel := (a.payload, a.stmt, a.columns, a.plan)

theorem answered_eq (once : String → Option (Once ds cs)) {look : String → Option Response} {responses : List Response}
    (hl : ∀ id, look id = responses.find? (·.id == id)) (visible : String → Option Layout) (node sql : String) (r : Translate.Request) :
    (answered once look responses visible node sql r).map (·.map (·.said)) =
      (plainly (ds := ds) (cs := cs) responses visible node sql r).map (·.map (·.said)) := by
  unfold answered
  split
  · rename_i o id payload _ hr
    split
    · rename_i h
      rw [hl] at hr
      obtain ⟨h1, h2, h3, h4⟩ := h
      have h1 := sameBytes_iff.1 h1
      have : Translate.answerOf ds responses node r = .ok (some (o.tree, o.payload)) :=
        answerOf_ok (h1 ▸ hr) (by rw [h3]; exact o.decoded)
      unfold plainly
      rw [this]; dsimp only
      rw [← h2, Once.understood_eq h4]; rfl
    · rfl
  · rfl

/-- What `translate` computes in each of the three cases. -/
theorem answered_says (once : String → Option (Once ds cs)) {look : String → Option Response} {responses : List Response}
    (hl : ∀ id, look id = responses.find? (·.id == id)) (visible : String → Option Layout) (node sql : String) (r : Translate.Request) :
    match answered once look responses visible node sql r with
    | .error e => Translate.answerOf ds responses node r = .error e ∨ ∃ m payload,
        Translate.answerOf ds responses node r = .ok (some (m, payload)) ∧ Translate.understood (declared cs visible fun _ => true) node sql m = .error e
    | .ok none => Translate.answerOf ds responses node r = .ok none
    | .ok (some a) => ∃ m, Translate.answerOf ds responses node r = .ok (some (m, a.payload)) ∧
        Translate.understood (declared cs visible fun _ => true) node sql m = .ok (a.stmt, a.columns, a.plan) := by
  have key := answered_eq once hl visible node sql r
  revert key
  generalize answered once look responses visible node sql r = y
  unfold plainly
  cases h : Translate.answerOf ds responses node r with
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
          obtain ⟨h1, h2, h3, h4⟩ := key
          exact ⟨m, by rw [h1], by rw [h', h2, h3, h4]⟩

/-- `Translate.nodeStep`, with the statements that were converted once. -/
def nodeStep {sha : ByteArray → String} (once : String → Option (Once ds cs)) (keep : String → Option (Kept sha ds cs)) (look : String → Option Response)
    (responses : List Response) (f : Fixed) (resolve : String → Option String) (p : Partial ds cs) (x : Mentioned) : M (Partial ds cs) :=
  let k := keep x.node.name
  let deps := (x.node.declaredDeps.filter (¬ f.external.contains ·)).filter (x.names.filterMap resolve).contains
  if !deps.all fun d => p.tables.any (·.table = d) then .ok p
  else
    let tables := deps.filterMap fun d => p.tables.find? (·.table = d)
    match request k tables x.node.name x.sql with
    | .error e => .error e
    | .ok r =>
      match answered once look responses p.visible x.node.name x.sql r with
      | .error e => .error e
      | .ok none => .ok { p with needed := p.needed ++ [r] }
      | .ok (some a) =>
          if !a.plan.tables.all ((x.names.filterMap resolve).contains ·) then
            Translate.stopFailed ("node " ++ x.node.name ++ ": the converted query reads a table the analyzer did not list for the statement")
          else .ok
              { visible := ((declared cs p.visible fun _ => true).add x.node.name (a.columns.map (·.1)) (a.columns.map (·.2))).tables
                tables := p.tables ++ [Translate.outputTable x.node.name a.columns]
                done := p.done ++ [⟨⟨x.node, x.sql, tables, a.stmt, a.columns.map (·.1), a.plan.callees.eraseDups, a.plan.tables.eraseDups⟩, a.once, a.same⟩]
                needed := p.needed
                exchanges := p.exchanges ++
                  [⟨x.request.id, x.request.entry.name, digest sha (k.map (·.askedDigest)) x.request.payload, digest sha (k.map (·.answerDigest)) x.payload⟩, 
                    ⟨r.id, r.entry.name, digest sha (k.map (·.requestDigest)) r.payload, digest sha (k.map (·.replyDigest)) a.payload⟩] }

theorem nodeStep_eq {sha : ByteArray → String} (once : String → Option (Once ds cs)) (keep : String → Option (Kept sha ds cs)) {look : String → Option Response}
    {responses : List Response} (hl : ∀ id, look id = responses.find? (·.id == id)) (f : Fixed) (hf : f.contracts = cs)
    (g : Dependency.Graph) (p : Partial ds cs) (x : Mentioned) :
    (nodeStep once keep look responses f g.resolve p x).map (·.plain) = Translate.nodeStep sha ds responses f g p.plain x := by
  unfold nodeStep Translate.nodeStep
  dsimp only [Partial.plain]
  simp only [request_eq, digest_eq]
  rw [hf]
  split
  · rename_i h; exact Eq.trans rfl (ite_eq_left h).symm
  · rename_i h; refine Eq.trans ?_ (ite_eq_right h).symm
    cases Translate.request ds (List.filterMap (fun d => p.tables.find? (·.table = d)) ((x.node.declaredDeps.filter (¬ f.external.contains ·)).filter (x.names.filterMap g.resolve).contains)) cs x.node.name x.sql with
    | error e => rfl
    | ok r =>
      dsimp only
      have key := answered_says once hl p.visible x.node.name x.sql r
      revert key
      cases answered once look responses p.visible x.node.name x.sql r with
      | error e =>
        rintro (h | ⟨m, payload, h, h'⟩)
        · rw [h]; rfl
        · rw [h]; dsimp only; rw [h']; rfl
      | ok y =>
        cases y with
        | none => intro h; rw [show Translate.answerOf ds responses x.node.name r = .ok none from h]; rfl
        | some a =>
          rintro ⟨m, h, h'⟩
          rw [h]; dsimp only; rw [h']; dsimp only
          split
          · rfl
          · simp only [Except.map, List.map_append, List.map_cons, List.map_nil]; rfl

theorem steps_eq {sha : ByteArray → String} (once : String → Option (Once ds cs)) (keep : String → Option (Kept sha ds cs)) {look : String → Option Response}
    {responses : List Response} (hl : ∀ id, look id = responses.find? (·.id == id)) (f : Fixed) (hf : f.contracts = cs)
    (g : Dependency.Graph) : ∀ (xs : List Mentioned) (p : Partial ds cs),
    (xs.foldlM (nodeStep once keep look responses f g.resolve) p).map (·.plain) = xs.foldlM (Translate.nodeStep sha ds responses f g) p.plain
  | [], _ => rfl
  | x :: xs, p => by
    simp only [List.foldlM_cons, ← nodeStep_eq once keep hl f hf g p x]
    cases nodeStep once keep look responses f g.resolve p x with
    | error e => rfl
    | ok p' => exact steps_eq once keep hl f hf g xs p'

/-! ### The conversion of the whole pipeline -/

/-- 意味: 文の変換。1 回だけ行った変換が合えば、その結果。 -/
def convOf (x : Ready ds cs) (visible : String → Option Layout) (uses : Callee → Bool) : GoogleSql.Tree.V (List (String × SqlType) × Rel) :=
  match x.once with
  | some o => if o.fits visible uses then .ok (o.columns, o.plan) else x.done.stmt.conv (declared cs visible uses)
  | none => x.done.stmt.conv (declared cs visible uses)

theorem convOf_eq (x : Ready ds cs) (visible : String → Option Layout) (uses : Callee → Bool) :
    convOf x visible uses = x.done.stmt.conv (declared cs visible uses) := by
  unfold convOf
  split
  · rename_i o ho
    split
    · rename_i h; rw [← x.same o ho, Once.conv_eq h]
    · rfl
  · rfl

/-- `Tree.stagesConv`, with the statements that were converted once. -/
def stagesConv (uses : Callee → Bool) (visible : String → Option Layout) (C : GoogleSql.Core.Decls) (vs : Views) :
    List (Ready ds cs) → GoogleSql.Tree.V (List GoogleSql.Tree.Converted)
  | [] => .ok []
  | y :: rest => do
    let n := y.done.raw.name
    if (visible n).isSome then GoogleSql.Tree.bad "pipeline" s!"two tables have the name {n}"
    let (found, r) ← convOf y visible uses
    let ts := found.map (·.2)
    let plan := vs.plan r
    if plan.type? C [] ≠ some ts then GoogleSql.Tree.bad "pipeline" s!"the types of {n} differ with the views in place"
    if !plan.tables.all fun n => (C.tables n).isSome then GoogleSql.Tree.bad "pipeline" s!"{n} reads a table that is not there"
    let names := y.done.stmt.output.map (·.1)
    let cols := names.zip ts
    if cols.map (·.2) ≠ ts ∨ cols.map (·.1) ≠ names then GoogleSql.Tree.bad "pipeline" s!"the columns of {n}"
    let visible' := ((declared cs visible uses).addCols n cols).tables
    if y.done.raw.kind == .view then
      .ok (⟨n, cols, .view r ts⟩ :: (← stagesConv uses visible' C ((n, plan) :: vs) rest))
    else
      .ok (⟨n, cols, .table r ts⟩ :: (← stagesConv uses visible' (GoogleSql.Tree.addTable C n ts) vs rest))

theorem stagesConv_eq (uses : Callee → Bool) : ∀ (ys : List (Ready ds cs)) (visible : String → Option Layout) (C : GoogleSql.Core.Decls) (vs : Views),
    stagesConv uses visible C vs ys = GoogleSql.Tree.stagesConv (declared cs visible uses) C vs (ys.map fun y => (y.done.raw.name, y.done.source))
  | [], _, _, _ => rfl
  | y :: ys, visible, C, vs => by
    simp only [stagesConv, List.map_cons, Translate.Done.source, GoogleSql.Tree.stagesConv, GoogleSql.Tree.nodesConv, convOf_eq,
      fun v C vs => stagesConv_eq uses ys v C vs]
    by_cases h1 : ((declared cs visible uses).tables y.done.raw.name).isSome = true
    · have h1' : (visible y.done.raw.name).isSome = true := h1
      simp only [h1, h1', ↓reduceIte]; rfl
    have h1' : ¬ (visible y.done.raw.name).isSome = true := h1
    simp only [h1, h1']
    cases h2 : y.done.stmt.conv (declared cs visible uses) with
    | error e => rfl
    | ok x =>
      obtain ⟨found, r⟩ := x
      simp only [bind, Except.bind]
      by_cases h3 : (vs.plan r).type? C [] = some (found.map (·.2))
      · by_cases h4 : (vs.plan r).tables.all (fun n => (C.tables n).isSome) = true
        · cases hk : (y.done.raw.kind == .view) <;> simp [h3, h4] <;> rfl
        · cases hk : (y.done.raw.kind == .view) <;> simp [h3, h4] <;> rfl
      · cases hk : (y.done.raw.kind == .view) <;> simp [h3] <;> rfl

/-- `Translate.finished`, with the statements that were converted once. -/
def finished (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Partial ds cs) : M Translate.Delivered :=
  if !p.needed.isEmpty then .error (.need p.needed (f.static.sqls.length - p.done.length - 1))
  else if p.done.length ≠ f.static.sqls.length then Translate.stopFailed "a node of the closure could be neither converted nor asked for"
  else
    let visible := (Translate.treeDecls f.static.sources cs).tables
    let uses := fun c => p.done.any (·.done.calls.contains c)
    let es : GoogleSql.Tree.Stages := p.done.map fun y => (y.done.raw.name, y.done.source)
    let conv : GoogleSql.Tree.V (List GoogleSql.Tree.Converted) := do
      GoogleSql.Tree.Stages.fits (declared cs visible uses) es f.static.tr.name
      stagesConv uses visible (declared cs visible uses).core [] p.done
    match conv with
    | .error r => Translate.stopReasons f.static.tr.name r
    | .ok cl =>
      let d := Translate.assembled sha i f p.plain cl
      if d.Checked then .ok d else Translate.stopFailed "the converted pipeline does not pass its own checks"

theorem finished_eq (sha : ByteArray → String) (i : StepInput) (f : Fixed) (hf : f.contracts = cs) (p : Partial ds cs) :
    finished sha i f p = Translate.finished sha i f p.plain := by
  unfold finished Translate.finished
  have hd : Translate.finalDecls f p.plain.done =
      declared cs (Translate.treeDecls f.static.sources cs).tables fun c => p.done.any (·.done.calls.contains c) := by
    subst hf
    unfold Translate.finalDecls declared Translate.usedContracts Partial.plain
    simp only [List.any_map]
    rfl
  have hn : (p.plain.done.map fun d => (d.raw.name, d.source)) = p.done.map fun y => (y.done.raw.name, y.done.source) := by simp [Partial.plain]
  have hl : p.plain.done.length = p.done.length := by simp [Partial.plain]
  rw [hd, hn, hl]
  dsimp only
  simp only [stagesConv_eq]
  rfl

theorem declared_all (tables : List Schema.Table) (cs : List ContractDecl) :
    declared cs (Translate.treeDecls tables cs).tables (fun _ => true) = Translate.treeDecls tables cs := by
  have h : cs.filter (fun _ => true) = cs := List.filter_eq_self.2 fun _ _ => rfl
  show { Translate.treeDecls tables cs with contracts := (cs.filter fun _ => true).map ContractDecl.contract } = _
  rw [h]
  rfl

/-- 意味: ノードの文から 1 回だけ計算したもの。変換と、要求と答え。 -/
structure Stock (sha : ByteArray → String) (ds : Proto.Descriptors) (cs : List ContractDecl) where
  once : Std.HashMap String (Once ds cs) := ∅
  kept : Std.HashMap String (Kept sha ds cs) := ∅

/-- 意味: ノードを依存の順にたどり、それぞれの文を 1 回だけ読んで変換した表。`tables` は、入力テーブル、`names` と `replies` は、ノードの
名前から解析器の 2 つの答えを引くもの。答えが無いか、断られる文は、表に入らない。 -/
def convertedOnce (sha : ByteArray → String) (ds : Proto.Descriptors) (cs : List ContractDecl) (tables : Std.HashMap String Schema.Table)
    (names replies : String → Option Translate.Reply) (nodes : List Adapter.RawNode) : Stock sha ds cs :=
  (nodes.foldl (fun (layouts, tables, acc) n =>
    match n.compiledSql, replies n.name with
    | some sql, some (.answer 0 payload) =>
      match Once.of ds cs sql payload (n.declaredDeps.filterMap fun d => (layouts[d]?).map (d, ·)) with
      | some o =>
        let kept := match names n.name with
          | some (.answer 0 answer) =>
            match Kept.of sha ds cs n.name sql answer payload (n.declaredDeps.filterMap (tables[·]?)) with
            | some k => acc.kept.insert n.name k
            | none => acc.kept
          | _ => acc.kept
        (layouts.insert n.name ⟨o.columns.map (·.1), o.columns.map (·.2), (List.range o.columns.length).map some⟩,
          tables.insert n.name (Translate.outputTable n.name o.columns), ⟨acc.once.insert n.name o, kept⟩)
      | none => (layouts, tables, acc)
    | _, _ => (layouts, tables, acc)) (tables.map fun _ => Translate.layout, tables, ({} : Stock sha ds cs))).2.2

end
end Flowtract.Assess

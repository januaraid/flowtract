import Lean
import Flowtract.Verify.Toolbox
import Flowtract.Spec
import Verifier.Closure

/-!
# Verifier.Library — the declarations of the formal package a work package shows

A work package gives the author of a proof the Lean text of the definitions the goals are
stated with, and the statements of lemmas that are usually needed. Both lists are computed
when this file is compiled, from the environment and the source files it is compiled
with, and are part of the executable:

* **Definitions** (`group = "definition"`): every declaration of the formal package that
  the goal definitions (`Flowtract.Verify.postGoal`, `successGoal`, `runGoal`, `satGoal`, `satShown`), the
  propositions of a counterexample (`Flowtract.Verify.postRefutes`, `runRefutes`) and
  the statements of the listed lemmas reach — through types, through the bodies of
  definitions, through the constructors of inductive types — down to the declarations of
  the Lean distribution, which are not shown. So every name of the formal package that a
  shown definition uses is itself shown. A definition is shown as written in its source
  file, with its documentation comment; a declaration Lean generates (a constructor, a
  projection, a recursor, an auxiliary definition, an instance of a `deriving` clause) is
  not shown by itself — it is part of the text of the declaration it belongs to — but what
  it refers to is followed. The order is the order of the source: modules in import order,
  declarations by line. A theorem is never followed into its proof.
* **Lemmas** (`group = "lemma"`): every theorem and definition of the module
  `Flowtract.GoogleSql.Core.Lemmas` (supporting lemmas about the evaluation of SQL, written for
  authors of proofs), then the fixed lists `goalLemmas`, `stateLemmas` for tables that keep their content, `keyLemmas` for a declared key, `clockLemmas` for the current date and time and `dateLemmas` for dates of the data. A theorem is shown by its
  documentation comment and its statement as Lean prints it from the checked type (with
  the namespaces `Flowtract`, `Flowtract.Verify` and `Flowtract.GoogleSql.Core` open) — not as
  written, and never with a part of its proof.

The instruction text prints less than these lists where a reader does not need it (`Item.isFunction`, `Item.isCase`, `Item.isScript`, `Item.isState`, `Item.isClock`); the
machine-readable work package has all of them.

The selection is for the reader; it is not a definition of what a proof may use (a proof
may use every declaration of the formal package and of Lean). What is not covered: a
declaration of the formal package that only a statement or an assumption of the user's
project refers to is not in the lists (the verifier names such declarations in the
instruction text, `Verifier.Main`); a name that appears only inside a documentation
comment is not followed.

This is program code: the texts are shown to the reader and take no part in any judgement.
-/

open Lean

namespace Verifier.Library

/-- One declaration of the formal package as a work package shows it. -/
structure Item where
  name : String
  /-- `definition` or `theorem`. -/
  kind : String
  /-- `definition` (what the goals are stated with) or `lemma` (what usually helps). -/
  group : String
  /-- The content identity of the declaration (`Flowtract.Catalog.Decl.digest`). -/
  digest : String
  /-- The module that declares it. -/
  modul : String
  /-- The Lean text: a definition as written; a theorem as its documentation comment and
  its statement as Lean prints it. -/
  text : String
  deriving Repr

instance : ToExpr Item where
  toTypeExpr := .const ``Item []
  toExpr x := mkApp6 (.const ``Item.mk []) (toExpr x.name) (toExpr x.kind) (toExpr x.group)
    (toExpr x.digest) (toExpr x.modul) (toExpr x.text)

/-- The meaning of a single SQL function or of one of the rarer aggregates: a reader looks up the few the SQL calls. -/
def Item.isFunction (x : Item) : Bool :=
  x.kind == "definition" && x.modul != "Flowtract.GoogleSql.Core.Agg.Basic" &&
    ["Builtin.", "Lib.", "Agg."].any fun p => x.modul.startsWith ("Flowtract.GoogleSql.Core." ++ p)

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core in
/-- The roots of the definitions: the goals. -/
def goalRoots : List Name :=
  [``postGoal, ``successGoal, ``runGoal, ``satGoal, ``satShown, ``postRefutes, ``runRefutes,
    ``Program.postGoal, ``Program.successGoal, ``Program.runGoal, ``Program.satGoal, ``Program.satShown, ``Program.postRefutes, ``Program.runRefutes,
    ``stateSatisfies, ``everyRead, ``fixedRows, ``rowsOnlyAdded, ``unchanged, ``recordsBefore]

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core in
/-- The lemmas shown besides those of `Flowtract.GoogleSql.Core.Lemmas`, in the order they are shown. -/
def goalLemmas : List Name :=
  [ -- the goals of a run
    ``goals_iff, ``Closure.Goal.tables, ``Closure.Steps.table, ``Closure.Goal.storedTables, ``Closure.StoredSteps.table, ``Closure.StoredSteps.floats, ``Closure.StoredSteps.reading, ``Datum.write_array,
    ``Datum.write_floats, ``Row.write_cons_asIs, ``Row.write_cons_iff, ``Row.write_cons_float, ``Row.write_always, ``Row.written_map,
    ``Row.kept_rows, ``Row.kept_get, ``Row.write_get, ``Row.write_kept_of, ``Row.write_kept, ``Row.Stored.of_write, ``Row.kept_cons, ``Row.kept_typed,
    ``Closure.holds_view, ``successGoal_iff_runGoal, ``runGoal.ok,
    ``inputsConform_iff, ``InputRow.notNull, ``Value.int_cases, ``Value.bool_cases, ``Value.str_cases, ``Value.date_cases, ``Value.timestamp_cases, ``Row.Typed.each, ``Row.Typed.uncons,
    ``Runs.mono, ``postGoal_mono, ``runGoal_mono, ``satGoal_mono,
    -- a pipeline with cases
    ``Program.postGoal_parts, ``Program.runGoal_parts, ``stateSatisfies_holds, ``Program.after_every_run, ``Program.after_every_run_parts,
    -- an input that several statements read
    ``everyRead_holds, ``fixedRows_holds, ``rowsOnlyAdded_holds, ``unchanged_holds, ``unchanged_same, ``unchanged_added, ``unchanged_fixed, ``recordsBefore_holds, ``recordsBefore_apart,
    -- the premises can hold together
    ``satShown_of_input, ``satShown_empty, ``satShown_computed, ``satShown_at, ``satShown_nil, ``satGoal_nil, ``satGoal_of_input,
    -- the parts of a query that `Lemmas` does not have
    ``Rel.left_rows, ``Rel.full_rows, ``Rel.union_rows, ``Rel.limit_rows, ``Rel.agg_mem, ``Rel.agg_nodup, ``nodup_range, ``Rel.agg_source, ``Rel.agg_max, ``Rel.agg_min, ``Rel.agg_count, ``Rel.agg_max_reach, ``SumFits.of_bounds, ``Rel.project_adds, ``Expr.col_cell,
    -- what a condition that is TRUE says about the values, and values of functions
    ``Expr.each_true, ``Expr.any_true, ``Expr.eq_true, ``Expr.not_true, ``Rel.apply_exists, ``Rel.asksIn, ``Rel.apply_in, ``Expr.col_true, ``Expr.notNull_true, ``Expr.int_true, ``Expr.int_cols, ``Expr.call_ok, ``Fns.case_ascii, ``Fns.greatest_int, ``Fns.least_int, ``Expr.call_builtin₂, ``Expr.safe_builtin, ``Expr.ifNull_int, ``AssumptionDef.holds.rows, ``Fns.case_null,
    ``Fns.value_null, ``extreme_mem, ``Value.le_int, ``Rel.den_typed,
    ``Datum.optHasType_iff, ``Row.write_asIs, ``Fn.dateAt_ok,
    -- contracts
    ``GoogleSql.Core.Contract.realizable_of_fails, ``GoogleSql.Core.Contract.realizable_of_row, ``GoogleSql.Core.Contract.realizable_of_output,
    ``Rel.rowwise_once, ``Rel.rowwise_once_map, ``Rel.table_rows, ``Closure.Steps.fits, ``Decls.Fits.typed,
    -- recursions
    ``Rel.recur_all, ``Rel.recur_mem, ``Rel.recur_base, ``Rel.recur_step, ``Rel.recur_level, ``Rel.recur_ends, ``Rel.recur_risks,
    -- the check of what a statement writes
    ``Rel.settled_den, ``Rel.settled_risks, ``Rel.checked_risks, ``Rel.checked_rows, ``Closure.Steps.checked, ``Closure.StoredSteps.checked,
-- no failure, and what a query keeps of the rows it reads
    ``Rel.quiet_risks, ``Den.Keeps.scan, ``Den.Keeps.filter, ``Den.Keeps.project, ``Den.Keeps.apply, ``Den.Keeps.window, ``Den.Keeps.join,
    ``Rel.project_sub, ``Rel.filter_sub, ``Rel.window_mem, ``Rel.apply_mem, ``Den.Keeps.nodup, ``Den.Keeps.mem, ``eq_of_key, ``Den.mem_join, ``Den.matched_one,
    -- counterexamples
    ``postRefutes_of, ``runRefutes_of, ``conforms_nil, ``Counterexample.world_conforms, ``Counterexample.world_conforms_of_base, ``plainWorld, ``askWorld,
    ``runRefutes_cause, ``postRefutes_not_goal, ``runRefutes_not_goal ]

open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core in
/-- The lemmas about tables that keep their content between runs, shown where the pipeline has one. -/
def stateLemmas : List Name :=
  [``Program.goals_by_branch, ``Program.goals_of_one, ``Closure.Steps.kept, ``Program.goals_by_node, ``Program.NodeShown, ``Program.Given, ``Stages.NodeSteps, ``Stages.Before, ``Closure.Steps.stored,
    ``restrictTo_eq, ``KeyCols, ``KeyCols.one, ``KeyCols.many, ``Merge.unique_key, ``Merge.unique_key_stored, ``Merge.unique_key_arrays, ``Merge.unique_key_columns, ``Merge.unique_key_columns_stored, ``Merge.unique_key_columns_arrays, ``Merge.Patched, ``Merge.Patched.mem, ``Merge.Patched.keyed, ``Merge.append_arrays, ``Merge.Upserted, ``Merge.upsert, ``Merge.upsert_key, ``Merge.by_key, ``Merge.append_step, ``Merge.append_stored, ``Merge.replace, ``Merge.replace_listed, ``Merge.deletes, ``Merge.steps, ``Merge.unique_key_fixed, ``Merge.unique_key_fixed_stored, ``Merge.Upserted.keyed_split, ``Merge.steps_fixed, ``Merge.steps_stored, ``Merge.Rules.storing, ``Merge.steps_fixed_stored,
    ``Merge.unique_key_checked, ``Merge.unique_key_checked_arrays, ``Merge.steps_checked, ``Merge.steps_checked_stored, ``Merge.steps_fixed_checked, ``Merge.steps_fixed_checked_stored, ``Merge.Rules.Writes, ``exprsSafe_fixed,
    ``Merge.Rules.upsert_rows, ``Merge.Rules.one_of_key,
    ``Merge.Rules.insertOnly_rows, ``Merge.Rules.updateOnly_rows, ``Merge.Rules.result_keyed, ``Merge.Shape.result_length, ``Merge.overwrite_keyed,
    ``keyed_append, ``Merge.each, ``Rel.newer_rows,
    -- statements under a condition of a script, variables, a dbt microbatch, and partitions that are replaced
    ``Closure.Steps.gated, ``Closure.StoredSteps.gated, ``Closure.Steps.opened, ``Closure.StoredSteps.opened, ``Closure.ungated, ``Closure.gatedBy, ``Closure.Steps.skipped, ``Closure.Steps.created, ``Closure.Steps.constant, ``Rel.exists_rows, ``Rel.single_rows, ``Rel.assigned_risks, ``Rel.assigned_rows, ``Rel.drawn_row, ``Rel.coin_row, ``Closure.Steps.coin, ``Rel.variable_risks, ``Rel.variable_rows, ``Rel.variable_reach, ``Rel.variable_select, ``Rel.count_rows, ``Expr.div_errs,
    ``Closure.StoredSteps.plain, ``Batch.window_steps, ``Batch.source_rows, ``Batch.select_risks, ``Batch.inWindow_some, ``Partitions.declared_step,
    ``Partitions.replace_steps, ``Partitions.trunc_eval, ``Partitions.startOf_plain, ``Partitions.hit_of_mem,
    ``Batch.select_rows, ``Partitions.replaced_keyed, ``Value.HeldAs, ``Rel.setTo_risks, ``Rel.setTo_rows, ``Rel.setToField_risks, ``Rel.setToField_rows, ``Rel.arrayAgg_ignoreNulls, ``Rel.arrayAgg_rows, ``Rel.reads_variable,
    -- the variables and the loops of a script
    ``Rel.holds_risks, ``Rel.asked_risks, ``Rel.asked_rows, ``Rel.next_risks, ``Rel.next_rows, ``Rel.nextRow_risks, ``Rel.nextRow_rows, ``Rel.value_risks, ``Rel.value_rows, ``Rel.ownRow_risks, ``Rel.ownRow_rows,
    -- a dbt snapshot
    ``Snapshot.changed_eval, ``Snapshot.isNew_iff, ``Snapshot.isNew_absent, ``Snapshot.isChanged_iff, ``Snapshot.insertIf_absent, ``Snapshot.insertIf_iff, ``Snapshot.endIf_iff, ``Snapshot.noEnd_eval, ``Snapshot.noEndOf_eval, ``Snapshot.idOf_eval, ``Snapshot.recordId_inj, ``Snapshot.new_apart,
    ``Snapshot.staged, ``Snapshot.merge_steps, ``Snapshot.one_open, ``Merge.part_sublist, ``eq_alike]

open Flowtract.GoogleSql.Core in
/-- The lemmas about the check of a declared key, shown where the pipeline declares one. -/
def keyLemmas : List Name :=
  [``KeyHolds, ``Closure.Steps.primaryKey, ``KeyedAt.holds, ``KeyHolds.of_key, ``KeyHolds.key, ``RefHolds, ``Closure.Steps.foreignKey, ``Closure.Steps.asked]

open Flowtract.GoogleSql.Core in
/-- The lemmas about the current date and time, shown where a statement uses them. -/
def clockLemmas : List Name :=
  [``Clock.InService.today, ``Clock.InService.near, ``Clock.InService.sub, ``Clock.InService.add, ``Clock.InService.subDays, ``Clock.InService.addDays, ``Clock.InService.dateAt, ``MomentsFit.before]

open Flowtract.GoogleSql.Core in
/-- The lemmas about dates taken from the data, shown to everyone. -/
def dateLemmas : List Name := [``dateSub_days, ``dateAdd_days, ``dateOf_timestamp, ``Rel.daysBack_safe, ``Rel.daysBack_above_safe, ``Rel.daysBack_mem]

/-- Said of statements that use the current date or time only. -/
def Item.isClock (x : Item) : Bool := clockLemmas.any (·.toString == x.name)

/-- Said of a declared key only. -/
def Item.isKey (x : Item) : Bool := keyLemmas.any (·.toString == x.name)

/-- Of the lemmas about a declared key, those a MERGE on a key of several columns needs too. -/
def Item.isMergeKey (x : Item) : Bool := [".KeyHolds", ".KeyHolds.of_key"].any (x.name.endsWith ·)

/-- Said of every pipeline with cases, also of one in which no table keeps its content. -/
def Item.isCase (x : Item) : Bool := ["Flowtract.Verify.Program.goals_of_one", "Flowtract.Verify.Closure.Steps.kept"].contains x.name

/-- Said of the variables, conditions and loops of a script only. -/
def Item.isScript (x : Item) : Bool :=
  ["Variable", "Loop", "Asserts", "Branched"].any (x.modul == "Flowtract.GoogleSql.Core.Merge." ++ ·) || x.name.endsWith "Steps.gated" ||
    ["withVar", "alone", "fieldOf", "assigned", "assigned_risks", "assigned_rows", "single_rows"].any (x.name == "Flowtract.GoogleSql.Core.Rel." ++ ·)

/-- Said of tables that keep their content only. -/
def Item.isState (x : Item) : Bool :=
  !x.isCase && !x.isScript && !x.isKey &&
    !["Closure.StoredSteps.checked", "Rel.limit_rows", "Rel.agg_nodup", "nodup_range", "Rel.agg_source"].any (x.name == "Flowtract.GoogleSql.Core." ++ ·) &&
    (x.modul.startsWith "Flowtract.GoogleSql.Core.Merge." && x.modul != "Flowtract.GoogleSql.Core.Merge.Rows" ||
      (x.modul == "Flowtract.Verify.Branches" && !["Flowtract.Verify.satShown_empty", "Flowtract.Verify.satShown_computed"].contains x.name) ||
      stateLemmas.any (·.toString == x.name))

/-- The module of the supporting lemmas. -/
def lemmasModule : Name := `Flowtract.GoogleSql.Core.Lemmas

/-- What a declaration refers to, for the selection: its type; for a definition also its
body; for an inductive type its constructors and the types defined with it. A theorem is
not followed into its proof. -/
def refsOf (ci : ConstantInfo) : List Name :=
  ci.type.getUsedConstants.toList ++
    match ci with
    | .defnInfo v => v.value.getUsedConstants.toList
    | .opaqueInfo v => v.value.getUsedConstants.toList
    | .inductInfo v => v.all ++ v.ctors
    | .ctorInfo v => [v.induct]
    | _ => []

/-- The declarations of the formal package (`own`) the roots reach. -/
partial def reach (env : Environment) (own : Name → Bool) (work : List Name) (seen : NameSet)
    (acc : Array Name) : Array Name :=
  match work with
  | [] => acc
  | n :: rest =>
    if seen.contains n || !own n then reach env own rest seen acc
    else
      match env.find? n with
      | none => reach env own rest (seen.insert n) acc
      | some ci => reach env own (refsOf ci ++ rest) (seen.insert n) (acc.push n)

open Flowtract in
/-- The roots of the definitions an author of a requirement system writes with: the
requirement system, the statement of a requirement and of an assumption, the columns of the
final table, the declared schema of an input table, the evidence, and a contract with the usual clauses. -/
def authorRoots : List Name :=
  [``Spec.System, ``ReqDef, ``AssumptionDef, ``Verify.stateSatisfies, ``Verify.everyRead, ``Verify.fixedRows,
    ``Verify.rowsOnlyAdded, ``Verify.unchanged, ``Verify.recordsBefore, ``OutputColumn, ``Schema.Table, ``Spec.Evidence, ``GoogleSql.Core.Contract,
    ``GoogleSql.Core.Clause.eachRow, ``GoogleSql.Core.Clause.notNull, ``GoogleSql.Core.Clause.floatBetween,
    ``GoogleSql.Core.Clause.intBetween, ``GoogleSql.Core.Clause.never, ``GoogleSql.Core.Clause.anyNull,
    ``GoogleSql.Core.Clause.noNullElement]

open Lean Elab Term Meta in
/-- The items reached from `roots` (and, with `withLemmas`, the lemmas; see the head of this
file), read from the environment and the source files this file is compiled with. -/
def collect (roots : List Name) (withLemmas : Bool) : TermElabM (List Item) := do
  let env ← getEnv
  let moduleIdx (n : Name) : Option Nat := (env.getModuleIdxFor? n).map (·.toNat)
  let moduleName (n : Name) : Option Name := (moduleIdx n).map fun i => env.header.moduleNames[i]!
  let own (n : Name) : Bool :=
    match moduleName n with
    | some m => m.getRoot == `Flowtract
    | none => false
  -- a declaration that has a text of its own
  let written (n : Name) : MetaM (Option (Nat × Nat × Nat)) := do
    let some ci := env.find? n | return none
    if n.isInternal || n.hasMacroScopes then return none
    if (ci matches .ctorInfo _) || (ci matches .recInfo _) then return none
    if (env.getProjectionFnInfo? n).isSome || isAuxRecursor env n || isNoConfusion env n then return none
    let some m := moduleIdx n | return none
    let some r ← findDeclarationRanges? n | return none
    return some (m, r.range.pos.line, r.range.endPos.line)
  -- the lemmas
  let some lemmasIdx := env.header.moduleNames.idxOf? lemmasModule
    | throwError "library: the module {lemmasModule} is not imported"
  let mut lemmas : Array (Name × Nat) := #[]
  for n in env.header.moduleData[lemmasIdx]!.constNames do
    if let some (_, a, _) ← written n then lemmas := lemmas.push (n, a)
  let lemmaNames := if withLemmas then (lemmas.qsort fun x y => x.2 < y.2).toList.map (·.1) ++ goalLemmas ++ stateLemmas ++ keyLemmas ++ clockLemmas ++ dateLemmas else []
  for n in goalLemmas ++ stateLemmas ++ keyLemmas ++ clockLemmas ++ dateLemmas do
    unless env.contains n do throwError "library: no declaration {n}"
  for n in roots do
    unless env.contains n do throwError "library: no declaration {n}"
  -- the definitions: what the goals and the statements of the lemmas reach
  let lemmaRoots := lemmaNames.flatMap fun n =>
    match env.find? n with
    | some ci => if ci matches .thmInfo _ then ci.type.getUsedConstants.toList else [n]
    | none => []
  let reached := reach env own (roots ++ lemmaRoots) {} #[]
  let mut defs : Array (Name × Nat × Nat × Nat) := #[]
  for n in reached do
    if lemmaNames.contains n then continue
    if let some (m, a, b) ← written n then defs := defs.push (n, m, a, b)
  let sorted := defs.qsort fun x y => x.2.1 < y.2.1 || (x.2.1 == y.2.1 && (x.2.2.1 < y.2.2.1 ||
    (x.2.2.1 == y.2.2.1 && x.2.2.2 > y.2.2.2)))
  -- a declaration whose text lies inside the text of the one before it is part of that one
  let mut kept : Array (Name × Nat × Nat × Nat) := #[]
  for d in sorted do
    match kept.back? with
    | some k => if k.2.1 == d.2.1 && d.2.2.1 >= k.2.2.1 && d.2.2.2 <= k.2.2.2 then continue
    | none => pure ()
    kept := kept.push d
  -- the texts
  let all := kept.toList.map (fun d => (d.1, "definition")) ++ lemmaNames.map (fun n => (n, "lemma"))
  let x ← Verifier.Digest.extraction env own {} (all.map (·.1))
  let mut files : Std.HashMap Name (Array String) := {}
  let mut items : Array Item := #[]
  for (n, group) in all do
    let some ci := env.find? n | throwError "library: no declaration {n}"
    let some m := moduleName n | throwError "library: {n} has no module"
    let some d := x.decls.find? (·.entry.name == n.toString)
      | throwError "library: {n} could not be read"
    let isThm := ci matches .thmInfo _
    let text ← if isThm then do
        let doc := match ← findDocString? env n with
          | some s => "/-- " ++ s.trimAscii.copy ++ " -/\n"
          | none => ""
        -- printed as under `open Flowtract Flowtract.Verify Flowtract.GoogleSql.Core`
        let sig ← withTheReader Core.Context (fun c => { c with
            openDecls := [.simple `Flowtract [], .simple `Flowtract.Verify [], .simple `Flowtract.GoogleSql.Core []] })
          (PrettyPrinter.ppSignature n)
        pure (doc ++ "theorem " ++ (sig.fmt.pretty 100))
      else do
        let lines ← match files[m]? with
          | some ls => pure ls
          | none =>
            let text ← IO.FS.readFile (modToFilePath "." m "lean")
            let ls := ((text.replace "\r\n" "\n").splitOn "\n").toArray
            files := files.insert m ls
            pure ls
        let some (_, a, b) ← written n | throwError "library: no position of {n}"
        if a = 0 || b < a || b > lines.size then throwError "library: position of {n} is outside its file"
        pure ("\n".intercalate (lines.extract (a - 1) b).toList)
    items := items.push
      { name := n.toString, kind := if isThm then "theorem" else "definition", group, digest := d.digest, modul := m.toString
        text }
  return items.toList

open Lean Meta in
/-- The items as a term: definitions of 50 items each, because the compiler does not take one long list. -/
def inPieces (name : Name) (xs : List Item) : MetaM Expr := do
  let type := toTypeExpr (List Item)
  let pieces ← (List.range (xs.length / 50 + 1)).mapM fun i => do
    let n := name.num i
    addAndCompile (.defnDecl { name := n, levelParams := [], type, value := toExpr ((xs.drop (50 * i)).take 50), hints := .abbrev, safety := .safe })
    return mkConst n
  mkAppM ``List.flatten #[← mkListLit type pieces]

open Lean Elab Term Meta in
elab "library_items%" : term => do inPieces `Verifier.Library.itemsPart (← collect goalRoots true)

open Lean Elab Term Meta in
elab "author_items%" : term => do inPieces `Verifier.Library.authorItemsPart (← collect authorRoots false)

set_option maxRecDepth 16000 in
/-- **The declarations of the formal package a work package shows.** -/
def items : List Item := library_items%

/-- **The declarations of the formal package the work package of a requirement shows**
(`instruct --task formalize` and `amend`): what the roots of an author reach (`authorRoots`),
written as in the source; no lemma. -/
def authorItems : List Item := author_items%

/-- The names of the items, for the check that a declaration is shown. -/
def shown : List String := items.map (·.name)

end Verifier.Library

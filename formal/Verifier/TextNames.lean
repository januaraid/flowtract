import Flowtract.Verify.EndToEnd
import Flowtract.Setup
import Verifier.Instructions
import Verifier.Authoring

/-!
# Verifier.TextNames — the names in the texts of a work package exist

The instruction texts name declarations and modules of the formal package. A renamed or removed declaration would leave a name
no reader finds, so the build stops here instead. Looked at is every text between two backquotes in the text literals of the two
instruction texts, of the rules for external AI and of the steps `flowtract upgrade` prints:

* `Name.with.dots` that begins with a capital letter has to be a declaration, a module or a namespace, seen from the namespaces the
  texts open;
* a single word with `_` or with a capital letter inside has to be the last part of the name of some declaration.

Names the texts use of other things are listed in `others`. A plain word (`used`, `proof`) is not looked at, nor is Lean code outside
backquotes. Nothing here is part of a judgement.
-/

open Lean

namespace Verifier.TextNames

/-- Words of the texts that name no declaration: the hypothesis `hE` of the frame, tactics, attributes and commands, placeholders of the skeletons, and names of SQL and
of the command line and of the JSON package, and what earlier releases called something. -/
def others : List String :=
  ["_", "myRun", "mySat", "hE", "Flowtract.Analyzer", "Flowtract.Resolved", "Flowtract.Sql", "Sql.Row", "_PARTITIONTIME", "_TABLE_SUFFIX",
    "tableNames", "unreadTables", "directiveTexts", "flowtract_nulls_match", "implemented_by", "insert_overwrite", "isPaid", "native_decide", "norm_num", "reading_keep", "reading_names",
    "reading_noun", "reading_phrase", "require_partition_filter", "run_cmd", "same_run", "top_k", "unique_key", "merge_update_columns", "incremental_predicates", "merge_exclude_columns", "updated_at", "hard_deletes", "dbt_valid_to_current", "DATE_SUB", "use_brute_force",
    "flatten_json_output", "ground_with_google_search", "contractTemplates"]

/-- The namespaces a name is looked up in. -/
def opened : List Name :=
  [.anonymous, `Flowtract, `Flowtract.Verify, `Flowtract.GoogleSql.Core, `Flowtract.GoogleSql]

/-- The texts between single backquotes in a literal. -/
def quoted (s : String) : List String :=
  ((s.replace "``" "`").splitOn "`").drop 1 |>.dropLast

def isWord (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' || c == '.' || c == '\''

partial def literals (e : Expr) (acc : Array String) : Array String :=
  match e with
  | .lit (.strVal s) => acc.push s
  | .app f a => literals a (literals f acc)
  | .lam _ t b _ | .forallE _ t b _ => literals b (literals t acc)
  | .letE _ t v b _ => literals b (literals v (literals t acc))
  | .mdata _ b | .proj _ _ b => literals b acc
  | _ => acc

/-- A declaration, a namespace or the beginning of the name of a module. -/
def known (env : Environment) (s : String) : Bool :=
  opened.any fun o => env.contains (o ++ s.toName) || env.isNamespace (o ++ s.toName) ||
    env.header.moduleNames.any fun m => (o ++ s.toName).isPrefixOf m

/-- `ML.PREDICT`: the first part has no small letter. -/
def sqlName (s : String) : Bool := ((s.splitOn ".").headD "").all fun c => !c.isLower

/-- The names of the texts that lead nowhere. -/
def missing (env : Environment) (modules : List Name) : List String := Id.run do
  let mut last : Std.HashSet String := {}
  for (n, _) in env.constants.map₁.toList do
    if let .str _ s := n then last := last.insert s
  let mut out : List String := []
  for m in modules do
    let some i := env.getModuleIdx? m | return [s!"module {m}"]
    for c in env.header.moduleData[i.toNat]!.constants do
      let some v := c.value? | continue
      for l in literals v #[] do
        for w in quoted l do
          if !isWord w || others.contains w || out.contains w || w.endsWith ".lean" || w.startsWith "MyProject." then continue
          let bad := if w.contains '.' then (w.front.isUpper && !sqlName w && !known env w)
            else (w.contains '_' || (w.front.isLower && w.any Char.isUpper)) && !last.contains w
          if bad then out := w :: out
  return out.reverse

run_cmd
  let bad := missing (← getEnv) [`Verifier.Instructions, `Verifier.Authoring, `Flowtract.Assist, `Flowtract.Setup]
  unless bad.isEmpty do throwError "named in the texts of the work package, but not found: {bad}"

end Verifier.TextNames

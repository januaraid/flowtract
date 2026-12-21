import Lean.Data.Json
import ExampleJudgement.Carried

/-!
# example-judgement — prints the verdict tables of the study as one JSON document

Research prototype of E5-A. Everything printed is computed here from the Lean definitions
(`ExampleJudgement.judge`, `Flowtract.Verify.Model.run`) or is a verdict that carries a
proof (`ExampleJudgement.Shop.carried`); nothing is written by hand. The document has no
time, no path and no machine-specific value: two runs print the same bytes.
-/

open Lean Flowtract Flowtract.GoogleSql Flowtract.Verify ExampleJudgement ExampleJudgement.Shop

/-- INT64 as a decimal string, BOOL as a JSON boolean, NULL as `null`. -/
def valueJson : Value → Json
  | none => Json.null
  | some (.int n) => Json.str (toString n)
  | some (.bool x) => Json.bool x

def rowJson (r : Row) : Json := Json.arr (r.map valueJson).toArray
def tableJson (t : Table) : Json := Json.arr (t.map rowJson).toArray

def verdictId : ExampleJudgement.Verdict → String
  | .required => "required"
  | .forbidden => "forbidden"
  | .optional => "optional"
  | .unsatisfiable => "unsatisfiable"
  | .outOfPremises => "outOfPremises"
  | .undetermined => "undetermined"

def claimJson (c : NamedClaim) : Json :=
  let base := [("id", Json.str c.id), ("title", Json.str c.title)]
  Json.mkObj <| base ++
    match c.claim with
    | .contains row => [("kind", "contains"), ("row", rowJson row)]
    | .count row k => [("kind", "count"), ("row", rowJson row), ("times", Json.num k)]
    | .exactly rows => [("kind", "exactly"), ("rows", tableJson rows)]
    | .empty => [("kind", "empty")]

/-- Requirement, title and condition text of a proposition, as the fixture wrote them. -/
def propositionText (id : String) : Option (String × String × String) :=
  -- U-01 is a statement of this study; its text is the condition R-03#2 of the fixture,
  -- which has no proposition there.
  if id == "U-01.unique-order-ids" then
    some ("(study)", "同じ注文番号の行は 2 つ以上現れない。（調査のための命題）", "同じ注文番号の行は 2 つ以上現れない。")
  else
  (Shop.systems ++ Shop.CounterexampleTest.systems).findSome? fun s =>
    s.requirements.findSome? fun r =>
      r.conditions.findSome? fun c =>
        if c.propositions.any (·.id == id) then some (r.id, r.title, c.text) else none

def stmtJson (j : JStmt) : Json :=
  let t := propositionText j.id
  Json.mkObj
    [ ("id", j.id),
      ("requirement", (t.map (Json.str ·.1)).getD Json.null),
      ("requirementTitle", (t.map (Json.str ·.2.1)).getD Json.null),
      ("conditionText", (t.map (Json.str ·.2.2)).getD Json.null),
      ("hasBagBound", Json.bool j.bound.isSome) ]

def sysJson (s : Sys) : Json :=
  Json.mkObj
    [ ("id", s.id), ("title", s.title), ("about", s.about),
      ("statements", Json.arr (s.kit.stmts.map stmtJson).toArray),
      ("assumptions", Json.arr (s.kit.asms.map (Json.str ·.id)).toArray),
      ("method", if (boundOf s.kit.stmts).isSome then "enumeration" else "witnessSearch") ]

def outcomeJson : Option (Outcome Table) → Json
  | none => Json.mkObj [("computed", Json.bool false)]
  | some (.success t) => Json.mkObj [("computed", Json.bool true), ("outcome", "success"), ("rows", tableJson t)]
  | some .failure => Json.mkObj [("computed", Json.bool true), ("outcome", "failure")]
  | some .divergence => Json.mkObj [("computed", Json.bool true), ("outcome", "divergence")]

def exampleJson (ex : Example) : Json :=
  Json.mkObj
    [ ("id", ex.id), ("title", ex.title), ("note", ex.note),
      ("inputs", Json.arr (ex.inputs.map fun (n, t) =>
        Json.mkObj [("table", n), ("rows", tableJson t)]).toArray),
      ("claims", Json.arr (ex.claims.map claimJson).toArray),
      ("offeredWitnesses", Json.arr (ex.offered.map tableJson).toArray),
      ("implementation", outcomeJson ex.implementation) ]

/-- The tables of a list, one per bag (permutations of an earlier one are left out). -/
def dedupBags : List Table → List Table
  | [] => []
  | t :: ts => t :: (dedupBags ts).filter fun u => !(decide (u.Perm t))

def optBool : Option Bool → Json
  | none => Json.null
  | some x => Json.bool x

def judgementJson (si : Nat) (s : Sys) (ei : Nat) (ex : Example) : Json :=
  let db := ex.db
  let prem := premB s.kit.decl s.kit.asms db
  let allowed := allowedB s.kit.stmts db
  let bound := boundOf s.kit.stmts
  let cands : Option (List Table) := bound.map fun ⟨U, _⟩ => dedupBags ((subs (U db)).filter allowed)
  let pool (c : Claim) : List Table :=
    match cands with
    | some cs => cs
    | none => ex.offered ++ subs c.rows
  let impl : Option Table :=
    match ex.implementation with
    | some (.success t) => some t
    | _ => none
  let claims := ex.claims.zipIdx.map fun (nc, ci) =>
    let (v, m) := judge s.kit db ex.offered nc.claim
    -- A proof is attached by position: `si`, `ei` and `ci` are the positions of `s`, `ex`
    -- and `nc` in the lists the proof's proposition names (`Carried`). The comparison of
    -- the claim terms is a second look at run time, by decidable equality.
    let proved := (carriedAt si ei ci).filter fun k => decide (k.claim = nc.claim)
    -- A verdict with a proof is shown where the computation claims nothing. Where both
    -- exist they are equal (`Verdict.holds_unique`); a difference is printed, never hidden.
    let (final, ground, thm) : ExampleJudgement.Verdict × String × Json :=
      match proved with
      | some k =>
        if v == .undetermined then (k.verdict, "proof", Json.str k.theoremName)
        else if v == k.verdict then (v, "computedAndProof", Json.str k.theoremName)
        else (.undetermined, "CONFLICT", Json.str k.theoremName)
      | none => (v, (match m with | .enumeration => "enumeration" | .witnessSearch => "witnessSearch"), Json.null)
    let c := nc.claim
    let wWith := if final == .optional then (pool c).find? fun t => allowed t && decide (c.holds t) else none
    let wWithout := if final == .optional then (pool c).find? fun t => allowed t && !decide (c.holds t) else none
    let implHas := impl.map fun t => decide (c.holds t)
    let deviates : Option Bool := implHas.map fun h =>
      (final == .required && !h) || (final == .forbidden && h)
    let extra : List (String × Json) :=
      match c with
      | .exactly rows =>
        [("candidateSatisfiesSpecification", if prem then Json.bool (allowed rows) else Json.null),
         ("candidateViolates", Json.arr ((violated s.kit.stmts db rows).map Json.str).toArray)]
      | _ => []
    Json.mkObj <|
      [ ("claim", Json.str nc.id), ("verdict", verdictId final), ("ground", ground),
        ("theorem", thm),
        ("witnessWith", (wWith.map tableJson).getD Json.null),
        ("witnessWithout", (wWithout.map tableJson).getD Json.null),
        ("implementationHasIt", optBool implHas),
        ("implementationDeviates", optBool deviates) ] ++ extra
  Json.mkObj
    [ ("system", s.id), ("example", ex.id),
      ("premisesHold", Json.bool prem),
      ("failedPremises", Json.arr (
        ((s.kit.decl.filter fun t => !schemaB t db).map fun t => Json.str ("schema:" ++ t.table)) ++
        ((s.kit.asms.filter fun a => !a.check db).map fun a => Json.str ("assumption:" ++ a.id))).toArray),
      ("permittedOutputs",
        if prem then (cands.map fun cs => Json.arr (cs.map tableJson).toArray).getD Json.null
        else Json.null),
      ("implementationSatisfiesSpecification", if prem then optBool (impl.map allowed) else Json.null),
      ("implementationViolates",
        if prem then Json.arr (((impl.map (violated s.kit.stmts db)).getD []).map Json.str).toArray
        else Json.arr #[]),
      ("claims", Json.arr claims.toArray) ]

def document : Json :=
  let d := decl
  Json.mkObj
    [ ("schema", "flowtract-example-judgement-prototype/1"),
      ("prototype", Json.bool true),
      ("notice", "Research prototype of E5-A. Verdicts are about what the formal specification permits for the example input, not about the result of the SQL. Only the system \"full\" is the requirement system of the shop fixture; the other systems were made for the study. The implementation result is the formal model of the SQL of the fixture evaluated on the example and is shown apart."),
      ("valueEncoding", "A row is an array of values in column order. INT64: decimal string. BOOL: JSON boolean. NULL: null."),
      ("target", "flowtract-fixture.mart.valid_orders"),
      ("outputColumns", Json.arr #["order_id", "customer_id", "amount_cents"]),
      ("inputTables", Json.arr (d.map fun t =>
        Json.mkObj
          [ ("table", t.table),
            ("modelColumns", Json.arr (t.kept.filterMap fun k => (t.columns[k]?).map (Json.str ·.name)).toArray),
            ("columnsNotInValueModel", Json.arr ((List.range t.columns.length).filterMap fun k =>
              if t.kept.contains k then none else (t.columns[k]?).map (Json.str ·.name)).toArray) ]).toArray),
      ("verdicts", Json.arr #["required", "forbidden", "optional", "unsatisfiable", "outOfPremises", "undetermined"]),
      ("systems", Json.arr (systems.map sysJson).toArray),
      ("examples", Json.arr (examples.map exampleJson).toArray),
      ("judgements", Json.arr (systems.zipIdx.flatMap fun (s, si) => examples.zipIdx.map fun (ex, ei) => judgementJson si s ei ex).toArray) ]

def main : IO Unit := IO.println document.pretty

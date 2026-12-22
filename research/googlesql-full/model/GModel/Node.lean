import GModel.Laws

/-!
# Nodes over the state of the warehouse

A node of a pipeline turns the state (its inputs and its own previous content) into its new
content. Only what an incremental MERGE needs is here; it shows that the node level of the
present model (`Pipeline.nodeSem`) carries over unchanged: it uses a query through `Rel.Sem`
only.
-/

namespace GModel

/-- SQL equality of the key columns: NULL matches nothing. -/
def keyMatch (n : Nat) (t s : Row) : Bool :=
  (t.take n).zip (s.take n) |>.all fun (a, b) => decide (a ≠ .null ∧ a = b)

/-- A target row that matches several source rows is an error of MERGE. -/
def mergeConflict (n : Nat) (target source : Table) : Bool :=
  target.any fun t => decide (1 < (source.filter (keyMatch n t)).length)

/-- WHEN MATCHED THEN UPDATE every column, WHEN NOT MATCHED THEN INSERT; the first `n`
columns are the key. -/
def mergeRows (n : Nat) (target source : Table) : Table :=
  target.map (fun t => (source.find? (keyMatch n t)).getD t) ++
    source.filter fun s => !target.any fun t => keyMatch n t s

inductive Node where
  /-- CREATE OR REPLACE TABLE ... AS -/
  | replace (q : Rel)
  /-- First creation by the query; later runs MERGE it into the table. -/
  | merge (keys : Nat) (q : Rel)

/-- The content after a run, from the state before it (`prev`: absent or a table). -/
def Node.Sem (w : World) (db : Database) (prev : Option Table) : Node → Outcome → Prop
  | .replace q, o => q.Sem w db o
  | .merge n q, o =>
    match prev with
    | none => q.Sem w db o
    | some old =>
      (∃ src, q.Sem w db (.success src) ∧
        ((mergeConflict n old src = true ∧ o = .failure) ∨
         (mergeConflict n old src = false ∧ ∃ t, o = .success t ∧ (mergeRows n old src).Perm t))) ∨
      (q.Sem w db .failure ∧ o = .failure)

/-- The state after a node named `name` has the content `t`. -/
def Database.set (db : Database) (name : String) (t : Table) : Database :=
  fun n => if n = name then some t else db n

/-- The world of another run: another day, the same functions. -/
def World.on (w : World) (day : Int) : World := { w with today := day }

/-- Runs of a list of named nodes that all succeed, from a state to a state. Every node has
a day of its own. -/
inductive Runs (w : World) : List (String × Node) → Database → Database → Prop
  | nil (db) : Runs w [] db db
  | cons {name node rest db db' t} (day : Int) : node.Sem (w.on day) db (db name) (.success t) →
      Runs w rest (db.set name t) db' → Runs w ((name, node) :: rest) db db'

end GModel

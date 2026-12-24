import Lean.Data.Name

/-!
# Principles.Checks.Model — which checks a change needs, and when a stage is over

The rules by which this repository chooses and accepts its checks. `Principles.Checks.Table` holds
the parts of the repository and the checks; `scripts/checks.py` observes files, runs commands and
writes records; what follows from these is decided here and proved in `Principles.Checks.Proofs`.

* A part is a set of paths. `uses` are the other parts whose content flows into it (built, read or
  linked), all of them: `Table.closed` is proved for the table.
* A changed path that belongs to no part selects every check: where the effect is not known, the
  range is widened.
* A record of a run counts for one subject only: the identity of the content the check depends on,
  the check's own program and settings included. A run that failed, did not reach its end or looked
  at fewer items than the check has to look at counts for nothing.

Not claimed: that a part names everything its content depends on, or that a check finds what it is
for. Both are judged by people and AI (docs/check-inventory.md). This is about the development of
Flowtract; the verification by the product (`verify`) reuses no result.
-/

namespace Principles.Checks

/-- A set of paths. A pattern ending in `/` is a directory; a pattern `a*b` is a beginning and an end. -/
structure Part where
  id : String
  paths : List String := []
  /-- Lean modules: with everything they import they belong to the part. `scripts/checks.py` finds
  the files by the `import` lines and adds them to `paths` (`Table.extend`). -/
  roots : List String := []
  /-- every other part whose content reaches this one -/
  uses : List String := []
  /-- the reason why no check reads this part -/
  unread : String := ""
  deriving Repr, DecidableEq

/-- When a check is asked for. -/
inductive Stage where
  /-- the worker, for the own change -/
  | work
  /-- the changes of all workers together, before the branch is published -/
  | push
  /-- on GitHub after the push: what the local computer cannot check -/
  | pushed
  /-- the end of a phase -/
  | phase
  /-- before binaries or packages are published -/
  | release
  deriving Repr, DecidableEq

/-- Where the answer can differ. -/
inductive Systems where
  /-- pure logic: the answer does not depend on the operating system -/
  | one
  /-- files, processes, builds, browsers of a system: on each of the supported systems -/
  | each
  /-- one named system only, with the reason in the table -/
  | only (system : String)
  deriving Repr, DecidableEq

/-- The supported operating systems. -/
def supported : List String := ["Windows x86_64", "Linux x86_64", "macOS arm64"]

structure Check where
  id : String
  /-- what it confirms that no proof does -/
  confirms : String
  /-- the parts it reads directly, its own program among them -/
  reads : List String
  stages : List Stage
  systems : Systems := .one
  /-- the fewest items a complete run looks at -/
  least : Nat
  /-- commands, joined by `&&`; empty for a check only a workflow can run, which `runBy` names -/
  command : String
  runBy : String := ""
  /-- the check whose complete run contains this one: a run of that check is one of this too -/
  within : String := ""
  /-- how its output states the number of items, and that the end was reached (regular expressions) -/
  counted : String
  ended : String
  deriving Repr, DecidableEq

structure Table where
  parts : List Part
  checks : List Check

/-- The table with the paths found for the modules of its parts. -/
def Table.extend (t : Table) (found : List (String × List String)) : Table :=
  { t with parts := t.parts.map fun p =>
      { p with paths := p.paths ++ (found.filter (·.1 == p.id)).flatMap (·.2) } }

def Table.uses (t : Table) (p : String) : List String :=
  (t.parts.filter (·.id == p)).flatMap (·.uses)

/-- 意味: 検査の結果に影響する部分の全体。 -/
def Table.subject (t : Table) (c : Check) : List String :=
  c.reads ++ c.reads.flatMap t.uses

/-- What a part uses is listed completely: the parts used by used parts too. -/
def Table.closed (t : Table) : Bool :=
  t.parts.all fun p => p.uses.all fun u =>
    t.parts.any (·.id == u) && (t.uses u).all fun w => p.uses.contains w || w == p.id

private def star (pattern path : List Char) : Bool :=
  match pattern.span (· != '*') with
  | (a, []) => a == path
  | (a, _ :: b) => a.isPrefixOf path && b.isSuffixOf (path.drop a.length)

/-- Whether a path is named by a pattern. -/
def names (pattern path : String) : Bool :=
  if pattern.endsWith "/" then pattern.toList.isPrefixOf path.toList else star pattern.toList path.toList

def Table.partsOf (t : Table) (path : String) : List String :=
  (t.parts.filter fun p => p.paths.any (names · path)).map (·.id)

/-- 意味: 変わったパスのために、検査をやり直す必要があるか。 -/
def Table.affected (t : Table) (changed : List String) (c : Check) : Bool :=
  changed.any fun path => (t.partsOf path).isEmpty || (t.partsOf path).any (t.subject c).contains

/-- The stages that ask for every check. After the push nothing differs from the published branch any more, so a
selection by the change would ask for nothing; a check whose content did not change still has its record. -/
def Stage.asksAll : Stage → Bool
  | .work | .push => false
  | .pushed | .phase | .release => true

/-- 意味: ある段階で求める検査。push の後と、工程の完了と、公開の前では、変わったかどうかによらず、すべてを求める。 -/
def Table.required (t : Table) (s : Stage) (changed : List String) : List Check :=
  t.checks.filter fun c => c.stages.contains s && (s.asksAll || t.affected changed c)

/-- One run of one check. -/
structure Record where
  check : String
  system : String
  /-- identity of the content the check depends on -/
  subject : String
  exit : Nat
  items : Nat
  /-- the run reached its end and says so -/
  complete : Bool
  deriving Repr, DecidableEq

/-- 意味: 記録が、いまの対象についての、合格した最後まで終わった実行を述べているか。 -/
def Record.passes (r : Record) (c : Check) (system subject : String) : Bool :=
  r.check == c.id && r.system == system && r.subject == subject && !subject.isEmpty
    && r.exit == 0 && r.complete && decide (0 < r.items) && decide (c.least ≤ r.items)

/-- One thing a stage needs: a check on a system. With `one`, any supported system will do. -/
structure Need where
  check : Check
  systems : List String
  deriving Repr, DecidableEq

/-- 意味: 段階ごとに、どの OS での合格が要るか。環境に依存する検査は、push の後と、工程の完了と、公開の前に、
対応する OS のすべてで求める。それより前の段階では、どれか 1 つでよい。 -/
def Check.needs (s : Stage) (c : Check) : List Need :=
  match c.systems with
  | .one => [⟨c, supported⟩]
  | .each => if s == .work || s == .push then [⟨c, supported⟩] else supported.map fun x => ⟨c, [x]⟩
  | .only x => [⟨c, [x]⟩]

/-- `subject c` is the identity of the present content for the check. A run after the last one that
passed takes its place: a failure is not hidden by an older success (records are in order of time), nor by a
success on another system. -/
def Need.last (n : Need) (subject : Check → String) (records : List Record) (s : String) : Option Record :=
  (records.filter fun r => r.check == n.check.id && r.system == s && r.subject == subject n.check).getLast?

def Need.met (n : Need) (subject : Check → String) (records : List Record) : Bool :=
  (n.systems.any fun s => (n.last subject records s).any (·.passes n.check s (subject n.check)))
    && n.systems.all fun s => (n.last subject records s).all (·.passes n.check s (subject n.check))

/-- 意味: その段階で、まだ合格の記録が無いもの。 -/
def Table.outstanding (t : Table) (s : Stage) (changed : List String) (subject : Check → String)
    (records : List Record) : List Need :=
  ((t.required s changed).flatMap (Check.needs s)).filter fun n => !n.met subject records

/-- 意味: 段階を終えてよいか。変わったものが無いときの選択は、何も確かめていないので、終わりとしない。 -/
def Table.over (t : Table) (s : Stage) (changed : List String) (subject : Check → String)
    (records : List Record) : Bool :=
  (s.asksAll || !changed.isEmpty) && (t.outstanding s changed subject records).isEmpty

/-- A check, or a part of one, that was taken away. -/
structure Removed where
  what : String
  /-- the theorems that guarantee what it looked at -/
  provedBy : List Lean.Name := []
  /-- the checks that still look at it -/
  checkedBy : List String := []
  reason : String
  deriving Repr

/-- 意味: 削除の記録が、代わりの保証か、残る検査を名指ししているか。理由はいつも要る。 -/
def Removed.accounted (r : Removed) (t : Table) : Bool :=
  !r.reason.isEmpty && (!r.provedBy.isEmpty || !r.checkedBy.isEmpty)
    && r.checkedBy.all fun c => t.checks.any (·.id == c)

end Principles.Checks

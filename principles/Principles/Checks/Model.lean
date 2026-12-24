import Lean.Data.Name

/-!
# Principles.Checks.Model — which checks a change needs, and when a stage is over

The rules by which this repository chooses and accepts its checks. `Principles.Checks.Table` holds
the parts of the repository and the checks; `scripts/checks.py` observes files, runs commands and
writes records; what follows from these is decided here and proved in `Principles.Checks.Proofs`.

* What Flowtract decides is guaranteed by proof. A check looks at what a proof cannot reach, against
  a stated contract (`Check.contract`), when that contract may have been broken: at the making and at
  a change of what the contract is about. No operation of version control asks for a check.
* A part is a set of paths. `Check.reads` are the parts whose change can break the contract. The
  definitions of the specification are not among them where theorems cover them, and neither is the
  script of the check: changing a script takes no guarantee from the product.
* A changed path that belongs to no part selects every check: where the effect is not known, the
  range is widened.
* A record of a run counts for one content of those parts only. A run that failed, did not reach its
  end or looked at nothing counts for nothing. The number of items is no measure of quality.

Not claimed: that a part names everything that can break a contract, or that a check finds what it is
for. Both are judged by people and AI (docs/check-inventory.md). This is about the development of
Flowtract; the verification by the product (`verify`) reuses no result.
-/

namespace Principles.Checks

/-- A set of paths. A pattern ending in `/` is a directory; a pattern `a*b` is a beginning and an end. -/
structure Part where
  id : String
  paths : List String
  /-- every other part whose content reaches this one -/
  uses : List String := []
  /-- the reason why no check reads this part -/
  unread : String := ""
  deriving Repr, DecidableEq

/-- When a check is asked for. A push has no stage: it asks for the scan for confidential information,
which is no check of the product and is not in this table. -/
inductive Stage where
  /-- while a change is made -/
  | work
  /-- the end of a phase: what the changes of the phase put in question -/
  | phase
  /-- before binaries or packages are published -/
  | release
  deriving Repr, DecidableEq

/-- What a check is, by what carries the guarantee. -/
inductive Kind where
  /-- the proofs themselves are checked (again) -/
  | proof
  /-- a layer of our own that connects to something outside of Lean, against its contract -/
  | contract
  /-- decisions of our own no theorem covers yet: to be proved, and the check removed then -/
  | unproved
  /-- the behaviour of something of others, studied when it is taken up or replaced -/
  | study
  /-- what is handed out -/
  | distribution
  deriving Repr, DecidableEq

/-- Where the answer can differ. -/
inductive Systems where
  /-- the contract names nothing of an operating system -/
  | one
  /-- files, processes, builds of a system: on each of the supported systems -/
  | each
  deriving Repr, DecidableEq

/-- The supported operating systems. -/
def supported : List String := ["Windows x86_64", "Linux x86_64", "macOS arm64"]

structure Check where
  id : String
  kind : Kind
  /-- what has to hold and no proof says -/
  contract : String
  /-- the parts whose change can break it -/
  reads : List String
  stages : List Stage
  systems : Systems := .one
  /-- commands, joined by `&&`; empty for a check only a workflow can run, which `runBy` names -/
  command : String
  runBy : String := ""
  /-- how its output states the number of items, and that the end was reached (regular expressions) -/
  counted : String
  ended : String
  deriving Repr, DecidableEq

structure Table where
  parts : List Part
  checks : List Check

def Table.uses (t : Table) (p : String) : List String :=
  (t.parts.filter (·.id == p)).flatMap (·.uses)

/-- 意味: 変わると、検査の確かめる契約が破れうる部分の全体。 -/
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

/-- 意味: 変わったパスのために、検査の確かめる契約が破れうるか。 -/
def Table.affected (t : Table) (changed : List String) (c : Check) : Bool :=
  changed.any fun path => (t.partsOf path).isEmpty || (t.partsOf path).any (t.subject c).contains

/-- 意味: ある段階で求める検査。公開の前だけは、変更の範囲によらない。公開するものは、いつも新しく作られるからである。 -/
def Table.required (t : Table) (s : Stage) (changed : List String) : List Check :=
  t.checks.filter fun c => c.stages.contains s && (s == .release || t.affected changed c)

/-- One run of one check. -/
structure Record where
  check : String
  system : String
  /-- identity of the content of the parts the check is about -/
  subject : String
  exit : Nat
  items : Nat
  /-- the run reached its end and says so -/
  complete : Bool
  deriving Repr, DecidableEq

/-- 意味: 記録が、いまの対象についての、合格した最後まで終わった実行を述べているか。 -/
def Record.passes (r : Record) (c : Check) (system subject : String) : Bool :=
  r.check == c.id && r.system == system && r.subject == subject && !subject.isEmpty
    && r.exit == 0 && r.complete && decide (0 < r.items)

/-- One thing a stage needs: a check on a system. With several systems, any of them will do. -/
structure Need where
  check : Check
  systems : List String
  deriving Repr, DecidableEq

/-- 意味: 段階ごとに、どの OS での合格が要るか。OS に依存する契約は、作業の途中ではどれか 1 つの OS で、
工程の完了と公開の前では、対応する OS のすべてで確かめる。 -/
def Check.needs (s : Stage) (c : Check) : List Need :=
  match c.systems with
  | .one => [⟨c, supported⟩]
  | .each => if s == .work then [⟨c, supported⟩] else supported.map fun x => ⟨c, [x]⟩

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

/-- 意味: 段階を終えてよいか。 -/
def Table.over (t : Table) (s : Stage) (changed : List String) (subject : Check → String)
    (records : List Record) : Bool :=
  (t.outstanding s changed subject records).isEmpty

/-- What became of a test of the time before 2026-12-24 (18th directive, chapter 6). -/
inductive Fate where
  /-- a proof guarantees it: gone -/
  | proved
  /-- it can be put so that a proof guarantees it: until then a check of kind `unproved` -/
  | toProve
  /-- the contract of a connecting layer: at its making and change only -/
  | contract
  /-- a study of something of others: when needed -/
  | study
  /-- what is handed out: at a release only -/
  | distribution
  /-- a candidate for a permanent test: the owner decides -/
  | permanent
  deriving Repr, DecidableEq

structure Assessed where
  what : String
  fate : Fate
  /-- the theorems that guarantee what it looked at -/
  provedBy : List Lean.Name := []
  /-- the checks that look at it from now on -/
  now : List String := []
  reason : String
  deriving Repr

/-- 意味: 再評価の記録が、区分に合う行き先を名指ししているか。廃止には定理が、移行には残る検査が要る。理由はいつも要る。 -/
def Assessed.accounted (r : Assessed) (t : Table) : Bool :=
  let kinds := (t.checks.filter (r.now.contains ·.id)).map (·.kind)
  !r.reason.isEmpty && r.now.all (fun c => t.checks.any (·.id == c)) &&
    match r.fate with
    | .proved => !r.provedBy.isEmpty
    | .toProve => kinds.contains .unproved
    | .contract => kinds.contains .contract
    | .study => kinds.contains .study || r.now.isEmpty
    | .distribution => kinds.contains .distribution
    | .permanent => false

end Principles.Checks

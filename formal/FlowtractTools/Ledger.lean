import FlowtractTools.Fingerprint

/-!
# FlowtractTools.Ledger — baseline registry, approval ledger, change records (F0-RV-01, RV-03)

Three append-only TSV files under `formal/baselines/` (history checked by
`scripts/LedgerHistory.sh` against git):

* `registry.tsv` — approved baselines:
  `id file fileSha256 entries sourceCommit toolchain manifest supersedes frozenNamespace`.
  The entries form one chain (one genesis with `supersedes = -`, every other entry supersedes
  exactly one earlier entry, no entry is superseded twice); the **active** baseline is the
  chain head. Content is independently re-derivable: `scripts/BaselineReproduce.sh`
  regenerates the file from `sourceCommit` and requires byte equality.
* `approvals.tsv` — `approvalId approver date subjectKind subjectDigest externalRef`.
  An approval approves exactly one **subject**: the SHA-256 of the canonical encoding of a
  registry entry (`baseline`) or of a change record together with the fingerprints it is
  about (`change`). Free-form strings are never accepted as approvals.
* `changes.tsv` — change records against a baseline (14 columns, see `ChangeRecord`).
  A record is self-contained: it states the expected new version of the property and the
  digest of the bridge facts, so its approval subject can be recomputed after the baseline
  chain has moved on (F0-RV-08).

Approval subjects of kind `exemption` (F0-RV-10) are defined in `scripts/ObligationCheck.lean`.

Authenticity of the approver behind an approval line (who wrote it) is **not** established
here: it is the external obligation `EXT-AUTH-01` (docs/completion-plan.md §8.2).
-/

namespace FlowtractTools.Ledger

def trimS (s : String) : String := (String.trimAscii s).toString

/-- Data lines of a TSV file (comments and blank lines dropped, CR removed). -/
def rows (txt : String) : List (List String) :=
  ((txt.replace "\r" "").splitOn "\n").filter (fun l => !l.startsWith "#" && trimS l != "")
    |>.map (·.splitOn "\t")

def isHex64 (s : String) : Bool := s.length == 64 && s.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

/-- Injective canonical encoding of a subject (length-prefixed fields). -/
def subject (kind : String) (fields : List String) : String :=
  serStr "flowtract-approval-subject-1" ++ serStr kind ++ s!"{fields.length};" ++
    String.join (fields.map serStr)

structure RegEntry where
  id : String
  file : String
  sha : String
  entries : Nat
  commit : String
  toolchain : String
  manifest : String
  supersedes : String
  frozenNs : String
  deriving Repr, Inhabited

def RegEntry.fields (e : RegEntry) : List String :=
  [e.id, e.file, e.sha, toString e.entries, e.commit, e.toolchain, e.manifest, e.supersedes, e.frozenNs]

def RegEntry.subjectDigest (e : RegEntry) : String := FlowtractTools.sha (subject "baseline" e.fields)

def parseRegistry (txt : String) : Except String (List RegEntry) :=
  (rows txt).mapM fun
    | [i, f, s, n, c, t, m, sup, ns] =>
      match n.toNat? with
      | some k => .ok ⟨i, f, s, k, c, t, m, sup, ns⟩
      | none => .error s!"registry: bad entry count {n}"
    | r => .error s!"registry: malformed line {r}"

structure Approval where
  id : String
  approver : String
  date : String
  kind : String
  digest : String
  externalRef : String
  deriving Repr

def parseApprovals (txt : String) : Except String (List Approval) :=
  (rows txt).mapM fun
    | [i, a, d, k, g, r] => .ok ⟨i, a, d, k, g, r⟩
    | r => .error s!"approvals: malformed line {r}"

/-- Roles allowed to approve baselines and property changes. -/
def approverRoles : List String := ["owner"]

def isDate (s : String) : Bool :=
  match s.splitOn "-" with
  | [y, m, d] => y.length == 4 && m.length == 2 && d.length == 2 && (y ++ m ++ d).all Char.isDigit
  | _ => false

/-- Structural validity of the ledger itself: unique ids and digests, permitted role,
date, kind, digest and a non-empty external reference. -/
def validateApprovals (as : List Approval) : List String := Id.run do
  let mut errs : Array String := #[]
  let mut ids : List String := []
  let mut digests : List String := []
  for a in as do
    if ids.contains a.id then errs := errs.push s!"approval {a.id}: duplicate id"
    if digests.contains a.digest then errs := errs.push s!"approval {a.id}: duplicate subject digest"
    ids := a.id :: ids
    digests := a.digest :: digests
    unless approverRoles.contains a.approver do
      errs := errs.push s!"approval {a.id}: approver '{a.approver}' has no approval role"
    unless isDate a.date do errs := errs.push s!"approval {a.id}: bad date {a.date}"
    unless ["baseline", "change", "exemption"].contains a.kind do errs := errs.push s!"approval {a.id}: bad kind {a.kind}"
    unless isHex64 a.digest do errs := errs.push s!"approval {a.id}: subject digest is not SHA-256 hex"
    if trimS a.externalRef == "" || a.externalRef == "-" then
      errs := errs.push s!"approval {a.id}: missing external reference"
  return errs.toList

def approvalFor (as : List Approval) (kind digest : String) : Option Approval :=
  as.find? (fun a => a.kind == kind && a.digest == digest && approverRoles.contains a.approver)

/-- A parsed baseline file. -/
structure Baseline where
  header : String
  lines : List (String × String × String × String)

def parseBaseline (txt : String) : Except String Baseline := do
  let ls := ((txt.replace "\r" "").splitOn "\n").filter (fun l => trimS l != "")
  match ls with
  | [] => .error "baseline: empty file"
  | h :: rest =>
    unless h.startsWith "# flowtract property baseline; format 2;" do
      .error "baseline: missing or unsupported header"
    let parsed ← rest.mapM fun l =>
      match l.splitOn "\t" with
      | [a, b, c, d] => .ok (a, b, c, d)
      | _ => .error s!"baseline: malformed line {l}"
    return ⟨h, parsed⟩

/-- Integrity of a baseline file against its registry entry; independent of the file. -/
def checkBaseline (e : RegEntry) (fileSha : String) (b : Baseline) : List String := Id.run do
  let mut errs : Array String := #[]
  if fileSha != e.sha then errs := errs.push s!"baseline {e.id}: file digest {fileSha} != registered {e.sha}"
  if e.entries == 0 then errs := errs.push s!"baseline {e.id}: registered with zero entries"
  if b.lines.length != e.entries then
    errs := errs.push s!"baseline {e.id}: {b.lines.length} entries != registered {e.entries}"
  if b.lines.isEmpty then errs := errs.push s!"baseline {e.id}: no entries"
  let expectHeader := s!"# flowtract property baseline; format 2; hash sha256; serialization flowtract-ser-1; " ++
    s!"{e.toolchain}; manifest {e.manifest}; columns: id statement dependencies axioms"
  if b.header != expectHeader then errs := errs.push s!"baseline {e.id}: header does not match registry"
  let ids := b.lines.map (·.1)
  let sorted := (ids.toArray.qsort (· < ·)).toList
  if ids != sorted then errs := errs.push s!"baseline {e.id}: ids not sorted"
  if ids.eraseDups.length != ids.length then errs := errs.push s!"baseline {e.id}: duplicate ids"
  for (i, st, dp, _) in b.lines do
    unless isHex64 st && isHex64 dp do errs := errs.push s!"baseline {e.id}: {i}: digests not SHA-256 hex"
  return errs.toList

/-- Chain structure of the registry, ordered from the genesis to the head. -/
def chainOf (es : List RegEntry) : Except String (List RegEntry) := do
  if es.isEmpty then .error "registry: no baseline registered"
  let ids := es.map (·.id)
  if ids.eraseDups.length != ids.length then .error "registry: duplicate baseline id"
  let genesis := es.filter (·.supersedes == "-")
  if genesis.length != 1 then .error s!"registry: {genesis.length} genesis entries (exactly 1 required)"
  for e in es do
    if e.supersedes != "-" && !ids.contains e.supersedes then
      .error s!"registry: {e.id} supersedes unknown {e.supersedes}"
  let sups := (es.map (·.supersedes)).filter (· != "-")
  if sups.eraseDups.length != sups.length then .error "registry: a baseline is superseded twice (fork)"
  let heads := es.filter (fun e => !sups.contains e.id)
  match heads with
  | [h] =>
    -- the chain from the head back to the genesis must visit every entry (no detached cycle)
    let mut cur := h
    let mut visited : List RegEntry := [h]
    for _ in es do
      if cur.supersedes == "-" then break
      match es.find? (·.id == cur.supersedes) with
      | some p => cur := p; visited := p :: visited
      | none => .error "registry: broken chain"
    if cur.supersedes != "-" || visited.length != es.length then
      .error "registry: entries not on a single chain from the genesis"
    return visited
  | _ => .error s!"registry: {heads.length} chain heads (exactly 1 required)"

def activeEntry (es : List RegEntry) : Except String RegEntry := do
  let c ← chainOf es
  match c.getLast? with
  | some h => return h
  | none => .error "registry: empty chain"

/-- A change record (F0-RV-02/03/08): 14 tab-separated columns
`recordId kind baselineId propertyId newPropertyId frozenTheorem bridge maps description reason
newStatement newDependencies newAxioms factsSha256`.
For `retired`, columns 5–8 are `-`, and the new version is either `absent - - -` or the
current fingerprints of the property; `factsSha256` is `-`. -/
structure ChangeRecord where
  row : List String
  deriving Repr

def ChangeRecord.get (r : ChangeRecord) (i : Nat) : String := r.row.getD i ""
def ChangeRecord.id (r : ChangeRecord) : String := r.get 0
def ChangeRecord.kind (r : ChangeRecord) : String := r.get 1
def ChangeRecord.baseline (r : ChangeRecord) : String := r.get 2
def ChangeRecord.property (r : ChangeRecord) : String := r.get 3
def ChangeRecord.newProperty (r : ChangeRecord) : String := r.get 4
def ChangeRecord.newState (r : ChangeRecord) : String × String × String := (r.get 10, r.get 11, r.get 12)
def ChangeRecord.factsSha (r : ChangeRecord) : String := r.get 13

/-- Approval subject of a record: all its columns and the baseline fingerprints of the old
version. Recomputable from the ledgers alone, also after the chain has moved on. -/
def ChangeRecord.subjectDigest (r : ChangeRecord) (oldSt oldDeps oldAx : String) : String :=
  FlowtractTools.sha (subject "change" (r.row ++ [s!"old {oldSt} {oldDeps} {oldAx}"]))

end FlowtractTools.Ledger

import Flowtract.Catalog
import Std.Data.HashMap.Lemmas

/-!
# Flowtract.Extract — from the extracted declarations to what is displayed
(REQ-03; viewer)

The extractor reads the elaborated environment of a Lean project and gives, per
declaration, what it found (`Decl`): name, kind, documentation comment, source text,
elaborated type and body, content identity. This module defines, as executable
functions, everything that happens **after** that: the project the catalog is made from
(`projectOf`), what is shown of every declaration (`declView`), and the whole display
model (`display`). The product runs these definitions as they are; they are not
implemented a second time.

## Identity and dependencies

* The **content identity** (`Decl.digest`) of a declaration covers what it means: its
  name, kind, type and body. Source text and documentation comment are not part of it:
  a change of wording is shown as such (`textChanges`), apart from a change of content.
* A declaration **depends** on every declaration it refers to in its type, its body and
  its members (`depsOf`). Declarations that Lean generates for another one (`parent`)
  are declarations like any other here: they have their own entry and their own
  dependencies, so nothing is lost by showing them grouped under their parent.
* A declaration **outside** the modules the catalog is about (`external`) is not
  followed further: it is a leaf whose identity includes the identity of the library it
  comes from. If a referenced declaration was not extracted at all, the dependencies are
  **not available** (`depsOf_none`): they are never taken to be empty.

## What is established

* every extracted declaration is displayed, in its module or among those without one
  (`display_complete`);
* what is displayed of a declaration is its entry: signature and body stand for exactly
  its type and its body, and the complete forms determine them (`declView_faithful`,
  `declView_complete`);
* every reference is listed, with the declaration it leads to or as unresolved
  (`declView_references`);
* whatever cannot be shown is listed (`Diagnostic`, `diagnostics_complete`).

**Not established here**: that a `Decl` is what the Lean environment contains. The
extractor checks this for every declaration by rebuilding the Lean expression from the
`Tm` and comparing it with the original; a declaration that fails is reported as a
`Problem` and not shown with a structure. That check is run, not proved
(`TrustBoundary`).
-/

namespace Flowtract.Catalog

open Flowtract Flowtract.Reach

/-! ## What the extractor gives -/

structure Module where
  name : String
  /-- Its source file, relative to the project; `none`: not found. -/
  file : Option String
  /-- Its module documentation, in order. -/
  docs : List String
  imports : List String
  deriving DecidableEq, Repr

/-- One extracted declaration. -/
structure Decl where
  entry : Entry
  /-- Content identity: name, kind, type and body — not source text or documentation. -/
  digest : Digest
  module : String
  /-- First and last line of its source text; `none`: not recorded. -/
  lines : Option (Nat × Nat)
  /-- It is outside the modules the catalog is about; its body is not followed. -/
  external : Bool
  /-- The declaration it was generated for by Lean, if any. -/
  parent : Option String
  /-- The axioms its proof depends on (theorems). -/
  axioms : List String
  deriving DecidableEq, Repr

/-- A guarantee of an index entry, with the names of the statements that state it. -/
structure IndexPart where
  title : String
  about : String
  statements : List String
  deriving DecidableEq, Repr

/-- A requirement as the project's index names it: by identifier, with the names of its
statements. -/
structure IndexItem where
  id : String
  title : String
  group : String
  attributes : List (String × String)
  /-- Names of all its statements, those of the guarantees included. -/
  statements : List String
  category : String := ""
  purpose : String := ""
  subject : String := ""
  parts : List IndexPart := []
  notes : List (String × List String) := []
  deriving DecidableEq, Repr

/-- Something the extractor could not extract, as it reports it. -/
structure Problem where
  kind : String
  subject : String
  detail : String
  deriving DecidableEq, Repr

structure Extraction where
  modules : List Module
  decls : List Decl
  index : List IndexItem
  problems : List Problem
  deriving DecidableEq, Repr

/-! ## The project -/

def Extraction.find (x : Extraction) (name : String) : Option Decl :=
  x.decls.find? fun c => c.entry.name == name

def Extraction.byDigest (x : Extraction) (d : Digest) : Option Decl :=
  x.decls.find? fun c => c.digest == d

/-! ### Lookups

What a name or a content identity leads to is defined by the lists above: the first
declaration with that name (`Extraction.find`), with that identity
(`Extraction.byDigest`). The program looks them up in hash tables, which give the same
answers (`tableOf_get`, `nameTable_get`). -/

/-- A table from the key of an element to (a value of) the first element with that key. -/
def tableOf {α β : Type} (key : α → String) (val : α → β) (l : List α) : Std.HashMap String β :=
  l.foldl (fun m a => m.insertIfNew (key a) (val a)) {}

theorem tableOf_get {α β : Type} (key : α → String) (val : α → β) (l : List α) (k : String) :
    (tableOf key val l)[k]? = (l.find? fun a => key a == k).map val := by
  have gen : ∀ (l : List α) (m : Std.HashMap String β),
      (l.foldl (fun m a => m.insertIfNew (key a) (val a)) m)[k]? =
        (m[k]?).or ((l.find? fun a => key a == k).map val) := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons a l ih =>
      intro m
      rw [List.foldl_cons, ih, Std.HashMap.getElem?_insertIfNew, List.find?_cons]
      by_cases hk : key a = k
      · subst hk
        by_cases hm : key a ∈ m
        · simp [hm]
        · simp [hm]
      · have hk' : (key a == k) = false := by simpa using hk
        simp [hk']
  simpa [tableOf] using gen l {}

def nameTable (x : Extraction) : Std.HashMap String Decl := tableOf (·.entry.name) id x.decls

theorem nameTable_get (x : Extraction) (n : String) : (nameTable x)[n]? = x.find n := by
  simp [nameTable, tableOf_get, Extraction.find]

/-- Where each name a declaration refers to leads: to the content identity of the
declaration with that name, or nowhere. Every name once. `find`: what a name leads to. -/
def refTargets (find : String → Option Decl) (c : Decl) : List (String × Option Digest) :=
  c.entry.refs.eraseDups.map fun n => (n, (find n).map (·.digest))

/-- The dependencies of a declaration. An external declaration is a leaf. `none`: a
declaration it refers to was not extracted, so its dependencies are not available. -/
def depsOf (find : String → Option Decl) (c : Decl) : Option (List Digest) :=
  if c.external then some [] else (refTargets find c).mapM (·.2)

/-- Without every referenced declaration, the dependencies are not available — they are
not the ones that happen to be known. -/
theorem depsOf_none (find : String → Option Decl) (c : Decl) (hc : c.external = false)
    (n : String) (hn : n ∈ c.entry.refs) (hf : find n = none) : depsOf find c = none := by
  simp only [depsOf, hc, Bool.false_eq_true, ↓reduceIte]
  cases h : (refTargets find c).mapM (·.2) with
  | none => rfl
  | some ds =>
    exfalso
    have hmem : (n, (none : Option Digest)) ∈ refTargets find c :=
      List.mem_map.2 ⟨n, List.mem_eraseDups.2 hn, by simp [hf]⟩
    have key : ∀ (l : List (String × Option Digest)) (ds : List Digest),
        l.mapM (·.2) = some ds → ∀ y ∈ l, y.2 ≠ none := by
      intro l
      induction l with
      | nil => intro _ _ y hy; cases hy
      | cons a l ih =>
        intro ds h y hy
        rw [List.mapM_cons] at h
        cases ha : a.2 with
        | none => simp [ha] at h
        | some v =>
          simp only [ha, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
          cases hl : l.mapM (·.2) with
          | none => simp [hl] at h
          | some w =>
            rcases List.mem_cons.1 hy with rfl | hy'
            · simp [ha]
            · exact ih w hl y hy'
    exact key _ ds h _ hmem rfl

def generalOf (find : String → Option Decl) (i : IndexItem) : GeneralItem :=
  { id := i.id, title := i.title, group := i.group, attributes := i.attributes
    statements := i.statements.filterMap fun n => (find n).map (·.digest)
    category := i.category, purpose := i.purpose, subject := i.subject
    parts := i.parts.map fun p =>
      { title := p.title, about := p.about
        statements := p.statements.filterMap fun n => (find n).map (·.digest) }
    notes := i.notes }

/-- **The project the catalog is made from**, given what was extracted. The requirement
artifacts of final tables are not read from the Lean environment and are added by the
caller. -/
def projectOf (x : Extraction) (artifacts : List Artifact) : Project :=
  let names := nameTable x
  let find := fun n => names[n]?
  let entries := tableOf (·.digest) (·.entry) x.decls
  let deps := tableOf (·.digest) (depsOf find) x.decls
  { artifacts := artifacts
    general := x.index.map (generalOf find)
    library := fun d => entries[d]?
    deps := fun d => (deps[d]?).join }

theorem find_eq (x : Extraction) : (fun n => (nameTable x)[n]?) = x.find :=
  funext (nameTable_get x)

/-- An entry of the project's library is the entry of an extracted declaration with that
content identity. -/
theorem projectOf_library (x : Extraction) (a : List Artifact) (d : Digest) (e : Entry)
    (h : (projectOf x a).library d = some e) : ∃ c ∈ x.decls, c.digest = d ∧ c.entry = e := by
  simp only [projectOf, tableOf_get, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc, rfl⟩

/-- The dependencies of a content identity are those of the declaration that has it. -/
theorem projectOf_deps (x : Extraction) (a : List Artifact) (d : Digest) :
    (projectOf x a).deps d = (x.byDigest d).bind (depsOf x.find) := by
  simp only [projectOf, tableOf_get, find_eq, Extraction.byDigest]
  cases x.decls.find? fun c => c.digest == d <;> rfl

/-- The general requirements of the project are those of the index. -/
theorem projectOf_general (x : Extraction) (a : List Artifact) :
    (projectOf x a).general = x.index.map (generalOf x.find) := by
  simp only [projectOf, find_eq]

/-! ### Who refers to a declaration -/

/-- For every name, the declarations that refer to it. -/
def users (x : Extraction) : Std.HashMap String (List String) :=
  (x.decls.flatMap fun o => o.entry.refs.eraseDups.map fun r => (r, o.entry.name)).foldl
    (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) {}

/-- **Exactly the declarations that refer to a name are listed for it.** -/
theorem mem_users (x : Extraction) (k u : String) :
    u ∈ (users x).getD k [] ↔ ∃ o ∈ x.decls, o.entry.name = u ∧ k ∈ o.entry.refs := by
  have gen : ∀ (l : List (String × String)) (m : Std.HashMap String (List String)),
      u ∈ (l.foldl (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) m).getD k [] ↔
        u ∈ m.getD k [] ∨ (k, u) ∈ l := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons p l ih =>
      intro m
      rw [List.foldl_cons, ih, Std.HashMap.getD_insert, List.mem_cons]
      obtain ⟨r, v⟩ := p
      by_cases hr : r = k
      · subst hr
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
      · have hr' : (r == k) = false := by simpa using hr
        have hr'' : ¬ k = r := fun h => hr h.symm
        simp [hr', hr'']
  rw [users, gen]
  simp only [Std.HashMap.getD_empty, List.not_mem_nil, false_or, List.mem_flatMap, List.mem_map,
    Prod.mk.injEq, List.mem_eraseDups]
  constructor
  · rintro ⟨o, ho, r, hr, rfl, rfl⟩
    exact ⟨o, ho, rfl, hr⟩
  · rintro ⟨o, ho, rfl, hr⟩
    exact ⟨o, ho, k, hr, rfl, rfl⟩

/-! ## What is shown of a declaration -/

structure DeclView where
  decl : Decl
  /-- The logical structure of its type. -/
  signature : Node
  /-- The logical structure of its body, if it has one. -/
  body : Option Node
  /-- The complete form of its type. -/
  typeForm : List Tok
  /-- The complete form of its body. -/
  valueForm : Option (List Tok)
  /-- How it takes its arguments: what a rendering may fold when it is applied. -/
  params : List BinderKind
  /-- Every name it refers to, with where the name leads. -/
  references : List (String × Option Digest)
  /-- Its dependencies; `none`: not available. -/
  dependencies : Option (List Digest)
  /-- The declarations that refer to it, by name. -/
  usedBy : List String
  /-- The declarations Lean generated for it. -/
  generated : List String
  deriving DecidableEq, Repr

/-- What is shown of a declaration. `find`: what a name leads to; `usedBy`: the
declarations that refer to it. -/
def declView (find : String → Option Decl) (usedBy : List String) (x : Extraction) (c : Decl) :
    DeclView :=
  { decl := c
    signature := ofTm c.entry.type
    body := c.entry.value.map ofTm
    typeForm := c.entry.type.tokens
    valueForm := c.entry.value.map Tm.tokens
    params := c.entry.type.binderKinds
    references := refTargets find c
    dependencies := depsOf find c
    usedBy := usedBy
    generated := (x.decls.filter fun o => o.parent == some c.entry.name).map (·.entry.name) }

/-- **A declaration is shown as it is**: the structures shown stand for exactly its type
and its body. -/
theorem declView_faithful (find : String → Option Decl) (u : List String) (x : Extraction)
    (c : Decl) :
    (declView find u x c).signature.toTm = c.entry.type ∧
    (declView find u x c).body.map Node.toTm = c.entry.value := by
  refine ⟨toTm_ofTm _, ?_⟩
  cases h : c.entry.value <;> simp [declView, h, toTm_ofTm]

/-- **The complete forms determine type and body**: two declarations shown with the same
complete forms have the same type and the same body. -/
theorem declView_complete (f g : String → Option Decl) (u v : List String) (x y : Extraction)
    (c d : Decl)
    (ht : (declView f u x c).typeForm = (declView g v y d).typeForm)
    (hv : (declView f u x c).valueForm = (declView g v y d).valueForm) :
    c.entry.type = d.entry.type ∧ c.entry.value = d.entry.value := by
  refine ⟨Tm.tokens_injective ht, ?_⟩
  simp only [declView] at hv
  cases h : c.entry.value <;> cases h' : d.entry.value <;> simp_all
  exact Tm.tokens_injective hv

/-- **Every reference is listed**, with the declaration it leads to or with none. -/
theorem declView_references (find : String → Option Decl) (u : List String) (x : Extraction)
    (c : Decl) (n : String) (hn : n ∈ c.entry.refs) :
    (n, (find n).map (·.digest)) ∈ (declView find u x c).references :=
  List.mem_map.2 ⟨n, List.mem_eraseDups.2 hn, rfl⟩

/-! ## What cannot be shown -/

inductive Diagnostic where
  /-- Reported by the extractor. -/
  | reported (p : Problem)
  /-- The source text of the declaration is not available. -/
  | noSource (decl : String)
  /-- The name does not lead to an extracted declaration. -/
  | unresolved (decl : String) (name : String)
  /-- The dependencies of the declaration are not available. -/
  | noDependencies (decl : String)
  /-- The index names a statement that was not extracted. -/
  | missingStatement (item : String) (name : String)
  /-- The declaration is not from outside and belongs to no extracted module. -/
  | noModule (decl : String)
  deriving DecidableEq, Repr

def declDiagnostics (find : String → Option Decl) (c : Decl) : List Diagnostic :=
  (if c.entry.source.isNone && !c.external && c.parent.isNone then [.noSource c.entry.name]
    else []) ++
  (if c.external then []
    else ((refTargets find c).filter fun r => r.2.isNone).map
      (fun r => .unresolved c.entry.name r.1)) ++
  (if (depsOf find c).isNone then [.noDependencies c.entry.name] else [])

def diagnostics (find : String → Option Decl) (x : Extraction) : List Diagnostic :=
  x.problems.map .reported ++ x.decls.flatMap (declDiagnostics find) ++
  (x.index.flatMap fun i =>
    (i.statements.filter fun n => (find n).isNone).map fun n => .missingStatement i.id n) ++
  ((x.decls.filter fun c => !c.external && !x.modules.any (·.name == c.module)).map
    fun c => .noModule c.entry.name)

/-- **Whatever cannot be shown is listed**: every problem the extractor reported, every
reference that leads nowhere (of a declaration whose references are followed), every
declaration without available dependencies, and every statement of the index that was
not extracted. -/
theorem diagnostics_complete (find : String → Option Decl) (x : Extraction) :
    (∀ p ∈ x.problems, .reported p ∈ diagnostics find x) ∧
    (∀ c ∈ x.decls, c.external = false → ∀ n ∈ c.entry.refs, find n = none →
      .unresolved c.entry.name n ∈ diagnostics find x) ∧
    (∀ c ∈ x.decls, depsOf find c = none → .noDependencies c.entry.name ∈ diagnostics find x) ∧
    (∀ i ∈ x.index, ∀ n ∈ i.statements, find n = none →
      .missingStatement i.id n ∈ diagnostics find x) := by
  refine ⟨fun p hp => ?_, fun c hc he n hn hf => ?_, fun c hc hd => ?_, fun i hi n hn hf => ?_⟩
  · simp only [diagnostics, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩))
  · simp only [diagnostics, List.mem_append, List.mem_flatMap]
    refine Or.inl (Or.inl (Or.inr ⟨c, hc, ?_⟩))
    simp only [declDiagnostics, he, Bool.false_eq_true, ↓reduceIte, List.mem_append,
      List.mem_map, List.mem_filter]
    exact Or.inl (Or.inr ⟨(n, none), ⟨List.mem_map.2 ⟨n, List.mem_eraseDups.2 hn, by simp [hf]⟩,
      rfl⟩, rfl⟩)
  · simp only [diagnostics, List.mem_append, List.mem_flatMap]
    refine Or.inl (Or.inl (Or.inr ⟨c, hc, ?_⟩))
    simp [declDiagnostics, hd]
  · simp only [diagnostics, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact Or.inl (Or.inr ⟨i, hi, n, ⟨hn, by simp [hf]⟩, rfl⟩)

/-! ## Changes of wording -/

/-- A declaration whose content is the same in both extractions while its source text or
its documentation comment differs: a change of wording, not of content. -/
structure TextChange where
  name : String
  source : Bool
  doc : Bool
  deriving DecidableEq, Repr

def textChanges (old new : Extraction) : List TextChange :=
  new.decls.filterMap fun c =>
    match old.find c.entry.name with
    | some o =>
      if o.digest == c.digest &&
          (o.entry.source != c.entry.source || o.entry.doc != c.entry.doc) then
        some ⟨c.entry.name, o.entry.source != c.entry.source, o.entry.doc != c.entry.doc⟩
      else none
    | none => none

/-- A change of wording is listed only for a declaration whose content identity is the
same in both extractions. -/
theorem textChanges_same_content (old new : Extraction) (t : TextChange)
    (h : t ∈ textChanges old new) :
    ∃ c ∈ new.decls, ∃ o, old.find c.entry.name = some o ∧ c.entry.name = t.name ∧
      o.digest = c.digest := by
  simp only [textChanges, List.mem_filterMap] at h
  obtain ⟨c, hc, h⟩ := h
  cases ho : old.find c.entry.name with
  | none => simp [ho] at h
  | some o =>
    simp only [ho] at h
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨c, hc, o, ho, rfl, hcond.1⟩
    · cases h

/-! ## Changes of declarations -/

/-- The declarations of the new extraction that the old one does not have, those of the
old one that the new one does not have, and those whose content identity differs. -/
structure DeclChanges where
  added : List String
  removed : List String
  changed : List String
  deriving DecidableEq, Repr

def declChanges (old new : Extraction) : DeclChanges :=
  { added := (new.decls.filter fun c => (old.find c.entry.name).isNone).map (·.entry.name)
    removed := (old.decls.filter fun c => (new.find c.entry.name).isNone).map (·.entry.name)
    changed := (new.decls.filter fun c =>
      (old.find c.entry.name).any (·.digest != c.digest)).map (·.entry.name) }

/-- **Every declaration of the new extraction is accounted for**: added, changed, or
with the same content identity as the declaration of that name in the old one. -/
theorem declChanges_complete (old new : Extraction) (c : Decl) (hc : c ∈ new.decls) :
    c.entry.name ∈ (declChanges old new).added ∨ c.entry.name ∈ (declChanges old new).changed ∨
    ∃ o, old.find c.entry.name = some o ∧ o.digest = c.digest := by
  cases h : old.find c.entry.name with
  | none => exact Or.inl (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [h]⟩, rfl⟩)
  | some o =>
    by_cases hd : o.digest = c.digest
    · exact Or.inr (Or.inr ⟨o, rfl, hd⟩)
    · exact Or.inr (Or.inl (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [h, hd]⟩, rfl⟩))

/-! ## The display model -/

structure ModuleView where
  module : Module
  decls : List DeclView
  deriving DecidableEq, Repr

structure Display where
  catalog : Catalog
  modules : List ModuleView
  /-- Declarations that belong to no extracted module. -/
  unplaced : List DeclView
  diagnostics : List Diagnostic
  /-- Changes of wording against the second extraction, if one was given. -/
  textChanges : List TextChange
  /-- Changes of declarations against the second extraction, if one was given. -/
  declChanges : Option DeclChanges
  deriving DecidableEq, Repr

/-- **The display model**: the catalog of the project, every declaration by module, and
what could not be shown. `baseline`: a second extraction to compare with, if one was
named. -/
def display (limit : Nat) (x : Extraction) (baseline : Option Extraction) : Display :=
  let names := nameTable x
  let find := fun n => names[n]?
  let us := users x
  let view := fun c => declView find (us.getD c.entry.name []) x c
  { catalog := catalog limit (projectOf x []) [] (fun _ => none)
      (baseline.map fun b => projectOf b [])
    modules := x.modules.map fun m => ⟨m, (x.decls.filter fun c => c.module == m.name).map view⟩
    unplaced := (x.decls.filter fun c => !x.modules.any (·.name == c.module)).map view
    diagnostics := diagnostics find x
    textChanges := (baseline.map fun b => textChanges b x).getD []
    declChanges := baseline.map fun b => declChanges b x }

/-- What the display model shows of a declaration: names lead to the first declaration
of that name, and it is listed with the declarations that refer to it. -/
def Extraction.view (x : Extraction) (c : Decl) : DeclView :=
  declView x.find ((users x).getD c.entry.name []) x c

/-- **Every extracted declaration is displayed**: in its module, or among those that
belong to no extracted module. -/
theorem display_complete (limit : Nat) (x : Extraction) (b : Option Extraction) (c : Decl)
    (hc : c ∈ x.decls) :
    (∃ m ∈ (display limit x b).modules, x.view c ∈ m.decls) ∨
    x.view c ∈ (display limit x b).unplaced := by
  simp only [display, find_eq]
  by_cases h : x.modules.any (·.name == c.module) = true
  · obtain ⟨m, hm, hn⟩ := List.any_eq_true.1 h
    refine Or.inl ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, List.mem_map.2 ⟨c, ?_, rfl⟩⟩
    simp only [List.mem_filter]
    simp only [beq_iff_eq] at hn ⊢
    exact ⟨hc, hn.symm⟩
  · refine Or.inr (List.mem_map.2 ⟨c, ?_, rfl⟩)
    simp only [List.mem_filter]
    exact ⟨hc, by simpa using h⟩

/-- What cannot be shown is listed in the display model (`diagnostics_complete`). -/
theorem display_diagnostics (limit : Nat) (x : Extraction) (b : Option Extraction) :
    (display limit x b).diagnostics = diagnostics x.find x := by
  simp only [display, find_eq]

/-- Every requirement of the index has its page, with one view per statement that was
extracted; the others are listed as missing (`diagnostics_complete`). -/
theorem display_general (limit : Nat) (x : Extraction) (b : Option Extraction) (i : IndexItem)
    (hi : i ∈ x.index) :
    ∃ g ∈ (display limit x b).catalog.general,
      g.item = generalOf x.find i ∧
      g.statements =
        (generalOf x.find i).statements.map (statementView limit (projectOf x [])) := by
  refine ⟨⟨generalOf x.find i, _⟩, ?_, rfl, rfl⟩
  simp only [display, catalog, projectOf_general, List.mem_map]
  exact ⟨generalOf x.find i, ⟨i, hi, rfl⟩, rfl⟩

end Flowtract.Catalog

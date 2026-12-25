import Flowtract.Catalog
import Flowtract.Describe.Doc
import Flowtract.Schema.Compare
import Std.Data.HashMap.Lemmas

/-!
# Flowtract.Extract — from the extracted declarations to what is displayed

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

* every extracted declaration is displayed, in its module or among those without one: with its content, or
  — a written one no requirement leads to — with its texts, or — one Lean generated — with its name and the
  declaration it was generated for (`display_complete`);
* whatever a requirement, a premise or a declared contract leads to, up to the border of a package and whoever made it, is shown with its content, or
  read off by a fixed rule from a definition that is (`display_reached`);
* what a declaration refers to by way of declarations shown by name only is listed with it (`view_through`);
* the content shown of a declaration is its entry: the complete forms are those of its type and its body
  and determine them (`declView_faithful`, `declView_complete`);
* every reference is listed, with the declaration it leads to or as unresolved
  (`view_references`);
* whatever cannot be shown is listed (`Diagnostic`, `diagnostics_complete`);
* the listed requirements have their pages, in order and without a surplus, and a comparison
  changes none of them (`display_pages`, `display_comparison`).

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

/-- One extracted declaration.

意味: Lean の仕様から抽出された宣言 1 件。ライブラリの項目（名前、種類、原文、型など）に、内容識別子、属するモジュール、原文の行、対象外のモジュールのものかどうか、証明が依存する公理などを添えたもの。

例: モジュール `Sales.Spec` の 40 行目から 45 行目にある定理 `sales_total_nonneg`。 -/
structure Decl where
  entry : Entry
  /-- Content identity: name, kind, type and body — not source text or documentation. -/
  digest : Digest
  module : String
  /-- First and last line of its source text; of a declaration without a text of its own, those of the declaration it was
  generated for. `none`: not recorded. -/
  lines : Option (Nat × Nat)
  /-- It is outside the modules the catalog is about; its body is not followed. -/
  external : Bool
  /-- The declaration it was generated for by Lean, if any. -/
  parent : Option String
  /-- The axioms its proof depends on (theorems). -/
  axioms : List String
  /-- It says what a fixed rule makes of the declaration of that name, whose source text says the rest. Set by the
  extractor; no part of the content identity. -/
  form : Option (Form × String) := none
  /-- Of a declaration Lean set apart without a place in the source: the definitions whose bodies refer to it. Functions
  defined together share such a body, which holds the code of all of them and may name none. Set by the extractor; no part
  of the content identity. -/
  compiled : List String := []
  deriving DecidableEq, Repr

/-- A guarantee of an index entry, with the names of the statements that state it. -/
structure IndexPart where
  title : String
  about : String
  statements : List String
  description : Describe.Description := []
  propositions : List PropositionInfo := []
  deriving DecidableEq, Repr

/-- A requirement as the project's index names it: by identifier, with the names of its
statements (`allStatements`: also those only a condition names). -/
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
  /-- The verification target it is filed under (empty: none). -/
  target : String := ""
  description : Describe.Description := []
  /-- Names of the assumptions it is stated under (`GeneralItem.premises`). -/
  premises : List String := []
  /-- Names of the common assumptions of its requirement system
  (`GeneralItem.commonPremises`). -/
  commonPremises : List String := []
  deriving DecidableEq, Repr

/-- 意味: 索引の要件が挙げる宣言の名前の全体。要件が挙げる文、条件だけが挙げる文、前提。 -/
def IndexItem.allStatements (i : IndexItem) : List String :=
  (i.statements ++ i.parts.flatMap (·.statements) ++ i.premises).eraseDups

/-- Something the extractor could not extract, as it reports it. -/
structure Problem where
  kind : String
  subject : String
  detail : String
  deriving DecidableEq, Repr

/-- A description for people that could not be read (for example, it is not written as a
literal): of what (`kind`, `subject`, as in `Flowtract.Describe.Check.Problem`) and why. It is
shown as not written and reported as a description problem; nothing else depends on it.

意味: 読めなかった説明 1 つ。何の説明か（種類と、それを指す名前の並び）と、読めなかった理由。
説明は書かれていないものとして表示し、書き方の問題として報告する。 -/
structure Unread where
  kind : String
  subject : List String
  why : String
  deriving DecidableEq, Repr

/-- 意味: 抽出器が 1 つのプロジェクトから取り出した結果の全体。モジュール、宣言、要件の索引、抽出できなかったものの報告、検証対象の説明、目的の構成を持つ。表示モデルはこれだけから作られる。

例: モジュール 5 件、宣言 300 件、索引の要件 12 件からなる抽出結果。 -/
structure Extraction where
  modules : List Module
  /-- 意味: 抽出された宣言の一覧。 -/
  decls : List Decl
  index : List IndexItem
  problems : List Problem
  /-- The verification targets the project describes; possibly none. -/
  targets : List TargetInfo := []
  /-- The outline of purposes of the project; possibly none. -/
  goals : List Purpose := []
  /-- The structured description of the project; possibly empty. -/
  overview : Describe.OverviewText := {}
  /-- The descriptions that could not be read; each is shown as not written. -/
  unread : List Unread := []
  /-- The declared schemas of the external input tables. -/
  schemas : Schema.Declared := .none
  /-- The declared contracts of external processing. -/
  contracts : DeclaredContracts.Declared := .none
  /-- The constants the project names as the lists of these schemas and contracts. -/
  constants : List String := []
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

/-- 題名: キーによる表引きは、一覧の中でそのキーを持つ最初の要素の値を返すことと同じである -/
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

/-- 題名: 名前による表引きは、抽出結果からその名前を持つ最初の宣言を探すことと同じである -/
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

/-- 題名: 外部でない宣言が参照する宣言のどれかが見つからなければ、その宣言の依存は「取得できない」であり、分かった分だけの一覧にはならない

For a declaration that is not external, if a declaration it refers to is not found, its
dependencies are not available — they are not the ones that happen to be known. -/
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
        statements := p.statements.filterMap fun n => (find n).map (·.digest)
        description := p.description, propositions := p.propositions }
    notes := i.notes, target := i.target, description := i.description
    premises := i.premises.filterMap fun n => (find n).map (·.digest)
    commonPremises := i.commonPremises
    missing := i.allStatements.filter fun n => (find n).isNone }

/-- 意味: モジュール `m` が、Lean の配布物のものか。 -/
def ofDistribution (m : String) : Bool :=
  ["Init", "Std", "Lean", "Lake"].contains ((m.splitOn ".").headD "")

/-- **The project the catalog is made from**, given what was extracted. -/
def projectOf (x : Extraction) : Project :=
  let names := nameTable x
  let find := fun n => names[n]?
  let entries := tableOf (·.digest) (·.entry) x.decls
  let deps := tableOf (·.digest) (depsOf find) x.decls
  let distributed := tableOf (·.digest) (fun c => c.external && ofDistribution c.module) x.decls
  { general := x.index.map (generalOf find)
    library := fun d => entries[d]?
    deps := fun d => (deps[d]?).join
    distributed := fun d => distributed[d]?.getD false
    targets := x.targets
    goals := x.goals }

theorem find_eq (x : Extraction) : (fun n => (nameTable x)[n]?) = x.find :=
  funext (nameTable_get x)

/-- 題名: カタログのライブラリの項目は、同じ内容識別子を持つ抽出された宣言の項目である

An entry of the project's library is the entry of an extracted declaration with that
content identity. -/
theorem projectOf_library (x : Extraction) (d : Digest) (e : Entry)
    (h : (projectOf x).library d = some e) : ∃ c ∈ x.decls, c.digest = d ∧ c.entry = e := by
  simp only [projectOf, tableOf_get, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc, rfl⟩

/-- 題名: 内容識別子の依存は、その識別子を持つ最初の抽出された宣言から求めた依存であり、そのような宣言が無ければ入手不可

The dependencies of a content identity are those of the declaration that has it. -/
theorem projectOf_deps (x : Extraction) (d : Digest) :
    (projectOf x).deps d = (x.byDigest d).bind (depsOf x.find) := by
  simp only [projectOf, tableOf_get, find_eq, Extraction.byDigest]
  cases x.decls.find? fun c => c.digest == d <;> rfl

/-- 題名: カタログの一般の要件は、索引の要件をそれぞれ変換したものである

The general requirements of the project are those of the index. -/
theorem projectOf_general (x : Extraction) :
    (projectOf x).general = x.index.map (generalOf x.find) := by
  simp only [projectOf, find_eq]

/-- 題名: 名前で引いた宣言は、その名前を持つ抽出された宣言であり、引けないのは、その名前の宣言が 1 つも無いときに限る

変数:
* `x` — 抽出結果。例: 現在の仕様の抽出結果
* `n` — 引く名前。例: `Sales.totalAmount`
* `c` — 引いた宣言。例: 定義 `Sales.totalAmount` -/
theorem Extraction.find_spec (x : Extraction) (n : String) :
    (∀ c, x.find n = some c → c ∈ x.decls ∧ c.entry.name = n) ∧
      (x.find n = none ↔ ∀ c ∈ x.decls, c.entry.name ≠ n) := by
  refine ⟨fun c h => ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩, ?_⟩
  simp [Extraction.find]

/-! ### Through what is only named

A declaration can refer to another one by way of a declaration that is shown by its name only: an instance used in
a branch Lean set apart. Such references are given with the declaration itself. -/

/-- The names one step below a name: those its declaration refers to. A declaration from outside, and a
name that leads nowhere, have none. -/
def stepsOf (find : String → Option Decl) (n : String) : List String :=
  match find n with
  | some c => if c.external then [] else c.entry.refs
  | none => []

/-- Enough steps for a traversal from `start` over the references of `x`: every step takes one name from the
start or from what is to be read for a declaration (`toRead`) that is visited once. -/
def Extraction.steps (x : Extraction) : Nat := x.decls.foldl (fun n c => n + c.entry.refs.length + c.compiled.length + 1) 0

/-- What a declaration refers to only through declarations shown by name (`named`): the names that are reached from it by
passing through such ones alone. `none`: cannot be determined.

意味: 宣言が、名前だけを示す宣言だけを経て参照する、それ以外の宣言の名前。直接参照しているものは含めない。

例: 定義の中の場合分けのために Lean が作った宣言が使う、型 `Order` の等しさの判定。 -/
def throughOf (find : String → Option Decl) (named : String → Bool) (steps : Nat) (c : Decl) : Option (List String) :=
  let start := (stepsOf find c.entry.name).filter named
  (reach (fun n => some (if named n then stepsOf find n else [])) (steps + start.length) start []).map
    fun r => (r.map (·.1)).filter fun n => !named n && !c.entry.refs.contains n && n != c.entry.name

/-- One name after another from the references of a declaration, all of them of declarations shown by name only.

意味: 宣言 `c` の参照から始めて、名前だけを示す宣言だけを通って、その名前に届くこと。

例: 定義 `totalAmount` から、その中の場合分けを取り出した宣言に届く。 -/
inductive Passes (find : String → Option Decl) (named : String → Bool) (c : Decl) : String → Prop where
  | first {n : String} : n ∈ stepsOf find c.entry.name → named n = true → Passes find named c n
  | step {m n : String} : Passes find named c m → n ∈ stepsOf find m → named n = true → Passes find named c n

theorem throughOf_complete {find : String → Option Decl} {named : String → Bool} {steps : Nat} {c : Decl}
    {t : List String} (h : throughOf find named steps c = some t) {m n : String} (hm : Passes find named c m)
    (hn : n ∈ stepsOf find m) (hs : named n = false) (hr : n ∉ c.entry.refs) (hc : n ≠ c.entry.name) : n ∈ t := by
  simp only [throughOf, Option.map_eq_some_iff] at h
  obtain ⟨r, hr', rfl⟩ := h
  have cov := reach_covers _ _ _ _ hr'
  have next : ∀ {a b : String}, named a = true → (∃ z ∈ r, z.1 = a) → b ∈ stepsOf find a → ∃ z ∈ r, z.1 = b := by
    rintro a b ha ⟨z, hz, rfl⟩ hb
    have hd := cov.edges z hz
    simp only [ha, ↓reduceIte, Option.some.injEq] at hd
    exact cov.closed z hz b (hd ▸ hb)
  have at' : named m = true ∧ ∃ z ∈ r, z.1 = m := by
    clear hn
    induction hm with
    | first h1 h2 => exact ⟨h2, cov.roots _ (List.mem_filter.2 ⟨h1, h2⟩)⟩
    | step _ h1 h2 ih => exact ⟨h2, next ih.1 ih.2 h1⟩
  obtain ⟨z, hz, rfl⟩ := next at'.1 at'.2 hn
  exact List.mem_filter.2 ⟨List.mem_map.2 ⟨z, hz, rfl⟩, by simp [hs, hr, hc]⟩

/-! ### Who refers to a declaration -/

/-- For every name, the declarations not shown by name only that refer to it, directly or through such ones. -/
def users (x : Extraction) (named : String → Bool) (through : Decl → List String) : Std.HashMap String (List String) :=
  ((x.decls.filter fun c => !named c.entry.name).flatMap fun o =>
    (o.entry.refs ++ through o).eraseDups.map fun r => (r, o.entry.name)).foldl
    (fun m p => m.insert p.1 (p.2 :: m.getD p.1 [])) {}

/-- 題名: ある名前の参照元として挙がるのは、その名前を直接、または名前だけを示す宣言を経て参照する、名前だけではない宣言であり、それに限る

**Exactly the declarations that refer to a name are listed for it**, those shown by name only left out. -/
theorem mem_users (x : Extraction) (named : String → Bool) (through : Decl → List String) (k u : String) :
    u ∈ (users x named through).getD k [] ↔
      ∃ o ∈ x.decls, named o.entry.name = false ∧ o.entry.name = u ∧ (k ∈ o.entry.refs ∨ k ∈ through o) := by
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
    Prod.mk.injEq, List.mem_eraseDups, List.mem_append, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨o, ⟨ho, hp⟩, r, hr, rfl, rfl⟩
    exact ⟨o, ho, hp, rfl, hr⟩
  · rintro ⟨o, ho, hp, rfl, hr⟩
    exact ⟨o, ⟨ho, hp⟩, k, hr, rfl, rfl⟩

/-- The elements by key, each group in the order of the list. -/
def grouped {α : Type} (key : α → Option String) (l : List α) : Std.HashMap String (List α) :=
  l.foldr (fun a m => match key a with
    | some k => m.insert k (a :: m.getD k [])
    | none => m) {}

theorem grouped_getD {α : Type} (key : α → Option String) (l : List α) (k : String) :
    (grouped key l).getD k [] = l.filter fun a => key a == some k := by
  induction l with
  | nil => simp [grouped]
  | cons a l ih =>
    simp only [grouped, List.foldr_cons, List.filter_cons] at ih ⊢
    cases h : key a with
    | none => simpa using ih
    | some j =>
      by_cases hj : j = k
      · subst hj; simp [ih]
      · simp [Std.HashMap.getD_insert, hj, ih]

/-! ### What the requirements lead to -/

/-- One declaration leads to another: by a chain of references of any length, whoever made the declarations on the way;
and from what Lean set apart (`Decl.compiled`) to every definition it was set apart from. A declaration from outside is not followed.

意味: 宣言 `a` から、参照を 0 回以上たどって宣言 `b` に届くこと。途中の宣言は、Lean が作ったものでもよい。パッケージの宣言に届いたら、その先へは進まない。

例: 命題 `sales_total_nonneg` から、定義 `totalAmount` を経て、型 `Order` に届く。 -/
inductive Extraction.Leads (x : Extraction) (a : Decl) : Decl → Prop where
  | here : x.Leads a a
  | next {b c : Decl} : x.Leads a b → b.external = false → ∀ n ∈ b.entry.refs, x.find n = some c → x.Leads a c
  | made {b c : Decl} : x.Leads a b → ∀ n ∈ b.compiled, x.find n = some c → x.Leads a c

/-- 意味: 要件と、保証する内容の出発点。要件の一覧に挙げた文と前提、宣言した外部の処理の契約、契約と入力テーブルのスキーマを並べた定数の、名前の全体。プロジェクトの概要と要件のページが名前を挙げて開かせる宣言は、このどれかである。

例: 命題 `sales_total_nonneg`、前提 `ordersHaveKey`、契約 `churnPrediction`。 -/
def Extraction.starts (x : Extraction) : List String :=
  x.index.flatMap (·.allStatements) ++ x.contracts.list.map (·.name) ++ x.constants

/-- What has to be read for a declaration: what it refers to, the definition it is read off from, and the definitions it
is the compiled body of. (Of functions defined together, the compiled form of one refers to parts of another, or to a body
common to all, not to the function its source text names.) -/
def toRead (find : String → Option Decl) (n : String) : List String :=
  stepsOf find n ++ (((find n).bind (·.form)).map (·.2)).toList ++ ((find n).map (·.compiled)).getD []

/-- Everything the starting points lead to, by name. `none`: cannot be determined; then nothing is
taken to be out of reach. -/
def reachedOf (find : String → Option Decl) (x : Extraction) : Option (List (String × List String)) :=
  reach (fun n => some (toRead find n)) (x.steps + x.starts.length) x.starts []

theorem reached_leads (x : Extraction) (r : List (String × List String)) (h : reachedOf x.find x = some r)
    (n : String) (hn : n ∈ x.starts) (s c : Decl) (hs : x.find n = some s) (hl : x.Leads s c) :
    c.entry.name ∈ r.map (·.1) ∧ x.find c.entry.name = some c := by
  have hc := reach_covers _ _ _ _ h
  induction hl with
  | here =>
    obtain rfl := ((x.find_spec n).1 s hs).2
    obtain ⟨z, hz, e⟩ := hc.roots _ hn
    exact ⟨List.mem_map.2 ⟨z, hz, e⟩, hs⟩
  | next _ he k hk hf ih =>
    obtain ⟨hm, hb⟩ := ih
    obtain rfl := ((x.find_spec k).1 _ hf).2
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    have hd := hc.edges z hz
    rw [e] at hd
    simp only [toRead, stepsOf, hb, he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hd
    obtain ⟨w, hw, e'⟩ := hc.closed z hz _ (hd ▸ List.mem_append_left _ (List.mem_append_left _ hk))
    exact ⟨List.mem_map.2 ⟨w, hw, e'⟩, hf⟩
  | made _ k hk hf ih =>
    obtain ⟨hm, hb⟩ := ih
    obtain rfl := ((x.find_spec k).1 _ hf).2
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    have hd := hc.edges z hz
    rw [e] at hd
    simp only [toRead, hb, Option.some.injEq] at hd
    obtain ⟨w, hw, e'⟩ := hc.closed z hz _ (hd ▸ List.mem_append_right _ (by simpa using hk))
    exact ⟨List.mem_map.2 ⟨w, hw, e'⟩, hf⟩

/-! ## What is shown of a declaration -/

structure DeclView where
  decl : Decl
  /-- The logical structure of its type. -/
  signature : Node
  /-- The complete form of its type. -/
  typeForm : List Tok
  /-- The complete form of its body. -/
  valueForm : Option (List Tok)
  /-- Every name it refers to, with where the name leads. -/
  references : List (String × Option Digest)
  /-- What it refers to only through declarations shown by name (`throughOf`), with where the name leads; `none`: cannot be
  determined. -/
  through : Option (List (String × Option Digest))
  /-- Its dependencies; `none`: not available. -/
  dependencies : Option (List Digest)
  /-- The declarations that refer to it, by name (`users`). -/
  usedBy : List String
  /-- The declarations Lean generated for it. -/
  generated : List String
  deriving DecidableEq, Repr

/-- The content shown of a declaration. `find`: what a name leads to; `through`, `usedBy`, `generated`: what it
refers to through ones shown by name, who refers to it, what Lean generated for it. -/
def declView (find : String → Option Decl) (through : Option (List String)) (usedBy generated : List String) (c : Decl) :
    DeclView :=
  { decl := c
    signature := ofTm c.entry.type
    typeForm := c.entry.type.tokens
    valueForm := c.entry.value.map Tm.tokens
    references := refTargets find c
    through := through.map (·.map fun n => (n, (find n).map (·.digest)))
    dependencies := depsOf find c
    usedBy, generated }

/-- 題名: 内容まで示す宣言の表示は、抽出した宣言（原文・説明コメント・種類を含む）をそのまま持ち、完全形はその型と本体のもので、分けて示す構造は型をちょうど表す

**A declaration is shown as it is**: the extracted declaration is in its view unchanged —
source text and documentation comment as written, or none —, the complete forms are those of
its type and of its body, if it has one, and the structure of the type stands for exactly the type.
That the complete forms determine type and body is `declView_complete`. -/
theorem declView_faithful (find : String → Option Decl) (t : Option (List String)) (u g : List String) (c : Decl) :
    (declView find t u g c).decl = c ∧
    (declView find t u g c).typeForm = c.entry.type.tokens ∧
    (declView find t u g c).valueForm = c.entry.value.map Tm.tokens ∧
    (declView find t u g c).signature.toTm = c.entry.type :=
  ⟨rfl, rfl, rfl, toTm_ofTm _⟩

/-- 題名: 型と本体の完全形の表示が同じ 2 つの宣言は、型も本体も同じである

**The complete forms determine type and body**: two declarations shown with the same
complete forms have the same type and the same body. -/
theorem declView_complete (f g : String → Option Decl) (t s : Option (List String)) (u v k l : List String)
    (c d : Decl)
    (ht : (declView f t u k c).typeForm = (declView g s v l d).typeForm)
    (hv : (declView f t u k c).valueForm = (declView g s v l d).valueForm) :
    c.entry.type = d.entry.type ∧ c.entry.value = d.entry.value := by
  refine ⟨Tm.tokens_injective ht, ?_⟩
  simp only [declView] at hv
  cases h : c.entry.value <;> cases h' : d.entry.value <;> simp_all
  exact Tm.tokens_injective hv

/-- 題名: 宣言が参照するどの名前も、行き先の宣言の有無とともに参照の一覧に載る

**Every reference is listed**, with the declaration it leads to or with none. -/
theorem declView_references (find : String → Option Decl) (t : Option (List String)) (u g : List String)
    (c : Decl) (n : String) (hn : n ∈ c.entry.refs) :
    (n, (find n).map (·.digest)) ∈ (declView find t u g c).references :=
  List.mem_map.2 ⟨n, List.mem_eraseDups.2 hn, rfl⟩

/-! ### Content, texts, or the name

The catalog is made so that a person can compare the requirements with what they mean. What a starting point
(`Extraction.starts`) leads to is needed for that and is shown with its content, whoever made it. One exception: a declaration that
says no more than a fixed rule of Lean makes of a definition (`Form`) is named, with the rule and that definition, if the
definition is itself shown with its content and its source text, and if nobody wrote a place or a comment of its own for
it. A declaration no requirement leads to is shown with its texts — name, title, comment, place, source — if a person
wrote it, and named with its owner otherwise. There is no other rule: no number and no list of names. -/

/-- Why a declaration is shown by its name only. -/
inductive Reason where
  /-- No requirement leads to it; Lean generated it for `owner`. -/
  | apart (owner : String)
  /-- It is what the rule `form` makes of `source`, which is shown with its content. -/
  | readOff (form : Form) (source : String)
  deriving DecidableEq, Repr

/-- 意味: 宣言 1 つについてカタログが示すもの。内容まで示すか、人の書いた文（名前、題名、説明、場所、原文）を示すか、名前と元の宣言を示すかの、いずれか。

例: 命題 `sales_total_nonneg` は内容まで、どの要件からも参照されない補助定理は文だけ、定義 `totalAmount` に書かれた場合分けを Lean が取り出したものは名前だけ。 -/
inductive Shown where
  /-- With its content. -/
  | content (v : DeclView)
  /-- With the texts a person wrote; `generated`: what Lean generated for it. -/
  | texts (c : Decl) (generated : List String)
  /-- By name, with the reason and the declaration to read. -/
  | named (c : Decl) (reason : Reason)
  deriving DecidableEq, Repr

/-- 意味: その表示が、どの宣言のものか。 -/
def Shown.decl : Shown → Decl
  | .content v => v.decl
  | .texts c _ => c
  | .named c _ => c

/-- What the display of declarations is computed from. -/
structure Relations where
  find : String → Option Decl
  /-- The starting points lead to that name, or whether they do cannot be determined. -/
  reached : String → Bool
  listed : String → Bool
  named : String → Bool
  through : Decl → Option (List String)
  usedBy : String → List String
  generatedFor : String → List String

/-- What a declaration is read off from, if it needs no content of its own: the rule and the definition. The definition is
one the requirements lead to, no rule makes it from another one, and its source text is there. -/
def readOff (find : String → Option Decl) (reached listed : String → Bool) (c : Decl) : Option (Form × String) :=
  if listed c.entry.name || c.parent.isNone || c.entry.doc.isSome then none
  else match c.form with
    | none => none
    | some (f, s) => match find s with
      | some o => if reached s && o.form.isNone && o.entry.source.isSome then some (f, s) else none
      | none => none

/-- Why a declaration is shown by name only, if it is. -/
def reasonOf (find : String → Option Decl) (reached listed : String → Bool) (c : Decl) : Option Reason :=
  if listed c.entry.name then none
  else if reached c.entry.name then (readOff find reached listed c).map fun p => .readOff p.1 p.2
  else c.parent.map .apart

def relationsOf (x : Extraction) : Relations :=
  let names := nameTable x
  let find := fun n => names[n]?
  let steps := x.steps
  let below := (reachedOf find x).map fun r => Std.HashSet.ofList (r.map (·.1))
  let given := Std.HashSet.ofList x.starts
  let listed := fun n => given.contains n
  let reached := fun n => match below with
    | some s => s.contains n
    | none => true
  let apart := Std.HashSet.ofList ((x.decls.filter fun c => (reasonOf find reached listed c).isSome).map (·.entry.name))
  let named := fun n => apart.contains n
  let through := throughOf find named steps
  let us := users x named fun c => (through c).getD []
  let made := grouped (·.parent) x.decls
  { find, reached, listed, named, through
    usedBy := fun n => us.getD n []
    generatedFor := fun n => (made.getD n []).map (·.entry.name) }

/-- 意味: 宣言 `c` の内容の表示。 -/
def Relations.view (r : Relations) (c : Decl) : DeclView :=
  declView r.find (r.through c) (r.usedBy c.entry.name) (r.generatedFor c.entry.name) c

/-- 意味: 宣言 `c` について示すもの。要件の一覧に挙げた文と前提、宣言した契約とスキーマ、そこから届く宣言は、だれが作ったかによらず、内容まで示す。ただし、内容まで示す別の定義から、決まった形で読み取れるものは、名前と、その形と、読むべき定義を示す。どの要件からも届かない宣言は、人の書いたものなら文を、Lean が作ったものなら名前と元の宣言を示す。 -/
def Relations.show (r : Relations) (c : Decl) : Shown :=
  match reasonOf r.find r.reached r.listed c with
  | some why => .named c why
  | none =>
    if r.listed c.entry.name || r.reached c.entry.name then .content (r.view c)
    else .texts c (r.generatedFor c.entry.name)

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
  /-- The index names a statement — of the requirement or of one of its conditions — or an
  assumption that was not extracted. -/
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
    (i.allStatements.filter fun n => (find n).isNone).map fun n => .missingStatement i.id n) ++
  ((x.decls.filter fun c => !c.external && !x.modules.any (·.name == c.module)).map
    fun c => .noModule c.entry.name)

/-- 題名: 抽出器の報告、外部でない宣言からの行き先の無い参照、依存が入手できない宣言、要件か条件が挙げているのに抽出されなかった文と前提は、すべて診断に載る

**Whatever cannot be shown is listed**: every problem the extractor reported, every
reference that leads nowhere (of a declaration whose references are followed), every
declaration without available dependencies, and every statement of the index that was
not extracted, whether the requirement names it or only one of its conditions, and every such assumption. -/
theorem diagnostics_complete (find : String → Option Decl) (x : Extraction) :
    (∀ p ∈ x.problems, .reported p ∈ diagnostics find x) ∧
    (∀ c ∈ x.decls, c.external = false → ∀ n ∈ c.entry.refs, find n = none →
      .unresolved c.entry.name n ∈ diagnostics find x) ∧
    (∀ c ∈ x.decls, depsOf find c = none → .noDependencies c.entry.name ∈ diagnostics find x) ∧
    (∀ i ∈ x.index, ∀ n, (n ∈ i.statements ∨ (∃ p ∈ i.parts, n ∈ p.statements) ∨
        n ∈ i.premises) → find n = none → .missingStatement i.id n ∈ diagnostics find x) := by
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
    refine Or.inl (Or.inr ⟨i, hi, n, ⟨?_, by simp [hf]⟩, rfl⟩)
    simpa [IndexItem.allStatements, or_assoc] using hn

/-! ## Changes of wording -/

/-- A declaration whose content is the same in both extractions while its source text or
its documentation comment differs: a change of wording, not of content. -/
structure TextChange where
  name : String
  source : Bool
  doc : Bool
  /-- The source texts differ in white space only (`sameButSpace`). -/
  spaceOnly : Bool
  /-- The human titles differ (`Describe.Doc.title?`): a change the review of a requirement
  must see, although it changes no content. -/
  title : Bool := false
  deriving DecidableEq, Repr

/-- The human title of an entry, from its documentation comment (`Describe.Doc.title?`). -/
def Entry.title (e : Entry) : Option String := e.doc.bind Describe.Doc.title?

/-- Two texts are the same once all white space is taken out. -/
def sameButSpace (a b : String) : Bool :=
  a.toList.filter (!·.isWhitespace) == b.toList.filter (!·.isWhitespace)

def textChanges (old new : Extraction) : List TextChange :=
  new.decls.filterMap fun c =>
    match old.find c.entry.name with
    | some o =>
      -- the source text of a package is shown where it can be read and is no text of this project
      let source := !c.external && o.entry.source != c.entry.source
      if o.digest == c.digest && (source || o.entry.doc != c.entry.doc) then
        some ⟨c.entry.name, source, o.entry.doc != c.entry.doc,
          source &&
            sameButSpace (o.entry.source.getD "") (c.entry.source.getD ""),
          o.entry.title != c.entry.title⟩
      else none
    | none => none

/-- 題名: 文言の変更として挙がるのは、両方の抽出で内容の識別値が同じ宣言だけである

A change of wording is listed only for a declaration whose content identity is the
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

/-- 題名: 新しい抽出のどの宣言も、追加、変更、または古い方の同じ名前の宣言と同じ内容の、いずれかである

**Every declaration of the new extraction is accounted for**: added, changed, or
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

/-! ### What changed of a declaration

For a declaration whose content differs, the parts that differ are named. The parts are
those of `telescope`, taken of the term that says what the declaration means
(`Entry.term`): the statement of a theorem, the body of a definition — so that for a
requirement written as a definition of a proposition, a changed premise is told from a
changed conclusion. This compares what is written after elaboration. **It decides
nothing about meaning**: two statements that differ may be equivalent, and that is
established only by a proof. -/

inductive DeclChange where
  | kind
  /-- One has a body and the other has none. -/
  | body
  /-- The type of a definition (its statement is its body). -/
  | signature
  /-- The quantified variables of the statement. -/
  | variables
  | premises
  /-- The conclusion; of a definition that is not a proposition with leading
  quantifiers: its whole body. -/
  | conclusion
  /-- The conclusions could not be compared: the two statements have different numbers of
  variables and premises, and the variables the conclusion mentions could not be matched
  by name. Neither "the same" nor "different" is claimed. -/
  | conclusionUnconfirmed
  /-- Variables and premises are the same ones, in another order. -/
  | arrangement
  /-- The constructors of an inductive type. -/
  | members
  /-- The human title (`Entry.title`). Not a change of content: named beside the changes of
  content of a declaration whose content changed too (a title alone that changed is a change of
  wording, `TextChange.title`). Never produced by `declChangeKinds`. -/
  | title
  deriving DecidableEq, Repr

def Binder.isHyp : Binder → Bool
  | .hyp .. => true
  | .var .. => false

/-! ### Comparing conclusions under different variables and premises

A variable is referred to by its position: the number of binders between the mention and
its binder. When a premise is added or removed, every position behind it shifts, and two
conclusions that read the same are different terms. So, when the two statements have
different numbers of variables and premises, the variables are first matched **by
name**, the positions in the old conclusion are rewritten to those of the new statement,
and then the conclusions are compared. If a variable the conclusion mentions has no
unique counterpart, nothing is claimed (`conclusionUnconfirmed`). -/

/-- The position (from the outside) of the only quantified variable with this name. -/
def binderPos (bs : List Binder) (x : String) : Option Nat :=
  match (bs.zipIdx.filter fun (b, _) => match b with
      | .var y .. => y == x
      | .hyp .. => false).map (·.2) with
  | [i] => some i
  | _ => none

/-- Where the variable at position `i` of the old statement is in the new one. -/
def remap (ob nb : List Binder) (i : Nat) : Option Nat :=
  if i < ob.length then
    match ob[ob.length - 1 - i]? with
    | some (.var x ..) =>
      match binderPos ob x, binderPos nb x with
      | some _, some q => some (nb.length - 1 - q)
      | _, _ => none
    | _ => none
  else none

/-- Rewrite the positions that point outside the node (`d`: binders passed inside it). -/
def reindex (f : Nat → Option Nat) (d : Nat) : Node → Option Node
  | .var i n => if i < d then some (.var i n) else (f (i - d)).map fun j => .var (j + d) n
  | .ref n ls => some (.ref n ls)
  | .lit l => some (.lit l)
  | .sort l => some (.sort l)
  | .app a b => do some (.app (← reindex f d a) (← reindex f d b))
  | .lam x k ty b => do some (.lam x k (← reindex f d ty) (← reindex f (d + 1) b))
  | .all x k p ty b => do some (.all x k p (← reindex f d ty) (← reindex f (d + 1) b))
  | .imp x k a b => do some (.imp x k (← reindex f d a) (← reindex f (d + 1) b))
  | .fn x k a b => do some (.fn x k (← reindex f d a) (← reindex f (d + 1) b))
  | .bind x ty v b nd =>
    do some (.bind x (← reindex f d ty) (← reindex f d v) (← reindex f (d + 1) b) nd)
  | .proj s i e => do some (.proj s i (← reindex f d e))
  | .mdata t e => do some (.mdata t (← reindex f d e))
  | .ex ls x k ty b => do some (.ex ls x k (← reindex f d ty) (← reindex f (d + 1) b))
  | .and a b => do some (.and (← reindex f d a) (← reindex f d b))
  | .or a b => do some (.or (← reindex f d a) (← reindex f d b))
  | .not a => do some (.not (← reindex f d a))
  | .iff a b => do some (.iff (← reindex f d a) (← reindex f d b))
  | .eq ls ty a b => do some (.eq ls (← reindex f d ty) (← reindex f d a) (← reindex f d b))
  | .ne ls ty a b => do some (.ne ls (← reindex f d ty) (← reindex f d a) (← reindex f d b))
  | .rel op ls ty i a b =>
    do some (.rel op ls (← reindex f d ty) (← reindex f d i) (← reindex f d a) (← reindex f d b))
  | .ite ls ty c i t e =>
    do some (.ite ls (← reindex f d ty) (← reindex f d c) (← reindex f d i) (← reindex f d t)
      (← reindex f d e))
  | .verbatim t => some (.verbatim t)

/-- How the conclusions of two statements compare. With the same number of variables and
premises the positions mean the same, and the conclusions are compared as they are. -/
def conclusionChange (a b : List Binder × Node) : List DeclChange :=
  if a.1.length = b.1.length then (if a.2 = b.2 then [] else [.conclusion])
  else
    match reindex (remap a.1 b.1) 0 a.2 with
    | some c => if c = b.2 then [] else [.conclusion]
    | none => [.conclusionUnconfirmed]

/-- 題名: 結論が比較未確認とされたなら、二つの文の変数と前提の数は異なる

"Not compared" is said only where positions do not mean the same. -/
theorem conclusionUnconfirmed_only_shifted (a b : List Binder × Node)
    (h : DeclChange.conclusionUnconfirmed ∈ conclusionChange a b) : a.1.length ≠ b.1.length := by
  intro e
  simp only [conclusionChange, e, ↓reduceIte] at h
  split at h <;> simp at h

/-- 題名: 変数と前提が同じ二つの文で結論の変化が挙がらなければ、結論は同じである

With the same variables and premises, no named change of the conclusion means the
same conclusion. -/
theorem conclusionChange_nil (a b : List Binder × Node) (hb : a.1 = b.1)
    (h : conclusionChange a b = []) : a.2 = b.2 := by
  simp only [conclusionChange, hb, ↓reduceIte] at h
  by_cases e : a.2 = b.2
  · exact e
  · simp [e] at h

def declChangeKinds (o n : Entry) : List DeclChange :=
  let a := telescope (ofTm o.term)
  let b := telescope (ofTm n.term)
  (if o.kind = n.kind then [] else [.kind]) ++
  (if o.value.isSome = n.value.isSome then [] else [.body]) ++
  (if o.value.isSome = true ∧ o.type ≠ n.type then [.signature] else []) ++
  (if a.1.filter (!·.isHyp) = b.1.filter (!·.isHyp) then [] else [.variables]) ++
  (if a.1.filter (·.isHyp) = b.1.filter (·.isHyp) then [] else [.premises]) ++
  conclusionChange a b ++
  (if a.1 = b.1 then [] else
    if a.1.filter (!·.isHyp) = b.1.filter (!·.isHyp) ∧ a.1.filter (·.isHyp) = b.1.filter (·.isHyp)
    then [.arrangement] else []) ++
  (if o.members = n.members then [] else [.members])

/-- 題名: 宣言の変化の種類が一つも挙がらなければ、種類・型・本体・メンバーはすべて同じである

**Nothing named means the same content**: kind, type, body and members agree. -/
theorem declChangeKinds_nil (o n : Entry) (h : declChangeKinds o n = []) :
    o.kind = n.kind ∧ o.type = n.type ∧ o.value = n.value ∧ o.members = n.members := by
  simp only [declChangeKinds, List.append_eq_nil_iff, ite_eq_left_iff, ite_eq_right_iff,
    reduceCtorEq, imp_false, Decidable.not_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, hs⟩, hsig⟩, hv⟩, hp⟩, hc⟩, ha⟩, hm⟩ := h
  have h1 : (telescope (ofTm o.term)).1 = (telescope (ofTm n.term)).1 := by
    by_cases e : (telescope (ofTm o.term)).1 = (telescope (ofTm n.term)).1
    · exact e
    · have := ha e
      simp [hv, hp] at this
  have ht : o.term = n.term := by
    apply ofTm_injective
    rw [← close_telescope (ofTm o.term), ← close_telescope (ofTm n.term), h1,
      conclusionChange_nil _ _ h1 hc]
  refine ⟨hk, ?_, ?_, hm⟩
  all_goals
    unfold Entry.term at ht
    cases ho : o.value <;> cases hn : n.value <;> simp_all

/-! ### A path of references

The traversal that finds what a requirement transitively depends on says **that** it
depends on a declaration. To show **how**, a path is given: a list of declarations, each
of which refers to the next. A path is found by a search outside this specification and
is shown only if it passes this check. A path is a statement about references; it is
not a claim that a change at its end has an effect at its start. -/

/-- Each declaration of the list refers to the next one. -/
def isChain (refs : String → List String) : List String → Bool
  | a :: b :: rest => (refs a).contains b && isChain refs (b :: rest)
  | _ => true

/-- 題名: 参照の経路の検査に通った並びでは、先頭の宣言は次の宣言を参照し、残りの並びも検査に通る -/
theorem isChain_cons (refs : String → List String) (a b : String) (rest : List String)
    (h : isChain refs (a :: b :: rest) = true) : b ∈ refs a ∧ isChain refs (b :: rest) = true := by
  simpa [isChain] using h

/-! ## The display model -/

/-- 意味: モジュール 1 つと、そのモジュールに属する宣言の表示の一覧。

例: モジュール `Sales.Spec` と、その中の宣言 20 件の表示。 -/
structure ModuleView where
  module : Module
  /-- 意味: そのモジュールに属する宣言それぞれについて示すもの。 -/
  decls : List Shown
  deriving DecidableEq, Repr

structure Display where
  catalog : Catalog
  /-- 意味: 抽出されたモジュールごとの、宣言の表示の一覧。 -/
  modules : List ModuleView
  /-- Declarations that belong to no extracted module.

  意味: 抽出されたどのモジュールにも属さない宣言の表示。黙って落とさず、ここに示す。 -/
  unplaced : List Shown
  diagnostics : List Diagnostic
  /-- Changes of wording against the second extraction, if one was given. -/
  textChanges : List TextChange
  /-- Changes of declarations against the second extraction, if one was given. -/
  declChanges : Option DeclChanges
  /-- Structural problems of the outline of purposes and of the filing of requirements. -/
  outline : List OutlineProblem
  /-- Listed requirements no goal refers to (meaningful if there are goals). -/
  unlinked : List GeneralItem
  /-- Goals without requirement and without a goal below them. -/
  bareGoals : List Purpose
  /-- Added, removed and changed listed requirements, if a second extraction was given. -/
  itemDelta : Option ItemDelta
  /-- How the declared input schemas differ, if a second extraction was given. -/
  schemas : Option Schema.Comparison := none
  /-- How the declared contracts of external processing differ, if a second extraction was given. -/
  contracts : Option DeclaredContracts.Comparison := none
  /-- For every changed declaration, what differs, if a second extraction was given. -/
  declKinds : List (String × List DeclChange)
  deriving DecidableEq, Repr

/-- **The display model**: the catalog of the project, every declaration by module, and
what could not be shown. `baseline`: a second extraction to compare with, if one was
named.

意味: 抽出結果から、閲覧画面に渡す表示モデルを作る。プロジェクトのカタログ、モジュールごとの宣言、表示できなかったものの診断、目的の構成の問題、基準となる 2 つ目の抽出結果が指定されたときの違いからなる。

例: 現在の仕様の抽出結果だけ（基準なし）から作った表示モデル。 -/
def display (limit : Nat) (x : Extraction) (baseline : Option Extraction) : Display :=
  let names := nameTable x
  let find := fun n => names[n]?
  let relations := relationsOf x
  let view := relations.show
  { catalog := catalog limit (projectOf x) (baseline.map projectOf)
    modules := x.modules.map fun m => ⟨m, (x.decls.filter fun c => c.module == m.name).map view⟩
    unplaced := (x.decls.filter fun c => !x.modules.any (·.name == c.module)).map view
    diagnostics := diagnostics find x
    textChanges := (baseline.map fun b => textChanges b x).getD []
    declChanges := baseline.map fun b => declChanges b x
    outline := outlineProblems (projectOf x)
    unlinked := unlinked (projectOf x)
    bareGoals := bareGoals (projectOf x)
    itemDelta := baseline.map fun b =>
      requirementDelta (projectOf b).general (projectOf x).general
    schemas := baseline.map fun b => Schema.compare b.schemas x.schemas
    contracts := baseline.map fun b => DeclaredContracts.compare b.contracts x.contracts
    declKinds := (baseline.map fun b => x.decls.filterMap fun c =>
      match b.find c.entry.name with
      | some o => if o.digest != c.digest then some (c.entry.name, declChangeKinds o.entry c.entry ++
            (if o.entry.title != c.entry.title then [.title] else []))
          else none
      | none => none).getD [] }

/-- Two elements of a list with the same value under `f` are the same one, if no value occurs
twice. -/
theorem nodup_map_inj {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, h, _, _, _ => nomatch h
  | x :: l, hnd, a, ha, b, hb, hab => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb', hab.symm⟩) hnd.1
    · exact absurd (List.mem_map.2 ⟨a, ha', hab⟩) hnd.1
    · exact nodup_map_inj f l hnd.2 a ha' b hb' hab

/-- What the display model shows of a declaration as its content.

意味: 抽出結果 `x` の中の宣言 `c` について、内容まで示すときに示すもの。名前の参照先は同名の最初の宣言とし、その宣言を参照している宣言の一覧などを添える。

例: 定理 `sales_total_nonneg` の構造、完全形、参照先、それを使っている宣言の一覧。 -/
def Extraction.view (x : Extraction) (c : Decl) : DeclView := (relationsOf x).view c

/-- 意味: 抽出結果 `x` の中の宣言 `c` について、表示モデルが示すもの。内容、人の書いた文、名前と元の宣言のいずれか。

例: どの要件からも参照されない補助定理なら、その題名、説明、場所、原文。 -/
def Extraction.shown (x : Extraction) (c : Decl) : Shown := (relationsOf x).show c

/-- 意味: 宣言 `c` の表示 `s` が、表示モデル `d` の、どこかのモジュールの中か、どのモジュールにも属さないものの中にあること。 -/
def Display.Has (d : Display) (s : Shown) : Prop := (∃ m ∈ d.modules, s ∈ m.decls) ∨ s ∈ d.unplaced

theorem display_has (limit : Nat) (x : Extraction) (b : Option Extraction) (c : Decl) (hc : c ∈ x.decls) :
    (display limit x b).Has (x.shown c) := by
  simp only [display, Display.Has]
  by_cases h : x.modules.any (·.name == c.module) = true
  · obtain ⟨m, hm, hn⟩ := List.any_eq_true.1 h
    refine Or.inl ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, List.mem_map.2 ⟨c, ?_, rfl⟩⟩
    simp only [List.mem_filter]
    simp only [beq_iff_eq] at hn ⊢
    exact ⟨hc, hn.symm⟩
  · refine Or.inr (List.mem_map.2 ⟨c, ?_, rfl⟩)
    simp only [List.mem_filter]
    exact ⟨hc, by simpa using h⟩

/-- 意味: 宣言 `c` を名前だけで示してよい理由が、実際にあること。`c` は決まった形で定義 `o` から読み取れるものであり、`o` は、内容と原文まで、この表示の中で示されている。

例: 構造体 `Order` のフィールドの取り出しと、`Order` の定義。 -/
def Display.ReadOff (d : Display) (x : Extraction) (c : Decl) (f : Form) (o : Decl) : Prop :=
  x.shown c = .named c (.readOff f o.entry.name) ∧ c.form = some (f, o.entry.name) ∧ x.find o.entry.name = some o ∧
    o.entry.source.isSome = true ∧ x.shown o = .content (x.view o) ∧ d.Has (.content (x.view o)) ∧
    c.parent.isSome = true ∧ c.entry.doc = none

theorem readOff_spec {x : Extraction} {limit : Nat} {b : Option Extraction} {c : Decl} {f : Form} {s : String}
    (hl : (relationsOf x).listed c.entry.name = false) (hr : (relationsOf x).reached c.entry.name = true)
    (h : readOff (relationsOf x).find (relationsOf x).reached (relationsOf x).listed c = some (f, s)) :
    ∃ o, (display limit x b).ReadOff x c f o := by
  have h0 := h
  unfold readOff at h
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i f' s' hform
  split at h
  · rename_i o ho
    split at h
    · rename_i hg
      cases h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
      have ho' : x.find s = some o := by simpa [relationsOf, find_eq] using ho
      obtain ⟨hm, rfl⟩ := (x.find_spec s).1 o ho'
      have hs : x.shown o = .content (x.view o) := by
        have hn : readOff (relationsOf x).find (relationsOf x).reached (relationsOf x).listed o = none := by
          simp [readOff, hg.1.2]
        simp only [Extraction.shown, Relations.show, Extraction.view, reasonOf, hg.1.1, hn, Bool.or_true, ↓reduceIte,
          Option.map_none, ite_self]
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at hc
      refine ⟨o, ?_, hform, ho', hg.2, hs, hs ▸ display_has limit x b o hm, ?_, hc.2⟩
      · simp only [Extraction.shown, Relations.show, reasonOf, hl, hr, h0, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      · exact Option.isSome_iff_ne_none.2 hc.1.2
    · cases h
  · cases h

/-- 題名: 抽出されたどの宣言も、内容まで示されるか、要件から届かないものとして文か名前が示されるか、内容まで示された定義から読み取れるものとして名前が示される

**No extracted declaration is left out in silence**: every one is in its module, or among those that
belong to no extracted module — with its content; or, if no requirement leads to it, with the texts a person wrote or by
its name with the declaration it was generated for, which lists it; or by its name with the rule by which it is read off
from a definition that is itself shown with content and source text.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `x` — 表示する対象の抽出結果。例: 現在の仕様の抽出結果
* `b` — 比較の相手として指定された 2 つ目の抽出結果（指定が無ければ「無し」）。例: 以前の時点の仕様の抽出結果
* `c` — 抽出された宣言。例: 定理 `sales_total_nonneg`
* `p` — Lean がその宣言を作った、元の宣言の名前。例: `Sales.totalAmount`
* `f` — 読み取り方の決まった形。例: フィールドの取り出し
* `o` — 読むべき定義。例: 構造体 `Sales.Order` -/
theorem display_complete (limit : Nat) (x : Extraction) (b : Option Extraction) (c : Decl)
    (hc : c ∈ x.decls) :
    (display limit x b).Has (x.shown c) ∧
      (x.shown c = .content (x.view c) ∨
        ((relationsOf x).reached c.entry.name = false ∧
          ((c.parent = none ∧ x.shown c = .texts c ((relationsOf x).generatedFor c.entry.name)) ∨
            ∃ p, c.parent = some p ∧ x.shown c = .named c (.apart p) ∧ c.entry.name ∈ (relationsOf x).generatedFor p)) ∨
        ∃ f o, (display limit x b).ReadOff x c f o) := by
  refine ⟨display_has limit x b c hc, ?_⟩
  cases hl : (relationsOf x).listed c.entry.name with
  | true => exact Or.inl (by simp [Extraction.shown, Relations.show, Extraction.view, reasonOf, hl])
  | false =>
    cases hr : (relationsOf x).reached c.entry.name with
    | true =>
      cases h : readOff (relationsOf x).find (relationsOf x).reached (relationsOf x).listed c with
      | none => exact Or.inl (by simp [Extraction.shown, Relations.show, Extraction.view, reasonOf, hl, hr, h])
      | some p =>
        obtain ⟨o, ho⟩ := readOff_spec (limit := limit) (b := b) hl hr h
        exact Or.inr (Or.inr ⟨p.1, o, ho⟩)
    | false =>
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      cases h : c.parent with
      | none => exact Or.inl ⟨rfl, by simp [Extraction.shown, Relations.show, reasonOf, hl, hr, h]⟩
      | some p =>
        refine Or.inr ⟨p, rfl, by simp [Extraction.shown, Relations.show, reasonOf, hl, hr, h], ?_⟩
        simp only [relationsOf, grouped_getD, List.mem_map, List.mem_filter]
        exact ⟨c, ⟨hc, by simp [h]⟩, rfl⟩

/-- 題名: 要件の文と前提、宣言した契約とスキーマ、そこから参照をたどって届く宣言は、パッケージの中に入らない限り、Lean が作ったものも含めてすべて、内容まで示されるか、内容まで示された定義から決まった形で読み取れる

**Nothing a requirement rests on is shown without its content**: the starting points, and every declaration to which they
lead (`Leads`), by references of any depth and whoever made it. References are followed up to the first declaration of a
package the project requires; that one is shown, what it refers to itself need not be in the catalog. The one exception
is named with its rule and with the definition it is read off from, which is shown with its content and its source text;
it is no starting point, it was made for another declaration, and nobody wrote a comment for it.

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `x` — 表示する対象の抽出結果。例: 現在の仕様の抽出結果
* `b` — 比較の相手として指定された 2 つ目の抽出結果（指定が無ければ「無し」）。例: 以前の時点の仕様の抽出結果
* `n` — 要件か条件が挙げる文、前提、契約の名前か、契約やスキーマを並べた定数の名前。例: `Sales.sales_total_nonneg`
* `s` — その名前の宣言。例: 定理 `sales_total_nonneg`
* `c` — そこから届く宣言。例: 定義 `Sales.totalAmount`
* `f` — 読み取り方の決まった形。例: フィールドの取り出し
* `o` — 読むべき定義。例: 構造体 `Sales.Order` -/
theorem display_reached (limit : Nat) (x : Extraction) (b : Option Extraction)
    (n : String) (hn : n ∈ x.starts) (s c : Decl) (hs : x.find n = some s) (hl : x.Leads s c) :
    (display limit x b).Has (.content (x.view c)) ∨
      (c ≠ s ∧ c.parent.isSome = true ∧ ∃ f o, (display limit x b).ReadOff x c f o) := by
  have hfind : x.find c.entry.name = some c := by
    cases hl with
    | here => obtain rfl := ((x.find_spec n).1 s hs).2; exact hs
    | next _ _ k _ hf => obtain rfl := ((x.find_spec k).1 _ hf).2; exact hf
    | made _ k _ hf => obtain rfl := ((x.find_spec k).1 _ hf).2; exact hf
  have hc : c ∈ x.decls := ((x.find_spec _).1 c hfind).1
  have hr : (relationsOf x).reached c.entry.name = true := by
    simp only [relationsOf, find_eq]
    cases hr : reachedOf x.find x with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_true_eq]
      exact (reached_leads x r hr n hn s c hs hl).1
  obtain ⟨hh, h | ⟨h, _⟩ | ⟨f, o, h⟩⟩ := display_complete limit x b c hc
  · exact Or.inl (h ▸ hh)
  · rw [hr] at h; cases h
  · refine Or.inr ⟨?_, h.2.2.2.2.2.2.1, f, o, h⟩
    rintro rfl
    obtain rfl := ((x.find_spec n).1 c hs).2
    have hg : (relationsOf x).listed c.entry.name = true := by simpa [relationsOf] using hn
    have := h.1
    simp [Extraction.shown, Relations.show, reasonOf, hg] at this

/-- 題名: 宣言の表示では、参照する名前のそれぞれに、その名前を持つ宣言か、無いことが付き、名前の重なりが無ければ、行き先はその名前のただ 1 つの宣言である

**文が参照する名前は、行き先が分かってもいなくても、すべて載る。** 行き先があるのは、その名前の宣言が
抽出されているときで、無いと示すのは、その名前の宣言が 1 つも抽出されていないときである。抽出した宣言の
名前が重ならなければ（Lean の環境では重ならない）、行き先はその名前のただ 1 つの宣言である。

変数:
* `x` — 抽出結果。例: 現在の仕様の抽出結果
* `c` — 参照元の宣言。例: 定理 `sales_total_nonneg`
* `n` — 参照する名前。例: `Sales.totalAmount`
* `o` — その名前を持つ宣言。例: 定義 `Sales.totalAmount`
* `y` — その名前を持つ任意の宣言。例: 定義 `Sales.totalAmount` -/
theorem view_references (x : Extraction) (c : Decl) (n : String) (hn : n ∈ c.entry.refs) :
    ((∃ o ∈ x.decls, o.entry.name = n ∧ (n, some o.digest) ∈ (x.view c).references ∧
        ((x.decls.map (·.entry.name)).Nodup → ∀ y ∈ x.decls, y.entry.name = n → y = o)) ∨
      ((∀ o ∈ x.decls, o.entry.name ≠ n) ∧ (n, none) ∈ (x.view c).references)) := by
  have hr : (n, (x.find n).map (·.digest)) ∈ (x.view c).references :=
    by
    have e : (relationsOf x).find = x.find := by funext k; simp [relationsOf, find_eq]
    rw [← e]
    exact declView_references _ _ _ _ c n hn
  cases h : x.find n with
  | none => exact Or.inr ⟨((x.find_spec n).2).1 h, by simpa [h] using hr⟩
  | some o =>
    obtain ⟨ho, hname⟩ := (x.find_spec n).1 o h
    refine Or.inl ⟨o, ho, hname, by simpa [h] using hr, fun hnd o' ho' hn' => ?_⟩
    exact nodup_map_inj (·.entry.name) x.decls hnd o' ho' o ho (hn'.trans hname.symm)

/-- 題名: 名前だけを示す宣言を通して参照している宣言は、直接参照しているものを除いて、参照元の宣言にすべて挙がるか、すべてはたどれなかったと示される

**No step is lost behind a name**: what a declaration refers to by way of declarations that are shown by their name only
is listed with it, unless it is among its own references; or it is said that this cannot be determined.

変数:
* `x` — 抽出結果。例: 現在の仕様の抽出結果
* `c` — 参照元の宣言。例: 定義 `Sales.totalAmount`
* `m` — 途中にある、名前だけを示す宣言の名前。例: `totalAmount` の中の場合分けを取り出した宣言の名前
* `n` — その先で参照されている名前。例: `Sales.Order` -/
theorem view_through (x : Extraction) (c : Decl) (m n : String) (hm : Passes x.find (relationsOf x).named c m)
    (hn : n ∈ stepsOf x.find m) (hs : (relationsOf x).named n = false) (hc : n ≠ c.entry.name) :
    (x.view c).through = none ∨ n ∈ c.entry.refs ∨
      ∃ t, (x.view c).through = some t ∧ (n, (x.find n).map (·.digest)) ∈ t := by
  have e : (relationsOf x).find = x.find := by funext k; simp [relationsOf, find_eq]
  have ht : (relationsOf x).through c = throughOf x.find (relationsOf x).named x.steps c := by
    simp only [relationsOf, find_eq]
  by_cases hr : n ∈ c.entry.refs
  · exact Or.inr (Or.inl hr)
  cases h : (relationsOf x).through c with
  | none => exact Or.inl (by simp [Extraction.view, Relations.view, declView, h])
  | some t =>
    refine Or.inr (Or.inr ⟨t.map fun k => (k, (x.find k).map (·.digest)), ?_, ?_⟩)
    · simp [Extraction.view, Relations.view, declView, h, e]
    · exact List.mem_map.2 ⟨n, throughOf_complete (ht ▸ h) hm hn hs hr hc, rfl⟩

/-- 題名: 表示モデルの診断は、抽出結果から求めた、表示できないものの一覧そのものである

What cannot be shown is listed in the display model (`diagnostics_complete`). -/
theorem display_diagnostics (limit : Nat) (x : Extraction) (b : Option Extraction) :
    (display limit x b).diagnostics = diagnostics x.find x := by
  simp only [display, find_eq]

/-- 題名: 要件のページの一覧は、索引の要件を、書かれた順に、1 件につき 1 ページ、過不足なく持ち、索引と抽出した宣言だけで決まる

**要件の一覧に漏れも余分も無い。** ページの中身は、索引の要件と、抽出した宣言（とその依存）だけで決まる。
比較の相手を指定しても、一覧もページも変わらない。検証の結果と実装の指定は、この関数の入力に無い。

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `x` — 表示する対象の抽出結果。例: 現在の仕様の抽出結果
* `b` — 比較の相手として指定された 2 つ目の抽出結果（指定が無ければ「無し」）。例: 以前の時点の仕様の抽出結果
* `i` — 索引に挙げた要件。例: `REQ-12` -/
theorem display_pages (limit : Nat) (x : Extraction) (b : Option Extraction) :
    (display limit x b).catalog.general = x.index.map fun i =>
      { item := generalOf x.find i
        statements := (generalOf x.find i).statements.map (statementView (projectOf x)) } := by
  simp [display, catalog, projectOf_general, Function.comp_def]

/-- 題名: 要件のページが挙げる文は、索引の要件が挙げる名前で引けた宣言だけであり、引けなかった名前の代わりに別の宣言を挙げることは無い

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `x` — 表示する対象の抽出結果。例: 現在の仕様の抽出結果
* `b` — 比較の相手として指定された 2 つ目の抽出結果（指定が無ければ「無し」）。例: 以前の時点の仕様の抽出結果
* `i` — 索引に挙げた要件。例: `REQ-12`
* `g` — その要件のページ。例: `REQ-12` のページ
* `d` — 内容識別子。例: 定理 `sales_total_nonneg` の内容識別子
* `n` — 要件が挙げる文の名前。例: `Sales.sales_total_nonneg`
* `c` — その名前の宣言。例: 定理 `sales_total_nonneg` -/
theorem display_statements (limit : Nat) (x : Extraction) (b : Option Extraction) (i : IndexItem)
    (hi : i ∈ x.index) :
    ∃ g ∈ (display limit x b).catalog.general, g.item = generalOf x.find i ∧
      ∀ d, d ∈ g.statements.map (·.digest) ↔
        ∃ n ∈ i.statements, ∃ c ∈ x.decls, c.entry.name = n ∧ x.find n = some c ∧ c.digest = d := by
  rw [display_pages]
  refine ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, rfl, fun d => ?_⟩
  simp only [List.map_map, Function.comp_def, statementView, List.map_id', generalOf,
    List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, hn, c, hc, rfl⟩
    exact ⟨n, hn, c, ((x.find_spec n).1 c hc).1, ((x.find_spec n).1 c hc).2, hc, rfl⟩
  · rintro ⟨n, hn, c, _, _, hc, rfl⟩
    exact ⟨n, hn, c, hc, rfl⟩

/-- 題名: 比較の相手を指定しなければ違いは 1 つも示さず、指定すれば、その 2 つの集合の要件の違いを示し、要件のページと宣言の表示はどちらでも同じである

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `x` — 現在の抽出結果。例: 現在の仕様の抽出結果
* `old` — 比較の相手として指定された抽出結果。例: 以前の時点の仕様の抽出結果 -/
theorem display_comparison (limit : Nat) (x old : Extraction) :
    ((display limit x none).itemDelta = none ∧ (display limit x none).catalog.diff = none ∧
      (display limit x none).declChanges = none ∧ (display limit x none).declKinds = [] ∧
      (display limit x none).textChanges = [] ∧ (display limit x none).schemas = none ∧ (display limit x none).contracts = none) ∧
    ((display limit x (some old)).itemDelta =
        some (requirementDelta (projectOf old).general (projectOf x).general) ∧
      (display limit x (some old)).catalog.diff = some (diff limit (projectOf old) (projectOf x)) ∧
      (display limit x (some old)).schemas = some (Schema.compare old.schemas x.schemas) ∧
      (display limit x (some old)).contracts = some (DeclaredContracts.compare old.contracts x.contracts)) ∧
    (display limit x (some old)).catalog.general = (display limit x none).catalog.general ∧
    (display limit x (some old)).modules = (display limit x none).modules ∧
    (display limit x (some old)).unplaced = (display limit x none).unplaced :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- 題名: 両方の集合にある要件は、ほかに何が変わっていても、挙げる文と前提が古い方でも新しい方でもすべて読み取れているか、「影響未確認」に挙がるかのどちらかである

**読み取れなかった文や前提のある要件を、「変わっていない」とはせず、題名などの変更に隠さない。**

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `x` — 現在の抽出結果。例: 現在の仕様の抽出結果
* `old` — 比較の相手の抽出結果。例: 以前の時点の仕様の抽出結果
* `i` — 索引に挙げた要件。例: 題名を書き換えた `R-01`
* `j` — 比べた、古い方の要件。例: 以前の時点の `R-01`
* `n` — 要件が挙げる文か前提の名前。例: `Shop.ordersLarge`
* `c` — その名前の宣言。例: 前提 `Shop.ordersLarge` -/
theorem unread_named (limit : Nat) (x old : Extraction) (i : IndexItem) (hi : i ∈ x.index)
    (hadd : generalOf x.find i ∉
      (requirementDelta (projectOf old).general (projectOf x).general).added) :
    ∃ j ∈ old.index, (generalOf old.find j).key = (generalOf x.find i).key ∧
      (⟨generalOf old.find j, generalOf x.find i, .unconfirmed⟩ ∈
          (diff limit (projectOf old) (projectOf x)).impacts ∨
        (∀ n ∈ i.allStatements, ∃ c ∈ x.decls, c.entry.name = n ∧ x.find n = some c) ∧
          ∀ n ∈ j.allStatements, ∃ c ∈ old.decls, c.entry.name = n ∧ old.find n = some c) := by
  have read : ∀ (y : Extraction) (k : IndexItem), (generalOf y.find k).missing = [] →
      ∀ n ∈ k.allStatements, ∃ c ∈ y.decls, c.entry.name = n ∧ y.find n = some c := by
    intro y k hm n hn
    cases hf : y.find n with
    | none =>
      have : n ∈ (generalOf y.find k).missing := List.mem_filter.2 ⟨hn, by simp [hf]⟩
      rw [hm] at this; cases this
    | some c => exact ⟨c, ((y.find_spec n).1 c hf).1, ((y.find_spec n).1 c hf).2, rfl⟩
  have hg : generalOf x.find i ∈ (projectOf x).general := by
    rw [projectOf_general]; exact List.mem_map.2 ⟨i, hi, rfl⟩
  obtain ⟨o, hold, hk, _, hun, _⟩ := common_compared limit _ _ _ hg hadd
  rw [projectOf_general] at hold
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hold
  refine ⟨j, hj, hk, ?_⟩
  by_cases hm : (generalOf old.find j).missing = [] ∧ (generalOf x.find i).missing = []
  · exact Or.inr ⟨read x i hm.2, read old j hm.1⟩
  · exact Or.inl (hun (by
      by_cases h : (generalOf old.find j).missing = []
      · exact Or.inr fun h' => hm ⟨h, h'⟩
      · exact Or.inl h))

/-- 題名: 索引に挙げたどの要件にも表示モデルのページがあり、抽出できた文のそれぞれに表示がある

Every requirement of the index has its page, with one view per statement that was
extracted; the others are listed as missing (`diagnostics_complete`). -/
theorem display_general (limit : Nat) (x : Extraction) (b : Option Extraction) (i : IndexItem)
    (hi : i ∈ x.index) :
    ∃ g ∈ (display limit x b).catalog.general,
      g.item = generalOf x.find i ∧
      g.statements =
        (generalOf x.find i).statements.map (statementView (projectOf x)) := by
  rw [display_pages]
  exact ⟨_, List.mem_map.2 ⟨i, hi, rfl⟩, rfl, rfl⟩

/-- 題名: 索引の要件のページは、条件の題名と説明を書かれたとおりに同じ順で持ち、形式命題を挙げていない条件も残す

**索引の要件の条件は、形式命題を挙げていないものも含めて、すべて表示モデルに残る。** 索引に
挙げた要件のページは、条件の題名と説明文と、役割ごとに分けた説明を、書かれたとおりに、同じ順で持つ。命題を 1 つも挙げて
いない条件は、文の無い条件として、そのページにある。

変数:
* `limit` — 依存をたどる歩数の上限。例: 10000
* `x` — 抽出器が取り出した結果。例: モジュール 5 件、宣言 300 件、索引の要件 12 件
* `b` — 比較の相手として与えられた抽出の結果（無ければ「無し」）。例: 以前の時点の抽出の結果
* `i` — 索引に挙げた要件。例: 条件 3 件（うち 1 件は命題を挙げていない）を持つ要件
* `p` — その要件の、命題を挙げていない条件。例: 題名だけが書かれた条件 -/
theorem display_conditions (limit : Nat) (x : Extraction) (b : Option Extraction) (i : IndexItem)
    (hi : i ∈ x.index) :
    ∃ g ∈ (display limit x b).catalog.general,
      g.item.id = i.id ∧
      g.item.parts.map (fun p => (p.title, p.about, p.description)) =
        i.parts.map (fun p => (p.title, p.about, p.description)) ∧
      ∀ p ∈ i.parts, p.statements = [] →
        ({ title := p.title, about := p.about, statements := [], description := p.description
           propositions := p.propositions } : Part) ∈ g.item.parts := by
  obtain ⟨g, hg, hitem, _⟩ := display_general limit x b i hi
  refine ⟨g, hg, by rw [hitem]; rfl, ?_, ?_⟩
  · rw [hitem]
    simp [generalOf, List.map_map, Function.comp_def]
  · intro p hp hs
    rw [hitem]
    simp only [generalOf, List.mem_map]
    exact ⟨p, hp, by simp [hs]⟩

end Flowtract.Catalog

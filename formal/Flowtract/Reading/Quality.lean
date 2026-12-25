/-!
# Flowtract.Reading.Quality — what a person still cannot read, found mechanically

A formal specification is not finished when Lean accepts it: a person who cannot read Lean
has to be able to review it. The catalog generator reads every proposition into words
(`Flowtract.Reading`); this file turns what it found into a list of **findings**, each at its
place (requirement, condition, declaration), so that an author or an external AI can see what
is missing and fix it:

* a formal proposition without a human title (`題名:` of its documentation comment);
* a definition or a field that stands in a reading by its Lean name, because nobody wrote
  words for it (`bare` of the reading data);
* a variable that stands by its Lean name, because nobody named it (`reading_names`, or the
  noun of its type);
* a variable that stands by a short Lean name (`d`, which would otherwise count as a kept
  mathematical variable) because the noun written for its type cannot be a name (it has a
  space, a bracket or a word of the logic in it, such as the particle `と`): the noun was
  written and refused, which the short name must not hide (display metadata to correct; a
  longer Lean name stays a missing name);
* a reading that could not be checked against its proposition, a part shown in Lean's
  notation instead of words, a name the data cannot refer to;
* a definition for which no reading was made at all, with the reason: it is shown by its Lean
  source, and it is listed, not left out;
* a condition of a requirement without a usage scene (who, in which situation, wants what): the
  scene is what a reader compares the proposition with;
* display metadata that is not used or not consistent: names given for a variable the
  declaration does not have, phrases nothing uses, words the vocabulary refuses;
* a variable whose name was carried over from an earlier variable of the same Lean name and
  the same type (`reading_names` gives `x`, and a later `x` with no name of its own gets it):
  the same type does not mean the same role, so an author confirms each of them, or gives the
  variable a name of its own (`"x#2"`).

Every finding has a **class**: `missing` (not yet provided — work to do), `kept` (kept in the
original language on purpose — a name the author declared with `reading_keep`, or a short
mathematical variable whose type the reading states beside it), `failure` (the reading itself
fell back to the original), `metadata` (display metadata to correct) or `confirm` (a name
given by a rule that an author has to confirm). The class `kept` is
given only on these two grounds (`kept_grounds`): nothing is called intentional because it
looks like SQL or English.

What this is **not**: it decides nothing about a verification. No verification reads it, and a
missing title or word never changes a verdict or an exit code (the verifier does not import
this file). It does not judge whether a title or a word is right: that only a person can do.
That no finding is listed does not mean that a person understands the readings.
-/

namespace Flowtract.Reading.Quality

/-- A variable a reading introduces: the name shown, its name in Lean, whether the name
shown comes from words an author wrote (names of the declaration, or the noun of its type),
and, where the name was carried over from an earlier variable of the same Lean name and type,
the key that would give it a name of its own (`"x#2"`).

意味: 読み下しが導入した変数 1 つ。表示した名前、Lean での名前、作者の言葉から付いた名前かどうか、
同じ名前・同じ型の前の変数から名前を引き継いだときは、それだけに名前を付けるときの鍵（`"x#2"`）。 -/
structure Variable where
  shown : String
  original : String
  authored : Bool
  carried : Option String := none
  /-- The type has a noun in the vocabulary that cannot name a variable (`nameOk` refuses it),
  so the variable was not named by it. -/
  refusedNoun : Option String := none
  deriving DecidableEq, Repr

/-- What the generator found in the reading of one declaration.

意味: 宣言 1 つの読み下しについて、生成器が見つけたこと。 -/
structure ReadingFacts where
  /-- `full`, `part` or `none` (as in the reading data). -/
  extent : String
  /-- Lean names of definitions and fields that stand in the text without words. -/
  bare : List String := []
  /-- Parts shown in Lean's notation: place, the original, the reason. -/
  unread : List (String × String × String) := []
  /-- Why there is no reading (`extent = none`). -/
  why : String := ""
  variables : List Variable := []
  /-- Names shown as definitions that the data cannot refer to. -/
  unresolved : List String := []
  /-- `false`: the generator made no reading for the declaration at all (`extent` is `none`,
  `why` says why), so there is nothing to check; the
  declaration is shown by its Lean source. -/
  made : Bool := true
  deriving DecidableEq, Repr

/-- A declaration as the check sees it.

意味: 検査から見た宣言 1 つ。名前、種類、題名、読み下しの事実、作者が名前を付けた変数。 -/
structure Decl where
  name : String
  /-- `theorem`, `definition` or another kind. -/
  kind : String
  title : Option String
  /-- `none`: no reading is made for it (a structure, a definition that is not read). -/
  reading : Option ReadingFacts := none
  /-- The variables `reading_names` names for this declaration (`"x#2"` for the second `x`). -/
  namesGiven : List String := []
  deriving DecidableEq, Repr

/-- Where a declaration is met in the review: a requirement, and the position of its
condition from 1 (`0`: given with the requirement but under no condition — a supporting
proposition).

意味: レビューで宣言に出会う場所。要件と、その条件の位置（1 から。0 は条件に属さない、補助の命題）。 -/
structure Place where
  group : String
  target : String
  requirement : String
  condition : Nat
  conditionText : String
  declaration : String
  deriving DecidableEq, Repr

/-- A condition of a requirement, and whether its description has a usage scene.

意味: 要件の条件 1 つと、その説明に利用シーンが書かれているか。`place` の宣言の名前は空。 -/
structure Condition where
  place : Place
  scene : Bool
  deriving DecidableEq, Repr

structure Input where
  decls : List Decl
  places : List Place
  conditions : List Condition := []
  /-- Names of definitions an author declared to be shown by their Lean name on purpose, with
  the reason (`reading_keep`). -/
  kept : List (String × String) := []
  /-- Problems of the vocabulary: declaration, message (the generator's), and whether it says only that
  the words have a negation or a quantity. -/
  vocabulary : List (String × String × Bool) := []
  /-- Phrases no reading of the catalog uses. -/
  unusedPhrases : List String := []
  /-- How many theorems and definitions a person wrote had no reading made, because no requirement leads to them: their
  pages show the source text. Of these only the title and the vocabulary are known. -/
  notReached : Nat := 0
  deriving DecidableEq, Repr

inductive Issue where
  | noTitle
  | bareName (name : String)
  | unnamedVariable (name : String)
  | readbackFailed (why : String)
  | fallback (place original reason : String)
  | unresolved (name : String)
  | noSuchVariable (key : String)
  /-- What the vocabulary says about an entry that has to be mended. -/
  | vocabulary (message : String)
  /-- The words of an entry have a negation or a quantity, which is right when the definition
  says so; the author confirms it. -/
  | notableWord (message : String)
  | unusedPhrase
  /-- A name carried over by the rule of the same type: the key and the name shown. -/
  | carriedName (key shown : String)
  /-- A variable left with its Lean name because the noun of its type cannot be a name: the
  Lean name and the noun. -/
  | nounNotUsable (name noun : String)
  /-- No reading was made for the declaration: the reason. -/
  | notRead (why : String)
  /-- A condition without a usage scene. -/
  | noScene
  /-- A requirement names a proposition of which the check was given nothing: neither its title
  nor its reading can be looked at. -/
  | notFound
  deriving DecidableEq, Repr

inductive Class where
  | missing
  | kept
  | failure
  | metadata
  | confirm
  deriving DecidableEq, Repr

/-- One finding: about which declaration (empty: about the vocabulary as a whole), where it is
met (`none`: not under a listed requirement, for example a definition a reading uses), what
it is, its class and, for `kept`, the reason. -/
structure Finding where
  declaration : String
  place : Option Place
  issue : Issue
  cls : Class
  reason : String := ""
  deriving DecidableEq, Repr

/-- A variable name that is kept as a mathematical variable: one letter (any script), followed
by nothing but digits, subscript digits and primes. Its type stands beside it in the reading
(a variable without words is always shown with its type).

意味: 数学の変数として原文のまま残す名前。1 文字と、それに続く数字・添字の数字・プライムだけ。 -/
def mathLike (s : String) : Bool :=
  match s.toList with
  | c :: rest => (c.isAlpha || (c.val ≥ 0x370 && c.val < 0x400)) &&
      rest.all fun d => d.isDigit || d == '\'' || d == '′' || (d.val ≥ 0x2080 && d.val ≤ 0x2089)
  | [] => false

/-- The classification of an issue (`kept` with its reason). -/
def classify (kept : List (String × String)) : Issue → Class × String
  | .bareName n => match kept.find? (·.1 == n) with
    | some (_, r) => (.kept, r)
    | none => (.missing, "")
  | .unnamedVariable v => if mathLike v then (.kept, "math-variable") else (.missing, "")
  | .noTitle | .noScene => (.missing, "")
  | .readbackFailed _ | .fallback .. | .unresolved _ | .notRead _ | .notFound => (.failure, "")
  | .notableWord _ => (.confirm, "")
  | .noSuchVariable _ | .vocabulary _ | .unusedPhrase | .nounNotUsable .. => (.metadata, "")
  | .carriedName .. => (.confirm, "")

/-- The issues of one declaration, in a fixed order: title, the reading, the names given. A
missing title counts for a declaration a requirement names as a proposition, whatever its
kind and wherever it is declared (in the project or in a package it requires): in Flowtract's own specification that is a theorem, in the project of a user a
definition. For a definition that only occurs in a reading a title is optional
(`findings` leaves that issue out). -/
def issuesOf (d : Decl) : List Issue :=
  (if d.title.isNone then [.noTitle] else []) ++
  (match d.reading with
    | none => []
    | some r =>
      (if r.extent == "none" then [if r.made then .readbackFailed r.why else .notRead r.why] else []) ++
      r.unread.map (fun (p, o, w) => .fallback p o w) ++
      r.unresolved.eraseDups.map .unresolved ++
      r.bare.eraseDups.map .bareName ++
      ((r.variables.filter fun v => !v.authored && !(v.refusedNoun.isSome && mathLike v.original)).map
        (·.original)).eraseDups.map .unnamedVariable ++
      ((r.variables.filter fun v => !v.authored && mathLike v.original).filterMap fun v =>
        v.refusedNoun.map (v.original, ·)).eraseDups.map (fun (o, n) => .nounNotUsable o n) ++
      r.variables.filterMap fun v => v.carried.map (.carriedName · v.shown)) ++
  (match d.reading with
    | some r => (d.namesGiven.filter fun k => !r.variables.any fun v =>
        v.original == k || (k.splitOn "#").head? == some v.original).map .noSuchVariable
    | none => [])

def finding (kept : List (String × String)) (d : String) (p : Option Place) (i : Issue) : Finding :=
  let (c, r) := classify kept i
  { declaration := d, place := p, issue := i, cls := c, reason := r }

/-- The declarations met in the review: those the places name, then the definitions their
readings name without words (one step), each once. -/
def scope (x : Input) : List String :=
  let direct := (x.places.map (·.declaration)).eraseDups
  let used := direct.flatMap fun n =>
    match (x.decls.find? (·.name == n)).bind (·.reading) with
    | some r => r.bare
    | none => []
  (direct ++ used.filter (!direct.contains ·)).eraseDups

/-- The conditions without a usage scene, each at its place. -/
def sceneFindings (x : Input) : List Finding :=
  (x.conditions.filter (!·.scene)).map fun c => finding x.kept "" (some c.place) .noScene

/-- **The findings.** The conditions without a usage scene; per place, the issues of the
declaration it names, or that nothing is known of it; then, for every
declaration a reading in the scope names without words that is not itself at a place, its
issues with no place; then the problems of the vocabulary.

意味: 検査の結果。利用シーンの無い条件。次に、場所ごとに、その宣言の問題（宣言が検査の入力に無ければ、そのこと）。次に、場所の宣言の読み下しに言葉無しで出る定義の問題。
最後に語彙の問題。 -/
def findings (x : Input) : List Finding :=
  let at_ := x.places.flatMap fun p =>
    match x.decls.find? (·.name == p.declaration) with
    | some d => (issuesOf d).map (finding x.kept d.name (some p))
    | none => [finding x.kept p.declaration (some p) .notFound]
  let direct := (x.places.map (·.declaration)).eraseDups
  let related := ((scope x).filter (!direct.contains ·)).flatMap fun n =>
    match x.decls.find? (·.name == n) with
    | some d => ((issuesOf d).filter (· != .noTitle)).map (finding x.kept d.name none)
    | none => []
  sceneFindings x ++ (at_ ++ related ++
    x.vocabulary.map (fun (d, m, w) => finding x.kept d none (if w then .notableWord m else .vocabulary m)) ++
    x.unusedPhrases.map fun d => finding x.kept d none .unusedPhrase)

/-- Counts for the review of the state of the vocabulary, over a set of distinct declarations:
how many there are (`propositions`), how many have a reading (`read`, extent not none), how
many were read back in full (`full`), how many fell back to the original in a part or as a
whole (`fallback`), how many still show a name that is `missing` (`withMissingNames`: a
definition or field without words, or a variable named by Lean that is not a one-letter
mathematical variable), how many show a definition or field without words
(`withBareNames`: the measure the reading data's `bare` gives), how many have a title
(`titled`).

意味: 語彙の整備状況の件数。宣言（重なりを除く）の集合について数える。 -/
structure Counts where
  propositions : Nat
  read : Nat
  full : Nat
  fallback : Nat
  withMissingNames : Nat
  withBareNames : Nat
  titled : Nat
  deriving DecidableEq, Repr

/-- The counts on two bases: the propositions that conditions name (`conditions`), and every
declaration listed with a requirement — under a condition or as a supporting proposition
(`listed`; the base of the counts of the E5-C1 report, "786 propositions"). Both count each
declaration once, however many requirements or conditions name it.

意味: 2 つの基準での件数。条件に挙がる命題（`conditions`）と、要件に挙がるすべての宣言（条件に属するものと
補助のもの。`listed`）。どちらも、いくつの要件・条件に挙がっても 1 回と数える。 -/
structure Summary where
  conditions : Counts
  listed : Counts
  /-- 意味: 条件の数と、そのうち利用シーンのあるものの数。 -/
  scenes : Nat × Nat := (0, 0)
  deriving DecidableEq, Repr

def countsOf (x : Input) (ns : List String) : Counts :=
  let ds := ns.filterMap fun n => x.decls.find? (·.name == n)
  let ext (d : Decl) : String := (d.reading.map (·.extent)).getD "none"
  let has (p : Issue → Bool) (d : Decl) : Bool := (issuesOf d).any fun i =>
    p i && (classify x.kept i).1 == .missing
  { propositions := ns.length
    read := (ds.filter fun d => d.reading.isSome && ext d != "none").length
    full := (ds.filter fun d => ext d == "full").length
    fallback := (ds.filter fun d => d.reading.isSome && ext d != "full").length
    withMissingNames := (ds.filter (has fun | .bareName _ | .unnamedVariable _ => true | _ => false)).length
    withBareNames := (ds.filter (has fun | .bareName _ => true | _ => false)).length
    titled := (ds.filter (·.title.isSome)).length }

/-- Every declaration of the input that the generator tried to read or shows elsewhere and for which no reading was made,
with the reason (those no requirement leads to are counted, `Input.notReached`), in
the order of the input: wherever it stands, also outside the scope of the findings, so that a
declaration that is not read is listed and counted and never just absent.

意味: 要件から届くのに読み下しを作らなかった宣言のすべて（理由つき）。所見の範囲の外のものも挙げる。 -/
def notRead (x : Input) : List (String × String) :=
  x.decls.filterMap fun d => match d.reading with
    | some r => if r.made then none else some (d.name, r.why)
    | none => none

def summary (x : Input) : Summary :=
  { conditions := countsOf x ((x.places.filter (·.condition != 0)).map (·.declaration)).eraseDups
    listed := countsOf x (x.places.map (·.declaration)).eraseDups
    scenes := (x.conditions.length, (x.conditions.filter (·.scene)).length) }

/-! ## What is guaranteed about the list -/

/-- 題名: 場所にある宣言の問題は、どれも、その場所とともに検査の結果に挙がる

**Every issue of a declaration at a place is listed there**: what the check finds about the
declaration (`issuesOf`) is not dropped on the way to the findings.

変数:
* `x` — 検査の入力。例: 1 つのプロジェクトの宣言と、要件・条件の一覧
* `p` — レビューで宣言に出会う場所。例: ある要件の 1 番目の条件
* `d` — その場所の宣言
* `i` — その宣言の問題。例: 題名が無い -/
theorem issue_listed (x : Input) (p : Place) (d : Decl) (i : Issue) (hp : p ∈ x.places)
    (hd : x.decls.find? (·.name == p.declaration) = some d) (hi : i ∈ issuesOf d) :
    ∃ f ∈ findings x, f.declaration = d.name ∧ f.place = some p ∧ f.issue = i := by
  refine ⟨finding x.kept d.name (some p) i, ?_, rfl, rfl, rfl⟩
  simp only [findings, List.mem_append, List.mem_flatMap]
  refine Or.inr (Or.inl (Or.inl (Or.inl ⟨p, hp, ?_⟩)))
  simp only [hd, List.mem_map]
  exact ⟨i, hi, rfl⟩

/-- 題名: 読み下しを示せない命題と、一部を Lean の原文で示す読み下しは、その場所と理由とともに検査の結果に挙がる

**A reading that falls back to the original is listed at its place with its reason**:
the whole reading (`extent` is `none`: it was not made, or it did not read back), and every
part shown in Lean's notation.

変数:
* `x` — 検査の入力
* `p` — レビューで宣言に出会う場所
* `d` — その場所の宣言
* `r` — その宣言の読み下しについて分かった事実
* `q` — 原文で示した部分（場所、原文、理由） -/
theorem fallback_listed (x : Input) (p : Place) (d : Decl) (r : ReadingFacts)
    (hp : p ∈ x.places) (hd : x.decls.find? (·.name == p.declaration) = some d)
    (hr : d.reading = some r) :
    (r.extent = "none" → ∃ f ∈ findings x, f.place = some p ∧
        f.issue = if r.made then .readbackFailed r.why else .notRead r.why) ∧
      ∀ q ∈ r.unread, ∃ f ∈ findings x, f.place = some p ∧
        f.issue = .fallback q.1 q.2.1 q.2.2 := by
  refine ⟨fun he => ?_, fun q hq => ?_⟩
  · obtain ⟨f, hf, -, h⟩ := issue_listed x p d
      (if r.made then .readbackFailed r.why else .notRead r.why) hp hd
      (by simp [issuesOf, hr, he])
    exact ⟨f, hf, h⟩
  · obtain ⟨f, hf, -, h⟩ := issue_listed x p d (.fallback q.1 q.2.1 q.2.2) hp hd (by
      simp only [issuesOf, hr, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))))))
    exact ⟨f, hf, h⟩

/-- 題名: 題名の無い形式命題は、その場所とともに「未整備」として検査の結果に挙がる

**A proposition at a place without a title is listed there**, whether it is a theorem (as
in Flowtract's own specification) or a definition (as in the project of a user).

変数:
* `x` — 検査の入力
* `p` — レビューで宣言に出会う場所
* `d` — その場所の形式命題 -/
theorem noTitle_listed (x : Input) (p : Place) (d : Decl) (hp : p ∈ x.places)
    (hd : x.decls.find? (·.name == p.declaration) = some d)
    (ht : d.title = none) :
    ∃ f ∈ findings x, f.place = some p ∧ f.issue = .noTitle ∧ f.cls = .missing := by
  refine ⟨finding x.kept d.name (some p) .noTitle, ?_, rfl, rfl, rfl⟩
  simp only [findings, List.mem_append, List.mem_flatMap]
  refine Or.inr (Or.inl (Or.inl (Or.inl ⟨p, hp, ?_⟩)))
  simp only [hd, List.mem_map]
  exact ⟨.noTitle, by simp [issuesOf, ht], rfl⟩

/-- 題名: 要件が挙げる形式命題のうち、宣言が検査の入力に無いものは、その場所とともに検査の結果に挙がる

**No named proposition is passed over in silence**: if nothing is known of the declaration a
place names, that is a finding at the place. With `noTitle_listed` and `issue_listed`, every
proposition a requirement names is looked at or listed as not found.

変数:
* `x` — 検査の入力
* `p` — レビューで宣言に出会う場所 -/
theorem notFound_listed (x : Input) (p : Place) (hp : p ∈ x.places)
    (hd : x.decls.find? (·.name == p.declaration) = none) :
    ∃ f ∈ findings x, f.declaration = p.declaration ∧ f.place = some p ∧
      f.issue = .notFound ∧ f.cls = .failure := by
  refine ⟨finding x.kept p.declaration (some p) .notFound, ?_, rfl, rfl, rfl, rfl⟩
  simp only [findings, List.mem_append, List.mem_flatMap]
  refine Or.inr (Or.inl (Or.inl (Or.inl ⟨p, hp, ?_⟩)))
  simp [hd]

/-- 題名: 言葉の無い定義の名前が読み下しに残っていれば、その場所とともに検査の結果に挙がる

**A name without words in a reading at a place is listed there**, as `missing` unless an
author declared it kept.

変数:
* `x` — 検査の入力
* `p` — レビューで宣言に出会う場所
* `d` — その場所の宣言
* `r` — その宣言の読み下しについて分かった事実
* `n` — 言葉の無いまま残った Lean の名前 -/
theorem bareName_listed (x : Input) (p : Place) (d : Decl) (r : ReadingFacts) (n : String)
    (hp : p ∈ x.places) (hd : x.decls.find? (·.name == p.declaration) = some d)
    (hr : d.reading = some r) (hn : n ∈ r.bare) :
    ∃ f ∈ findings x, f.place = some p ∧ f.issue = .bareName n := by
  refine ⟨finding x.kept d.name (some p) (.bareName n), ?_, rfl, rfl⟩
  simp only [findings, List.mem_append, List.mem_flatMap]
  refine Or.inr (Or.inl (Or.inl (Or.inl ⟨p, hp, ?_⟩)))
  simp only [hd, List.mem_map]
  exact ⟨.bareName n, by simp [issuesOf, hr, List.mem_eraseDups, hn], rfl⟩

/-- 題名: 利用シーンの無い条件は、その場所とともに、未整備として必ず挙がる

**A condition without a usage scene is listed at its place, and only such a condition.**

変数:
* `x` — 検査の入力
* `p` — 条件の場所。例: 要件 R-01 の条件 1 -/
theorem noScene_listed (x : Input) (p : Place) :
    (∃ f ∈ findings x, f.place = some p ∧ f.issue = .noScene ∧ f.cls = .missing) ↔
      ∃ c ∈ x.conditions, c.place = p ∧ c.scene = false := by
  constructor
  · rintro ⟨f, hf, hp, hi, _⟩
    simp only [findings, sceneFindings, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at hf
    rcases hf with ⟨c, ⟨hc, hs⟩, rfl⟩ | hf
    · exact ⟨c, hc, by simpa [finding] using hp, by simpa using hs⟩
    · -- no other list has this issue
      exfalso
      have other : ∀ (d : Decl) (q : Option Place), ∀ i ∈ issuesOf d, finding x.kept d.name q i = f → False := by
        rintro d q i hm rfl
        simp only [finding] at hi
        subst hi
        unfold issuesOf at hm
        simp only [List.mem_append] at hm
        rcases hm with (hm | hm) | hm
        · split at hm <;> simp at hm
        · split at hm
          · simp at hm
          · simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hm
            rcases hm with (((((hm | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩
            · split at hm
              · split at hm <;> simp at hm
              · simp at hm
            all_goals simp at h
        · split at hm
          · simp at hm
          · simp at hm
      rcases hf with ((⟨q, _, hm⟩ | ⟨n, _, hm⟩) | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩
      · split at hm
        · simp only [List.mem_map] at hm
          obtain ⟨i, hi', he⟩ := hm
          exact other _ _ i hi' he
        · simp only [List.mem_singleton] at hm
          subst hm
          simp [finding] at hi
      · split at hm
        · simp only [List.mem_map, List.mem_filter] at hm
          obtain ⟨i, hi', he⟩ := hm
          exact other _ _ i hi'.1 he
        · simp at hm
      · simp only [finding] at hi
        split at hi <;> cases hi
      · simp [finding] at hi
  · rintro ⟨c, hc, rfl, hs⟩
    refine ⟨finding x.kept "" (some c.place) .noScene, ?_, rfl, rfl, rfl⟩
    simp only [findings, sceneFindings, List.mem_append, List.mem_map, List.mem_filter]
    exact Or.inl ⟨c, ⟨hc, by simp [hs]⟩, rfl⟩

/-- 題名: 「意図して原文のまま」と扱うのは、作者が理由とともに宣言した名前か、短い数学の変数だけである

**"Kept on purpose" has exactly two grounds**: a name an author declared kept (with its
reason), or a mathematical-looking variable (`mathLike`).

変数:
* `kept` — 作者が原文のまま残すと宣言した名前と、その理由の一覧
* `i` — 検査が見つけた問題
* `n`、`r` — 宣言された名前とその理由
* `v` — 変数の名前。例: `n` -/
theorem kept_grounds (kept : List (String × String)) (i : Issue)
    (h : (classify kept i).1 = .kept) :
    (∃ n r, i = .bareName n ∧ (n, r) ∈ kept ∧ (classify kept i).2 = r) ∨
    (∃ v, i = .unnamedVariable v ∧ mathLike v = true) := by
  cases i with
  | bareName n =>
    left
    simp only [classify] at h ⊢
    cases hf : kept.find? (·.1 == n) with
    | none => simp [hf] at h
    | some q =>
      obtain ⟨a, r⟩ := q
      have hm := List.mem_of_find?_eq_some hf
      have he : a = n := by simpa using List.find?_some hf
      subst he
      exact ⟨a, r, rfl, hm, by simp⟩
  | unnamedVariable v =>
    right
    simp only [classify] at h
    by_cases hm : mathLike v = true
    · exact ⟨v, rfl, hm⟩
    · simp [hm] at h
  | _ => simp [classify] at h


/-! ## As text and as data -/

def Issue.key : Issue → String
  | .noTitle => "no-title" | .bareName _ => "bare-name" | .unnamedVariable _ => "unnamed-variable"
  | .readbackFailed _ => "readback-failed" | .fallback .. => "fallback" | .unresolved _ => "unresolved"
  | .noSuchVariable _ => "no-such-variable" | .vocabulary _ => "vocabulary" | .notableWord _ => "notable-word" | .unusedPhrase => "unused-phrase"
  | .carriedName .. => "carried-name"
  | .nounNotUsable .. => "noun-not-usable"
  | .notRead _ => "not-read"
  | .noScene => "no-scene"
  | .notFound => "not-found"

/-- What the issue is about: a name, a place, a message. -/
def Issue.subject : Issue → String
  | .noTitle | .unusedPhrase | .noScene | .notFound => ""
  | .bareName n | .unnamedVariable n | .unresolved n | .noSuchVariable n => n
  | .readbackFailed w | .vocabulary w | .notableWord w | .notRead w => w
  | .fallback p o w => p ++ " " ++ o ++ " — " ++ w
  | .carriedName k n => k ++ " → " ++ n
  | .nounNotUsable o n => o ++ " — " ++ n

def Class.key : Class → String
  | .missing => "missing" | .kept => "kept" | .failure => "failure" | .metadata => "metadata"
  | .confirm => "confirm"

/-- 意味: 問題の種類の、人向けの言い方。 -/
def Issue.label : Issue → String
  | .noTitle => "題名が無い形式命題"
  | .bareName _ => "言葉の無い定義・項目（Lean の名前のまま）"
  | .unnamedVariable _ => "名前の付いていない変数（Lean の名前のまま）"
  | .readbackFailed _ => "読み下しの照合に失敗（Lean の原文で表示）"
  | .fallback .. => "一部を Lean の原文で表示"
  | .unresolved _ => "参照先をたどれない名前"
  | .noSuchVariable _ => "宣言に無い変数に付けた名前（reading_names）"
  | .vocabulary _ => "語彙の問題（型板の不整合など）"
  | .notableWord _ => "否定・量化の語を含む言い方（定義がそう述べているか作者が確かめる）"
  | .unusedPhrase => "使われていない言い方"
  | .carriedName .. => "同じ Lean の名前・同じ型の前の変数から引き継いだ変数の名前（役割が同じか作者が確かめる）"
  | .nounNotUsable .. => "型の名詞が変数の名前に使えず（論理の語・助詞を含む）、Lean の名前のままの変数"
  | .notRead _ => "読み下しを作らなかった宣言（Lean の原文で表示）"
  | .noScene => "利用シーンが書かれていない条件"
  | .notFound => "見つからず、題名も読み下しも調べられない形式命題"

def Class.label : Class → String
  | .missing => "未整備" | .kept => "意図的に原語のまま" | .failure => "原文へのフォールバック"
  | .metadata => "表示用メタデータの問題"
  | .confirm => "作者の確認が要る名前"

def Place.text (p : Place) : String :=
  p.requirement ++ (if p.target.isEmpty then "" else "（" ++ p.target ++ "）") ++
    (if p.condition == 0 then " 補助の命題" else " 条件" ++ toString p.condition)

/-- **The list for people**: the counts, then one line per finding, by class.

意味: 人向けの一覧。件数のあとに、区分ごとに 1 行ずつ。 -/
def text (x : Input) : String :=
  let fs := findings x
  let s := summary x
  let line (base : String) (c : Counts) : String :=
    s!"{base}: {c.propositions}、読み下しあり: {c.read}、すべて照合済み: {c.full}、" ++
      s!"原文へのフォールバックあり: {c.fallback}、未整備の名前を含む: {c.withMissingNames}" ++
      s!"（うち言葉の無い定義・項目を含む: {c.withBareNames}）、題名あり: {c.titled}"
  let head := [
    "読み下しの品質検査（検証の判定とは無関係。人が読めることを保証するものではない）",
    line "条件に挙がる形式命題" s.conditions,
    line "要件に挙がるすべての命題（条件に属するものと補助のもの）" s.listed,
    s!"利用シーンのある条件: {s.scenes.2}／{s.scenes.1}"]
  let byClass := [Class.missing, .failure, .metadata, .confirm, .kept].flatMap fun c =>
    let xs := fs.filter (·.cls == c)
    if xs.isEmpty then [] else
      ("" :: s!"== {c.label}（{xs.length}）" :: xs.map fun f =>
        "・" ++ ((f.place.map Place.text).getD "（場所なし）") ++ (if f.declaration.isEmpty then "" else " " ++ f.declaration) ++ ": " ++
          f.issue.label ++ (if f.issue.subject.isEmpty then "" else " — " ++ f.issue.subject) ++
          (if f.reason.isEmpty then "" else "（理由: " ++ f.reason ++ "）"))
  let nr := notRead x
  let unread := if nr.isEmpty then [] else
    ("" :: s!"== 読み下しを作らなかった宣言（{nr.length}。所見の範囲の外のものも含む）" ::
      nr.map fun (n, w) => "・" ++ n ++ ": " ++ w)
  let far := if x.notReached == 0 then [] else
    ["", s!"== 読み下しの対象にしなかった宣言（{x.notReached}）",
      "要件、前提、宣言した契約とスキーマのどれからも届かない定理と定義。カタログの宣言の一覧にあり、説明と Lean の原文を示す。読み下しが無いので、言葉の過不足も調べていない。"]
  "\n".intercalate (head ++ byClass ++ unread ++ far) ++ "\n"

/-- 意味: JSON の文字列にする（制御文字と引用符を逃がす）。 -/
def jstr (s : String) : String :=
  "\"" ++ s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c.val < 0x20 then acc ++ "\\u" ++ String.ofList ((Nat.toDigits 16 (c.val.toNat + 0x10000)).drop 1)
    else acc.push c) "" ++ "\""

def placeJson : Option Place → String
  | none => "null"
  | some p => "{\"group\":" ++ jstr p.group ++ ",\"target\":" ++ jstr p.target ++
      ",\"requirement\":" ++ jstr p.requirement ++ ",\"condition\":" ++ toString p.condition ++
      ",\"conditionText\":" ++ jstr p.conditionText ++ "}"

/-- **The list for programs** (`flowtract-quality-1`): the counts, every finding with its
declaration, place, kind, subject, class and reason, and every declaration for which no reading
was made (`notRead`, with the reason), and how many had none because no requirement leads to them (`notReached`); both
members were added later, and existing readers ignore them. -/
def json (x : Input) : String :=
  let s := summary x
  let fs := (findings x).map fun f =>
    "{\"declaration\":" ++ jstr f.declaration ++ ",\"place\":" ++ placeJson f.place ++
      ",\"issue\":" ++ jstr f.issue.key ++ ",\"subject\":" ++ jstr f.issue.subject ++
      ",\"class\":" ++ jstr f.cls.key ++ ",\"reason\":" ++ jstr f.reason ++ "}"
  let counts (c : Counts) : String :=
    "{\"propositions\":" ++ toString c.propositions ++ ",\"read\":" ++ toString c.read ++
      ",\"full\":" ++ toString c.full ++ ",\"fallback\":" ++ toString c.fallback ++
      ",\"withMissingNames\":" ++ toString c.withMissingNames ++
      ",\"withBareNames\":" ++ toString c.withBareNames ++ ",\"titled\":" ++ toString c.titled ++ "}"
  "{\"format\":\"flowtract-quality-1\",\"summary\":{\"conditions\":" ++ counts s.conditions ++
    ",\"listed\":" ++ counts s.listed ++ ",\"scenes\":{\"conditions\":" ++ toString s.scenes.1 ++
    ",\"withScene\":" ++ toString s.scenes.2 ++ "}},\"findings\":[" ++ ",".intercalate fs ++ "],\"notRead\":[" ++
    ",".intercalate ((notRead x).map fun (n, w) => "{\"declaration\":" ++ jstr n ++ ",\"why\":" ++ jstr w ++ "}") ++ "],\"notReached\":" ++ toString x.notReached ++ "}"

-- A definition with no reading made is listed with its reason, not as a failed check.
#guard issuesOf (Decl.mk "c" "definition" (some "t") (some { extent := "none", why := "w", made := false }) []) ==
  [Issue.notRead "w"]
#guard issuesOf (Decl.mk "c" "definition" (some "t") (some { extent := "none", why := "w" }) []) ==
  [Issue.readbackFailed "w"]

-- Short mathematical names are kept; words are not.
#guard mathLike "x" && mathLike "m₁" && mathLike "t'" && mathLike "x2" && mathLike "α"
#guard !mathLike "ctx" && !mathLike "hproof" && !mathLike "" && !mathLike "_"

end Flowtract.Reading.Quality

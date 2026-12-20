/-!
# Flowtract.Describe — the structure of what an author writes for people

A proposition is read by people who cannot read Lean, with the help of texts an author
writes beside it. A single free text mixes things a reader needs at different moments:
what the thing is for, what was left out on purpose, what has to be confirmed outside,
how it was proved, what the model does not cover. This file gives every such thing a
**role** and gives every kind of described object a structure with the fields that fit
it, so that Lean itself constrains how a description is written:

| described object | structure |
|---|---|
| project, requirement system of one final table | `OverviewText` |
| purpose, goal, means | `OutlineText` |
| requirement | `RequirementText` |
| condition of a requirement | `ConditionText` (the only one with a usage scene) |
| declaration (definition, function, statement, assumption) and its variables | its documentation comment, in labelled paragraphs (`Flowtract.Describe.Doc`) |

What these structures do **not** have, on purpose: fields for premises, for the
conclusion, for related definitions and for related theorems. These are derived from the
formal proposition; a second, hand-written copy could disagree with it.

A content is a list of blocks (`Block`: a heading, a paragraph, a list). Texts are data:
a block holds plain characters and no markup, and a reader of the catalog data must show
them as characters. No text has a limit of length.

**Every field is optional** and every structure has an empty value, so a project that
writes none of this, or still writes one free text, stays as it is. What is written is
shown as written. Mechanical checks of the structure (`Fault`: an empty text, a heading
without content, a usage scene with an empty part, ...) report problems **of the
display**. They are no condition of anything: no verification reads a description
(`Flowtract.Verify.outcome_display_irrelevant`). That a description says the same as the
proposition is not checked by anything here and is judged by people.
-/

namespace Flowtract.Describe

/-! ## Contents -/

/-- A piece of a structured text.

意味: 構造化した文章の 1 かたまり。見出し、段落、箇条書きのどれか。中身はただの文字で、
HTML などの記法としては扱わない。

例: 段落「金額が正の注文だけを数える。」 -/
inductive Block where
  | heading (text : String)
  | paragraph (text : String)
  | list (items : List String)
  deriving DecidableEq, Repr

/-- A structured text. A string literal may be written where a `Text` is expected: it is
one paragraph.

意味: 構造化した文章。かたまりの並び。文字列をそのまま書けば、段落 1 つになる。 -/
abbrev Text := List Block

instance : Coe String Block := ⟨fun s => .paragraph s⟩
instance : Coe String Text := ⟨fun s => [.paragraph s]⟩

/-- A usage scene: the situation in which a person meets the condition. It gives the
context in which the formal propositions of the condition are read; it describes the
user's work, not the implementation. Whoever writes a scene writes all three parts: none
has a default.

意味: 利用シーン。誰が、どのような状況で、何をしようとしているか。条件の形式命題を読むための
文脈であり、内部の実装の説明ではない。

例: 誰が「新しい最終テーブルの要件を書き始める人」、状況「まだ要件が 1 つも無い」、
したいこと「テーブル名だけを決めて、書くための材料を受け取る」。 -/
structure Scene where
  who : String
  situation : String
  wants : String
  deriving DecidableEq, Repr

/-- Something to confirm outside Flowtract, with an example of how, if the author gives
one. Flowtract neither performs nor tracks it and does not judge whether it was done.

意味: Flowtract の外で確認すること 1 つ。何を確認するかと、任意で、確認のしかたの例。

例: 「注文番号が重複しないこと」、確認のしかたの例「dbt の unique テスト」。 -/
structure Confirm where
  what : String
  how : String := ""
  deriving DecidableEq, Repr

/-- What a variable of a declaration stands for.

意味: 変数 1 つの説明。名前、役割、任意の具体例。 -/
structure Variable where
  name : String
  role : String
  ex : String := ""
  deriving DecidableEq, Repr

/-! ## The structures, per kind of described object -/

/-- What is written about a project, or about the requirement system of one final table.

意味: プロジェクト、または最終テーブル 1 つの要件体系についての説明。 -/
structure OverviewText where
  /-- 概要 -/
  summary : Text := []
  /-- 対象範囲 -/
  scope : Text := []
  /-- 対象外 -/
  outOfScope : Text := []
  /-- 外部で確認すること -/
  confirm : List Confirm := []
  /-- モデルの限界 -/
  limits : Text := []
  /-- 補足 -/
  notes : Text := []
  /-- 開発の状態 -/
  state : Text := []
  deriving DecidableEq, Repr

/-- What is written about a purpose, a goal or a means.

意味: 目的・目標・手段についての説明。 -/
structure OutlineText where
  summary : Text := []
  scope : Text := []
  outOfScope : Text := []
  notes : Text := []
  state : Text := []
  deriving DecidableEq, Repr

/-- What is written about a requirement. Why it is needed is its `purpose`, not part of
this. There is no usage scene: scenes belong to conditions.

意味: 要件についての説明。なぜ必要かは要件の `purpose` に書く。利用シーンの項目は無い（条件に書く）。 -/
structure RequirementText where
  summary : Text := []
  scope : Text := []
  outOfScope : Text := []
  confirm : List Confirm := []
  technical : Text := []
  limits : Text := []
  trust : Text := []
  notes : Text := []
  state : Text := []
  deriving DecidableEq, Repr

/-- What is written about a condition of a requirement. Its name is the title (or the
text) of the condition; its premises, its conclusion and the definitions and theorems it
rests on are derived from the formal propositions and have no field here.

意味: 要件の条件についての説明。前提、結論、関連する定義と定理は、形式命題から機械的に取り出すので、
書く項目が無い。

例: 概要「既存の要件が無くても始められる。」と、利用シーン 1 つ。 -/
structure ConditionText where
  /-- 概要 -/
  summary : Text := []
  /-- 利用シーン -/
  scene : Option Scene := none
  /-- 対象範囲 -/
  scope : Text := []
  /-- 対象外 -/
  outOfScope : Text := []
  /-- 外部で確認すること -/
  confirm : List Confirm := []
  /-- 技術的な説明 -/
  technical : Text := []
  /-- 証明の方法 -/
  method : Text := []
  /-- モデルの限界 -/
  limits : Text := []
  /-- 信頼境界 -/
  trust : Text := []
  /-- 実装上の注意 -/
  implementation : Text := []
  /-- 補足 -/
  notes : Text := []
  /-- 開発の状態 -/
  state : Text := []
  /-- 形式化していない理由。形式命題の無い条件にだけ書く。 -/
  notFormal : Text := []
  deriving DecidableEq, Repr

/-! ## The common form: a list of sections, each with its role -/

/-- The role a section has for the reader.

意味: 説明の中での役割。どの役割の文かが、読む人とビューワーに分かるようにする。 -/
inductive Role where
  /-- The human title of a declaration: one line that says what a formal proposition (or a
  definition) is about. Written by the author in the documentation comment (`題名:`), shown as
  the heading of the declaration with its Lean name beside it. It is an explanation, never a
  proved sentence, and nothing that decides about a proof reads it. -/
  | title
  | summary
  | scene
  | meaning
  | example
  | variables
  | scope
  | outOfScope
  | confirm
  | technical
  | method
  | limits
  | trust
  | implementation
  | notes
  | state
  /-- Why a condition has no formal proposition, in the author's words.

  意味: 条件を形式化していない理由。作成者が書く。 -/
  | notFormal
  /-- One free text of the earlier form, whose parts are not told apart. -/
  | unstructured
  deriving DecidableEq, Repr

/-- All roles, in the order sections are given.

意味: 役割の一覧。説明の中で並べる順。 -/
def Role.all : List Role :=
  [.title, .summary, .scene, .meaning, .example, .variables, .scope, .outOfScope, .confirm,
   .technical, .method, .limits, .trust, .implementation, .notes, .state, .notFormal, .unstructured]

/-- The word of a role in the data of the catalog.

意味: カタログのデータの中で役割を表す語。 -/
def Role.key : Role → String
  | .title => "title" | .summary => "summary" | .scene => "scene" | .meaning => "meaning"
  | .example => "example" | .variables => "variables" | .scope => "scope" | .outOfScope => "outOfScope"
  | .confirm => "confirm" | .technical => "technical" | .method => "method"
  | .limits => "limits" | .trust => "trust" | .implementation => "implementation"
  | .notes => "notes" | .state => "state" | .notFormal => "notFormal" | .unstructured => "unstructured"

/-- What a section holds. A usage scene, things to confirm and variables keep their parts. -/
inductive Content where
  | text (blocks : Text)
  | scene (s : Scene)
  | confirm (items : List Confirm)
  | variables (items : List Variable)
  deriving DecidableEq, Repr

theorem Role.key_inj {a b : Role} : a.key = b.key ↔ a = b := by
  constructor
  · cases a <;> cases b <;> first | exact fun _ => rfl | (intro h; exact absurd h (by decide))
  · rintro rfl; rfl

/-- 意味: 説明の節 1 つ。役割と中身の組。 -/
structure Section where
  role : Role
  content : Content
  deriving DecidableEq, Repr

/-- A description in the common form. Empty: nothing structured is written.

意味: どの種類の対象にも共通の形にした説明。役割と中身の組の並び。空なら、構造化した説明は無い。 -/
abbrev Description := List Section

def ofText (r : Role) : Text → Description
  | [] => []
  | t => [⟨r, .text t⟩]

def ofScene : Option Scene → Description
  | none => []
  | some s => [⟨.scene, .scene s⟩]

def ofConfirm : List Confirm → Description
  | [] => []
  | cs => [⟨.confirm, .confirm cs⟩]

/-- 意味: 同じ役割の説明の、古い方から新しい方への変わり方。 -/
inductive RoleChange where
  | added | removed | changed
  deriving DecidableEq, Repr

def RoleChange.key : RoleChange → String
  | .added => "added" | .removed => "removed" | .changed => "changed"

/-- **Which parts of a description differ, by role**: a usage scene that was written newly is
said to be that, not a changed explanation.

意味: 2 つの説明で、どの役割の文が、追加・削除・変更されたか。 -/
def roleChanges (o n : Description) : List (Role × RoleChange) :=
  Role.all.filterMap fun r =>
    let a := o.filter (·.role = r)
    let b := n.filter (·.role = r)
    if a = b then none
    else some (r, if a = [] then .added else if b = [] then .removed else .changed)

theorem Role.mem_all (r : Role) : r ∈ Role.all := by cases r <;> decide

/-- 題名: 説明の違いに挙がる役割は、その役割の文が実際に違うものすべてで、それ以外は挙がらない

**A role is listed exactly when its sections differ.**

**役割が違いに挙がるのは、その役割の文が違うとき、かつそのときに限る。**

変数:
* `o` — 古い方の説明
* `n` — 新しい方の説明
* `r` — 役割。例: 利用シーン -/
theorem roleChanges_iff (o n : Description) (r : Role) :
    (∃ k, (r, k) ∈ roleChanges o n) ↔ o.filter (·.role = r) ≠ n.filter (·.role = r) := by
  simp only [roleChanges, List.mem_filterMap]
  constructor
  · rintro ⟨k, r', -, h⟩ he
    split at h
    · cases h
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hne he
  · intro h
    exact ⟨_, r, Role.mem_all r, by rw [ite_eq_right h]⟩

def OverviewText.sections (t : OverviewText) : Description :=
  ofText .summary t.summary ++ (ofText .scope t.scope ++ (ofText .outOfScope t.outOfScope ++
    (ofConfirm t.confirm ++ (ofText .limits t.limits ++ (ofText .notes t.notes ++
      (ofText .state t.state ++ []))))))

def OutlineText.sections (t : OutlineText) : Description :=
  ofText .summary t.summary ++ (ofText .scope t.scope ++ (ofText .outOfScope t.outOfScope ++
    (ofText .notes t.notes ++ (ofText .state t.state ++ []))))

def RequirementText.sections (t : RequirementText) : Description :=
  ofText .summary t.summary ++ (ofText .scope t.scope ++ (ofText .outOfScope t.outOfScope ++
    (ofConfirm t.confirm ++ (ofText .technical t.technical ++ (ofText .limits t.limits ++
      (ofText .trust t.trust ++ (ofText .notes t.notes ++ (ofText .state t.state ++ []))))))))

def ConditionText.sections (t : ConditionText) : Description :=
  ofText .summary t.summary ++ (ofScene t.scene ++ (ofText .scope t.scope ++
    (ofText .outOfScope t.outOfScope ++ (ofConfirm t.confirm ++ (ofText .technical t.technical ++
      (ofText .method t.method ++ (ofText .limits t.limits ++ (ofText .trust t.trust ++
        (ofText .implementation t.implementation ++ (ofText .notes t.notes ++
          (ofText .state t.state ++ (ofText .notFormal t.notFormal ++ []))))))))))))

/-! ### Nothing is lost and nothing changes its role -/

def at? (d : Description) (r : Role) : Option Content := (d.find? (·.role == r)).map (·.content)

def textAt (d : Description) (r : Role) : Text :=
  match at? d r with
  | some (.text t) => t
  | _ => []

def sceneAt (d : Description) : Option Scene :=
  match at? d .scene with
  | some (.scene s) => some s
  | _ => none

def confirmAt (d : Description) : List Confirm :=
  match at? d .confirm with
  | some (.confirm cs) => cs
  | _ => []

private theorem at?_ofText (r r' : Role) (t : Text) (d : Description) :
    at? (ofText r' t ++ d) r = if r' = r ∧ t ≠ [] then some (.text t) else at? d r := by
  cases t <;> by_cases h : r' = r <;> simp [ofText, at?, h]

private theorem at?_ofScene (r : Role) (s : Option Scene) (d : Description) :
    at? (ofScene s ++ d) r =
      match s with
      | some s => if .scene = r then some (.scene s) else at? d r
      | none => at? d r := by
  cases s <;> by_cases h : Role.scene = r <;> simp [ofScene, at?, h]

private theorem at?_ofConfirm (r : Role) (cs : List Confirm) (d : Description) :
    at? (ofConfirm cs ++ d) r = if .confirm = r ∧ cs ≠ [] then some (.confirm cs) else at? d r := by
  cases cs <;> by_cases h : Role.confirm = r <;> simp [ofConfirm, at?, h]

private theorem at?_nil (r : Role) : at? [] r = none := rfl

private theorem textAt_if (t : Text) :
    (match (if t = [] then none else some (Content.text t)) with
      | some (.text t) => t
      | _ => []) = t := by
  by_cases h : t = [] <;> simp [h]

def ConditionText.ofSections (d : Description) : ConditionText :=
  { summary := textAt d .summary, scene := sceneAt d, scope := textAt d .scope
    outOfScope := textAt d .outOfScope, confirm := confirmAt d, technical := textAt d .technical
    method := textAt d .method, limits := textAt d .limits, trust := textAt d .trust
    implementation := textAt d .implementation, notes := textAt d .notes, state := textAt d .state
    notFormal := textAt d .notFormal }

def RequirementText.ofSections (d : Description) : RequirementText :=
  { summary := textAt d .summary, scope := textAt d .scope
    outOfScope := textAt d .outOfScope, confirm := confirmAt d, technical := textAt d .technical
    limits := textAt d .limits, trust := textAt d .trust
    notes := textAt d .notes, state := textAt d .state }

def OverviewText.ofSections (d : Description) : OverviewText :=
  { summary := textAt d .summary, scope := textAt d .scope, outOfScope := textAt d .outOfScope
    confirm := confirmAt d, limits := textAt d .limits, notes := textAt d .notes
    state := textAt d .state }

def OutlineText.ofSections (d : Description) : OutlineText :=
  { summary := textAt d .summary, scope := textAt d .scope, outOfScope := textAt d .outOfScope
    notes := textAt d .notes, state := textAt d .state }

/-- **条件の説明は、役割つきの節の並びから、そのまま復元できる。** 表示のために共通の形に直しても、
書かれた文が落ちることも、別の役割に移ることも無い。

変数:
* `t` — 条件の説明。例: 概要と利用シーンだけを書いた説明 -/
theorem ConditionText.ofSections_sections (t : ConditionText) : ofSections t.sections = t := by
  obtain ⟨summary, scene, scope, outOfScope, confirm, technical, method, limits, trust,
    implementation, notes, state, notFormal⟩ := t
  simp only [ofSections, sections, textAt, sceneAt, confirmAt, at?_ofText, at?_ofScene,
    at?_ofConfirm, at?_nil, reduceCtorEq, false_and, true_and, ↓reduceIte, ne_eq, ite_not]
  cases scene <;> by_cases h : confirm = [] <;> simp [textAt_if, h]

/-- **要件の説明は、役割つきの節の並びから、そのまま復元できる。**

変数:
* `t` — 要件の説明。例: 対象外だけを書いた説明 -/
theorem RequirementText.ofSections_sections (t : RequirementText) : ofSections t.sections = t := by
  obtain ⟨summary, scope, outOfScope, confirm, technical, limits, trust, notes, state⟩ := t
  simp only [ofSections, sections, textAt, confirmAt, at?_ofText,
    at?_ofConfirm, at?_nil, reduceCtorEq, false_and, true_and, ↓reduceIte, ne_eq, ite_not]
  by_cases h : confirm = [] <;> simp [textAt_if, h]

/-- **プロジェクトと要件体系の説明は、役割つきの節の並びから、そのまま復元できる。**

変数:
* `t` — プロジェクトの説明。例: 概要と対象外を書いた説明 -/
theorem OverviewText.ofSections_sections (t : OverviewText) : ofSections t.sections = t := by
  obtain ⟨summary, scope, outOfScope, confirm, limits, notes, state⟩ := t
  simp only [ofSections, sections, textAt, confirmAt, at?_ofText,
    at?_ofConfirm, at?_nil, reduceCtorEq, false_and, true_and, ↓reduceIte, ne_eq, ite_not]
  by_cases h : confirm = [] <;> simp [textAt_if, h]

/-- **目的・目標・手段の説明は、役割つきの節の並びから、そのまま復元できる。**

変数:
* `t` — 目標の説明。例: 補足だけを書いた説明 -/
theorem OutlineText.ofSections_sections (t : OutlineText) : ofSections t.sections = t := by
  obtain ⟨summary, scope, outOfScope, notes, state⟩ := t
  simp only [ofSections, sections, textAt, at?_ofText,
    at?_nil, reduceCtorEq, false_and, true_and, ↓reduceIte, ne_eq, ite_not]
  simp [textAt_if]

/-! Two descriptions with the same sections are the same description. -/

/-- 題名: 条件の説明の節の並びが同じなら、説明は同じである（どの欄の内容も落ちない） -/
theorem ConditionText.sections_inj {a b : ConditionText} : a.sections = b.sections ↔ a = b :=
  ⟨fun h => by rw [← a.ofSections_sections, h, b.ofSections_sections], fun h => h ▸ rfl⟩

/-- 題名: 要件の説明の節の並びが同じなら、説明は同じである（どの欄の内容も落ちない） -/
theorem RequirementText.sections_inj {a b : RequirementText} : a.sections = b.sections ↔ a = b :=
  ⟨fun h => by rw [← a.ofSections_sections, h, b.ofSections_sections], fun h => h ▸ rfl⟩

/-- 題名: プロジェクトの説明の節の並びが同じなら、説明は同じである（どの欄の内容も落ちない） -/
theorem OverviewText.sections_inj {a b : OverviewText} : a.sections = b.sections ↔ a = b :=
  ⟨fun h => by rw [← a.ofSections_sections, h, b.ofSections_sections], fun h => h ▸ rfl⟩

/-- 題名: 目的・目標・手段の説明の節の並びが同じなら、説明は同じである（どの欄の内容も落ちない） -/
theorem OutlineText.sections_inj {a b : OutlineText} : a.sections = b.sections ↔ a = b :=
  ⟨fun h => by rw [← a.ofSections_sections, h, b.ofSections_sections], fun h => h ▸ rfl⟩

/-! ## Problems of the display -/

/-- A problem of how something is described. It concerns the display only.

意味: 説明の書き方の構造上の問題。表示の品質の問題であり、証明や検証の成否とは関係が無い。

例: 利用シーンの「誰が」が空。 -/
inductive Fault where
  /-- The name (title) is empty. -/
  | noName
  /-- A text, a heading or an item of a list with nothing but blanks. -/
  | emptyText (role : Role)
  | emptyList (role : Role)
  /-- A heading that is followed by another heading or by nothing. -/
  | bareHeading (role : Role) (heading : String)
  /-- A part of the usage scene is empty: `who`, `situation` or `wants`. -/
  | scenePart (part : String)
  /-- The same paragraph in two places of one description. -/
  | repeated (text : String)
  /-- Both a free text and a structured summary are written. -/
  | twoSummaries
  /-- A role that has no place in a description of this kind (a usage scene in a
  documentation comment). -/
  | roleNotHere (role : Role)
  /-- A documentation comment explains a variable the declaration does not have. -/
  | noSuchVariable (name : String)
  | repeatedVariable (name : String)
  /-- A line of the list of variables of a documentation comment that does not have the form
  ``* `name` — role``, or text on the line of the label `変数:` itself. -/
  | malformedVariable (line : String)
  /-- The summary says nothing but the name (the title or the text of a condition) again. -/
  | summaryRepeatsName
  /-- A text for people — a description, a title, a purpose, the words of a condition — cannot
  be read (it is not written as a literal, for example); it is shown as not written. -/
  | unreadable (why : String)
  /-- The title of a declaration is not one paragraph of one line of text (it has a list, a
  heading, or more than one paragraph). -/
  | titleNotOneLine
  /-- Two titles are written for one declaration. -/
  | twoTitles
  /-- A requirement or a proposition of the author uses the identifier reserved for normal
  execution. `verify` and `check` refuse it (`Spec.Problem.reservedRequirement`). -/
  | reservedIdentifier (id : String)
  deriving DecidableEq, Repr

def blank (s : String) : Bool := s.all (·.isWhitespace)

def blockFaults (r : Role) : Text → List Fault
  | [] => []
  | .heading h :: rest =>
    (if blank h then [.emptyText r] else
      match rest with
      | [] | .heading _ :: _ => [.bareHeading r h]
      | _ => []) ++ blockFaults r rest
  | .paragraph p :: rest => (if blank p then [.emptyText r] else []) ++ blockFaults r rest
  | .list items :: rest =>
    (if items.isEmpty then [.emptyList r] else if items.any blank then [.emptyText r] else []) ++
      blockFaults r rest

def Scene.faults (s : Scene) : List Fault :=
  [("who", s.who), ("situation", s.situation), ("wants", s.wants)].filterMap fun p =>
    if blank p.2 then some (.scenePart p.1) else none

def Content.faults (r : Role) : Content → List Fault
  | .text t => blockFaults r t
  | .scene s => s.faults
  | .confirm cs => if cs.any (blank ·.what) then [.emptyText r] else []
  | .variables vs => if vs.any fun v => blank v.name || blank v.role then [.emptyText r] else []

def paragraphs (d : Description) : List String :=
  d.flatMap fun s =>
    match s.content with
    | .text t => t.flatMap fun
      | .paragraph p => [p]
      | .list items => items
      | .heading _ => []
    | .confirm cs => cs.map (·.what)
    | _ => []

/-- The problems of a description, by its structure alone.

意味: 説明 1 つの、構造から分かる書き方の問題の一覧。書いた文が正しいか、分かりやすいかは判定しない。

例: 見出しだけで本文の無い節があれば「見出しに中身が無い」。 -/
def faults (d : Description) : List Fault :=
  d.flatMap (fun s => s.content.faults s.role) ++
    (let ps := (paragraphs d).filter (!blank ·)
     (ps.filter fun p => decide (1 < ps.count p)).eraseDups.map .repeated)

def Fault.key : Fault → String
  | .noName => "no-name" | .emptyText _ => "empty-text" | .emptyList _ => "empty-list"
  | .bareHeading _ _ => "bare-heading" | .scenePart _ => "scene-part" | .repeated _ => "repeated"
  | .twoSummaries => "two-summaries" | .roleNotHere _ => "role-not-here"
  | .noSuchVariable _ => "no-such-variable" | .repeatedVariable _ => "repeated-variable"
  | .malformedVariable _ => "malformed-variable" | .summaryRepeatsName => "summary-repeats-name"
  | .unreadable _ => "unreadable" | .titleNotOneLine => "title-not-one-line"
  | .twoTitles => "two-titles" | .reservedIdentifier _ => "reserved-identifier"

/-- What the problem is about: a role, a part of the scene, a text or a variable. -/
def Fault.subject : Fault → String
  | .noName | .twoSummaries | .summaryRepeatsName | .titleNotOneLine | .twoTitles => ""
  | .emptyText r | .emptyList r | .roleNotHere r => r.key
  | .bareHeading _ h => h
  | .scenePart p => p
  | .repeated t => t
  | .noSuchVariable n | .repeatedVariable n => n
  | .malformedVariable l => l
  | .unreadable w => w
  | .reservedIdentifier i => i

/-- 意味: 書き方の問題を、1 行の文にしたもの。 -/
def Fault.describe : Fault → String
  | .noName => "the name is empty"
  | .emptyText r => "an empty text in the section " ++ r.key
  | .emptyList r => "an empty list in the section " ++ r.key
  | .bareHeading r h => "the heading \"" ++ h ++ "\" in the section " ++ r.key ++ " has nothing under it"
  | .scenePart p => "the usage scene has an empty part: " ++ p
  | .repeated t => "the same text is written twice: " ++ t
  | .twoSummaries => "both a free text and a structured summary are written"
  | .roleNotHere r => "the section " ++ r.key ++ " has no place here"
  | .noSuchVariable n => "a variable is explained that the declaration does not have: " ++ n
  | .repeatedVariable n => "a variable is explained twice: " ++ n
  | .malformedVariable l => "a line under the label of the variables is not of the form * `name` — role, and is not shown as a variable: " ++ l
  | .summaryRepeatsName => "the summary only repeats the name (the title or the text of the condition)"
  | .unreadable w => "a text for people cannot be read and is shown as not written: " ++ w
  | .titleNotOneLine => "the title is not one line of text (it has a list, a heading or more than one paragraph)"
  | .twoTitles => "two titles are written"
  | .reservedIdentifier i => "the identifier " ++ i ++ " is reserved for the requirement of normal execution that Flowtract adds; verify and check refuse a requirement system that uses it"

/-- **構造化した説明を何も書かなければ、書き方の問題も報告されない。** これまでの書き方のままの
プロジェクトに、移行を求めない。 -/
theorem faults_nil : faults [] = [] := rfl

end Flowtract.Describe

import Flowtract.Describe.Ja

/-!
# Flowtract.Describe.Doc — labelled paragraphs of a documentation comment

A definition, a function, a statement or an assumption is described where it is
declared: in its documentation comment. The roles of `Flowtract.Describe` are written
there as labelled paragraphs: a paragraph whose first line begins with the label of a
role (`Flowtract.Describe.Ja.label`) and a colon, for example `信頼境界: ...`. It ends at
the next blank line. A line that begins with `* ` is an item of a list. `変数:` is
followed by one line per variable, ``* `name` — role。例: example``.

Text under no label stays what it was: part of the comment, shown as written. Nothing
has to be labelled.
-/

namespace Flowtract.Describe.Doc

/-- The roles that may be labelled in a documentation comment. A usage scene belongs to a
condition of a requirement and not to a declaration; it is recognised so that it can be
reported (`Fault.roleNotHere`).

意味: 宣言の説明文で、名前を付けて書ける役割。 -/
def roles : List Role := Role.all.filter (· != .unstructured)

/-- The label a line begins with, and the rest of the line. -/
def labelled (line : String) : Option (Role × String) :=
  roles.findSome? fun r =>
    [":", "："].findSome? fun c =>
      (line.dropPrefix? (Ja.label r ++ c)).map fun s => (r, s.toString.trimAscii.toString)

/-- Two lines of a paragraph put together: no blank where either side of the break is not
ASCII (Japanese text), one blank otherwise. -/
def join (a b : String) : String :=
  let ascii (c : Option Char) := match c with | some c => c.toNat < 128 | none => false
  a ++ (if ascii a.back? && ascii b.front? then " " else "") ++ b

/-- The lines of a paragraph as blocks: lines that begin with `* ` are the items of a list
(a following line without the mark continues the item), the others one paragraph. -/
def blocks (lines : List String) : Text :=
  let step := fun (acc : List Block) (l : String) =>
    match l.dropPrefix? "* ", acc with
    | some i, .list items :: rest => Block.list (items ++ [i.toString.trimAscii.toString]) :: rest
    | some i, acc => .list [i.toString.trimAscii.toString] :: acc
    | none, .list items :: rest =>
      match items.reverse with
      | last :: front => .list (join last l :: front).reverse :: rest
      | [] => .paragraph l :: rest
    | none, .paragraph p :: rest => .paragraph (join p l) :: rest
    | none, acc => .paragraph l :: acc
  ((lines.filter (· ≠ "")).foldl step []).reverse

/-- One line of the list of variables. -/
def variable? (line : String) : Option Variable := do
  let rest ← line.dropPrefix? "* `"
  match rest.toString.splitOn "` — " with
  | name :: role@(_ :: _) =>
    match ("` — ".intercalate role).splitOn "。例: " with
    | r :: ex@(_ :: _) => some ⟨name, r, "。例: ".intercalate ex⟩
    | r => some ⟨name, "。例: ".intercalate r, ""⟩
  | _ => none

/-- The lines of the list of variables as items: a line that begins with `* ` begins an item,
a following line without the mark continues it (a long line wrapped). The lines before the
first item belong to no item. -/
def variableItems (lines : List String) : List String × List String :=
  let (loose, items) := lines.foldl
    (fun (loose, items) l =>
      if l.startsWith "* " then (loose, l :: items)
      else match items with
        | last :: rest => (loose, join last l :: rest)
        | [] => (l :: loose, []))
    (([] : List String), ([] : List String))
  (loose.reverse, items.reverse)

/-- The variables of the list, and the lines that are not read as one: a line before the first
item, and an item that is not of the form ``* `name` — role``. -/
def variablesOf (lines : List String) : List Variable × List String :=
  let (loose, items) := variableItems lines
  (items.filterMap variable?, loose ++ items.filter fun l => (variable? l).isNone)

/-- The paragraphs of a text: maximal runs of lines that are not blank. -/
def paragraphs (doc : String) : List (List String) :=
  let lines := (doc.splitOn "\n").map fun l => l.trimAscii.toString
  let (last, done) := lines.foldl
    (fun (cur, done) l => if l = "" then ([], if cur.isEmpty then done else cur.reverse :: done)
      else (l :: cur, done)) (([] : List String), ([] : List (List String)))
  (if last.isEmpty then done else last.reverse :: done).reverse

/-- The labelled paragraphs of a documentation comment, as a description, in the order they
are written.

意味: 説明文のうち、役割の名前を付けて書かれた段落を、役割つきの節の並びにしたもの。名前の付いて
いない文は含まない。

例: 「信頼境界: 解析器の正しさ。」という段落からは、役割が信頼境界の節が 1 つできる。 -/
def sections (doc : String) : Description :=
  (paragraphs doc).filterMap fun
    | [] => none
    | first :: rest =>
      (labelled first).map fun (r, text) =>
        if r = .variables then ⟨r, .variables (variablesOf rest).1⟩
        else ⟨r, .text (blocks (text :: rest))⟩

/-- The sections besides title, meaning, example and variables, and without a usage scene, which
has no place in a documentation comment (it is reported, `Fault.roleNotHere`, and its text stays
in the comment as written). -/
def others (doc : String) : Description :=
  (sections doc).filter fun s => !([.title, .meaning, .example, .variables, .scene].contains s.role)

/-- The human title of a declaration: the paragraph labelled `題名:` of its documentation
comment, if there is exactly one such section and it is one paragraph (the lines of the
paragraph joined as in any other section). Otherwise none: a title that is not of this form is
reported (`Fault.titleNotOneLine`, `Fault.twoTitles`) and not shown as a heading.

意味: 宣言の人向けの題名。説明文の「題名:」の段落。題名の節がちょうど 1 つで、段落 1 つのときだけ。

例: 「題名: 検証が成立したときに SQL の実行結果が満たす性質」からは、その文。 -/
def title? (doc : String) : Option String :=
  match ((sections doc).filter (·.role == .title)).map (·.content) with
  | [Content.text [Block.paragraph p]] => if blank p then none else some p
  | _ => none

/-- The faults of the title sections of a comment. -/
def titleFaults (doc : String) : List Fault :=
  match ((sections doc).filter (·.role == .title)).map (·.content) with
  | [] => []
  | [Content.text [Block.paragraph _]] => []
  | [_] => [.titleNotOneLine]
  | _ => [.twoTitles]

/-- The variables one line explains: several of them may share a line (`` `a`、`b` ``). -/
def Variable.names (v : Variable) : List String := v.name.splitOn "`、`"

/-- Whether a declaration with these variables has the one a comment names. Of several
variables with the same name, the second is written `x#2`, the third `x#3`. -/
def hasVariable (names : List String) (v : String) : Bool :=
  names.contains v ||
    match v.splitOn "#" with
    | [x, k] => k.toNat?.any fun k => decide (2 ≤ k ∧ k ≤ names.count x)
    | _ => false

/-- The text under the label `変数:` that is not read as a variable: text on the line of the
label itself, a line before the first item, and an item that is not of the form
``* `name` — role``. It is not lost from the page (the comment is shown as written), but it
is missing from the structured list, and the check says so. -/
def malformedVariables (doc : String) : List String :=
  (paragraphs doc).flatMap fun
    | [] => []
    | first :: rest =>
      match labelled first with
      | some (.variables, text) => (if text.isEmpty then [] else [text]) ++ (variablesOf rest).2
      | _ => []

/-- The display problems of a documentation comment. `names`: the names of the variables
of the declaration, a repeated one as often as it occurs; `none`: not known (nothing is said
about names then). -/
def faults (doc : String) (names : Option (List String)) : List Fault :=
  let d := sections doc
  let vs := d.flatMap fun s => match s.content with | .variables vs => vs.flatMap Variable.names | _ => []
  (d.filter (·.role == .scene)).map (fun s => .roleNotHere s.role) ++
    Describe.faults (others doc) ++ titleFaults doc ++
    (if (sections doc).any (fun s => s.role == .title) && (title? doc).isNone &&
        (titleFaults doc).isEmpty then [.emptyText .title] else []) ++
    (vs.eraseDups.filter fun v => decide (1 < vs.count v)).map .repeatedVariable ++
    (malformedVariables doc).map .malformedVariable ++
    match names with
    | none => []
    | some ns => (vs.eraseDups.filter (!hasVariable ns ·)).map .noSuchVariable

-- A comment with a section of every treatment: an unlabelled paragraph, a list, variables
-- (evaluated when this file is compiled; an example of the rules above, not a theorem).
#guard sections "本文。\n\n意味: 一行目\n二行目。\n\n信頼境界: 次を信頼する。\n* 解析器\n* カーネル\n\n変数:\n* `x` — 入力。例: 3" ==
    [⟨.meaning, .text [.paragraph "一行目二行目。"]⟩,
     ⟨.trust, .text [.paragraph "次を信頼する。", .list ["解析器", "カーネル"]]⟩,
     ⟨.variables, .variables [⟨"x", "入力", "3"⟩]⟩]

-- A title is one paragraph; its wrapped lines are joined.
#guard title? "**定理**。\n\n題名: 検証が成立したときに\n実行結果が満たす性質\n\n意味: …" ==
    some "検証が成立したときに実行結果が満たす性質"
#guard title? "題名:\n* 一つ目" == none
#guard titleFaults "題名: a\n\n題名: b" == [.twoTitles]

-- Lines under `変数:` that are not read as a variable are reported, not dropped silently.
#guard malformedVariables "変数: `x` は入力\n* x - 入力\n* `y` — 出力" == ["`x` は入力", "* x - 入力"]
-- A wrapped line continues its item.
#guard sections "変数:\n* `x` — 入力。\n例: 3" == [⟨.variables, .variables [⟨"x", "入力", "3"⟩]⟩]

end Flowtract.Describe.Doc

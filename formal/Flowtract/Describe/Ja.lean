import Flowtract.Describe

/-!
# Flowtract.Describe.Ja — the Japanese words of the structured descriptions

The only place with words of a human language for the roles of
`Flowtract.Describe`: the label of every role. The catalog data carries the labels
(`roles`), so that a page composes none; a documentation comment names its sections by
the same labels (`Flowtract.Describe.Doc`). Another language is another table.

`plain` writes a description as one text, for a place that shows texts only.
-/

namespace Flowtract.Describe.Ja

/-- 意味: 役割の、画面と説明文で使う名前。 -/
def label : Role → String
  | .title => "題名" | .summary => "概要" | .scene => "利用シーン" | .meaning => "意味" | .example => "例"
  | .variables => "変数" | .scope => "対象範囲" | .outOfScope => "対象外"
  | .confirm => "外部で確認すること" | .technical => "技術的な説明" | .method => "証明の方法"
  | .limits => "モデルの限界" | .trust => "信頼境界" | .implementation => "実装上の注意"
  | .notes => "補足" | .state => "開発の状態"
  | .notFormal => "形式化していない理由" | .unstructured => "説明"

/-- The heading of a role on the page. It is the label, except where the label could be taken
for something Flowtract derives: what an author lists to confirm outside is headed as written
by the author, so that it is not taken for the assumptions that a verification report lists as
needing outside confirmation (those are derived from the proofs).

意味: 画面での役割の見出し。ふつうは名前と同じ。作成者が挙げた「外部で確認すること」は、検証の報告が
証明から求める「外部で確認が必要な前提」と取り違えないよう、作成者が挙げたものと分かる見出しにする。 -/
def heading : Role → String
  | .confirm => "作成者が挙げた、外部で確認すること"
  | r => label r

/-- The names of the parts of a usage scene. -/
def who : String := "誰が"
def situation : String := "状況"
def wants : String := "したいこと"
/-- The name of the example of how something is confirmed. -/
def how : String := "確認のしかたの例"
/-- The names of the assumptions of a requirement system, where they are listed with a
requirement. -/
def commonAssumptions : String := "全命題に共通の前提"
def assumptions : String := "命題ごとの前提"

/-- **The labels tell the roles apart.** -/
theorem label_injective (a b : Role) (h : label a = label b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

/-- **The headings tell the roles apart.** -/
theorem heading_injective (a b : Role) (h : heading a = heading b) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

def blockLines : Block → List String
  | .heading h => [h]
  | .paragraph p => [p]
  | .list items => items.map ("・" ++ ·)

def contentLines : Content → List String
  | .text t => t.flatMap blockLines
  | .scene s => [who ++ ": " ++ s.who, situation ++ ": " ++ s.situation, wants ++ ": " ++ s.wants]
  | .confirm cs => cs.map fun c =>
      "・" ++ c.what ++ (if c.how.isEmpty then "" else "（" ++ how ++ ": " ++ c.how ++ "）")
  | .variables vs => vs.map fun v =>
      "・" ++ v.name ++ " — " ++ v.role ++ (if v.ex.isEmpty then "" else "。例: " ++ v.ex)

def sectionLines (s : Section) : List String :=
  match s.role with
  | .summary | .unstructured => contentLines s.content
  | r => ("【" ++ heading r ++ "】") :: contentLines s.content

/-- A description as one text, every section under its label.

意味: 説明全体を 1 つの文章にしたもの。節ごとに名前を付け、書かれた文をそのまま並べる。 -/
def plain (d : Description) : String := "\n".intercalate (d.flatMap sectionLines)

/-- The one text shown where only a text can be shown: the free text of the earlier form,
followed by the structured description.

意味: 文章しか表示できない場所に出す文。これまでの形の説明文に、構造化した説明を続けたもの。 -/
def shown (about : String) (d : Description) : String :=
  if d.isEmpty then about else if about.isEmpty then plain d else about ++ "\n" ++ plain d

/-- **これまでの形だけで書かれた説明は、1 文字も変わらずに表示される。**

変数:
* `about` — これまでの形の説明文。例: 「返品を除いて数える。」 -/
theorem shown_unmigrated (about : String) : shown about [] = about := rfl

/-- The whole description of something that may also have a free text of the earlier form:
that text comes first, with a role of its own. Nothing if no structured description is
written (the free text is then shown as before).

意味: これまでの形の説明文も持つ対象の、説明の全体。構造化した説明が無ければ空。 -/
def whole (about : String) (d : Description) : Description :=
  if d.isEmpty || about.isEmpty then d else ⟨.unstructured, .text [.paragraph about]⟩ :: d

/-- The characters of a text that count when two texts are compared for repetition: without
blanks and full stops. -/
def squeeze (s : String) : List Char :=
  s.toList.filter fun c => !c.isWhitespace && c != '。' && c != '.'

/-- Whether the summary of a description is nothing but the name again (compared without
blanks and full stops). A summary that says the same in other words is not detected: that
only a person can judge. -/
def repeatsName (name : String) (d : Description) : Bool :=
  !blank name &&
    match textAt d .summary with
    | [] => false
    | t => squeeze (String.join (t.flatMap blockLines)) == squeeze name

/-- The problems of a description with its optional name and its free text. -/
def textFaults (name about : String) (d : Description) : List Fault :=
  (if !blank about && d.any (·.role == .summary) then [.twoSummaries] else []) ++
    (if repeatsName name d then [.summaryRepeatsName] else []) ++ faults d

/-- The problems of a description with its name, which must be written, and its free text. -/
def faultsOf (name about : String) (d : Description) : List Fault :=
  (if blank name then [.noName] else []) ++ textFaults name about d

end Flowtract.Describe.Ja

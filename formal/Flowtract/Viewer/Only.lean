import Flowtract.Viewer.Requirement

/-!
# Flowtract.Viewer.Only — the list of requirements with only those the difference names

Which requirement differs is the judgement of `Flowtract.Catalog` that every sign of a difference shows (`Project.mark?`);
there is no other rule here. That the list is narrowed, how many it leaves out and the way back stand above it.
-/

namespace Flowtract.Viewer

open Flowtract.Adapter (Json)

/-- The name under which the tab keeps that the list shows only what differs. -/
def ONLY : String := "only-diff"

/-- The requirements the difference names. -/
def Project.marked (P : Project) : List Req := P.reqs.toList.filter fun r => (P.mark? r.item).isSome

/-- The requirements the list shows. -/
def Project.listed (P : Project) (only : Bool) : List Req := if only && P.delta.isSome then P.marked else P.reqs.toList

/-- The requirements without a mark that have a proposition of which only what is written for people differs. -/
def Project.quiet (P : Project) (D : Delta) : List Req :=
  P.reqs.toList.filter fun r => (P.mark? r.item).isNone && r.statements.any fun s => J.has s "name" && D.texts (J.s s "name")

/-- The requirements without a mark that have an unchanged proposition whose readings differ, or could not be compared, for more than
their words. -/
def Project.unsettled (P : Project) (D : Delta) : List Req :=
  P.reqs.toList.filter fun r => (P.mark? r.item).isNone && r.statements.any fun s => J.has s "name" && D.unsettled (J.s s "name")

def unsettledText (n : Nat) : String :=
  s!"印の無い要件のうち {n} 件には、Lean の文は同じで、読み下しの違いが言い回しだけとは言えない命題か、読み下しを比べていない命題があります。"

def unmadeText (D : Delta) : String := "・".intercalate D.unmade ++ "の読み下しを作れなかったため、読み下しは、どの命題でも比べていません。読み下しの言い回しだけが変わった命題があっても、ここには示せません。"

/-- That no reading was compared, where the readings of a side could not be made: what then is missing on the page. -/
def Delta.unmadeWarn (D : Delta) : H := when (!D.unmade.isEmpty) [warn [.text (unmadeText D)]]

def quietText (n : Nat) : String := s!"印の無い要件のうち {n} 件には、命題は同じで、題名・説明文や読み下しの言い回しだけが違うものがあります。"
def goneText (n : Nat) : String := s!"削除された要件 {n} 件は、この一覧にはありません。"

/-- Above the list: the way to the requirements that differ, or the way back and how many are not shown. The button stands first in
both, so that it stays the same element of the page and keeps the keyboard. -/
def onlyBar (P : Project) (only : Bool) : H :=
  match P.delta with
  | none => []
  | some D =>
    let gone := (J.l D.df "removed").length
    let quiet := (P.quiet D).length
    let see : Node := link (.project P.id .diff) ["差分を見る"]
    (if !only then [el .div [button [.keep ONLY true] [.text s!"差分の印がある要件だけを表示（{P.marked.length} 件）"]] "dbar"] else
     [el .div [button [.keep ONLY false] ["すべての要件を表示"],
        el .span [.text s!"差分の印がある要件だけを表示しています。印の無い要件 {P.reqs.size - P.marked.length} 件を隠しています。"]] "dbar"])
      ++ when (gone != 0) [meta' [.text (goneText gone), see]] ++ when (quiet != 0) [meta' [.text (quietText quiet), see]]
      ++ when (!(P.unsettled D).isEmpty) [warn [.text (unsettledText (P.unsettled D).length), see]] ++ D.unmadeWarn

end Flowtract.Viewer

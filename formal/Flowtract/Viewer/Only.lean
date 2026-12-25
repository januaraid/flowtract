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

/-- Above the list: the way to the requirements that differ, or the way back and how many are not shown. The button stands first in
both, so that it stays the same element of the page and keeps the keyboard. -/
def onlyBar (P : Project) (only : Bool) : H :=
  match P.delta with
  | none => []
  | some D =>
    let gone := (J.l D.df "removed").length
    if !only then [el .div [button [.keep ONLY true] [.text s!"差分の印がある要件だけを表示（{P.marked.length} 件）"]] "dbar"] else
    [el .div [button [.keep ONLY false] ["すべての要件を表示"],
        el .span [.text s!"差分の印がある要件だけを表示しています。印の無い要件 {P.reqs.size - P.marked.length} 件を隠しています。"]] "dbar"]
      ++ when (gone != 0) [meta' [.text s!"削除された要件 {gone} 件は、この一覧にはありません。", link (.project P.id .diff) ["差分を見る"]]]

end Flowtract.Viewer

import Flowtract.Verify.ReportJa
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Flowtract.Verify.ContractWords — the premise of every kind of contract has a Japanese text

The premise of a contract is put together from parts, and which parts it has depends on the contract (`Translate.contractAsks`). Its Japanese is found by comparing the whole text with the
combinations that `ReportJa.contractShapes` lists, so a combination that is missing there is shown in English only. Here the contracts are listed by everything the choice of the parts looks at, and
those the reading of the contracts accepts (`Translate.refusal`) are asked for, with and without a view that is read after the run. If one combination is missing, this file does not compile.

That the list below has a contract for every case of `contractAsks` is seen by reading the two; a new part of a premise that no text is known for is noticed here as well. Nothing of the product uses this file.
-/

namespace Flowtract.Verify.ContractWords

open Flowtract.Translate Flowtract.GoogleSql Flowtract.GoogleSql.Core
open Flowtract.Verify.ReportJa

/-- 意味: 契約の形を決めるものを組み合わせた契約の並び。相手の種類、形、効果、同じ結果の約束、引数の渡し方のどれも、少なくとも 1 つの例がある。 -/
def contracts : List ContractDecl :=
  let forms : List (Form × List String × Option Placement) := (.scalar [.string] .string, [], none) :: (.scalar [.float64] .float64, [], none) :: [SqlType.int64, .string].flatMap fun t =>
    [(.scalar [] t, [], none), (.scalar [.int64] t, [], none), (.aggregate [.int64] t, [], none), (.window [.int64] t, [], none)] ++
      [none, some .before, some .after].map (fun p => (.rowwise [.int64] [("r", t)], ["a"], p)) ++
      [(.table [.int64] [("r", t)], ["a"], none), (.tables [] [("r", t)], [], none), (.tables [[.int64], [.int64]] [("r", t)], ["a", "b"], none)]
  let made := ["CREATE FUNCTION d.f() RETURNS INT64 LANGUAGE js AS 'return 1'", "CREATE FUNCTION d.f(a ANY TYPE) LANGUAGE js AS 'return a'"].map definitionKey
  let callees : List Callee := (["", "p."].flatMap fun p => ⟨p ++ "d.f", none, ""⟩ :: ⟨"ML.PREDICT", some (p ++ "d.m"), ""⟩ :: made.map fun k => ⟨p ++ "d.f", none, k⟩) ++
    [⟨"AI.F", none, ""⟩, ⟨"DOT_PRODUCT", none, ""⟩, ⟨"SOUNDEX", none, ""⟩, ⟨"SIN", none, ""⟩, ⟨"node:p.d.t", none, ""⟩, ⟨"temp:p.d.t:f", none, "return 1"⟩, ⟨"temp:p.d.t:f", none, "library gs://b/l.js\nreturn 1"⟩]
  let effects : List (Option OutsideEffect) := none :: ["d.q", "p.d.q", "SELECT 1"].map fun t => some ⟨t, [], .nothing⟩
  let sames : List (Option Same) := none :: [Scope.statement, .run].flatMap fun k => [some ⟨k, none⟩, some ⟨k, some []⟩]
  let options : List (List SqlType × List String) := [([], []), ([.int64], []), ([], ["a"])]
  (withKnown (callees.flatMap fun k => forms.flatMap fun (f, is, p) => effects.flatMap fun e => sames.flatMap fun s => options.map fun (cs, os) =>
    { index := 0, callee := k, form := f, inputs := is, placement := p, consts := cs, options := os, rows := {}, same := s, effect := e, digest := "" })).filter
      (fun c => c.guarded || (refusal c).isEmpty) ++
    [{ base := [("a", .string)], query := [("b", .int64)] }, { base := [("a", .string)], query := [("b", .int64)], consts := [.string], options := ["column_to_search"] },
     { value := true, base := [("a", .string)], consts := [.string, .array .float64], options := ["column_to_search", "query_value"] }].map fun s : Searched => s.contract 0

/-- 意味: 契約の並び `cs` のどの前提も、`contractShapes` の組のどれかの、名前などが入る場所に値を入れたものであること。部分ごとに、どの定型の文かを求めて、その並びで比べる。 -/
def allWorded (cs : List ContractDecl) : Bool := Id.run do
  let mut number : Std.HashMap String Nat := {}
  for a in contractShapes.flatten do number := number.insertIfNew a.text number.size
  let parts := number.toList.map fun (t, i) => (t.splitOn hole, i)
  let shapes := Std.HashSet.ofList (contractShapes.map (·.map fun a => number[a.text]?))
  let mut known : Std.HashMap String (Option Nat) := {}
  for c in cs do
    for reader in [none, some "p.d.v"] do
      let mut shape := []
      for a in contractAsks "S.contracts" reader c do
        let t := a.text
        let n := known.getD t ((parts.find? fun p => fill p.1 (holes p.1 t) == t).map (·.2))
        known := known.insert t n
        shape := n :: shape
      if !shapes.contains shape.reverse || shape.contains none then return false
  return true

#guard allWorded contracts
-- The two that were missing on 2026-12-28, as whole texts.
#guard (contracts.filter takesRow).any (·.effect.isNone) && ((contracts.filter takesRow).take 2).all fun c => (ja (contractStatement "S.contracts" none c)).isSome

end Flowtract.Verify.ContractWords

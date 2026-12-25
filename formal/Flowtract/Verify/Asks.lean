import Flowtract.Translate.Render
import Flowtract.Translate.Delivered
import Flowtract.GoogleSql.Tree.Zone
import Flowtract.GoogleSql.Tree.Script.Passed

/-!
# Flowtract.Verify.Asks — the asks behind the text of an outside premise

A reading hands over its premises as texts. Every text without names in it is one of `knownAsks`, so that the asks it was built from are found
again (`asksOf`); a text that is not known is one ask by itself, and nothing of it is lost (`asksOf_full`).

意味: 前提の文から、それを組み立てた、確認することの一覧を引く。知らない文は、それ全体を、確認すること 1 つとする。
-/

namespace Flowtract.Verify

/-- 意味: 名前の入らない前提の文のそれぞれについて、確認することの一覧。 -/
def knownAsks : List (List Ask) :=
  [ Adapter.unmodifiedAsks, Adapter.noInterferenceAsks, Adapter.standardStatementsAsks, Adapter.retryAsks, Adapter.completeRunAsks,
    Adapter.compileStateAsks, Adapter.compileSameAsks, Adapter.versionAsks, Adapter.expirationAsks, Adapter.undeclaredExpirationAsks,
    Adapter.fullRefreshAsks, Adapter.ownMacrosAsks, GoogleSql.Tree.zoneAsks, GoogleSql.Tree.datetimeAsks, GoogleSql.Tree.keyAsks,
    Translate.inputsUnchangedAsks, Translate.rowsVisibleAsks, Translate.viewReadingAsks, Translate.materializedReadingAsks,
    Translate.staleReadingAsks, Translate.zoneReadingAsks, Translate.operationAsks, Translate.versionAsks, Translate.defaultCollationAsks,
    Translate.sqlValidityAsks, Translate.clockAsks, [Translate.sizeAsk .count], [Translate.sizeAsk .rowNumber], [Translate.sizeAsk .length] ]

/-- 意味: 前提の文 `t` が、確認するよう求めること。知らない文は、それ全体を 1 つとする（日本語は無い）。 -/
def asksOf (t : String) : List Ask := (knownAsks.find? (Ask.full · == t)).getD [{ en := t, ja := "" }]

/-- 題名: 前提の文から引いた、確認することの一覧の全文は、もとの文そのものである

変数:
* `t` — 前提の文 -/
theorem asksOf_full (t : String) : Ask.full (asksOf t) = t := by
  unfold asksOf
  cases h : knownAsks.find? (Ask.full · == t) with
  | none => simp [Ask.full, Ask.text]
  | some as => simpa using List.find?_some h

theorem asksOf_ne (t : String) : asksOf t ≠ [] := by
  have all : ∀ as ∈ knownAsks, as.isEmpty = false := by decide +kernel
  unfold asksOf
  cases h : knownAsks.find? (Ask.full · == t) with
  | none => simp
  | some as => intro e; have := all as (List.mem_of_find?_eq_some h); simp only [Option.getD_some] at e; rw [e] at this; cases this

end Flowtract.Verify

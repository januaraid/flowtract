import Flowtract.Verify
import Flowtract.Spec
import Flowtract.Verify.Cases
import Flowtract.GoogleSql.Core.Lib.Cast.Write
import Flowtract.GoogleSql.Core.Merge.Snapshot
import Shop.Inputs

namespace Shop

open Flowtract Flowtract.GoogleSql.Core

/-- 意味: 最終テーブルの行に求める性質。 -/
def Good (t : Table) : Prop := (∀ r ∈ t, ∃ n : Int, r[0]? = some (Value.int n)) ∧ (t.map (·[0]?)).Nodup

/-- 意味: 顧客の番号 `n` と時刻 `u` の記録の識別子。 -/
def scdOf (n u : Int) : String := Snapshot.recordId (String.ofList (intChars n)) u

/-- 意味: 有効な記録（終わりの時刻が NULL の行）。 -/
def isOpen (r : Row) : Bool := decide (r[7]? = some none)

/-- 題名: 実行の前の表は履歴で、1 人の顧客の有効な記録は、多くても 1 つ -/
def historyBefore : AssumptionDef := Flowtract.Verify.stateSatisfies "flowtract-fixture.staging_mart.customers_snapshot" fun t =>
  (∀ r ∈ t, ∃ n u, r[0]? = some (Value.int n) ∧ r[4]? = some (some (.str (scdOf n u))) ∧ r[5]? = some (some (.timestamp u)) ∧ r[6]? = some (some (.timestamp u))) ∧
    ((t.filter isOpen).map (·[0]?)).Nodup

/-- 題名: 元データでは、1 人の顧客は 1 行で、更新の時刻がある -/
def customersKeyed : AssumptionDef := Flowtract.Verify.stateSatisfies "flowtract-fixture.raw.customers" fun t =>
  (∀ r ∈ t, ∃ u, r[3]? = some (some (.timestamp u))) ∧ (t.map (·[0]?)).Nodup

/-- 意味: 列 0 の番号と列 `j` の時刻から作る識別子の、もとの文字列。 -/
def textAt (j : Nat) (r : Row) : Option (List UInt8) :=
  match r[(0 : Nat)]?, r[j]? with
  | some (some (.int n)), some (some (.timestamp u)) => some (Snapshot.idText (String.ofList (intChars n)) u)
  | _, _ => none

/-- 題名: 識別子のもとになる文字列のうち、実際に現れるものの中では、MD5 が衝突しない -/
def idsApart : AssumptionDef :=
  { tables := ["flowtract-fixture.raw.customers", "flowtract-fixture.staging_mart.customers_snapshot"]
    pred := fun db => Hash.NoCollision Hash.md5 (((db "flowtract-fixture.raw.customers").getD []).filterMap (textAt 3) ++
      ((db "flowtract-fixture.staging_mart.customers_snapshot").getD []).filterMap (textAt 5)) }

/-- 題名: 実行の後の表は、求める性質を満たす -/
def goodAfter : ReqDef :=
  { target := "flowtract-fixture.staging_mart.m6_current_customers"
    columns := [⟨"customer_id", .int64⟩, ⟨"email", .string⟩, ⟨"country", .string⟩, ⟨"valid_from", .timestamp⟩]
    post := fun _ t => Good t }

def systems : List Flowtract.Spec.System :=
  [ { target := "flowtract-fixture.staging_mart.m6_current_customers"
      title := "m6_current_customers"
      commonAssumptions := [``Shop.customersKeyed, ``Shop.historyBefore, ``Shop.idsApart]
      requirements :=
        [ { id := "R-01"
            title := "The rows are good."
            conditions :=
              [ { text := "The rows are good."
                  propositions := [ { id := "R-01.good", statement := ``Shop.goodAfter } ] } ] } ] } ]

end Shop

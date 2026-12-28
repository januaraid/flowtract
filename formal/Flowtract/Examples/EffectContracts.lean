import Flowtract.Translate.ContractsWritten

/-!
# Flowtract.Examples.EffectContracts — the contracts of processing outside a script that the guide shows

The definitions below are the source of the examples in docs/external-contracts.md: `scripts/WriteTables.lean` copies each of them, from its explanation to the next empty line, between
the lines `<!-- contract: name -->` and `<!-- contract end -->` of the guide, and `scripts/verify.sh` compares. The build checks here that the conversion accepts each of them.
-/

namespace Flowtract.Examples.EffectContracts

open Flowtract.GoogleSql.Core
-- Outside the namespace `Flowtract`, where a project stands, these names mean the same without this line
export Flowtract.GoogleSql.Core (Contract Value)

/-- 意味: 手続き p.d.load(day) の後の、テーブル p.d.loaded の内容。どの行の id も NULL でない。 -/
def loadedAfter : Contract where
  callee := { fn := "p.d.loaded_after_load" }
  form := .tables [[.int64], [.date]] [("id", .int64)]
  inputs := ["id", "day"]              -- p.d.orders の列 id と、CALL の 1 番目の引数
  allows := Clause.eachRow fun r => Clause.notNull 0 r
  effect := some { statement := "p.d.load", reads := ["p.d.orders"], gives := .table "p.d.loaded" }

/-- 意味: 手続き p.d.add() の後の p.d.log の行は、前からの行と、id が 1 以上の足した行。 -/
def logAfter : Contract where
  callee := { fn := "p.d.log_after_add" }
  form := .table [.int64] [("id", .int64)]
  inputs := ["id"]                     -- 処理の前の p.d.log の列
  allows := fun a t => ∃ added, t.Perm (a.rows ++ added) ∧ ∀ r ∈ added, ∃ n, r = [Value.int n] ∧ 1 ≤ n
  effect := some { statement := "p.d.add", reads := ["p.d.log"], gives := .table "p.d.log" }
  -- fails を書かなければ、いつでも失敗しうるので、正常実行は証明できない

/-- 意味: EXECUTE IMMEDIATE txt INTO x の後の x。同じ文字列なら、1 回の実行の中で同じ値。 -/
def value : Contract where
  callee := { fn := "p.d.value_of_text" }
  form := .tables [[.string]] [("v", .int64)]
  inputs := ["txt"]                    -- 実行する文字列
  rows := { min := 1, max := some 1 }
  effect := some { statement := "EXECUTE IMMEDIATE txt INTO x", gives := .result 0 }
  same := some ⟨.run, none⟩

/-- 意味: 手続き p.d.count_by_day(day, n) の後の n。同じ日付と n と、同じ id と day の行からは、1 回の実行の中で同じ値。 -/
def countByDay : Contract where
  callee := { fn := "p.d.count_of_day" }
  form := .tables [[.int64, .date], [.date, .int64]] [("n", .int64)]
  inputs := ["id", "day", "day", "n"]  -- p.d.orders の列 id と day、CALL の 2 つの引数
  rows := { min := 1, max := some 1 }
  effect := some { statement := "p.d.count_by_day", reads := ["p.d.orders"], gives := .result 1,
                   ignores := [("p.d.orders", "note")] }   -- note は、結果に影響しない
  same := some ⟨.run, none⟩

/-- 意味: 契約 `c` の、データの部分。 -/
def dataOf (c : Contract) : Translate.ContractDecl :=
  { index := 0, callee := c.callee, form := c.form, inputs := c.inputs, placement := c.placement, consts := c.consts, options := c.options, rows := c.rows
    same := c.same.map fun s => ⟨s.scope, s.columns⟩, digest := "", effect := c.effect, fixed := c.fixed }

/-- 意味: 示す契約と、その処理に渡す引数。 -/
def shown : List (Contract × List String) := [(loadedAfter, ["day"]), (logAfter, []), (value, ["txt"]), (countByDay, ["day", "n"])]

#guard (Translate.refusals (shown.map (dataOf ·.1))).isEmpty && shown.all fun x => (dataOf x.1).callable x.2 && decide ((dataOf x.1).Describes x.1)

end Flowtract.Examples.EffectContracts

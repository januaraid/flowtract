import Flowtract.Verify
import Own.Past.Requirements

/-! **WRITTEN BY HAND from the answer of `translate`, not by `instruct`.** It stands in for the generated module until `instruct` has written the real one;
`verify` makes the goals again from the artifacts in any case. NOTHING IS PROVED HERE. -/

namespace Own.Past.Goals

open Flowtract Flowtract.GoogleSql.Core

def model : Flowtract.Verify.Model :=
  { target := "flowtract-fixture.mart.a"
    inputs :=
  [ { table := "flowtract-fixture.raw.orders"
      columns := [ { name := "order_id", type := .int64 }, { name := "amount", type := .int64 }, { name := "day", type := .date } ] },
    { table := "flowtract-fixture.raw.orders@past"
      columns := [ { name := "order_id", type := .int64 }, { name := "amount", type := .int64 }, { name := "day", type := .date } ] } ]
    nodes := [
  ("flowtract-fixture.mart.a", .table
      (.project [(.col 0), (.col 1)] (.scan "flowtract-fixture.raw.orders@past"))
      [.int64, .int64]) ] }

def «O-01.rows».post : Prop :=
  Flowtract.Verify.postGoal model [] Own.Past.rows []

def «O-01.rows».post.sat : Prop :=
  Flowtract.Verify.satGoal model [] []

def normalExecution : Prop :=
  Flowtract.Verify.runGoal model [] []

def normalExecution.sat : Prop :=
  Flowtract.Verify.satGoal model [] []

end Own.Past.Goals

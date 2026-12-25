import Flowtract.Verify
import Own.Meta.Requirements

/-! **WRITTEN BY HAND from the answer of `translate`, not by `instruct`.** It stands in for the generated module until `instruct` has written the real one;
`verify` makes the goals again from the artifacts in any case. NOTHING IS PROVED HERE. -/

namespace Own.Meta.Goals

open Flowtract Flowtract.GoogleSql.Core

def model : Flowtract.Verify.Model :=
  { target := "flowtract-fixture.mart.a"
    inputs :=
  [ { table := "flowtract-fixture.raw.INFORMATION_SCHEMA.TABLES"
      columns := [ { name := "table_catalog", type := .string }, { name := "table_schema", type := .string }, { name := "table_name", type := .string },
        { name := "table_type", type := .string }, { name := "creation_time", type := .timestamp } ] } ]
    nodes := [
  ("flowtract-fixture.mart.a", .table
      (.project [(.col 2), (.col 4)] (.filter (.call .eq [(.col 3), (.lit .string (some (.str "BASE TABLE")))]) (.scan "flowtract-fixture.raw.INFORMATION_SCHEMA.TABLES")))
      [.string, .timestamp]) ] }

def «O-01.rows».post : Prop :=
  Flowtract.Verify.postGoal model [] Own.Meta.rows []

def «O-01.rows».post.sat : Prop :=
  Flowtract.Verify.satGoal model [] []

def normalExecution : Prop :=
  Flowtract.Verify.runGoal model [] []

def normalExecution.sat : Prop :=
  Flowtract.Verify.satGoal model [] []

end Own.Meta.Goals

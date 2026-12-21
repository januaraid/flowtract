# Changelog

What changes for the users of Flowtract, per build. The builds are **development builds**
(pre-releases): not stable versions, not a formal release. A later one may change commands,
output formats and the way specifications are written without keeping the earlier form; what
to do about it is then stated here. That something is listed here says nothing about its
correctness or about an approval.

## v0.1.0-dev.3

Compared with `v0.1.0-dev.2` (the two earlier development builds, `v0.1.0-dev.1` and
`v0.1.0-dev.2`, were withdrawn: notices of third-party components were missing from their
archives). The supported SQL is the same, very small fragment: per table or logical view one
`SELECT` over one table with an optional `WHERE`, values of type BOOL and INT64, a few
functions. Incremental tables, joins and aggregation are still refused.

### New

- **Output columns are part of the specification.** Every statement names the columns of the
  final table with type and order; a difference from the SQL (also an exchange of two columns
  of the same type) prevents an established verification.
- **REQUIRED columns are premises.** That a column of a declared input table with the mode
  REQUIRED holds no NULL is a premise of every goal, added by Flowtract and reported as a
  premise to confirm outside.
- **Commands for starting and for external AI.** `flowtract init` writes a new Lean project,
  `flowtract upgrade` reports (and with `--apply yes` makes) the change of an existing one to
  the installed release, `flowtract describe` describes the command line and the work, and
  `flowtract instruct` gives work packages for writing (`formalize`), changing (`amend`) and
  correcting (`repair --artifact requirement`) a requirement system besides `prove`. The
  archive has an Agent Skill in `skills/flowtract/`.
- **Saved verification results.** `flowtract verify --save-result <dir>` writes a deterministic
  document for review in Git; `flowtract docs --results <dir>` shows it in the catalog and says
  whether it agrees with the present object. A saved result may contain confidential SQL,
  schemas and data, and it is never evidence for a later verification.
- **The catalog** has a project overview with the purpose tree, a requirement list, requirement
  pages with a reading of every proposition in words (Japanese only), results, premises and
  counterexamples in place, a difference and a reference. `flowtract docs` also writes a quality
  check of titles and words (`quality.json`, `quality.txt`); it never affects `verify`.
- **Normal execution** is shown as a requirement that Flowtract adds to every requirement system.
  Its identifier `flowtract:normal-execution`, reserved for propositions before, is reserved for
  requirements too: a requirement of your own must not use it.

### Changed

- **The archives are smaller, and every command that runs a Lean program needs the Lean
  toolchain** (also `read`): the Lean programs use the shared libraries of the installed
  toolchain, which Flowtract finds by itself. Without the toolchain `read` ends with exit code 5
  and prints the command that installs it; it downloads nothing.
- The Lean package is a tag of its own, `lean-v<version>`, that holds the package only.
- Namespaces of the formal package: `Flowtract.Sql`, `Flowtract.Resolved` and
  `Flowtract.Analyzer` are `Flowtract.GoogleSql`, `Flowtract.GoogleSql.Resolved` and
  `Flowtract.GoogleSql.Analyzer`. The meaning is the same, the semantics digest is another one.
- Output formats: `flowtract-verify-output/4` (was `/2`), `flowtract-work-package/3` (was `/2`),
  `flowtract-check-output/3` (was `/2`). New: `flowtract-saved-result/4`,
  `flowtract-describe-output/1`, `flowtract-init-output/1`, `flowtract-upgrade-output/1`.
  Unchanged: `flowtract-read-output/2`, `flowtract-translate-output/2`,
  `flowtract-instruct-output/1`. The list of unused evidence (`unusedEvidence`) is gone from the
  report; it was always empty.
- A resource limit that is identified as the cause of an end is exit code 5 on every system; a
  build that fails for a cause that cannot be identified is 3.
- Packages the Lean project requires are looked at before `lake` is started; a missing or damaged
  one ends the run with the steps that repair it, and Flowtract does not fetch it.

### Migrating a project from v0.1.0-dev.1 or v0.1.0-dev.2

In this order (tried on the sample of `v0.1.0-dev.2`, on one Windows machine). `flowtract upgrade`
makes the change of step 1 and prints the other steps in the same order.

1. **The Lean package and the toolchain.** `flowtract upgrade --project <dir>` reports the change,
   `flowtract upgrade --project <dir> --apply yes` makes it: in `lakefile.toml` the line `rev`
   becomes `rev = "lean-v0.1.0-dev.3"` and the line `subDir = "formal"` goes; `lean-toolchain`
   names the toolchain of the release. Nothing else is changed. It changes nothing when the package
   is required by a local path (`path = …`), and leaves the entry alone when it has no `rev`. By hand,
   the entry is:

   ```toml
   [[require]]
   name = "flowtract-formal"
   git = "https://github.com/januaraid/flowtract"
   rev = "lean-v0.1.0-dev.3"
   ```

   Then remove `.lake/packages/flowtract-formal` of the project (the clone of the earlier form) and
   run `lake update flowtract-formal`, which leaves every other package at its revision. Do not run
   `lake build` yet: the project does not compile before the next steps.
2. **Names.** In the files you wrote, replace `Flowtract.Sql` by `Flowtract.GoogleSql`,
   `Flowtract.Resolved` by `Flowtract.GoogleSql.Resolved` and `Flowtract.Analyzer` by
   `Flowtract.GoogleSql.Analyzer`, in `import`, `open` and qualified names — also in names that
   `open Flowtract` shortened: `Sql.Row` is `GoogleSql.Row` now. `Flowtract.Schema` stays.
3. **Output columns.** For every final table write its columns once and use the list in every
   statement about the table — from what the readers of the table rely on, not copied from the SQL:

   ```lean
   def validOrdersColumns : List OutputColumn :=
     [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]
   -- in every ReqDef of the table:
   --   before: columns := [.int64, .int64, .int64]
   --   now:    columns := validOrdersColumns
   ```

   `flowtract check --artifact requirement --project <dir>` checks the structure of the result.
4. **The goals module.** Run `flowtract instruct --task prove …` with the options and the `--out`
   you used before. It writes three files again: `Goals.lean`, `flowtract-work-package.json` and
   `FLOWTRACT-INSTRUCTIONS.md`. If one of them was edited, it writes none of them and ends with exit
   code 3; delete the edited file if the edits are not needed, and run it again.
5. **Proofs.** The premise about a row of an input table now also says that REQUIRED columns are
   not NULL. Where a proof took the types of the row from it (`h r hr`), take its field:
   `(h r hr).typed`. Then `flowtract check --artifact proof …` lists what is left.
6. **Verify** with `flowtract verify …`; results of an earlier build are no evidence for this one.
7. **Saved results.** Development builds before this one saved none. If you saved results with a
   build from source, save them again with `flowtract verify … --save-result <dir>`: files of the
   formats `/1` to `/3` are listed as unusable, and any result made before the names changed asks
   for a new verification.
8. **Readers of the JSON output** of `verify`, `check` and `instruct`: accept the new format
   versions above and drop `unusedEvidence`.

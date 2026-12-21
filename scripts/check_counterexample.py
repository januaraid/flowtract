#!/usr/bin/env python3
"""End-to-end check of the checking of counterexamples by `flowtract verify` on the shop fixture (trust boundary, not a proof).

    python scripts/check_counterexample.py <flowtract-dev executable> <flowtract-verify executable>
                                           <flowtract-model executable> <analyzer bundle dir> <testdata/shop dir>
                                           [--samples <dir>]

Needs the Lean toolchain (`lake`, `lean`) on PATH and the formal package built, as scripts/check_verify.py
does, whose helpers this script uses. `--samples <dir>` copies the text and the JSON report of two scenes
(a violated business requirement, a run-time error) into the directory named.

What a counterexample is — that the input conforms to the declared schemas and satisfies the stated
assumptions, that the formal model permits the presented run, that the run violates the statement or is not
a success, and that all of this is about the model of this run — is decided by the definitions of the
formal specification (`Flowtract.Verify.postRefutes`, `runRefutes`, `Verify.Entry.refutes`) and by the Lean
kernel, which the verifier runs; this script repeats none of it. It checks that the real product path, from
compiled artifacts and a Lean project to the printed report, delivers those decisions, with fictional data:

* the counterexample committed in the fixture (`Shop.CounterexampleTest`: a statement the SQL of the fixture
  deliberately does not satisfy) is confirmed from the real Dataform artifact and from the real dbt compile
  results: exit code 1, the result `counterexample`, the same data in both reports; `instruct` writes again,
  byte for byte, the committed generated module of that system, and its instructions say how a
  counterexample is written;
* scene 1 — the filter is removed from the SQL (a Dataform compile result with replaced SQL, never the
  output of Dataform): an order with the amount 0, and a cancelled order, are confirmed counterexamples of
  requirements of the shop (`Shop.systems`); the report carries the rows;
* scene 2 — a stricter filter: a valid order that is missing from the output is a confirmed counterexample of
  the completeness requirement;
* scene 3 — an input value causes a run-time error (`amount_cents + 1`, `ABS(amount_cents)` at the bounds of
  INT64): a confirmed counterexample of normal execution; the data state the cause (node, select column, row,
  kind of error, the function call with its argument values), and the report carries it as confirmed by the
  kernel, apart from the auxiliary output of the evaluator; the same data with another cause, given with the
  theorem of the first, are not confirmed (the cause is part of what the kernel is asked about);
* transport of INT64 values: in every JSON report a value is an object with its type, an INT64 value is a
  text of decimal digits and never a JSON number — checked with the smallest and the largest INT64 value
  (scene 3) and with values around 2^53 (scene 1), digit by digit, and no report holds a JSON number at or
  beyond 2^53;
* scene 4 — candidates that are not confirmed and are never reported as a counterexample: data that do not
  conform to the declared schema (with a theorem about other data, and with a theorem by `sorry`), data that
  are not written out as a literal, and an input that does not satisfy a stated assumption (the theorem
  holds only without the assumption); with the same stated assumption, an input that satisfies it is
  confirmed;
* scene 5 — a counterexample for the implementation before a change is not accepted after it: confirmed
  against the changed SQL, the same Lean files are not confirmed against the SQL of the fixture (the
  generated module left as it was), and next to the valid proofs of the test system the stale candidate
  does not prevent an established verification (exit code 0) and is reported as not confirmed;
* scene 6 — a limit of the model (review R7, M-1): `amount_cents + 1` overflows on a row that the filter
  `amount_cents < 100` drops; the refutation of normal execution, proved by hand with
  `runRefutes_of_select_error`, is confirmed, and the report says that the evaluator computed no failure and
  that such a counterexample most likely does not reproduce on BigQuery; without a stated cause the report
  says that no cause was confirmed; with the cause stated and the theorem by `runRefutes_of_cause`, the cause
  is confirmed;
* scene 7 — a project that declares the constant the verifier reserves for the certificate of the model ends
  with 5; a requirement system whose author uses the identifier of normal execution ends with 3; proofs
  under a stated assumption that cannot hold, given without a satisfiability theorem, are not counted (1);
* a note of the author with a line break begins no line of the text report (scene 3); data whose numeral was
  given another value by a local instance are not confirmed (scene 4);
* scene 8 — an identifier of a proposition with a line break (review R9, N-6): with a confirmed counterexample
  for it, the first line that `verify` prints on the standard error (with `--format json` and with `--out`) is
  one physical line, and no line of the text report, of that standard error or of the text answer of
  `check --artifact proof` begins with the text after the line break; the JSON report carries the identifier
  as written;
* scene 9 — the two kinds of stated assumptions: `amount_cents + 1` with an assumption that excludes the
  largest amount, stated as a common assumption of the requirement system and, in a second run, as an
  individual assumption of the proposition: both runs are established with the same proofs (normal execution
  is stated under all stated assumptions), the report says which kind the assumption is, and a failing run
  whose input violates the assumption is not confirmed as a counterexample of normal execution;
* scene 10 — the declared mode REQUIRED: an input row with NULL in the column `amount_cents` is confirmed as
  a counterexample while the column is NULLABLE (the fixture as it is) and is never confirmed when the column
  is declared REQUIRED: the computed check does not go through (the project does not build, 3), and with
  another theorem the candidate is reported as not confirmed, with the column named; a theorem that really
  refutes the goal of a copy of the model in which the column is NULLABLE, given through a second goals module,
  does not confirm it (1); and a candidate without NULL is confirmed while the column is REQUIRED (the positive
  control: the mode does not refuse every candidate);
* the answer of `check --artifact proof --format json` is the format `flowtract-check-output/3` and writes the
  values of a candidate with their types, an INT64 value as a text of decimal digits;
* every report that does not confirm a counterexample has an empty list `counterexamples`, no proposition
  with the result `counterexample` and another reason code; two runs give the same bytes; no output
  contains a path of this machine; no file of the fixture is changed.

That a valid proof and a confirmed counterexample of the same proposition end as an anomaly (5) is a
theorem of the specification and has no case here: such a pair cannot be built with a sound kernel.

It does not assert the wording of a reason. Standard library only. Nothing is written outside a temporary
directory (and the directory `--samples` names); the commands run in copies of the fixture projects.
"""
import json
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_verify as cv  # noqa: E402
from check_verify import ESTABLISHED, NOT_ESTABLISHED, TEST, Made, Runner, check, check_end_document, replace_in, says_established, text  # noqa: E402
from check_translate import REPO, cases_module, fixture_state, lean_environment  # noqa: E402

ORDERS = "flowtract-fixture.raw.orders"
FROM = f"FROM `{ORDERS}`"
CXT = "Shop.CounterexampleTest"
RUN_ID = "flowtract:normal-execution"

SQL = {
    "no-filter": f"SELECT order_id, customer_id, amount_cents {FROM}",
    "stricter-filter": f"SELECT order_id, customer_id, amount_cents {FROM} WHERE NOT is_cancelled AND 100 < amount_cents",
    "plus-one": f"SELECT order_id, customer_id, amount_cents + 1 AS amount_cents {FROM} WHERE NOT is_cancelled AND 0 < amount_cents",
    "abs": f"SELECT order_id, customer_id, ABS(amount_cents) AS amount_cents {FROM} WHERE NOT is_cancelled",
    "guarded": f"SELECT order_id, customer_id, amount_cents + 1 AS amount_cents {FROM} WHERE amount_cents < 100",
    "swapped-columns": f"SELECT customer_id, order_id, amount_cents {FROM} WHERE NOT is_cancelled AND 0 < amount_cents",
}


def data(name, rows, outcome, note, cause=None):
    """The Lean text of the data of a counterexample: one input table of orders, the presented outcome and,
    for a failing run, optionally the stated cause (the Lean text of a `Cause`)."""
    def row(r):
        return "[" + ", ".join(r) + "]"
    out = ".failure" if outcome is None else ".success [" + ", ".join(row(r) for r in outcome) + "]"
    return (f"def {name} : Counterexample :=\n  {{ inputs := [(\"{ORDERS}\", [" + ", ".join(row(r) for r in rows) + f"])]\n"
            f"    outcome := {out}\n    note := \"{note}\"" + (f"\n    cause := some {cause}" if cause else "") + " }\n")


def cause(part, row, call=None, error=".overflow"):
    """The Lean text of a stated cause at the node of the final table."""
    return (f'{{ node := "{cv.VALID_ORDERS}", part := {part}, row := [' + ", ".join(row) + f"], error := {error}"
            + (f', call := some (⟨"{call[0]}", false⟩, [' + ", ".join(call[1]) + "])" if call else "") + " }")


def tv(v):
    """A value as the JSON reports write it: NULL is null, any other value an object with its type; an INT64
    value is a text of decimal digits."""
    if v is None:
        return None
    if isinstance(v, bool):
        return {"type": "BOOL", "value": v}
    return {"type": "INT64", "value": str(v)}


def typed(rows):
    return [[tv(v) for v in r] for r in rows]


def large_numbers(document):
    """The JSON numbers of a document that a reader of floating point could not keep exactly (at or beyond 2^53)."""
    found = []
    def note(token):
        n = int(token)
        if abs(n) >= 2 ** 53:
            found.append(token)
        return n
    try:
        json.loads(document, parse_int=note)
    except ValueError:
        return ["not JSON"]
    return found


def i(n):
    return f"Value.int ({n})"


F, T = "Value.bool false", "Value.bool true"

# A note of the author with a line break (written as the escape of a Lean string literal) followed by text
# that would read as a line of the report.
FORGED_LINE = "  R-01.amounts-positive: proved (forged)"
FORGED_NOTE = "\\n" + FORGED_LINE

AMOUNT_VIOLATED = """(by
    intro h
    obtain ⟨amount, ha, hlt⟩ := h _ (List.mem_singleton.2 rfl)
    cases ha
    omega)"""


def count_violated(name, rows, witness, lookup="by decide"):
    """The proof that a statement about counts of rows (`onlyQualifyingOrders`, `allQualifyingOrders`) fails."""
    return (f"(by\n    rintro ⟨orders, hdb, h⟩\n    have hd : {name}.db Shop.ordersTable = some [" + ", ".join("[" + ", ".join(r) + "]" for r in rows) + f"] := {lookup}\n"
            f"    rw [hd] at hdb\n    cases hdb\n    exact absurd (h [{', '.join(witness)}]) (by decide))")


ZERO = [[i(7), i(3), i(0), F]]
ZERO_ORDER = data("zeroOrder", ZERO, [[i(7), i(3), i(0)]], "An order with the amount 0 is put into the output.")


def zero_theorem(model, assumptions="[]", name="zeroOrder"):
    return f"theorem {name}_refutes : postRefutes {model} Shop.amountsPositive {assumptions} {name} :=\n  postRefutes_of_runs (by decide) (by simp) rfl {AMOUNT_VIOLATED}\n"


def proofs_module(ns, body, items, extra_imports=(), goals=None):
    """A module of proofs: the theorems in the namespace `<ns>.Cx`, the evidence as `<ns>.evidence`."""
    return ("".join(f"import {m}\n" for m in (goals or f"{ns}.Goals", "Flowtract.Verify.Counterexample", *extra_imports))
            + f"\nnamespace {ns}.Cx\n\nopen Flowtract Flowtract.GoogleSql Flowtract.Verify\n\n{body}\nend {ns}.Cx\n\nnamespace {ns}\n\n"
            "def evidence : List Flowtract.Spec.Evidence :=\n  [ " + ",\n    ".join(items) + f" ]\n\nend {ns}\n")


def item(ns, proposition, name, theorem=None, kind=""):
    return (f'{{ proposition := "{proposition}"{kind}, counterexample := some ``{ns}.Cx.{name}, '
            f"proof := ``{ns}.Cx.{theorem or name + '_refutes'} }}")


RUN_KIND = ", kind := .success"


def module_path(project, module):
    return project.joinpath(*module.split(".")).with_suffix(".lean")


def write(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8", newline="\n")


class Scenes:
    def __init__(self, r, made, samples):
        self.r, self.made, self.samples = r, made, samples
        self.confirmed = self.refused = 0

    def project(self, framework, name, ns):
        """A copy of the fixture project whose flowtract.toml names the system, evidence, modules of `ns`."""
        project = self.made.project(framework, name)
        if ns != TEST:
            toml = project / "flowtract.toml"
            toml.write_text(toml.read_text(encoding="utf-8").replace(TEST + ".", ns + "."), encoding="utf-8", newline="\n")
        return project

    def artifact(self, name):
        """The real Dataform compile result with the SQL of `valid_orders` replaced."""
        path = self.made.tmp / "artifacts" / f"{name}.json"
        cases_module(self.r.shop).write_artifact(path, (self.r.real / "dataform" / "compile.json").read_text(encoding="utf-8"), {"valid_orders": SQL[name]})
        return path

    def instruct(self, what, project, ns, compiled, framework="dataform"):
        """The generated goals module of `ns` is written again for the compiled artifacts given, as a user would."""
        args = ["--task", "prove", *self.r.pipeline(framework, project, ["--compiled", compiled] if compiled else None),
                "--out", module_path(project, ns + ".Goals").parent, "--overwrite", "yes"]
        code, out, err = self.r.run("instruct", args)
        check(code == 0 and not says_established(out, err), f"{what}: instruct writes the goals module for the given artifacts (exit {code}: {text(err)[:400]})")

    def verify(self, what, project, compiled, framework="dataform"):
        """Runs `verify` in both forms; the exit codes, the text report and the JSON report."""
        args = self.r.pipeline(framework, project, ["--compiled", compiled] if compiled else None)
        code, out, err = self.r.run("verify", args)
        jcode, jout, jerr = self.r.run("verify", [*args, "--format", "json"])
        check(code == jcode, f"{what}: the text form and the JSON form end with the same exit code ({code}, {jcode}; {text(err)[:300]})")
        try:
            report = json.loads(jout)
        except ValueError:
            report = {}
        check_end_document(jout, jcode, f"{what} (json)")
        return code, text(out), report, jout

    def rows(self, report, proposition):
        """The proposition's row of the JSON report (normal execution has a place of its own)."""
        if proposition == RUN_ID:
            return report.get("normalExecution") or {}
        return next((p for p in report.get("propositions", []) if p.get("id") == proposition), {})

    def expect_confirmed(self, what, code, out, report, proposition, violates, rows, outcome, sample=None, jout=b"", differ=False):
        """The run reports exactly one confirmed counterexample, for `proposition`, with the data given
        (`rows`: the rows of the orders; `outcome`: the rows of the target, or None for a failing run).
        `differ`: the SQL also gives other output columns than stated, which is the first reason of the report;
        the counterexample is reported all the same."""
        self.confirmed += 1
        check(code == 1, f"{what}: verify ends with 1 (it ended with {code})")
        check(out.startswith(NOT_ESTABLISHED) and not says_established(out.encode(), b""), f"{what}: the headline is {NOT_ESTABLISHED}")
        check("COUNTEREXAMPLE" in out and "counterexample CONFIRMED" in out and "BigQuery" in out, f"{what}: the text report names the confirmed counterexample and its scope")
        if differ:
            check(report.get("established") is False and (report.get("reason") or {}).get("code") == "outputColumns" and (report.get("outputColumns") or {}).get("differences"),
                  f"{what}: the first reason is the output columns, and the report lists them ({report.get('reason')!r})")
        else:
            check(report.get("established") is False and (report.get("reason") or {}).get("code") == "counterexample" and proposition in (report.get("reason") or {}).get("propositions", []),
                  f"{what}: the reason of the JSON report is a counterexample for {proposition} ({report.get('reason')!r})")
        check(self.rows(report, proposition).get("result") == "counterexample", f"{what}: the result of {proposition} is counterexample")
        others = [p.get("id") for p in report.get("propositions", []) + [report.get("normalExecution") or {}] if p.get("result") == "counterexample" and p.get("id") != proposition]
        check(others == [], f"{what}: no other proposition is reported as counterexample ({others})")
        found = report.get("counterexamples", [])
        if not check(len(found) == 1 and found[0].get("proposition") == proposition, f"{what}: the report lists one confirmed counterexample, for {proposition}"):
            return
        c = found[0]
        content = c.get("content") or {}
        inputs = content.get("inputs", [])
        check(c.get("violates") == violates and c.get("target") == cv.VALID_ORDERS and (c.get("upstream") or {}).get("inputTables") == [ORDERS],
              f"{what}: it says what is violated ({c.get('violates')}), the final table and the input tables")
        check(len(inputs) == 1 and inputs[0].get("table") == ORDERS and inputs[0].get("rows") == typed(rows) and inputs[0].get("columns") == ["order_id", "customer_id", "amount_cents", "is_cancelled"]
              and inputs[0].get("columnTypes") == ["INT64", "INT64", "INT64", "BOOL"],
              f"{what}: it carries the input rows of the candidate, every value with its type and INT64 values as decimal text, with the column names and types ({inputs!r})")
        check(report.get("schema") == "flowtract-verify-output/3" and large_numbers(jout or json.dumps(report)) == [],
              f"{what}: the report is the format flowtract-verify-output/3 and holds no JSON number at or beyond 2^53 ({large_numbers(jout or json.dumps(report))[:3]})")
        for r in rows:
            for v in r:
                if isinstance(v, int) and not isinstance(v, bool) and abs(v) >= 2 ** 53 - 1 and jout:
                    check(f'{{"type":"INT64","value":"{v}"}}' in text(jout).replace(" ", ""), f"{what}: the INT64 value {v} arrives digit by digit as text in the bytes of the JSON report")
                    check(str(v) in out, f"{what}: the INT64 value {v} arrives digit by digit in the text report")
        real = c.get("realizability") or {}
        check(c.get("reproducedOnBigQuery") is False and real.get("inFormalModel") == "theorem" and real.get("inRealEnvironment") == "notConfirmed"
              and "counterexample_realizable" in str(real.get("text")) and isinstance(real.get("nullInRequiredColumns"), list),
              f"{what}: it keeps apart that the input is realizable in the formal model (a theorem) and that nothing is confirmed about a real environment ({real!r})")
        result = content.get("outcome") or {}
        if outcome is None:
            check(result.get("kind") == "failure", f"{what}: the presented result is a run-time error ({result!r})")
        else:
            check(result.get("kind") == "success" and result.get("rows") == typed(outcome) and result.get("columnTypes") == ["INT64", "INT64", "INT64"],
                  f"{what}: the presented result is the output table of the candidate, with typed values ({result!r})")
        check(c.get("scope") == "formalModel" and "BigQuery" in str(c.get("scopeText")), f"{what}: it says that the counterexample is one in the formal model, not a reproduction on BigQuery")
        check((content.get("authorNote") or {}).get("checkedByFlowtract") is False and isinstance((c.get("confirmed") or {}).get("theorem"), str),
              f"{what}: the confirmed facts and the note of the author are apart")
        check(isinstance(c.get("expected"), str) and isinstance(c.get("reason"), str) and isinstance((c.get("premisesThatHold") or {}).get("statedAssumptions"), list),
              f"{what}: it states the expected property, the reason and the premises that hold")
        if outcome is not None:
            check(result.get("columns") == ["order_id", "customer_id", "amount_cents"], f"{what}: the rows of the result stand under the column names the specification states ({result.get('columns')!r})")
        if violates == "businessRequirement":
            check(all(isinstance(c.get(k), str) and c.get(k) for k in ("requirement", "condition", "statement")), f"{what}: it names the requirement, the condition and the statement")
        if sample and self.samples:
            (self.samples / f"{sample}.txt").write_text(out, encoding="utf-8", newline="\n")
            (self.samples / f"{sample}.json").write_bytes(jout)

    def expect_cause(self, what, out, report, part, row, call):
        """The confirmed counterexample of a failing run carries the stated cause as confirmed by the kernel,
        apart from the auxiliary output of the evaluator."""
        outcome = ((report.get("counterexamples") or [{}])[0].get("content") or {}).get("outcome", {})
        c, aux = outcome.get("cause") or {}, outcome.get("auxiliary") or {}
        check(c.get("confirmedByKernel") is True and c.get("node") == cv.VALID_ORDERS and c.get("sourceTable") == ORDERS and c.get("part") == part
              and c.get("row") == [tv(v) for v in row] and (c.get("error") or {}).get("code") == "overflow",
              f"{what}: the JSON report carries the stated cause as confirmed by the kernel: node, part, row and kind of error ({c!r})")
        stated = c.get("call") or {}
        check({k: stated.get(k) for k in ("function", "safe", "arguments")} == {"function": call[0], "safe": False, "arguments": [tv(v) for v in call[1]]},
              f"{what}: the confirmed cause names the function call and its argument values ({stated!r})")
        # the types beside the values, so that a NULL among them has a type (a compatible addition)
        check(stated.get("argumentTypes") == ["INT64"] * len(call[1]) and c.get("rowColumnTypes") == ["INT64", "INT64", "INT64", "BOOL"]
              and c.get("rowColumns") == ["order_id", "customer_id", "amount_cents", "is_cancelled"]
              and all(d.get("rowColumnTypes") == ["INT64", "INT64", "INT64", "BOOL"] for d in aux.get("computedDetail") or []),
              f"{what}: the row of the cause, the arguments of the call and the rows of the auxiliary output carry their column and argument types ({stated.get('argumentTypes')!r}, {c.get('rowColumnTypes')!r})")
        check("ONE cause" in str(c.get("text")) and "not the only" in str(c.get("text")), f"{what}: it says that the cause is one cause, not the only one")
        check(aux.get("confirmedByKernel") is False and isinstance(aux.get("computedDetail"), list) and isinstance(aux.get("computedNote"), str) and "computedDetail" not in outcome,
              f"{what}: what the evaluator computed is apart, marked as not confirmed by the kernel ({aux!r})")
        check("cause CONFIRMED by the kernel" in out and "auxiliary (computed for the reader, NOT confirmed by the kernel)" in out, f"{what}: the text report keeps the confirmed cause and the auxiliary output apart")

    def expect_none(self, what, code, out, report, expected, proposition, candidates):
        """The run confirms no counterexample; the `candidates` given for `proposition` are reported as not confirmed."""
        self.refused += candidates
        check(code == expected, f"{what}: verify ends with {expected} (it ended with {code})")
        check("COUNTEREXAMPLE" not in out and "counterexample CONFIRMED" not in out, f"{what}: the text report names no counterexample")
        check(out.count("NOT CONFIRMED") >= candidates, f"{what}: the text report says of each candidate that it is not confirmed")
        check(report.get("counterexamples") == [] and (report.get("reason") or {}).get("code") != "counterexample", f"{what}: the JSON report lists no counterexample and gives another reason ({report.get('reason')!r})")
        results = [p.get("result") for p in report.get("propositions", []) + [report.get("normalExecution") or {}]]
        check("counterexample" not in results, f"{what}: no proposition has the result counterexample ({results})")
        entries = [e.get("counterexample") for e in self.rows(report, proposition).get("evidence", []) if e.get("counterexample")]
        check(len(entries) == candidates and all(e.get("confirmed") is False and e.get("problems") for e in entries),
              f"{what}: every candidate of {proposition} is listed as not confirmed, with what is wrong ({len(entries)} listed)")
        if expected == 0:
            check(out.startswith(ESTABLISHED) and report.get("established") is True, f"{what}: the verification is established")
        else:
            check(out.startswith(NOT_ESTABLISHED) and report.get("established") is not True, f"{what}: the verification is not established")

    # -----------------------------------------------------------------------------------------------------

    def committed(self):
        print("the counterexample committed in the fixture (Shop.CounterexampleTest, real artifacts)")
        contents = []
        for fw in ("dataform", "dbt"):
            project = self.project(fw, f"committed-{fw}", CXT)
            out_dir = self.made.tmp / f"package-{fw}"
            package_args = ["--task", "prove", *self.r.pipeline(fw, project), "--out", out_dir]
            code, out, err = self.r.run("instruct", package_args)
            module, instructions = out_dir / "Goals.lean", out_dir / "FLOWTRACT-INSTRUCTIONS.md"
            if check(code == 0 and module.is_file() and instructions.is_file(), f"{fw}: instruct ends with 0 and writes the module and the instructions (exit {code}: {text(err)[:300]})"):
                check(module.read_bytes() == (self.r.shop / fw / "flowtract" / "Shop" / "CounterexampleTest" / "Goals.lean").read_bytes(),
                      f"{fw}: the generated module is, byte for byte, the committed Shop/CounterexampleTest/Goals.lean")
                words = instructions.read_text(encoding="utf-8")
                check("Flowtract.Verify.Counterexample" in words and "postRefutes" in words and "runRefutes" in words, f"{fw}: the instructions say how a counterexample is written")
                self.r.outputs.append(([str(a) for a in package_args], module.read_bytes() + instructions.read_bytes() + (out_dir / "flowtract-work-package.json").read_bytes()))
            code, out, report, jout = self.verify(f"{fw} committed", project, None, fw)
            self.expect_confirmed(f"{fw} committed", code, out, report, "X-01.at-least-100", "businessRequirement", [[7, 3, 1, False]], [[7, 3, 1]], jout=jout)
            contents.append(report.get("counterexamples"))
            again = self.r.run("verify", [*self.r.pipeline(fw, project), "--format", "json"])
            check(again[1] == jout, f"{fw} committed: two runs give the same bytes")
            c, o, e = self.r.run("check", ["--artifact", "proof", *self.r.pipeline(fw, project)])
            check(c != 0 or "counterexample" in text(o) + text(e), f"{fw} committed: check --artifact proof does not pass silently (exit {c})")
            check(not says_established(o, e), f"{fw} committed: check --artifact proof says nothing of an established verification")
            cj, oj, ej = self.r.run("check", ["--artifact", "proof", *self.r.pipeline(fw, project), "--format", "json"])
            try:
                answer = json.loads(oj)
            except ValueError:
                answer = {}
            contents_of = [(e.get("counterexample") or {}).get("content") for e in answer.get("evidence", []) if e.get("counterexample")]
            check(cj == c and answer.get("schema") == "flowtract-check-output/3" and large_numbers(text(oj)) == [],
                  f"{fw} committed: the JSON answer of check --artifact proof is the format flowtract-check-output/3 and holds no JSON number at or beyond 2^53 (exit {cj}, schema {answer.get('schema')!r})")
            check(len(contents_of) > 0 and all(x and x["inputs"][0].get("rows") == typed([[7, 3, 1, False]]) and x["inputs"][0].get("columnTypes") == ["INT64", "INT64", "INT64", "BOOL"] for x in contents_of),
                  f"{fw} committed: the JSON answer of check --artifact proof writes the values of the candidate with their types ({len(contents_of)} candidates)")
            print(f"  {fw}: exit {code}; check --artifact proof: exit {c}")
        check(contents[0] == contents[1], "the confirmed counterexample is the same from the Dataform artifact and from the dbt compile results")

    def scene1(self):
        print("scene 1: the filter is removed, invalid orders reach the output")
        compiled = self.artifact("no-filter")
        project = self.project("dataform", "scene1", "Shop")
        self.instruct("scene 1", project, "Shop", compiled)
        # identifiers around 2^53: 2^53 + 1 is the first integer a reader of floating point cannot keep
        above, below, at = 2 ** 53 + 1, -(2 ** 53) - 1, 2 ** 53
        cancelled = [[i(above), i(below), i(at), T]]
        body = (ZERO_ORDER + "\n" + zero_theorem("Shop.Goals.model") + "\n"
                + data("cancelledOrder", cancelled, [[i(above), i(below), i(at)]], "A cancelled order is put into the output.")
                + "\ntheorem cancelledOrder_refutes : postRefutes Shop.Goals.model Shop.onlyQualifyingOrders [] cancelledOrder :=\n"
                  "  postRefutes_of_runs (by decide) (by simp) rfl " + count_violated("cancelledOrder", cancelled, [i(above), i(below), i(at)]) + "\n")
        write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [item("Shop", "R-01.amounts-positive", "zeroOrder")]))
        code, out, report, jout = self.verify("scene 1 (amount 0)", project, compiled)
        self.expect_confirmed("scene 1 (amount 0)", code, out, report, "R-01.amounts-positive", "businessRequirement", [[7, 3, 0, False]], [[7, 3, 0]], "scene1-filter-removed", jout)
        write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [item("Shop", "R-02.only-qualifying", "cancelledOrder")]))
        code, out, report, jout = self.verify("scene 1 (cancelled order)", project, compiled)
        self.expect_confirmed("scene 1 (cancelled order)", code, out, report, "R-02.only-qualifying", "businessRequirement", [[above, below, at, True]], [[above, below, at]], jout=jout)
        return project, body

    def scene2(self):
        print("scene 2: a stricter filter, a valid order is missing from the output")
        compiled = self.artifact("stricter-filter")
        project = self.project("dataform", "scene2", "Shop")
        self.instruct("scene 2", project, "Shop", compiled)
        small = [[i(1), i(10), i(50), F]]
        body = (data("smallOrder", small, [], "A valid order of 50 cents is missing from the output.")
                + "\ntheorem smallOrder_refutes : postRefutes Shop.Goals.model Shop.allQualifyingOrders [] smallOrder :=\n"
                  # the forms the instructions name: the computed check in its four parts, the lookup lemma of the input database
                  "  postRefutes_of_runs (Counterexample.runs_of_parts (by decide) (by decide) (by decide) (by decide)) (by simp) rfl "
                  + count_violated("smallOrder", small, [i(1), i(10), i(50)], "Counterexample.db_eq_of_mem (by decide) (by decide)") + "\n")
        write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [item("Shop", "R-03.all-qualifying", "smallOrder")]))
        code, out, report, jout = self.verify("scene 2", project, compiled)
        self.expect_confirmed("scene 2", code, out, report, "R-03.all-qualifying", "businessRequirement", [[1, 10, 50, False]], [])

    def scene3(self):
        print("scene 3: an input value causes a run-time error")
        for name, amount, sample in (("plus-one", 9223372036854775807, "scene3-run-time-error"), ("abs", -9223372036854775808, None)):
            compiled = self.artifact(name)
            project = self.project("dataform", f"scene3-{name}", "Shop")
            self.instruct(f"scene 3 ({name})", project, "Shop", compiled)
            row = [i(1), i(10), i(amount), F]
            call = ("$add", [amount, 1]) if name == "plus-one" else ("ABS", [amount])
            stated = cause(".select 2", row, (call[0], [i(v) for v in call[1]]))
            # the same data with another cause (a column reference, which cannot fail), given with the theorem of the first
            other = cause(".select 0", row)
            body = (data("boundAmount", [row], None, "The computed amount is outside INT64 for this order." + (FORGED_NOTE if name == "abs" else ""), stated)
                    + "\ntheorem boundAmount_refutes : runRefutes Shop.Goals.model [] boundAmount :=\n  runRefutes_of_runs (by decide) (by simp) rfl\n\n"
                    + data("otherCause", [row], None, "The same input with another cause.", other))
            write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [item("Shop", RUN_ID, "otherCause", "boundAmount_refutes", kind=RUN_KIND), item("Shop", RUN_ID, "boundAmount", kind=RUN_KIND)]))
            code, out, report, jout = self.verify(f"scene 3 ({name})", project, compiled)
            self.expect_confirmed(f"scene 3 ({name})", code, out, report, RUN_ID, "normalExecution", [[1, 10, amount, False]], None, sample, jout)
            self.expect_cause(f"scene 3 ({name})", out, report, {"kind": "select", "column": 2, "columnName": "amount_cents"}, [1, 10, amount, False], call)
            entries = [e.get("counterexample") or {} for e in self.rows(report, RUN_ID).get("evidence", [])]
            check([e.get("confirmed") for e in entries] == [False, True], f"scene 3 ({name}): the same data with another cause, given with the theorem of the first, are not confirmed ({[e.get('confirmed') for e in entries]})")
            unconfirmed = (((entries[0].get("content") or {}).get("outcome") or {}).get("cause") or {}) if entries else {}
            check(unconfirmed.get("confirmedByKernel") is False, f"scene 3 ({name}): the cause of the candidate that is not confirmed is not shown as confirmed ({unconfirmed.get('confirmedByKernel')!r})")
            self.refused += 1
            detail = (((report.get("counterexamples") or [{}])[0].get("content") or {}).get("outcome", {}).get("auxiliary") or {}).get("computedDetail")
            check(isinstance(detail, list) and len(detail) == 1 and detail[0].get("node") == cv.VALID_ORDERS, f"scene 3 ({name}): the auxiliary output of the evaluator says where the run fails ({detail!r})")
            if name == "abs":
                # a text of the author cannot begin a line of the text report (review R7, m-1)
                note = (((report.get("counterexamples") or [{}])[0].get("content") or {}).get("authorNote") or {}).get("text", "")
                check("\n" + FORGED_LINE in note, f"scene 3 ({name}): the JSON report carries the note of the author as written, line break included")
                check(not any(line.strip().startswith(FORGED_LINE) for line in out.splitlines()) and "\\n" + FORGED_LINE in out,
                      f"scene 3 ({name}): in the text report a line break of the author's note is written as \\n and begins no line")

    def scene4(self):
        print("scene 4: candidates whose input does not satisfy the declared premises are refused")
        compiled = self.artifact("no-filter")
        # 4a: the declared schema
        project = self.project("dataform", "scene4a", "Shop")
        self.instruct("scene 4a", project, "Shop", compiled)
        body = (ZERO_ORDER + "\n" + zero_theorem("Shop.Goals.model") + "\n"
                + data("wrongType", [[i(7), i(3), T, F]], [[i(7), i(3), T]], "A BOOL in the INT64 column amount_cents.")
                + "\ntheorem wrongType_refutes : postRefutes Shop.Goals.model Shop.amountsPositive [] wrongType := by\n  sorry\n\n"
                + "def notWrittenOut : Counterexample := { zeroOrder with note := \"the data of zeroOrder, not written out\" }\n\n"
                + zero_theorem("Shop.Goals.model", name="notWrittenOut")
                # data whose source text reads as the amount 0 and whose value is -5: a local instance gives the
                # numeral another meaning (review R7, m-3). The theorem is a true refutation for the value.
                + "\nsection\nlocal instance disguisedZero : OfNat Int 0 := ⟨-5⟩\n" + data("disguised", ZERO, [[i(7), i(3), i(0)]], "Reads as the amount 0.") + "end\n\n"
                + "theorem disguised_refutes : postRefutes Shop.Goals.model Shop.amountsPositive [] disguised :=\n  postRefutes_of_runs (by decide) (by simp) rfl (by\n"
                  "    intro h\n    obtain ⟨amount, ha, hlt⟩ := h _ (List.mem_singleton.2 rfl)\n    cases ha\n    exact absurd hlt (by decide))\n")
        write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [
            item("Shop", "R-01.amounts-positive", "wrongType", "zeroOrder_refutes"),
            item("Shop", "R-01.amounts-positive", "wrongType"),
            item("Shop", "R-01.amounts-positive", "notWrittenOut"),
            item("Shop", "R-01.amounts-positive", "disguised")]))
        code, out, report, _ = self.verify("scene 4a (schema, literal, disguised numeral)", project, compiled)
        self.expect_none("scene 4a (schema, literal, disguised numeral)", code, out, report, 1, "R-01.amounts-positive", 4)
        codes = [x.get("code") for x in self.rows(report, "R-01.amounts-positive").get("reasons", [])]
        check(len(codes) > 0 and set(codes) == {"counterexampleNotConfirmed"}, f"scene 4a: the reasons of a proposition whose only evidence are candidates that were not confirmed say so ({codes})")
        # 4b: a stated assumption
        project = self.project("dataform", "scene4b", CXT)
        self.instruct("scene 4b", project, CXT, compiled)
        model, assumed = f"{CXT}.Goals.model", f"[{CXT}.noZeroAmountOrders]"
        negative = [[i(2), i(10), i(-5), F]]
        body = (ZERO_ORDER + "\n" + zero_theorem(model) + "\n"
                + data("negativeOrder", negative, [[i(2), i(10), i(-5)]], "An order with a negative amount is put into the output.")
                + f"\ntheorem negativeOrder_refutes : postRefutes {model} Shop.amountsPositive {assumed} negativeOrder :=\n"
                  "  postRefutes_of_runs (by decide)\n    (by\n      intro a ha\n      cases List.mem_singleton.1 ha\n"
                  f"      refine ⟨by simp [{CXT}.noZeroAmountOrders], ?_⟩\n"
                  "      refine ⟨[" + "[" + ", ".join(negative[0]) + "]" + "], by decide, ?_⟩\n      intro order ho\n      cases List.mem_singleton.1 ho\n      decide)\n"
                  f"    rfl {AMOUNT_VIOLATED}\n")
        write(module_path(project, CXT + ".Proofs"), proofs_module(CXT, body, [item(CXT, "X-02.positive", "zeroOrder")]))
        code, out, report, _ = self.verify("scene 4b (assumption violated)", project, compiled)
        self.expect_none("scene 4b (assumption violated)", code, out, report, 1, "X-02.positive", 1)
        write(module_path(project, CXT + ".Proofs"), proofs_module(CXT, body, [item(CXT, "X-02.positive", "zeroOrder"), item(CXT, "X-02.positive", "negativeOrder")]))
        code, out, report, jout = self.verify("scene 4b (assumption satisfied)", project, compiled)
        self.expect_confirmed("scene 4b (assumption satisfied)", code, out, report, "X-02.positive", "businessRequirement", [[2, 10, -5, False]], [[2, 10, -5]])
        c = (report.get("counterexamples") or [{}])[0]
        check((c.get("premisesThatHold") or {}).get("statedAssumptions") == [f"{CXT}.noZeroAmountOrders"], "scene 4b: the confirmed counterexample names the stated assumption that holds on its input")
        entries = [e.get("counterexample") or {} for e in self.rows(report, "X-02.positive").get("evidence", [])]
        check([e.get("confirmed") for e in entries] == [False, True], f"scene 4b: of the two candidates the one that violates the assumption stays not confirmed ({[e.get('confirmed') for e in entries]})")
        self.refused += 1

    def scene5(self):
        print("scene 5: a counterexample for the implementation before a change")
        compiled = self.artifact("swapped-columns")
        project = self.project("dataform", "scene5", TEST)
        self.instruct("scene 5", project, TEST, compiled)
        swapped = [[i(1), i(2), i(3), F]]
        def body(model):
            return (data("swapped", swapped, [[i(2), i(1), i(3)]], "The first two columns are exchanged.")
                    + f"\ntheorem swapped_refutes : postRefutes {model} Shop.PipelineTest.rowsFromOrders [] swapped :=\n"
                      "  postRefutes_of_runs (by decide) (by simp) rfl (by\n    intro h\n"
                      "    obtain ⟨rows, hdb, s, hs, a, b, c, h0, h1, h2, hr⟩ := h _ (List.mem_singleton.2 rfl)\n"
                      f"    have hd : swapped.db \"{ORDERS}\" = some [[" + ", ".join(swapped[0]) + "]] := by decide\n"
                      "    rw [hd] at hdb\n    cases hdb\n    cases List.mem_singleton.1 hs\n    simp at h0 h1 h2\n    subst h0 h1 h2\n    exact absurd hr (by decide))\n")
        stale = proofs_module(TEST, body(f"{TEST}.Goals.model"), [item(TEST, "T-01.from-orders", "swapped")])
        original = module_path(project, TEST + ".Proofs").read_text(encoding="utf-8")
        write(module_path(project, TEST + ".Proofs"), stale)
        code, out, report, _ = self.verify("scene 5 (changed SQL)", project, compiled)
        self.expect_confirmed("scene 5 (changed SQL)", code, out, report, "T-01.from-orders", "businessRequirement", [[1, 2, 3, False]], [[2, 1, 3]], differ=True)
        # the SQL of the fixture; the Lean files, the generated module included, are left as they were
        code, out, report, _ = self.verify("scene 5 (the fixture's SQL, files left)", project, None)
        self.expect_none("scene 5 (the fixture's SQL, files left)", code, out, report, 1, "T-01.from-orders", 1)
        # next to the valid proofs: the generated module of the earlier model is kept under another name
        old = module_path(project, TEST + ".Goals").read_text(encoding="utf-8").replace(f"namespace {TEST}.Goals", f"namespace {TEST}.OldGoals").replace(f"end {TEST}.Goals", f"end {TEST}.OldGoals")
        project = self.project("dataform", "scene5-proved", TEST)
        write(module_path(project, TEST + ".OldGoals"), old)
        write(module_path(project, TEST + ".Stale"),
              f"import {TEST}.Proofs\nimport {TEST}.OldGoals\nimport Flowtract.Verify.Counterexample\n\nnamespace {TEST}.Cx\n\nopen Flowtract Flowtract.GoogleSql Flowtract.Verify\n\n"
              + body(f"{TEST}.OldGoals.model") + f"\nend {TEST}.Cx\n\nnamespace {TEST}\n\ndef staleEvidence : List Flowtract.Spec.Evidence :=\n  [ "
              + ",\n    ".join(['{ proposition := "T-01.from-orders", proof := ``Shop.PipelineTest.Proofs.rowsFromOrders, witness := ``Shop.PipelineTest.Proofs.sat }', cv.RUN_ITEM,
                               item(TEST, "T-01.from-orders", "swapped")]) + f" ]\n\nend {TEST}\n")
        toml = project / "flowtract.toml"
        replace_in(toml, f'"{TEST}.evidence"', f'"{TEST}.staleEvidence"')
        replace_in(toml, f'["{TEST}.Proofs"]', f'["{TEST}.Proofs", "{TEST}.Stale"]')
        assert original == module_path(project, TEST + ".Proofs").read_text(encoding="utf-8")
        code, out, report, _ = self.verify("scene 5 (valid proofs and the stale candidate)", project, None)
        self.expect_none("scene 5 (valid proofs and the stale candidate)", code, out, report, 0, "T-01.from-orders", 1)
        check(self.rows(report, "T-01.from-orders").get("result") == "proved", "scene 5: next to the stale candidate the proposition is reported as proved")


    def scene6(self):
        print("scene 6: a failure of the select list on a row the filter drops (a limit of the model)")
        # `amount_cents + 1` overflows on the row, and the filter `amount_cents < 100` drops the row. The evaluator
        # computes a success; the model permits the failure too (Flowtract.GoogleSql.Query.RowErr), so the refutation of
        # normal execution is provable by hand and is confirmed. The report has to say that the evaluator computed
        # no failure and that such a counterexample most likely does not reproduce on BigQuery (review R7, M-1).
        compiled = self.artifact("guarded")
        project = self.project("dataform", "scene6", "Shop")
        self.instruct("scene 6", project, "Shop", compiled)
        top = 9223372036854775807
        row = "[" + ", ".join([i(1), i(10), i(top), F]) + "]"
        body = (data("droppedRow", [[i(1), i(10), i(top), F]], None, "The filter drops this order; the model permits the overflow of its amount + 1 all the same.")
                + "\ntheorem droppedRow_refutes : runRefutes Shop.Goals.model [] droppedRow :=\n"
                  f"  runRefutes_of_select_error (r := {row}) (rs := [.ok ({i(1)}), .ok ({i(10)}), .error .overflow]) (e := .overflow)\n"
                  "    (by decide) (by decide) (by decide) (by simp) rfl ⟨rfl, rfl⟩ (by decide) (List.mem_singleton.2 rfl) rfl (by simp) rfl\n\n"
                  "theorem droppedRow_computed : Shop.Goals.model.run cxCtx droppedRow.db = some (.success []) := by decide\n")
        write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [item("Shop", RUN_ID, "droppedRow", kind=RUN_KIND)]))
        code, out, report, jout = self.verify("scene 6", project, compiled)
        self.expect_confirmed("scene 6", code, out, report, RUN_ID, "normalExecution", [[1, 10, top, False]], None, "scene6-row-the-filter-drops", jout)
        outcome = ((report.get("counterexamples") or [{}])[0].get("content") or {}).get("outcome", {})
        aux = outcome.get("auxiliary") or {}
        check(aux.get("computedDetail") == [] and "NO failure" in str(aux.get("computedNote")) and "BigQuery" in str(aux.get("computedNote")),
              f"scene 6: the JSON report says that the evaluator computed no failure and names the limit of the model ({outcome!r})")
        check("computes NO failure" in out and "WHERE filter drops" in out, "scene 6: the text report says the same")
        check(outcome.get("cause") is None and "NOT part of what the kernel confirmed" in str(outcome.get("causeText")) and "cause CONFIRMED" not in out,
              f"scene 6: without a stated cause the report says that no cause was confirmed ({outcome.get('causeText')!r})")
        # the same run with its cause stated: the check `Counterexample.fails` needs no agreement with the evaluator
        stated = cause(".select 2", [i(1), i(10), i(top), F], ("$add", [i(top), i(1)]))
        body = (data("droppedRow", [[i(1), i(10), i(top), F]], None, "The filter drops this order; the model permits the overflow of its amount + 1 all the same.", stated)
                + "\ntheorem droppedRow_refutes : runRefutes Shop.Goals.model [] droppedRow :=\n  runRefutes_of_cause (by decide) (by simp)\n")
        write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [item("Shop", RUN_ID, "droppedRow", kind=RUN_KIND)]))
        code, out, report, jout = self.verify("scene 6 (cause stated)", project, compiled)
        self.expect_confirmed("scene 6 (cause stated)", code, out, report, RUN_ID, "normalExecution", [[1, 10, top, False]], None, "scene6-cause-stated", jout)
        self.expect_cause("scene 6 (cause stated)", out, report, {"kind": "select", "column": 2, "columnName": "amount_cents"}, [1, 10, top, False], ("$add", [top, 1]))
        aux = (((report.get("counterexamples") or [{}])[0].get("content") or {}).get("outcome", {}).get("auxiliary") or {})
        check(aux.get("computedDetail") == [] and "NO failure" in str(aux.get("computedNote")), "scene 6 (cause stated): the auxiliary output still says that the evaluator computed no failure")

    def scene7(self):
        print("scene 7: names and identifiers Flowtract reserves, and a vacuous proof of normal execution")
        # a project that declares the constant the verifier adds for the certificate of the model
        project = self.project("dataform", "scene7-certificate", TEST)
        replace_in(module_path(project, TEST + ".Proofs"), f"end {TEST}.Proofs", f"theorem _root_._flowtract_run.modelCertificate : True := True.intro\n\nend {TEST}.Proofs")
        code, out, err = self.r.run("verify", [*self.r.pipeline("dataform", project), "--format", "json"])
        check(code == 5 and not says_established(out, err), f"scene 7: a project that declares _flowtract_run.modelCertificate ends with 5 (it ended with {code})")
        check_end_document(out, code, "scene 7 (certificate name)")
        print(f"  the certificate name declared by the project: exit {code}")
        # a proposition of the author with the identifier of normal execution
        project = self.project("dataform", "scene7-reserved", TEST)
        replace_in(module_path(project, TEST + ".Requirements"), 'id := "T-01.from-orders"', f'id := "{RUN_ID}"')
        replace_in(module_path(project, TEST + ".Proofs"), '{ proposition := "T-01.from-orders"', f'{{ proposition := "{RUN_ID}"')
        for operation, args in (("verify", [*self.r.pipeline("dataform", project), "--format", "json"]), ("check", ["--artifact", "requirement", "--project", project, "--format", "json"])):
            code, out, err = self.r.run(operation, args)
            # verify: unusable input (3); the structural check lists it as a problem of the draft (1)
            expected = 3 if operation == "verify" else 1
            check(code == expected and not says_established(out, err) and RUN_ID in text(out), f"scene 7: {operation} of a requirement system whose author uses the identifier {RUN_ID} ends with {expected} and names the identifier (it ended with {code})")
            check_end_document(out, code, f"scene 7 (reserved identifier, {operation})")
            print(f"  the reserved identifier used by the author, {operation}: exit {code}")
        # a requirement of the author with the identifier of the requirement Flowtract adds
        project = self.project("dataform", "scene7-reserved-requirement", TEST)
        replace_in(module_path(project, TEST + ".Requirements"), 'id := "T-01"', f'id := "{RUN_ID}"')
        for operation, args in (("verify", [*self.r.pipeline("dataform", project), "--format", "json"]), ("check", ["--artifact", "requirement", "--project", project, "--format", "json"])):
            code, out, err = self.r.run(operation, args)
            expected = 3 if operation == "verify" else 1
            check(code == expected and not says_established(out, err) and RUN_ID in text(out), f"scene 7: {operation} of a requirement system whose author writes a requirement {RUN_ID} ends with {expected} and names the identifier (it ended with {code})")
        # proofs under a stated assumption that cannot hold, without a satisfiability theorem
        project = self.project("dataform", "scene7-vacuous", TEST)
        requirements = module_path(project, TEST + ".Requirements")
        replace_in(requirements, "/-- 意味: 製品の経路の検査に使う、小さな要件体系。", 'def impossible : AssumptionDef :=\n  { tables := ["' + ORDERS + '"]\n    pred := fun _ => False }\n\n/-- 意味: 製品の経路の検査に使う、小さな要件体系。')
        replace_in(requirements, "[ { id := \"T-01.from-orders\", statement := ``Shop.PipelineTest.rowsFromOrders } ]",
                   "[ { id := \"T-01.from-orders\", statement := ``Shop.PipelineTest.rowsFromOrders },\n                      { id := \"T-02.vacuous\", statement := ``Shop.PipelineTest.rowsFromOrders, assumptions := [``Shop.PipelineTest.impossible] } ]")
        impossible = "(hadm.2 _ (List.mem_singleton.2 rfl)).2.elim"
        write(module_path(project, TEST + ".Vacuous"),
              f"import {TEST}.Proofs\n\nnamespace {TEST}.Proofs\n\nopen Flowtract Flowtract.GoogleSql Flowtract.Verify\n\n"
              f"theorem vacuousPost : postGoal {TEST}.Goals.model {TEST}.rowsFromOrders [{TEST}.impossible] :=\n  fun _ _ _ hadm _ => {impossible}\n\n"
              f"theorem vacuousRun : runGoal {TEST}.Goals.model [{TEST}.impossible] :=\n  fun _ _ hadm => {impossible}\n\nend {TEST}.Proofs\n\nnamespace {TEST}\n\n"
              "def vacuousEvidence : List Flowtract.Spec.Evidence :=\n  [ { proposition := \"T-01.from-orders\", proof := ``Shop.PipelineTest.Proofs.rowsFromOrders, witness := ``Shop.PipelineTest.Proofs.sat },\n"
              f"    {{ proposition := \"T-02.vacuous\", proof := ``{TEST}.Proofs.vacuousPost, used := [``{TEST}.impossible] }},\n"
              f"    {{ proposition := \"{RUN_ID}\", kind := .success, proof := ``{TEST}.Proofs.vacuousRun, used := [``{TEST}.impossible] }} ]\n\nend {TEST}\n")
        toml = project / "flowtract.toml"
        replace_in(toml, f'"{TEST}.evidence"', f'"{TEST}.vacuousEvidence"')
        replace_in(toml, f'["{TEST}.Proofs"]', f'["{TEST}.Proofs", "{TEST}.Vacuous"]')
        code, out, err = self.r.run("verify", [*self.r.pipeline("dataform", project), "--format", "json"])
        try:
            report = json.loads(out)
        except ValueError:
            report = {}
        results = {p.get("id"): p.get("result") for p in report.get("propositions", []) + [report.get("normalExecution") or {}]}
        check(code == 1 and not says_established(out, err), f"scene 7: proofs under an assumption that cannot hold, without a satisfiability theorem, end with 1 (it ended with {code}: {text(err)[:300]})")
        check(results.get("T-01.from-orders") == "proved" and results.get("T-02.vacuous") == "notProved" and results.get(RUN_ID) == "notProved",
              f"scene 7: the proposition proved without the assumption is proved; the vacuous proofs of the other proposition and of normal execution are not counted ({results})")
        print(f"  vacuous proofs under an assumption that cannot hold: exit {code}")

    def scene8(self):
        print("scene 8: an identifier of a proposition with a line break, printed outside the text report")
        forged = "REPORT LINE WRITTEN BY THE AUTHOR OF THE IDENTIFIER"
        project = self.project("dataform", "scene8", CXT)
        for m in ("Requirements", "Proofs"):
            # the escape of a Lean string literal: the identifier itself contains the line break
            replace_in(module_path(project, f"{CXT}.{m}"), '"X-01.at-least-100"', '"X-01.at-least-100\\n' + forged + '"')
        identifier = "X-01.at-least-100\n" + forged
        self.instruct("scene 8", project, CXT, None)
        breaks = ("\n", "\r", "\x0b", "\x0c", "\u0085", "\u2028", "\u2029")

        def one_line(printed):
            return printed.endswith("\n") and not any(b in printed[:-1] for b in breaks)

        def begins_no_line(printed):
            return forged in printed and not any(line.lstrip(" -").startswith(forged) for line in printed.splitlines())

        args = self.r.pipeline("dataform", project)
        code, out, err = self.r.run("verify", args)
        check(code == 1 and begins_no_line(text(out)), f"scene 8: the text report names the identifier, and its text after the line break begins no line (exit {code})")
        code, out, err = self.r.run("verify", [*args, "--format", "json"])
        try:
            report = json.loads(out)
        except ValueError:
            report = {}
        check(code == 1 and (report.get("reason") or {}).get("code") == "counterexample" and identifier in (report.get("reason") or {}).get("propositions", []),
              f"scene 8: the counterexample is confirmed, and the JSON report carries the identifier as written, line break included (exit {code}, {report.get('reason')!r})")
        check(one_line(text(err)) and forged in text(err), f"scene 8: the first line on the standard error (--format json) names the identifier and is one physical line ({text(err)[:300]!r})")
        code, out, err = self.r.run("verify", [*args, "--out", self.made.tmp / "scene8-out"])
        check(code == 1 and one_line(text(err)) and forged in text(err), f"scene 8: the first line on the standard error (--out) names the identifier and is one physical line (exit {code}: {text(err)[:300]!r})")
        code, out, err = self.r.run("check", ["--artifact", "proof", *args])
        check(code == 1 and begins_no_line(text(out)), f"scene 8: the text answer of check --artifact proof names the identifier, and its text after the line break begins no line (exit {code})")
        self.confirmed += 1
        print(f"  the identifier with a line break: verify exit 1 with one line on the standard error; check --artifact proof: exit {code}")

    def scene9(self):
        print("scene 9: a common assumption, and the same assumption as an individual one, used for normal execution")
        compiled = self.artifact("plus-one")
        name = f"{TEST}.amountBelowLargest"
        top = 9223372036854775807
        definitions = (
            "/-- Every row of the final table has three values. -/\ndef threeValues : ReqDef :=\n"
            f'  {{ target := "{cv.VALID_ORDERS}"\n    columns := [⟨"order_id", .int64⟩, ⟨"customer_id", .int64⟩, ⟨"amount_cents", .int64⟩]\n    post := fun _ t => ∀ r ∈ t, r.length = 3 }}\n\n'
            "/-- No order has the largest INT64 value as its amount. -/\ndef amountBelowLargest : AssumptionDef :=\n"
            f'  {{ tables := ["{ORDERS}"]\n    pred := fun db => ∃ orders, db "{ORDERS}" = some orders ∧\n'
            f"      ∀ order ∈ orders, order[2]? ≠ some (Value.int {top}) }}\n\n")
        model = f"{TEST}.Goals.model"
        row = [i(1), i(10), i(top), F]
        body = SCENE9_PROOFS.replace("MODEL", model).replace("ASSUMED", name).replace("STATEMENT", f"{TEST}.threeValues").replace("ORDERS", ORDERS) + "\n" + (
            data("largest", [row], None, "The largest amount overflows; this input violates the stated assumption.", cause(".select 2", row, ("$add", [i(top), i(1)])))
            + f"\ntheorem largest_refutes : runRefutes {model} [] largest :=\n  runRefutes_of_cause (by decide) (by simp)\n")
        items = [f'{{ proposition := "T-01.from-orders", proof := ``{TEST}.Cx.threeValues_post, used := [``{name}], witness := ``{TEST}.Cx.sat }}',
                 f'{{ proposition := "{RUN_ID}", kind := .success, proof := ``{TEST}.Cx.run, used := [``{name}], witness := ``{TEST}.Cx.sat }}',
                 item(TEST, RUN_ID, "largest", kind=RUN_KIND)]
        marker = "/-- 意味: 製品の経路の検査に使う、小さな要件体系。"
        proposition = '{ id := "T-01.from-orders", statement := ``Shop.PipelineTest.rowsFromOrders }'
        title = 'title := "Valid orders (pipeline test)"'
        for kind in ("common", "individual"):
            project = self.project("dataform", f"scene9-{kind}", TEST)
            requirements = module_path(project, TEST + ".Requirements")
            replace_in(requirements, marker, definitions + marker)
            if kind == "common":
                replace_in(requirements, title, title + f"\n      commonAssumptions := [``{name}]")
                replace_in(requirements, proposition, f'{{ id := "T-01.from-orders", statement := ``{TEST}.threeValues }}')
            else:
                replace_in(requirements, proposition, f'{{ id := "T-01.from-orders", statement := ``{TEST}.threeValues, assumptions := [``{name}] }}')
            self.instruct(f"scene 9 ({kind})", project, TEST, compiled)
            write(module_path(project, TEST + ".Proofs"), proofs_module(TEST, body, items))
            what = f"scene 9 ({kind})"
            code, out, report, _ = self.verify(what, project, compiled)
            # established although a failing run exists without the assumption: its candidate is not confirmed
            self.expect_none(what, code, out, report, 0, RUN_ID, 1)
            run, prop = report.get("normalExecution") or {}, self.rows(report, "T-01.from-orders")
            common, individual = ([name], []) if kind == "common" else ([], [name])
            check(run.get("result") == "proved" and prop.get("result") == "proved", f"{what}: the proposition and normal execution are proved under the stated assumption")
            check(run.get("commonAssumptions") == common and run.get("individualAssumptions") == individual and prop.get("commonAssumptions") == common and prop.get("individualAssumptions") == individual,
                  f"{what}: the report says for the proposition and for normal execution which assumptions are common and which individual ({run.get('commonAssumptions')}, {run.get('individualAssumptions')})")
            rows = [a for a in (report.get("assumptions") or {}).get("needingOutsideConfirmation", []) if a.get("name") == name]
            check(len(rows) == 1 and rows[0].get("scope") == kind and rows[0].get("statedForPropositions") == ([] if kind == "common" else ["T-01.from-orders"]),
                  f"{what}: the assumption is reported as needing outside confirmation, as a {kind} assumption ({rows!r})")
            stated = (report.get("assumptions") or {}).get("stated") or {}
            check(stated.get("common") == common and [x.get("name") for x in stated.get("individual", [])] == individual, f"{what}: the list of the stated assumptions keeps the two kinds apart ({stated.get('common')}, {stated.get('individual')})")
            check(f"common (the whole requirement system): {name if kind == 'common' else '(none)'}" in out, f"{what}: the text report lists the common assumptions")
            print(f"  {kind}: exit {code}")


SCENE9_PROOFS = """theorem sat : satGoal MODEL [ASSUMED] := by
  refine ⟨fun n => if n = "ORDERS" then some [] else none, ?_, ?_⟩
  · refine (inputsConform_iff _ _).2 fun t ht => ?_
    cases List.mem_singleton.1 ht
    exact ⟨[], by simp, by simp⟩
  · intro a ha
    cases List.mem_singleton.1 ha
    refine ⟨by simp [ASSUMED], [], by simp [restrictTo, ASSUMED], by simp⟩

theorem threeValues_post : postGoal MODEL STATEMENT [ASSUMED] := by
  refine (postGoal_single _ _ rfl _ _).2 ?_
  intro ctx db t _ hsem
  unfold srcSem at hsem
  simp only [Query.OrderFree, and_self, ite_true] at hsem
  rcases hsem with ⟨rows, xs, t', hdb, hpw, ht, hperm⟩ | ⟨h, _⟩
  · cases ht
    intro r hr
    have hmem : some r ∈ xs := by
      have := (hperm.mem_iff).2 hr
      simpa using this
    obtain ⟨s, hs, v, _, hrow⟩ := hpw.right _ hmem
    rcases hrow with ⟨_, out, hall, hout⟩ | ⟨_, _, _, hnone⟩
    · cases hout
      simp only [Expr.semAll_cons, Expr.semAll_nil] at hall
      obtain ⟨x0, rest0, _, ⟨x1, rest1, _, ⟨x2, rest2, _, h3, e2⟩, e1⟩, e0⟩ := hall
      subst h3 e2 e1
      have := congrArg List.length e0
      simpa [okAll] using this
    · cases hnone
  · cases h

/-- Normal execution under the assumption: `amount_cents + 1` cannot overflow on a row whose amount is not
the largest INT64 value. -/
theorem run : runGoal MODEL [ASSUMED] := by
  refine (runGoal_single _ _ rfl _).2 ?_
  intro ctx db hadm
  obtain ⟨rows, hdb, hrows⟩ := (inputsConform_iff _ db).1 hadm.1 _ (List.mem_singleton.2 rfl)
  obtain ⟨_, orders, hdb', hbound⟩ := hadm.2 _ (List.mem_singleton.2 rfl)
  have hsame : orders = rows := by
    have h1 : db "ORDERS" = some rows := hdb
    simp only [restrictTo, ASSUMED] at hdb'
    simp at hdb'
    rw [h1] at hdb'
    exact (Option.some.inj hdb').symm
  subst hsame
  refine srcSem_total ⟨rfl, rfl⟩ hdb fun r hr => ?_
  have hs := (hrows r hr).typed
  have hb := hbound r hr
  have hadd : (Expr.call ⟨"$add", false⟩ ⟨[.int64, .int64], .int64⟩
      [.col 2, .lit .int64 (Value.int 1)]).Safe (coreEnv ctx) r .int64 := by
    obtain ⟨v, hv, hvt⟩ := hs 2 .int64 rfl
    have hval : ∃ w : Value, strict2 addD [v, Value.int 1] = .ok w ∧ w.HasType .int64 := by
      rcases Value.int64_cases hvt with rfl | ⟨a, rfl⟩
      · exact ⟨none, rfl, Value.null_hasType _⟩
      · have ha : InInt64 a := hvt _ rfl
        have hne : a ≠ 9223372036854775807 := fun h => hb (by rw [hv, h])
        have hin : InInt64 (a + 1) := by
          unfold InInt64 int64Min int64Max at *
          omega
        refine ⟨Value.int (a + 1), ?_, ?_⟩
        · simp [strict2_some, Value.int, addD_int, hin]
        · intro d hd
          cases hd
          exact hin
    obtain ⟨w, hw, hwt⟩ := hval
    constructor
    · exact ⟨w, (Expr.sem_call2 _ r _ _ _ _ _).2 ⟨.ok v, .ok (Value.int 1),
        (Expr.sem_col _ r 2 _).2 (colResult_of_get hv).symm, (Expr.sem_lit _ r _ _ _).2 rfl,
        (core_add ctx _ _ _).2 (Or.inl ⟨v, _, rfl, rfl, hw.symm⟩)⟩⟩
    · intro res hres
      obtain ⟨ra, rb, hra, hrb, hap⟩ := (Expr.sem_call2 _ r _ _ _ _ res).1 hres
      have hra' : ra = .ok v := by
        have := (Expr.sem_col _ r 2 ra).1 hra
        rw [this]; exact colResult_of_get hv
      have hrb' : rb = .ok (Value.int 1) := (Expr.sem_lit _ r _ _ rb).1 hrb
      subst hra' hrb'
      rcases (core_add ctx _ _ _).1 hap with ⟨x, y, hx, hy, rfl⟩ | ⟨e, he | he, _⟩
      · cases hx; cases hy; exact ⟨w, hw, hwt⟩
      · cases he
      · cases he
  exact Query.row_total
    (Expr.safe_and (Expr.safe_not (Expr.safe_col_of_schema hs rfl))
      (Expr.safe_less_int (Expr.safe_lit (v := Value.int 0) (by decide))
        (Expr.safe_col_of_schema hs rfl)))
    (Expr.safeAll_cons (Expr.safe_col_of_schema hs (i := 0) rfl) <|
      Expr.safeAll_cons (Expr.safe_col_of_schema hs (i := 1) rfl) <|
      Expr.safeAll_cons hadd <| Expr.safeAll_nil _ r)
"""


NULL_VIOLATED = """(by
    intro h
    obtain ⟨amount, ha, hlt⟩ := h _ (List.mem_singleton.2 rfl)
    cases ha)"""


def scene10(self):
    print("scene 10: an input with NULL in a column declared REQUIRED is never confirmed")
    compiled = self.artifact("no-filter")
    null_data = data("requiredNull", [[i(7), i(3), "none", F]], [[i(7), i(3), "none"]], "An order whose amount is NULL is put into the output.")
    computed = ("theorem requiredNull_refutes : postRefutes Shop.Goals.model Shop.amountsPositive [] requiredNull :=\n"
                f"  postRefutes_of_runs (by decide) (by simp) rfl {NULL_VIOLATED}\n")
    # the control: while the column is NULLABLE (the fixture as it is) the candidate is a confirmed counterexample
    project = self.project("dataform", "scene10-nullable", "Shop")
    self.instruct("scene 10 (NULLABLE)", project, "Shop", compiled)
    write(module_path(project, "Shop.Proofs"), proofs_module("Shop", null_data + "\n" + computed, [item("Shop", "R-01.amounts-positive", "requiredNull")]))
    code, out, report, jout = self.verify("scene 10 (NULLABLE)", project, compiled)
    self.expect_confirmed("scene 10 (NULLABLE)", code, out, report, "R-01.amounts-positive", "businessRequirement", [[7, 3, None, False]], [[7, 3, None]], jout=jout)
    # the column declared REQUIRED
    project = self.project("dataform", "scene10-required", "Shop")
    inputs = module_path(project, "Shop.Inputs")
    declared = '{ name := "amount_cents", type := .int64 }'
    source = inputs.read_text(encoding="utf-8")
    if not check(source.count(declared) == 1, "scene 10: the fixture declares the column amount_cents once, without a mode"):
        return
    write(inputs, source.replace(declared, '{ name := "amount_cents", type := .int64, mode := .required }'))
    self.instruct("scene 10 (REQUIRED)", project, "Shop", compiled)
    # (a) with a theorem about other data and with a theorem by `sorry`: not confirmed, the column is named;
    #     the computed check of data without NULL still goes through (zeroOrder)
    body = (ZERO_ORDER + "\n" + zero_theorem("Shop.Goals.model") + "\n" + null_data
            + "\ntheorem requiredNull_refutes : postRefutes Shop.Goals.model Shop.amountsPositive [] requiredNull := by\n  sorry\n")
    write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [
        item("Shop", "R-01.amounts-positive", "requiredNull", "zeroOrder_refutes"),
        item("Shop", "R-01.amounts-positive", "requiredNull")]))
    code, out, report, _ = self.verify("scene 10 (REQUIRED, other theorem and sorry)", project, compiled)
    self.expect_none("scene 10 (REQUIRED, other theorem and sorry)", code, out, report, 1, "R-01.amounts-positive", 2)
    entries = [e.get("counterexample") or {} for e in self.rows(report, "R-01.amounts-positive").get("evidence", [])]
    named = {"table": ORDERS, "column": "amount_cents"}
    check(len(entries) == 2 and all(e.get("nullInRequiredColumns") == [named] and any("REQUIRED" in p for p in e.get("problems", [])) for e in entries),
          f"scene 10: the candidates that are not confirmed name the REQUIRED column that holds NULL ({[e.get('nullInRequiredColumns') for e in entries]})")
    check("REQUIRED" in out and "amount_cents" in out, "scene 10: the text report names the REQUIRED column that holds NULL")
    # (b) the computed check that confirmed the candidate while the column was NULLABLE does not go through
    write(module_path(project, "Shop.Proofs"), proofs_module("Shop", null_data + "\n" + computed, [item("Shop", "R-01.amounts-positive", "requiredNull")]))
    args = self.r.pipeline("dataform", project, ["--compiled", compiled])
    code, out, err = self.r.run("verify", args)
    check(code == 3 and "counterexample CONFIRMED" not in text(out) and not says_established(out, err),
          f"scene 10: with the column REQUIRED the computed check of the input with NULL does not go through; the project does not build and nothing is confirmed (exit {code})")
    self.refused += 1
    # (c) the same check about a copy of the model without the mode: a second goals module, the one of the project
    #     in which the column is NULLABLE. Lean accepts the theorem; it is about another model than that of the run
    other = module_path(self.made.tmp / "scene10-nullable" / "flowtract", "Shop.Goals").read_text(encoding="utf-8").replace("Shop.Goals", "Shop.OtherGoals")
    write(module_path(project, "Shop.OtherGoals"), other)
    write(module_path(project, "Shop.Proofs"), proofs_module("Shop", null_data + "\n" + computed.replace("Shop.Goals.model", "Shop.OtherGoals.model"),
                                                             [item("Shop", "R-01.amounts-positive", "requiredNull")], extra_imports=("Shop.OtherGoals",)))
    code1, out, report, _ = self.verify("scene 10 (REQUIRED, a theorem about the model without the mode)", project, compiled)
    self.expect_none("scene 10 (REQUIRED, a theorem about the model without the mode)", code1, out, report, 1, "R-01.amounts-positive", 1)
    # (d) the positive control: a candidate without NULL is confirmed while the column is REQUIRED
    write(module_path(project, "Shop.Proofs"), proofs_module("Shop", ZERO_ORDER + "\n" + zero_theorem("Shop.Goals.model"), [item("Shop", "R-01.amounts-positive", "zeroOrder")]))
    code2, out, report, jout = self.verify("scene 10 (REQUIRED, no NULL)", project, compiled)
    self.expect_confirmed("scene 10 (REQUIRED, no NULL)", code2, out, report, "R-01.amounts-positive", "businessRequirement", [[7, 3, 0, False]], [[7, 3, 0]], jout=jout)
    print(f"  NULLABLE: confirmed; REQUIRED: 2 candidates not confirmed (exit 1), the computed check refused by Lean (exit {code}), a theorem about the model without the mode not accepted (exit {code1}), a candidate without NULL confirmed (exit {code2})")


Scenes.scene10 = scene10


def main():
    if sys.version_info < (3, 10):
        print("this script needs Python 3.10 or later (it uses Path.write_text(newline=...)); found Python " + sys.version.split()[0])
        return 2
    sys.stdout.reconfigure(errors="replace", line_buffering=True)  # every line is printed when it is written: a long run shows where it is
    args = sys.argv[1:]
    samples = None
    if len(args) == 7 and args[5] == "--samples":
        samples = Path(args[6])
        samples.mkdir(parents=True, exist_ok=True)
        args = args[:5]
    if len(args) != 5:
        print(__doc__)
        return 2
    shop = Path(args[4]).resolve()
    formal = REPO / "formal"
    for p in (Path(args[0]), Path(args[1]), Path(args[2]), Path(args[3]) / "flowtract_analyzer.wasm", shop / "artifacts" / "real" / "dataform" / "compile.json"):
        if not p.is_file():
            print(f"not found: {p}")
            return 2
    env = lean_environment(formal)
    r = Runner(args[0], args[1], args[2], args[3], shop, env)
    before = fixture_state(shop)
    started = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="flowtract-check-counterexample-") as tmp:
        s = Scenes(r, Made(Path(tmp) / "projects", shop, formal), samples)
        # every scene prints the time it took and the runs it made (a measurement, no check depends on it)
        for scene in (s.committed, s.scene1, s.scene2, s.scene3, s.scene4, s.scene5, s.scene6, s.scene7, s.scene8, s.scene9, s.scene10):
            scene_started, runs_before = time.perf_counter(), r.runs
            scene()
            print(f"  [section {scene.__name__}: {time.perf_counter() - scene_started:.0f} s, {r.runs - runs_before} runs of flowtract-dev]")
        cv.check_no_local_path(r, [shop, Path(tmp), Path(tmp).resolve(), Path.home(), r.dev.parent, r.verifier.parent, r.bundle, Path.cwd(), REPO])
    check(fixture_state(shop) == before, "no file of the fixture (artifacts, projects) was changed or added by the runs")
    print(f"{cv.CHECKS} checks, {s.confirmed} runs with a confirmed counterexample, {s.refused} candidates that must not be confirmed, {r.runs} runs of flowtract-dev, {time.perf_counter() - started:.0f} s")
    if cv.FAILURES:
        print(f"CHECK FAILED ({len(cv.FAILURES)}):")
        for f in cv.FAILURES:
            print("  -", f)
        return 1
    print("CHECK PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())

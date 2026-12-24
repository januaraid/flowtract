#!/usr/bin/env python3
"""The contract of the program that reads a candidate of a counterexample and asks the kernel about it, on the shop fixture (no proof).

    python scripts/check_counterexample.py <flowtract-dev executable> <flowtract-verify executable>
                                           <flowtract-model executable> <analyzer bundle dir> <testdata/shop dir>
                                           [--jobs <n>] [--samples <dir>] [--only <scene>,...]

Run when that program changes (`evidence` of principles/Principles/Checks/Table.lean). What a counterexample is, is decided by
the definitions of the specification and by the Lean kernel, and is not repeated here. The scenes:

* committed: the counterexample of the fixture (`Shop.CounterexampleTest`) is confirmed from the real artifacts of Dataform and
  dbt, with the same data in both reports, and `instruct` writes the committed goals again;
* scene3: a run-time error at the bounds of INT64: kind, place and values of the cause arrive; the same data with another
  cause are not confirmed; every INT64 value arrives as a text of its digits;
* scene4: candidates that must not be confirmed: data outside the declared schema, a theorem about other data or by `sorry`,
  data that are not written out, a stated assumption that does not hold.

`--samples <dir>` keeps the reports of the scenes. How a run ends: scripts/check_sections.py. The helpers and what has to be
built before are those of scripts/check_verify.py. Standard library only.
"""
import json
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as sections  # noqa: E402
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
    "renamed": f"SELECT order_id, customer_id, DIV(order_id, amount_cents) AS amount_cents FROM (SELECT customer_id AS order_id, order_id AS customer_id, amount_cents {FROM})",
    "abs": f"SELECT order_id, customer_id, ABS(amount_cents) AS amount_cents {FROM} WHERE NOT is_cancelled",
    "guarded": f"SELECT order_id, customer_id, amount_cents + 1 AS amount_cents {FROM} WHERE amount_cents < 100",
    "swapped-columns": f"SELECT customer_id, order_id, amount_cents {FROM} WHERE NOT is_cancelled AND 0 < amount_cents",
}


COLUMNS = ["order_id", "customer_id", "amount_cents", "is_cancelled", "ordered_at", "updated_at"]
TYPES = ["INT64", "INT64", "INT64", "BOOL", "TIMESTAMP", "TIMESTAMP"]
# The two times of every order of the scenes, which no statement here speaks about: microseconds since 1970-01-01 (UTC).
TIME = 1700000000000000
EPOCH = {"type": "TIMESTAMP", "value": "1970-01-01 00:00:00.000000 UTC", "microseconds": "0"}  # of the committed counterexample
TIME_VALUE = {"type": "TIMESTAMP", "value": "2023-11-14 22:13:20.000000 UTC", "microseconds": str(TIME)}


def order(r):
    """The Lean text of a row of the table of orders: the four values a scene gives, and the two times."""
    return "[" + ", ".join([*r, *[f"some (.timestamp {TIME})"] * 2]) + "]"


def data(name, rows, outcome, note, cause=None, early=False, error=".overflow"):
    """The Lean text of the data of a counterexample: one input table of orders, what the run shows and,
    for a failing run, optionally the stated cause (the Lean text of a `NodeCause`)."""
    out = f".failure {error}" if outcome is None else ".success [" + ", ".join("[" + ", ".join(r) + "]" for r in outcome) + "]"
    return (f"def {name} : Counterexample :=\n  {{ inputs := [(\"{ORDERS}\", [" + ", ".join(order(r) for r in rows) + f"])]\n"
            f"    shown := {out}\n    note := \"{note}\"" + (f"\n    cause := some {cause}" if cause else "")
            + ("\n    reference := .early" if early else "") + " }\n")


def cause(expression, row, error=".overflow"):
    """The Lean text of a stated cause: the whole expression of a column of the select list of the final table, on a row of the orders."""
    cells = ", ".join(f"some ({v})" for v in [*row, *[f"some (.timestamp {TIME})"] * 2])
    return f'⟨"{cv.VALID_ORDERS}", ⟨[], some {expression}, [], [{cells}], {error}⟩⟩'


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


def typed_orders(rows, time=None):
    return [[tv(v) for v in r] + [time or TIME_VALUE] * 2 for r in rows]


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


ZERO = [[i(7), i(3), i(0), F]]
ZERO_ORDER = data("zeroOrder", ZERO, [[i(7), i(3), i(0)]], "An order with the amount 0 is put into the output.")


# The computed forms the instructions name: everything but the assumptions and the violation is computed.
POST_COMPUTED = "postRefutes_of plainWorld (fun _ => {}) rfl (by decide) (conforms_nil rfl) nofun (by same_run)"
RUN_COMPUTED = "runRefutes_of plainWorld (fun _ => {}) rfl (by decide) (conforms_nil rfl) nofun (by same_run)"


def zero_theorem(model, name="zeroOrder"):
    return f"theorem {name}_refutes : postRefutes {model} [] Shop.amountsPositive [] {name} :=\n  {POST_COMPUTED} {AMOUNT_VIOLATED}\n"


def proofs_module(ns, body, items, extra_imports=(), goals=None):
    """A module of proofs: the theorems in the namespace `<ns>.Cx`, the evidence as `<ns>.evidence`."""
    return ("".join(f"import {m}\n" for m in (goals or f"{ns}.Goals", "Flowtract.Verify.Counterexample", *extra_imports))
            + f"\nnamespace {ns}.Cx\n\nopen Flowtract Flowtract.GoogleSql.Core Flowtract.Verify\n\n{body}\nend {ns}.Cx\n\nnamespace {ns}\n\n"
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

    def verify(self, what, project, compiled, framework="dataform", both=False):
        """Runs `verify`; the exit code, the text report (None where it was not asked for: both reports print one list of
        items and the results of one outcome, theorems reports_same_items and result_forms_agree; `both` is for the scenes
        that look at the words and digits of the text form), the JSON report."""
        args = self.r.pipeline(framework, project, ["--compiled", compiled] if compiled else None)
        jcode, jout, jerr = self.r.run("verify", [*args, "--format", "json"])
        code, out, err = self.r.run("verify", args) if both else (jcode, None, jerr)
        check(code == jcode and not (says_established(jout, jerr) and jcode), f"{what}: the text form and the JSON form end with the same exit code, and only 0 says established ({code}, {jcode}; {text(err)[:300]})")
        try:
            report = json.loads(jout)
        except ValueError:
            report = {}
        check_end_document(jout, jcode, f"{what} (json)")
        return code, None if out is None else text(out), report, jout

    def rows(self, report, proposition):
        """The proposition's row of the JSON report (normal execution has a place of its own)."""
        if proposition == RUN_ID:
            return report.get("normalExecution") or {}
        return next((p for p in report.get("propositions", []) if p.get("id") == proposition), {})

    def expect_confirmed(self, what, code, out, report, proposition, violates, rows, outcome, sample=None, jout=b"", differ=False, time=None, others=()):
        """The run reports exactly one confirmed counterexample for `proposition`, and one for each of `others`, with the data given
        (`rows`: the rows of the orders; `outcome`: the rows of the target, or None for a failing run).
        `differ`: the SQL also gives other output columns than stated, which is the first reason of the report;
        the counterexample is reported all the same."""
        self.confirmed += 1
        check(code == 1, f"{what}: verify ends with 1 (it ended with {code})")
        check(str(report.get("message")).startswith(NOT_ESTABLISHED), f"{what}: the headline is {NOT_ESTABLISHED}")
        if out is not None:
            check(out.startswith(NOT_ESTABLISHED) and not says_established(out.encode(), b""), f"{what}: the headline of the text report is {NOT_ESTABLISHED}")
            check("COUNTEREXAMPLE" in out and "counterexample CONFIRMED" in out and "BigQuery" in out, f"{what}: the text report names the confirmed counterexample and its scope")
        if differ:
            check(report.get("established") is False and (report.get("reason") or {}).get("code") == "outputColumns" and (report.get("outputColumns") or {}).get("differences"),
                  f"{what}: the first reason is the output columns, and the report lists them ({report.get('reason')!r})")
        else:
            check(report.get("established") is False and (report.get("reason") or {}).get("code") == "counterexample" and proposition in (report.get("reason") or {}).get("propositions", []),
                  f"{what}: the reason of the JSON report is a counterexample for {proposition} ({report.get('reason')!r})")
        check(self.rows(report, proposition).get("result") == "counterexample", f"{what}: the result of {proposition} is counterexample")
        refuted = [p.get("id") for p in report.get("propositions", []) + [report.get("normalExecution") or {}] if p.get("result") == "counterexample" and p.get("id") != proposition]
        check(sorted(refuted) == sorted(others), f"{what}: no other proposition is reported as counterexample ({refuted}, given: {list(others)})")
        found = [c for c in report.get("counterexamples", []) if c.get("proposition") == proposition]
        if not check(len(found) == 1 and len(report.get("counterexamples", [])) == 1 + len(others), f"{what}: the report lists one confirmed counterexample for {proposition} ({[c.get('proposition') for c in report.get('counterexamples', [])]})"):
            return
        c = found[0]
        content = c.get("content") or {}
        inputs = content.get("inputs", [])
        check(c.get("violates") == violates and c.get("target") == cv.VALID_ORDERS and (c.get("upstream") or {}).get("inputTables") == [ORDERS],
              f"{what}: it says what is violated ({c.get('violates')}), the final table and the input tables")
        check(len(inputs) == 1 and inputs[0].get("table") == ORDERS and inputs[0].get("rows") == typed_orders(rows, time) and inputs[0].get("columns") == COLUMNS
              and inputs[0].get("columnTypes") == TYPES,
              f"{what}: it carries the input rows of the candidate, every value with its type and INT64 values as decimal text, with the column names and types ({inputs!r})")
        check(report.get("schema") == "flowtract-verify-output/5" and large_numbers(jout or json.dumps(report)) == [],
              f"{what}: the report is the format flowtract-verify-output/5 and holds no JSON number at or beyond 2^53 ({large_numbers(jout or json.dumps(report))[:3]})")
        for r in rows:
            for v in r:
                if isinstance(v, int) and not isinstance(v, bool) and abs(v) >= 2 ** 53 - 1 and jout:
                    check(f'{{"type":"INT64","value":"{v}"}}' in text(jout).replace(" ", ""), f"{what}: the INT64 value {v} arrives digit by digit as text in the bytes of the JSON report")
                    check(out is None or str(v) in out, f"{what}: the INT64 value {v} arrives digit by digit in the text report")
        real = c.get("realizability") or {}
        check(c.get("reproducedOnBigQuery") is False and real.get("inFormalModel") == "theorem" and real.get("inRealEnvironment") == "notConfirmed"
              and "counterexample_realizable" in str(real.get("text")) and isinstance(real.get("unfitColumns"), list),
              f"{what}: it keeps apart that the input is realizable in the formal model (a theorem) and that nothing is confirmed about a real environment ({real!r})")
        result = content.get("outcome") or {}
        if outcome is None:
            check(result.get("kind") == "failure" and (result.get("error") or {}).get("code") == "overflow", f"{what}: the presented result is a run-time error, with its kind ({result!r})")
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
        if sample and self.samples and out is not None:
            (self.samples / f"{sample}.txt").write_text(out, encoding="utf-8", newline="\n")
            (self.samples / f"{sample}.json").write_bytes(jout)

    def expect_cause(self, what, out, report, expression, column, words, row):
        """The confirmed counterexample of a failing run carries the stated cause as confirmed by the kernel: `expression`
        of the select list, which gives the output column `column` and whose text is `words`, on the row of the orders."""
        outcome = ((report.get("counterexamples") or [{}])[0].get("content") or {}).get("outcome", {})
        c = outcome.get("cause") or {}
        place = c.get("place") or {}
        check(c.get("confirmedByKernel") is True and c.get("node") == cv.VALID_ORDERS and place.get("path") == [] and place.get("operator") == "project"
              and place.get("expression") == expression and place.get("outputColumn") == column and (c.get("error") or {}).get("code") == "overflow",
              f"{what}: the JSON report carries the stated cause as confirmed by the kernel: node, output column and kind of error ({c!r})")
        check(place.get("expressionText") == words and place.get("function") == words.split("(", 1)[0],
              f"{what}: the confirmed cause says which computation it is, and names the function that fails ({place!r})")
        amount = {"type": "INT64", "value": str(row[2])}
        operands = [{"text": "orders.amount_cents", "value": amount}] + ([{"text": "1", "value": {"type": "INT64", "value": "1"}}] if words.startswith("+") else [])
        check(c.get("operands") == operands, f"{what}: the confirmed cause carries the operands of the failing call with their values ({c.get('operands')!r})")
        check(c.get("row") == [{"value": v} for v in typed_orders([row])[0]], f"{what}: the confirmed cause carries the values of the row, with their types ({c.get('row')!r})")
        columns = [("order_id", "INT64"), ("customer_id", "INT64"), ("amount_cents", "INT64"), ("is_cancelled", "BOOL"), ("ordered_at", "TIMESTAMP"), ("updated_at", "TIMESTAMP")]
        check(c.get("sourceTable") == ORDERS and list(zip(c.get("rowColumns") or [], c.get("rowColumnTypes") or [])) == columns,
              f"{what}: the confirmed cause names the table the row is from, and its columns with their types ({c.get('sourceTable')!r}, {c.get('rowColumns')!r}, {c.get('rowColumnTypes')!r})")
        check("ONE cause" in str(c.get("text")) and "not the only" in str(c.get("text")), f"{what}: it says that the cause is one cause, not the only one")
        check(out is None or "cause CONFIRMED by the kernel" in out and words in out and "note of the author (an explanation, NOT checked by Flowtract)" in out,
              f"{what}: the text report keeps the confirmed cause and the note of the author apart")

    def expect_none(self, what, code, out, report, expected, proposition, candidates):
        """The run confirms no counterexample; the `candidates` given for `proposition` are reported as not confirmed."""
        self.refused += candidates
        check(code == expected, f"{what}: verify ends with {expected} (it ended with {code})")
        if out is not None:
            check("COUNTEREXAMPLE" not in out and "counterexample CONFIRMED" not in out, f"{what}: the text report names no counterexample")
            check(out.count("NOT CONFIRMED") >= candidates, f"{what}: the text report says of each candidate that it is not confirmed")
        check(report.get("counterexamples") == [] and (report.get("reason") or {}).get("code") != "counterexample", f"{what}: the JSON report lists no counterexample and gives another reason ({report.get('reason')!r})")
        results = [p.get("result") for p in report.get("propositions", []) + [report.get("normalExecution") or {}]]
        check("counterexample" not in results, f"{what}: no proposition has the result counterexample ({results})")
        entries = [e.get("counterexample") for e in self.rows(report, proposition).get("evidence", []) if e.get("counterexample")]
        check(len(entries) == candidates and all(e.get("confirmed") is False and e.get("problems") for e in entries),
              f"{what}: every candidate of {proposition} is listed as not confirmed, with what is wrong ({len(entries)} listed)")
        if expected == 0:
            check(str(report.get("message")).startswith(ESTABLISHED) and (out or ESTABLISHED).startswith(ESTABLISHED) and report.get("established") is True, f"{what}: the verification is established")
        else:
            check(str(report.get("message")).startswith(NOT_ESTABLISHED) and (out or NOT_ESTABLISHED).startswith(NOT_ESTABLISHED) and report.get("established") is not True, f"{what}: the verification is not established")

    # -----------------------------------------------------------------------------------------------------

    def committed(self):
        print("the counterexample committed in the fixture (Shop.CounterexampleTest, real artifacts)")
        contents = []
        for fw in ("dataform", "dbt"):
            project = self.project(fw, f"committed-{fw}", CXT)
            first = fw == "dataform"  # what looks at the Lean project and at the words is done for one framework
            code, out, report, jout = self.verify(f"{fw} committed", project, None, fw, both=first)
            self.expect_confirmed(f"{fw} committed", code, out, report, "X-01.at-least-100", "businessRequirement", [[7, 3, 1, False]], [[7, 3, 1]], f"committed-{fw}", jout, time=EPOCH)
            check((report.get("goalsModule") or {}).get("isTheOneOfThisRun") is True, f"{fw}: the committed goals module of the system is the one this run generates ({report.get('goalsModule')!r})")
            contents.append(report.get("counterexamples"))
            print(f"  {fw}: exit {code}")
            if not first:
                continue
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
            again = self.r.run("verify", [*self.r.pipeline(fw, project), "--format", "json"])
            check(again[1] == jout, f"{fw} committed: two runs give the same bytes")
            c, o, e = self.r.run("check", ["--artifact", "proof", *self.r.pipeline(fw, project)])
            check(c != 0 or "counterexample" in text(o) + text(e), f"{fw} committed: check --artifact proof does not pass silently (exit {c})")
            check(not says_established(o, e), f"{fw} committed: check --artifact proof says nothing of an established verification")
            cj, oj, ej = self.r.run("check", ["--artifact", "proof", *self.r.pipeline(fw, project), "--format", "json"])
            answer = cv.report_of(oj)
            contents_of = [(e.get("counterexample") or {}).get("content") for e in answer.get("evidence", []) if e.get("counterexample")]
            check(cj == c and answer.get("schema") == "flowtract-check-output/3" and large_numbers(text(oj)) == [],
                  f"{fw} committed: the JSON answer of check --artifact proof is the format flowtract-check-output/3 and holds no JSON number at or beyond 2^53 (exit {cj}, schema {answer.get('schema')!r})")
            check(len(contents_of) > 0 and all(x and x["inputs"][0].get("rows") == typed_orders([[7, 3, 1, False]], EPOCH) and x["inputs"][0].get("columnTypes") == TYPES for x in contents_of),
                  f"{fw} committed: the JSON answer of check --artifact proof writes the values of the candidate with their types ({len(contents_of)} candidates)")
            print(f"  {fw}: check --artifact proof: exit {c}")
        check(contents[0] == contents[1], "the confirmed counterexample is the same from the Dataform artifact and from the dbt compile results")

    def scene3(self):
        print("scene 3: an input value causes a run-time error")
        for name, amount, sample in (("plus-one", 9223372036854775807, "scene3-run-time-error"), ("abs", -9223372036854775808, None)):
            compiled = self.artifact(name)
            project = self.project("dataform", f"scene3-{name}", "Shop")
            self.instruct(f"scene 3 ({name})", project, "Shop", compiled)
            row = [i(1), i(10), i(amount), F]
            words = "+(orders.amount_cents, 1)" if name == "plus-one" else "ABS(orders.amount_cents)"
            stated = cause(2, row)
            # the same data with another cause (a column reference, which cannot fail), given with the theorem of the first
            other = cause(0, row)
            body = (data("boundAmount", [row], None, "The computed amount is outside INT64 for this order." + (FORGED_NOTE if name == "abs" else ""), stated)
                    + "\ntheorem boundAmount_refutes : runRefutes Shop.Goals.model [] [] boundAmount :=\n  " + RUN_COMPUTED + "\n\n"
                    + data("otherCause", [row], None, "The same input with another cause.", other))
            write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [item("Shop", RUN_ID, "otherCause", "boundAmount_refutes", kind=RUN_KIND), item("Shop", RUN_ID, "boundAmount", kind=RUN_KIND)]))
            code, out, report, jout = self.verify(f"scene 3 ({name})", project, compiled, both=True)
            self.expect_confirmed(f"scene 3 ({name})", code, out, report, RUN_ID, "normalExecution", [[1, 10, amount, False]], None, sample, jout)
            self.expect_cause(f"scene 3 ({name})", out, report, 2, "amount_cents", words, [1, 10, amount, False])
            evaluation = ((report.get("counterexamples") or [{}])[0].get("content") or {}).get("evaluation") or {}
            check(evaluation.get("reference") == "asWritten", f"scene 3 ({name}): the report says that the run does not rest on an earlier evaluation ({evaluation!r})")
            entries = [e.get("counterexample") or {} for e in self.rows(report, RUN_ID).get("evidence", [])]
            check([e.get("confirmed") for e in entries] == [False, True], f"scene 3 ({name}): the same data with another cause, given with the theorem of the first, are not confirmed ({[e.get('confirmed') for e in entries]})")
            unconfirmed = (((entries[0].get("content") or {}).get("outcome") or {}).get("cause") or {}) if entries else {}
            check(unconfirmed.get("confirmedByKernel") is False, f"scene 3 ({name}): the cause of the candidate that is not confirmed is not shown as confirmed ({unconfirmed.get('confirmedByKernel')!r})")
            self.refused += 1
            if name == "abs":
                # a text of the author cannot begin a line of the text report (review R7, m-1)
                note = (((report.get("counterexamples") or [{}])[0].get("content") or {}).get("authorNote") or {}).get("text", "")
                check("\n" + FORGED_LINE in note, f"scene 3 ({name}): the JSON report carries the note of the author as written, line break included")
                check(not any(line.strip().startswith(FORGED_LINE) for line in out.splitlines()) and "\\n" + FORGED_LINE in out,
                      f"scene 3 ({name}): in the text report a line break of the author's note is written as \\n and begins no line")

        project, compiled = self.project("dataform", "scene3-renamed", "Shop"), self.artifact("renamed")
        self.instruct("scene 3 (renamed)", project, "Shop", compiled)
        row = [i(1), i(2), i(0), F]
        # the row below the division has the three columns the subquery selects
        stated = f'⟨"{cv.VALID_ORDERS}", ⟨[], some 2, [], [some ({i(2)}), some ({i(1)}), some ({i(0)})], .divByZero⟩⟩'
        body = (data("zeroAmount", [row], None, "The amount is 0.", stated, error=".divByZero")
                + "\ntheorem zeroAmount_refutes : runRefutes Shop.Goals.model [] [] zeroAmount :=\n  " + RUN_COMPUTED + "\n")
        write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [item("Shop", RUN_ID, "zeroAmount", kind=RUN_KIND)]))
        code, out, report, jout = self.verify("scene 3 (renamed)", project, compiled)
        c = (((report.get("counterexamples") or [{}])[0].get("content") or {}).get("outcome") or {}).get("cause") or {}
        words = ["orders.customer_id", "orders.amount_cents"]
        check(code == 1 and c.get("confirmedByKernel") is True and [o.get("text") for o in c.get("operands") or []] == words
              and (c.get("place") or {}).get("callText") == f"DIV({', '.join(words)})",
              f"scene 3 (renamed): a column the SQL calls otherwise is named as the column of the input table (exit {code}, {c!r})")

    def scene4(self):
        print("scene 4: candidates whose input does not satisfy the declared premises are refused")
        compiled = self.artifact("no-filter")
        # 4a: the declared schema
        project = self.project("dataform", "scene4a", "Shop")
        self.instruct("scene 4a", project, "Shop", compiled)
        body = (ZERO_ORDER + "\n" + zero_theorem("Shop.Goals.model") + "\n"
                + data("wrongType", [[i(7), i(3), T, F]], [[i(7), i(3), T]], "A BOOL in the INT64 column amount_cents.")
                + "\ntheorem wrongType_refutes : postRefutes Shop.Goals.model [] Shop.amountsPositive [] wrongType := by\n  sorry\n\n"
                + "def notWrittenOut : Counterexample := { zeroOrder with note := \"the data of zeroOrder, not written out\" }\n\n"
                + zero_theorem("Shop.Goals.model", name="notWrittenOut")
                # data whose source text reads as the amount 0 and whose value is -5: a local instance gives the
                # numeral another meaning (review R7, m-3). The theorem is a true refutation for the value.
                + "\nsection\nlocal instance disguisedZero : OfNat Int 0 := ⟨-5⟩\n" + data("disguised", ZERO, [[i(7), i(3), i(0)]], "Reads as the amount 0.") + "end\n\n"
                + f"theorem disguised_refutes : postRefutes Shop.Goals.model [] Shop.amountsPositive [] disguised :=\n  {POST_COMPUTED} (by\n"
                  "    intro h\n    obtain ⟨amount, ha, hlt⟩ := h _ (List.mem_singleton.2 rfl)\n    cases ha\n    exact absurd hlt (by decide))\n")
        write(module_path(project, "Shop.Proofs"), proofs_module("Shop", body, [
            item("Shop", "R-01.amounts-positive", "wrongType", "zeroOrder_refutes"),
            item("Shop", "R-01.amounts-positive", "wrongType"),
            item("Shop", "R-01.amounts-positive", "notWrittenOut"),
            item("Shop", "R-01.amounts-positive", "disguised")]))
        code, out, report, _ = self.verify("scene 4a (schema, literal, disguised numeral)", project, compiled, both=True)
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
                + f"\ntheorem negativeOrder_refutes : postRefutes {model} [] Shop.amountsPositive {assumed} negativeOrder :=\n"
                  "  postRefutes_of plainWorld (fun _ => {}) rfl (by decide) (conforms_nil rfl)\n    (by\n      intro a ha\n      cases List.mem_singleton.1 ha\n"
                  f"      refine ⟨by simp [{CXT}.noZeroAmountOrders], ?_⟩\n"
                  "      refine ⟨[" + order(negative[0]) + "], by decide, ?_⟩\n      intro order ho\n      cases List.mem_singleton.1 ho\n      decide)\n"
                  f"    (by same_run) {AMOUNT_VIOLATED}\n")
        write(module_path(project, CXT + ".Proofs"), proofs_module(CXT, body, [item(CXT, "X-02.positive", "zeroOrder"), item(CXT, "X-02.positive", "negativeOrder")]))
        code, out, report, jout = self.verify("scene 4b (assumption satisfied)", project, compiled)
        self.expect_confirmed("scene 4b (assumption satisfied)", code, out, report, "X-02.positive", "businessRequirement", [[2, 10, -5, False]], [[2, 10, -5]])
        c = (report.get("counterexamples") or [{}])[0]
        check((c.get("premisesThatHold") or {}).get("statedAssumptions") == [f"{CXT}.noZeroAmountOrders"], "scene 4b: the confirmed counterexample names the stated assumption that holds on its input")
        entries = [e.get("counterexample") or {} for e in self.rows(report, "X-02.positive").get("evidence", [])]
        check([e.get("confirmed") for e in entries] == [False, True], f"scene 4b: of the two candidates the one that violates the assumption stays not confirmed ({[e.get('confirmed') for e in entries]})")
        self.refused += 1

SCENES = ["committed", "scene3", "scene4"]
LONGEST = ["scene3", "committed"]


def main():
    if sys.version_info < (3, 10):
        print("this script needs Python 3.10 or later (it uses Path.write_text(newline=...)); found Python " + sys.version.split()[0])
        return 2
    sys.stdout.reconfigure(errors="replace", line_buffering=True)  # every line is printed when it is written: a long run shows where it is
    started = time.perf_counter()
    args = sys.argv[1:]
    jobs, samples, names = sections.number(args, "--jobs", 1), None, list(SCENES)
    while len(args) >= 7 and args[-2] in ("--samples", "--only"):
        if args[-2] == "--only":
            names = [n for n in SCENES if n in args[-1].split(",")]
            if set(names) != set(args[-1].split(",")):
                print(__doc__)
                return 2
        else:
            samples = Path(args[-1])
            samples.mkdir(parents=True, exist_ok=True)
        args = args[:-2]
    if len(args) != 5:
        print(__doc__)
        return 2
    shop = Path(args[4]).resolve()
    formal = REPO / "formal"
    for p in (Path(args[0]), Path(args[1]), Path(args[2]), Path(args[3]) / "flowtract_analyzer.wasm", shop / "artifacts" / "real" / "dataform" / "compile.json"):
        if not p.is_file():
            print(f"not found: {p}")
            return 2
    if jobs > 1 and len(names) > 1:
        common = [*args, *(["--samples", str(samples)] if samples else [])]
        return sections.run_apart(__file__, common, [[n] for n in sorted(names, key=lambda n: LONGEST.index(n) if n in LONGEST else len(LONGEST))], jobs)
    env = lean_environment(formal)
    r = Runner(args[0], args[1], args[2], args[3], shop, env)
    before = fixture_state(shop)
    with tempfile.TemporaryDirectory(prefix="flowtract-check-counterexample-") as tmp:
        s = Scenes(r, Made(Path(tmp) / "projects", shop, formal), samples)
        # every scene prints the time it took and the runs it made (a measurement, no check depends on it)
        for name in names:
            scene_started, runs_before = time.perf_counter(), r.runs
            getattr(s, name)()
            print(f"  [section {name}: {time.perf_counter() - scene_started:.0f} s, {r.runs - runs_before} runs of flowtract-dev]")
        cv.check_no_local_path(r, [shop, Path(tmp), Path(tmp).resolve(), Path.home(), r.dev.parent, r.verifier.parent, r.bundle, Path.cwd(), REPO])
    check(fixture_state(shop) == before, "no file of the fixture (artifacts, projects) was changed or added by the runs")
    print(f"{s.confirmed} confirmed counterexamples, {s.refused} candidates that must not be confirmed")
    return sections.finish(names, cv.CHECKS, r.runs, started, cv.FAILURES)


if __name__ == "__main__":
    sys.exit(main())

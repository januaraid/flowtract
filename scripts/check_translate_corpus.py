#!/usr/bin/env python3
"""Two inspections of `flowtract translate` that take minutes (trust boundary, not a proof).

    python scripts/check_translate_corpus.py <flowtract-dev executable> <flowtract-translate executable>
                                             <flowtract-model executable> <analyzer bundle dir> <testdata/shop dir>
                                             [--only corpus|mutation] [--jobs <n>] [--write-list]

Needs what scripts/check_translate.py needs (Lean toolchain on PATH, the formal package and the fixture
project of Dataform built) and the corpus of research/googlesql-analyzer/corpus.

1. Corpus. Every statement of the corpus (239 cases written for the comparison of analyzers: accepted
   queries, DML, scripts, syntax and semantic errors) is given to `flowtract translate` as the SQL of the one
   table of a Dataform-shaped compile result, with the catalog of the corpus as the declared schemas. The
   translation may end with exit code 0 only for the cases of the list scripts/translate-corpus-cases.txt
   (cases a person looked at: the statement is inside the fragment the formal model covers); every other
   case must be refused with 3 or 4; a failure of the tool (5) is allowed only for the cases the list names
   as such. The list is an expectation written down and compared with what the translator answers; it is not
   a definition of the supported range.
   How a case becomes an input (mechanical, no judgement about the SQL): the node is the table
   `flowtract-fixture.corpus.statement`; its declared dependencies are the tables of the catalog whose full
   name occurs in the text of the statement; every table of the catalog is a declaration of the artifact
   and has a schema declaration in Lean, generated from the catalog by `flowtract-translate
   --import-bq-schema` (the two views of the catalog are declared as tables, as the corpus says they are
   for name resolution; pseudo-columns, the function of the catalog and query parameters are not declared:
   a case that needs one is expected to be refused). **Such an artifact is not the output of
   Dataform.**

2. Mutation of the analyzer's answer. The complete hand-over of a delivered translation of
   mart.valid_orders (`flowtract-dev translate-input`) is given to the translator again with one answer of
   the analyzer module changed at the level of the protocol buffer wire format (a field deleted, doubled,
   moved, renumbered, its value changed; an unknown field added; the bytes cut off or one bit changed; the
   status changed; the answer replaced by a trap). Every such document must end with an exit code other
   than 0 or with the unchanged answer (the answer names the SHA-256 of the analyzer's answers: a changed
   document that is delivered must give the same answer apart from that one value, which must be the SHA-256
   of the changed bytes). A document that is delivered with another translation is listed and fails the
   check, unless scripts/translate-corpus-cases.txt names it (kind of change, number of the answer, place) as
   one a person looked at: a change of one field can turn the answer into the well-formed answer for another
   statement, which the translator cannot tell from the bytes alone. The places hold for the bytes of the
   bundle the list was written for; with another bundle the list is reviewed again.

Standard library only. Nothing is written outside a temporary directory. With --write-list the
outcome of the corpus is printed in the form of the list, to be reviewed by a person before it is taken over.
"""
import concurrent.futures
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as sections  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
CORPUS = REPO / "research" / "googlesql-analyzer" / "corpus"
LIST = Path(__file__).resolve().parent / "translate-corpus-cases.txt"
AXES = ["--dialect", "googlesql", "--engine", "bigquery"]
NODE = ("flowtract-fixture", "corpus", "statement")
FAILURES = []
CHECKS = 0


def check(ok, what):
    global CHECKS
    CHECKS += 1
    if not ok:
        FAILURES.append(what)
        print("  FAILED:", what)
    return ok


def lean_environment(formal):
    env = dict(os.environ)
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=formal, capture_output=True, encoding="utf-8", errors="replace", check=True).stdout.strip()
    if os.name == "nt":
        env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env.get("PATH", "")
    else:
        for name in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
            env[name] = str(Path(prefix) / "lib" / "lean") + (os.pathsep + env[name] if env.get(name) else "")
    return env


def read_list():
    """The reviewed list: lines `corpus <id> <exit>` and `mutation <kind>:<answer>:<place>`."""
    corpus, mutation = {}, set()
    if LIST.is_file():
        for line in LIST.read_text(encoding="utf-8").splitlines():
            words = line.split("#")[0].split()
            if len(words) >= 3 and words[0] == "corpus":
                corpus[words[1]] = int(words[2])
            elif len(words) >= 2 and words[0] == "mutation":
                mutation.add(words[1])
    return corpus, mutation


# ---------------------------------------------------------------- corpus

def bq_field(column):
    """A column of the corpus catalog as a field of BigQuery table metadata."""
    field = {"name": column["name"], "mode": column["mode"]}
    if "fields" in column:
        field["type"] = "RECORD"
        field["fields"] = [bq_field(f) for f in column["fields"]]
    elif "element_type" in column:
        field["type"] = column["element_type"]
    else:
        field["type"] = column["type"]
    return field


def corpus_project(tmp, translator, formal, catalog, env):
    """A Lean project that declares the catalog of the corpus; returns its directory or None."""
    metadata = [{"tableReference": {"projectId": catalog["project"], "datasetId": t["dataset"], "tableId": t["name"]},
                 "type": "TABLE", "schema": {"fields": [bq_field(c) for c in t["columns"]]}} for t in catalog["tables"]]
    made = subprocess.run([str(translator), "--import-bq-schema", "Corpus.inputs"], input=json.dumps(metadata).encode("utf-8"), capture_output=True, env=env)
    if made.returncode != 0:
        print("the catalog of the corpus was not converted:", made.stderr.decode("utf-8", "replace"))
        return None
    lean = tmp / "lean"
    lean.mkdir()
    (lean / "Corpus.lean").write_bytes(made.stdout)
    (lean / "lakefile.toml").write_text('name = "translate-corpus"\ndefaultTargets = ["Corpus"]\n\n[[lean_lib]]\nname = "Corpus"\n\n[[require]]\nname = "flowtract-formal"\npath = '
                                        + json.dumps(formal.resolve().as_posix()) + "\n", encoding="utf-8", newline="\n")
    shutil.copyfile(formal / "lean-toolchain", lean / "lean-toolchain")
    built = subprocess.run(["lake", "build"], cwd=lean, capture_output=True, encoding="utf-8", errors="replace", env=env)
    if built.returncode != 0:
        print("lake build of the corpus catalog failed:", built.stdout[-2000:], built.stderr[-2000:])
        return None
    # translate builds the project in a build area of its own (since E4.5), so the project is the Lean
    # project itself, with its lakefile.toml and lake-manifest.json
    (lean / "flowtract.toml").write_text('[catalog]\nroots = ["Corpus"]\nlib = ".lake/build/lib/lean"\nsrc = "."\nschemas = "Corpus.inputs"\n', encoding="utf-8", newline="\n")
    return lean


def corpus_artifact(real, catalog, sql):
    target = lambda d, n: {"schema": d, "name": n, "database": catalog["project"]}
    node = target(NODE[1], NODE[2])
    names = [(t["dataset"], t["name"]) for t in catalog["tables"]]
    read = [target(d, n) for d, n in names if f"{catalog['project']}.{d}.{n}" in sql]
    graph = {k: real[k] for k in ("projectConfig", "graphErrors", "dataformCoreVersion", "jitData") if k in real}
    graph["tables"] = [{"type": "table", "target": node, "query": sql, "disabled": False, "fileName": "definitions/corpus/statement.sqlx",
                        "dependencyTargets": read, "hermeticity": "NON_HERMETIC", "canonicalTarget": node, "enumType": "TABLE"}]
    graph["operations"], graph["assertions"] = [], []
    graph["declarations"] = [{"target": target(d, n), "fileName": f"definitions/sources/{d}_{n}.sqlx", "canonicalTarget": target(d, n)} for d, n in names]
    graph["targets"] = [node] + [target(d, n) for d, n in names]
    return graph


def check_corpus(dev, tools, tmp, project, env, jobs, expected, write_list):
    print("1. corpus")
    catalog = json.loads((CORPUS / "schema.json").read_text(encoding="utf-8"))
    cases = json.loads((CORPUS / "cases.json").read_text(encoding="utf-8"))
    real = json.loads((REPO / "testdata" / "shop" / "artifacts" / "real" / "dataform" / "compile.json").read_text(encoding="utf-8"))
    (tmp / "artifacts").mkdir()

    def arguments(case):
        return [*tools, "--framework", "dataform", *AXES, "--project", str(project), "--compiled", str(tmp / "artifacts" / f"{case['id']}.json"), "--target", ".".join(NODE)]

    def run(case):
        sql = (CORPUS / case["file"]).read_text(encoding="utf-8")
        artifact = tmp / "artifacts" / f"{case['id']}.json"
        artifact.write_text(json.dumps(corpus_artifact(real, catalog, sql), indent=1), encoding="utf-8", newline="\n")
        p = subprocess.run([str(dev), "translate", *arguments(case)], capture_output=True, env=env)
        return case, p.returncode, p.stdout, p.stderr.decode("utf-8", "replace").strip()

    def analysed(case):
        """How many statements the analyzer was asked to analyse in the run of the case (`ft_analyze`), seen
        in the hand-over of its last round; None if that is not available."""
        p = subprocess.run([str(dev), "translate-input", *arguments(case)], capture_output=True, env=env)
        try:
            return sum(1 for r in json.loads(p.stdout.decode("utf-8"))["responses"] if str(r.get("id", "")).removeprefix("meaning:").startswith("analyze:"))
        except (ValueError, KeyError, TypeError):
            return None

    started = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(run, cases))
    seconds = time.perf_counter() - started
    counts, reasons, proposal = {}, {}, []
    for case, code, out, err in results:
        counts[code] = counts.get(code, 0) + 1
        label = f"case {case['id']} ({Path(case['file']).stem})"
        listed = expected.get(case["id"])
        if code == 0:
            doc = None
            try:
                doc = json.loads(out.decode("utf-8"))
            except ValueError:
                pass
            check(doc is not None and doc.get("verification") == "none" and doc.get("exit") == 0, f"{label}: a delivered answer states verification: none")
            check(listed == 0, f"{label}: delivered (0), and the list does not name it as a case inside the fragment")
            proposal.append(f"corpus {case['id']} 0   # {Path(case['file']).stem}: {case['tests']}")
        elif code == 5:
            check(listed == 5, f"{label}: failure of the tool (5), and the list does not name it as a resource case: {err[:200]}")
            check(out == b"", f"{label}: no translation on the standard output")
            proposal.append(f"corpus {case['id']} 5   # {Path(case['file']).stem}: {err[:120]}")
        else:
            check(code in (3, 4), f"{label}: refused with 3 or 4 (got {code}): {err[:200]}")
            check(out == b"" and len(err) > 0, f"{label}: no translation on the standard output, and a reason on the standard error")
            if listed is not None:
                check(False, f"{label}: the list names it with {listed}, and it was refused with {code}")
            # the kind of the reason, for the summary only: the text up to the node name
            key = (code, case["expected"])
            reasons[key] = reasons.get(key, 0) + 1
    print(f"  {len(results)} cases in {seconds:.0f} s ({jobs} at a time); exit codes: " + ", ".join(f"{k}: {v}" for k, v in sorted(counts.items())))
    print("  refused, by exit code and by the expectation the corpus wrote for an analyzer: "
          + ", ".join(f"{code} / {exp}: {n}" for (code, exp), n in sorted(reasons.items())))
    # What the refusals with 3 exercise. A case refused before any statement was analysed says nothing about
    # the rules for SQL: only the table names of the statement were asked for, and the refusal is about the
    # node as this inspection built it (its declared dependencies are the catalog tables whose full name
    # occurs in the text, which need not be what a project would declare).
    threes = [case for case, code, _, _ in results if code == 3]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        counts_analysed = list(pool.map(analysed, threes))
    before = [c for c, n in zip(threes, counts_analysed) if n == 0]
    after = [c for c, n in zip(threes, counts_analysed) if n]
    unknown = [c for c, n in zip(threes, counts_analysed) if n is None]
    print(f"  of the {len(threes)} cases refused with 3: {len(before)} before any statement was analysed (no ft_analyze request was made; "
          f"the refusal concerns the node as this inspection built it, with dependencies derived from the text, and does not exercise the rules for SQL), "
          f"{len(after)} after a statement was analysed, {len(unknown)} not determined")
    print("    before analysis: " + ", ".join(f"{c['id']} {Path(c['file']).stem}" for c in before))
    if after:
        print("    after analysis: " + ", ".join(f"{c['id']} {Path(c['file']).stem}" for c in after))
    print("  the refusals with 4 were not split in this way")
    print("  delivered (0): " + ", ".join(f"{c['id']} {Path(c['file']).stem}" for c, code, _, _ in results if code == 0))
    check(len(results) == len(cases) and len(results) > 200, "every case of the corpus was run")
    if write_list:
        print("  lines for the list, to be reviewed by a person before they are taken over:")
        for line in proposal:
            print("    " + line)


# ---------------------------------------------------------------- mutation

def varint(buf, at):
    value, shift = 0, 0
    while True:
        if at >= len(buf) or shift > 63:
            return None
        b = buf[at]
        value |= (b & 0x7F) << shift
        at += 1
        if not b & 0x80:
            return value, at
        shift += 7


def enc(value):
    out = bytearray()
    while True:
        b = value & 0x7F
        value >>= 7
        out.append(b | (0x80 if value else 0))
        if not value:
            return bytes(out)


def parse(buf):
    """A message as a list of fields [number, wire type, value]; value is an int (0), bytes (1, 5), or for
    wire type 2 bytes or, where the bytes are themselves a message, a list of fields. None if not a message."""
    fields, at = [], 0
    while at < len(buf):
        tag = varint(buf, at)
        if tag is None:
            return None
        key, at = tag
        number, wire = key >> 3, key & 7
        if number == 0:
            return None
        if wire == 0:
            v = varint(buf, at)
            if v is None:
                return None
            value, at = v
        elif wire in (1, 5):
            n = 8 if wire == 1 else 4
            if at + n > len(buf):
                return None
            value, at = buf[at:at + n], at + n
        elif wire == 2:
            v = varint(buf, at)
            if v is None or v[1] + v[0] > len(buf):
                return None
            raw, at = buf[v[1]:v[1] + v[0]], v[1] + v[0]
            inner = parse(raw) if raw else None
            value = inner if inner else raw
        else:
            return None
        fields.append([number, wire, value])
    return fields


def serialize(fields):
    out = bytearray()
    for number, wire, value in fields:
        out += enc(number << 3 | wire)
        if wire == 0:
            out += enc(value)
        elif wire == 2:
            raw = serialize(value) if isinstance(value, list) else value
            out += enc(len(raw)) + raw
        else:
            out += value
    return bytes(out)


def messages(fields, path=()):
    """Every message of the tree with its path."""
    yield path, fields
    for i, (_, wire, value) in enumerate(fields):
        if wire == 2 and isinstance(value, list):
            yield from messages(value, path + (i,))


def copy(fields):
    return [[n, w, copy(v) if isinstance(v, list) else v] for n, w, v in fields]


def at_path(fields, path):
    for i in path:
        fields = fields[i][2]
    return fields


def mutants(payload):
    """(kind, place, bytes) for one answer of the analyzer. The place is the path of field numbers from the
    answer down to the changed field (with the position among the fields of its message), or a byte offset."""
    tree = parse(payload)
    if tree is None or serialize(tree) != payload:
        return
    def numbers(path):
        out, fields = [], tree
        for i in path:
            out.append(f"{fields[i][0]}@{i}")
            fields = fields[i][2]
        return ".".join(out)

    for path, message in list(messages(tree)):
        here = numbers(path)
        def changed(edit):
            t = copy(tree)
            edit(at_path(t, path))
            return serialize(t)
        yield "unknown-field-added", here, changed(lambda m: m.append([19999, 0, 1]))
        for i, (number, wire, value) in enumerate(message):
            yield "field-deleted", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m.pop(i))
            yield "field-doubled", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m.insert(i, copy([m[i]])[0]))
            yield "field-renumbered", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m[i].__setitem__(0, 19998))
            yield "field-number-next", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m[i].__setitem__(0, number + 1))
            if i + 1 < len(message) and message[i + 1][0] != number:
                yield "fields-of-different-numbers-swapped", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m.insert(i, m.pop(i + 1)))
            if i + 1 < len(message) and message[i + 1][0] == number:
                yield "repeated-elements-swapped", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m.insert(i, m.pop(i + 1)))
            if wire == 0:
                for kind, other in (("varint-low-bit", value ^ 1), ("varint-plus-one", value + 1), ("varint-zero", 0), ("varint-large", 1 << 62)):
                    if other != value:
                        yield kind, f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m[i].__setitem__(2, other))
            elif wire == 2 and not isinstance(value, list):
                yield "bytes-emptied", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m[i].__setitem__(2, b""))
                if value:
                    yield "bytes-first-bit", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m[i].__setitem__(2, bytes([value[0] ^ 1]) + value[1:]))
                    yield "bytes-lengthened", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m[i].__setitem__(2, value + b"x"))
            elif wire == 2:
                yield "message-emptied", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m[i].__setitem__(2, b""))
            else:
                yield "fixed-bit", f"{here}.{number}@{i}".lstrip("."), changed(lambda m: m[i].__setitem__(2, bytes([value[0] ^ 1]) + value[1:]))
    step = max(1, len(payload) // 400)
    for cut in range(0, len(payload), step):
        yield "cut-off", f"byte {cut}", payload[:cut]
    for i in range(0, len(payload), step):
        yield "one-bit", f"byte {i}", payload[:i] + bytes([payload[i] ^ (1 << (i % 8))]) + payload[i + 1:]
    yield "doubled-whole", "", payload + payload
    yield "byte-appended", "", payload + b"\x00"


def check_mutation(dev, translator, tools, shop, env, jobs, reviewed):
    print("2. mutation of the analyzer's answer")
    args = [str(dev), "translate-input", *tools, "--framework", "dataform", *AXES, "--project", str(shop / "dataform" / "flowtract"),
            "--compiled", str(shop / "artifacts" / "real" / "dataform" / "compile.json"), "--target", "flowtract-fixture.mart.valid_orders"]
    p = subprocess.run(args, capture_output=True, env=env)
    if not check(p.returncode == 0, f"the hand-over of a delivered translation is printed (got {p.returncode}: {p.stderr.decode('utf-8', 'replace')[:300]})"):
        return
    document = json.loads(p.stdout.decode("utf-8"))

    def step(doc):
        q = subprocess.run([str(translator)], input=json.dumps(doc).encode("utf-8"), capture_output=True, env=env)
        if q.returncode != 0:
            return "translator-failed", None
        try:
            s = json.loads(q.stdout.decode("utf-8"))
        except ValueError:
            return "not-a-step", None
        if s.get("kind") != "final":
            return "asks-again", None
        return s.get("exit"), s.get("stdout")

    base_exit, base_out = step(document)
    if not check(base_exit == 0 and base_out, f"the unchanged document is delivered (got {base_exit})"):
        return
    work = []
    for n, response in enumerate(document["responses"]):
        payload = bytes.fromhex(response.get("payload", ""))
        seen = {payload}
        for kind, place, changed in mutants(payload):
            if changed not in seen:
                seen.add(changed)
                work.append((n, kind, place, {"payload": changed.hex()}))
        work.append((n, "status-other", "", {"status": 1 if response.get("status") == 0 else 0}))
        work.append((n, "status-unknown", "", {"status": 7}))
        work.append((n, "trap-instead", "", None))
        work.append((n, "answer-missing", "", "drop"))
        work.append((n, "answer-twice", "", "twice"))
        work.append((n, "other-id", "", {"id": hashlib.sha256(response["id"].encode()).hexdigest()}))
        print(f"  answer {n}: {len(payload)} bytes, {len(seen) - 1} different byte strings")

    def run(item):
        n, kind, _, edit = item
        doc = dict(document)
        responses = [dict(r) for r in document["responses"]]
        if edit is None:
            responses[n] = {"id": responses[n]["id"], "trap": "wasm trap: mutated"}
        elif edit == "drop":
            responses.pop(n)
        elif edit == "twice":
            responses.insert(n, dict(responses[n]))
        else:
            responses[n].update(edit)
        doc["responses"] = responses
        return n, kind, step(doc)

    started = time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(run, work))
    seconds = time.perf_counter() - started
    def apart_from_the_digest(text):
        """The answer without the SHA-256 of the analyzer's answers, which names the changed bytes."""
        try:
            doc = json.loads(text)
            digests = [r.pop("responseSha256", None) for r in doc["identity"]["requests"]]
            return doc, digests
        except (ValueError, KeyError, TypeError, AttributeError):
            return None, None

    def answers(responses):
        """The bytes the digests are taken of: a statement's answer stands together with the syntax tree of the same text (`Analyzer.pack`)."""
        payloads = {r["id"]: bytes.fromhex(r["payload"]) for r in responses}
        return [len(p).to_bytes(8, "little") + p + payloads["syntax:" + i.removeprefix("meaning:")] if i.startswith("meaning:") else p
                for i, p in payloads.items() if not i.startswith("syntax:")]

    base_doc, base_digests = apart_from_the_digest(base_out)
    check(base_doc is not None and base_digests == [hashlib.sha256(p).hexdigest() for p in answers(document["responses"])],
          "the unchanged answer names the SHA-256 of every answer of the analyzer")
    outcome, by_kind, accepted = {}, {}, {}
    for (n, kind, (code, out)), (_, _, place, edit) in zip(results, work):
        doc, digests = apart_from_the_digest(out) if code == 0 else (None, None)
        if code == 0 and out == base_out:
            o = "delivered with the same bytes"
        elif code == 0 and doc == base_doc and isinstance(edit, dict) and "payload" in edit \
                and digests[n] == hashlib.sha256(bytes.fromhex(edit["payload"])).hexdigest() \
                and [d for i, d in enumerate(digests) if i != n] == [d for i, d in enumerate(base_digests) if i != n]:
            o = "delivered: the same answer, apart from the SHA-256 of the changed bytes, which it names"
        elif code == 0:
            o = "DELIVERED WITH ANOTHER TRANSLATION"
            accepted[f"{kind}:{n}:{place.replace(' ', '')}"] = (doc, edit)
        elif code == "asks-again":
            o = "not delivered: the translator asks the analyzer again"
        else:
            o = f"exit {code}"
        outcome[o] = outcome.get(o, 0) + 1
        by_kind.setdefault(kind, {})
        by_kind[kind][o] = by_kind[kind].get(o, 0) + 1
    print(f"  {len(results)} changed documents in {seconds:.0f} s ({jobs} at a time)")
    for o, count in sorted(outcome.items()):
        print(f"    {count:>6}  {o}")
    print("  by kind of change:")
    for kind, os_ in sorted(by_kind.items()):
        print(f"    {kind:<40} " + "; ".join(f"{o}: {c}" for o, c in sorted(os_.items())))
    check(len(results) > 500, "more than 500 changed documents were run")
    base_nodes = {x["name"]: x for x in base_doc["nodes"]}
    for name, (doc, edit) in sorted(accepted.items()):
        check(name in reviewed, f"the changed document {name} is delivered with another translation than the unchanged answer")
        differs = [k for k in base_doc if doc.get(k) != base_doc.get(k)]
        print(f"    {name}: members of the answer that differ: {differs}")
        for x in doc.get("nodes", []):
            b = base_nodes.get(x.get("name"), {})
            for k in x:
                if x[k] != b.get(k) and k != "definitionDigest":
                    print(f"      {k}: {json.dumps(b.get(k), ensure_ascii=False)[:1500]}\n      -> {json.dumps(x[k], ensure_ascii=False)[:1500]}")
    for name in sorted(reviewed - set(accepted)):
        check(False, f"the list names the changed document {name} as reviewed, and it is not delivered with another translation")


def main():
    if sys.version_info < (3, 10):
        print("this script needs Python 3.10 or later (it uses Path.write_text(newline=...)); found Python " + sys.version.split()[0])
        return 2
    sys.stdout.reconfigure(errors="replace")
    args = sys.argv[1:]
    only, jobs, write_list = None, 4, False
    while len(args) > 5:
        if args[5] == "--only" and len(args) > 6 and args[6] in ("corpus", "mutation"):
            only = args[6]
            del args[5:7]
        elif args[5] == "--jobs" and len(args) > 6 and args[6].isdigit() and int(args[6]) > 0:
            jobs = int(args[6])
            del args[5:7]
        elif args[5] == "--write-list":
            write_list = True
            del args[5]
        else:
            break
    if len(args) != 5:
        print(__doc__)
        return 2
    dev, translator, generator, bundle, shop = (Path(a).resolve() for a in args)
    formal = REPO / "formal"
    for p in (dev, translator, generator, bundle / "flowtract_analyzer.wasm", CORPUS / "cases.json"):
        if not p.is_file():
            print(f"not found: {p}")
            return 2
    env = lean_environment(formal)
    tools = ["--translator", str(translator), "--generator", str(generator), "--analyzer-bundle", str(bundle)]
    expected, reviewed = read_list()
    started = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="flowtract-check-corpus-") as tmp:
        tmp = Path(tmp)
        if only != "mutation":
            project = corpus_project(tmp, translator, formal, json.loads((CORPUS / "schema.json").read_text(encoding="utf-8")), env)
            if project is None:
                return 1
            check_corpus(dev, tools, tmp, project, env, jobs, expected, write_list)
        if only != "corpus":
            check_mutation(dev, translator, tools, shop, env, jobs, reviewed)
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(sections.recorded(lambda: main(), lambda: CHECKS, lambda: FAILURES))

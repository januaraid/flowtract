#!/usr/bin/env python3
"""Reproduce the build-only statements of every case WITHOUT credentials and without Google
(E1.5 research aid). For each case of cases.json:

  1. `dataform compile --json [--vars=...]` in the probe project (fictional project id);
  2. the warehouse state is DECLARED: the `warehouseState` recorded in
     <evidence>/<case>/build-only.json (the sanitised output of the real, credentialed
     `dataform run --build-only --json` of that case);
  3. G: graph_builder.js (the CLI's internal graph builder, called directly);
     T: the unmodified `dataform run --build-only --json` against bq_stub_df.py
        (BIGQUERY_EMULATOR_HOST, placeholder credentials file, METADATA_SERVER_DETECTION=none);
  4. both are compared, task by task, with the statements of the real build-only (B).

Writes <evidence>/<case>/graph-builder.json, stub-build-only.json, stub-requests.jsonl and
<evidence>/offline-comparison.md. `=` identical, `~id` identical after masking the random
identifiers generated per invocation, `DIFF` otherwise.

usage: python offline_cases.py --bundle <@dataform/cli/bundle.js> --probe <probe dir>
                               --evidence <evidence dir> --work <empty scratch dir> [--port 19060]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import time

RAND = re.compile(r"(_df_temp_|staging_table_temp_)[0-9a-f]{16}")
HERE = os.path.dirname(os.path.abspath(__file__))


def mask(s):
    return RAND.sub(lambda m: m.group(1) + "<id>", s or "")


def cls(a, b):
    return "=" if a == b else ("~id" if mask(a) == mask(b) else "DIFF")


def statements(graph):
    return {a["target"]["name"]: "\n;;task;;\n".join(t.get("statement") or "" for t in a.get("tasks", []))
            for a in graph.get("actions", [])}


def main():
    p = argparse.ArgumentParser()
    for n in ("bundle", "probe", "evidence", "work"):
        p.add_argument("--" + n, required=True)
    p.add_argument("--port", type=int, default=19060)
    a = p.parse_args()
    for n in ("bundle", "probe", "evidence", "work"):
        setattr(a, n, os.path.abspath(getattr(a, n)))
    os.makedirs(a.work, exist_ok=True)
    cases = json.load(open(os.path.join(a.evidence, "cases.json"), encoding="utf-8"))
    env = {k: v for k, v in os.environ.items()
           if k not in ("GOOGLE_APPLICATION_CREDENTIALS", "GOOGLE_CLOUD_PROJECT", "CLOUDSDK_ACTIVE_CONFIG_NAME")}
    env.update({"CLOUDSDK_CONFIG": os.path.join(a.work, "empty-gcloud-config"),
                "METADATA_SERVER_DETECTION": "none",
                "BIGQUERY_EMULATOR_HOST": "http://127.0.0.1:%d" % a.port})
    cred = os.path.join(a.work, "placeholder-credentials.json")
    with open(cred, "w", encoding="utf-8") as f:
        json.dump({"projectId": "flowtract-fixture", "location": "US"}, f)
    lines = ["# Offline reproduction of the build-only statements", "",
             "B = real `dataform run --build-only --json` (credentials, real warehouse state);",
             "G = graph_builder.js with the declared state; T = unmodified CLI against bq_stub_df.py.", "",
             "| case | actions compared | G vs B | T vs B | T: requests to the stub | only in B / only offline |",
             "| --- | --- | --- | --- | --- | --- |"]
    compiled = {}
    for case in cases:
        name, flags, vars_ = case["name"], case["flags"], case["vars"]
        real = json.load(open(os.path.join(a.evidence, name, "build-only.json"), encoding="utf-8"))
        state = {"datasets": ["probe_dataform", "probe_source"],
                 "tables": real.get("warehouseState", {}).get("tables", [])}
        state_file = os.path.join(a.work, name + ".state.json")
        json.dump(state, open(state_file, "w", encoding="utf-8"))
        var_args = ["--vars=" + vars_] if vars_ else []
        if vars_ not in compiled:
            out = subprocess.run(["node", a.bundle, "compile", "--json"] + var_args, cwd=a.probe,
                                 capture_output=True, text=True, encoding="utf-8", env=env)
            if out.returncode != 0:
                sys.exit("compile failed: " + out.stderr[:500])
            compiled[vars_] = os.path.join(a.work, "compile-%d.json" % len(compiled))
            open(compiled[vars_], "w", encoding="utf-8", newline="\n").write(out.stdout)
        g = subprocess.run(["node", os.path.join(HERE, "graph_builder.js"), "--bundle", a.bundle,
                            "--compiled", compiled[vars_], "--state", state_file] + flags,
                           capture_output=True, text=True, encoding="utf-8", env=env)
        if g.returncode != 0:
            sys.exit("graph_builder failed: " + g.stderr[:500])
        log = os.path.join(a.evidence, name, "stub-requests.jsonl")
        stub = subprocess.Popen([sys.executable, os.path.join(HERE, "bq_stub_df.py"), "--port", str(a.port),
                                 "--state", state_file, "--log", log], stdout=subprocess.DEVNULL)
        try:
            time.sleep(1.0)
            t = subprocess.run(["node", a.bundle, "run", "--build-only", "--json", "--credentials", cred]
                               + flags + var_args, cwd=a.probe, capture_output=True, text=True,
                               encoding="utf-8", env=env)
        finally:
            stub.terminate()
            stub.wait()
        if t.returncode != 0:
            sys.exit("stub build-only failed: " + t.stderr[:500])
        G, T, B = json.loads(g.stdout), json.loads(t.stdout[t.stdout.find("{"):]), real
        for fn, o in (("graph-builder.json", G), ("stub-build-only.json", T)):
            with open(os.path.join(a.evidence, name, fn), "w", encoding="utf-8", newline="\n") as f:
                json.dump(o, f, indent=1)
                f.write("\n")
        sb, sg, st = statements(B), statements(G), statements(T)
        common = sorted(set(sb) & set(sg) & set(st))
        worst = {"=": 0, "~id": 1, "DIFF": 2}
        cg = max((cls(sg[n], sb[n]) for n in common), key=worst.get, default="n/a")
        ct = max((cls(st[n], sb[n]) for n in common), key=worst.get, default="n/a")
        diff = [n for n in common if cls(sg[n], sb[n]) == "DIFF" or cls(st[n], sb[n]) == "DIFF"]
        nreq = sum(1 for _ in open(log, encoding="utf-8"))
        only = "%s / %s" % (",".join(sorted(set(sb) - set(sg))) or "-", ",".join(sorted(set(sg) - set(sb))) or "-")
        lines.append("| %s | %d%s | %s | %s | %d | %s |" % (
            name, len(common), (" (DIFF: %s)" % ",".join(diff)) if diff else "", cg, ct, nreq, only))
    with open(os.path.join(a.evidence, "offline-comparison.md"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())

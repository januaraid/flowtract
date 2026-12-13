#!/usr/bin/env python3
"""Sanitise the raw outputs of the probe runs and compare the statements (E1.5 research aid).

For every case of cases.json it reads, from --raw:
  <case>.build.out   stdout of `dataform run --build-only --json ...`
  <case>.dry.out     stdout of `dataform run --dry-run --json ...`
  <case>.run.out     stdout of `dataform run --json ... --job-labels x15case=<case>`
  <case>.{build,dry,run}.trace   request logs written by trace_http.js
and from --jobs the rows of INFORMATION_SCHEMA.JOBS_BY_USER (JSON array, see README).

It writes to --out/<case>/ sanitised copies (the real project id, taken from the environment
variable FLOWTRACT_BQ_PROJECT, becomes `flowtract-fixture`; job ids, service-account addresses
and local paths are replaced) and to --out/comparison.md one line per task:

  B  statement printed by build-only          D  compiledSql printed by the dry run
  R  compiledSql printed by the real run      S  query text in the jobs.insert request of the run
  H  query text of that job in the BigQuery job history

Equality classes: `=` identical text; `~id` identical after masking the random identifiers
Dataform generates per invocation (`_df_temp_<16 hex>_empty`, `staging_table_temp_<16 hex>`);
`DIFF` anything else. Nothing here is a proof: it is a finite set of observed runs.
"""
import argparse
import json
import os
import re
import sys

RAND = re.compile(r"(_df_temp_|staging_table_temp_)[0-9a-f]{16}")


def mask(s):
    return RAND.sub(lambda m: m.group(1) + "<id>", s or "")


class Sanitiser:
    def __init__(self, project):
        self.project = project
        self.jobs = {}

    def job(self, m):
        j = m.group(0)
        if j not in self.jobs:
            self.jobs[j] = "<job-%d>" % (len(self.jobs) + 1)
        return self.jobs[j]

    def text(self, s):
        if self.project:
            s = s.replace(self.project, "flowtract-fixture")
        s = re.sub(r"[\w.\-]+@[\w.\-]+\.iam\.gserviceaccount\.com", "<service-account>", s)
        s = re.sub(r"script_job_[0-9a-f]+_\d+|dataform-[0-9a-f]{8}-[0-9a-f\-]{27}|\bjob_[\w\-]{20,}|bqjob_\w+", self.job, s)
        s = re.sub(r"[A-Za-z]:\\\\?[^\s\"')]+", "<path>", s)
        s = re.sub(r"_[0-9a-f]{40}", "<hidden-dataset>", s)
        s = re.sub(r"_script[0-9a-f]{40}", "<script-dataset>", s)
        s = re.sub(r"anon[0-9a-f_]{30,}", "<anonymous-table>", s)
        return s

    def obj(self, o):
        return json.loads(self.text(json.dumps(o)))


def load_json(path):
    if not os.path.exists(path):
        return None
    t = open(path, encoding="utf-8-sig", errors="replace").read()
    i = t.find("{")
    return json.loads(t[i:]) if i >= 0 else None


def load_trace(path):
    if not os.path.exists(path):
        return []
    out = []
    for line in open(path, encoding="utf-8"):
        r = json.loads(line)
        host = str(r.get("host", ""))
        if "bigquery" not in host and "127.0.0.1" not in host:
            continue  # token endpoints: not part of the evidence
        out.append({"method": r["method"], "path": (r.get("path") or "").split("?")[0],
                    "status": r.get("status"), "body": r.get("body")})
    return out


def cls(a, b):
    if a is None or b is None:
        return "n/a"
    if a == b:
        return "="
    if mask(a) == mask(b):
        return "~id"
    return "DIFF"


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--raw", required=True)
    p.add_argument("--out", required=True)
    p.add_argument("--jobs", required=True)
    p.add_argument("--cases", required=True)
    a = p.parse_args()
    project = os.environ.get("FLOWTRACT_BQ_PROJECT", "")
    cases = json.load(open(a.cases, encoding="utf-8"))
    t = open(a.jobs, encoding="utf-8-sig").read()
    history = json.loads(t[t.find("["):])
    by_id = {j["job_id"]: j for j in history}
    children = {}
    for j in history:
        if j.get("parent_job_id"):
            children.setdefault(j["parent_job_id"], []).append(j)
    lines = ["# Statements per case: build-only (B), dry run (D), run (R), sent (S), job history (H)", "",
             "| case | action | task | B vs R | D vs R | R vs S | S vs H | status of the run | jobs: parent type -> child types |",
             "| --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
    status = {1: "RUNNING", 2: "SUCCESSFUL", 3: "FAILED", 4: "SKIPPED", 5: "DISABLED", 6: "CANCELLED"}
    for case in cases:
        name = case["name"]
        san = Sanitiser(project)
        build = load_json(os.path.join(a.raw, name + ".build.out"))
        dry = load_json(os.path.join(a.raw, name + ".dry.out"))
        run = load_json(os.path.join(a.raw, name + ".run.out"))
        traces = {k: load_trace(os.path.join(a.raw, "%s.%s.trace" % (name, k))) for k in ("build", "dry", "run")}
        sent = {}
        for r in traces["run"]:
            if r["method"] == "POST" and r["path"].endswith("/jobs") and r["body"]:
                sent[r["body"].get("jobReference", {}).get("jobId")] = r["body"]["configuration"]["query"]["query"]
        key = lambda act: act["target"]["name"]
        b_by = {key(x): x for x in (build or {}).get("actions", [])}
        d_by = {key(x): x for x in (dry or {}).get("actions", [])}
        case_jobs = []
        for act in (run or {}).get("actions", []):
            n = key(act)
            b_tasks = b_by.get(n, {}).get("tasks", [])
            d_tasks = d_by.get(n, {}).get("tasks", [])
            if not act.get("tasks"):
                lines.append("| %s | %s | - | | | | | %s | |" % (name, n, status.get(act.get("status"))))
            for i, task in enumerate(act.get("tasks", [])):
                r_sql = task.get("compiledSql")
                b_sql = b_tasks[i].get("statement") if i < len(b_tasks) else None
                d_sql = d_tasks[i].get("compiledSql") if i < len(d_tasks) else None
                job_id = task.get("metadata", {}).get("bigquery", {}).get("jobId")
                s_sql = sent.get(job_id)
                h = by_id.get(job_id)
                kinds = ""
                if h:
                    kids = sorted(children.get(job_id, []), key=lambda c: (c["created"], c["job_id"]))
                    kinds = "%s -> %s" % (h["statement_type"], ", ".join(c["statement_type"] or "?" for c in kids) or "(no child job)")
                    case_jobs.append({"action": n, "task": i, "parent": h, "children": kids})
                lines.append("| %s | %s | %d | %s | %s | %s | %s | %s | %s |" % (
                    name, n, i, cls(b_sql, r_sql), cls(d_sql, r_sql), cls(r_sql, s_sql),
                    cls(s_sql, h["query"] if h else None), status.get(task.get("status")), kinds))
        # jobs of the case that are not tasks of an action (queries made by just-in-time code)
        task_ids = {x["parent"]["job_id"] for x in case_jobs}
        label = '{"key":"x15case","value":"%s"}' % name
        extra = [j for j in history if not j.get("parent_job_id") and j["job_id"] not in task_ids
                 and label in (j.get("labels") or "")]
        out = os.path.join(a.out, name)
        os.makedirs(out, exist_ok=True)

        def dump(fn, o):
            if o is None:
                return
            with open(os.path.join(out, fn), "w", encoding="utf-8", newline="\n") as f:
                json.dump(san.obj(o), f, indent=1)
                f.write("\n")
        dump("build-only.json", build)
        dump("dry-run.json", dry)
        dump("run.json", run)
        dump("jobs-history.json", {"tasks": case_jobs, "other_jobs_with_the_label_of_the_case": extra})
        for k, fn in (("build", "requests-build-only.jsonl"), ("dry", "requests-dry-run.jsonl"), ("run", "requests-run.jsonl")):
            if traces[k]:
                with open(os.path.join(out, fn), "w", encoding="utf-8", newline="\n") as f:
                    for r in traces[k]:
                        f.write(san.text(json.dumps(r)) + "\n")
    with open(os.path.join(a.out, "comparison.md"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines) + "\n")
    print("wrote", os.path.join(a.out, "comparison.md"), len(lines) - 4, "task rows")
    return 0


if __name__ == "__main__":
    sys.exit(main())

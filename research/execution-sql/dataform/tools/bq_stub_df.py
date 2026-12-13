#!/usr/bin/env python3
"""Local stand-in for the BigQuery REST API, for the Dataform CLI (E1.5 research aid).

Not part of the Flowtract product; standard library only. It holds no data and runs no SQL.

The Dataform CLI uses the Node client @google-cloud/bigquery, which sends every request to the
address in the environment variable BIGQUERY_EMULATOR_HOST when it is set (and then does not
authenticate). With

    BIGQUERY_EMULATOR_HOST=http://127.0.0.1:<port>

and a credentials file that contains only a placeholder project id, the unmodified CLI can be
run against a DECLARED warehouse state:

  dataform run --build-only --json   asks tables.get for every table action -> answered from
                                     the state file; prints the statements for that state
  dataform run --json                (only with --jobs accept) additionally lists the datasets,
                                     submits its query jobs and patches table metadata. The stub
                                     records every request body and answers "done, no rows".
                                     Nothing is executed: this shows WHAT WOULD BE SENT, in which
                                     order - not what BigQuery would do with it.

state file: {"datasets": ["d1", ...],
             "tables": [{"target": {"database": p, "schema": d, "name": t},
                         "type": "TABLE" | "VIEW", "fields": [{"name": "k", "primitive": "INTEGER"}]}]}
(the `warehouseState` object of `dataform run --build-only --json` has the same `tables` shape).

Usage: python bq_stub_df.py --port 19060 --state state.json --log requests.jsonl [--jobs refuse|accept]
The log has one JSON object per request: method, path, status, body (request headers are not logged).
"""
import argparse
import json
import re
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

P = r"^(?:/bigquery/v2)?/projects/([^/]+)"
TABLE = re.compile(P + r"/datasets/([^/]+)/tables/([^/?]+)$")
DATASETS = re.compile(P + r"/datasets$")
JOBS = re.compile(P + r"/jobs$")
JOB = re.compile(P + r"/jobs/([^/?]+)$")
RESULTS = re.compile(P + r"/queries/([^/?]+)$")
LOCK = threading.Lock()


def error(code, reason, message):
    return code, {"error": {"code": code, "message": message,
                            "errors": [{"reason": reason, "message": message}]}}


class Handler(BaseHTTPRequestHandler):
    tables = {}
    datasets = []
    jobs_mode = "refuse"
    jobs = {}
    counter = [0]
    log = None

    def table_resource(self, project, dataset, table):
        t = self.tables.get((project, dataset, table))
        if t is None:
            return None
        return {"kind": "bigquery#table", "id": f"{project}:{dataset}.{table}",
                "tableReference": {"projectId": project, "datasetId": dataset, "tableId": table},
                "type": t.get("type", "TABLE"), "lastModifiedTime": "0", "location": "US",
                "schema": {"fields": [{"name": f["name"], "type": f.get("primitive", "STRING"),
                                       "mode": "NULLABLE"} for f in t.get("fields", [])]}}

    def answer(self, method, body):
        path = self.path.split("?", 1)[0]
        m = TABLE.match(path)
        if m and method in ("GET", "PATCH"):
            res = self.table_resource(*m.groups())
            if res is None:
                return error(404, "notFound", "Not found: Table %s:%s.%s" % m.groups())
            return 200, res
        m = DATASETS.match(path)
        if m and method == "GET":
            return 200, {"kind": "bigquery#datasetList", "datasets": [
                {"kind": "bigquery#dataset", "id": f"{m.group(1)}:{d}",
                 "datasetReference": {"projectId": m.group(1), "datasetId": d}}
                for d in self.datasets]}
        if self.jobs_mode == "accept":
            m = JOBS.match(path)
            if m and method == "POST":
                with LOCK:
                    self.counter[0] += 1
                    n = self.counter[0]
                ref = dict((body or {}).get("jobReference") or {})
                ref.setdefault("projectId", m.group(1))
                ref.setdefault("jobId", f"stubjob_{n}")
                ref.setdefault("location", "US")
                job = {"kind": "bigquery#job", "id": f"{ref['projectId']}:{ref['jobId']}",
                       "jobReference": ref, "configuration": (body or {}).get("configuration", {}),
                       "status": {"state": "DONE"},
                       "statistics": {"query": {"totalBytesProcessed": "0", "totalBytesBilled": "0"}}}
                self.jobs[ref["jobId"]] = job
                return 200, job
            m = JOB.match(path)
            if m and method == "GET" and m.group(2) in self.jobs:
                return 200, self.jobs[m.group(2)]
            m = RESULTS.match(path)
            if m and method == "GET" and m.group(2) in self.jobs:
                return 200, {"kind": "bigquery#getQueryResultsResponse", "jobComplete": True,
                             "jobReference": self.jobs[m.group(2)]["jobReference"],
                             "schema": {"fields": []}, "totalRows": "0", "rows": []}
        return error(400, "invalid", "bq_stub_df: request not answered; no SQL is run")

    def handle_any(self, method):
        length = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(length) if length else b""
        try:
            body = json.loads(raw.decode("utf-8")) if raw else None
        except ValueError:
            body = {"unparsed_length": len(raw)}
        code, answer = self.answer(method, body)
        data = json.dumps(answer).encode("utf-8")
        if self.log:
            with LOCK:
                self.log.write(json.dumps({"method": method, "path": self.path, "status": code,
                                           "body": body}) + "\n")
                self.log.flush()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=UTF-8")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        self.handle_any("GET")

    def do_POST(self):
        self.handle_any("POST")

    def do_PUT(self):
        self.handle_any("PUT")

    def do_PATCH(self):
        self.handle_any("PATCH")

    def do_DELETE(self):
        self.handle_any("DELETE")

    def log_message(self, format, *args):
        pass


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--port", type=int, default=19060)
    p.add_argument("--state", required=True)
    p.add_argument("--jobs", choices=["refuse", "accept"], default="refuse")
    p.add_argument("--log", default=None)
    a = p.parse_args()
    with open(a.state, encoding="utf-8") as f:
        state = json.load(f)
    Handler.tables = {(t["target"]["database"], t["target"]["schema"], t["target"]["name"]): t
                      for t in state.get("tables", [])}
    Handler.datasets = state.get("datasets", [])
    Handler.jobs_mode = a.jobs
    if a.log:
        Handler.log = open(a.log, "w", encoding="utf-8", newline="\n")
    server = ThreadingHTTPServer(("127.0.0.1", a.port), Handler)
    print(f"bq_stub_df: 127.0.0.1:{a.port}, {len(Handler.tables)} tables, jobs {a.jobs}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())

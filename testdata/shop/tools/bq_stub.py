#!/usr/bin/env python3
"""Local stand-in for the BigQuery REST API, for compiling the dbt fixture offline.

Research tool of phase E1 (not part of the Flowtract product; standard library only).

`dbt compile` with dbt-bigquery asks the warehouse which relations exist: it lists the
tables of every dataset of the project and `is_incremental()` looks up the model's own
table. This stub answers those metadata requests on 127.0.0.1 from a fixed, declared
state, so that the unmodified project compiles without any connection to Google Cloud:

  --state none   no table exists          -> dbt renders the creation branch
  --state all    every table asked for exists as a plain table
                                          -> dbt renders the incremental branch
                                             (run dbt with --no-populate-cache)

It holds no data and runs no SQL. Every request that is not a metadata lookup (for
example a query job) is answered with HTTP 400, and every request is written to the
log file named with --log, so that one can see exactly what dbt asked for.

Usage: python bq_stub.py --port 19050 --state none|all --log requests.log
       [--datasets raw,staging,mart] [--schemas stub_schemas.json]
Stop it with Ctrl-C (or by terminating the process).
"""
import argparse
import json
import re
import sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

TABLE = re.compile(r"^/bigquery/v2/projects/([^/]+)/datasets/([^/]+)/tables/([^/?]+)$")
TABLES = re.compile(r"^/bigquery/v2/projects/([^/]+)/datasets/([^/]+)/tables$")
ROUTINE = re.compile(r"^/bigquery/v2/projects/([^/]+)/datasets/([^/]+)/routines(/[^/?]+)?$")
DATASET = re.compile(r"^/bigquery/v2/projects/([^/]+)/datasets/([^/?]+)$")
DATASETS = re.compile(r"^/bigquery/v2/projects/([^/]+)/datasets$")


def error(code, reason, message):
    return code, {"error": {"code": code, "message": message,
                            "errors": [{"reason": reason, "message": message}]}}


class Handler(BaseHTTPRequestHandler):
    state = "none"
    datasets = []
    schemas = {}
    log = None

    def answer(self, method):
        path = self.path.split("?", 1)[0]
        if method == "GET":
            m = TABLE.match(path)
            if m:
                project, dataset, table = m.groups()
                if self.state == "all":
                    return 200, {
                        "kind": "bigquery#table",
                        "id": f"{project}:{dataset}.{table}",
                        "tableReference": {"projectId": project, "datasetId": dataset,
                                           "tableId": table},
                        "type": "TABLE",
                        "schema": {"fields": self.schemas.get(f"{dataset}.{table}", [])},
                    }
                return error(404, "notFound", f"Not found: Table {project}:{dataset}.{table}")
            m = TABLES.match(path)
            if m:
                # Only asked when dbt fills its relation cache (without --no-populate-cache).
                # dbt then answers every lookup in a listed dataset from that list, so in
                # state "all" the dataset is reported as missing (404): dbt would otherwise
                # take the empty list for "no table exists". Compile with
                # --no-populate-cache; dbt then looks every table up individually.
                if self.state == "all":
                    return error(404, "notFound", f"Not found: Dataset {m.group(1)}:{m.group(2)}")
                return 200, {"kind": "bigquery#tableList", "totalItems": 0}
            m = ROUTINE.match(path)
            if m:
                if m.group(3):
                    return error(404, "notFound", "Not found: Routine")
                return 200, {"kind": "bigquery#listRoutinesResponse"}
            m = DATASET.match(path)
            if m:
                return 200, {"kind": "bigquery#dataset",
                             "datasetReference": {"projectId": m.group(1),
                                                  "datasetId": m.group(2)}}
            m = DATASETS.match(path)
            if m:
                return 200, {"kind": "bigquery#datasetList", "datasets": [
                    {"kind": "bigquery#dataset", "id": f"{m.group(1)}:{d}",
                     "datasetReference": {"projectId": m.group(1), "datasetId": d}}
                    for d in self.datasets]}
        return error(400, "invalid", "bq_stub: only metadata lookups are answered; no SQL is run")

    def handle_any(self, method):
        length = int(self.headers.get("Content-Length") or 0)
        if length:
            self.rfile.read(length)
        code, body = self.answer(method)
        data = json.dumps(body).encode("utf-8")
        if self.log:
            self.log.write(f"{method} {self.path} -> {code}\n")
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

    def log_message(self, format, *args):  # no console noise
        pass


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument("--port", type=int, default=19050)
    p.add_argument("--state", choices=["none", "all"], required=True)
    p.add_argument("--datasets", default="",
                   help="comma-separated dataset names reported as existing (only `dbt run` asks)")
    p.add_argument("--schemas", default=None,
                   help="JSON file: {\"dataset.table\": [{\"name\": ..., \"type\": ...}]}, the "
                        "columns reported for existing tables (only `dbt run` and unit tests ask)")
    p.add_argument("--log", default=None)
    a = p.parse_args()
    Handler.state = a.state
    Handler.datasets = [d for d in a.datasets.split(",") if d]
    if a.schemas:
        with open(a.schemas, encoding="utf-8") as f:
            Handler.schemas = json.load(f)
    if a.log:
        Handler.log = open(a.log, "w", encoding="utf-8", newline="\n")
    server = ThreadingHTTPServer(("127.0.0.1", a.port), Handler)
    print(f"bq_stub: 127.0.0.1:{a.port}, state {a.state}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())

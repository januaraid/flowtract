"""Stand-in for the part of the BigQuery REST API that dbt-bigquery uses during `dbt run`.

Research prototype of the E1.5 investigation (not product code; standard library only).
It holds NO data and runs NO SQL. It keeps a declared warehouse state (which tables exist,
with which columns / partitioning), records every request, and answers so that dbt walks
through a whole materialization:

  * metadata lookups are answered from the declared state;
  * query jobs are accepted WITHOUT being executed. The statement kind is guessed from the
    first keyword. `create or replace table X` / `drop table X` / tables.delete / tables.patch
    change the declared state, so later lookups see them;
  * the columns of a table created by a statement are NOT derived from the SQL (no SQL is
    parsed): they come from `declared_schemas` in the state file, i.e. they are INVENTED by
    whoever wrote the state file. The same holds for every result row (`query_answers`).
    Each such answer is marked "invented" in the record.

State file (JSON):
  {"datasets": ["probe_source", "probe_dbt"],
   "tables": {"dataset.table": {"type": "TABLE"|"VIEW", "fields": [{"name","type"}...],
                                "timePartitioning": {...}, "clustering": {...}}},
   "declared_schemas": {"dataset.table": [{"name","type"}...]},
   "query_answers": [{"match": "<regex on the statement>", "fields": [...], "rows": [[...]]}]}
"""
import json
import re
import threading
import time

P = r"/(?:bigquery/v2/)?projects/([^/]+)"
R_TABLE = re.compile(P + r"/datasets/([^/]+)/tables/([^/?]+)$")
R_TABLES = re.compile(P + r"/datasets/([^/]+)/tables$")
R_ROUTINES = re.compile(P + r"/datasets/([^/]+)/routines(/[^/?]+)?$")
R_DATASET = re.compile(P + r"/datasets/([^/?]+)$")
R_DATASETS = re.compile(P + r"/datasets$")
R_JOBS = re.compile(P + r"/jobs$")
R_JOB = re.compile(P + r"/jobs/([^/?]+)$")
R_RESULTS = re.compile(P + r"/queries/([^/?]+)$")
NAME = r"(?:`?([\w-]+)`?\.)?`?(\w+)`?\.`?(\w+)`?"
R_CREATE = re.compile(r"create\s+(?:or\s+replace\s+)?table\s+(?:if\s+not\s+exists\s+)?" + NAME, re.I)
R_CREATE_VIEW = re.compile(r"create\s+(?:or\s+replace\s+)?view\s+" + NAME, re.I)
R_DROP = re.compile(r"drop\s+(?:table|view)\s+(?:if\s+exists\s+)?" + NAME, re.I)
R_COMMENT = re.compile(r"/\*.*?\*/|--[^\n]*", re.S)


def err(code, reason, message):
    return code, {"error": {"code": code, "message": message,
                            "errors": [{"reason": reason, "message": message}]}}


def statement_kind(sql):
    body = R_COMMENT.sub(" ", sql).strip()
    rest = body.rstrip().rstrip(";")
    if re.match(r"(declare|begin)\b", body, re.I) or ";" in rest:
        return "SCRIPT"
    word = re.match(r"\w+(\s+or\s+replace)?(\s+\w+)?", body, re.I)
    w = word.group(0).lower().split() if word else [""]
    if w[0] == "create":
        if "view" in w:
            return "CREATE_VIEW"
        if re.search(r"\bas\s*\(?\s*(select|with)\b", body, re.I):
            return "CREATE_TABLE_AS_SELECT"
        return "CREATE_TABLE"
    return {"merge": "MERGE", "insert": "INSERT", "select": "SELECT", "with": "SELECT",
            "drop": "DROP_TABLE", "alter": "ALTER_TABLE", "truncate": "TRUNCATE_TABLE",
            "delete": "DELETE", "update": "UPDATE", "grant": "GRANT"}.get(w[0], "UNKNOWN")


class StandIn:
    def __init__(self, state, record):
        self.datasets = list(state.get("datasets", []))
        self.tables = dict(state.get("tables", {}))
        self.declared = state.get("declared_schemas", {})
        self.answers = state.get("query_answers", [])
        self.record = record          # callable(dict)
        self.jobs = {}
        self.lock = threading.Lock()
        self.seq = 0

    # -- state ---------------------------------------------------------------------
    def table_resource(self, project, key):
        t = self.tables[key]
        d, n = key.split(".", 1)
        res = {"kind": "bigquery#table", "id": f"{project}:{d}.{n}",
               "tableReference": {"projectId": project, "datasetId": d, "tableId": n},
               "type": t.get("type", "TABLE"), "numRows": "0", "etag": "standin",
               "schema": {"fields": t.get("fields", [])}}
        for k in ("timePartitioning", "rangePartitioning", "clustering", "description",
                  "labels", "view", "requirePartitionFilter"):
            if k in t:
                res[k] = t[k]
        return res

    def apply_effects(self, sql, notes):
        body = R_COMMENT.sub(" ", sql)
        events = [(m.start(), "create", m) for m in R_CREATE.finditer(body)]
        events += [(m.start(), "view", m) for m in R_CREATE_VIEW.finditer(body)]
        events += [(m.start(), "drop", m) for m in R_DROP.finditer(body)]
        dest = None
        for _, what, m in sorted(events, key=lambda e: e[0]):
            key = f"{m.group(2)}.{m.group(3)}"
            if what == "drop":
                self.tables.pop(key, None)
                notes.append(f"state: {key} dropped by statement")
                continue
            base = re.sub(r"__dbt_tmp\d*$", "__dbt_tmp", key)
            fields = self.declared.get(key, self.declared.get(base))
            if fields is None:
                fields = []
                notes.append(f"invented: {key} created with NO columns (none declared)")
            else:
                notes.append(f"invented: columns of {key} taken from declared_schemas")
            self.tables[key] = {"type": "VIEW" if what == "view" else "TABLE", "fields": fields}
            dest = dest or m
        return dest

    # -- jobs ----------------------------------------------------------------------
    def insert_job(self, project, body):
        conf = body.get("configuration", {})
        ref = body.get("jobReference", {})
        job_id = ref.get("jobId") or f"standin-{len(self.jobs) + 1}"
        notes = []
        stats = {"creationTime": str(int(time.time() * 1000)), "startTime": "0", "endTime": "0",
                 "totalBytesProcessed": "0", "totalSlotMs": "0"}
        out_conf = dict(conf)
        result = {"fields": [], "rows": []}
        if "query" in conf:
            sql = conf["query"].get("query", "")
            kind = statement_kind(sql)
            if conf.get("dryRun"):
                notes.append("dry run requested")
            else:
                dest = self.apply_effects(sql, notes)
                if kind == "CREATE_TABLE_AS_SELECT" and not dest:
                    kind = "CREATE_TABLE"
                if kind == "CREATE_TABLE_AS_SELECT" and dest:
                    out_conf["query"] = dict(conf["query"], destinationTable={
                        "projectId": project, "datasetId": dest.group(2), "tableId": dest.group(3)})
            if kind == "SELECT":
                for a in self.answers:
                    if re.search(a["match"], sql, re.I | re.S):
                        result = {"fields": a["fields"], "rows": a["rows"]}
                        notes.append(f"invented: result rows from query_answers /{a['match']}/")
                        break
                else:
                    notes.append("invented: SELECT answered with an EMPTY result, no columns")
                self.tables["_standin_anon.r" + job_id.replace("-", "")] = {"fields": result["fields"]}
                out_conf["query"] = dict(conf["query"], destinationTable={
                    "projectId": project, "datasetId": "_standin_anon",
                    "tableId": "r" + job_id.replace("-", "")})
            if kind == "UNKNOWN":
                notes.append("statement kind not recognised; accepted anyway")
            stats["query"] = {"statementType": kind, "totalBytesProcessed": "0",
                              "totalBytesBilled": "0", "numDmlAffectedRows": "0",
                              "cacheHit": False}
            what = {"job": "query", "statement_kind_guessed": kind, "sql": sql}
        elif "copy" in conf:
            what = {"job": "copy", "configuration": conf["copy"]}
            notes.append("copy job accepted, state not changed")
        elif "load" in conf:
            what = {"job": "load", "configuration": conf["load"]}
            d = conf["load"].get("destinationTable", {})
            key = f"{d.get('datasetId')}.{d.get('tableId')}"
            self.tables[key] = {"type": "TABLE",
                                "fields": conf["load"].get("schema", {}).get("fields", [])}
            notes.append(f"state: {key} created by load job (columns from the job's schema)")
        else:
            what = {"job": "other", "configuration": conf}
        job = {"kind": "bigquery#job", "id": f"{project}:US.{job_id}", "etag": "standin",
               "jobReference": {"projectId": project, "jobId": job_id, "location": "US"},
               "configuration": dict(out_conf, jobType=what["job"].upper()),
               "status": {"state": "DONE"}, "statistics": stats, "user_email": "standin"}
        self.jobs[job_id] = (job, result)
        return job, what, notes

    def results(self, project, job_id):
        if job_id not in self.jobs:
            return err(404, "notFound", f"Not found: Job {project}:{job_id}")
        job, result = self.jobs[job_id]
        rows = [{"f": [{"v": None if v is None else str(v)} for v in row]} for row in result["rows"]]
        return 200, {"kind": "bigquery#getQueryResultsResponse", "jobReference": job["jobReference"],
                     "jobComplete": True, "totalRows": str(len(rows)),
                     "schema": {"fields": result["fields"]}, "rows": rows,
                     "totalBytesProcessed": "0", "cacheHit": False}

    # -- dispatch ------------------------------------------------------------------
    def handle(self, method, path, body=None):
        """Returns (http status, json body). `path` without query string."""
        with self.lock:
            self.seq += 1
            rec = {"standin_seq": self.seq, "method": method, "path": re.sub(P, "/projects/<project>", path)}
            code, out, notes = self._handle(method, path, body or {}, rec)
            rec["status"] = code
            if notes:
                rec["notes"] = notes
            self.record(rec)
            return code, out

    def _handle(self, method, path, body, rec):
        notes = []
        m = R_TABLE.search(path)
        if m:
            project, d, t = m.groups()
            key = f"{d}.{t}"
            if method == "GET":
                if key in self.tables:
                    return 200, self.table_resource(project, key), notes
                return (*err(404, "notFound", f"Not found: Table {project}:{key}"), notes)
            if method == "DELETE":
                rec["api"] = "tables.delete"
                existed = self.tables.pop(key, None) is not None
                notes.append(f"state: {key} deleted" if existed else f"{key} was not present")
                return (204, {}, notes) if existed else (*err(404, "notFound", "Not found"), notes)
            if method in ("PATCH", "PUT"):
                rec["api"] = "tables.patch"
                rec["body"] = body
                if key not in self.tables:
                    return (*err(404, "notFound", "Not found"), notes)
                t0 = dict(self.tables[key])
                if "schema" in body:
                    t0["fields"] = body["schema"].get("fields", [])
                for k in ("description", "labels"):
                    if k in body:
                        t0[k] = body[k]
                self.tables[key] = t0
                notes.append(f"state: {key} patched ({', '.join(sorted(body))})")
                return 200, self.table_resource(project, key), notes
        m = R_TABLES.search(path)
        if m and method == "GET":
            project, d = m.groups()
            if d not in self.datasets:
                return (*err(404, "notFound", f"Not found: Dataset {project}:{d}"), notes)
            items = [{"kind": "bigquery#table", "id": f"{project}:{k}", "type": v.get("type", "TABLE"),
                      "tableReference": {"projectId": project, "datasetId": d,
                                         "tableId": k.split(".", 1)[1]}}
                     for k, v in sorted(self.tables.items()) if k.startswith(d + ".")]
            return 200, {"kind": "bigquery#tableList", "tables": items, "totalItems": len(items)}, notes
        m = R_ROUTINES.search(path)
        if m and method == "GET":
            if m.group(3):
                return (*err(404, "notFound", "Not found: Routine"), notes)
            return 200, {"kind": "bigquery#listRoutinesResponse"}, notes
        m = R_DATASET.search(path)
        if m:
            project, d = m.groups()
            if method == "GET":
                if d not in self.datasets:
                    return (*err(404, "notFound", f"Not found: Dataset {project}:{d}"), notes)
                return 200, {"kind": "bigquery#dataset", "location": "US", "access": [],
                             "datasetReference": {"projectId": project, "datasetId": d}}, notes
            rec["api"] = "datasets." + method.lower()
            rec["body"] = body
            return 200, {"kind": "bigquery#dataset", "location": "US",
                         "datasetReference": {"projectId": project, "datasetId": d}}, notes
        m = R_DATASETS.search(path)
        if m and method == "GET":
            return 200, {"kind": "bigquery#datasetList", "datasets": [
                {"kind": "bigquery#dataset", "id": f"{m.group(1)}:{d}",
                 "datasetReference": {"projectId": m.group(1), "datasetId": d}}
                for d in self.datasets]}, notes
        m = R_JOBS.search(path)
        if m and method == "POST":
            job, what, notes = self.insert_job(m.group(1), body)
            rec["api"] = "jobs.insert"
            rec.update(what)
            return 200, job, notes
        m = R_JOB.search(path)
        if m and method == "GET":
            if m.group(2) in self.jobs:
                return 200, self.jobs[m.group(2)][0], notes
            return (*err(404, "notFound", "Not found: Job"), notes)
        m = R_RESULTS.search(path)
        if m and method == "GET":
            code, out = self.results(*m.groups())
            return code, out, notes
        rec["body"] = body
        return (*err(400, "invalid", "standin: request not understood"), notes)


def load_state(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)

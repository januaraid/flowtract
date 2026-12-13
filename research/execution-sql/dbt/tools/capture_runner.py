#!/usr/bin/env python3
"""Run dbt through its programmatic entry point (dbtRunner) and record, in one ordered list,
  (a) the structured events dbt fires (SQLQuery = every statement handed to BigQuery, ...),
  (b) every BigQuery REST call the google client makes (method, path, JSON body), and
  (c) load jobs (file uploads; they do not pass through the JSON request function).

Research prototype of the E1.5 investigation (not product code).

  python capture_runner.py --out capture.jsonl [--standin state.json] -- run --select m ...

Without --standin the calls go to the real endpoint unchanged; this script only looks at them.
With --standin NOTHING leaves the process: the request function of the google client is replaced
by standin_core.StandIn (declared state, no SQL executed) - "rendering the materialization
without executing". The profile then needs no real credential (method oauth-secrets with a
placeholder token).

(a) uses the documented dbtRunner(callbacks=...) interface. (b), (c) and --standin patch
`google.cloud.bigquery._http.Connection.api_request` and `Client.load_table_from_file`:
INTERNAL, undocumented interfaces of google-cloud-bigquery 3.47; they may change in any release.

Request headers are never read or written. The record is sanitised while it is written: the
project id (FLOWTRACT_BQ_PROJECT) -> flowtract-fixture, UUIDs (job / invocation ids) -> <uuid>,
e-mail addresses -> <email>, the working directory -> <cwd>.
"""
import argparse
import itertools
import json
import os
import re
import sys
import threading

os.environ.setdefault("DBT_SEND_ANONYMOUS_USAGE_STATS", "False")
os.environ.setdefault("DO_NOT_TRACK", "1")

_seq = itertools.count(1)
_lock = threading.Lock()
_out = None
_UUID = re.compile(r"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}", re.I)
_MAIL = re.compile(r"[\w.+-]+@[\w-]+(\.[\w-]+)+")
_ANON = re.compile(r"_[0-9a-f]{40}\b|anon[0-9a-f]{40,}")


def sanitise(text):
    project = os.environ.get("FLOWTRACT_BQ_PROJECT")
    if project:
        text = text.replace(project, "flowtract-fixture")
    cwd = os.getcwd()
    for c in (cwd, cwd.replace("\\", "\\\\"), cwd.replace("\\", "/")):
        text = text.replace(c, "<cwd>")
    text = _UUID.sub("<uuid>", text)
    text = _ANON.sub("<anon>", text)
    return _MAIL.sub("<email>", text)


def emit(rec):
    with _lock:
        rec = dict(seq=next(_seq), thread=threading.current_thread().name, **rec)
        _out.write(sanitise(json.dumps(rec, ensure_ascii=False, default=str)) + "\n")
        _out.flush()


def on_event(msg):
    name = msg.info.name
    rec = {"kind": "event", "name": name, "code": msg.info.code, "level": msg.info.level}
    data = msg.data
    node = getattr(data, "node_info", None)
    if node is not None and getattr(node, "unique_id", ""):
        rec["node"] = node.unique_id
    if name == "SQLQuery":
        rec["conn"] = data.conn_name
        rec["sql"] = data.sql
    elif name in ("SQLQueryStatus", "CodeExecution", "CodeExecutionStatus", "SchemaCreation",
                  "AdapterEventDebug", "AdapterEventInfo", "AdapterEventWarning",
                  "AdapterEventError", "LogModelResult", "LogHookEndLine", "LogSeedResult",
                  "LogSnapshotResult", "RunResultError", "LogStartLine", "LogHookStartLine",
                  "NewConnection", "ConnectionReused", "WritingInjectedSQLForNode",
                  "SkippingDetails", "MarkSkippedChildren", "JinjaLogInfo", "JinjaLogDebug",
                  "NodeStart", "NodeFinished", "NodeExecuting", "NodeCompiling", "EndOfRunSummary",
                  "CatchableExceptionOnRun", "GenericExceptionOnRun", "MainEncounteredError"):
        rec["msg"] = msg.info.msg
    else:
        return
    emit(rec)


def patch_client(standin):
    from google.api_core import exceptions as gexc
    from google.cloud.bigquery import _http, client as gclient

    real_request = _http.Connection.api_request

    def api_request(self, method, path, query_params=None, data=None, **kw):
        rec = {"kind": "api", "method": method, "path": path}
        if query_params:
            rec["query_params"] = sorted(dict(query_params)) if not isinstance(query_params, dict) \
                else sorted(query_params)
        if data is not None and method != "GET":
            rec["body"] = data
        if standin is not None:
            code, out = standin.handle(method, path, data if isinstance(data, dict) else {})
            rec["status"] = code
            emit(rec)
            if code >= 400:
                e = out["error"]
                raise gexc.from_http_status(code, e["message"], errors=e["errors"])
            return out
        try:
            out = real_request(self, method, path, query_params=query_params, data=data, **kw)
        except Exception as e:  # noqa: BLE001 - recorded and re-raised unchanged
            rec["status"] = f"exception {type(e).__name__}: {getattr(e, 'message', e)}"
            emit(rec)
            raise
        rec["status"] = "ok"
        if isinstance(out, dict):
            st = out.get("statistics", {}).get("query", {})
            if st:
                rec["job_statementType"] = st.get("statementType")
            if out.get("kind") == "bigquery#getQueryResultsResponse":
                rec["totalRows"] = out.get("totalRows")
        emit(rec)
        return out

    _http.Connection.api_request = api_request

    real_load = gclient.Client.load_table_from_file

    def load_table_from_file(self, file_obj, destination, *a, job_config=None, **kw):
        conf = job_config.to_api_repr() if job_config is not None else {}
        emit({"kind": "api", "method": "UPLOAD", "path": "jobs (load job, file upload)",
              "destination": str(destination), "body": conf})
        if standin is not None:
            body = {"configuration": dict(conf.get("load", conf), )}
            body = {"configuration": {"load": dict(conf.get("load", {}), destinationTable={
                "projectId": destination.project, "datasetId": destination.dataset_id,
                "tableId": destination.table_id})}}
            standin.handle("POST", f"/projects/{destination.project}/jobs", body)

            class Done:
                state = "DONE"
                error_result = None
                errors = None

                def result(self, *a, **k):
                    return self
            return Done()
        return real_load(self, file_obj, destination, *a, job_config=job_config, **kw)

    gclient.Client.load_table_from_file = load_table_from_file


def main():
    global _out
    p = argparse.ArgumentParser()
    p.add_argument("--out", required=True)
    p.add_argument("--standin", default=None, help="state file: answer in-process, send nothing")
    p.add_argument("dbt_args", nargs=argparse.REMAINDER)
    a = p.parse_args()
    args = a.dbt_args[1:] if a.dbt_args[:1] == ["--"] else a.dbt_args
    _out = open(a.out, "w", encoding="utf-8", newline="\n")
    standin = None
    if a.standin:
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        from standin_core import StandIn, load_state
        standin = StandIn(load_state(a.standin), lambda rec: emit(dict(kind="standin", **rec)))
    patch_client(standin)
    from dbt.cli.main import dbtRunner
    res = dbtRunner(callbacks=[on_event]).invoke(args)
    code = 0 if res.success else (2 if res.exception is not None else 1)
    emit({"kind": "end", "exit": code, "exception": repr(res.exception) if res.exception else None})
    return code


if __name__ == "__main__":
    sys.exit(main())

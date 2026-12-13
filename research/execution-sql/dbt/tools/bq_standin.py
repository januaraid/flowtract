#!/usr/bin/env python3
"""HTTP front of standin_core.StandIn on 127.0.0.1 (see standin_core.py; research prototype).

Usage: python bq_standin.py --port 19060 --state state.json --record requests.jsonl
dbt profile: method oauth-secrets with a placeholder token, api_endpoint http://127.0.0.1:<port>.
Request headers are never read except Content-Length / Content-Type; nothing but the request
line and the JSON body is recorded.
"""
import argparse
import json
import sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

from standin_core import StandIn, load_state


class Handler(BaseHTTPRequestHandler):
    standin = None
    port = 0
    uploads = {}

    def reply(self, code, body, headers=None):
        data = b"" if code == 204 else json.dumps(body).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=UTF-8")
        self.send_header("Content-Length", str(len(data)))
        for k, v in (headers or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(data)

    def handle_any(self, method):
        length = int(self.headers.get("Content-Length") or 0)
        raw = self.rfile.read(length) if length else b""
        path = self.path.split("?", 1)[0]
        if path.startswith("/upload/"):          # load job (seed): resumable upload
            if method == "POST":                  # initiation: body = job resource
                sid = str(len(self.uploads) + 1)
                self.uploads[sid] = json.loads(raw or b"{}")
                return self.reply(200, {}, {"Location": f"http://127.0.0.1:{self.port}/upload/session/{sid}"})
            sid = path.rsplit("/", 1)[1]          # PUT: the file bytes (not recorded, only counted)
            body = self.uploads.get(sid, {})
            code, out = self.standin.handle("POST", "/bigquery/v2/projects/standin/jobs", body)
            return self.reply(code, out)
        try:
            body = json.loads(raw) if raw else {}
        except ValueError:
            body = {"_unparsed_bytes": len(raw)}
        code, out = self.standin.handle(method, path, body)
        self.reply(code, out)

    def do_GET(self): self.handle_any("GET")
    def do_POST(self): self.handle_any("POST")
    def do_PUT(self): self.handle_any("PUT")
    def do_PATCH(self): self.handle_any("PATCH")
    def do_DELETE(self): self.handle_any("DELETE")
    def log_message(self, format, *args): pass


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--port", type=int, default=19060)
    p.add_argument("--state", required=True)
    p.add_argument("--record", required=True)
    a = p.parse_args()
    out = open(a.record, "w", encoding="utf-8", newline="\n")

    def record(rec):
        out.write(json.dumps(rec, ensure_ascii=False) + "\n")
        out.flush()

    Handler.standin = StandIn(load_state(a.state), record)
    Handler.port = a.port
    server = ThreadingHTTPServer(("127.0.0.1", a.port), Handler)
    print(f"bq_standin: 127.0.0.1:{a.port}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())

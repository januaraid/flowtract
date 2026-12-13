// Preload hook (node -r trace_http.js <dataform bundle> ...): records every outgoing HTTP(S)
// request of the unmodified Dataform CLI as one JSON line in the file named by X15_TRACE.
// Recorded: method, host, path, response status and - only for BigQuery API hosts and the
// local stub - the JSON request body (job configuration, table patch). Request and response
// HEADERS ARE NEVER RECORDED (no Authorization header, no token); bodies of every other host
// (token endpoints) are never recorded. Research aid of the E1.5 investigation; not product code.
"use strict";
const fs = require("fs");
const out = process.env.X15_TRACE;
if (out) {
  const bodyHost = (h) => /(^|\.)bigquery\.googleapis\.com$|^127\.0\.0\.1$|^localhost$/.test(String(h).split(":")[0]);
  const write = (rec) => fs.appendFileSync(out, JSON.stringify(rec) + "\n");
  const parseBody = (host, chunks) => {
    if (!bodyHost(host) || chunks.length === 0) return undefined;
    const text = Buffer.concat(chunks.map((c) => (Buffer.isBuffer(c) ? c : Buffer.from(String(c))))).toString("utf8");
    try { return JSON.parse(text); } catch (e) { return { unparsed_length: text.length }; }
  };
  for (const modName of ["http", "https"]) {
    const mod = require(modName);
    const orig = mod.request;
    mod.request = function (...args) {
      const req = orig.apply(this, args);
      const chunks = [];
      const w = req.write, e = req.end;
      req.write = function (c, ...r) { if (c && typeof c !== "function") chunks.push(c); return w.call(this, c, ...r); };
      req.end = function (c, ...r) { if (c && typeof c !== "function") chunks.push(c); return e.call(this, c, ...r); };
      req.on("response", (res) => {
        const host = req.getHeader("host") || req.host;
        write({ via: modName, method: req.method, host, path: req.path, status: res.statusCode, body: parseBody(host, chunks) });
      });
      req.on("error", (err) => write({ via: modName, method: req.method, host: req.host, path: req.path, error: String(err && err.code) }));
      return req;
    };
    mod.get = function (...args) { const r = mod.request(...args); r.end(); return r; };
  }
  if (typeof globalThis.fetch === "function") {
    const origFetch = globalThis.fetch;
    globalThis.fetch = async function (input, init) {
      const url = new URL(typeof input === "string" ? input : input.url || String(input));
      const method = (init && init.method) || (input && input.method) || "GET";
      let status, error;
      try { const res = await origFetch.call(this, input, init); status = res.status; return res; }
      catch (err) { error = String(err && err.message); throw err; }
      finally {
        const b = init && typeof init.body === "string" ? [init.body] : [];
        write({ via: "fetch", method, host: url.host, path: url.pathname + url.search, status, error, body: parseBody(url.hostname, b) });
      }
    };
  }
}

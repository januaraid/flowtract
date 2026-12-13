#!/usr/bin/env node
// E1.5 prototype (research aid, not product code, not a supported Dataform interface).
//
// Builds the Dataform *execution graph* (the statements `dataform run` would send) from
//   - the output of `dataform compile --json`, and
//   - a DECLARED warehouse state (which targets exist, as table or view, with which columns),
// without credentials and without any network access, by calling the graph builder that is
// inside the installed @dataform/cli bundle (function `build` of cli/api/commands/build.ts).
//
// The CLI bundle exports nothing and starts the command line when it is loaded. This script
// therefore reads the bundle file, replaces - IN MEMORY ONLY, the file on disk is not touched -
// the single line that starts the CLI by an export of the internal modules, and evaluates the
// result. If that line is not found exactly once the script stops (fail closed): the layout of
// the bundle is an implementation detail of one CLI version.
//
// usage: node graph_builder.js --bundle <path to @dataform/cli/bundle.js> --compiled <compile.json>
//          --state <state.json> [--full-refresh] [--override-protected] [--actions a,b]
//          [--tags t,u] [--include-deps] [--include-dependents]
// state.json: {"tables":[{"target":{"database":..,"schema":..,"name":..},"type":"TABLE"|"VIEW",
//              "fields":[{"name":"k"},...]}]}  ({"tables":[]} = nothing exists).
//              The `warehouseState` object printed by `dataform run --build-only --json` has this shape.
// Output: the execution graph as JSON, in the format of `dataform run --build-only --json`.
"use strict";
const fs = require("fs");
const path = require("path");
const Module = require("module");

function arg(name, flag) {
  const i = process.argv.indexOf("--" + name);
  if (i < 0) return flag ? false : undefined;
  return flag ? true : process.argv[i + 1];
}
const bundlePath = path.resolve(arg("bundle") || "");
const START = "var cliExports = requireCli();";
let src = fs.readFileSync(bundlePath, "utf8");
if (src.split(START).length !== 2) {
  console.error("graph_builder: unexpected bundle layout (CLI start line not found exactly once)");
  process.exit(3);
}
src = src.replace(START, "var cliExports = { __esModule: true, default: { api: requireApi(), ts: requireTs(), version: requireVersion() } };");
if (src.startsWith("#!")) src = "//" + src;
const m = new Module(bundlePath, null);
m.filename = bundlePath;
m.paths = Module._nodeModulePaths(path.dirname(bundlePath));
m._compile(src, bundlePath);
const { api, ts, version } = m.exports;
const dataform = ts.dataform;

const compiled = dataform.CompiledGraph.fromObject(JSON.parse(fs.readFileSync(arg("compiled"), "utf8")));
const declared = JSON.parse(fs.readFileSync(arg("state"), "utf8"));
const key = (t) => [t.database, t.schema, t.name].join("\u0000");
const byTarget = new Map((declared.tables || []).map((t) => [key(t.target), t]));
const asked = [];
// The only thing the builder asks the warehouse: table(target) for every table action in the run.
const declaredState = {
  table: async (target) => {
    asked.push(target);
    const t = byTarget.get(key(target));
    return t ? dataform.TableMetadata.fromObject(t) : null;
  },
};
const list = (v) => (v ? v.split(",") : undefined);
const runConfig = {
  fullRefresh: arg("full-refresh", true),
  overrideProtected: arg("override-protected", true),
  actions: list(arg("actions")),
  tags: list(arg("tags")),
  includeDependencies: arg("include-deps", true) || undefined,
  includeDependents: arg("include-dependents", true) || undefined,
  timeoutMillis: undefined,
  jitTimeoutMillis: undefined,
};
api.build(compiled, runConfig, declaredState).then(
  (graph) => {
    process.stdout.write(JSON.stringify(graph.toJSON(), null, 4) + "\n");
    process.stderr.write(`graph_builder: cli ${version.version}; ${asked.length} table lookups answered from the declared state\n`);
  },
  (e) => { console.error("graph_builder: " + (e && e.message)); process.exit(1); }
);

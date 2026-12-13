#!/usr/bin/env python3
"""Run the shared corpus through an official pre-built `execute_query` (research probe, not product code).

usage: run_corpus.py <execute_query binary> <corpus dir> <out.json> [--label TEXT] [--ast-dir DIR] [--tz NAME]
                     [--utc-script] [--rewrite-paths] [--no-fold]

--utc-script     only for statements that read no table: the input is  SET @@time_zone = 'UTC'; <case>  in
                 --sql_mode=script --mode=analyze,execute (the only way found to change the default time zone of
                 the pre-built tool; a script cannot contain the CREATE TABLE prelude and stops at the first error).
--rewrite-paths  rewrite `project`.`dataset`.`table`, `project`.dataset.table and project.dataset.table in the
                 case text to the one-name form `project.dataset.table` before the run (the tool cannot register
                 a table under a multi-part path). The statement analysed is then NOT the corpus text.

Per case one process:  <catalog prelude>; <sentinel>; <case text>   in --sql_mode=query, --mode=analyze.
The catalog is built from schema.json with statements the tool itself understands:
  CREATE TABLE `project.dataset.table` (...)   -- ONE quoted name; the tool refuses a multi-part name
  CREATE FUNCTION `project.dataset.fn`(...) RETURNS ... AS (...)
Known, unavoidable differences from the WebAssembly probes are listed in ../README.md.
Nothing is written except the named output; the output contains no path of this machine.
"""
import json, os, re, subprocess, sys, tempfile, hashlib

SENTINEL = "flowtract_sentinel_7f3a"
FLAGS = ["--mode=analyze", "--catalog=none", "--product_mode=external", "--enabled_language_features=MAXIMUM",
         "--sql_mode=query", "--use_box_glyphs=false", "--prune_unused_columns=false",
         "--enabled_ast_rewrites=NONE", "--fold_literal_cast=true"]


def prelude(schema):
    p, out, seen = schema["project"], [], set()
    for t in schema["tables"]:
        cols = ", ".join("`%s` %s" % (c["name"], c["type"]) for c in t["columns"])
        out.append("CREATE TABLE `%s.%s.%s` (%s);" % (p, t["dataset"], t["name"], cols))
        fam = t.get("wildcard_family")
        if fam and fam not in seen:  # resolvable name only; the pseudo-column _TABLE_SUFFIX cannot be declared
            seen.add(fam)
            out.append("CREATE TABLE `%s.%s.%s*` (%s);" % (p, t["dataset"], fam, cols))
    for f in schema.get("functions", []):
        args = ", ".join("%s %s" % (a["name"], a["type"]) for a in f["arguments"])
        out.append("CREATE FUNCTION `%s.%s.%s`(%s) RETURNS %s AS (%s);" % (p, f["dataset"], f["name"], args, f["returns"], f["body"]))
    return out


def split_items(text):
    """Top-level items of the tool's output: a tree (first line at column 0, continuation lines indented or
    starting with '+-' / '| '), an 'ERROR: ...' line, or a status line ('Table created', ...)."""
    items, cur = [], None
    for line in text.split("\n"):
        cont = line.startswith(("+-", "| ", "  ")) or line == "|"
        if cont and cur is not None:
            cur.append(line)
        elif line.strip() == "":
            cur = None  # a blank line ends a tree
        elif line.startswith(("+-", "| ")):
            cur = None  # a result table of --mode=execute (only in --utc-script); not kept
        else:
            cur = [line]
            items.append(cur)
    return ["\n".join(i) for i in items]


STATUS = re.compile(r"^(Table created|Function registered\.?|.* registered\.?|.* created\.?)$")
LOC = re.compile(r" \[type\.googleapis\.com/googlesql\.ErrorLocation='(.*)'\]$")


def error_location(raw):
    """ErrorLocation{line=1, column=2} printed as an escaped binary proto -> (line, column) of the whole input."""
    try:
        b = raw.encode("latin-1").decode("unicode_escape").encode("latin-1")
    except Exception:
        return None
    vals, i = {}, 0
    while i < len(b):
        tag = b[i]; i += 1
        if tag & 7 != 0:
            return None
        v, s = 0, 0
        while True:
            c = b[i]; i += 1
            v |= (c & 0x7F) << s; s += 7
            if c < 0x80:
                break
        vals[tag >> 3] = v
    return (vals.get(1), vals.get(2))


def columns_of(tree):
    cols, inside = [], False
    for line in tree.split("\n"):
        if line.startswith("+-output_column_list="):
            inside = True; continue
        if inside:
            m = re.match(r"^\| \+-(.*) AS (.*) \[(.*)\]$", line)
            if not m:
                break
            name = m.group(2)
            if name.startswith("`") and name.endswith("`"):
                name = name[1:-1]
            cols.append({"name": name, "type": m.group(3)})
    return cols


def main():
    args = sys.argv[1:]
    opt = {}
    utc = "--utc-script" in args
    rewrite = "--rewrite-paths" in args
    if "--no-fold" in args:  # AnalyzerOptions.fold_literal_cast = false (a flag of the tool; the option is not in AnalyzerOptionsProto)
        FLAGS[FLAGS.index("--fold_literal_cast=true")] = "--fold_literal_cast=false"
    args = [a for a in args if a not in ("--utc-script", "--rewrite-paths", "--no-fold")]
    for k in ("--label", "--ast-dir", "--tz"):
        if k in args:
            i = args.index(k); opt[k] = args[i + 1]; del args[i:i + 2]
    binary, corpus, out_path = args
    schema = json.load(open(os.path.join(corpus, "schema.json"), encoding="utf-8"))
    cases = json.load(open(os.path.join(corpus, "cases.json"), encoding="utf-8"))
    pre = prelude(schema)
    pre_text = "\n".join(pre) + "\nSELECT '%s';\n" % SENTINEL
    if utc:
        pre_text = "SET @@time_zone = 'UTC';\n"
    pre_lines = pre_text.count("\n")
    flags = list(FLAGS)
    if utc:
        flags = [f for f in flags if not f.startswith(("--mode", "--sql_mode"))] + ["--mode=analyze,execute", "--sql_mode=script"]
    proj = re.escape(schema["project"])
    path_re = re.compile(r"`%s`\.`?(\w+)`?\.`?(\w+)`?|(?<![`\w.-])%s\.(\w+)\.(\w+)(?![`\w])" % (proj, proj))
    env = dict(os.environ)
    if "--tz" in opt:
        env["TZ"] = opt["--tz"]
    results = []
    for c in cases:
        name = os.path.basename(c["file"])[:-4]
        sql = open(os.path.join(corpus, c["file"]), encoding="utf-8").read()
        rewritten = False
        if rewrite:
            new = path_re.sub(lambda m: "`%s.%s.%s`" % (schema["project"], m.group(1) or m.group(3), m.group(2) or m.group(4)), sql)
            rewritten, sql = new != sql, new
        params = ";".join("%s=CAST(NULL AS %s)" % (p["name"], p["type"]) for p in c.get("parameters", []))
        with tempfile.NamedTemporaryFile("w", suffix=".sql", delete=False, encoding="utf-8") as f:
            f.write(pre_text + sql)
            tmp = f.name
        try:
            cmd = [binary] + flags + (["--parameters=" + params] if params else []) + ["--sql_file=" + tmp]
            p = subprocess.run(cmd, capture_output=True, env=env, timeout=120)
        finally:
            os.unlink(tmp)
        stdout = p.stdout.decode("utf-8", "replace"); stderr = p.stderr.decode("utf-8", "replace")
        # log lines of the tool start with severity, date, time and process id: not part of the result
        stderr = re.sub(r"(?m)^([EWIF])\d{4} [\d:.]+\s+\d+ ", r"\1 ", stderr)
        # release 2026.12.2 prints "=== Source Location Trace: ===" with or without a trailing blank from run to run
        stderr = "\n".join(line.rstrip() for line in stderr.split("\n"))
        items = split_items(stdout)
        idx = [i for i, it in enumerate(items) if SENTINEL in it and it.startswith("QueryStmt")]
        r = {"case": name, "exit_code": p.returncode}
        if rewritten:
            r["table_paths_rewritten"] = True
        if utc:
            idx = [-1]
            trees = [it for it in items if re.match(r"^[A-Z][A-Za-z]+Stmt", it)]
            if p.returncode != 0 or not trees:
                # a script stops at the first error; the message is printed without the "ERROR:" prefix
                msg = [it for it in items if not re.match(r"^[A-Z][A-Za-z]+Stmt", it)]
                items = ["ERROR: " + " ".join((stderr.strip().split("\n")[0:1] or msg[-1:] or ["?"]))]
                if trees:
                    r["note"] = "analysis succeeded, the error is from execution"; items = trees[:1]
            else:
                items = trees[:1]
        elif len(idx) != 1 or any(it.startswith("ERROR") for it in items[:idx[0]] if idx):
            r.update(verdict="probe_error", note="prelude did not run as expected", raw=stdout[:2000], stderr=stderr[:500])
            results.append(r); continue
        stmts = []
        for it in items[idx[0] + 1:]:
            if it.startswith("ERROR: "):
                msg = it[len("ERROR: "):]
                m = LOC.search(msg)
                loc = error_location(m.group(1)) if m else None
                if m:
                    msg = msg[:m.start()]
                e = {"verdict": "rejected", "error": msg}
                if loc and loc[0]:
                    e["at"] = "%d:%d" % (loc[0] - pre_lines, loc[1] or 0)
                stmts.append(e)
            elif STATUS.match(it) and "\n" not in it:
                if stmts:
                    stmts[-1]["tool_status"] = it
            else:
                s = {"verdict": "accepted", "node_kind": it.split("\n")[0].split("(")[0].strip(), "ast": it}
                cols = columns_of(it)
                if cols:
                    s["output_columns"] = cols
                stmts.append(s)
        if stderr.strip():
            r["stderr"] = stderr[:2000]
        r["statements"] = stmts
        if not stmts and p.returncode != 0 and stderr.strip():
            # the tool could not split the input into statements (reported on stderr, exit code 1)
            r["verdict"] = "rejected"; r["error"] = stderr.strip().split("\n")[0]; r["note"] = "reported by the tool before analysis"
        elif not stmts:
            r["verdict"] = "no_output"
        else:
            r["verdict"] = "accepted" if all(s["verdict"] == "accepted" for s in stmts) else "rejected"
            bad = [s for s in stmts if s["verdict"] == "rejected"]
            if bad:
                r["error"] = bad[0]["error"]
            last = [s for s in stmts if s["verdict"] == "accepted"]
            if r["verdict"] == "accepted" and last[-1].get("output_columns"):
                r["output_columns"] = last[-1]["output_columns"]
        results.append(r)
    if "--ast-dir" in opt:
        os.makedirs(opt["--ast-dir"], exist_ok=True)
        for r in results:
            for i, s in enumerate(r.get("statements", [])):
                if "ast" in s:
                    open(os.path.join(opt["--ast-dir"], "%s.%d.ast.txt" % (r["case"], i)), "w", encoding="utf-8").write(s["ast"] + "\n")
    doc = {"tool": "official pre-built execute_query (Linux x86_64), run_corpus.py",
           "release": opt.get("--label", ""), "binary_sha256": hashlib.sha256(open(binary, "rb").read()).hexdigest(),
           "flags": flags, "utc_script": utc, "rewrite_paths": rewrite, "tz_env": opt.get("--tz"), "catalog": "CREATE TABLE / CREATE FUNCTION prelude, one quoted name per object",
           "default_time_zone": "America/Los_Angeles (built in; the tool has no flag for it)",
           "cases": results}
    json.dump(doc, open(out_path, "w", encoding="utf-8"), ensure_ascii=False, indent=1, sort_keys=True)
    from collections import Counter
    print(opt.get("--label", ""), dict(Counter(r["verdict"] for r in results)))


main()

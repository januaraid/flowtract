#!/usr/bin/env python3
"""Builds the screen prototype of E5-C1: ONE self-contained HTML page (a tool of this repository, not a product function).

    python prototype/viewer-e5c1/build.py --catalogs <dir> --out <file> [--entry <project>:<requirement>:<condition>]...

--catalogs names a directory with one subdirectory per project, each as the product's catalog generator writes it
(`flowtract docs`, or `flowtract-dev catalog` for this repository; format flowtract-catalog-2, docs/viewer-spa-design.md
section 2). --entry names a condition the start page links to first (repeatable; for example flowtract:REQ-01:1). The
page draws whatever condition it is given: the entries are links, nothing else depends on them.

What is embedded, per project: catalog.json, readings.json, external.json and the parts decl/<n>.json and
reading/<n>.json, each after its SHA-256 was compared with the list of parts in catalog.json. Left out, because the page
draws nothing from them: full/<n>.json (the full forms and the declarations Lean generated), closure.json and diff.json.
A part is compressed (gzip, no time stamp) and embedded as Base64 in an element of its own that is not executed; the
page's script expands a part when it needs it and builds the DOM with text nodes only. A Content-Security-Policy allows
exactly the one script and the one style sheet of the page, by their SHA-256. No external address.

This script decides nothing about a requirement, a proposition, a reading or a proof: it copies data. Standard library
only. The same inputs give the same bytes.
"""
import base64
import gzip
import hashlib
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ASSETS = HERE / "assets"
FORMAT = "flowtract-catalog-2"
READING_FORMAT = "flowtract-reading-1"
KEPT = re.compile(r"^(catalog\.json|readings\.json|external\.json|decl/[0-9]+\.json|reading/[0-9]+\.json)$")
ID = re.compile(r"^[a-z0-9-]{1,64}$")


def fail(msg):
    raise SystemExit("build.py: " + msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def project(path):
    """The parts of one project's catalog data that the page uses, checked against catalog.json."""
    raw = (path / "catalog.json").read_bytes()
    cat = json.loads(raw)
    if cat.get("format") != FORMAT:
        fail(f"{path.name}: catalog.json is not of the format {FORMAT}")
    pid = cat.get("project", {}).get("id", "")
    if not ID.match(pid):
        fail(f"{path.name}: project identifier {pid!r} is not of the form [a-z0-9-]+")
    parts = [("catalog.json", raw)]
    for entry in cat.get("parts", []):
        name, digest = entry[0], entry[1]
        if not KEPT.match(name):
            continue
        data = (path / name).read_bytes()
        if sha(data) != digest:
            fail(f"{pid}: part {name} does not have the SHA-256 that catalog.json records")
        json.loads(data)
        parts.append((name, data))
    names = {n for n, _ in parts}
    if "readings.json" not in names:
        fail(f"{pid}: the catalog has no readings.json (a catalog written before the readings were added?)")
    readings = json.loads(dict(parts)["readings.json"])
    if readings is not None and readings.get("format") != READING_FORMAT:
        fail(f"{pid}: readings.json is not of the format {READING_FORMAT}")
    entry = {"id": pid, "title": cat["project"].get("title"), "requirements": len(cat.get("requirements", [])),
             "revision": cat["project"].get("revision", "")}
    return pid, entry, parts


def entries(specs, projects):
    out = []
    for s in specs:
        bits = s.split(":")
        if len(bits) != 3 or not bits[2].isdigit():
            fail(f"--entry {s!r} is not <project>:<requirement>:<condition number>")
        if bits[0] not in projects:
            fail(f"--entry {s!r}: no project {bits[0]}")
        out.append({"project": bits[0], "requirement": bits[1], "condition": int(bits[2])})
    return out


def csp_hash(text):
    return "'sha256-" + base64.b64encode(hashlib.sha256(text.encode("utf-8")).digest()).decode("ascii") + "'"


def page(catalogs, specs):
    dirs = sorted(d for d in Path(catalogs).iterdir() if d.is_dir() and (d / "catalog.json").is_file())
    if not dirs:
        fail(f"no project catalog under {catalogs}")
    found, embedded = {}, []
    for d in dirs:
        pid, entry, parts = project(d)
        if pid in found:
            fail(f"two projects have the identifier {pid}")
        found[pid] = entry
        embedded += [(f"projects/{pid}/{n}", data) for n, data in parts]
    listing = {"format": "flowtract-e5c1-prototype-1", "projects": [found[k] for k in sorted(found)],
               "entries": entries(specs, found)}
    embedded.sort(key=lambda x: x[0])
    embedded.insert(0, ("projects.json", json.dumps(listing, ensure_ascii=False, sort_keys=True).encode("utf-8")))
    script = (ASSETS / "app.js").read_text(encoding="utf-8")
    style = (ASSETS / "style.css").read_text(encoding="utf-8")
    for name, text in (("script", script), ("style", style)):
        if "</" + name in text.lower():
            fail(f"the {name} of the page contains a closing tag of its own element")
    csp = f"default-src 'none'; script-src {csp_hash(script)}; style-src {csp_hash(style)}; base-uri 'none'; form-action 'none'"
    out = ["<!DOCTYPE html>\n<html lang=\"ja\">\n<head>\n<meta charset=\"utf-8\">\n",
           f"<meta http-equiv=\"Content-Security-Policy\" content=\"{csp}\">\n",
           "<meta name=\"referrer\" content=\"no-referrer\">\n",
           "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n",
           "<meta name=\"robots\" content=\"noindex\">\n",
           "<title>Flowtract 要件の読み下し（試作 E5-C1）</title>\n",
           f"<style>{style}</style>\n</head>\n<body>\n",
           "<div id=\"app\"><p>このページの表示には JavaScript が必要です。</p></div>\n"]
    plain = 0
    for path, data in embedded:
        plain += len(data)
        out.append(f"<script type=\"application/gzip\" data-part=\"{path}\">")
        out.append(base64.b64encode(gzip.compress(data, 9, mtime=0)).decode("ascii"))
        out.append("</script>\n")
    out.append(f"<script>{script}</script>\n</body>\n</html>\n")
    return "".join(out), len(embedded), plain


def main(argv):
    opts, specs = {}, []
    while argv:
        if argv[0] in ("--catalogs", "--out") and len(argv) >= 2:
            opts[argv[0]] = argv[1]
        elif argv[0] == "--entry" and len(argv) >= 2:
            specs.append(argv[1])
        else:
            print(__doc__)
            return 2
        argv = argv[2:]
    if "--catalogs" not in opts or "--out" not in opts:
        print(__doc__)
        return 2
    html, n, plain = page(opts["--catalogs"], specs)
    out = Path(opts["--out"])
    out.parent.mkdir(parents=True, exist_ok=True)
    data = html.encode("utf-8")
    out.write_bytes(data)
    print(f"{out}: {len(data)} bytes, {n} parts ({plain} bytes before compression), sha256 {sha(data)[:16]}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

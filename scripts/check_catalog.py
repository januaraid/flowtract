"""Mechanical checks of the assembled catalog page (the viewer application is not proved).

    python scripts/check_catalog.py <page.html> <catalogs dir> [<second page of the same input>]

Checks of the data and the page, without a browser:
* every part a project lists exists and has the recorded SHA-256;
* every statement of a requirement, every reference of a purpose and every transitive
  dependency names something the catalog has;
* no data file contains a character that could end an HTML element (<, >, &);
* the page embeds exactly the parts of the catalog data, compressed: every part is
  expanded here with Python's gzip (an implementation independent of the one that
  compressed it) and compared with the data, so nothing is lost by the compression;
* in the project `flowtract` no reading shows a name without words, or a variable without a name, that
  the quality check counts as missing. This is a check of the specification of this repository, never
  a condition of a verification, and other projects may have such names;
* in the projects `flowtract` and `principles` the catalog could read every text written for people (a
  text it cannot read is shown as a problem in its place, instead of the text);
* the page loads nothing from elsewhere: one script and one style, which are the
  shell of the application and the style of this repository, with the hashes the content-security
  policy names; the policy allows besides them only the compilation of WebAssembly, and the one module
  embedded is that of this repository (that it is the one built from the Lean definitions:
  scripts/check_viewer_module.py);
* the shell never assigns markup (innerHTML, document.write, eval, ...) and
  names no address.
With a second page: both runs gave the same bytes.
Exit code 0: all checks passed; 1: a check failed.
"""
import base64, gzip, hashlib, json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_sections as sections  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ASSETS = os.path.join(HERE, "..", "crates", "flowtract-core", "assets")


def read(p):
    with open(p, "rb") as f:
        return f.read()


def main():
    page, root = sys.argv[1], sys.argv[2]
    bad = []
    stats = []
    data = {}
    ids = sorted(d for d in os.listdir(root) if os.path.isdir(os.path.join(root, d)))
    for pid in ids:
        base = os.path.join(root, pid)
        get = lambda rel: read(os.path.join(base, *rel.split("/")))
        cat = json.loads(get("catalog.json"))
        data["projects/%s/catalog.json" % pid] = cat
        if list(cat)[-2:] != ["index", "parts"]:
            bad.append("%s: the page reads the catalog up to the list of names, and something it needs may follow it: %s" % (pid, list(cat)[-3:]))
        for path, digest, size in cat["parts"]:
            try:
                b = get(path)
            except OSError:
                bad.append("%s: part %s is missing" % (pid, path)); continue
            if hashlib.sha256(b).hexdigest() != digest:
                bad.append("%s: part %s has another digest" % (pid, path))
            if any(c in b for c in (b"<", b">", b"&", "\u2028".encode(), "\u2029".encode())):
                bad.append("data file with a character that could end an element: %s/%s" % (pid, path))
            data["projects/%s/%s" % (pid, path)] = json.loads(b)
        names = {e[0] for e in cat["index"]}
        keys = {(r["item"]["group"], r["item"]["target"], r["item"]["id"]) for r in cat["requirements"]}
        nstat = 0
        for r in cat["requirements"]:
            ds = {s["digest"] for s in r["statements"]}
            for s in r["statements"]:
                nstat += 1
                if s["name"] is None or s["name"] not in names:
                    bad.append("%s: statement of %s is not in the catalog" % (pid, r["item"]["id"]))
            for part in r["item"]["parts"]:
                for d in part["statements"]:
                    if d not in ds:
                        bad.append("%s: %s names a statement it does not list" % (pid, r["item"]["id"]))
        goals = {g["id"] for g in cat["goals"]}
        for g in cat["goals"]:
            if g["parent"] and g["parent"] not in goals and not cat["outline"]:
                bad.append("%s: goal %s has no parent" % (pid, g["id"]))
        for gid, ks in cat["goalItems"]:
            for k in ks:
                if tuple(k) not in keys:
                    bad.append("%s: goal %s names a requirement that is not listed" % (pid, gid))
        for d, c in data["projects/%s/closure.json" % pid].items():
            for x in c or []:
                if not (isinstance(x, int) and 0 <= x < len(cat["index"])):
                    bad.append("%s: a dependency is not in the catalog: %r" % (pid, x)); break
        refs = 0
        for mi in range(len(cat["modules"])):
            for d in data["projects/%s/decl/%d.json" % (pid, mi)]:
                for n, _ in d.get("references", []):
                    refs += 1
                    if n not in names:
                        bad.append("%s: %s refers to %s, which is not in the catalog" % (pid, d["name"], n))
                for n in d.get("usedBy", []) + d.get("generated", []) + d.get("members", []) + (d.get("through") or []):
                    if n not in names:
                        bad.append("%s: %s lists %s, which is not in the catalog" % (pid, d["name"], n))
        if pid == "flowtract":
            # an ambiguous phrase or a new definition without words shows here at once
            findings = json.loads(get("quality.json"))["findings"]
            lost = [f for f in findings if f["class"] == "missing" and f["issue"] in ("bare-name", "unnamed-variable")]
            if lost:
                bad.append("%s: %d names without words in %d declarations: %s" % (pid, len(lost), len({f["declaration"] for f in lost}),
                    "; ".join("%s in %s" % (f["subject"], f["declaration"]) for f in lost[:8])))
        if pid in ("flowtract", "principles") and cat["descriptionProblems"]:
            bad.append("%s: %d texts for people could not be read, the first: %s" % (pid, len(cat["descriptionProblems"]),
                json.dumps(cat["descriptionProblems"][0], ensure_ascii=False)[:400]))
        stats.append("%s: requirements %d, statements %d, declarations %d, references %d" % (pid, len(keys), nstat, len(names), refs))
    js = read(os.path.join(ASSETS, "shell.js")).decode("utf-8")
    css = read(os.path.join(ASSETS, "style.css")).decode("utf-8")
    # the namespace name of MathML is an identifier for createElementNS, not an address that is loaded
    MATHML_NS = "http://www.w3.org/1998/Math/MathML"
    if js.count(MATHML_NS) > 1:
        bad.append("the application names the MathML namespace more than once")
    scanned = js.replace(MATHML_NS, "", 1)
    for word in ("innerHTML", "outerHTML", "insertAdjacentHTML", "document.write", "eval(", "new Function", "srcdoc", "javascript:", "http://", "https://", "import(", "XMLHttpRequest", "WebSocket", "sendBeacon", "fetch("):
        if word in scanned:
            bad.append("the application uses " + word)
    for word in ("url(", "@import", "http://", "https://"):
        if word in css:
            bad.append("the style sheet uses " + word)
    raw = read(page)
    single = raw.decode("utf-8")
    h = lambda t: "'sha256-%s'" % base64.b64encode(hashlib.sha256(t.encode("utf-8")).digest()).decode()
    m = re.search(r'<meta http-equiv="Content-Security-Policy" content="([^"]*)">', single)
    want = "default-src 'none'; script-src %s 'wasm-unsafe-eval'; style-src %s; base-uri 'none'; form-action 'none'" % (h(js), h(css))
    if not m or m.group(1) != want:
        bad.append("page: the policy is not the expected one")
    pat = r'<script type="application/gzip" data-part="([^"]*)">([A-Za-z0-9+/=]*)</script>\n'
    parts = re.findall(pat, single)
    rest = re.sub(pat, "", single)
    mod = r'<script type="application/gzip" id="viewer">([A-Za-z0-9+/=]*)</script>\n'
    module = re.findall(mod, rest)
    rest = re.sub(mod, "", rest)
    if len(module) != 1 or gzip.decompress(base64.b64decode(module[0])) != read(os.path.join(ASSETS, "viewer.wasm")):
        bad.append("page: the module embedded is not the one of this repository")
    notices = open(os.path.join(ASSETS, "..", "..", "..", "viewer", "NOTICES.txt"), encoding="utf-8").read()
    told = '<script type="text/plain" id="notices">\n' + notices + "</script>\n"
    if rest.count(told) != 1 or "</" in notices:
        bad.append("page: the notices of the third-party software in the module are not there")
    rest = rest.replace(told, "")
    if rest.count("<script") != 1 or "<script>" + js + "</script>" not in rest or "<style>" + css + "</style>" not in rest:
        bad.append("page: unexpected script or style (or not the application of this repository)")
    if re.search(r'\s(src|href|action|srcdoc)\s*=', rest.replace(js, "").replace(css, "")):
        bad.append("page: an element loads something")
    emb = dict(parts)
    plain = 0
    if len(emb) != len(parts):
        bad.append("page: a part is embedded twice")
    if set(emb) - {"projects.json"} != set(data):
        bad.append("page: its parts are not those of the catalog data")
    for k, v in emb.items():
        try:
            t = gzip.decompress(base64.b64decode(v))
            plain += len(t)
            x = json.loads(t)
        except Exception as e:
            bad.append("page: part %s cannot be expanded: %s" % (k, e)); continue
        if k == "projects.json":
            if [p["id"] for p in x["projects"]] != ids:
                bad.append("page: the list of projects is not that of the catalog data")
        elif k in data and x != data[k]:
            bad.append("page: part differs from the catalog data: " + k)
    sections.count(len(data) + len(emb) + len(ids))  # the parts of the data, those of the page, the projects
    print("\n".join(stats))
    print("page bytes %d, embedded parts %d, data bytes before compression %d" % (len(raw), len(parts), plain))
    if len(sys.argv) > 3:
        same = read(sys.argv[3]) == raw
        print("second run identical:", same)
        if not same:
            bad.append("the two runs differ")
    for b in bad[:40]:
        print("FAIL", b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(sections.recorded(lambda: main()))

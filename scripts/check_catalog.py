"""Mechanical checks of an assembled catalog site (the viewer application is not proved).

    python scripts/check_catalog.py <site dir> [<second site dir of the same input>]

Checks of the data and the pages, without a browser:
* every part a project lists exists and has the recorded SHA-256;
* every statement of a requirement, every reference of a purpose and every transitive
  dependency names something the catalog has;
* no data file contains a character that could end an HTML element (<, >, &);
* the pages load nothing from elsewhere: only the one script and the one style sheet, a
  content-security policy without external sources, and in the single page a script
  and a style whose hashes are the ones the policy names;
* the single page embeds exactly the parts of the site, byte for byte;
* the application never assigns markup (innerHTML, document.write, eval, ...).
With a second directory: both runs gave the same files, byte for byte.
Exit code 0: all checks passed; 1: a check failed.
"""
import base64, hashlib, json, os, re, sys

SINGLE = "flowtract-catalog.html"


def files(root):
    out = {}
    for d, _, names in os.walk(root):
        for n in names:
            p = os.path.join(d, n)
            out[os.path.relpath(p, root).replace("\\", "/")] = p
    return out


def read(p):
    with open(p, "rb") as f:
        return f.read()


def main():
    root = sys.argv[1]
    fs = files(root)
    bad = []
    for need in ("index.html", SINGLE, "assets/app.js", "assets/style.css", "projects.json"):
        if need not in fs:
            bad.append("missing: " + need)
    if bad:
        print("\n".join(bad)); print("CHECK FAILED"); return 1
    projects = json.loads(read(fs["projects.json"]))["projects"]
    stats = []
    for p in projects:
        base = "projects/%s/" % p["id"]
        cat = json.loads(read(fs[base + "catalog.json"]))
        for path, digest, size in cat["parts"]:
            if base + path not in fs:
                bad.append("%s: part %s is missing" % (p["id"], path)); continue
            if hashlib.sha256(read(fs[base + path])).hexdigest() != digest:
                bad.append("%s: part %s has another digest" % (p["id"], path))
        names = {e[0] for e in cat["index"]}
        keys = {(r["item"]["group"], r["item"]["target"], r["item"]["id"]) for r in cat["requirements"]}
        nstat = 0
        for r in cat["requirements"]:
            ds = {s["digest"] for s in r["statements"]}
            for s in r["statements"]:
                nstat += 1
                if s["name"] is None or s["name"] not in names:
                    bad.append("%s: statement of %s is not in the catalog" % (p["id"], r["item"]["id"]))
            for part in r["item"]["parts"]:
                for d in part["statements"]:
                    if d not in ds:
                        bad.append("%s: %s names a statement it does not list" % (p["id"], r["item"]["id"]))
        goals = {g["id"] for g in cat["goals"]}
        for g in cat["goals"]:
            if g["parent"] and g["parent"] not in goals and not cat["outline"]:
                bad.append("%s: goal %s has no parent" % (p["id"], g["id"]))
        for gid, ks in cat["goalItems"]:
            for k in ks:
                if tuple(k) not in keys:
                    bad.append("%s: goal %s names a requirement that is not listed" % (p["id"], gid))
        closure = json.loads(read(fs[base + "closure.json"]))
        for d, c in closure.items():
            for x in c or []:
                if not (isinstance(x, int) and 0 <= x < len(cat["index"])):
                    bad.append("%s: a dependency is not in the catalog: %r" % (p["id"], x)); break
        refs = 0
        for mi in range(len(cat["modules"])):
            for d in json.loads(read(fs[base + "decl/%d.json" % mi])):
                for n, _ in d["references"]:
                    refs += 1
                    if n not in names:
                        bad.append("%s: %s refers to %s, which is not in the catalog" % (p["id"], d["name"], n))
                for n in d["usedBy"] + d["generated"] + d["members"]:
                    if n not in names:
                        bad.append("%s: %s lists %s, which is not in the catalog" % (p["id"], d["name"], n))
        stats.append("%s: requirements %d, statements %d, declarations %d, references %d" % (p["id"], len(keys), nstat, len(names), refs))
    data = {k: v for k, v in fs.items() if k.endswith(".json")}
    for k, v in data.items():
        b = read(v)
        if any(c in b for c in (b"<", b">", b"&", " ".encode(), " ".encode())):
            bad.append("data file with a character that could end an element: " + k)
    js = read(fs["assets/app.js"]).decode("utf-8")
    css = read(fs["assets/style.css"]).decode("utf-8")
    # the namespace name of MathML is an identifier for createElementNS, not an address that is loaded
    MATHML_NS = "http://www.w3.org/1998/Math/MathML"
    if js.count(MATHML_NS) > 1:
        bad.append("the application names the MathML namespace more than once")
    scanned = js.replace(MATHML_NS, "", 1)
    for word in ("innerHTML", "outerHTML", "insertAdjacentHTML", "document.write", "eval(", "new Function", "srcdoc", "javascript:", "http://", "https://", "import(", "XMLHttpRequest", "WebSocket", "sendBeacon"):
        if word in scanned:
            bad.append("the application uses " + word)
    for word in ("url(", "@import", "http://", "https://"):
        if word in css:
            bad.append("the style sheet uses " + word)
    index = read(fs["index.html"]).decode("utf-8")
    if re.findall(r'(?:src|href)="([^"]*)"', index) != ["assets/style.css", "assets/app.js"]:
        bad.append("index.html loads something unexpected")
    if "default-src 'none'; script-src 'self'; style-src 'self'; connect-src 'self'" not in index or "http" in index.lower().replace("http-equiv", ""):
        bad.append("index.html: unexpected policy or address")
    single = read(fs[SINGLE]).decode("utf-8")
    h = lambda t: "'sha256-%s'" % base64.b64encode(hashlib.sha256(t.encode("utf-8")).digest()).decode()
    m = re.search(r'<meta http-equiv="Content-Security-Policy" content="([^"]*)">', single)
    want = "default-src 'none'; script-src %s; style-src %s; base-uri 'none'; form-action 'none'" % (h(js), h(css))
    if not m or m.group(1) != want:
        bad.append("single page: the policy is not the expected one")
    parts = re.findall(r'<script type="application/json" data-part="([^"]*)">(.*?)</script>', single, re.S)
    rest = re.sub(r'<script type="application/json" data-part="[^"]*">.*?</script>\n', "", single, flags=re.S)
    if rest.count("<script") != 1 or "<script>" + js + "</script>" not in rest or "<style>" + css + "</style>" not in rest:
        bad.append("single page: unexpected script or style")
    if re.search(r'\s(src|href|action|srcdoc)\s*=', rest.replace(js, "").replace(css, "")):
        bad.append("single page: an element loads something")
    emb = dict(parts)
    if set(emb) != set(data):
        bad.append("single page: its parts are not those of the site")
    else:
        for k in data:
            if emb[k].encode("utf-8") != read(data[k]):
                bad.append("single page: part differs from the site: " + k); break
    print("\n".join(stats))
    print("files %d, site bytes %d, single page bytes %d, embedded parts %d" % (len(fs), sum(os.path.getsize(v) for k, v in fs.items() if k != SINGLE), os.path.getsize(fs[SINGLE]), len(parts)))
    if len(sys.argv) > 2:
        other = files(sys.argv[2])
        same = set(other) == set(fs) and all(read(fs[k]) == read(other[k]) for k in fs)
        print("second run identical:", same)
        if not same:
            bad.append("the two runs differ")
    for b in bad[:40]:
        print("FAIL", b)
    print("CHECK PASSED" if not bad else "CHECK FAILED (%d)" % len(bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

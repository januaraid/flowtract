"""Mechanical checks of a generated requirement catalog (the renderer is not proved).

    python scripts/check_catalog.py <catalog dir> [<second catalog dir of the same input>]

Checks: every link leads to a page and an anchor that exist; the pages load nothing and
run nothing except the one style sheet and the one script named by the content-security
policy; no element or attribute through which a page could load or run something else.
With a second directory: both runs gave the same files, byte for byte.
Exit code 0: all checks passed; 1: a check failed.
"""
import hashlib, html, os, re, sys


def files(root):
    out = {}
    for d, _, names in os.walk(root):
        for n in names:
            p = os.path.join(d, n)
            out[os.path.relpath(p, root).replace("\\", "/")] = p
    return out


def main():
    root = sys.argv[1]
    fs = files(root)
    pages = {k: v for k, v in fs.items() if k.endswith(".html")}
    bad = []
    if "index.html" not in pages:
        bad.append("no catalog here: index.html is missing")
    ids, links, decls, full = {}, [], 0, 0
    for rel, path in pages.items():
        t = open(path, encoding="utf-8").read()
        ids[rel] = set(re.findall(r'\sid="([^"]*)"', t))
        for h in re.findall(r'\shref="([^"]*)"', t):
            links.append((rel, html.unescape(h)))
        n = len(re.findall(r'<section (?:data-t="[^"]*" )?class="decl" id="', t))
        if rel.endswith(".full.html"):
            full += n
        elif rel.startswith("mod/") or rel == "external.html":
            decls += n
        # nothing is loaded, nothing else runs (markup only: without the one script and style)
        # Text is escaped, so every "<" of the file starts a tag the renderer wrote.
        markup = re.sub(r"<(script|style)>.*?</\1>", "", t, flags=re.S)
        tags = " ".join(sorted(set(re.findall(r"<[A-Za-z!][^>]*>", markup))))
        for pat, what in [
            (r"<(img|iframe|object|embed|link|form|base|audio|video|source|frame|applet|svg|math)\b", "element"),
            (r'\s(src|srcset|action|formaction|poster|background|ping|style)\s*=', "attribute"),
            (r"\son[a-z]+\s*=", "event handler"),
            (r'href="\s*(?!\.\./|[A-Za-z0-9_.%-]+\.html|#|mod/|req/|target/|diff/)', "link out of the catalog"),
            (r"javascript:", "script address"),
        ]:
            m = re.search(pat, tags, re.I)
            if m:
                bad.append(f"{rel}: forbidden {what}: {tags[max(0, m.start() - 40):m.end() + 40]!r}")
        scripts = re.findall(r"<script>(.*?)</script>", t, re.S)
        styles = re.findall(r"<style>(.*?)</style>", t, re.S)
        if len(re.findall(r"<script", t)) != 1 or len(scripts) != 1 or len(re.findall(r"<style", t)) != 1 or len(styles) != 1:
            bad.append(f"{rel}: not exactly one inline script and one inline style")
            continue
        csp = re.search(r'Content-Security-Policy" content="([^"]*)"', t)
        import base64
        want = lambda s: "'sha256-" + base64.b64encode(hashlib.sha256(s.encode("utf-8")).digest()).decode() + "'"
        if not csp or "default-src 'none'" not in csp.group(1) or want(scripts[0]) not in csp.group(1) or want(styles[0]) not in csp.group(1):
            bad.append(f"{rel}: content-security policy does not name exactly this script and style")
    broken = 0
    for rel, h in links:
        target, _, frag = h.partition("#")
        dest = rel if target == "" else os.path.normpath(os.path.join(os.path.dirname(rel), target)).replace("\\", "/")
        if dest not in pages or (frag and frag not in ids[dest]):
            broken += 1
            if broken <= 10:
                bad.append(f"{rel}: link {h!r} leads nowhere")
    print(f"pages {len(pages)}, links {len(links)}, broken links {broken}")
    print(f"declaration cards {decls}, complete forms {full}, requirement pages {sum(1 for k in pages if k.startswith('req/'))}")
    if len(sys.argv) > 2:
        other = files(sys.argv[2])
        h = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
        same = set(fs) == set(other) and all(h(fs[k]) == h(other[k]) for k in fs)
        print(f"second run identical: {same} ({len(fs)} files)")
        if not same:
            bad.append("the two runs differ")
    for b in bad:
        print("FAIL", b)
    print("CHECK", "FAILED" if bad else "PASSED")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

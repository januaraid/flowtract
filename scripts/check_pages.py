"""Says which cited section of the BigQuery documentation changed or is gone since it was read. Run by hand; needs the network.

    python scripts/check_pages.py                      fetches every cited page and compares it with scripts/pages.tsv
    python scripts/check_pages.py --only <page>        one page (may be repeated)
    python scripts/check_pages.py --read <page[#section]> ...   records sections as read today; `all` for every cited one

The rules about BigQuery name the pages they rest on (`Flowtract.Ground`, formal/Flowtract/GoogleSql/Ground.lean). This script collects
those names from the text of the specification. scripts/pages.tsv has a line for each: page, section, the day its text was recorded, and a
hash of its words (no markup, no spaces). It reports a section that changed or is gone, a cited one without a line and a line that nothing
cites, and ends with 1 if there is any. After a report a person or an AI reads the section and the rules that cite it, and only then
records it with --read. Without --read nothing is written.

It is run by hand only. It is no check of a commit, a push or a phase, no workflow and no stage of scripts/checks.py runs it, and making it a permanent
check needs a decision of the owner. A changed page changes no verdict: that a page says what a rule says is judged by
reading. A line says that the words were these on that day, not that somebody compared the rule with them. One page is fetched at a time.
"""
import argparse, datetime, hashlib, html.parser, pathlib, re, sys, time, urllib.error, urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
TABLE = ROOT / "scripts" / "pages.tsv"
BASE = "https://docs.cloud.google.com/bigquery/docs/"
LITERAL = r'"((?:[^"\\]|\\.)*)"'
VOID = {"br", "hr", "img", "input", "meta", "link", "wbr", "source", "col"}


def cited():
    """The names in the text of the specification: {(page, section or ""): files}."""
    found = {}
    for path in sorted((ROOT / "formal" / "Flowtract").rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        names = re.findall(r"\.(?:states|never|named|concluded) " + LITERAL, text)
        # a name with a section is one wherever it stands: some are handed to a function that makes the ground
        names += [s for s in re.findall(LITERAL, text) if re.match(r"[A-Za-z][\w/-]{3,}#[A-Za-z]", s) and not s.startswith("bigquery#")]
        for name in names:
            page, _, section = re.sub(r"\s*\(.*", "", name, flags=re.S).partition("#")
            found.setdefault((page, section.strip()), set()).add(path.relative_to(ROOT).as_posix())
    return found


class Page(html.parser.HTMLParser):
    """The words of the article, with the places of its headings and of the ids in it."""

    def __init__(self, text):
        super().__init__()
        self.words, self.heads, self.ids = [], [], {}
        self.inside = self.done = False
        self.skip = 0
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "h1" and not self.done:
            self.inside = True
        if self.skip:
            self.skip += tag not in VOID
            return
        if not self.inside:
            return
        if "devsite-content-footer" in tag + " " + (a.get("class") or "") or tag == "devsite-page-rating":
            self.inside, self.done = False, True
            return
        if tag in ("script", "style", "devsite-feature-tooltip", "devsite-actions", "devsite-toc", "button"):
            self.skip = 1
            return
        level = int(tag[1]) if re.fullmatch(r"h[1-6]", tag) else 0
        place = (len(self.words), level)
        if level:
            self.heads.append(place)
        for name in (a.get("id"), a.get("name"), a.get("data-text") if level else None):
            if name and (name not in self.ids or level and not self.ids[name][1]):  # a heading goes before an anchor of its name
                self.ids[name] = place

    def handle_endtag(self, tag):
        if self.skip:
            self.skip -= tag not in VOID
        elif tag == "article":
            self.inside, self.done = False, self.inside or self.done

    def handle_data(self, data):
        if self.inside and not self.skip:
            self.words.append(data)

    def hash(self, section):
        """Of the section up to the next heading of its level or above; None if it is not there."""
        first, last = 0, len(self.words)
        if section:
            if section not in self.ids:
                return None
            first, level = self.ids[section]
            last = min((n for n, k in self.heads if n > first and k <= (level or 6)), default=last)
        words = re.sub(r"\s+", "", "".join(self.words[first:last]))
        return hashlib.sha256(words.encode()).hexdigest()[:16] if words else None


def fetch(page):
    """The page, looked for first in the reference of GoogleSQL; None if the site has no such page."""
    for place in ("reference/standard-sql/", ""):
        request = urllib.request.Request(BASE + place + page + "?hl=en", headers={"User-Agent": "documentation-check"})
        time.sleep(1)
        try:
            with urllib.request.urlopen(request, timeout=60) as answer:
                return Page(answer.read().decode("utf-8"))
        except urllib.error.HTTPError as error:
            if error.code != 404:
                raise
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--only", action="append", default=[])
    parser.add_argument("--read", nargs="+", default=[])
    args = parser.parse_args()
    uses = cited()
    lines = [line.split("\t") for line in TABLE.read_text(encoding="utf-8").splitlines()[1:]] if TABLE.exists() else []
    table = {(page, section): (day, value) for page, section, day, value in lines}
    name = lambda key: "#".join(filter(None, key))
    wanted = lambda key: "all" in args.read or name(key) in args.read or key[0] in args.read
    if unknown := [r for r in args.read if r != "all" and not any(r in (name(k), k[0]) for k in uses)]:
        sys.exit(f"cited nowhere: {', '.join(unknown)}")
    only = lambda page: page in args.only if args.only else not args.read or any(wanted(k) for k in uses if k[0] == page)
    problems, today = [], datetime.date.today().isoformat()
    for key in sorted(set(table) - set(uses)):
        if args.read:
            del table[key]
        else:
            problems.append(f"no longer cited: {name(key)}")
    for page in sorted({page for page, _ in uses if only(page)}):
        print(page, file=sys.stderr)
        there = fetch(page)
        for key in sorted(k for k in uses if k[0] == page):
            value = there and there.hash(key[1])
            where = ", ".join(sorted(uses[key]))
            if value is None:
                problems.append(f"gone: {name(key)} (cited in {where})")
            elif wanted(key):
                table[key] = (today, value)
            elif key not in table:
                problems.append(f"not recorded: {name(key)} (cited in {where})")
            elif table[key][1] != value:
                problems.append(f"changed since {table[key][0]}: {name(key)} (cited in {where})")
    if args.read:
        rows = ["page\tsection\trecorded\thash"] + ["\t".join((*key, *table[key])) for key in sorted(table)]
        TABLE.write_text("\n".join(rows) + "\n", encoding="utf-8", newline="\n")
    print("\n".join(problems) or "every section that was looked at is as recorded")
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()

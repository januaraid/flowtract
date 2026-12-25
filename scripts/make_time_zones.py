"""Writes formal/Flowtract/GoogleSql/Core/Builtin/Time/ZoneTable.lean from editions of the tz database.

    python scripts/make_time_zones.py <newest edition> <older edition> ... > ZoneTable.lean

An edition is `<name>=<path>`: a directory of compiled zone files (the `zoneinfo` of the packages tzdata or pytz), or the
archive dateutil-zoneinfo.tar.gz. Nothing is fetched. For developers only; the product never runs this.

What is written for a name is where all editions agree. A name that one of them lacks is left out, and so is `Factory`, which is no place.
The first year stated is 1970, or the first whole year after the last one in which the editions differ; the last one is 2026, or 2025 where
they differ in 2026. Changes that are not at a whole minute, or go to an offset that is none, push the first year on in the same way.
"""
import datetime, io, os, sys, tarfile
from zoneinfo import ZoneInfo

UTC = datetime.timezone.utc
EPOCH = datetime.datetime(1970, 1, 1, tzinfo=UTC)
DAY = 86400
LAST = 2027
# UTC under other names and the areas Etc/GMT±n are defined by a fixed offset: Zone.lean has them.
FIXED = {"UTC", "Etc/UTC", "Asia/Tokyo"} | {p + n for p in ("", "Etc/") for n in ("UCT", "GMT", "GMT0", "GMT+0", "GMT-0", "Greenwich", "Universal", "Zulu")} \
    | {"Etc/GMT-%d" % k for k in range(1, 15)} | {"Etc/GMT+%d" % k for k in range(1, 13)}


def year(y):
    return int((datetime.datetime(y, 1, 1, tzinfo=UTC) - EPOCH).total_seconds())


def files(path):
    found = {}
    if os.path.isdir(path):
        for base, _, names in os.walk(path):
            for n in names:
                p = os.path.join(base, n)
                with open(p, "rb") as f:
                    data = f.read()
                if data[:4] == b"TZif":
                    found[os.path.relpath(p, path).replace(os.sep, "/")] = data
    else:
        with tarfile.open(path) as t:
            for m in t:
                f = None if m.isdir() else t.extractfile(m)
                data = f.read() if f else b""
                if data[:4] == b"TZif":
                    found[m.name[2:] if m.name.startswith("./") else m.name] = data
    return found


def history(data):
    """[(second, offset in seconds)] from 1970 on; the first entry is the offset at the start."""
    zone = ZoneInfo.from_file(io.BytesIO(data))

    def offset(s):
        return int((EPOCH + datetime.timedelta(seconds=s)).astimezone(zone).utcoffset().total_seconds())

    now, out, s, end = offset(0), [], 0, year(LAST)
    out.append((0, now))
    while s < end:
        n = min(s + DAY, end)
        if offset(n) != now:
            a, b = s, n
            while b - a > 1:
                k = (a + b) // 2
                a, b = (k, b) if offset(k) == now else (a, k)
            now = offset(b)
            out.append((b, now))
            s = b
        else:
            s = n
    return out


def at(h, t):
    return [v for s, v in h if s <= t][-1]


def stated(hs):
    """(first year, year after the last, offset at the start, changes) of one name, or None."""
    points = sorted({s for h in hs for s, _ in h if s < year(LAST)}) + [year(LAST)]
    apart = [(a, b) for a, b in zip(points, points[1:]) if len({at(h, a) for h in hs}) > 1]
    stop = LAST
    if any(b > year(LAST - 1) for _, b in apart):
        stop = LAST - 1
    h = hs[0]
    bad = [min(b, year(stop)) for a, b in apart if a < year(stop)]
    bad += [s + 1 for s, v in h if s < year(stop) and (s % 60 or v % 60)]
    bad += [b for (a, v), (b, _) in zip(h, h[1:]) if v % 60]
    start = 1970
    while year(start) < max(bad, default=0):
        start += 1
    if start >= stop:
        return None
    return start, stop, at(h, year(start)), tuple((s, v) for s, v in h if year(start) < s < year(stop))


def main():
    named = [a.split("=", 1) for a in sys.argv[1:]]
    memo, editions = {}, []
    for _, path in named:
        e = files(path)
        for d in e.values():
            if d not in memo:
                memo[d] = history(d)
        editions.append({n: memo[d] for n, d in e.items()})
    rows, left = {}, []
    for n in sorted(editions[0]):
        if n in FIXED or n == "Factory":
            continue
        x = stated([e[n] for e in editions]) if all(n in e for e in editions) else None
        if x is None:
            left.append(n)
        else:
            rows.setdefault(x, []).append(n)
    print(HEAD.format(editions=", ".join(n for n, _ in named), left=", ".join(left)))
    out = []
    for (start, stop, first, changes), names in rows.items():
        code = "".join("%03x%07x" % (v // 60 + 2048, s // 60) for s, v in reversed(changes))
        out.append("  ⟨[%s], %d, %d, %d, 0x%s⟩" % (
            ", ".join('("%s", 0x%s)' % (n, n.encode().hex()) for n in names), start, stop, first // 60, code or "0"))
    print("def zoneRows : List ZoneRow := [\n" + ",\n".join(out) + "]\n\nend Flowtract.GoogleSql.Core")
    print(len(rows), sum(map(len, rows.values())), sum(len(k[3]) for k in rows), file=sys.stderr)


HEAD = """import Flowtract.GoogleSql.Core.Builtin.Time.ZoneRow

/-!
# Flowtract.GoogleSql.Core.Builtin.Time.ZoneTable — the clocks of the named time zones

Written by scripts/make_time_zones.py from the editions {editions} of the tz database, which is in the public domain. Do not change it
by hand. Stated is only what all these editions agree on. What a row means: `ZoneRow`.

Left out, because an edition lacks the name or the editions differ until the last year: {left}.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 名前のあるタイムゾーンの、UTC との差の移り変わり。同じ移り変わりの名前は、1 つの行にまとめる。 -/"""

if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    main()

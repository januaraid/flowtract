"""Compares the answers to the limit requests (make_limit_requests.py) with expected-limits.tsv.

expected-limits.tsv lists only the requests that are far below the limits of the self-test's settings; for those
the answer must be the committed one on every operating system and CPU. Every other line of the table is printed
and not judged: where a deep statement exhausts the stack depends on the CPU architecture, and such a trap is a
failure of the tool, never an answer.

usage: check_limits.py <table printed by `ft-analyzer-selftest <module> hash <requests>`> <expected-limits.tsv>
exit code 1 if a listed request has another answer or is missing.
"""
import sys


def table(path):
    rows = {}
    for line in open(path, encoding="utf-8").read().splitlines():
        if line.strip():
            name, kind, digest = line.split("\t")
            rows[name] = (kind, digest)
    return rows


def main(got_path, want_path):
    got, want = table(got_path), table(want_path)
    bad = 0
    for name in sorted(set(got) | set(want)):
        g = got.get(name)
        if name in want:
            ok = g == want[name]
            bad += not ok
            print("%-22s %-14s %s" % (name, g[0] if g else "(missing)", "equal to the expected answer" if ok else "DIFFERENT from the expected answer"))
        else:
            print("%-22s %-14s %s  (not judged)" % (name, g[0], g[1][:16]))
    print("judged: %d, different: %d, not judged: %d" % (len(want), bad, len(set(got) - set(want))))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))

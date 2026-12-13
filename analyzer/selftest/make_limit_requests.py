"""Requests for the run-time limits of the analyzer module: deep and large statements.

Uses the settings (features, tables) of selftest.json and the request builder of make_requests.py, and replaces
the cases by generated ones. Nothing here is a product setting.

Which of these a given machine answers and which make it trap (stack) is NOT the same everywhere: the native
stack a WebAssembly frame takes depends on the CPU architecture. expected-limits.tsv therefore lists only the
cases far below the limits; the others are printed for information.

usage: make_limit_requests.py <out dir>
"""
import json
import os
import sys


def cases():
    out = []
    for n in (100, 300, 1000, 2000, 3000, 5000, 10000, 30000):
        out.append(("sum_%05d" % n, "SELECT " + " + ".join(["amount"] * n) + " FROM shop.orders"))
    for n in (50, 100, 200, 300, 500, 1000, 2000, 5000):
        out.append(("paren_%05d" % n, "SELECT " + "(" * n + "amount" + ")" * n + " FROM shop.orders"))
    for n in (10, 20, 50, 100, 200, 500):
        out.append(("subquery_%05d" % n, "SELECT order_id FROM " + "(SELECT order_id FROM " * n + "shop.orders" + ")" * n))
    for n in (10, 50, 100, 200, 500, 1000):
        out.append(("call_%05d" % n, "SELECT " + "ABS(" * n + "amount" + ")" * n + " FROM shop.orders"))
    for n in (10, 50, 100, 200, 500):
        out.append(("case_%05d" % n, "SELECT " + "CASE WHEN amount > 0 THEN " * n + "amount" + " ELSE 0 END" * n + " FROM shop.orders"))
    for n in (100, 1000, 10000, 100000):
        out.append(("in_list_%06d" % n, "SELECT order_id FROM shop.orders WHERE order_id IN (" + ", ".join(str(i) for i in range(n)) + ")"))
    for n in (100, 1000, 10000):
        out.append(("columns_%05d" % n, "SELECT " + ", ".join("amount + %d AS c%d" % (i, i) for i in range(n)) + " FROM shop.orders"))
    for n in (10, 100, 1000):
        out.append(("union_%05d" % n, " UNION ALL ".join(["SELECT order_id FROM shop.orders"] * n)))
    for n in (10, 100, 500):
        out.append(("with_%05d" % n, "WITH " + ", ".join("t%d AS (SELECT order_id FROM %s)" % (i, "shop.orders" if i == 0 else "t%d" % (i - 1)) for i in range(n)) + " SELECT order_id FROM t%d" % (n - 1)))
    for n in (1000, 1000000, 8000000):
        out.append(("string_%07d" % n, "SELECT '" + "a" * n + "'"))
    return [{"id": i, "sql": s} for i, s in out]


def main(out):
    selftest_dir = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, selftest_dir)
    import make_requests  # noqa: E402
    spec = json.load(open(os.path.join(selftest_dir, "selftest.json"), encoding="utf-8"))
    os.makedirs(out, exist_ok=True)
    generated = cases()
    for case in generated:
        open(os.path.join(out, case["id"] + ".request.pb"), "wb").write(make_requests.request(spec, case))
    print("requests written: %d" % len(generated))


if __name__ == "__main__":
    main(sys.argv[1])

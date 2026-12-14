#!/usr/bin/env python3
"""Generate cases/cases.json: the statements of the E3 comparison of AND / OR and of views with real BigQuery,
together with what the formal model permits for each single-query case.

usage: python build_cases.py <bigquery-e3 dir>

Deterministic; connects to nothing. A development-time aid, not product code.

The "model" part is a HAND-WRITTEN enumeration of `Conn.Out` (formal/Flowtract/Sql/CoreFns.lean) and of
`Query.RowSem` / `Query.RowErr` / `Query.Fails` (formal/Flowtract/Sql/Source.lean) as they are at the commit
this directory was written against. It is not the Lean proposition itself, and nothing proves that the two agree.
All names are fictional (project flowtract-fixture, dataset ft_e3).
"""
import itertools
import json
import os
import sys

FIX = "`flowtract-fixture.ft_e3.%s`"
MIN = -9223372036854775808
T, F, N, E = "T", "F", "N", "E"
PV = {"t": True, "f": False, "n": None}
YV = {"t": 1, "f": 2, "n": None}

# ---------------------------------------------------------------- tables
BASE = []
_i = 2
for pk in "tfn":
    for x in (1, 2, None):
        BASE.append({"id": _i, "p": PV[pk], "y": YV[pk], "x": x, "z": 1})
        _i += 1
TABLES = {"vals": BASE}
for pk in "tfn":
    first = {"id": 1, "p": PV[pk], "y": YV[pk], "x": MIN, "z": 1}
    TABLES["only_" + pk] = [first]
    TABLES["mix_" + pk] = [first] + BASE
_ee = {"id": 1, "p": True, "y": 1, "x": MIN, "z": MIN}
TABLES["ee_only"] = [_ee]
TABLES["ee_mix"] = [_ee] + BASE
COLUMNS = [["id", "INT64"], ["p", "BOOL"], ["y", "INT64"], ["x", "INT64"], ["z", "INT64"]]

# ---------------------------------------------------------------- expressions
# ("col", name) BOOL column | ("lit", T/F/N) | ("abs1", col) ABS(col) = 1 | ("addlt", col) col + col < 0
# ("cmp", op, col, k) | ("and", a, b) | ("or", a, b) | ("not", a) | ("isnull", a) | ("abs", col) INT64 value
# ("litabs",) ABS(<least INT64>) = 1 written with literals only


def sql(e):
    k = e[0]
    if k == "col":
        return e[1]
    if k == "lit":
        return {T: "TRUE", F: "FALSE", N: "NULL"}[e[1]]
    if k == "abs1":
        return "ABS(%s) = 1" % e[1]
    if k == "abs":
        return "ABS(%s)" % e[1]
    if k == "addlt":
        return "%s + %s < 0" % (e[1], e[1])
    if k == "litabs":
        return "ABS(%d) = 1" % MIN
    if k == "cmp":
        return "%s %s %d" % (e[2], e[1], e[3])
    if k in ("and", "or"):
        return "(%s) %s (%s)" % (sql(e[1]), k.upper(), sql(e[2]))
    if k == "not":
        return "NOT (%s)" % sql(e[1])
    if k == "isnull":
        return "(%s) IS NULL" % sql(e[1])
    raise ValueError(e)


def b3(v):
    return N if v is None else (T if v else F)


# Which rule `conn` enumerates. "current": `Conn.Out` as it is (NULL next to an error may give NULL, for AND and OR).
# Two narrower rules, computed only to see which observations they would forbid:
# "and_only": the freedom next to NULL for AND only; "before_e2": no freedom next to NULL (the rule before E2).
MODE = "current"


def conn(k, a, b):
    """Hand-written `Conn.Out`: the permitted results for operand results a, b in {T, F, N, E}."""
    absorbing = F if k == "and" else T
    out = set()
    if a == E or b == E:
        out.add(E)
    if a == absorbing or b == absorbing:
        out.add(absorbing)
    if ((a == E and b == N) or (a == N and b == E)) and (MODE == "current" or (MODE == "and_only" and k == "and")):
        out.add(N)
    if a != E and b != E:
        if a == absorbing or b == absorbing:
            out.add(absorbing)
        elif a == N or b == N:
            out.add(N)
        else:
            out.add(T if k == "and" else F)
    return out


def ev(e, r):
    """Set of permitted results of a BOOL expression (or of ("abs", col): a number, None or E)."""
    k = e[0]
    if k == "col":
        return {b3(r[e[1]])}
    if k == "lit":
        return {e[1]}
    if k in ("abs1", "addlt", "abs"):
        v = r[e[1]]
        if v is None:
            return {N if k != "abs" else None}
        if k == "abs1":
            return {E} if v == MIN else {b3(abs(v) == 1)}
        if k == "abs":
            return {E} if v == MIN else {abs(v)}
        s = v + v
        return {E} if not (-2 ** 63 <= s < 2 ** 63) else {b3(s < 0)}
    if k == "litabs":
        return {E}
    if k == "cmp":
        v = r[e[2]]
        return {N} if v is None else {b3({">": v > e[3], "<": v < e[3], "=": v == e[3]}[e[1]])}
    if k in ("and", "or"):
        out = set()
        for a in ev(e[1], r):
            for b in ev(e[2], r):
                out |= conn(k, a, b)
        return out
    if k == "not":   # eager
        return {{T: F, F: T, N: N, E: E}[a] for a in ev(e[1], r)}
    if k == "isnull":  # eager, not NULL-strict
        return {E if a == E else b3(a == N) for a in ev(e[1], r)}
    raise ValueError(e)


def out_value(v):
    return {T: True, F: False, N: None}.get(v, v)


def model(table, where, select):
    """Hand-written `srcCore`: may the query succeed, may it fail, and the result tables of the successful runs.
    `select` is a list of (name, expr or None); None stands for the column itself (never an error)."""
    rows = TABLES[table] if table else [{}]
    may_fail = False
    per_row = []
    for r in rows:
        fs = ev(where, r) if where else {T}
        sel = [({r[n]} if e is None else ev(e, r)) for n, e in select]
        if E in fs or any(E in s for s in sel):
            may_fail = True
        choices = []
        if T in fs and all(s - {E} for s in sel):
            for combo in itertools.product(*[sorted(s - {E}, key=repr) for s in sel]):
                choices.append([out_value(v) for v in combo])
        if fs & {F, N}:
            choices.append(None)
        per_row.append(choices)
    may_succeed = all(per_row)
    tables = []
    if may_succeed:
        for combo in itertools.product(*per_row):
            t = [x for x in combo if x is not None]
            if t not in tables:
                tables.append(t)
    return {"may_succeed": may_succeed, "may_fail": may_fail, "success_tables": tables}


CASES = []


def query_case(group, table, where, select, note, ctas=False, fate=None):
    cid = "%s_%03d" % (group, 1 + sum(1 for c in CASES if c["group"] == group))
    sel_sql = ", ".join(n if e is None else "%s AS %s" % (sql(e), n) for n, e in select)
    q = "SELECT %s" % sel_sql
    if table:
        q += " FROM " + FIX % table
    if where:
        q += " WHERE " + sql(where)
    global MODE
    c = {"id": cid, "group": group, "note": note, "table": table, "ctas": ctas, "columns": [n for n, _ in select]}
    for mode, key in (("current", "model"), ("and_only", "model_and_only"), ("before_e2", "model_before_e2")):
        MODE = mode
        c[key] = model(table, where, select)
    MODE = "current"
    if fate:
        c["fate"] = fate
    if ctas:
        out = "out_" + cid.lower()
        c["steps"] = [{"sql": "CREATE OR REPLACE TABLE %s AS %s" % (FIX % out, q), "creates": out},
                      {"sql": "SELECT * FROM %s" % (FIX % out), "rows": True}]
    else:
        c["steps"] = [{"sql": q, "rows": True}]
    CASES.append(c)


ID = [("id", None)]
POP = {"P": lambda pk: ("col", "p"), "Q": lambda pk: ("abs1", "y")}


def pair(k, order, a, err):
    return (k, a, err) if order == "pe" else (k, err, a)


def fate(k, pk):
    """Does the fate of the row in WHERE depend on the failing operand (three-valued logic)?"""
    if k == "and":
        return "independent (row dropped whatever the other operand is)" if pk in "fn" else "dependent"
    return "independent (row kept whatever the other operand is)" if pk == "t" else "dependent"


def ctx_case(group, table, e, ctx, note, f=None):
    if ctx == "W":
        query_case(group, table, e, ID, note + "; WHERE", fate=f)
    elif ctx == "S":
        query_case(group, table, None, ID + [("v", e)], note + "; SELECT list")
    elif ctx == "CW":
        query_case(group, table, e, ID, note + "; WHERE; CREATE TABLE AS", ctas=True, fate=f)
    elif ctx == "CS":
        query_case(group, table, None, ID + [("v", e)], note + "; SELECT list; CREATE TABLE AS", ctas=True)


# G1: one operand from a column (P) or a computed comparison (Q), the other fails on row 1 (ABS of the least INT64)
for k in ("and", "or"):
    for opk in ("P", "Q"):
        for kind in (("only", "mix") if opk == "P" else ("mix",)):
            for pk in "tfn":
                for order in ("pe", "ep"):
                    for ctx in ("W", "S"):
                        ctx_case("G1", "%s_%s" % (kind, pk), pair(k, order, POP[opk](pk), ("abs1", "x")), ctx,
                                 "%s; operand %s is %s on row 1 (%s); error operand %s; %s" % (
                                     k.upper(), opk, pk.upper(), "column p" if opk == "P" else "ABS(y) = 1",
                                     "second" if order == "pe" else "first",
                                     "row 1 is the only row" if kind == "only" else "row 1 among 10 rows"),
                                 fate(k, pk))
# G2: the same with INT64 overflow of + as the error
for k in ("and", "or"):
    for pk in "tfn":
        for order in ("pe", "ep"):
            for ctx in ("W", "S"):
                ctx_case("G2", "mix_" + pk, pair(k, order, ("col", "p"), ("addlt", "x")), ctx,
                         "%s; p is %s on row 1; error operand x + x < 0 %s" % (
                             k.upper(), pk.upper(), "second" if order == "pe" else "first"), fate(k, pk))
# G3: materialized by CREATE TABLE AS
for k in ("and", "or"):
    for pk in "tfn":
        for order in ("pe", "ep"):
            for ctx in ("CW", "CS"):
                ctx_case("G3", "mix_" + pk, pair(k, order, ("col", "p"), ("abs1", "x")), ctx,
                         "%s; p is %s on row 1; error operand %s" % (
                             k.upper(), pk.upper(), "second" if order == "pe" else "first"), fate(k, pk))
# G4: both operands fail on row 1
for k in ("and", "or"):
    for table in ("ee_only", "ee_mix"):
        for ctx in ("W", "S"):
            ctx_case("G4", table, (k, ("abs1", "x"), ("abs1", "z")), ctx, "%s; both operands fail on row 1" % k.upper(),
                     "dependent")
# G5: no error at all: three-valued logic over the nine combinations
for k in ("and", "or"):
    for opk in ("P", "Q"):
        for ctx in ("W", "S"):
            ctx_case("G5", "vals", (k, POP[opk]("t"), ("abs1", "x")), ctx,
                     "%s; no error; nine combinations of TRUE / FALSE / NULL; operand %s" % (k.upper(), opk))
# G6: one operand is a literal, the other fails on row 1 of the table
for k in ("and", "or"):
    for lit in (T, F, N):
        for order in ("pe", "ep"):
            for ctx in ("W", "S"):
                ctx_case("G6", "mix_t", pair(k, order, ("lit", lit), ("abs1", "x")), ctx,
                         "%s; literal %s; error operand from a column %s" % (
                             k.upper(), sql(("lit", lit)), "second" if order == "pe" else "first"),
                         fate(k, lit.lower()))
# G7: both operands are literals (constant folding)
for k in ("and", "or"):
    for lit in (T, F, N):
        for order in ("pe", "ep"):
            e = pair(k, order, ("lit", lit), ("litabs",))
            query_case("G7", None, None, [("v", e)], "%s; literals only, no table; literal %s; SELECT list" % (k.upper(), sql(("lit", lit))))
            query_case("G7", "vals", e, ID, "%s; literals only over a table of 9 rows; literal %s; WHERE" % (k.upper(), sql(("lit", lit))),
                       fate=fate(k, lit.lower()))
# G8: the connective under NOT and under IS NULL
for k in ("and", "or"):
    for pk in "tfn":
        inner = (k, ("col", "p"), ("abs1", "x"))
        ctx_case("G8", "mix_" + pk, ("not", inner), "W", "NOT (p %s error); p is %s on row 1" % (k.upper(), pk.upper()))
        ctx_case("G8", "mix_" + pk, ("not", inner), "S", "NOT (p %s error); p is %s on row 1" % (k.upper(), pk.upper()))
        ctx_case("G8", "mix_" + pk, ("isnull", inner), "W", "(p %s error) IS NULL; p is %s on row 1" % (k.upper(), pk.upper()))
# G9: nested connectives (the product accepts two operands per call only; nesting is how three are written)
A = ("abs1", "x")
P = ("col", "p")
for table, e, note in [
    ("only_t", ("and", ("and", P, A), ("cmp", ">", "id", 1)), "(TRUE AND error) AND FALSE"),
    ("only_t", ("and", ("cmp", ">", "id", 1), ("and", P, A)), "FALSE AND (TRUE AND error)"),
    ("only_t", ("and", ("and", P, A), ("abs1", "x")), "(TRUE AND error) AND error"),
    ("only_f", ("or", ("or", P, A), ("cmp", "=", "id", 1)), "(FALSE OR error) OR TRUE"),
    ("only_f", ("or", ("cmp", "=", "id", 1), ("or", P, A)), "TRUE OR (FALSE OR error)"),
    ("only_n", ("and", ("or", P, A), ("cmp", ">", "id", 1)), "(NULL OR error) AND FALSE"),
    ("only_n", ("or", ("and", P, A), ("cmp", "=", "id", 1)), "(NULL AND error) OR TRUE"),
    ("only_n", ("or", ("and", P, A), ("cmp", ">", "id", 1)), "(NULL AND error) OR FALSE"),
    ("only_n", ("and", ("or", P, A), ("cmp", "=", "id", 1)), "(NULL OR error) AND TRUE"),
    ("only_t", ("and", ("or", P, A), ("abs1", "x")), "(TRUE OR error) AND error"),
    ("only_f", ("or", ("and", P, A), ("abs1", "x")), "(FALSE AND error) OR error"),
    ("only_t", ("and", ("and", P, A), ("lit", N)), "(TRUE AND error) AND NULL literal"),
]:
    ctx_case("G9", table, e, "W", note)
# G10: an error on a row that another part of the query drops
for table, where, select, note in [
    ("mix_t", ("cmp", ">", "id", 1), ID + [("v", ("abs", "x"))], "error in the SELECT list on a row the filter drops (id > 1)"),
    ("mix_f", ("col", "p"), ID + [("v", ("abs", "x"))], "error in the SELECT list on a row the filter drops (p is FALSE)"),
    ("mix_n", ("col", "p"), ID + [("v", ("abs", "x"))], "error in the SELECT list on a row the filter drops (p is NULL)"),
    ("mix_t", ("col", "p"), ID + [("v", ("abs", "x"))], "error in the SELECT list on a row the filter keeps"),
    ("mix_f", ("col", "p"), ID + [("v", ("abs1", "x"))], "error in a BOOL column of the SELECT list on a row the filter drops"),
    ("mix_t", ("abs1", "x"), ID, "the filter itself fails on row 1, no connective"),
    ("only_t", ("cmp", ">", "id", 1), ID + [("v", ("abs", "x"))], "error in the SELECT list on the only row, which the filter drops"),
    ("only_t", None, ID + [("v", ("abs", "x"))], "error in the SELECT list on the only row, no filter"),
]:
    query_case("G10", table, where, select, note)

# G11: the fate of the row does not depend on the failing operand, but no operand next to it is deciding or NULL:
# skipping would need reasoning about the expression as a whole (contradiction, tautology)
X1 = ("abs1", "x")
for table, e, note in [
    ("only_t", ("and", X1, ("not", X1)), "error AND NOT error (never TRUE for any value)"),
    ("mix_t", ("and", X1, ("not", X1)), "error AND NOT error (never TRUE for any value), row 1 among 10"),
    ("only_t", ("or", X1, ("not", X1)), "error OR NOT error (TRUE unless NULL)"),
    ("only_t", ("and", ("and", P, X1), ("not", P)), "(p AND error) AND NOT p, p TRUE"),
    ("only_t", ("and", ("and", P, ("not", P)), X1), "(p AND NOT p) AND error, p TRUE"),
    ("only_t", ("and", X1, ("and", P, ("not", P))), "error AND (p AND NOT p), p TRUE"),
    ("only_f", ("or", ("or", P, ("not", P)), X1), "(p OR NOT p) OR error, p FALSE"),
    ("only_f", ("or", X1, ("or", P, ("not", P))), "error OR (p OR NOT p), p FALSE"),
    ("only_t", ("and", ("cmp", ">", "id", 5), ("and", ("cmp", "<", "id", 3), X1)), "id > 5 AND (id < 3 AND error): row 1 fails id > 5"),
    ("only_t", ("and", ("and", ("cmp", "<", "id", 3), X1), ("cmp", ">", "id", 5)), "(id < 3 AND error) AND id > 5: row 1 fails id > 5"),
]:
    ctx_case("G11", table, e, "W", note)

# ---------------------------------------------------------------- views (a script of steps; no model column)
def n(x):
    return FIX % x


VIEW_STEPS = [
    # (i) creating a view evaluates nothing
    ("V01", "create a view whose query fails on the current data (the only row)", "CREATE OR REPLACE VIEW %s AS SELECT id, ABS(x) AS ax FROM %s" % (n("v_err"), n("only_t")), "view:v_err"),
    ("V02", "read that view", "SELECT id, ax FROM %s" % n("v_err"), None),
    ("V03", "view with a failing SELECT expression on row 1 of 10", "CREATE OR REPLACE VIEW %s AS SELECT id, p, ABS(x) AS ax FROM %s" % (n("v_mix"), n("mix_t")), "view:v_mix"),
    ("V04", "view with a failing filter on row 1 of 10", "CREATE OR REPLACE VIEW %s AS SELECT id, p FROM %s WHERE ABS(x) = 1" % (n("v_filt"), n("mix_t")), "view:v_filt"),
    # contrast: the same queries materialized as tables
    ("V05", "contrast: a TABLE from the query of v_mix", "CREATE OR REPLACE TABLE %s AS SELECT id, p, ABS(x) AS ax FROM %s" % (n("m_mix"), n("mix_t")), "table:m_mix"),
    ("V06", "contrast: a TABLE from the query of v_filt", "CREATE OR REPLACE TABLE %s AS SELECT id, p FROM %s WHERE ABS(x) = 1" % (n("m_filt"), n("mix_t")), "table:m_filt"),
    # (ii) tables created by queries that read the views
    ("V07", "reader needs the failing column on every row", "CREATE OR REPLACE TABLE %s AS SELECT id, ax FROM %s" % (n("r1"), n("v_mix")), "table:r1"),
    ("V08", "reader does not select the failing column", "CREATE OR REPLACE TABLE %s AS SELECT id FROM %s" % (n("r2"), n("v_mix")), "table:r2"),
    ("V09", "rows of V08", "SELECT id FROM %s" % n("r2"), None),
    ("V10", "reader selects the failing column but its WHERE drops the failing row (id > 1)", "CREATE OR REPLACE TABLE %s AS SELECT id, ax FROM %s WHERE id > 1" % (n("r3"), n("v_mix")), "table:r3"),
    ("V11", "rows of V10", "SELECT id, ax FROM %s" % n("r3"), None),
    ("V12", "reader selects the failing column, WHERE drops the failing row by a BOOL column (NOT p)", "CREATE OR REPLACE TABLE %s AS SELECT id, ax FROM %s WHERE NOT p" % (n("r4"), n("v_mix")), "table:r4"),
    ("V13", "rows of V12", "SELECT id, ax FROM %s" % n("r4"), None),
    ("V14", "reader of the view with the failing filter, all rows", "CREATE OR REPLACE TABLE %s AS SELECT id FROM %s" % (n("r5"), n("v_filt")), "table:r5"),
    ("V15", "reader of the view with the failing filter, its own WHERE drops the failing row (id > 1)", "CREATE OR REPLACE TABLE %s AS SELECT id FROM %s WHERE id > 1" % (n("r6"), n("v_filt")), "table:r6"),
    ("V16", "rows of V15", "SELECT id FROM %s" % n("r6"), None),
    ("V17", "the same with NOT p as the reader's WHERE", "CREATE OR REPLACE TABLE %s AS SELECT id FROM %s WHERE NOT p" % (n("r7"), n("v_filt")), "table:r7"),
    ("V18", "rows of V17", "SELECT id FROM %s" % n("r7"), None),
    ("V19", "reader's WHERE is the failing column itself compared, on the kept rows only by id (ax = 1 AND id > 1)", "CREATE OR REPLACE TABLE %s AS SELECT id FROM %s WHERE (id > 1) AND (ax = 1)" % (n("r8"), n("v_mix")), "table:r8"),
    ("V20", "rows of V19", "SELECT id FROM %s" % n("r8"), None),
    # the same shapes written as subqueries in one statement
    ("V21", "subquery: outer query does not select the failing column", "SELECT id FROM (SELECT id, p, ABS(x) AS ax FROM %s)" % n("mix_t"), None),
    ("V22", "subquery: outer WHERE drops the failing row (id > 1)", "SELECT id, ax FROM (SELECT id, p, ABS(x) AS ax FROM %s) WHERE id > 1" % n("mix_t"), None),
    ("V23", "subquery with failing filter: outer WHERE drops the failing row (id > 1)", "SELECT id FROM (SELECT id, p FROM %s WHERE ABS(x) = 1) WHERE id > 1" % n("mix_t"), None),
    ("V24", "subquery with failing filter, no outer WHERE", "SELECT id FROM (SELECT id, p FROM %s WHERE ABS(x) = 1)" % n("mix_t"), None),
    # (iii) the same view read at two states of its source
    ("V25", "source table, state 1", "CREATE OR REPLACE TABLE %s AS SELECT 1 AS id, 1 AS x UNION ALL SELECT 2, 2" % n("src"), "table:src"),
    ("V26", "view over the source", "CREATE OR REPLACE VIEW %s AS SELECT id, ABS(x) = 1 AS v FROM %s" % (n("v_src"), n("src")), "view:v_src"),
    ("V27", "read the view, state 1", "SELECT id, v FROM %s" % n("v_src"), None),
    ("V28", "a table from the view, state 1", "CREATE OR REPLACE TABLE %s AS SELECT id, v FROM %s" % (n("snap"), n("v_src")), "table:snap"),
    ("V29", "source table, state 2 (other rows)", "CREATE OR REPLACE TABLE %s AS SELECT 3 AS id, -1 AS x UNION ALL SELECT 4, CAST(NULL AS INT64) UNION ALL SELECT 5, 7" % n("src"), "table:src"),
    ("V30", "read the view, state 2", "SELECT id, v FROM %s" % n("v_src"), None),
    ("V31", "the table made in state 1, read in state 2", "SELECT id, v FROM %s" % n("snap"), None),
    ("V32", "source table, state 3 (a row on which the view's query fails)", "CREATE OR REPLACE TABLE %s AS SELECT 6 AS id, %d AS x" % (n("src"), MIN), "table:src"),
    ("V33", "read the view, state 3", "SELECT id, v FROM %s" % n("v_src"), None),
    ("V34", "the table made in state 1, read in state 3", "SELECT id, v FROM %s" % n("snap"), None),
    # (iv) a failing view that nothing reads does not disturb other statements
    ("V35", "another table is created while the failing view v_err exists and is not read", "CREATE OR REPLACE TABLE %s AS SELECT id FROM %s WHERE p" % (n("other"), n("vals")), "table:other"),
    ("V36", "rows of V35", "SELECT id FROM %s" % n("other"), None),
    ("V37", "the failing view still fails when read", "SELECT id, ax FROM %s" % n("v_err"), None),
]


def main():
    d = sys.argv[1]
    doc = {"columns": COLUMNS, "tables": TABLES, "cases": CASES,
           "views": [{"id": i, "note": note, "sql": s, "creates": c} for i, note, s, c in VIEW_STEPS]}
    os.makedirs(os.path.join(d, "cases"), exist_ok=True)
    with open(os.path.join(d, "cases", "cases.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(doc, f, indent=1, ensure_ascii=False)
        f.write("\n")
    groups = {}
    for c in CASES:
        groups[c["group"]] = groups.get(c["group"], 0) + 1
    print(groups, "cases", len(CASES), "statements", sum(len(c["steps"]) for c in CASES), "view steps", len(VIEW_STEPS))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""The answers of the product on several operating systems, compared byte by byte.

    python scripts/check_agreement.py <directory> <system> <system> ...

`<directory>/<system>/` holds the eleven answers the check scripts copied with `--answers` on that system. Every one
has to be there and to be the one of the first system. No proof covers that a compiled program answers the same on
every system; agreement of these answers is no proof of it either. Two systems at least: one agrees with itself.
Started by the job `agreement` of .github/workflows/product.yml. Which run and commit the answers are of is the
workflow's statement.
"""
import sys
import time
from pathlib import Path

import check_sections as sections

ANSWERS = ["valid_orders-dataform.json", "valid_orders-dbt.json", "translate-cases.json", "verify-dataform.json", "verify-dbt.json",
           "verify-not-established.json", "counterexample-committed-dataform.json", "counterexample-committed-dbt.json",
           "counterexample-scene3-run-time-error.json", "saved-dataform.json", "saved-dbt.json"]


def main():
    started, args = time.perf_counter(), sys.argv[1:]
    if len(args) < 2:
        print(__doc__)
        return 2
    root, systems, failures, items = Path(args[0]), args[1:], [], 0
    if len(systems) < 2 or len(set(systems)) < len(systems):
        failures.append(f"not two or more different systems: {', '.join(systems)}")
    read = lambda s, n: (root / s / n).read_bytes() if (root / s / n).is_file() else b""  # noqa: E731
    for name in ANSWERS:
        first = read(systems[0], name)
        if not first:
            failures.append(f"{systems[0]}: no answer {name}")
        for s in systems[1:]:
            items += 1
            there = read(s, name)
            if not there:
                failures.append(f"{s}: no answer {name}")
            elif there != first:
                failures.append(f"{name}: {s} differs from {systems[0]}")
    return sections.finish([], items, 0, started, failures)


if __name__ == "__main__":
    sys.exit(main())

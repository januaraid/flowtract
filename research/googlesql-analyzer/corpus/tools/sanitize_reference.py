"""Remove from stored BigQuery messages what depends on the private environment.

usage: python sanitize_reference.py <file> [<file> ...]

bq_reference.py already restores the fictional names and stores no job id, time or byte count.
Two things were still left in the message texts and are removed by this step:

* the position "at [line:column]": it refers to the statement after the mechanical renaming of
  the tables, so it would reveal the length difference between the fictional and the real names;
* the location of the dataset in "... was not found in location XX".

A file is edited in place, line by line, so its formatting does not change:

* in `bigquery/results.json` every line is BigQuery's;
* in a file that mixes BigQuery's messages with those of other tools (a comparison table), only
  lines that carry the key "bigquery_message", or table lines of a Markdown file, are touched.
  The official analyzer writes positions as "[at line:column]", which is a different form and
  refers to the corpus text; it is left as it is.

The step is idempotent. Run it on the output of bq_reference.py before sharing it, then regenerate
the tables that are derived from it (parsers/tools/compare.py, comparison/compare_all.py).
"""
import re
import sys

POSITION = re.compile(r" at \[\d+:\d+\]")
LOCATION = re.compile(r" in location [A-Za-z0-9-]+")


def clean(text):
    return LOCATION.sub("", POSITION.sub("", text))


def main():
    for path in sys.argv[1:]:
        with open(path, encoding="utf-8", newline="") as f:
            lines = f.readlines()
        whole = path.replace("\\", "/").endswith("bigquery/results.json")
        changed = 0
        out = []
        for line in lines:
            new = clean(line) if (whole or '"bigquery_message"' in line or path.endswith(".md")) else line
            changed += new != line
            out.append(new)
        with open(path, "w", encoding="utf-8", newline="") as f:
            f.writelines(out)
        print("%s: %d lines changed" % (path, changed))


if __name__ == "__main__":
    main()

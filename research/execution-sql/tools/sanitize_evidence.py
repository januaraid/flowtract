"""Last sanitisation step of the evidence, applied before anything was committed.

Research aid of the E1.5 investigation; not product code.

    python tools/sanitize_evidence.py <directory> <real-dataset>=<fictional-dataset> ...

The per-framework tools (collect_evidence.py, capture_runner.py, job_history.py) already
replace the project id, job ids, account names and local paths. This script then
  * replaces dataset names (given on the command line; none is hard-coded here),
  * removes times and processed / billed bytes (scalar values and the {low, high, unsigned}
    objects the Dataform CLI prints),
  * replaces request ids,
  * drops the "bytes billed" column of the dbt job-history tables,
  * deletes raw files that are summarised elsewhere (job-history records, dry-run request
    logs, per-case copies of the offline build output).
It rewrites files in place. It is a text filter, not a guarantee: the result was also checked
with a separate scan and by reading.
"""
import os
import re
import sys

DROP = {"jobs-history.json", "graph-builder.json", "stub-build-only.json", "requests-dry-run.jsonl"}
KEYS = ("startTimeMillis|endTimeMillis|total_bytes_processed|total_bytes_billed|lastUpdatedMillis|"
        "totalBytesProcessed|totalBytesBilled|totalSlotMs|total_slot_ms|creationTime|"
        "lastModifiedTime|lastRefreshTime|startTime|endTime")
VALUE = re.compile(r'"(' + KEYS + r')"\s*:\s*("[^"]*"|\{[^{}]*\}|[0-9.eE+-]+|null)', re.S)
ISO = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d+)?Z?")
REQ = re.compile(r'("requestId"\s*:\s*")[^"]*(")')


def main():
    root = sys.argv[1]
    names = dict(a.split("=", 1) for a in sys.argv[2:])
    # a name cut off at the end of a shortened query text: replace prefixes of at least 4 characters
    cut = [(re.compile(re.escape(k[:n]) + r"(?=\s*\|)"), v[: max(1, n - len(k) + len(v))])
           for k, v in names.items() for n in range(len(k) - 1, 3, -1)]
    removed = changed = 0
    for d, _, files in os.walk(root):
        for f in files:
            p = os.path.join(d, f)
            in_evidence = "evidence" in p.replace("\\", "/").split("/")
            if in_evidence and f in DROP:
                os.remove(p)
                removed += 1
                continue
            try:
                s = open(p, "rb").read().decode("utf-8")
            except UnicodeDecodeError:
                continue
            o = s
            for k, v in names.items():
                s = s.replace(k, v)
            if in_evidence:
                for pat, v in cut:
                    s = pat.sub(v, s)
                s = VALUE.sub(r'"\1": "<removed>"', s)
                s = ISO.sub("<time>", s)
                s = REQ.sub(r"\1<request-id>\2", s)
                if "bytes billed" in s:
                    out = []
                    for line in s.split("\n"):
                        if line.startswith("|"):
                            c = line.split("|")
                            if len(c) > 10:
                                del c[9]
                            line = "|".join(c)
                        out.append(line)
                    s = "\n".join(out)
            if s != o:
                open(p, "wb").write(s.encode("utf-8"))
                changed += 1
    print(f"removed {removed} files, rewrote {changed} files")


if __name__ == "__main__":
    main()

"""What the check scripts of this repository share: how a run ends, and sections that run at the same time.

A check script ends by calling `finish`, which prints

    sections: established, instruct
    812 checks, 301 programs started, 1500 s
    CHECK PASSED

with `CHECK FAILED (n):` and the failures in place of the last line when something failed. The line with the number of
checks is printed once, and `CHECK PASSED` only as the very last line of a whole run: an output without it is that of a run
that failed or did not reach its end, whatever was printed before. A run that made no check at all fails, so that an
empty selection cannot look like a pass. scripts/checks.py reads these two lines.

`run_apart` runs each section of a script in a process of its own, up to `jobs` at the same time, and adds up what they
say; a section whose process did not say all of it, or named other sections, is a failure.
"""
import re
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor

COUNT = re.compile(r"^(\d+) checks, (\d+) programs started, (\d+) s", re.M)


def finish(sections, items, launches, started, failures, note=""):
    """The end of a check script. Returns the exit code. `sections`: those that ran to their end (none for a script
    without sections). `started`: the value of `time.perf_counter()` at the start."""
    failures = list(failures)
    if items == 0:
        failures.append("no check was made: a run that checks nothing is no pass")
    if sections:
        print("sections: " + ", ".join(sections))
    print(f"{items} checks, {launches} programs started, {time.perf_counter() - started:.0f} s{note}")
    if failures:
        print(f"CHECK FAILED ({len(failures)}):")
        for f in failures:
            print("  -", f)
    else:
        print("CHECK PASSED")
    sys.stdout.flush()
    return 1 if failures else 0


COUNTED = [0]


def count(n=1):
    """Adds to the number of checks of a script that keeps no count of its own (`recorded`)."""
    COUNTED[0] += n


def recorded(main, items=lambda: COUNTED[0], failures=lambda: []):
    """Runs the `main` of a script without sections and ends as `finish` does. `main` takes no argument and returns the
    exit code; `items` and `failures` give, after it, how many checks were made and what failed. Every program the script
    starts is counted. Wrong use (another code than 0 and 1) ends without a verdict."""
    started, launches, lock = time.perf_counter(), [0], threading.Lock()
    init = subprocess.Popen.__init__

    def counting(self, *args, **options):
        with lock:
            launches[0] += 1
        init(self, *args, **options)

    subprocess.Popen.__init__ = counting
    try:
        code = main()
    finally:
        subprocess.Popen.__init__ = init
    if code not in (0, 1):
        return code
    return finish([], items(), launches[0], started, list(failures()) or (["see above"] if code else []))


def run_apart(script, common, groups, jobs):
    """Runs the script once per group of sections (`--only a,b`), up to `jobs` at the same time, with the arguments
    `common`, and ends as `finish` does. What each prints appears as a whole when it has ended. The groups are started in
    the order given: the longest first keeps the end short."""
    started, failures, ran, items, launches, alone = time.perf_counter(), [], [], 0, 0, 0

    def one(group):
        p = subprocess.run([sys.executable, str(script), *common, "--only", ",".join(group)],
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return group, p.returncode, p.stdout.decode("utf-8", "replace").replace("\r\n", "\n")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for work in [pool.submit(one, g) for g in groups]:
            group, code, said = work.result()
            name = ",".join(group)
            body, end = said.rsplit("\nsections: ", 1) if "\nsections: " in said else (said, "")
            print(f"== {name}")
            print(body.rstrip("\n"), flush=True)
            counted = COUNT.search(end)
            passed = end.endswith("\nCHECK PASSED\n")
            if code not in (0, 1) or not counted or end.split("\n", 1)[0].split(", ") != list(group) or passed != (code == 0):
                failures.append(f"{name}: the run did not reach its end as it should (exit {code})")
                continue
            ran += group
            items, launches, alone = items + int(counted[1]), launches + int(counted[2]), alone + int(counted[3])
            if not passed:
                failures += [f"{name}: {x}" for x in end.split("CHECK FAILED (", 1)[-1].split("\n  - ")[1:]]
    order = [n for g in groups for n in g if n in ran]
    return finish(order, items, launches, started, failures, f" (up to {jobs} at the same time; one after the other {alone} s)")


def number(args, option, default, least=1):
    """Takes `<option> <n>` out of the arguments."""
    if option not in args:
        return default
    at = args.index(option)
    if at + 1 >= len(args) or not args[at + 1].isdigit() or int(args[at + 1]) < least:
        sys.exit(f"{option} needs a number, at least {least}")
    value = int(args[at + 1])
    del args[at:at + 2]
    return value


def flag(args, option):
    """Takes `<option>` out of the arguments; whether it was there."""
    if option not in args:
        return False
    args.remove(option)
    return True

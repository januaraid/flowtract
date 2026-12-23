"""Looks whether a Lean program of the product uses the shared libraries of the Lean toolchain and contains none of
the libraries they bring: a check of the build, not a product function.

flowtract-read, flowtract-translate, flowtract-model and flowtract-verify are linked against the shared libraries of
the Lean toolchain (formal/lakefile.toml). So an archive of Flowtract contains neither the Lean runtime nor GMP,
mimalloc, libuv and CaDiCaL, and the notices of those are not shipped (distribution/THIRD-PARTY-NOTICES.md). A change of
the lakefile, of lake or of the toolchain could bring them back without any change of the programs themselves.

    python scripts/check_lean_programs.py <executable> ...
        exit 0: every file names the shared library `libleanshared` and contains no name of those libraries;
        exit 1: a file does not (each count is printed); exit 2: wrong use.

    python scripts/check_lean_programs.py --present <library of the toolchain> ...
        the positive control: exit 0 if every marker occurs in at least one of the files named. Run on the shared
        libraries of the toolchain (or on a program linked statically), it shows that the search can see them.

It searches the bytes for names of functions and messages, and is not a proof: a library without any of these texts
would not be found. The size of a program is a second sign (about 2 to 16 MB, against 100 to 250 MB).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_sections as sections  # noqa: E402

SHARED = b"libleanshared"
# GMP: the prefix of its internal functions; mimalloc, libuv and CaDiCaL: words of their messages
MARKERS = (b"__gmp", b"mimalloc: ", b"uv_loop", b"CaDiCaL")


def problems(data):
    """What is wrong with the bytes of a Lean program, as texts."""
    found = ["does not name " + SHARED.decode() + ": it is not linked against the shared libraries of the Lean toolchain"] if SHARED not in data else []
    return found + [f"contains {m.decode().strip(': ')!r} ({data.count(m)} place(s)): a library of the Lean toolchain is linked into it" for m in MARKERS if m in data]


def main(args):
    present = args[:1] == ["--present"]
    files = args[1:] if present else args
    if not files or any(f.startswith("--") for f in files):
        print(__doc__)
        return 2
    seen, bad = set(), 0
    for path in files:
        sections.count()
        with open(path, "rb") as f:
            data = f.read()
        if present:
            seen |= {m for m in MARKERS if m in data}
            continue
        wrong = problems(data)
        bad += bool(wrong)
        print(f"{path} ({len(data)} bytes): " + ("; ".join(wrong) or "shared libraries of the toolchain, none of " + ", ".join(m.decode().strip(": ") for m in MARKERS)))
    if present:
        missing = [m.decode() for m in MARKERS if m not in seen]
        print("FAIL: not found in the files named: " + ", ".join(missing) if missing else "ok: every marker is found in the files named")
        return 1 if missing else 0
    print(f"FAIL: {bad} of {len(files)} file(s)" if bad else f"ok: {len(files)} Lean program(s) without GMP (a search for text, not a proof)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(sections.recorded(lambda: main(sys.argv[1:])))

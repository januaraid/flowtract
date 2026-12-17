#!/usr/bin/env python3
"""No path of the build machine in a built executable.

Two uses, with one notion of "a path of the build machine":

  python scripts/check_no_local_paths.py --flags
      prints the value for the environment variable CARGO_ENCODED_RUSTFLAGS of a release build
      (the flags are separated by the character 0x1f, so that a path with a space stays one flag):
      the workspace directory, the Cargo home and the rustup home are remapped to the fixed names
      ".", "cargo" and "rustup" (rustc --remap-path-prefix), and with the Microsoft linker the
      executable names its debug file without a directory (/PDBALTPATH:%_PDB%). Use, in a POSIX shell
      at the root of the repository:

          export CARGO_ENCODED_RUSTFLAGS="$(python scripts/check_no_local_paths.py --flags)"
          cargo build --release

      CARGO_ENCODED_RUSTFLAGS replaces RUSTFLAGS and the rustflags of a Cargo configuration file.

  python scripts/check_no_local_paths.py [--allow-after-home <continuation>]... <executable> ...
      fails (exit code 1) if one of the files contains the home directory of the current user, the
      Cargo home, the rustup home or the workspace directory, as UTF-8 or as UTF-16LE, written with
      "/" or with "\\", in any letter case. Exit code 2: wrong use, or a file that cannot be read.

      --allow-after-home <continuation> (may be repeated; for the Lean executables only): an occurrence
      of the HOME DIRECTORY that is followed by a separator and this text is counted and printed, and is
      not a failure. Reason: an executable that Lean links contains, from the static libraries of the
      Lean distribution, source paths of the machines the Lean project built that distribution on
      (".../work/lean4/lean4/src/runtime/io.cpp", ".../work/lean-llvm/lean-llvm/llvm-project/libcxxabi/...").
      Those machines are hosted runners of GitHub, whose home directory is the one of the runner that
      builds Flowtract, so the home directory of the current user is found in them although nothing of
      this build is. The continuations to allow are LEAN_DISTRIBUTION_PATHS below ("work/lean4/",
      "work/lean-llvm/"). Every other occurrence of the home directory stays a failure, and so does
      every occurrence of the workspace directory (".../work/flowtract/..."), of the Cargo home and of
      the rustup home, with or without the option. An occurrence in UTF-16LE is never allowed.

This is a check of the build of this repository, not a function of the product. It reads the files
named and the environment, starts nothing and connects to nothing. What it does not show: that a file
is free of every trace of the machine (a user name alone, a host name, a path outside the directories
above are not looked for).
"""

import os
import sys
from pathlib import Path

WORKSPACE = Path(__file__).resolve().parent.parent
HOME = "the home directory of the current user"
# What follows the home directory of a hosted runner in the source paths that the static libraries of the
# Lean distribution carry (the repositories leanprover/lean4 and leanprover/lean-llvm, built by their own
# workflows). The value to give to --allow-after-home for the executables Lean links, and to nothing else.
LEAN_DISTRIBUTION_PATHS = ("work/lean4/", "work/lean-llvm/")


def native(path):
    """The path as the operating system writes it, without a trailing separator."""
    return os.path.normpath(str(path))


def cargo_home():
    return native(os.environ.get("CARGO_HOME") or Path.home() / ".cargo")


def rustup_home():
    return native(os.environ.get("RUSTUP_HOME") or Path.home() / ".rustup")


def flags():
    out = []
    # the longest prefix is given last: rustc applies the last matching one
    pairs = [(native(WORKSPACE), "."), (cargo_home(), "cargo"), (rustup_home(), "rustup")]
    for prefix, name in sorted(pairs, key=lambda p: len(p[0])):
        out.append(f"--remap-path-prefix={prefix}={name}")
    if os.name == "nt":
        # the executable records where its debug file was written; with this, the file name only.
        # A linker other than Microsoft's (a GNU toolchain on Windows) does not know the option:
        # this repository is built with the MSVC toolchain on Windows.
        out.append("-Clink-arg=/PDBALTPATH:%_PDB%")
        # without this the linker writes the time of the link (four times) and a random identifier of the
        # debug file into every executable, so that no two links of the same objects give the same bytes;
        # with it both are computed from the content (analyzer/README.md, "The same executable again")
        out.append("-Clink-arg=/Brepro")
    return "\x1f".join(out)


def needles():
    """What must not occur: (description, lower-case bytes)."""
    places = {
        HOME: native(Path.home()),
        "the Cargo home": cargo_home(),
        "the rustup home": rustup_home(),
        "the workspace directory": native(WORKSPACE),
    }
    out = []
    for what, place in places.items():
        spellings = {place, place.replace("\\", "/"), place.replace("/", "\\")}
        if os.name == "nt":
            # a drive path as a POSIX shell of Windows writes it: C:\x -> /c/x
            drive, rest = os.path.splitdrive(place)
            if len(drive) == 2 and drive[1] == ":":
                spellings.add("/" + drive[0] + rest.replace("\\", "/"))
        for text in spellings:
            # a place as short as "/" or "C:\" says nothing
            if len(text.strip("\\/")) < 4:
                continue
            for encoding in ("utf-8", "utf-16-le"):
                out.append((f"{what} ({encoding}, written {'with /' if '/' in text else 'with a backslash'})", text.lower().encode(encoding)))
    return out


def lower_ascii(data):
    return data.translate(bytes(range(256)).replace(bytes(range(65, 91)), bytes(range(97, 123))))


def occurrences(folded, needle, allowed=()):
    """Where the needle (lower-case bytes) occurs in the folded data: (places that are failures, number of
    allowed places per continuation). A place is allowed when a separator and one of the continuations
    (UTF-8 text, written with /) follow it; with no continuation given every place is a failure."""
    bad, counted = [], {}
    at = folded.find(needle)
    while at >= 0:
        end = at + len(needle)
        after = folded[end:end + 1]
        rest = folded[end + 1:end + 1 + max((len(a) for a in allowed), default=0)].replace(b"\\", b"/")
        hit = next((a for a in allowed if after in (b"/", b"\\") and rest.startswith(a.lower().encode("utf-8"))), None)
        if hit is None:
            bad.append(at)
        else:
            counted[hit] = counted.get(hit, 0) + 1
        at = folded.find(needle, at + 1)
    return bad, counted


def main(argv):
    if argv == ["--flags"]:
        sys.stdout.write(flags())
        return 0
    allowed = []
    while len(argv) >= 2 and argv[0] == "--allow-after-home":
        if not argv[1].strip("/\\") or argv[1].startswith(("/", "\\")):
            sys.stderr.write("--allow-after-home: a continuation such as work/lean4/ is needed\n")
            return 2
        allowed.append(argv[1])
        argv = argv[2:]
    if not argv or any(a.startswith("--") for a in argv):
        sys.stderr.write("usage: check_no_local_paths.py --flags | check_no_local_paths.py [--allow-after-home <continuation>]... <executable> ...\n")
        return 2
    wanted = needles()
    if not wanted:
        sys.stderr.write("no directory of this machine is long enough to be looked for: nothing was checked\n")
        return 2
    bad = 0
    for name in argv:
        try:
            data = Path(name).read_bytes()
        except OSError as e:
            sys.stderr.write(f"{name}: cannot be read: {e.strerror}\n")
            return 2
        # ASCII letters only are folded (in UTF-16LE the high byte 0 is untouched); a path with other
        # letters is found in the letter case of the file system
        folded = lower_ascii(data)
        found, passed = [], {}
        for what, needle in wanted:
            needle = lower_ascii(needle)
            # only the home directory, and only as UTF-8, can have an allowed continuation
            places, counted = occurrences(folded, needle, allowed if what.startswith(HOME + " (utf-8") else ())
            for continuation, number in counted.items():
                passed[continuation] = passed.get(continuation, 0) + number
            if places:
                # the first place in the file and what surrounds it, without printing the path itself twice
                at = places[0]
                context = data[max(0, at - 16): at + len(needle) + 48]
                shown = "".join(chr(b) if 32 <= b < 127 else "." for b in context)
                found.append(f"  {what} at byte {at} ({len(places)} place(s)): ...{shown}...")
        note = "".join(f"; {number} place(s) where the home directory is followed by {continuation} "
                       "(a path of the build machines of the Lean distribution: allowed)" for continuation, number in sorted(passed.items()))
        if found:
            bad += 1
            print(f"FAIL {name}: contains a path of this machine ({len(data)} bytes){note}")
            print("\n".join(found))
        else:
            print(f"ok   {name}: no path of this machine ({len(data)} bytes, {len(wanted)} spellings looked for){note}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

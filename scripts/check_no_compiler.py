"""Looks whether an executable contains the WebAssembly compiler: a check of the build, not a product function.

The product runs the analyzer module as machine code that was compiled when the executable was built
(crates/flowtract-analyzer/build.rs), and it is built without the compiler: an executable of the product must
not be able to compile a module at run time. Cargo unifies the features of a crate over everything one
invocation builds, so an executable can get the compiler without any change of its own sources (`cargo test`
once rebuilt the executables with it, because the tests of a crate of the workspace switched the feature on).
This script is run on the very executables the check scripts use, after the last cargo invocation that could
have rebuilt them, and on the executables of a distribution.

What it does: it searches the bytes of each file for the names of the two crates that are the compiler,
`cranelift-codegen` (the code generator) and `regalloc2` (its register allocator). Rust embeds the path of a
source file in every panic message, and both crates contain many; with the path remapping of
scripts/check_no_local_paths.py the registry directory is renamed, the crate directory `<name>-<version>` is
kept.

    python scripts/check_no_compiler.py <executable> ...
        exit 0: none of the files contains a marker; exit 1: at least one does (each count is printed)

    python scripts/check_no_compiler.py --present <glob>
        the positive control: exit 0 if at least one file the pattern matches contains BOTH markers, exit 1
        otherwise. Run on an executable that is known to contain the compiler (the test program of
        crates/flowtract-analyzer-compile-tests), it shows that the search can see the compiler in an
        executable built by this toolchain on this system.

It is a search for text, not a proof: an executable stripped of every panic message of the compiler, or a
compiler under other crate names, would not be found. The positive control narrows that for the build at hand;
the size of the executable is a second, independent sign (the compiler adds about 10 MB).
"""
import glob
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_sections as sections  # noqa: E402

MARKERS = (b"cranelift-codegen", b"regalloc2")


def counts(path):
    sections.count()
    with open(path, "rb") as f:
        data = f.read()
    return {m.decode(): data.count(m) for m in MARKERS}, len(data)


def main(args):
    if len(args) == 2 and args[0] == "--present":
        seen = False
        for path in sorted(glob.glob(args[1])):
            found, size = counts(path)
            print("%s (%d bytes): %s" % (path, size, ", ".join("%s x%d" % kv for kv in found.items())))
            seen = seen or all(found.values())
        if not seen:
            print("FAIL: no file matching %s contains the markers of the compiler; the search cannot be relied on here" % args[1])
            return 1
        print("ok: the markers of the compiler are found in an executable that contains it")
        return 0
    if not args or any(a.startswith("--") for a in args):
        print(__doc__)
        return 2
    bad = 0
    for path in args:
        found, size = counts(path)
        print("%s (%d bytes): %s" % (path, size, ", ".join("%s x%d" % kv for kv in found.items())))
        if any(found.values()):
            bad += 1
    if bad:
        print("FAIL: %d of %d file(s) contain names of the WebAssembly compiler" % (bad, len(args)))
        return 1
    print("ok: no name of the WebAssembly compiler in %d file(s) (a search for text, not a proof)" % len(args))
    return 0


if __name__ == "__main__":
    sys.exit(sections.recorded(lambda: main(sys.argv[1:])))

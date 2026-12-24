#!/usr/bin/env python3
"""The contracts of `flowtract init`, `upgrade` and `setup` that no theorem reaches (no proof).

    python scripts/check_setup.py <flowtract-dev executable> <flowtract-translate executable>

Run when crates/flowtract-cli/src/setup.rs, provision.rs or toolchain.rs changes. What the operations do in which case is
decided by `Flowtract.Setup` and `Flowtract.Provision` and is not repeated here. Looked at is what the shell does with files:

* init, upgrade: the files of the answer are written and nothing else, and nothing is replaced;
* setup: a plan writes nothing; what setup did not make is kept, a link and the archive of the user among it; an archive with
  another SHA-256 is not unpacked; what an interrupted run left is cleared; a second run at the same time does nothing; a
  toolchain that does not start is not called ready.

Nothing is fetched: every run of `setup` that could begin is given a small file as its archive, whose SHA-256 is wrong, so
that it ends before the unpacking. That a right archive is unpacked and works is shown by scripts/release_smoke.py. The
programs run in an environment without elan and without Lean on PATH, except `flowtract-translate`, which finds the
toolchain as usual. The last lines are those of scripts/check_sections.py. Standard library only.
"""
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as sections  # noqa: E402

EXE = ".exe" if os.name == "nt" else ""
TOOLCHAIN = (Path(__file__).resolve().parent.parent / "formal" / "lean-toolchain").read_text(encoding="utf-8").strip()
MARK = ".made-by-flowtract-setup"
FAILURES = []


def text(b):
    return b.decode("utf-8", "replace")


def check(ok, what):
    sections.count()
    print(("  ok   " if ok else "  FAIL ") + what)
    if not ok:
        FAILURES.append(what)


def check_init_upgrade(r):
    """init and upgrade (E6): the shell carries `Flowtract.Setup`. What is checked here is what no proof
    covers: that the shell looks at the real directory, writes the files of the answer there and nothing
    else, and replaces nothing — not what the files contain."""
    translator = str(r.translator)

    def run(operation, *args):
        p = subprocess.run([str(r.dev), operation, "--translator", translator, *[str(a) for a in args]],
                           capture_output=True, stdin=subprocess.DEVNULL, timeout=600)
        return p.returncode, p.stdout, p.stderr

    def tree(d):
        return {q.relative_to(d).as_posix(): q.read_bytes() for q in sorted(Path(d).rglob("*")) if q.is_file()}

    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "new"
        code, _, err = run("init", "--out", out, "--name", "Shop")
        first = tree(out)
        check(code == 0 and "lakefile.toml" in first and "Shop/Requirements.lean" in first,
              f"init writes a new project into an empty place (it ended with {code}, wrote {sorted(first)}: {text(err)[:200]})")
        (out / "Shop" / "Requirements.lean").write_bytes(b"-- the user's own text\n")
        before = tree(out)
        code, _, err = run("init", "--out", out, "--name", "Shop")
        check(code == 3 and tree(out) == before,
              f"init over an existing project ends with 3 and changes nothing (it ended with {code}: {text(err)[:200]})")
        code, _, _ = run("init", "--out", out, "--name", "lower")
        check(code == 2 and tree(out) == before, f"init with a module name that is not one ends with 2 (it ended with {code})")
        code, _, _ = run("init", "--out", Path(tmp) / "dev", "--name", "Con")
        check(code == 2 and not (Path(tmp) / "dev").exists(), f"init with a name Windows reserves for a device ends with 2 (it ended with {code})")
        lake_project = Path(tmp) / "lake"
        lake_project.mkdir()
        (lake_project / "lake-manifest.json").write_bytes(b"{}\n")
        code, _, _ = run("init", "--out", lake_project)
        check(code == 3 and tree(lake_project) == {"lake-manifest.json": b"{}\n"},
              f"init into a directory with a lake-manifest.json ends with 3 and writes nothing (it ended with {code})")
        old = ('name = "A"\r\n\r\n[[require]]\r\nname = "mathlib"\r\nrev = "v4.36.0"\r\n\r\n[[require]]\r\n'
               'name = "flowtract-formal"\r\ngit = "https://github.com/januaraid/flowtract"\r\nrev = "v0.1.0-dev.2"\r\nsubDir = "formal"\r\n')
        proj = Path(tmp) / "old"
        proj.mkdir()
        (proj / "lakefile.toml").write_bytes(old.encode())
        (proj / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.35.0\n")
        before = tree(proj)
        code, _, err = run("upgrade", "--release-tag", "v0.1.0-dev.9", "--project", proj)
        check(code == 0 and tree(proj) == before,
              f"upgrade without --apply yes ends with 0 and changes nothing (it ended with {code}: {text(err)[:200]})")
        code, _, err = run("upgrade", "--release-tag", "v0.1.0-dev.9", "--project", proj, "--apply", "yes")
        after = tree(proj)
        lines_before, lines_after = before["lakefile.toml"].split(b"\n"), after["lakefile.toml"].split(b"\n")
        changed = [l for l in lines_before if l not in lines_after]
        check(code == 0 and sorted(after) == sorted(before)
              and changed == [b'rev = "v0.1.0-dev.2"\r', b'subDir = "formal"\r']
              and b'rev = "lean-v0.1.0-dev.9"\r' in lines_after and after["lean-toolchain"] != before["lean-toolchain"],
              f"upgrade --apply yes changes only the rev and subDir lines of the formal package and lean-toolchain, keeping the line ends (it ended with {code}, lines gone: {changed}: {text(err)[:200]})")
        code, _, _ = run("upgrade", "--project", proj, "--apply", "yes")
        check(code == 4 and tree(proj) == after, f"upgrade --apply yes by a build that is no release ends with 4 and changes nothing (it ended with {code})")
        (proj / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.35.0\n")
        (proj / "lean-toolchain.flowtract-upgrade").write_bytes(b"not the run's own\n")
        stale = tree(proj)
        code, _, err = run("upgrade", "--release-tag", "v0.1.0-dev.9", "--project", proj, "--apply", "yes")
        check(code == 3 and tree(proj) == stale and "lean-toolchain.flowtract-upgrade" in text(err),
              f"upgrade --apply yes with its temporary file already there ends with 3, names it and changes nothing (it ended with {code}: {text(err)[:200]})")
        (proj / "lean-toolchain.flowtract-upgrade").unlink()
        (proj / "lean-toolchain").write_bytes(after["lean-toolchain"])
        (proj / "lakefile.lean").write_bytes(b"-- a Lean configuration\n")
        code, _, _ = run("upgrade", "--release-tag", "v0.1.0-dev.9", "--project", proj, "--apply", "yes")
        check(code == 4 and tree(proj) == {**after, "lakefile.lean": b"-- a Lean configuration\n"},
              f"upgrade of a project with a lakefile.lean ends with 4 and changes nothing (it ended with {code})")


def check_provision(r):
    """setup: the working directory, the toolchain directory, the archive and the lock."""
    with tempfile.TemporaryDirectory(prefix="flowtract-check-setup-") as tmp:
        tmp = Path(tmp).resolve()
        empty, home = tmp / "empty", tmp / "home"
        empty.mkdir()
        work, place = home / "flowtract-setup-work", home / "toolchains" / TOOLCHAIN.replace("/", "--").replace(":", "---")
        wrong = tmp / "wrong.tar.zst"
        wrong.write_bytes(b"not the archive\n")

        def run(*args, base=home, path=empty):
            env = {k: os.environ[k] for k in ("SYSTEMROOT", "SystemRoot", "TEMP", "TMP", "TMPDIR") if k in os.environ}
            env.update(HOME=str(empty), USERPROFILE=str(empty), PATH=str(path), FLOWTRACT_HOME=str(base))
            p = subprocess.run([str(r.dev), "setup", *map(str, args)], env=env, capture_output=True, stdin=subprocess.DEVNULL, timeout=120)
            return p.returncode, text(p.stdout) + text(p.stderr)

        def tree():
            return {q.relative_to(tmp).as_posix(): (os.readlink(q) if q.is_symlink() else q.read_bytes() if q.is_file() else None) for q in sorted(tmp.rglob("*"))}

        def fake(at, marked):
            """A directory the search takes for the toolchain, whose programs do not start."""
            version = TOOLCHAIN.rsplit(":v", 1)[-1]
            for name in ("include/lean/version.h", "bin/lean" + EXE, "bin/lake" + EXE, "bin/libleanshared.dll", "lib/lean/libleanshared.so", "lib/lean/libleanshared.dylib"):
                (at / name).parent.mkdir(parents=True, exist_ok=True)
                (at / name).write_bytes(b"")
                (at / name).chmod(0o755)
            (at / "include/lean/version.h").write_text(f'#define LEAN_VERSION_STRING "{version}"\n', encoding="utf-8")
            if marked:
                (at / MARK).write_bytes(b"")

        def kept(what, expected, says, *args, **options):
            before = tree()
            code, said = run(*args, **options)
            check(code == expected and tree() == before and says in said, f"{what}: ends with {expected}, says {says!r}, changes no file (it ended with {code}: {said[:300]!r})")

        kept("the plan where nothing is there", 0, str(place), "--plan", "yes", "--archive", wrong)
        kept("the plan with a FLOWTRACT_HOME that is relative", 5, "FLOWTRACT_HOME", "--plan", "yes", "--archive", wrong, base="relative")
        kept("the run with a FLOWTRACT_HOME that is relative", 5, "FLOWTRACT_HOME", "--archive", wrong, base="relative")

        code, said = run("--archive", wrong)
        check(code == 3 and not place.exists() and not (work / "unpacked").exists(), f"an archive with another SHA-256 ends with 3 and is not unpacked (it ended with {code}: {said[:300]!r})")
        check(wrong.read_bytes() == b"not the archive\n", "the archive that was refused is still there")

        (work / "unpacked" / "half").mkdir(parents=True, exist_ok=True)
        (work / MARK).write_bytes(b"")
        (work / "unpacked" / "half" / "file").write_bytes(b"x")
        code, said = run("--archive", wrong)
        check(code == 3 and not (work / "unpacked").exists(), f"what an interrupted run left is cleared (it ended with {code}: {said[:300]!r})")

        inside = work / "mine.tar.zst"
        (work / MARK).parent.mkdir(exist_ok=True)
        (work / MARK).write_bytes(b"")
        inside.write_bytes(b"the only copy\n")
        kept("an archive inside the working directory of setup", 5, str(work), "--archive", inside)
        inside.unlink()

        (work / MARK).unlink()
        (work / "letter.txt").write_bytes(b"of the user\n")
        kept("a working directory without the mark", 5, str(work), "--archive", wrong)
        (work / "letter.txt").unlink()
        work.rmdir()

        fake(place, marked=False)
        kept("a toolchain directory without the mark that does not start", 5, str(place), "--archive", wrong)
        (place / MARK).write_bytes(b"")
        kept("the plan with a toolchain of setup that does not start", 0, "remove the incomplete toolchain", "--plan", "yes", "--archive", wrong)
        code, said = run("--archive", wrong)
        check(code == 3 and (place / "include/lean/version.h").is_file(), f"a damaged toolchain is removed only after the archive was found right (it ended with {code}: {said[:300]!r})")

        other = tmp / "other"
        fake(other, marked=False)
        kept("a toolchain of the user on PATH that does not start", 5, str(other), "--archive", wrong, path=other / "bin")

        if os.name != "nt":  # (making a link needs a right on Windows that is not there by default)
            target = tmp / "target"
            target.mkdir()
            (target / MARK).write_bytes(b"")
            (target / "letter.txt").write_bytes(b"of the user\n")
            if work.exists():
                (work / MARK).unlink()
                work.rmdir()
            work.symlink_to(target)
            kept("a link in the place of the working directory", 5, str(work), "--archive", wrong)

        lock = open(home / "flowtract-setup.lock", "r+b")
        if os.name == "nt":
            import msvcrt
            msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            work.unlink()
        before = (place / MARK).exists(), work.exists()
        code, said = run("--archive", wrong)
        check(code == 5 and "another flowtract setup" in said and before == ((place / MARK).exists(), work.exists()), f"a second setup at the same time ends with 5 and changes nothing (it ended with {code}: {said[:300]!r})")
        lock.close()


def main():
    if len(sys.argv) != 3 or not all(Path(a).is_file() for a in sys.argv[1:]):
        sys.stderr.write("usage: check_setup.py <flowtract-dev executable> <flowtract-translate executable>\n")
        return 2
    r = SimpleNamespace(dev=Path(sys.argv[1]).resolve(), translator=Path(sys.argv[2]).resolve())
    check_init_upgrade(r)
    check_provision(r)
    return 1 if FAILURES else 0


if __name__ == "__main__":
    sys.exit(sections.recorded(main, failures=lambda: FAILURES))

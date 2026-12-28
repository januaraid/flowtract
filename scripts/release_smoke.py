#!/usr/bin/env python3
"""Smoke test of a packaged release: the first run of a user, from the archive alone.

    python scripts/release_smoke.py <archive> --work <empty or new directory outside this checkout>
        [--override-git <url> --override-rev <revision>] [--keep]

It unpacks the archive into the work directory and does there what README.txt of the archive tells a user
to do, with nothing of this checkout on the way (the work directory must lie outside the checkout, and the
programs run are the ones of the archive, found through PATH):

  1. `flowtract --version` ends with 0 and names the tag of the archive; `flowtract` without arguments
     ends with 2 (wrong use); `flowtract --help` ends with 0; `flowtract setup` ends with 0 and leaves the toolchain there
     (it has it fetched if it is not there), and a second one says that nothing was changed;
  2. the sample examples/shop is copied to a place of its own; in each of its two Lean projects
     `flowtract upgrade --apply yes` places the compiled modules of the Flowtract Lean package that the archive carries, and
     `lake update` fetches the package and writes lake-manifest.json;
  3. `flowtract read` on the Dataform artifact ends with 0;
  4. `flowtract translate` of mart.valid_orders (Dataform) ends with 0 and says that nothing was verified;
  5. `flowtract verify` of mart.valid_orders ends with 0 and its first line begins with
     "VERIFICATION ESTABLISHED" and names flowtract-fixture.mart.valid_orders, for the Dataform artifact and for
     the three dbt compile results; the report names the same semantics digest for the tool and for the
     project, and it is the one VERSION states (the text form once, for Dataform; the JSON form for both); up to there lake
     has compiled no module of the package in either project;
  6. a project of one's own: `flowtract init` writes one and places the compiled modules, `lake update flowtract-formal`
     and `lake build` compile it and no module of the package, `flowtract instruct --task formalize` gives the work package of a table, `flowtract check
     --artifact requirement` finds no problem in the empty project, and `flowtract upgrade` only reports.

That the package compiles from its source on this system is shown by the build of the release, whose compiled modules these are;
`verify` compares every compiled file it loads with the ones the program was built with.

Before that, the install script of this checkout (install.ps1 on Windows, install.sh elsewhere), which the release page
offers, installs the archive from its directory (with <archive>.sha256 beside it) into a directory of its own, says at a
second run that the version is there, and removes what it installed, leaving a file that is not its own. The script of the
release page differs in one line, the version (release_check.py --write-installers), which is given here as an option.

--override-git / --override-rev: the sample of the archive requires the Lean package from the public
repository at the tag of the release. Before the tag exists there (a trial run of the release workflow, a
run on a developer's machine), the two lakefiles of the copied sample are rewritten to the address and
revision given, and the script says so. What is then tested is the archive with another source of the same
package, not the lakefile a user gets.

Needs on PATH: `lake` (elan) and `git`. Nothing names the shared libraries of the Lean toolchain: directories of PATH that hold them are taken off
it, and so are the library path variables, because `flowtract` has to find them itself. Network: what `lake update` fetches (the repository named, from GitHub or from the address
given) and what `flowtract setup` has fetched. Exit code 0: every step was as expected; 1: a step was not; 2: wrong use.

A check of this repository, not a function of the product, and not a proof: one run on one machine.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import time
import zipfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as sections  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
TARGET = "flowtract-fixture.mart.valid_orders"
TIME_LIMIT = 3600


class Failed(Exception):
    pass


def step(title, args, cwd, env, expect=0):
    sections.count()
    started = time.monotonic()
    # the program is looked for on the PATH of the environment given, as a shell of the user would
    # (on Windows the search of the system would use the PATH of this script instead)
    program = shutil.which(args[0], path=env["PATH"])
    if program is None:
        raise Failed(f"{title}: {args[0]} is not on PATH")
    try:
        done = subprocess.run([program] + args[1:], cwd=cwd, env=env, capture_output=True, timeout=TIME_LIMIT, stdin=subprocess.DEVNULL)
    except OSError as e:
        raise Failed(f"{title}: {args[0]} could not be started: {e.strerror}")
    except subprocess.TimeoutExpired:
        raise Failed(f"{title}: not finished after {TIME_LIMIT} s")
    out, err = done.stdout.decode("utf-8", "replace"), done.stderr.decode("utf-8", "replace")
    seconds = time.monotonic() - started
    print(f"[{seconds:7.1f} s] exit {done.returncode}: {title}", flush=True)
    if done.returncode != expect:
        raise Failed(f"{title}: exit code {done.returncode}, expected {expect}\n--- stdout\n{out[-4000:]}\n--- stderr\n{err[-4000:]}")
    return out, err


PACKAGE = Path(".lake") / "packages" / "flowtract-formal"


def records(project):
    """The build records of the Lean package in a project, with the time of their last change: Lake writes one when it compiles
    a module, and leaves the one of a module it unpacks as it is."""
    build = project / PACKAGE / ".lake" / "build"
    return {p.relative_to(build).as_posix(): p.stat().st_mtime_ns for p in build.rglob("*.trace")}


def nothing_compiled(project, before):
    changed = sorted(set(records(project).items()) ^ set(before.items()))
    if changed:
        raise Failed(f"lake compiled modules of the Lean package although the release carries them: {[c[0] for c in changed[:5]]}")
    print(f"no module of the Lean package was compiled ({len(before)} came with the release)", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive")
    parser.add_argument("--work", required=True)
    parser.add_argument("--override-git")
    parser.add_argument("--override-rev")
    parser.add_argument("--keep", action="store_true")
    a = parser.parse_args()
    archive = Path(a.archive).resolve()
    shape = re.fullmatch(r"(flowtract-(\d+\.\d+\.\d+-dev\.\d+)-(windows-x86_64|linux-x86_64|macos-arm64))\.(zip|tar\.gz)", archive.name)
    if not archive.is_file() or not shape:
        sys.stderr.write("release_smoke: the archive is not a file named flowtract-<version>-<target>.zip or .tar.gz\n")
        return 2
    top, version, target, kind = shape.groups()
    if bool(a.override_git) != bool(a.override_rev):
        sys.stderr.write("release_smoke: --override-git and --override-rev are given together\n")
        return 2
    work = Path(a.work).resolve()
    if work == ROOT or ROOT in work.parents:
        sys.stderr.write("release_smoke: the work directory lies inside this checkout; a clean place outside it is needed\n")
        return 2
    if work.exists() and any(work.iterdir()):
        sys.stderr.write("release_smoke: the work directory is not empty\n")
        return 2
    work.mkdir(parents=True, exist_ok=True)

    try:
        # --- unpack
        started = time.monotonic()
        if kind == "zip":
            with zipfile.ZipFile(archive) as z:
                z.extractall(work)
        else:
            with tarfile.open(archive, "r:gz") as t:
                t.extractall(work)
        tree = work / top
        print(f"[{time.monotonic() - started:7.1f} s] unpacked {archive.name} ({archive.stat().st_size} bytes)", flush=True)
        stated = dict(line.split(": ", 1) for line in (tree / "VERSION").read_text(encoding="utf-8").splitlines() if ": " in line and not line.startswith(" "))

        # --- the install script
        base = work / "installed"
        own = {k: v for k, v in os.environ.items() if not k.startswith("FLOWTRACT_")} | {"FLOWTRACT_HOME": str(base)}
        windows = target == "windows-x86_64"
        script = ["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", str(ROOT / "install.ps1")] if windows else ["sh", str(ROOT / "install.sh")]
        option = (lambda name: "-" + name) if windows else (lambda name: "--" + name.lower())
        chosen = script + [option("Version"), version, option("From"), str(archive.parent)]
        out, _ = step("the install script", chosen, work, own)
        if f"release tag: v{version}\n" not in out.replace("\r\n", "\n") or not (base / "current" / "bin").is_dir():
            raise Failed("the install script did not install the version of the archive:\n" + out)
        out, _ = step("the install script, a second time", chosen, work, own)
        if "nothing is fetched" not in out:
            raise Failed("the second run of the install script does not say that nothing is fetched:\n" + out)
        (base / "versions" / "mine").mkdir()
        (base / "versions" / "mine" / "file").write_bytes(b"of the user\n")
        step("the install script removes what it installed", script + [option("Uninstall"), option("All")], work, own)
        left = sorted(p.relative_to(base).as_posix() for p in base.rglob("*"))
        if left != ["versions", "versions/mine", "versions/mine/file"]:
            raise Failed(f"after the removal there is {left[:10]}, and only the file of the user should be there")

        # --- the environment of a user: the programs of the archive first on PATH; no variable of a build
        env = {k: v for k, v in os.environ.items() if not k.startswith(("FLOWTRACT_", "CARGO_", "LEAN_", "LAKE_", "LD_LIBRARY_", "DYLD_"))}
        places = [d for d in env.get("PATH", "").split(os.pathsep) if d and not (Path(d) / "libleanshared.dll").is_file()]
        env["PATH"] = os.pathsep.join([str(tree / "bin")] + places)
        found = shutil.which("flowtract", path=env["PATH"])
        if found is None or Path(found).resolve().parent != (tree / "bin").resolve():
            raise Failed(f"`flowtract` on PATH is not the one of the archive ({found})")

        out, _ = step("flowtract --version", ["flowtract", "--version"], work, env)
        if f"release tag: v{version}\n" not in out or "development build, not a stable version" not in out:
            raise Failed("flowtract --version does not name the tag of the archive as a development build:\n" + out)
        if f"commit: {stated.get('commit')}\n" not in out:
            raise Failed("flowtract --version and VERSION name different commits")
        step("flowtract without arguments is wrong use", ["flowtract"], work, env, expect=2)
        step("flowtract --help", ["flowtract", "--help"], work, env)
        step("flowtract setup", ["flowtract", "setup"], work, env)
        out, _ = step("flowtract setup, a second time", ["flowtract", "setup"], work, env)
        if "Nothing was fetched and nothing was changed" not in out:
            raise Failed("the second setup does not say that nothing was changed:\n" + out)

        # --- the sample, at a place of its own
        sample = work / "sample"
        shutil.copytree(tree / "examples" / "shop", sample)
        def rewrite(lakefile):
            text = lakefile.read_text(encoding="utf-8")
            changed = re.sub(r'(?m)^git = "[^"]*"\nrev = "[^"]*"$', lambda _: f'git = "{a.override_git}"\nrev = "{a.override_rev}"', text)
            if changed == text:
                raise Failed(f"{lakefile} has no git and rev lines to rewrite")
            lakefile.write_text(changed, encoding="utf-8", newline="\n")

        if a.override_git:
            print(f"NOTE: the sample is rewritten to require the Lean package from another address at revision {a.override_rev}: "
                  "this run does not test the lakefile a user gets", flush=True)
        compiled = {}

        def built(framework):
            project = sample / framework / "flowtract"
            # before the lakefile is rewritten for a trial, so that `upgrade` finds the revision of the release in it
            out, _ = step(f"flowtract upgrade --apply yes ({framework})", ["flowtract", "upgrade", "--project", f"{framework}/flowtract", "--apply", "yes", "--format", "json"], sample, env)
            if not (json.loads(out).get("compiledPackage") or {}).get("into"):
                raise Failed("upgrade did not place the compiled modules of the package:\n" + out)
            if a.override_git:
                rewrite(project / "lakefile.toml")
            step(f"lake update ({framework})", ["lake", "update"], project, env)
            if not (project / "lake-manifest.json").is_file():
                raise Failed("lake update wrote no lake-manifest.json")
            compiled[project] = records(project)
            return project

        built("dataform")
        dataform = ["--framework", "dataform", "--dialect", "googlesql", "--engine", "bigquery"]
        pipeline = {
            "dataform": dataform + ["--project", "dataform/flowtract", "--compiled", "artifacts/dataform/compile.json", "--target", TARGET],
            "dbt": ["--framework", "dbt", "--dialect", "googlesql", "--engine", "bigquery", "--project", "dbt/flowtract",
                    "--compiled", "artifacts/dbt/creation", "--compiled-incremental", "artifacts/dbt/incremental",
                    "--compiled-full-refresh", "artifacts/dbt/full-refresh", "--target", TARGET],
        }
        step("flowtract read (Dataform)", ["flowtract", "read"] + dataform + ["--compiled", "artifacts/dataform/compile.json", "--target", TARGET], sample, env)
        out, _ = step("flowtract translate (Dataform)", ["flowtract", "translate"] + pipeline["dataform"] + ["--format", "json"], sample, env)
        answer = json.loads(out)
        if answer.get("verification") != "none" or not answer.get("message", "").startswith("TRANSLATION SUCCEEDED; NO VERIFICATION WAS PERFORMED OR ESTABLISHED"):
            raise Failed("the answer of translate does not say that it succeeded and that nothing was verified")
        if answer["identity"]["analyzer"]["moduleSha256"] != stated.get("analyzer-module-sha256"):
            raise Failed("the analyzer module of the answer of translate is not the one VERSION names")
        print("analyzer module identity: " + ", ".join(answer["identity"]["analyzer"]["identity"].split()), flush=True)
        out, _ = step("flowtract verify (dataform)", ["flowtract", "verify"] + pipeline["dataform"], sample, env)
        line = out.splitlines()[0] if out else ""
        if not line.startswith("VERIFICATION ESTABLISHED") or TARGET not in line:
            raise Failed(f"the first line of the report does not begin with VERIFICATION ESTABLISHED and name {TARGET}: {line!r}")
        for framework in ("dataform", "dbt"):
            if framework == "dbt":
                built(framework)
            out, _ = step(f"flowtract verify --format json ({framework})", ["flowtract", "verify"] + pipeline[framework] + ["--format", "json"], sample, env)
            report = json.loads(out)
            found = re.search(r'"semanticsDigest":\{"project":"([^"]+)","tool":"([^"]+)"', out.replace(" ", ""))
            digests = {"project": found.group(1), "tool": found.group(2)} if found else {}
            if not digests or digests.get("project") != digests.get("tool") or digests.get("tool") != stated.get("semantics-digest"):
                raise Failed(f"the semantics digests of the report ({digests}) are not the one VERSION names ({stated.get('semantics-digest')})")
            if report.get("exit") != 0:
                raise Failed("the JSON report does not state exit 0")
            project = sample / framework / "flowtract"
            nothing_compiled(project, compiled[project])
        own = work / "own"
        own.mkdir()
        step("flowtract init", ["flowtract", "init", "--out", "flowtract", "--name", "Shop"], own, env)
        project = own / "flowtract"
        if f'rev = "lean-v{version}"' not in (project / "lakefile.toml").read_text(encoding="utf-8"):
            raise Failed("the lakefile init wrote does not name the Lean package of the release")
        if a.override_git:
            rewrite(project / "lakefile.toml")
        step("lake update flowtract-formal (own project)", ["lake", "update", "flowtract-formal"], project, env)
        before = records(project)
        step("lake build (own project)", ["lake", "build"], project, env)
        nothing_compiled(project, before)
        step("flowtract instruct --task formalize", ["flowtract", "instruct", "--task", "formalize", "--project", "flowtract", "--target", "my-project.mart.orders", "--out", "work"], own, env)
        if not (own / "work" / "FLOWTRACT-INSTRUCTIONS.md").is_file():
            raise Failed("instruct --task formalize wrote no instructions")
        step("flowtract check --artifact requirement", ["flowtract", "check", "--artifact", "requirement", "--project", "flowtract"], own, env)
        before = (project / "lakefile.toml").read_bytes()
        step("flowtract upgrade (report only)", ["flowtract", "upgrade", "--project", "flowtract"], own, env)
        if (project / "lakefile.toml").read_bytes() != before:
            raise Failed("upgrade without --apply yes changed lakefile.toml")
        print(f"semantics digest of tool and project: {stated.get('semantics-digest')}")
        print(f"ok: the first run from {archive.name} reached VERIFICATION ESTABLISHED for Dataform and dbt")
        return 0
    except Failed as e:
        print(f"FAIL: {e}")
        return 1
    finally:
        if not a.keep:
            shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(sections.recorded(main))

#!/usr/bin/env python3
"""The checks of a release archive before it is published.

    python scripts/release_check.py <archive> ... [--write-sums <file>] [--write-notes <file> --package-commit <id>] [--write-installers <directory>] [--list]

For every archive (flowtract-<version>-<target>.zip or .tar.gz, with its file <archive>.sha256 beside it):

  1. the SHA-256 of the archive is the one its .sha256 file states;
  2. the archive unpacks to exactly one top directory named like the archive, has no link, no absolute
     path and no path that leaves that directory;
  3. what a release has to contain is there: the five executables, LICENSE,
     NOTICE, THIRD-PARTY-NOTICES.md, the licence directories of the analyzer module, of the Lean runtime and of
     the Rust packages (with every licence file analyzer/THIRD-PARTY-NOTICES.md names), VERSION, README.txt, the
     sample, the compiled modules of the formal package (exactly the import closure of the roots VERSION names, one build
     record and one packed file each: scripts/release_modules.py); and nothing is there that this list does not know (a file in an unexpected place fails). LICENSE,
     NOTICE and both THIRD-PARTY-NOTICES.md are the files of this checkout; the licence files in licenses/lean (the list is LEAN_RUNTIME_LICENCES of scripts/release_package.py) have the SHA-256 the
     notices state; every path below licenses/ the notices name is there; every Rust package without a licence file
     of its own is one of the Wasmtime repository, and the licence file of `wasmtime` is there;
  4. VERSION says development build, names a tag of the form v*-dev.*, a full commit, and the SHA-256 it
     states for each executable is the one of the file; the analyzer module it names is the one of
     analyzer/bundle.sha256 of this checkout; the Lean package it names is the tag lean-v<version>;
  5. no executable contains the compiler of the WebAssembly runtime (scripts/check_no_compiler.py), and no
     file contains a path of this machine (scripts/check_no_local_paths.py: the home directory, the
     Cargo home, the rustup home, the workspace directory; the packed modules are compressed, and what goes into them is
     searched by scripts/release_modules.py when it packs them) or the home directory of a GitHub-hosted runner.
     The four Lean programs use the shared libraries of the Lean toolchain and contain none of GMP, mimalloc,
     libuv and CaDiCaL (scripts/check_lean_programs.py);
  6. no text file contains something that looks like a credential (a private key, a token of GitHub, of a
     cloud provider or of a chat service, a line that assigns a password or secret), and outside licenses/
     no text file contains an e-mail address (addresses in the domains reserved for examples are not counted, nor names of readings like raw.orders@mart.sales);
  7. the sample projects require the Flowtract Lean package by the tag lean-v<version> of the release (the tag
     that holds the Lean package only, made by scripts/lean_package_tag.py; no subDir), from the public
     repository unless --allow-git names another address, and bring no lake-manifest.json and no build output.

--write-installers <directory>: after all archives passed, writes install.sh and install.ps1 of this checkout there with
the version of the release in them (the one line `release = ""`), so that the script of a release installs that release.
--write-sums <file>: after all archives passed, writes the list of their SHA-256 (and that of the two scripts, if they are written too) in the form of sha256sum.
--write-notes <file>: after all archives passed, writes the text of the release page (Markdown) from what the
archives state about themselves; it fails if the archives do not agree on tag, commit, semantics digest, rules of acceptance, the compiled modules of the formal package,
analyzer module and Lean toolchain. It needs --package-commit: the full commit id of the Lean package of the
release (what scripts/lean_package_tag.py computed, which the tag lean-<tag> names), stated on the page so that
users can compare it with the tag they fetch.
--list: prints every file of every archive with its size.

Exit code 0: every check passed. 1: a check failed (each failure is printed). 2: wrong use.

What this does NOT show: that the licence notices are legally sufficient; that the executables are free of
every trace of the build machine (only the directories named above are looked for); that the product makes
no network connection (that is a property of the source: see the comment at the head of
.github/workflows/release.yml for how it is known); anything about what the executables do. It is a check of
this repository, not a function of the product; it starts nothing and connects to nothing.
"""

import hashlib
import re
import sys
import tarfile
import tempfile
import zipfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_no_local_paths  # noqa: E402
import check_sections as sections  # noqa: E402
import release_modules  # noqa: E402
from release_package import LEAN_RUNTIME_LICENCES, stated_licences  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
EXECUTABLES = ["flowtract", "flowtract-model", "flowtract-read", "flowtract-translate", "flowtract-verify"]
TOP_FILES = {"CHANGELOG.md", "LICENSE", "NOTICE", "THIRD-PARTY-NOTICES.md", "VERSION", "README.txt"}
GUIDES = {"docs/verify-guide.md", "docs/translate-guide.md", "docs/assess-guide.md"}
TOP_DIRECTORIES = {"bin", "lib", "licenses", "examples"}
LEAN_LICENCES = {"LICENSE", "LICENSES"} | set(LEAN_RUNTIME_LICENCES)
# home directories of GitHub-hosted runners: looked for wherever this check runs
# an executable that contains the compiler of the WebAssembly runtime was not built as a release is:
# the one list of the names that show one is scripts/check_no_compiler.py
from check_no_compiler import MARKERS as COMPILER_MARKS  # noqa: E402
# the Lean programs, and what must not be in them: scripts/check_lean_programs.py
from check_lean_programs import problems as lean_program_problems  # noqa: E402
LEAN_EXECUTABLES = ("flowtract-model", "flowtract-read", "flowtract-translate", "flowtract-verify")
RUNNER_HOMES = [b"/home/runner", b"/users/runner", b"c:\\users\\runneradmin", b"c:/users/runneradmin", b"d:\\a\\flowtract", b"d:/a/flowtract"]
CREDENTIALS = [
    ("a private key", re.compile(rb"-----BEGIN [A-Z ]*PRIVATE KEY-----")),
    ("a GitHub token", re.compile(rb"\b(ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{36}\b|\bgithub_pat_[A-Za-z0-9_]{40,}")),
    ("a cloud access key", re.compile(rb"\bAKIA[0-9A-Z]{16}\b|\bAIza[0-9A-Za-z_-]{35}\b|\bya29\.[0-9A-Za-z_-]{20,}")),
    ("a service account key", re.compile(rb'"private_key(_id)?"\s*:')),
    ("a chat service token", re.compile(rb"\bxox[abprs]-[0-9A-Za-z-]{10,}")),
    ("an assigned password or secret", re.compile(rb"(?i)\b(password|passwd|secret|api[_-]?key|access[_-]?token)\b\s*[:=]\s*[\"'][^\"'\s]{6,}[\"']")),
]
EMAIL = re.compile(rb"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}")
# addresses in the domains reserved for examples (RFC 2606) name nobody: the fictional fixture has some
RESERVED = re.compile(rb"@(([A-Za-z0-9-]+\.)*example\.(com|org|net)|[A-Za-z0-9.-]+\.(example|invalid|test))$", re.I)
# the name of one reading of an input, `<table>@<statement that reads it>`, over the fictional datasets of the documents
READING = re.compile(rb"(flowtract-fixture\.)?(raw|log)\.\w+@(flowtract-fixture\.)?(mart|ops)\.\w+")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def is_text(data):
    if b"\0" in data[:8192]:
        return False
    try:
        data.decode("utf-8")
        return True
    except UnicodeDecodeError:
        return False


def unpack(archive, into, problems):
    """The names of the members, after unpacking them into `into`."""
    names = []
    if archive.name.endswith(".zip"):
        with zipfile.ZipFile(archive) as z:
            for info in z.infolist():
                kind = (info.external_attr >> 16) & 0o170000
                if kind not in (0, 0o100000, 0o040000):
                    problems.append(f"{info.filename}: not a regular file or directory")
                names.append(info.filename)
            if not bad_names(names, problems):
                z.extractall(into)
    else:
        with tarfile.open(archive, "r:gz") as t:
            members = t.getmembers()
            for m in members:
                if not (m.isfile() or m.isdir()):
                    problems.append(f"{m.name}: not a regular file or directory (a link or a special file)")
                names.append(m.name)
            if not bad_names(names, problems) and not problems:
                for m in members:
                    t.extract(m, into, set_attrs=False)
    return names


def bad_names(names, problems):
    bad = [n for n in names if n.startswith(("/", "\\")) or re.match(r"^[A-Za-z]:", n) or ".." in re.split(r"[\\/]", n)]
    for n in bad:
        problems.append(f"{n}: an absolute path or a path with ..")
    return bool(bad)


def named_licence_files():
    """The files of analyzer/LICENSES that have to ship: all of them."""
    return {f.name for f in (ROOT / "analyzer" / "LICENSES").iterdir() if f.is_file()}


def check(archive, allow_git, listing, facts):
    problems = []
    name = archive.name
    shape = re.fullmatch(r"(flowtract-(\d+\.\d+\.\d+-dev\.\d+)-(windows-x86_64|linux-x86_64|macos-arm64))\.(zip|tar\.gz)", name)
    if not shape:
        return [f"the name is not flowtract-<version>-dev.<n>-<target>.zip or .tar.gz"]
    top, version, target, kind = shape.groups()
    if (target == "windows-x86_64") != (kind == "zip"):
        problems.append(f"the form {kind} is not the one of {target}")
    suffix = ".exe" if target == "windows-x86_64" else ""

    # 1. the checksum
    side = Path(str(archive) + ".sha256")
    digest = sha256(archive)
    if not side.is_file():
        problems.append(f"{side.name} is missing")
    elif side.read_text(encoding="utf-8") != f"{digest}  {name}\n":
        problems.append(f"{side.name} does not state the SHA-256 of the archive ({digest})")

    with tempfile.TemporaryDirectory(prefix="flowtract-release-check-") as work:
        work = Path(work)
        # 2. the shape
        names = unpack(archive, work, problems)
        if problems:
            return problems
        tops = {re.split(r"[\\/]", n)[0] for n in names}
        if tops != {top}:
            return problems + [f"the archive does not have the single top directory {top}: {sorted(tops)}"]
        tree = work / top
        files = sorted(p for p in tree.rglob("*") if p.is_file())
        relative = {p.relative_to(tree).as_posix(): p for p in files}
        if listing:
            for r, p in relative.items():
                print(f"  {p.stat().st_size:>12}  {r}")

        # 3. what has to be there, and nothing unknown
        required = {f"bin/{e}{suffix}" for e in EXECUTABLES} | TOP_FILES
        required |= {f"licenses/lean/{f}" for f in LEAN_LICENCES}
        required |= {"licenses/viewer-module/NOTICES.txt", "licenses/analyzer-module/THIRD-PARTY-NOTICES.md", "licenses/rust-crates/PACKAGES.md",
                     "licenses/rust-crates/rust-std/COPYRIGHT-library.html"}
        required |= {f"licenses/analyzer-module/LICENSES/{f}" for f in named_licence_files()}
        for framework in ("dataform", "dbt"):
            required |= {f"examples/shop/{framework}/flowtract/{f}" for f in ("lakefile.toml", "lean-toolchain", "flowtract.toml", "Shop.lean")}
        required |= {"examples/shop/artifacts/dataform/compile.json", "examples/shop/artifacts/dbt/creation/manifest.json"}
        required |= {"skills/flowtract/SKILL.md"} | GUIDES
        for r in sorted(required - set(relative)):
            problems.append(f"{r} is missing")
        for r in relative:
            parts = r.split("/")
            known = (
                (len(parts) == 1 and r in TOP_FILES)
                or (parts[0] == "bin" and r in {f"bin/{e}{suffix}" for e in EXECUTABLES})
                or (parts[0] == "licenses" and len(parts) > 2 and parts[1] in ("analyzer-module", "viewer-module", "lean", "rust-crates"))
                or (parts[:2] == ["examples", "shop"] and len(parts) > 3 and parts[2] in ("dataform", "dbt", "artifacts"))
                or (parts[:3] == ["examples", "shop", "artifacts"] and len(parts) == 4)
                or r == "skills/flowtract/SKILL.md"
                or r in GUIDES
                or r.startswith(release_modules.PLACE + "/")  # checked with VERSION below
            )
            if not known:
                problems.append(f"{r}: a file this check does not expect in a release")
        # the licence files the analyzer notices name are the ones shipped, byte for byte the ones of this checkout
        for f in named_licence_files():
            shipped = relative.get(f"licenses/analyzer-module/LICENSES/{f}")
            if shipped and shipped.read_bytes() != (ROOT / "analyzer" / "LICENSES" / f).read_bytes():
                problems.append(f"licenses/analyzer-module/LICENSES/{f} is not the file of analyzer/LICENSES")
        # the texts about licences are the ones of this checkout, and what they name is there
        for shipped, source in (("LICENSE", "LICENSE"), ("NOTICE", "NOTICE"), ("THIRD-PARTY-NOTICES.md", "distribution/THIRD-PARTY-NOTICES.md"),
                                ("licenses/analyzer-module/THIRD-PARTY-NOTICES.md", "analyzer/THIRD-PARTY-NOTICES.md"),
                                ("licenses/viewer-module/NOTICES.txt", "viewer/NOTICES.txt")):
            if shipped in relative and relative[shipped].read_bytes() != (ROOT / source).read_bytes():
                problems.append(f"{shipped} is not the file {source} of this checkout")
        if "THIRD-PARTY-NOTICES.md" in relative:
            notices = relative["THIRD-PARTY-NOTICES.md"].read_text(encoding="utf-8")
            stated_sums = stated_licences(notices)
            for f in LEAN_RUNTIME_LICENCES:
                p = relative.get(f"licenses/lean/{f}")
                if p and sha256(p) != stated_sums.get(f):
                    problems.append(f"licenses/lean/{f} does not have the SHA-256 THIRD-PARTY-NOTICES.md states ({stated_sums.get(f)})")
            for path in sorted(set(re.findall(r"`(licenses/[^`\s]+)`", notices))):
                if path not in relative and not (path.endswith("/") and any(r.startswith(path) for r in relative)):
                    problems.append(f"{path} is named in THIRD-PARTY-NOTICES.md and missing")
        packages = relative.get("licenses/rust-crates/PACKAGES.md")
        if packages:
            for row in packages.read_text(encoding="utf-8").splitlines():
                cells = [c.strip() for c in row.split("|")]
                if len(cells) > 5 and re.fullmatch(r"[0-9][0-9A-Za-z.+-]*", cells[2]) and not cells[4].startswith("("):
                    for f in cells[4].split(", "):
                        if f"licenses/rust-crates/{cells[1]}-{cells[2]}/{f}" not in relative:
                            problems.append(f"licenses/rust-crates/{cells[1]}-{cells[2]}/{f} is named in PACKAGES.md and missing")
                elif len(cells) > 5 and cells[4].startswith("("):
                    if not cells[1].startswith(("wasmtime", "cranelift", "pulley")):
                        problems.append(f"the Rust package {cells[1]} {cells[2]} ships no licence file, and it is not a package of the Wasmtime repository")
                    elif not any(re.fullmatch(r"licenses/rust-crates/wasmtime-[0-9][^/]*/LICENSE", r) for r in relative):
                        problems.append(f"the Rust package {cells[1]} {cells[2]} ships no licence file, and the one of the Wasmtime repository is missing")

        # 4. VERSION
        stated = {}
        if "VERSION" in relative:
            for line in relative["VERSION"].read_text(encoding="utf-8").splitlines():
                if ": " in line and not line.startswith(" "):
                    key, value = line.split(": ", 1)
                    stated.setdefault(key, value)
            if stated.get("version") != version or stated.get("release-tag") != "v" + version or stated.get("target") != target:
                problems.append("VERSION does not state the version, the tag and the target of the archive name")
            if "development build" not in stated.get("status", "") or "not a stable version" not in stated.get("status", ""):
                problems.append("VERSION does not say that this is a development build and not a stable version")
            if not re.fullmatch(r"[0-9a-f]{40}", stated.get("commit", "")):
                problems.append("VERSION names no full commit")
            if not re.fullmatch(r"sha256:[0-9a-f]{64}", stated.get("semantics-digest", "")):
                problems.append("VERSION names no semantics digest")
            if not re.fullmatch(r"sha256:[0-9a-f]{64}", stated.get("acceptance", "")):
                problems.append("VERSION names no identification of the rules of acceptance")
            for e in EXECUTABLES:
                p = relative.get(f"bin/{e}{suffix}")
                if p and stated.get(f"sha256 bin/{e}{suffix}") != sha256(p):
                    problems.append(f"VERSION does not state the SHA-256 of bin/{e}{suffix}")
            committed = {}
            for line in (ROOT / "analyzer" / "bundle.sha256").read_text(encoding="utf-8").splitlines():
                if line.strip():
                    d, f = line.split()
                    committed[f.lstrip("*")] = d
            if stated.get("analyzer-module-sha256") != committed.get("flowtract_analyzer.wasm") or stated.get("analyzer-descriptor-sha256") != committed.get("flowtract_analyzer.desc"):
                problems.append("the analyzer module VERSION names is not the one of analyzer/bundle.sha256 of this checkout")
            if stated.get("lean-package") != f'name = "flowtract-formal", git = "https://github.com/januaraid/flowtract", rev = "lean-v{version}"':
                problems.append(f"VERSION does not name the Lean package of this release as rev = \"lean-v{version}\"")
            if stated.get("lean-toolchain") != (ROOT / "formal" / "lean-toolchain").read_text(encoding="utf-8").strip():
                problems.append("the Lean toolchain VERSION names is not the one of formal/lean-toolchain of this checkout")
            roots = [r for r in stated.get("package-module-roots", "").split(", ") if r]
            problems += release_modules.problems(relative, roots, tree / "examples") if roots else ["VERSION names no package-module-roots"]
            modules = {r[len(release_modules.PLACE) + 1:]: p for r, p in relative.items() if r.startswith(release_modules.PLACE + "/")}
            if stated.get("package-modules-sha256") != release_modules.digest(modules):
                problems.append(f"VERSION does not state the digest of {release_modules.PLACE}")
        if "README.txt" in relative:
            readme = relative["README.txt"].read_text(encoding="utf-8")
            if "DEVELOPMENT BUILD" not in readme or "not a stable version" not in readme or "not code-signed" not in readme:
                problems.append("README.txt does not say development build, not a stable version, not code-signed")
            if re.search(r"@[A-Z]+@", readme):
                problems.append("README.txt has a placeholder that was not filled in")

        # 5. paths of a build machine, 6. credentials and addresses
        wanted = check_no_local_paths.needles()
        if not wanted:
            problems.append("no directory of this machine is long enough to be looked for: the path check did not run")
        for r, p in relative.items():
            data = p.read_bytes()
            folded = check_no_local_paths.lower_ascii(data)
            lean = r.startswith("bin/") and r[4:].removesuffix(".exe") in LEAN_EXECUTABLES
            if lean:
                problems += [f"{r}: {problem}" for problem in lean_program_problems(data)]
            for what, needle in wanted:
                places = check_no_local_paths.occurrences(folded, check_no_local_paths.lower_ascii(needle))
                if places:
                    problems.append(f"{r}: contains {what} ({len(places)} place(s), the first at byte {places[0]})")
                    break
            if r.startswith("bin/"):
                for mark in COMPILER_MARKS:
                    if mark in data:
                        problems.append(f"{r}: contains a compiler (the text {mark.decode()}): not a plain release build")
            for home in RUNNER_HOMES:
                places = check_no_local_paths.occurrences(folded, home)
                if places or home.decode().encode("utf-16-le") in folded:
                    problems.append(f"{r}: contains the home directory of a hosted runner ({home.decode()}; "
                                    f"{len(places)} place(s) as UTF-8{', the first at byte %d' % places[0] if places else ''})")
                    break
            if is_text(data):
                for what, pattern in CREDENTIALS:
                    found = pattern.search(data)
                    if found:
                        line = data.count(b"\n", 0, found.start()) + 1
                        problems.append(f"{r}: line {line} looks like {what}")
                if not r.startswith("licenses/"):
                    found = next((m for m in EMAIL.finditer(data) if not RESERVED.search(m.group(0)) and not READING.fullmatch(m.group(0))), None)
                    if found:
                        line = data.count(b"\n", 0, found.start()) + 1
                        problems.append(f"{r}: line {line} has an e-mail address")

        # 7. the sample
        for framework in ("dataform", "dbt"):
            base = f"examples/shop/{framework}/flowtract/"
            lakefile = relative.get(base + "lakefile.toml")
            if lakefile:
                text = lakefile.read_text(encoding="utf-8")
                # the tag that holds the Lean package only (scripts/lean_package_tag.py), the form `flowtract --version`,
                # `flowtract init` and `flowtract upgrade` write
                entry = f'[[require]]\nname = "flowtract-formal"\ngit = "{allow_git}"\nrev = "lean-v{version}"\n'
                if not text.endswith(entry) or text.count("[[require]]") != 1 or "path =" in text or "subDir" in text:
                    problems.append(f"{base}lakefile.toml does not require the Flowtract Lean package from {allow_git} at lean-v{version}")
            for r in relative:
                if r.startswith(base) and (r.endswith("lake-manifest.json") or "/.lake/" in r or "/.flowtract/" in r):
                    problems.append(f"{r}: a manifest or a build output in the sample")
        size = sum(p.stat().st_size for p in files)
        print(f"{name}: sha256 {digest}; {archive.stat().st_size} bytes, {len(files)} files, {size} bytes unpacked "
              f"({stated.get('package-modules')} compiled modules, {sum(p.stat().st_size for r, p in relative.items() if r.startswith(release_modules.PLACE + '/'))} bytes); "
              f"tag {stated.get('release-tag')}, commit {stated.get('commit')}, semantics digest {stated.get('semantics-digest')}")
        facts[name] = dict(stated, **{"archive-sha256": digest, "archive-bytes": str(archive.stat().st_size), "unpacked-bytes": str(size)})
    return problems


NOTES = """**Development build — a pre-release, not a stable version.** Flowtract is under development. This build
exists so that the present state can be installed and tried without building it; nothing here says that the
product is correct, complete or approved, and a successful verification never means that a requirement is the
right one. Later development builds may change commands, formats and the formal specification without notice.

Built from commit `{commit}` (tag `{tag}`).

## Archives

| system | archive | size | SHA-256 |
| --- | --- | --- | --- |
{rows}

`SHA256SUMS` lists the same values; each archive also has a file `<archive>.sha256`. The executables are **not
code-signed** and, on macOS, not notarized: `README.txt` in the archive says what that means in practice.

## Installing

No administrator rights. Windows (PowerShell):

```powershell
curl.exe -sSfLO {repository}/releases/download/{tag}/install.ps1
powershell -ExecutionPolicy Bypass -File install.ps1
```

Linux and macOS:

```sh
curl -sSfLO {repository}/releases/download/{tag}/install.sh
sh install.sh
```

The script fetches the archive of your system, compares its SHA-256 with the one published here and unpacks it below
`~/.local/share/flowtract` (or `FLOWTRACT_HOME`); it prints the line for the search path and changes nothing else. Then
run `flowtract setup` once: it has the Lean toolchain fetched if it is not there. Git is needed to verify a project, not
for `flowtract assess`. Without the script: unpack the archive anywhere and put its `bin` directory on the search path.
`README.txt` in the archive and the [README at this tag]({repository}/blob/{tag}/README.md#installation-and-a-first-run)
lead on. Not needed: Rust, a C or C++ compiler, Bazel, a WebAssembly toolchain, Docker, WSL.

A Lean project verified with this build requires the Flowtract Lean package of this release, the tag
`lean-{tag}`, which holds the Lean package only (`flowtract init` writes this, `flowtract upgrade --apply yes`
changes an existing project to it):

```toml
[[require]]
name = "flowtract-formal"
git = "{repository}"
rev = "lean-{tag}"
```

and selects the Lean toolchain `{toolchain}` in its `lean-toolchain` file.

The tag `lean-{tag}` names the package commit `{package_commit}`, made by `scripts/lean_package_tag.py` from
the commit above: `git ls-remote {repository} refs/tags/lean-{tag}` shows what the tag names, and the
`lake-manifest.json` of a project records the commit Lake fetched.

## What is and is not supported

Supported systems: Windows x86_64, Linux x86_64, macOS arm64. Frameworks: compiled artifacts of Dataform and
dbt; dialect GoogleSQL; engine BigQuery. The formal model covers a part of GoogleSQL: `flowtract describe` prints
the table of what the conversion accepts, and `flowtract assess` says which tables of an existing project lie within it and
what is in the way of the others. What is outside is refused with a reason and never approximated. Flowtract connects to no database and
runs no SQL. The [README at this tag]({repository}/blob/{tag}/README.md#current-status) is the full account,
with what was actually run on which system.

## Identification

| | |
| --- | --- |
| semantics digest of the tool | `{digest}` |
| analyzer module (Flowtract's own WebAssembly build of the official GoogleSQL source; Google neither provides nor guarantees it) | SHA-256 `{module}` |
| analyzer module, what it says about itself | `{module_identity}` |
| Lean | `{lean}` (toolchain `{toolchain}`) |

The version and the tag are provenance. What a result of Flowtract is bound to is identified by content: the
digests in the answers of `translate` and in the report of `verify`.

## Third-party software

`THIRD-PARTY-NOTICES.md` and the directory `licenses/` of each archive: the GoogleSQL analyzer module and what
is compiled into it, the WebAssembly runtime Wasmtime and the other Rust packages, and the start-up code the Lean
toolchain links into the Lean programs. The Lean runtime and the libraries it uses (GMP among them) are not in the
archives: the programs use those of the Lean toolchain installed on your machine. The section "Not settled" there
says what about the licences is open.
"""

SYSTEMS = {"windows-x86_64": "Windows x86_64", "linux-x86_64": "Linux x86_64", "macos-arm64": "macOS arm64"}


def notes(facts, package_commit):
    """The text of the release page, or the reason why the archives do not make one release."""
    common = {}
    for key in ("release-tag", "commit", "semantics-digest", "acceptance", "package-modules-sha256", "analyzer-module-sha256", "lean", "lean-toolchain", "repository", "analyzer-module-identity"):
        values = {f.get(key) for f in facts.values()}
        if len(values) != 1 or None in values:
            return None, f"the archives do not agree on {key}: {sorted(str(v) for v in values)}"
        common[key] = values.pop()
    rows = "\n".join(
        f"| {SYSTEMS[f['target']]} | `{name}` | {int(f['archive-bytes']) / 1e6:.0f} MB ({int(f['unpacked-bytes']) / 1e6:.0f} MB unpacked) | `{f['archive-sha256']}` |"
        for name, f in sorted(facts.items(), key=lambda kv: list(SYSTEMS).index(kv[1]["target"])))
    return NOTES.format(commit=common["commit"], tag=common["release-tag"], rows=rows, repository=common["repository"],
                        toolchain=common["lean-toolchain"], digest=common["semantics-digest"], module=common["analyzer-module-sha256"],
                        module_identity=common["analyzer-module-identity"], lean=common["lean"], package_commit=package_commit), None


def main(argv):
    archives, sums, notes_file, installers, listing, allow_git = [], None, None, None, False, "https://github.com/januaraid/flowtract"
    package_commit = None
    i = 0
    while i < len(argv):
        if argv[i] == "--write-sums" and i + 1 < len(argv):
            sums = Path(argv[i + 1]); i += 2
        elif argv[i] == "--write-notes" and i + 1 < len(argv):
            notes_file = Path(argv[i + 1]); i += 2
        elif argv[i] == "--write-installers" and i + 1 < len(argv):
            installers = Path(argv[i + 1]); i += 2
        elif argv[i] == "--package-commit" and i + 1 < len(argv):
            package_commit = argv[i + 1]; i += 2
        elif argv[i] == "--allow-git" and i + 1 < len(argv):
            allow_git = argv[i + 1]; i += 2
        elif argv[i] == "--list":
            listing = True; i += 1
        elif argv[i].startswith("--"):
            archives = []; break
        else:
            archives.append(Path(argv[i])); i += 1
    if notes_file is not None and not (package_commit and re.fullmatch(r"[0-9a-f]{40}", package_commit)):
        archives = []
    if not archives:
        sys.stderr.write("usage: release_check.py <archive> ... [--write-sums <file>] [--write-notes <file> --package-commit <40 hex digits>] [--write-installers <directory>] [--allow-git <url>] [--list]\n")
        return 2
    failed, facts = False, {}
    for archive in archives:
        sections.count()
        if not archive.is_file():
            print(f"FAIL {archive.name}: no such file")
            failed = True
            continue
        problems = check(archive, allow_git, listing, facts)
        for p in problems:
            print(f"FAIL {archive.name}: {p}")
        if problems:
            failed = True
        else:
            print(f"ok   {archive.name}")
    if failed:
        return 1
    written = []
    if installers is not None:
        versions = {re.fullmatch(r"flowtract-(.+)-(?:%s)\.(?:zip|tar\.gz)" % "|".join(SYSTEMS), a.name).group(1) for a in archives}
        if len(versions) != 1:
            print(f"FAIL the archives are of several versions: {sorted(versions)}")
            return 1
        for name, line in (("install.sh", b'\nrelease=""'), ("install.ps1", b'\n$release = ""')):
            text = (ROOT / name).read_bytes()
            if text.count(line) != 1:
                print(f"FAIL {name} has not exactly one line for the version of the release")
                return 1
            (installers / name).write_bytes(text.replace(line, line[:-1] + versions.copy().pop().encode() + b'"'))
            written.append(installers / name)
            print(f"wrote {name}")
    if sums is not None:
        lines = "".join(f"{sha256(a)}  {a.name}\n" for a in sorted(archives + written, key=lambda a: a.name))
        sums.write_text(lines, encoding="utf-8", newline="\n")
        print(f"wrote {sums.name}:\n{lines}", end="")
    if notes_file is not None:
        text, reason = notes(facts, package_commit)
        if text is None:
            print(f"FAIL {reason}")
            return 1
        notes_file.write_text(text, encoding="utf-8", newline="\n")
        print(f"wrote {notes_file.name}")
    return 0


if __name__ == "__main__":
    sys.exit(sections.recorded(lambda: main(sys.argv[1:])))

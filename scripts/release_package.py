#!/usr/bin/env python3
"""Assembles the archive of a development release of Flowtract for the system it runs on.

    python scripts/release_package.py --tag v0.1.0-dev.1 --commit <40 hex digits> --out <dir>
        [--analyzer-identity <file>] [--require-git <url>]

It builds nothing. It expects, in this checkout, what the release workflow (or a developer) built before:

    target/release/flowtract                 built with FLOWTRACT_RELEASE_TAG and FLOWTRACT_RELEASE_COMMIT set to
                                             the values given here, and with the analyzer bundle
    formal/.lake/build/bin/flowtract-{model,read,translate,verify}
    formal/.lake/build/{lib/lean,ir}         the compiled modules of the formal package; those a verification reads
                                             are packed into the archive (scripts/release_modules.py)

and it needs `lean`, `cargo` and `rustc` on PATH (the toolchains the executables were built with): the
licence files of the Lean distribution and of the Rust standard library are copied from them, and the list
of the Rust packages linked into `flowtract` is taken from `cargo tree` for this system.

What it writes into <dir>:

    flowtract-<version>-<target>.zip | .tar.gz     one top directory flowtract-<version>-<target>/
    flowtract-<version>-<target>.<ext>.sha256      the SHA-256 of the archive, in the form of sha256sum
    stage/flowtract-<version>-<target>/            the same tree, unpacked (what was archived)

<target> is windows-x86_64 (.zip), linux-x86_64 or macos-arm64 (.tar.gz). The layout of the tree is described
in distribution/README.txt, which becomes README.txt of the archive.

--analyzer-identity <file>: a JSON answer of `flowtract translate --format json` made with the executables
being packaged; the identity text the analyzer module returns about itself is copied from it into VERSION.
Without it VERSION has the SHA-256 of the module only.

--require-git <url>: the address the sample projects in examples/ name for the Flowtract Lean package
(default: the public repository). The revision they name is always the tag.

This is a tool of this repository, not a function of the product. It starts the executables it packages
(`flowtract --version`, `flowtract-verify --identity`), `lean`, `cargo` and `rustc`; it connects to nothing
(`cargo tree --locked --offline`). The checks before a publication are scripts/release_check.py.
"""

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import time
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPOSITORY = "https://github.com/januaraid/flowtract"
LEAN_PACKAGE = "flowtract-formal"
EXECUTABLES = ["flowtract", "flowtract-model", "flowtract-read", "flowtract-translate", "flowtract-verify"]
# A released executable contains no WebAssembly compiler: the one list of the names that show one is
# scripts/check_no_compiler.py (MARKERS), which says why and what the search does not show.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_no_compiler import MARKERS as COMPILER_MARKS  # noqa: E402
# The four Lean programs use the shared libraries of the Lean toolchain and contain none of what those bring, GMP
# among them: scripts/check_lean_programs.py says what is looked for and what the search does not show.
from check_lean_programs import problems as lean_program_problems  # noqa: E402
# The licence files of what the linkers add to the programs (start-up code), kept in LEAN_RUNTIME and shipped
# in licenses/lean/ of every archive beside LICENSE and LICENSES of the toolchain. The list is written out, so
# that a file that disappears from the directory stops a release; the SHA-256 of each is in the table of
# distribution/THIRD-PARTY-NOTICES.md. scripts/release_check.py uses the same list and the same table.
LEAN_RUNTIME = ROOT / "distribution" / "licenses" / "lean-runtime"
LEAN_RUNTIME_LICENCES = ["GPL-3.0.txt", "gcc-COPYING.RUNTIME.txt", "mingw-w64-runtime-COPYING.txt"]
import release_modules  # noqa: E402
LICENCE_FILE = re.compile(r"^(licen[sc]e|copying|copyright|notice|unlicense|authors)", re.I)


def fail(message):
    sys.stderr.write("release_package: " + message + "\n")
    sys.exit(1)


def target():
    """(name of the target, Rust target triple, suffix of executables, kind of archive) of this machine."""
    system, machine = platform.system(), platform.machine().lower()
    if system == "Windows" and machine in ("amd64", "x86_64"):
        return "windows-x86_64", "x86_64-pc-windows-msvc", ".exe", "zip"
    if system == "Linux" and machine in ("amd64", "x86_64"):
        return "linux-x86_64", "x86_64-unknown-linux-gnu", "", "tar.gz"
    if system == "Darwin" and machine in ("arm64", "aarch64"):
        return "macos-arm64", "aarch64-apple-darwin", "", "tar.gz"
    fail(f"{system} {machine} is not one of the supported systems (Windows x86_64, Linux x86_64, macOS arm64)")


def run(args, cwd=None, env=None, stdin=None):
    """The standard output of a program that must end with 0."""
    try:
        done = subprocess.run(args, cwd=cwd, env=env, input=stdin, capture_output=True, timeout=600)
    except OSError as e:
        fail(f"{args[0]} could not be started: {e.strerror}")
    if done.returncode != 0:
        fail(f"{' '.join(str(a) for a in args[:3])} ... ended with {done.returncode}: {done.stderr.decode('utf-8', 'replace').strip()[:2000]}")
    return done.stdout.decode("utf-8", "replace")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def copy(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)


def lean_prefix():
    """The directory of the Lean toolchain formal/ selects."""
    return Path(run(["lean", "--print-prefix"], cwd=ROOT / "formal").strip())


def tool_environment(prefix):
    """The environment in which a Lean program this script starts itself finds the shared libraries of the toolchain
    (`flowtract` names them to the programs it starts)."""
    env = dict(os.environ)
    name, directory = {"Windows": ("PATH", prefix / "bin"), "Darwin": ("DYLD_LIBRARY_PATH", prefix / "lib" / "lean")}.get(
        platform.system(), ("LD_LIBRARY_PATH", prefix / "lib" / "lean"))
    env[name] = str(directory) + (os.pathsep + env[name] if env.get(name) else "")
    return env


def linked_rust_packages(triple):
    """(name, version, licence expression, repository) of every package from a registry that is linked into
    flowtract on this system: reached through normal dependencies, not through a procedural macro."""
    lines = run(["cargo", "tree", "--locked", "--offline", "-p", "flowtract-cli", "--target", triple, "-e", "normal",
                 "--no-dedupe", "--prefix", "depth", "--format", "|{p}|{l}|{r}"], cwd=ROOT).splitlines()
    found, cut = {}, None
    for line in lines:
        if not line.strip():
            continue
        depth, package, licence, repository = (line.split("|") + ["", ""])[:4]
        depth = int(depth)
        if cut is not None and depth > cut:
            continue
        words = package.split(" ")
        proc_macro = "(proc-macro)" in words
        local = any(w.startswith("(") and w not in ("(proc-macro)", "(*)") for w in words)
        cut = depth if proc_macro else None
        if not proc_macro and not local:
            found[(words[0], words[1].lstrip("v"))] = (licence or "(none stated)", repository)
    return [(n, v) + found[(n, v)] for n, v in sorted(found)]


def rust_licences(stage, triple):
    """licenses/rust-crates: the list, and the licence files each linked package ships."""
    out = stage / "licenses" / "rust-crates"
    out.mkdir(parents=True)
    # --filter-platform: only the packages of this target are resolved to a source directory. Without it
    # cargo wants the source of every package of Cargo.lock, also of those that only another system uses
    # and that were never fetched here, and --offline then fails.
    metadata = json.loads(run(["cargo", "metadata", "--format-version", "1", "--locked", "--offline", "--filter-platform", triple], cwd=ROOT))
    where = {(p["name"], p["version"]): Path(p["manifest_path"]).parent for p in metadata["packages"]}
    packages = linked_rust_packages(triple)
    rows, without = [], []
    for name, version, licence, repository in packages:
        directory = where.get((name, version))
        if directory is None:
            fail(f"the Rust package {name} {version} is linked, and cargo metadata does not say where its source is")
        files = sorted(f.name for f in directory.iterdir() if f.is_file() and LICENCE_FILE.match(f.name))
        for f in files:
            copy(directory / f, out / f"{name}-{version}" / f)
        if not files:
            without.append(f"{name} {version}")
        rows.append(f"| {name} | {version} | {licence} | {', '.join(files) if files else '(the package ships none)'} | {repository} |")
    # the standard library: its own account of what it contains, and the standard texts, from the toolchain
    sysroot = Path(run(["rustc", "--print", "sysroot"], cwd=ROOT).strip())
    documents = sysroot / "share" / "doc" / "rust"
    std = []
    if (documents / "COPYRIGHT-library.html").is_file():
        copy(documents / "COPYRIGHT-library.html", out / "rust-std" / "COPYRIGHT-library.html")
        std.append("COPYRIGHT-library.html")
    if (documents / "licenses").is_dir():
        for f in sorted((documents / "licenses").iterdir()):
            if f.is_file():
                copy(f, out / "rust-std" / "licenses" / f.name)
                std.append("licenses/" + f.name)
    if not std:
        fail("the Rust toolchain has no share/doc/rust/COPYRIGHT-library.html and no licence texts: the notices of the standard library cannot be shipped")
    version = run(["rustc", "--version"], cwd=ROOT).strip()
    text = [
        "# Rust packages linked into `bin/flowtract`", "",
        f"Written by scripts/release_package.py for the target `{triple}` from `cargo tree --locked -e normal`",
        "(the packages reached through normal dependencies and not through a procedural macro; Cargo.lock pins",
        "each by checksum). The licence column is the expression each package states in its manifest. The files",
        "named are the licence files the package itself ships, copied unchanged into the directory",
        "`<package>-<version>/` beside this file.", "",
        f"{len(packages)} packages.", "",
        "| package | version | licence | licence files shipped here | source |", "| --- | --- | --- | --- | --- |",
    ] + rows + [""]
    if without:
        text += ["Packages that ship no licence file of their own (only the expression above is known from them):", ""]
        text += [f"- {w}" for w in without]
        text += ["", "Those whose name begins with `wasmtime`, `cranelift` or `pulley` are parts of the Wasmtime repository,",
                 "whose licence file is in the directory of the package `wasmtime` here.", ""]
    text += ["## The Rust standard library", "",
             f"`flowtract` is linked with the standard library of {version} (licence `MIT OR Apache-2.0`).",
             "`rust-std/COPYRIGHT-library.html` is the account of the Rust project itself of what the standard library",
             "contains and under which licences; `rust-std/licenses/` holds the standard licence texts the toolchain",
             "ships (Apache-2.0, MIT and others). Both are copied unchanged from the toolchain the release was built",
             "with.", ""]
    (out / "PACKAGES.md").write_text("\n".join(text), encoding="utf-8", newline="\n")
    return len(packages), without


def stated_licences(notices):
    """{name: SHA-256} of the files of licenses/lean/ as the table of THIRD-PARTY-NOTICES.md states them."""
    return dict(re.findall(r"^\| `licenses/lean/([^`/]+)` \|.*\| ([0-9a-f]{64}) \|$", notices, re.M))


def lean_licences(stage, prefix):
    out = stage / "licenses" / "lean"
    for name in ("LICENSE", "LICENSES"):
        if not (prefix / name).is_file():
            fail(f"the Lean toolchain has no file {name}: the notices of the Lean runtime cannot be shipped")
        copy(prefix / name, out / name)
    notices = (ROOT / "distribution" / "THIRD-PARTY-NOTICES.md").read_text(encoding="utf-8")
    # the versions the notices give are those of one Lean distribution: another toolchain needs them read again
    toolchain = (ROOT / "formal" / "lean-toolchain").read_text(encoding="utf-8").strip().rpartition(":v")[2]
    if f"the ones of Lean {toolchain}." not in notices:
        fail(f"distribution/THIRD-PARTY-NOTICES.md does not give the versions of Lean {toolchain}, the toolchain of formal/lean-toolchain")
    stated = stated_licences(notices)
    there = {f.name for f in LEAN_RUNTIME.iterdir()}
    for names, what in ((there, "the directory distribution/licenses/lean-runtime"),
                        (set(stated), "the table of distribution/THIRD-PARTY-NOTICES.md")):
        if names != set(LEAN_RUNTIME_LICENCES):
            fail(f"{what} and LEAN_RUNTIME_LICENCES differ in {sorted(names ^ set(LEAN_RUNTIME_LICENCES))}: a notice is missing or not accounted for")
    for name in LEAN_RUNTIME_LICENCES:
        if sha256(LEAN_RUNTIME / name) != stated[name]:
            fail(f"distribution/licenses/lean-runtime/{name} does not have the SHA-256 distribution/THIRD-PARTY-NOTICES.md states")
        copy(LEAN_RUNTIME / name, out / name)


def analyzer_licences(stage):
    out = stage / "licenses" / "analyzer-module"
    copy(ROOT / "analyzer" / "THIRD-PARTY-NOTICES.md", out / "THIRD-PARTY-NOTICES.md")
    for f in sorted((ROOT / "analyzer" / "LICENSES").iterdir()):
        copy(f, out / "LICENSES" / f.name)


def package_tag(tag):
    """The tag of the Lean package of the release `tag` (v<version> -> lean-v<version>; owner decision 2026-12-18,
    made by scripts/lean_package_tag.py): the same form `flowtract --version`, `flowtract init` and
    `flowtract upgrade` write (Flowtract.Setup.packageTag)."""
    return "lean-" + tag


def require_entry(git, tag):
    return f'[[require]]\nname = "{LEAN_PACKAGE}"\ngit = "{git}"\nrev = "{package_tag(tag)}"\n'


def examples(stage, git, tag):
    """examples/shop: the two fixture Lean projects, requiring the released Lean package, and the artifacts
    the official command lines wrote."""
    out = stage / "examples" / "shop"
    shop = ROOT / "testdata" / "shop"
    for framework in ("dataform", "dbt"):
        project = shop / framework / "flowtract"
        for path in sorted(project.rglob("*")):
            relative = path.relative_to(project)
            # build outputs, the build area and the manifest of the path dependency stay behind
            if not path.is_file() or relative.parts[0] in (".lake", ".flowtract") or relative.name == "lake-manifest.json":
                continue
            if relative.name == "lakefile.toml":
                text = path.read_text(encoding="utf-8")
                start = text.find("[[require]]")
                if start < 0 or f'name = "{LEAN_PACKAGE}"' not in text[start:] or text.count("[[require]]") != 1:
                    fail(f"{path}: the entry that requires {LEAN_PACKAGE} is not the single [[require]] at the end of the file")
                # the comment lines directly above the entry describe the path dependency of the repository
                head = text[:start].rstrip("\n").split("\n")
                while head and head[-1].startswith("#"):
                    head.pop()
                text = "\n".join(head).rstrip("\n") + "\n\n# The Flowtract Lean package of the release this sample came with.\n" + require_entry(git, tag)
                destination = out / framework / "flowtract" / relative
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_text(text, encoding="utf-8", newline="\n")
            else:
                copy(path, out / framework / "flowtract" / relative)
        (out / framework / "flowtract" / ".gitignore").write_text(".lake/\n.flowtract/\n", encoding="utf-8", newline="\n")
    real = shop / "artifacts" / "real"
    for path in sorted(real.rglob("*")):
        if path.is_file():
            copy(path, out / "artifacts" / path.relative_to(real))


def version_file(stage, tag, version, commit, name, triple, prefix, analyzer_identity):
    env = tool_environment(prefix)
    suffix = ".exe" if os.name == "nt" else ""
    said = run([str(stage / "bin" / ("flowtract" + suffix)), "--version"], env=env)
    if f"release tag: {tag}\n" not in said or f"commit: {commit}\n" not in said:
        fail("bin/flowtract --version does not name the tag and the commit given here: the executable was not built "
             "with FLOWTRACT_RELEASE_TAG and FLOWTRACT_RELEASE_COMMIT set to them. It printed:\n" + said)
    if f'rev = "{package_tag(tag)}"' not in said:
        fail(f"bin/flowtract --version does not name the Lean package tag {package_tag(tag)}, which the sample, VERSION "
             "and README.txt name. It printed:\n" + said)
    module = re.search(r"analyzer module: sha256 ([0-9a-f]{64}) \(descriptor set: sha256 ([0-9a-f]{64})\)", said)
    if not module:
        fail("bin/flowtract --version names no analyzer module: the executable was built without the analyzer bundle")
    committed = {}
    for line in (ROOT / "analyzer" / "bundle.sha256").read_text(encoding="utf-8").splitlines():
        if line.strip():
            digest, file = line.split()
            committed[file.lstrip("*")] = digest
    if module.group(1) != committed.get("flowtract_analyzer.wasm") or module.group(2) != committed.get("flowtract_analyzer.desc"):
        fail("the analyzer module built into bin/flowtract is not the one analyzer/bundle.sha256 names")
    identity = json.loads(run([str(stage / "bin" / ("flowtract-verify" + suffix)), "--identity"], env=env, stdin=b""))
    lines = [
        ("name", "flowtract"),
        ("version", version),
        ("status", "development build (pre-release); not a stable version"),
        ("release-tag", tag),
        ("commit", commit),
        ("target", name),
        ("rust-target", triple),
        ("repository", REPOSITORY),
        ("lean-package", f'name = "{LEAN_PACKAGE}", git = "{REPOSITORY}", rev = "{package_tag(tag)}"'),
        ("lean-toolchain", (ROOT / "formal" / "lean-toolchain").read_text(encoding="utf-8").strip()),
        ("lean", identity["lean"]),
        ("semantics-digest", identity["semanticsDigest"]),
        ("acceptance", identity["acceptance"]),
        ("analyzer-module-sha256", module.group(1)),
        ("analyzer-descriptor-sha256", module.group(2)),
    ]
    if analyzer_identity is not None:
        answer = json.loads(Path(analyzer_identity).read_text(encoding="utf-8"))
        analyzer = answer.get("identity", {}).get("analyzer", {})
        if analyzer.get("moduleSha256") != module.group(1):
            fail("--analyzer-identity: the answer was not made with the analyzer module of bin/flowtract")
        for key, label in (("identity", "analyzer-module-identity"), ("runtime", "analyzer-runtime")):
            if key in analyzer:
                value = analyzer[key]
                lines.append((label, ", ".join(value.split()) if isinstance(value, str) else json.dumps(value, sort_keys=True, separators=(",", ":"))))
    # the compiled modules of the formal package, which `flowtract init` and `flowtract upgrade` place
    roots = sorted(set(identity["semanticsModules"]) | release_modules.user_roots(stage / "examples"))
    leantar = prefix / "bin" / ("leantar" + suffix)
    count, digest = release_modules.pack(stage, stage.parent / "modules", roots, leantar, fail)
    # they are the ones the verifier of this archive accepts, and not of another state of formal/.lake/build
    others = json.loads(run([str(stage / "bin" / ("flowtract-verify" + suffix)), "--not-of-tool", str(ROOT / "formal" / ".lake" / "build" / "lib" / "lean")],
                            env=env, stdin="".join(f"{m}\n" for m in sorted(release_modules.closure(roots))).encode("utf-8")))
    if others:
        fail(f"{len(others)} compiled modules in formal/.lake/build are not the ones bin/flowtract-verify was built with ({', '.join(others[:5])}): build formal/ again as a whole")
    lines += [("package-modules", str(count)), ("package-modules-sha256", digest)]
    lines.append(("package-module-roots", ", ".join(roots)))
    for file in EXECUTABLES:
        lines.append((f"sha256 bin/{file}{suffix}", sha256(stage / "bin" / (file + suffix))))
    text = "".join(f"{k}: {v}\n" for k, v in lines)
    # the record of the build of the analyzer's machine code, as the executable itself states it
    record = json.loads(run([str(stage / "bin" / ("flowtract" + suffix)), "build-record"], env=env))
    code = record.get("analyzer", {}).get("machineCode", {})
    if record.get("target") != triple or code.get("target") != triple:
        fail(f"bin/flowtract build-record names the target {record.get('target')} / {code.get('target')}, and this archive is for {triple}")
    if code.get("made") != "precompiled-embedded" or record.get("analyzer", {}).get("moduleSha256") != module.group(1):
        fail("bin/flowtract build-record does not state embedded machine code compiled from the committed analyzer module")
    text += f"analyzer-machine-code-sha256: {code.get('sha256')}\n"
    text += "build-record: " + json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n"
    # everything the executable says about itself, as it printed it (indented: these are not keys of this file);
    # what later builds add to that output (the machine code of the analyzer, its target) arrives here unchanged
    text += "flowtract --version printed:\n" + "".join(f"    {line}\n" for line in said.splitlines())
    text += ("\nThe version, the tag and the commit say where this build comes from. They identify nothing that is\n"
             "verified: a result of Flowtract is bound to content (the digests in the answers of translate and in the\n"
             "report of verify). The semantics digest above is the one `flowtract verify` compares with the digest of\n"
             "the Flowtract Lean package a project is built against.\n")
    (stage / "VERSION").write_text(text, encoding="utf-8", newline="\n")
    return said


def archive(stage, out, kind, epoch):
    """The archive of the directory `stage`, with the entries in sorted order."""
    top = stage.name
    files = sorted(p for p in stage.rglob("*") if p.is_file())
    executable = lambda p: p.relative_to(stage).parts[0] == "bin"
    if kind == "zip":
        path = out / (top + ".zip")
        when = time.gmtime(epoch)[:6]
        with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for p in files:
                info = zipfile.ZipInfo(top + "/" + p.relative_to(stage).as_posix(), when)
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = ((stat.S_IFREG | (0o755 if executable(p) else 0o644)) << 16)
                with open(p, "rb") as source, z.open(info, "w", force_zip64=True) as sink:
                    shutil.copyfileobj(source, sink, 1 << 20)
    else:
        path = out / (top + ".tar.gz")
        with tarfile.open(path, "w:gz", compresslevel=9, format=tarfile.PAX_FORMAT) as t:
            for p in files:
                info = tarfile.TarInfo(top + "/" + p.relative_to(stage).as_posix())
                info.size = p.stat().st_size
                info.mode = 0o755 if executable(p) else 0o644
                info.mtime = epoch
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                with open(p, "rb") as source:
                    t.addfile(info, source)
    digest = sha256(path)
    Path(str(path) + ".sha256").write_text(f"{digest}  {path.name}\n", encoding="utf-8", newline="\n")
    return path, digest, len(files)


def main():
    parser = argparse.ArgumentParser(description="Assembles the archive of a development release for this system.")
    parser.add_argument("--tag", required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--analyzer-identity")
    parser.add_argument("--require-git", default=REPOSITORY)
    a = parser.parse_args()

    tag = re.fullmatch(r"v(\d+\.\d+\.\d+-dev\.\d+)", a.tag)
    if not tag:
        fail(f"the tag {a.tag} is not of the form v<major>.<minor>.<patch>-dev.<number>: only development builds are released")
    version = tag.group(1)
    workspace = re.search(r'^\[workspace\.package\]\s*\nversion = "([^"]+)"', (ROOT / "Cargo.toml").read_text(encoding="utf-8"), re.M)
    if not workspace or not version.startswith(workspace.group(1) + "-dev."):
        fail(f"the tag {a.tag} is not a development build of the version of Cargo.toml ({workspace.group(1) if workspace else 'not found'})")
    if not re.fullmatch(r"[0-9a-f]{40}", a.commit):
        fail("--commit is not a full commit identifier (40 hexadecimal digits)")

    name, triple, suffix, kind = target()
    out = Path(a.out).resolve()
    stage = out / "stage" / f"flowtract-{version}-{name}"
    if stage.exists():
        shutil.rmtree(stage)
    stage.mkdir(parents=True)

    # --- the executables
    sources = {"flowtract": ROOT / "target" / "release"}
    for file in EXECUTABLES:
        source = sources.get(file, ROOT / "formal" / ".lake" / "build" / "bin") / (file + suffix)
        if not source.is_file():
            fail(f"{source.relative_to(ROOT)} is not there: build it first")
        data = source.read_bytes()
        for mark in COMPILER_MARKS:
            if mark in data:
                fail(f"{source.relative_to(ROOT)} contains a compiler (the text {mark.decode()} occurs in it): it was built "
                     "with the feature `compile` of the analyzer package unified in (scripts/check_no_compiler.py). "
                     "Build it again with a plain `cargo build --release`.")
        if file != "flowtract":
            for problem in lean_program_problems(data):
                fail(f"{source.relative_to(ROOT)} {problem}")
        copy(source, stage / "bin" / (file + suffix))
        os.chmod(stage / "bin" / (file + suffix), 0o755)

    # --- licences and notices
    prefix = lean_prefix()
    copy(ROOT / "LICENSE", stage / "LICENSE")
    copy(ROOT / "NOTICE", stage / "NOTICE")
    copy(ROOT / "CHANGELOG.md", stage / "CHANGELOG.md")
    copy(ROOT / "distribution" / "THIRD-PARTY-NOTICES.md", stage / "THIRD-PARTY-NOTICES.md")
    analyzer_licences(stage)
    copy(ROOT / "viewer" / "NOTICES.txt", stage / "licenses" / "viewer-module" / "NOTICES.txt")
    lean_licences(stage, prefix)
    packages, without = rust_licences(stage, triple)

    # --- the sample, the identity, the installation text
    examples(stage, a.require_git, a.tag)
    # the Agent Skill: a thin list of steps over `flowtract describe` and `flowtract instruct`
    copy(ROOT / "skills" / "flowtract" / "SKILL.md", stage / "skills" / "flowtract" / "SKILL.md")
    # the user guides: the two the instructions of `flowtract instruct` point to, and that of `flowtract assess`
    for guide in ("verify-guide.md", "translate-guide.md", "assess-guide.md"):
        copy(ROOT / "docs" / guide, stage / "docs" / guide)
    said = version_file(stage, a.tag, version, a.commit, name, triple, prefix, a.analyzer_identity)
    readme = (ROOT / "distribution" / "README.txt").read_text(encoding="utf-8")
    for key, value in (("@TAG@", a.tag), ("@PACKAGE_TAG@", package_tag(a.tag)), ("@VERSION@", version), ("@TARGET@", name), ("@COMMIT@", a.commit),
                       ("@TOOLCHAIN@", (ROOT / "formal" / "lean-toolchain").read_text(encoding="utf-8").strip()),
                       ("@TOP@", stage.name), ("@GIT@", a.require_git)):
        readme = readme.replace(key, value)
    if re.search(r"@[A-Z_]+@", readme):
        fail("distribution/README.txt has a placeholder this script does not know")
    (stage / "README.txt").write_text(readme, encoding="utf-8", newline="\n")

    epoch = int(os.environ.get("SOURCE_DATE_EPOCH") or time.time())
    path, digest, count = archive(stage, out, kind, epoch)
    size = lambda p: sum(f.stat().st_size for f in p.rglob("*") if f.is_file()) if p.is_dir() else p.stat().st_size
    print(said.strip())
    print(f"\n{path.name}: {path.stat().st_size} bytes, sha256 {digest}; {count} files, {size(stage)} bytes unpacked")
    for part in sorted(stage.iterdir()):
        print(f"  {part.name + ('/' if part.is_dir() else ''):28} {size(part):>12} bytes")
    print(f"  Rust packages linked for {triple}: {packages} ({len(without)} ship no licence file of their own)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except OSError as e:
        # Windows refuses paths of 260 characters and more (of 248 for a directory) unless long paths are switched on
        longest = max((len(str(f)) for f in (e.filename, e.filename2) if f), default=0)
        if os.name != "nt" or longest < 248:
            raise
        fail(f"{e.strerror}: a path of {longest} characters, and Windows allows 259 for a file and 247 for a directory. "
             "Name a shorter directory with --out")

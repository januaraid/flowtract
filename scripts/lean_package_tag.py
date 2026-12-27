#!/usr/bin/env python3
"""Generates, in a local Git repository, the commit of the distributable Lean package of a release of Flowtract
and, when asked, the tag `lean-v<version>` on it. Nothing is pushed.

    python scripts/lean_package_tag.py --repo <git dir> --source-tag v<version> [--source-commit <40 hex>]
        [--create-tag] [--check-remote <remote>] [--tree-out <dir>]

What the package is. The development repository is the only source: the package is computed from one commit of
it, the commit the release tag `v<version>` names, and is never edited by hand. It holds

    LICENSE, NOTICE, .gitattributes            from the root of the source commit, byte for byte
    lean-toolchain, lake-manifest.json         from formal/ of the source commit, byte for byte
    Flowtract.lean, Flowtract/**               from formal/ of the source commit, byte for byte
    lakefile.toml                              formal/lakefile.toml of the source commit cut down mechanically to
                                               its header (name, version, default targets, Lean options) and its
                                               one library `Flowtract`; the executables of the product and the
                                               libraries only they use are left out
    README.md                                  generated: the source tag and commit, and how to require the package

so that a Lean project requires it with the standard dependency resolution of Lake:

    [[require]]
    name = "flowtract-formal"
    git = "https://github.com/januaraid/flowtract"
    rev = "lean-v<version>"

The commit has no parent (it shares no history with the development branch), and its author, committer, dates
and message are taken from the source commit and the tag names, so that the same source commit gives the same
commit id on any machine with Git (blobs and trees are content-addressed; the generated files are fixed text).
Anyone can therefore regenerate a published package tag and compare commit ids (`--verify`, below, or simply run
the script without --create-tag and compare the printed id with `git rev-parse lean-v<version>`).

The tag is lightweight (owner decision 2026-12-19): its object is the package commit, whose message names the source
tag and the full id of the source commit.

Rules about tags (the script refuses with exit code 1):
  - the source tag must exist and, when --source-commit is given, name that commit;
  - an existing local tag `lean-v<version>` is never moved or rewritten: if it names the commit this run computes,
    the script says so and ends with 0; if it names another commit, it refuses;
  - with --check-remote <remote>, the exact reference refs/tags/lean-v<version> of that remote is read
    (`git ls-remote --tags`, read-only): the script prints "remote <remote>: same tag present" only when it names
    the commit this run computes; a missing tag or one that names another commit is refused (exit 1).
The script never pushes, never deletes a tag and never changes a branch or the working tree.

--tree-out <dir>: also writes the files of the package into <dir> (which must not exist), to look at them.

Exit codes: 0 done (or already present and identical), 1 refused or failed, 2 wrong use.
This is a tool of this repository, not a function of the product.
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PACKAGE_NAME = "flowtract-formal"
REPOSITORY = "https://github.com/januaraid/flowtract"
ROOT_FILES = ["LICENSE", "NOTICE", ".gitattributes"]
FORMAL_FILES = ["lean-toolchain", "lake-manifest.json", "Flowtract.lean"]
FORMAL_TREES = ["Flowtract"]
VERSION_TAG = re.compile(r"^v(\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?)$")


def fail(message, code=1):
    sys.stdout.flush()
    sys.stderr.write("lean_package_tag: " + message + "\n")
    sys.exit(code)


GIT_PLACES = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE")


def git(repo, *args, data=None, env=None, check=True):
    # without the variables that name a repository whatever the directory is (a hook of git sets some of them)
    full_env = {k: v for k, v in os.environ.items() if k not in GIT_PLACES}
    full_env.update(env or {})
    p = subprocess.run(["git", "-C", str(repo), *args], input=data, capture_output=True, env=full_env)
    if check and p.returncode != 0:
        fail(f"git {' '.join(args)} ended with {p.returncode}: {p.stderr.decode(errors='replace').strip()}")
    return p


def own_root(repo):
    """git, started in `repo`, works on the repository whose root is `repo`, and not on one above it (git goes on to
    the directories above when `repo` holds no repository it accepts). The root of the working tree and the directory
    of the repository are compared: `.git` there, or, in a worktree, the place its file `.git` names. Asked before
    anything is written."""
    if not repo.is_dir():
        fail(f"{repo} is not a directory")
    p = git(repo, "rev-parse", "--show-toplevel", "--absolute-git-dir", check=False)
    root, _, at = p.stdout.decode(errors="replace").strip().partition("\n")
    if p.returncode != 0 or not root or not at:
        fail(f"{repo} is not the root of a working tree git accepts: nothing was written ({p.stderr.decode(errors='replace').strip()})")
    if not os.path.samefile(root, repo):
        fail(f"git, started in {repo}, works on the repository {root}: give the root of the repository itself with --repo; nothing was written")
    own = repo / ".git"
    if own.is_file():
        own = repo / own.read_text(encoding="utf-8").strip().removeprefix("gitdir: ")
    if not own.is_dir() or not os.path.samefile(at.strip(), own):
        fail(f"git, started in {repo}, works on the repository in {at.strip()}, which is not the one of that directory; nothing was written")


def out(repo, *args, **kw):
    return git(repo, *args, **kw).stdout.decode().strip()


def blob(repo, data):
    return out(repo, "hash-object", "-w", "--stdin", data=data)


def entries(repo, commit, path):
    """[(mode, type, id, path)] of `path` in `commit`, recursively; path relative to the root of the commit."""
    raw = git(repo, "ls-tree", "-r", "-z", "--full-tree", commit, "--", path).stdout
    result = []
    for item in raw.split(b"\0"):
        if not item:
            continue
        meta, name = item.split(b"\t", 1)
        mode, kind, oid = meta.decode().split(" ")
        result.append((mode, kind, oid, name.decode()))
    return result


def one_file(repo, commit, path):
    found = [e for e in entries(repo, commit, path) if e[3] == path]
    if len(found) != 1 or found[0][1] != "blob" or found[0][0] not in ("100644", "100755"):
        fail(f"{path} is not one regular file in {commit}")
    return found[0]


def cut_lakefile(text):
    """The header of formal/lakefile.toml (everything before its first table) and its `Flowtract` library.

    The memory limit of our own builds (`weakLeanArgs`) and what our own programs export (`moreLeancArgs`) are left out: they
    are no property of the package.
    Fails closed: the header must name the package `flowtract-formal` and set no other key than that one and the four the
    package needs, and the library must be the plain one (`name = "Flowtract"` and nothing else)."""
    lines = text.split("\n")
    first = next((i for i, l in enumerate(lines) if l.startswith("[")), None)
    if first is None:
        fail("formal/lakefile.toml has no table")
    header = [l for l in lines[:first] if not l.startswith(("weakLeanArgs =", "moreLeancArgs ="))]
    while header and (header[-1].strip() == "" or header[-1].startswith("#")):
        header.pop()
    keys = [l.split("=", 1)[0].strip() for l in header if l.strip() and not l.startswith("#")]
    if sorted(keys) != sorted(["name", "version", "defaultTargets", "leanOptions"]):
        fail(f"the header of formal/lakefile.toml sets {keys}; the script knows name, version, defaultTargets, leanOptions only")
    if f'name = "{PACKAGE_NAME}"' not in header:
        fail(f'formal/lakefile.toml does not name the package "{PACKAGE_NAME}"')
    if 'defaultTargets = ["Flowtract"]' not in header:
        fail('formal/lakefile.toml does not have defaultTargets = ["Flowtract"]')
    # the library: the table [[lean_lib]] whose body is exactly name = "Flowtract"
    blocks, current = [], None
    for l in lines[first:]:
        if l.startswith("["):
            current = [l]
            blocks.append(current)
        elif current is not None and l.strip() and not l.startswith("#"):
            current.append(l)
    library = [b for b in blocks if b[0] == "[[lean_lib]]" and 'name = "Flowtract"' in b[1:]]
    if len(library) != 1 or library[0] != ["[[lean_lib]]", 'name = "Flowtract"']:
        fail('formal/lakefile.toml does not have exactly one plain [[lean_lib]] name = "Flowtract"')
    return ("# Generated by scripts/lean_package_tag.py from formal/lakefile.toml of the source commit named in\n"
            "# README.md. Do not edit: the development repository is the source.\n"
            + "\n".join(header) + "\n\n[[lean_lib]]\nname = \"Flowtract\"\n")


def readme(version, source_tag, source_commit, toolchain):
    return f"""# Flowtract Lean package {version}

This tree is the Lean package `{PACKAGE_NAME}` (the formal specification of Flowtract, library `Flowtract`) of the
release `{source_tag}`, generated mechanically from the commit `{source_commit}` of
{REPOSITORY} by `scripts/lean_package_tag.py`. It is not edited by hand: the development repository is the
source, and the same source commit gives the same commit of this package.

Require it from a Lean project (`lakefile.toml`); `lake update` pins the commit in `lake-manifest.json`:

```toml
[[require]]
name = "{PACKAGE_NAME}"
git = "{REPOSITORY}"
rev = "lean-v{version}"
```

Use the package of the release of the `flowtract` executable you run: a project built against another version
of this package is refused by `flowtract verify`. Lean toolchain: `{toolchain.strip()}`.

Licence: Apache License 2.0 (`LICENSE`, `NOTICE`). Documentation: the README of the source commit.
"""


def build_tree(repo, source_commit, version, source_tag, index):
    """Writes the package into a temporary index and returns (tree id, [(path, blob id, mode)])."""
    files = []
    for name in ROOT_FILES:
        mode, _, oid, _ = one_file(repo, source_commit, name)
        files.append((name, oid, mode))
    for name in FORMAL_FILES:
        mode, _, oid, _ = one_file(repo, source_commit, "formal/" + name)
        files.append((name, oid, mode))
    for tree in FORMAL_TREES:
        found = entries(repo, source_commit, "formal/" + tree)
        if not found:
            fail(f"formal/{tree} is empty in {source_commit}")
        for mode, kind, oid, path in found:
            if kind != "blob" or mode not in ("100644", "100755"):
                fail(f"{path} is not a regular file (mode {mode}); the package holds regular files only")
            files.append((path[len("formal/"):], oid, mode))
    lakefile = git(repo, "cat-file", "blob", f"{source_commit}:formal/lakefile.toml").stdout.decode()
    toolchain = git(repo, "cat-file", "blob", f"{source_commit}:formal/lean-toolchain").stdout.decode()
    files.append(("lakefile.toml", blob(repo, cut_lakefile(lakefile).encode()), "100644"))
    files.append(("README.md", blob(repo, readme(version, source_tag, source_commit, toolchain).encode()), "100644"))
    names = [f[0] for f in files]
    if len(set(names)) != len(names):
        fail("two files of the package have the same path")
    env = {"GIT_INDEX_FILE": str(index)}
    info = "".join(f"{mode} {oid}\t{path}\n" for path, oid, mode in sorted(files))
    git(repo, "update-index", "--add", "--index-info", data=info.encode(), env=env)
    tree = out(repo, "write-tree", env=env)
    return tree, sorted(files)


def make_commit(repo, tree, source_commit, version, source_tag):
    fmt = out(repo, "show", "-s", "--format=%an%x00%ae%x00%ad%x00%cn%x00%ce%x00%cd", "--date=raw", source_commit)
    an, ae, ad, cn, ce, cd = fmt.split("\0")
    message = (f"Flowtract Lean package {version}\n\n"
               f"Generated by scripts/lean_package_tag.py from {source_tag} ({source_commit}).\n"
               f"Source: {REPOSITORY}\n")
    env = {"GIT_AUTHOR_NAME": an, "GIT_AUTHOR_EMAIL": ae, "GIT_AUTHOR_DATE": ad,
           "GIT_COMMITTER_NAME": cn, "GIT_COMMITTER_EMAIL": ce, "GIT_COMMITTER_DATE": cd}
    # no signing and no configured template: the commit object is a function of the inputs
    return out(repo, "-c", "commit.gpgSign=false", "commit-tree", tree, "-F", "-",
               data=message.encode(), env=env)


def write_tree_out(repo, files, dest):
    dest = Path(dest)
    if dest.exists():
        fail(f"{dest} exists; --tree-out writes into a new directory only", 2)
    for path, oid, _ in files:
        target = dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(git(repo, "cat-file", "blob", oid).stdout)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", required=True)
    ap.add_argument("--source-tag", required=True)
    ap.add_argument("--source-commit")
    ap.add_argument("--create-tag", action="store_true")
    ap.add_argument("--check-remote")
    ap.add_argument("--tree-out")
    a = ap.parse_args()
    m = VERSION_TAG.match(a.source_tag)
    if not m:
        fail(f"{a.source_tag!r} is not a release tag v<major>.<minor>.<patch>[-<pre-release>]", 2)
    version = m.group(1)
    package_tag = "lean-v" + version
    repo = Path(a.repo)
    own_root(repo)
    tagged = git(repo, "rev-parse", "-q", "--verify", f"refs/tags/{a.source_tag}^{{commit}}", check=False)
    if tagged.returncode != 0:
        fail(f"the source tag {a.source_tag} does not exist in {repo}")
    source_commit = tagged.stdout.decode().strip()
    if a.source_commit and a.source_commit != source_commit:
        fail(f"the source tag {a.source_tag} names {source_commit}, not {a.source_commit}")

    with tempfile.TemporaryDirectory() as tmp:
        tree, files = build_tree(repo, source_commit, version, a.source_tag, Path(tmp) / "index")
    commit = make_commit(repo, tree, source_commit, version, a.source_tag)
    longest = max(files, key=lambda f: len(f[0]))[0]
    size = sum(int(out(repo, "cat-file", "-s", oid)) for _, oid, _ in files)
    print(f"package commit {commit} (tree {tree}) from {a.source_tag} {source_commit}")
    print(f"files {len(files)}, bytes {size}, longest path {len(longest)} characters ({longest})")
    if a.tree_out:
        write_tree_out(repo, files, a.tree_out)

    existing = git(repo, "rev-parse", "-q", "--verify", f"refs/tags/{package_tag}^{{commit}}", check=False)
    if a.check_remote:
        listed = out(repo, "ls-remote", "--tags", a.check_remote, f"refs/tags/{package_tag}", f"refs/tags/{package_tag}^{{}}")
        refs = dict(reversed(line.split("\t")) for line in listed.splitlines())
        # an annotated tag is listed twice; the line with ^{} names the commit it points to
        remote = refs.get(f"refs/tags/{package_tag}^{{}}", refs.get(f"refs/tags/{package_tag}"))
        if remote is None:
            print(f"remote {a.check_remote}: no {package_tag}")
            fail(f"the remote {a.check_remote} has no tag {package_tag}: push it (made by --create-tag) before the product tag")
        if remote != commit:
            print(f"remote {a.check_remote}: {package_tag} at {remote}")
            fail(f"the remote {a.check_remote} has {package_tag} at {remote}, not at {commit}: a published tag is never rewritten")
        print(f"remote {a.check_remote}: same tag present")
    if existing.returncode == 0:
        present = existing.stdout.decode().strip()
        if present != commit:
            fail(f"the local tag {package_tag} names {present}, not {commit}: an existing tag is never rewritten")
        print(f"tag {package_tag} already names this commit; nothing changed")
        return
    if a.create_tag:
        # the reference itself, not `git tag`, which a setting of the user can turn into a signed, annotated tag;
        # the empty old value: only if there is no such tag
        git(repo, "update-ref", f"refs/tags/{package_tag}", commit, "")
        print(f"tag {package_tag} created locally (not pushed)")
    else:
        print(f"no tag created (give --create-tag to create {package_tag} locally)")


if __name__ == "__main__":
    main()

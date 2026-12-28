#!/usr/bin/env python3
"""The compiled modules of the formal package a release archive carries, so that the first verification of a user need
not compile them (`flowtract init` and `flowtract upgrade --apply yes` place them: formal/Flowtract/Setup.lean, `placement`).

scripts/release_package.py packs them from the build of this checkout, scripts/release_check.py checks the set. Which
modules: the import closure of the roots, never a list kept by hand. The roots are the modules that define the semantics
(`flowtract-verify --identity`, `semanticsModules`: every verification loads them) and what the sample projects and the
templates of `flowtract init` import. VERSION names them (`package-module-roots`).

Layout, that of the build directory of the package (what Lake looks for there):

    lib/package/lib/lean/<module>.trace     the build record of Lake: the hash of the source, options, toolchain and imports the
                                            module was compiled from, and the hashes of what came out. Its log and its list of
                                            inputs, which name paths of the build machine, are left out; Lake does not need them
    lib/package/ir/<module>.ltar            the compiled module (.olean, .ilean, .c), packed by `leantar` of the Lean toolchain

`leantar` has a form of its own for an .olean, much smaller than the general one, which it writes and reads by a recursion as deep as
the data of the module is nested. A module that grows overflows the stack: when it is packed, and also when Lake unpacks it at the
user's, which happens in the main thread too (1 MiB on Windows). So a module nested deeper than `DEEP` is packed in the form `leantar`
has for every other file (zstd, no recursion) and reads as well. It chooses the form by the ending of the name; the file is given to it
under another ending (`PLAIN`), and the name in the packed file, which nothing refers to by position, is set right afterwards. The depth
is computed from the .olean, so that every system chooses the same. Then `unpacked` unpacks every module as Lake does, with half of that
stack, and compares what comes out with what was compiled: a module that comes too near the limit stops the packaging and no user.

The compiled modules do not depend on the system: compiled from the same source by the same toolchain on Windows and on macOS, all
that were compared had the same bytes. So VERSION also names one digest of the set (`package-modules-sha256`), and
scripts/release_check.py refuses archives of one release whose digests differ: each system's build confirms the others.

Lake unpacks a module when the record names the hash it computes itself for the project, and compiles it otherwise.
This is a tool of this repository, not a function of the product.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
from array import array
from pathlib import Path

import check_no_local_paths

ROOT = Path(__file__).resolve().parent.parent
FORMAL = ROOT / "formal"
PLACE = "lib/package"
PLAIN = ".olean-plain"
# leantar 0.1.20 packed a module of depth 3189 on Windows, and overflowed at 3904; unpacking takes about half of what packing takes
DEEP = 1000
STACK = 512 * 1024  # bytes


def imports(module):
    """The modules of the package the source of `module` imports; none when the package has no such module."""
    source = FORMAL / (module.replace(".", "/") + ".lean")
    if not source.is_file():
        return None
    return imported(source.read_text(encoding="utf-8"))


def imported(text):
    found = []
    for line in re.sub(r"/-.*?-/", "", text, flags=re.S).splitlines():
        line = line.split("--")[0].strip()
        named = re.fullmatch(r"(?:public )?(?:meta )?import (?:all )?(.+)", line)
        if named:
            found += named.group(1).split()
        elif line and line != "module":
            break
    return found


def closure(roots):
    """The roots and every module of the package they import, directly or not."""
    seen, waiting = set(), list(roots)
    while waiting:
        module = waiting.pop()
        if module in seen:
            continue
        further = imports(module)
        if further is not None:
            seen.add(module)
            waiting += further
    return seen


def user_roots(examples):
    """What the sample projects below `examples` and the templates of `flowtract init` import of the package."""
    texts = [p.read_text(encoding="utf-8") for p in sorted(examples.rglob("*.lean"))]
    found = {m for text in texts for m in imported(text)}
    found |= set(re.findall(r'"import (Flowtract\.[A-Za-z.]+)"', (FORMAL / "Flowtract" / "Setup.lean").read_text(encoding="utf-8")))
    return {m for m in found if imports(m) is not None}


def carried(names):
    """(the modules with a record, the modules with a packed file, what is neither) of the relative paths below PLACE."""
    records, packed, other = set(), set(), []
    for name in names:
        record, file = re.fullmatch(r"lib/lean/(.+)\.trace", name), re.fullmatch(r"ir/(.+)\.ltar", name)
        if record:
            records.add(record.group(1).replace("/", "."))
        elif file:
            packed.add(file.group(1).replace("/", "."))
        else:
            other.append(name)
    return records, packed, other


def pack(stage, work, roots, leantar, fail):
    """Writes the modules into the archive tree `stage`; `work` is a directory of its own, removed afterwards."""
    build = FORMAL / ".lake" / "build"
    modules = closure(roots)
    lacking = sorted(r for r in roots if r not in modules)
    if lacking:
        fail(f"the package has no module {lacking[0]}")
    # Lake's own account of what each root imports must be the same set as the one read from the sources
    recorded = set(roots)
    for root in roots:
        setup = json.loads((build / "ir" / (root.replace(".", "/") + ".setup.json")).read_text(encoding="utf-8"))
        recorded |= {m for m in setup["importArts"] if imports(m) is not None}
    if recorded != modules:
        fail(f"the imports of the sources and of the build records differ: {sorted(recorded ^ modules)[:5]}")
    wanted = [(what, check_no_local_paths.lower_ascii(needle)) for what, needle in check_no_local_paths.needles()]
    if not wanted:
        fail("no directory of this machine is long enough to be looked for in the compiled modules")
    out = stage / PLACE
    shutil.rmtree(work, ignore_errors=True)
    plain = 0
    for module in sorted(modules):
        path = Path(module.replace(".", "/"))
        compiled, c = build / "lib" / "lean" / path.parent, build / "ir" / path.parent
        name = path.name
        record = json.loads((compiled / (name + ".trace")).read_text(encoding="utf-8"))
        if not record.get("outputs"):
            fail(f"the build record of {module} names no outputs: build the package again")
        kept = {"schemaVersion": record["schemaVersion"], "synthetic": False, "outputs": record["outputs"],
                "log": [], "inputs": [], "depHash": record["depHash"]}
        # one place for what lies in lib/lean and one for what lies in ir: Lake unpacks with these two bases
        here = work / path.parent
        here.mkdir(parents=True, exist_ok=True)
        (here / (name + ".trace")).write_text(json.dumps(kept), encoding="utf-8", newline="\n")
        for source in (compiled / (name + ".olean"), compiled / (name + ".ilean"), c / (name + ".c")):
            data = check_no_local_paths.lower_ascii(source.read_bytes())
            for what, needle in wanted:
                if needle in data:
                    fail(f"{source.name} of {module} contains {what}")
        nested = depth((compiled / (name + ".olean")).read_bytes())
        given = ".olean" if nested is not None and nested <= DEEP else PLAIN
        plain += given == PLAIN
        for ending, given_ending in ((".olean", given), (".ilean", ".ilean")):
            os.link(compiled / (name + ending), here / (name + given_ending))
        packed = out / "ir" / path.parent / (name + ".ltar")
        packed.parent.mkdir(parents=True, exist_ok=True)
        done = subprocess.run([str(leantar), "-s", "-C", str(here), "-C", str(c), str(packed), name + ".trace", "-i", "0", name + given,
                               "-i", "0", name + ".ilean", "-i", "1", name + ".c"], capture_output=True)
        if done.returncode != 0 or not packed.is_file():
            fail(f"leantar could not pack {module}: {done.stderr.decode('utf-8', 'replace').strip()[:500]}")
        if given == PLAIN:
            # the name, its end and the mark of the form (0: zstd)
            data, entry = packed.read_bytes(), (name + PLAIN).encode("utf-8") + b"\0\0"
            if data.count(entry) != 1:
                fail(f"leantar did not pack {module} in the form that was expected: read its source again (scripts/release_modules.py)")
            packed.write_bytes(data.replace(entry, (name + ".olean").encode("utf-8") + b"\0\0"))
        there = out / "lib" / "lean" / path.parent / (name + ".trace")
        there.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(here / (name + ".trace"), there)
    print(f"{plain} of {len(modules)} modules are nested deeper than {DEEP} and packed in the general form", flush=True)
    unpacked(modules, build, out, work / "unpacked", leantar, fail)
    shutil.rmtree(work)
    return len(modules), digest({p.relative_to(out).as_posix(): p for p in out.rglob("*") if p.is_file()})


def depth(data):
    """How deep the objects of an .olean are nested (Lean's compacted objects, version 2: an object lies after all it refers to); None
    when something in it is not known here."""
    if data[:6] != b"olean\2" or len(data) % 8:
        return None
    words = memoryview(data).cast("Q")
    first = 12  # the header has 96 bytes, with the address the file is loaded at in word 10
    base, depths, at, deepest = words[10] >> 3, array("I", bytes(4 * len(words))), first, 0
    while at < len(words):
        head = words[at]
        tag, size, refers = head >> 56, head >> 35 & 0x1FFF, ()
        if tag < 244:  # a constructor: its size, its number of references
            refers = words[at + 1:at + 1 + (head >> 48 & 0xFF)]
        elif tag == 246:  # an array
            size = 3 + words[at + 1]
            refers = words[at + 3:at + size]
        elif tag == 248 and head >> 48 & 0xFF == 1:  # an array of bytes (one of larger elements is not known here)
            size = 3 + (words[at + 2] + 7 >> 3)
        elif tag == 249:  # a string
            size = 4 + (words[at + 2] + 7 >> 3)
        elif tag == 250 and data[6] & 1:  # a large number of GMP
            size = 3 + (words[at + 1] & 0xFFFFFFFF)
        elif tag in (251, 252, 253):  # a thunk, a task, a reference
            refers = words[at + 1:at + 2]
        else:
            return None
        nested = 0
        for word in refers:
            if not word & 1:  # otherwise a small number
                to = (word >> 3) - base
                if not first <= to < at:
                    return None
                nested = max(nested, depths[to])
        depths[at] = nested + 1
        deepest = max(deepest, nested + 1)
        if size == 0:
            return None
        at += size
    return deepest


def unpacked(modules, build, out, into, leantar, fail):
    """Unpacks every module as Lake does (Module.unpackLtar) and compares it with the build it was packed from."""
    # one call with all files: for a single file leantar works in its main thread, and RUST_MIN_STACK has no effect there
    asked, dep_hash = [], "0123456789abcdef"
    for module in sorted(modules):
        path = Path(module.replace(".", "/"))
        asked.append({"file": str(out / "ir" / path.with_name(path.name + ".ltar")), "hash": dep_hash,
                      "base": [str(into / "lib" / "lean" / path.parent), str(into / "ir" / path.parent)]})
    done = subprocess.run([str(leantar), "-x", "-j", "-"], input=json.dumps(asked).encode("utf-8"), capture_output=True,
                          env={**os.environ, "RUST_MIN_STACK": str(STACK)})
    if done.returncode != 0:
        fail(f"leantar could not unpack the modules with a stack of {STACK} bytes (a module near DEEP, or damaged): {done.stderr.decode('utf-8', 'replace').strip()[:500]}")
    for module in sorted(modules):
        file = "lib/lean/" + module.replace(".", "/") + ".trace"
        # the hash is not in the packed file: Lake hands it over; what is empty (log, inputs, synthetic) leantar leaves out
        record = {k: v for k, v in json.loads((out / file).read_text(encoding="utf-8")).items() if v} | {"depHash": dep_hash}
        if not (into / file).is_file() or json.loads((into / file).read_text(encoding="utf-8")) != record:
            fail(f"{file} does not come out of its packed file as the build record that was packed")
        for below, ending in (("lib/lean", ".olean"), ("lib/lean", ".ilean"), ("ir", ".c")):
            file = below + "/" + module.replace(".", "/") + ending
            if not (into / file).is_file() or (into / file).read_bytes() != (build / file).read_bytes():
                fail(f"{file} does not come out of its packed file as it was compiled")


def digest(files):
    """One SHA-256 for the set: over the lines `<SHA-256>  <path below PLACE>` of `files` ({path below PLACE: file}), sorted."""
    lines = "".join(f"{hashlib.sha256(files[r].read_bytes()).hexdigest()}  {r}\n" for r in sorted(files))
    return hashlib.sha256(lines.encode("utf-8")).hexdigest()


def problems(relative, roots, examples):
    """What is wrong with the modules of an unpacked archive: `relative` maps the paths of its files to the files."""
    below = [r[len(PLACE) + 1:] for r in relative if r.startswith(PLACE + "/")]
    records, packed, other = carried(below)
    found = [f"{PLACE}/{r}: neither a build record nor a packed module" for r in other]
    needed = closure(roots)
    for module in sorted(set(roots) - needed):
        found.append(f"VERSION names the root {module}, which the package of this checkout does not have")
    for module in sorted(user_roots(examples) - set(roots)):
        found.append(f"the sample or a template of init imports {module}, which is no root in VERSION")
    for what, have in (("build record", records), ("packed file", packed)):
        found += [f"the {what} of the module {m} is missing" for m in sorted(needed - have)[:5]]
        found += [f"the {what} of the module {m} is there, and no root imports it" for m in sorted(have - needed)[:5]]
    for module in sorted(records):
        record = json.loads(relative[f"{PLACE}/lib/lean/{module.replace('.', '/')}.trace"].read_text(encoding="utf-8"))
        if record.get("log") or record.get("inputs") or not record.get("outputs") or not record.get("depHash"):
            found.append(f"the build record of {module} is not in the form release_modules.py writes")
    return found

#!/usr/bin/env python3
"""Looks for network code in the product: a check of the sources and of the build, not a product function.

    python scripts/check_no_network.py            the sources, the manifests and Cargo.lock
    python scripts/check_no_network.py <file> ... also these executables (Windows only: their import tables)

Flowtract does not communicate (REQ-20) and needs no outside service for a verification (REQ-48). The rule is a
definition of the specification (`Flowtract.Effects.no_network`); that the programs keep to it is looked at here:

* no Rust source of the crates that are shipped names the socket interface of the standard library
  (`std::net`, its types);
* the programs those sources start, the parts of the Windows interface they use and the files that declare
  functions of the C library are the ones that were looked at (PROGRAMS, WINDOWS, FOREIGN below): anything
  else fails this check;
* no package in Cargo.lock is outside the list of the packages that were looked at (PACKAGES below): none of
  them is a client or a server of a network protocol, and a new dependency fails this check until somebody has
  looked at it and added it here;
* no module of the specification or of the Lean programs names the socket interface of Lean (`Std.Net`,
  `Std.Internal.*TCP/UDP/DNS`, `Std.Http`), declares a foreign function, or starts a program (`IO.Process`);
* on Windows, for the executables named: no import of the socket or HTTP libraries of the system. The Lean
  programs are not given: the runtime of Lean links its event library, which imports the sockets whether or
  not a program uses them.

What it does not show: it is a search for names, not a proof. It does not see a connection made by a program
the product starts. The known ones are stated (REQ-20, REQ-54): `flowtract setup` starts elan or curl to fetch the Lean
toolchain (provision.rs; `Flowtract.Effects.provision_only_setup`: no other operation has something fetched, and not
with `--plan yes`); the launcher of elan, started as `lake` for `verify`, `check`, `instruct`, `translate` and `assess
--project`, fetches a toolchain that a project names (no package is fetched or checked out: crates/flowtract-cli/src/packages.rs;
nor does `lake` download the compiled release a package asks for in its own lakefile, because it is given no program to
download with); and code of the user's project can do anything the user can. `read`, `docs-site` and `assess` without
`--project` start no `lake`; `docs --results` starts the one that lies in the installed toolchain, never the
launcher of elan, and only to ask whether the project is up to date (`--no-build`). The
packages that Cargo.lock lists were judged by their purpose, not by reading their code. Standard library only.
"""
import re
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sections as sections  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
PACKAGES = set("""
addr2line allocator-api2 anyhow arbitrary async-trait bitflags block-buffer bumpalo cc cfg-if cobs cpp_demangle
cpufeatures cranelift-assembler-x64 cranelift-assembler-x64-meta cranelift-bforest cranelift-bitset
cranelift-codegen cranelift-codegen-meta cranelift-codegen-shared cranelift-control cranelift-entity
cranelift-frontend cranelift-isle cranelift-native cranelift-srcgen crc32fast crossbeam-deque crossbeam-epoch
crossbeam-utils crypto-common digest either embedded-io equivalent errno filetime find-msvc-tools flowtract-analyzer
flowtract-cli flowtract-core fnv foldhash futures futures-channel futures-core futures-io futures-sink futures-task
futures-util generic-array gimli hashbrown heck indexmap itertools leb128fmt libc libm linux-raw-sys log mach2
memchr memfd object once_cell pin-project-lite postcard proc-macro2 pulley-interpreter pulley-macros quote rayon
rayon-core regalloc2 rustc-demangle rustc-hash rustix ruzstd semver serde serde_core serde_derive sha2 shlex slab smallvec
stable_deref_trait syn tar target-lexicon termcolor thiserror thiserror-impl typenum unicode-ident version_check
wasm-encoder wasmparser wasmprinter wasmtime wasmtime-environ wasmtime-internal-component-util
wasmtime-internal-core wasmtime-internal-cranelift wasmtime-internal-fiber wasmtime-internal-jit-debug
wasmtime-internal-jit-icache-coherence wasmtime-internal-unwinder wasmtime-internal-versioned-export-macros
winapi-util windows-link windows-sys
""".split())
RUST = re.compile(r"\b(?:std|core|tokio|mio|socket2)::net\b|\bnet::|\b(?:TcpStream|TcpListener|UdpSocket|UnixStream|ToSocketAddrs|SocketAddr|IpAddr)\b|\blibc::|\bws2_32\b")
# what a source may start: the Lean programs beside the executable (by their path), `lake`, `git`, and for setup elan, curl and `lean` and `lake` inside the toolchain (their version only)
PROGRAM = re.compile(r"\bCommand::new\(([^)]*)\)|\b(?:posix_spawn|execv\w*|CreateProcess\w*|ShellExecute\w*)\b")
PROGRAMS = {("bounded.rs", "exe"), ("packages.rs", '"git"'), ("lib.rs", "&generator"), ("translate.rs", "&generator"), ("toolchain.rs", '"lake"'), ("toolchain.rs", "&own_lake"), ("toolchain.rs", "&inside"),
            ("provision.rs", "program"), ("provision.rs", "curl")}  # elan and curl, for `flowtract setup` only
WINDOWS = {"Foundation", "System::JobObjects", "System::ProcessStatus", "System::LibraryLoader", "Storage::FileSystem"}
FOREIGN = {"bounded.rs"}
LEAN = re.compile(r"\bStd\.Net\b|\bStd\.Http\b|\bStd\.Internal\.(?:UV|IO|Async|Http)\b|\b(?:TCP|UDP|DNS)\.|@\[[^\]]*\bextern\b|\battribute\s*\[[^\]]*\bextern\b|\bIO\.Process\b|\bProcess\.(?:spawn|output|run)\b")
LIBRARIES = ("ws2_32.dll", "wsock32.dll", "winhttp.dll", "wininet.dll", "dnsapi.dll", "mswsock.dll", "urlmon.dll")


def found(files, pattern, comment):
    """(number of files read, the lines that match outside a comment that fills the line, or a block of them)."""
    n, hits = 0, []
    for f in files:
        n += 1
        inside = False  # a block comment of Lean that begins a line, up to its first end
        for k, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            if f.suffix == ".lean" and (inside or line.lstrip().startswith("/-")):
                _, end, line = line.partition("-/")
                inside = not end
            if pattern.search(line) and not line.lstrip().startswith(comment):
                hits.append(f"{f.relative_to(REPO).as_posix()}:{k}: {line.strip()[:120]}")
    return n, hits


def imports(path):
    """The names of the libraries a PE file imports (the import table and the one of delayed imports)."""
    data = Path(path).read_bytes()
    pe = struct.unpack_from("<I", data, 0x3C)[0]
    if data[:2] != b"MZ" or data[pe:pe + 4] != b"PE\0\0":
        raise ValueError("not a Windows executable")
    sections, opt = struct.unpack_from("<H", data, pe + 6)[0], struct.unpack_from("<H", data, pe + 20)[0]
    table = pe + 24 + opt
    rows = [struct.unpack_from("<IIII", data, table + 40 * k + 8) for k in range(sections)]

    def at(rva):
        return next(rva - va + raw for size, va, rawsize, raw in rows if va <= rva < va + max(size, rawsize))

    names = []
    directories = pe + 24 + 112
    for entry, size, field in ((1, 20, 12), (13, 32, 4)):
        rva = struct.unpack_from("<I", data, directories + 8 * entry)[0]
        if not rva:
            continue
        p = at(rva)
        while (name := struct.unpack_from("<I", data, p + field)[0]):
            q = at(name)
            names.append(data[q:data.index(b"\0", q)].decode("ascii").lower())
            p += size
    return names


def main(args):
    bad = []
    crates = [REPO / "crates" / c for c in ("flowtract-core", "flowtract-analyzer", "flowtract-cli")]
    rust = [f for c in crates for f in sorted(c.rglob("*.rs")) if "tests" not in f.relative_to(c).parts]
    lean = [f for d in sorted((REPO / "formal").iterdir()) if d.name not in (".lake", "scripts")
            for f in ([d] if d.suffix == ".lean" else sorted(d.rglob("*.lean")) if d.is_dir() else [])]
    for what, files, pattern, comment in (("Rust sources", rust, RUST, "//"), ("Lean sources", lean, LEAN, "--")):
        n, hits = found(files, pattern, comment)
        print(f"{what}: {n} files read, {len(hits)} lines that name a way to a network")
        sections.count(n)
        if n == 0:
            bad.append(f"no {what} were found")
        bad += hits
    started = []
    for f in rust:
        for k, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            if line.lstrip().startswith("//"):
                continue
            at = f"{f.relative_to(REPO).as_posix()}:{k}: {line.strip()[:120]}"
            for m in PROGRAM.finditer(line):
                started.append(at)
                if (f.name, m.group(1)) not in PROGRAMS:
                    bad.append(f"a program that was not looked at: {at}")
            bad += [f"a part of the Windows interface that was not looked at: {at}" for m in re.finditer(r"windows_sys::Win32::(\w+(?:::[A-Z]\w+)?)", line) if m.group(1) not in WINDOWS]
            if re.search(r'\bextern "', line) and f.name not in FOREIGN:
                bad.append(f"a foreign function that was not looked at: {at}")
    print(f"programs started by the Rust sources: {len(started)} places")
    if len(started) < len(PROGRAMS):
        bad.append("fewer places start a program than were looked at: correct the list")
    locked = set(re.findall(r'^name = "([^"]+)"', (REPO / "Cargo.lock").read_text(encoding="utf-8"), re.M))
    print(f"Cargo.lock: {len(locked)} packages, {len(locked - PACKAGES)} not on the list")
    if not locked:
        bad.append("Cargo.lock lists no package")
    bad += [f"Cargo.lock: the package {p} was not looked at yet (is it a network client or server? then add it to PACKAGES, or not)" for p in sorted(locked - PACKAGES)]
    for path in args:
        names = imports(path)
        hits = [n for n in names if n in LIBRARIES]
        print(f"{Path(path).name}: {len(names)} libraries imported, {len(hits)} of the network")
        if not names:
            bad.append(f"{path}: no import was read")
        bad += [f"{path} imports {h}" for h in hits]
    for b in bad:
        print("FAIL:", b)
    print("no network code was found (a search for names, not a proof)" if not bad else f"{len(bad)} finding(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(sections.recorded(lambda: main(sys.argv[1:])))

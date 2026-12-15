# Investigation: Flowtract's own WebAssembly build of the official GoogleSQL analyzer

Evidence for the build recipe in `/analyzer`. Not product code. Everything here was done by the implementer on
one development machine; nothing is reviewed or approved. "Measured" means run there, on the dates of this
investigation; a finite number of equal answers is never a proof of equal behaviour.

Machine: Windows 11 x86_64; the builds ran in WSL2 (Ubuntu 22.04, 16 logical cores, 15 GB), which is a
development environment only. The module was *run* on Windows x86_64 natively (Node, and wasmtime 51.0.1 through
`/analyzer/selftest/runner`). **Not run anywhere else: no Linux-native wasmtime run, no macOS, no arm64.** The numbers of "Run-time limits"
were measured with the module before the Abseil patch; the limit requests were run again with the final one
(`results/limits.log`: same answers and the same stack threshold).

**Later than this record.** The text below describes the state when the investigation was written. Since then
(none of it reviewed or approved either; all of it finite evidence):

* The workflow `/.github/workflows/analyzer.yml` ran on commit `9c904f4`: the module built on a GitHub-hosted
  Linux runner was byte-identical to the local build, and the self-test passed under wasmtime 51.0.1 on runners
  for Linux x86_64, Windows x86_64, macOS arm64 and macOS x86_64 with the same hashes of every answer. The
  statements "not run anywhere else" above, "had never run" under "Reproducibility" and the first two items of
  "Not done" describe the earlier state.
* The lock file that run wrote is `/analyzer/MODULE.bazel.lock`; the section "Lock file" describes the state
  before it.
* The workflow ran again on commit `770b215`: the module was rebuilt on the Linux runner under the committed
  lock file and was byte-identical to `/analyzer/bundle.sha256` (the second build on a runner), and the self-test
  passed again on the four systems.
* BigQuery was consulted afterwards, also for the host-dependent zone names:
  `/research/googlesql-analyzer/bigquery-e2/README.md`.
* The limits adopted in the product differ from the proposal under "Run-time limits": memory 1 GiB and fuel
  100 G units per call (`formal/Flowtract/Analyzer/Pinned.lean`, `crates/flowtract-analyzer`).
* The module is embedded in the command line and used by `flowtract translate`. The licence notices are still
  a draft.

Object: GoogleSQL tag 2026.12.2 (commit 2222014a4f44d99f2e2029f7fc315329ba451efd), module SHA-256
`f996b0c5124a0b0ea65a7e849761da5844db02d2deb2eb72b1c9cde0667f003e`, descriptor set SHA-256
`80ced3f9ea0c45175f785d9e356fa305e4c65d8264d5229e3c6b5c312b53b724` (`/analyzer/bundle.sha256`).

## Contents

| path | what |
| --- | --- |
| `scripts/build_probes_tz2.py`, `probes-tz2/cases.json` | 750 time zone cases: 146 moments x 5 statement shapes (literal, CAST, SAFE_CAST, nested, comparison) + 20 |
| `probes-icu/cases.json` | 51 cases on Unicode identifiers, collation syntax, string functions and casts on literals |
| `results/*.json`, `results/summary.txt` | every comparison: counts and each differing case |
| `results/limits.log` | the 49 deep or large statements of `/analyzer/selftest/make_limit_requests.py`: answer kind, fuel, time, memory (one machine) |

The request sets `corpus` (239) and `probes` (148) and the first time zone set (57) are the ones of
`../official-native/`, converted by `/analyzer/compare/to_product_request.py` (builtin function options and the
two required options added; nothing else changed).

## Reproducibility of the build (measured)

Two builds from empty output bases in two different source directories of the same machine, both through
`/analyzer/build.sh` with 4 jobs: the first wrote the lock file, the second ran with that lock file and
`--lockfile_mode=error` (the lock file was not changed by it). Module and descriptor set are byte-identical
(750 s and 875 s; 7,422 actions each; peak resident memory over all processes of the machine 13.7 GB and
14.8 GB). The same held for the two earlier states of the source (before the Abseil patch).
**Not measured**: a build on another machine or another Linux distribution, and a build with a lock file that
has no local toolchain in it — see "Lock file". The workflow `/.github/workflows/analyzer.yml` is meant to
measure exactly that; it had never run when this was written.

## Comparison with a native build of the unpatched official source (measured)

Native side: `/analyzer/compare/build_native.sh` (same `bridge.cc`, no patch, cctz reading files), run with
`TZDIR` pointing at zone files compiled from the same pinned tzdata 2026f, and a second time with the machine's
own zone files (tzdata 2025b) to tell a difference of the database from a defect of the module.

| set | requests | module under Node = under wasmtime | native (pinned tzdata, `TZ=UTC`) = module |
| --- | --- | --- | --- |
| corpus | 239 | 239 | 239 |
| probes | 148 | 148 | 148 |
| time zones, first set, default zone UTC / Asia/Tokyo / America/Los_Angeles | 57 each | 57 each | 57 each |
| time zones, second set, default zone UTC / Asia/Tokyo / America/New_York | 750 each | 750 each | 725 each |
| Unicode / ICU | 51 | 51 | 51 |
| self-test of `/analyzer/selftest` | 56 | 56 | 49 |
| table names (`ft_extract_table_names`) | 7 | 7 | 7 |

The time zone differences of the earlier investigation (module without a database) are gone: literals and casts
with a zone name, the silent `SAFE_CAST -> NULL` cases included, now give the native answer.

Every remaining difference is intended: the native build accepts a zone name that makes it read its machine,
and the module refuses that name like any unknown one (or folds `SAFE_CAST` to NULL). In the second set these
are 5 names x 5 statement shapes = 25 requests per default zone, and nothing else:

| name in the statement | native build | module |
| --- | --- | --- |
| `localtime` | the machine's zone (`absl::LoadTimeZone` special case: `TZ`, `/etc/localtime`) | refused |
| `libc:UTC` | accepted (C library) | refused |
| `/etc/localtime` | reads that file | refused |
| `file:/etc/localtime` | reads that file | refused |
| `file:Asia/Tokyo` | reads the zone file | refused |

`libc:localtime` belongs to the same class but is not among the 25: the native build refuses it too when it
runs with `TZ=UTC`, and accepts it with `TZ=America/New_York`. Two native runs that differ only in `TZ` differ
in exactly `localtime` and `libc:localtime` (10 of 750); the module was run with `TZ=Pacific/Kiritimati` in the
environment and has no import through which it could see it. In the self-test the 7 differing requests are
the ones written for these names (`t11`, `z90`, `z91`, `z93`, `z94`, `z98`, and `z99`: `localtime` as the
default time zone of the request, which the module answers with status 2).

Until the Abseil patch (`/analyzer/patches/abseil_no_host_time_zone.patch`) the module accepted `localtime` and
`libc:localtime` as UTC; the first builds of this investigation showed that (15 differences per default zone).
What BigQuery does with these names was not checked.

Native with the machine's zone files against native with the pinned ones (20 of 750 differ): a 1937 Amsterdam
moment (database content: 2025b as packaged by the distribution against 2026f), `posixrules` and
`posix/Asia/Tokyo` (files the distribution installs and the pinned build does not), and `localtime`. These are
differences of the database and its packaging, not of the module.

What the second set covers, in moments (each in the 5 statement shapes; categories of `probes-tz2/cases.json`):

| the owner's list | category | moments |
| --- | --- | --- |
| Asia/Tokyo and other zones | `named` (Tokyo, New York, London, Lord Howe, Kathmandu, Chatham, St John's, Casablanca, Dublin, Kiritimati, Sao Paulo, microseconds) | 12 |
| gaps and overlaps of daylight saving time | `dst` (New York, London, Lord Howe, Sydney, Los Angeles, Casablanca) | 12 |
| historical changes | `history` (Japan 1948-1952 and 1887, Moscow 2011-2015, Apia's skipped day, Amsterdam 1937, Pyongyang, Sao Paulo 2018, Kolkata 1943, Monrovia, Manila 1844, Juneau 1867, New York 1883) | 22 |
| | `future` (rules applied to the years 2040, 2500, 3000, 9999) | 4 |
| names that do not exist | `nonexistent` (misspelt, wrong case, abbreviation, region only, paths, `localtime`, `posixrules`, `posix/`, `right/`, `file:`, `libc:`, `zone.tab`, a POSIX TZ string, and the names `EST`, `EST5EDT`, `PST8PDT`, `Factory`) | 26 |
| date boundaries | `boundary` (end of year, leap days, first and last TIMESTAMP in several zones, year 0 and 10000, leap second, hour 24, epoch, 2038, midnight in Tokyo) | 24 |
| fixed offsets | `offset` | 14 |
| UTC | `utc` (`UTC`, `Etc/UTC`, `GMT`, `Zulu`, ...) | 10 |
| links, renamed and recent zones | `link` (Calcutta/Kolkata, Kiev/Kyiv, `US/Pacific`, `Japan`, Nuuk, Coyhaique, ...) | 16 |
| default zone of the request | `default` + the three default zones every case is run with | 6 |

146 moments x 5 shapes + 20 further statements = 750, each with default zone UTC, Asia/Tokyo and
America/New_York. The self-test (`/analyzer/selftest/selftest.json`, 56 requests) carries 21 time zone cases of
the same kinds and 10 more on the names of the machine, so that every operating system is checked on them.

## ICU

From source (a search for ICU headers in `googlesql/public`, `analyzer`, `common`, `parser`, `resolved_ast`;
not exhaustive, no call graph was made): the module links the ICU 76.1 that the official source builds,
configured with `--disable-tools`, i.e. with ICU's stub data instead of its data file. ICU headers are included
by: the string functions (`functions/string.cc`, `string_with_collation.cc`, `string_format.cc`, `regexp.cc`,
`distance.cc`, `jaro_winkler.cc`), the collators (`collator.cc`, `collator_lite.cc`), `cast_date_time.cc`
(casts with a format), `strings.cc` (literals and identifiers: UTF-8 checks), `parse_location.cc` (positions in
error messages), `common/json_parser.cc`, `common/utf_util.*`, and `common/unicode_utils.cc` (NFKC case folding
of identifiers, used only when the flag `googlesql_idstring_allow_unicode_characters` is set; it is false by
default and not set here). The UTF-8 checks are header macros that need no data; normalisation, case mapping
and collation need ICU's data.

Measured: the 51 cases agree byte for byte between the native build (ICU with data) and the module (stub
data). That set does **not** reach the ICU-dependent functions at analysis time: under the feature list of the
investigation `COLLATE(...)` and `CONTAINS_SUBSTR` are "function not found", collation names are not validated
by the analyzer (`COLLATE 'no_such_collation:xx'` is accepted by both), and string functions on literals are not
folded by the analyzer (only casts of literals are). Not covered, therefore: any path where the analyzer itself
would evaluate an ICU function — constant folding of string functions if a later version or option adds it,
collation-aware comparison of literals, features outside the tested list. The conversion into the formal model
has to refuse collations anyway; that the stub data cannot change an *accepted* answer is not shown.

## Run-time limits (measured on Windows x86_64, wasmtime 51.0.1, one process)

| what | value |
| --- | --- |
| compile the module at start (no cache) | 2.0-2.2 s |
| load a precompiled `.cwasm` (82 MB; `Module::deserialize`, unsafe: trusts the file) | 26-27 ms |
| new instance + first call (`ft_identity`) | 4-5 ms |
| typical statement | 2-20 ms; the 239 corpus requests in 0.67 s |
| memory | 64 MiB at start; highest seen 109 MiB (8 MB string literal); 100,000-element IN list 97 MiB |
| memory limit reached (80 MiB) | trap (`unreachable`), no answer |
| fuel | 20-25 M units for a small statement, +55-110 M for the first call of an instance; largest seen 22.8 G (10,000 select columns, 2.3-3.0 s); with metering on: compile +0.6 s, run +40 % |
| fuel exhausted / epoch deadline | trap (`all fuel consumed` / `interrupt`), no answer |
| NaN canonicalisation off | same answers on the self-test |

Stack (`a + a + ... + a`, n terms; the analyzer recurses per term):

| `max_wasm_stack` | largest n accepted | smallest n that trapped |
| --- | --- | --- |
| 512 KiB (wasmtime default) | 100 | 300 |
| 1 MiB / 2 MiB | 300 | 1,000 |
| 4 MiB | 1,000 | 2,000 |
| 8 MiB | 3,000 | 5,000 |
| 16 MiB | 5,000 | 10,000 |
| 64 MiB | 10,000 | 30,000 (the module's own 16 MiB stack in linear memory: out-of-bounds trap, whatever the limit) |

Nested calls `ABS(ABS(...))`: 200 at 1 MiB, 500 at 2 MiB, 1,000 at 4 MiB. Nested `CASE`: 200 at 1 MiB, 500 at
2 MiB. Subqueries nested 500 deep and 5,000 nested parentheses fit in 1 MiB. The analyzer's own "too complex"
check never answered: every overflow is a trap.

Notes for the embedding:
* wasmtime refuses `max_wasm_stack` above `async_stack_size` (2 MiB by default), and the calling native thread
  needs that much stack itself (the main thread of a Windows program has 1 MiB).
* How much native stack a WebAssembly frame takes depends on the CPU architecture and the wasmtime version, so
  the n at which a statement traps is **not** the same on every machine. A trap is a failure of the tool, never
  an answer; the limit should be well above what real statements need.
* Fuel used by a call depends on what the instance did before (caches of the official code): the same request
  cost 51 M and 161 M units in two different sequences. One instance per statement (4-5 ms) removes that.
  That equal fuel means equal outcome on another architecture was not measured.

Proposal (implementer's, not decided): wasmtime pinned by `Cargo.lock`; `max_wasm_stack` 8 MiB with a native
thread of 16 MiB or more; memory limit 512 MiB; fuel 50 G units per call, with a new instance per call; no
`.cwasm` cache (2 s per process is acceptable for a command-line run, and a cache file is trusted native code);
NaN canonicalisation on; a module with any import refused.

## Lock file

`/analyzer/MODULE.bazel.lock` is **not committed**. The development machine has no host C compiler, so its
builds add a local LLVM toolchain to the module graph (a file that is not in the repository), and the lock file
they write contains that toolchain. `bazel mod deps` cannot write a full one either (it evaluates an extension
of an unrelated dependency that fails), and an analysis-only build stops where the host compiler is needed.
The workflow writes the lock file on its first run and uploads it as an artifact, to be reviewed and committed;
from then on `build.sh` enforces it. Until then "pinned by the lock file" is true of the local builds only, and
whether a build with the runner's compiler gives the same module hash is open: the host compiler builds only
tools (`zic`, `protoc`, the embedding tool), but that is an argument, not a measurement.

## Network use of the build (found during this work)

The dependency graph of the official source contains the Bazel module `aspect_tools_telemetry` (through
`aspect_rules_js`). Its repository rule sends a small usage report to its vendor during a build when no lock
file is present: operating system, architecture, Bazel version, three module versions, a SHA-1 fingerprint of
the workspace and a salted SHA-1 of the user name. No source, no SQL, no path of the workspace, no clear-text
name. This ran in the builds of this investigation and of the earlier one before it was noticed. Every place
that starts Bazel now sets `DO_NOT_TRACK=1` (`/analyzer/README.md`, "Network use of the build"); with it the
report file is `{}` (measured in a fresh output base, and the two final builds printed no notice of the rule)
and, by the rule's source, nothing is sent.

## Not done

* No run on Linux natively, macOS or arm64; the workflow has never run (it is not pushed).
* No committed lock file (above); no build on a second machine.
* The licence notices are a draft (`/analyzer/THIRD-PARTY-NOTICES.md`, which was a draft when this was written).
* BigQuery was not consulted for any of this.

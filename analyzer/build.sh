#!/usr/bin/env bash
# Builds the analyzer module and its descriptor set from this directory and prints their SHA-256.
#
#   usage: build.sh <output directory> [<jobs>]
#     <jobs>   parallel build actions, default 3. Single translation units of the official source need several GB:
#              3-4 on a machine with 16 GB; more has exhausted the memory of such a machine.
#   environment:
#     BAZEL    the Bazel launcher with its startup options, default "bazelisk". Bazelisk reads .bazelversion;
#              a plain `bazel` must be the version that file names.
#     DO_NOT_TRACK=1          required (see below); the script refuses to run without it.
#     FT_LOCKFILE_MODE        "error" (default): the build fails if MODULE.bazel.lock is missing or would change.
#                             "update": writes or updates MODULE.bazel.lock (to be reviewed and committed).
#
# Runs on Linux x86_64 with a host C/C++ compiler, python3, git, and the tools ICU's configure needs
# (autoconf, automake, libtool, m4, make). Everything else is fetched at the versions MODULE.bazel and
# MODULE.bazel.lock pin: the official source, Emscripten, the time zone database.
# Writes: <out>/flowtract_analyzer.wasm, <out>/flowtract_analyzer.desc, <out>/SHA256SUMS
set -euo pipefail
cd "$(dirname "$0")"
OUT="${1:?usage: build.sh <output directory> [<jobs>]}"; JOBS="${2:-3}"
BAZEL="${BAZEL:-bazelisk}"
export USE_BAZEL_VERSION="$(cat .bazelversion)"
mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"
# A Bazel module in the dependency graph of the official source (aspect_tools_telemetry) reports usage to its
# vendor unless DO_NOT_TRACK is set. .bazelrc passes it to the repository rules; the environment of this script
# must have it too, so that no build of Flowtract is started without it.
[ "${DO_NOT_TRACK:-}" = "1" ] || { echo "refusing to build: set DO_NOT_TRACK=1 in the environment (see README.md, \"Network use of the build\")" >&2; exit 1; }
grep -q -- '--repo_env=DO_NOT_TRACK=1' .bazelrc || { echo "refusing to build: .bazelrc does not set --repo_env=DO_NOT_TRACK=1" >&2; exit 1; }
MODE="${FT_LOCKFILE_MODE:-error}"
if [ ! -f MODULE.bazel.lock ] && [ "$MODE" != "update" ]; then
  echo "MODULE.bazel.lock is missing: the build would resolve unpinned versions (FT_LOCKFILE_MODE=update writes one)" >&2; exit 1
fi
# --lockfile_mode=error: a build that would resolve anything the lock file does not name fails.
# --symlink_prefix=/: no bazel-* links are written into the source directory.
$BAZEL build --lockfile_mode="$MODE" --symlink_prefix=/ --jobs="$JOBS" --color=no --curses=no \
    --show_progress_rate_limit=60 //:flowtract_analyzer_wasm //:descriptor_set
BIN="$($BAZEL info --lockfile_mode="$MODE" bazel-bin 2>/dev/null)"
install -m 0644 "$BIN/flowtract_analyzer_wasm/flowtract_analyzer.wasm" "$OUT/flowtract_analyzer.wasm"
install -m 0644 "$BIN/flowtract_analyzer.desc" "$OUT/flowtract_analyzer.desc"
(cd "$OUT" && sha256sum flowtract_analyzer.wasm flowtract_analyzer.desc | tee SHA256SUMS)

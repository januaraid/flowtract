#!/usr/bin/env bash
# Native build of the official source with the repository's own (hermetic) LLVM toolchain, as a normal user.
# usage: build_native.sh <work dir> <tag> <jobs> <target>...
# <work dir> holds: bin/bazelisk, src/googlesql (git clone), sysroot/root (setup_sysroot.sh; only on a
# machine without libc6-dev). Records wall time and peak memory of the Bazel CLIENT+SERVER tree by sampling.
set -uo pipefail
WORK="$(realpath "$1")"; TAG="$2"; JOBS="$3"; shift 3
cd "$WORK/src/googlesql"
git checkout -q -f "$TAG"
if [ -d "$WORK/sysroot/root" ] && ! grep -q 'llvm.sysroot' MODULE.bazel; then
  # local edit, not an upstream patch: point the hermetic toolchain at the unpacked C library
  python3 - "$WORK/sysroot/root" <<'PY'
import sys, re
p = 'MODULE.bazel'; s = open(p).read()
s = s.replace('use_repo(llvm, "llvm_toolchain")',
  'llvm.sysroot(\n    name = "llvm_toolchain",\n    path = "%s",\n    targets = ["linux-x86_64"],\n)\nuse_repo(llvm, "llvm_toolchain")' % sys.argv[1])
open(p, 'w').write(s)
PY
fi
export USE_BAZEL_VERSION="$(cat .bazelversion)"
OUT="$WORK/bazel-out-root"; LOG="$WORK/logs/build_${TAG}_$(date +%s)"; mkdir -p "$WORK/logs"
( while sleep 5; do
    ps -eo rss,comm | awk '{s+=$1} END {print s}' ; done > "$LOG.rss" ) &
SAMPLER=$!
START=$(date +%s)
"$WORK/bin/bazelisk" --output_user_root="$OUT" build -c opt --dynamic_mode=off --jobs="$JOBS" \
   --color=no --curses=no --show_progress_rate_limit=30 "$@" > "$LOG.log" 2>&1
RC=$?
END=$(date +%s); kill $SAMPLER
echo "tag=$TAG targets=$* jobs=$JOBS exit=$RC wall_s=$((END-START)) peak_total_rss_mb=$(sort -n "$LOG.rss" | tail -1 | awk '{print int($1/1024)}')" | tee "$LOG.summary"
tail -40 "$LOG.log"
du -sh "$OUT" 2>/dev/null

#!/usr/bin/env bash
# Start-up time, memory, offline run and determinism of the pre-built binaries.
# usage: measure.sh <work dir with bin/> <repo research dir> <out dir>
set -uo pipefail
W="$(realpath "$1")"; R="$(realpath "$2")"; O="$(realpath -m "$3")"; mkdir -p "$O"
RUN="python3 $R/official-native/scripts/run_corpus.py"
echo "glibc: $(ldd --version | head -1 | sed 's/.*) //')  tzdata: $(dpkg-query -W -f='${Version}' tzdata)  kernel: $(uname -r | sed 's/-.*//')"
for V in 2026.10.3 2026.12.2; do
  B="$W/bin/execute_query_$V"
  echo "== $V size=$(stat -c %s "$B") sha256=$(sha256sum "$B" | cut -c1-64)"
  echo "   dynamic deps: $(ldd "$B" | awk '{print $1}' | tr '\n' ' ')"
  echo "   max GLIBC symbol version needed: $(objdump -T "$B" 2>/dev/null | grep -o 'GLIBC_[0-9.]*' | sort -uV | tail -1)"
  # one trivial statement, 20 runs: wall time and peak RSS per process
  python3 - "$B" <<'PY'
import subprocess, sys, time, resource, statistics
b = sys.argv[1]; ts = []
for i in range(20):
    t = time.perf_counter(); subprocess.run([b, "--mode=analyze", "--product_mode=external", "SELECT 1 + 1.5 AS x"], capture_output=True, check=True); ts.append((time.perf_counter() - t) * 1000)
print("   one statement per process: median %.1f ms, min %.1f, max %.1f; peak RSS of a child %d MB" % (statistics.median(ts), min(ts), max(ts), resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024))
PY
  # whole corpus with the network namespace removed (no interface but loopback, which is down)
  /usr/bin/time -f "   corpus offline (unshare -rn): wall %es" unshare -rn $RUN "$B" "$R/corpus" "$O/offline-$V.json" --label "$V" > /dev/null
  $RUN "$B" "$R/corpus" "$O/again-$V.json" --label "$V" > /dev/null
  $RUN "$B" "$R/corpus" "$O/tz-tokyo-$V.json" --label "$V" --tz Asia/Tokyo > /dev/null
  $RUN "$B" "$R/corpus" "$O/tz-utc-$V.json" --label "$V" --tz UTC > /dev/null
  $RUN "$B" "$R/official-native/probes" "$O/probes-tz-tokyo-$V.json" --label "$V" --tz Asia/Tokyo > /dev/null
  for f in offline again tz-tokyo tz-utc; do
    python3 - "$O/results.native-$V.json" "$O/$f-$V.json" "$f" <<'PY'
import json, sys
a, b = (json.load(open(p)) for p in sys.argv[1:3])
print("   %-9s vs first run: cases %s" % (sys.argv[3], "IDENTICAL" if a["cases"] == b["cases"] else "DIFFERENT"))
PY
  done
  python3 - "$O/probes.native-$V.json" "$O/probes-tz-tokyo-$V.json" <<'PY'
import json, sys
a, b = (json.load(open(p)) for p in sys.argv[1:3])
print("   probes with TZ=Asia/Tokyo vs first run: cases %s" % ("IDENTICAL" if a["cases"] == b["cases"] else "DIFFERENT"))
PY
done
# without a tz database: the tool must be able to load America/Los_Angeles
B="$W/bin/execute_query_2026.10.3"
echo "== TZDIR pointing to an empty directory:"; mkdir -p "$O/empty"; TZDIR="$O/empty" "$B" --mode=analyze "SELECT 1" 2>&1 | head -3 | cut -c1-200; echo "   exit=$?"

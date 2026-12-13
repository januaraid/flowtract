#!/usr/bin/env bash
# ATTEMPT (time-boxed) at an own WebAssembly build of the official source with the recipe of
# redivis/googlesql-wasm v0.3.0 (Emscripten through the Bazel module `emsdk`), pointed at another release tag.
# Differences from the recipe, all in a copy of the recipe directory, nothing upstream is patched beyond its 3 patches:
#   * git_override commit / version / dependency pins / .bazelversion taken from the googlesql tag;
#   * no Docker: run as a normal user; because this machine has no host C compiler, the LLVM toolchain of
#     `toolchains_llvm` with an unpacked sysroot is registered for the HOST tools (setup_sysroot.sh). On a CI
#     runner with build-essential this addition is not needed.
# usage: build_wasm_attempt.sh <work dir> <googlesql tag> <jobs> <timeout seconds> [<bazel version> [<emsdk version> [<suffix>]]]
#   FT_NO_FOLD=1 in the environment: variant of bridge.cc with literal folding switched off
#   FT_EMBED_TZ=<zoneinfo dir> in the environment: one attempt to embed that directory as /usr/share/zoneinfo
#   <suffix>: builds in <work>/src/wasm-<tag><suffix>; another directory means another (clean) Bazel output base,
#   the repository cache (downloads) under the output user root is shared
#   default Bazel version: the one of the googlesql tag; default emsdk module version: the one of the recipe
set -uo pipefail
WORK="$(realpath "$1")"; TAG="$2"; JOBS="$3"; LIMIT="$4"; BAZEL_V="${5:-}"; EMSDK_V="${6:-}"; SUF="${7:-}"
SRC="$WORK/src/googlesql"; REC="$WORK/src/googlesql-wasm"; D="$WORK/src/wasm-$TAG$SUF"
COMMIT="$(git -C "$SRC" rev-list -n1 "$TAG")"
rm -rf "$D"; mkdir -p "$D"; (cd "$REC" && git archive v0.3.0) | tar -x -C "$D"
cd "$D"
CHK="$WORK/src/tmp-patch-check-$TAG"
git -C "$SRC" worktree add -f --detach "$CHK" "$TAG" >/dev/null 2>&1
for p in patches/*.patch; do
  (cd "$CHK" && git apply --check "$D/$p" && echo "patch applies to $TAG: $p" || echo "PATCH DOES NOT APPLY to $TAG: $p")
done
git -C "$SRC" worktree remove --force "$CHK"
if [ -n "${FT_NO_FOLD:-}" ]; then   # variant for one measurement: literal folding off (see build_bridge_native.sh)
python3 - <<'PY'
import re
s = open("bridge.cc").read()
s, n = re.subn(r'(googlesql::AnalyzerOptions::Deserialize\([^;]*;)', r'\1\n  options.set_fold_literal_cast(false);', s)
assert n == 2, n
open("bridge.cc", "w").write(s)
PY
fi
if [ -n "${FT_EMBED_TZ:-}" ]; then   # ONE ATTEMPT, see README: the time zone database of the build host inside the module
python3 - "$FT_EMBED_TZ" <<'PY'
import sys
s = open("BUILD.bazel").read()
old = '        "-sNO_FILESYSTEM=1",\n'
assert s.count(old) == 1
s = s.replace(old, '        "-sWASMFS=1",\n        "--embed-file=%s@/usr/share/zoneinfo",\n' % sys.argv[1])
open("BUILD.bazel", "w").write(s)
PY
fi
git -C "$SRC" show "$TAG:.bazelversion" > .bazelversion
[ -n "$BAZEL_V" ] && echo "$BAZEL_V" > .bazelversion
python3 - "$SRC" "$TAG" "$COMMIT" "$WORK/sysroot/root" "$EMSDK_V" <<'PY'
import re, subprocess, sys
src, tag, commit, sysroot, emsdk = sys.argv[1:]
up = subprocess.run(["git", "-C", src, "show", tag + ":MODULE.bazel"], capture_output=True, text=True, check=True).stdout
pin = lambda name: re.search(r'bazel_dep\(name = "%s", version = "([^"]+)"' % re.escape(name), up).group(1)
s = open("MODULE.bazel").read()
for name in ("protobuf", "abseil-cpp", "rules_cc", "bazel_skylib", "platforms"):
    s, n = re.subn(r'(bazel_dep\(name = "%s", version = ")[^"]+' % re.escape(name), lambda m: m.group(1) + pin(name), s)
    assert n == 1, name
if emsdk:
    s, n = re.subn(r'(bazel_dep\(name = "emsdk", version = ")[^"]+', lambda m: m.group(1) + emsdk, s); assert n == 1
s, n = re.subn(r'commit = "[0-9a-f]{40}"', 'commit = "%s"' % commit, s); assert n == 1
s, n = re.subn(r'bazel_dep\(name = "googlesql", version = "[^"]+"\)', 'bazel_dep(name = "googlesql", version = "%s")' % tag, s); assert n == 1
s += '''
# --- added (found by this attempt, 2026.12.2): googlesql parses its pip requirements for Python 3.11 only; as a
#     dependency module its python.toolchain is not the default, and the root default (3.14) finds no wheel
bazel_dep(name = "rules_python", version = "%s")
python = use_extension("@rules_python//python/extensions:python.bzl", "python")
python.toolchain(python_version = "3.11", is_default = True)
''' % pin("rules_python")
s += '''
# --- added (found by this attempt): the host tool textmapper (Go) does not link with the LLVM toolchain of
#     googlesql unless Go links position independent; googlesql's own .bazelrc sets this, the recipe's does not
bazel_dep(name = "rules_go", version = "%s")
''' % pin("rules_go")
s += '''
# --- added for a machine without a host C compiler (not part of the recipe)
bazel_dep(name = "toolchains_llvm", version = "%s")
llvm = use_extension("@toolchains_llvm//toolchain/extensions:llvm.bzl", "llvm")
llvm.toolchain(name = "llvm_toolchain", llvm_versions = {"": "21.1.0"})
llvm.sysroot(name = "llvm_toolchain", path = "%s", targets = ["linux-x86_64"])
use_repo(llvm, "llvm_toolchain")
register_toolchains("@llvm_toolchain//:all")
''' % (pin("toolchains_llvm"), sysroot)
open("MODULE.bazel", "w").write(s)
open("googlesql_version.bzl", "w").write('GOOGLESQL_VERSION = "%s"\n' % tag)
b = open(".bazelrc").read().replace("build --jobs=4\n", "")
b += "build --@rules_go//go/config:linkmode=pie\n"
open(".bazelrc", "w").write(b)
print("pins:", {n: pin(n) for n in ("protobuf", "abseil-cpp", "rules_cc", "bazel_skylib", "platforms", "toolchains_llvm")})
PY
export USE_BAZEL_VERSION="$(cat .bazelversion)"
OUT="$WORK/bazel-out-root"; LOG="$WORK/logs/wasm_${TAG}_$(date +%s)"; mkdir -p "$WORK/logs"
( while sleep 5; do ps -eo rss,comm | awk '{s+=$1} END {print s}'; done > "$LOG.rss" ) &
SAMPLER=$!
START=$(date +%s)
timeout --signal=INT "$LIMIT" "$WORK/bin/bazelisk" --output_user_root="$OUT" build --jobs="$JOBS" \
   --color=no --curses=no --show_progress_rate_limit=30 //:googlesql_wasm > "$LOG.log" 2>&1
RC=$?
END=$(date +%s); kill $SAMPLER
echo "tag=$TAG bazel=$(cat .bazelversion) emsdk=${EMSDK_V:-recipe} target=googlesql_wasm jobs=$JOBS exit=$RC (124 = time limit) wall_s=$((END-START)) peak_total_rss_mb=$(sort -n "$LOG.rss" | tail -1 | awk '{print int($1/1024)}')" | tee "$LOG.summary"
grep -n 'ERROR\|error:' "$LOG.log" | head -30; tail -6 "$LOG.log" | cut -c1-400
ls -l bazel-bin/googlesql_wasm/ 2>/dev/null
sha256sum bazel-bin/googlesql_wasm/googlesql_bridge.wasm bazel-bin/googlesql_wasm/googlesql_bridge.js 2>/dev/null | sed "s# .*/# #"
grep -n "^INFO: Elapsed\|processes:" "$LOG.log" | tail -2

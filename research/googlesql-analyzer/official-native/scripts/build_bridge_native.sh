#!/usr/bin/env bash
# Build "bridge_native": the UNPATCHED official source at the release commit, compiled natively (x86_64) with the
# repository's own LLVM toolchain, behind the same entry point the WebAssembly build of redivis/googlesql-wasm
# exports (googlesql_analyze_script: AnalyzeRequest bytes -> AnalyzeResponse bytes). With it the two builds can be
# given byte-identical requests and their answers compared byte by byte.
# The bridge source is NOT in this repository: it is derived here from bridge.cc of redivis/googlesql-wasm
# (MIT licence), cloned at tag v0.3.0, by removing the three Emscripten-specific lines and appending a main().
# usage: build_bridge_native.sh <work dir> <googlesql tag> <jobs>
#   FT_NO_FOLD=1 in the environment: variant with literal folding switched off, written to bin/bridge_native_<tag>_nofold
#   <work dir>/src/googlesql        git clone of google/googlesql
#   <work dir>/src/googlesql-wasm   git clone of redivis/googlesql-wasm at v0.3.0
set -uo pipefail
WORK="$(realpath "$1")"; TAG="$2"; JOBS="$3"
WT="$WORK/src/googlesql-$TAG"
[ -d "$WT" ] || git -C "$WORK/src/googlesql" worktree add -f "$WT" "$TAG"
cd "$WT"
if [ -d "$WORK/sysroot/root" ] && ! grep -q 'llvm.sysroot' MODULE.bazel; then
  python3 - "$WORK/sysroot/root" <<'PY'
import sys
p = 'MODULE.bazel'; s = open(p).read()
s = s.replace('use_repo(llvm, "llvm_toolchain")',
  'llvm.sysroot(\n    name = "llvm_toolchain",\n    path = "%s",\n    targets = ["linux-x86_64"],\n)\nuse_repo(llvm, "llvm_toolchain")' % sys.argv[1])
open(p, 'w').write(s)
PY
fi
mkdir -p flowtract_bridge
python3 - "$WORK/src/googlesql-wasm/bridge.cc" flowtract_bridge/bridge_native.cc "$TAG" "${FT_NO_FOLD:-}" <<'PY'
import sys
src, dst, tag, nofold = sys.argv[1:]
s = open(src).read()
if nofold:
    # variant for one measurement: literal folding off (AnalyzerOptions::set_fold_literal_cast; the request proto has no field for it)
    import re
    s, n = re.subn(r'(googlesql::AnalyzerOptions::Deserialize\([^;]*;)', r'\1\n  options.set_fold_literal_cast(false);', s)
    assert n == 2, n
for old, new in (('#include <emscripten.h>\n', '#define EMSCRIPTEN_KEEPALIVE\n#define GOOGLESQL_WASM_VERSION "%s"\n' % tag),
                 ('extern void __wasm_call_ctors();\n', ''),
                 ('void googlesql_init() { __wasm_call_ctors(); }', 'void googlesql_init() {}')):
    assert s.count(old) == 1, old
    s = s.replace(old, new)
s += r'''
// ---- appended: native driver. usage: bridge_native <dir with *.request.pb> <out dir>
#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
int main(int argc, char** argv) {
  if (argc != 3) { std::cerr << "usage: bridge_native <requests dir> <out dir>\n"; return 2; }
  namespace fs = std::filesystem;
  std::vector<fs::path> files;
  for (const auto& e : fs::directory_iterator(argv[1])) {
    if (e.path().string().ends_with(".request.pb")) files.push_back(e.path());
  }
  std::sort(files.begin(), files.end());
  fs::create_directories(argv[2]);
  googlesql_init();
  int ok = 0, err = 0;
  for (const auto& f : files) {
    std::ifstream in(f, std::ios::binary);
    std::stringstream ss; ss << in.rdbuf();
    const std::string req = ss.str();
    auto* r = static_cast<uint8_t*>(googlesql_analyze_script(req.data(), static_cast<uint32_t>(req.size())));
    uint32_t size; memcpy(&size, r, sizeof(size));
    const uint8_t status = r[4];
    std::string name = f.filename().string();
    name = name.substr(0, name.size() - std::string(".request.pb").size());
    std::ofstream out(fs::path(argv[2]) / (name + (status == 0 ? ".response.pb" : ".error.txt")), std::ios::binary);
    out.write(reinterpret_cast<const char*>(r + 5), size - 1);
    (status == 0 ? ok : err)++;
    googlesql_free(r);
  }
  std::cout << "requests=" << files.size() << " ok=" << ok << " error=" << err << "\n";
  return 0;
}
'''
open(dst, 'w').write(s)
PY
cat > flowtract_bridge/BUILD <<'B'
load("@rules_cc//cc:cc_binary.bzl", "cc_binary")

cc_binary(
    name = "bridge_native",
    srcs = ["bridge_native.cc"],
    deps = [
        "@com_google_absl//absl/status",
        "@com_google_absl//absl/status:statusor",
        "@com_google_absl//absl/strings",
        "@com_google_protobuf//:protobuf",
        "//googlesql/local_service:local_service_cc_proto",
        "//googlesql/parser",
        "//googlesql/parser:parse_tree_cc_proto",
        "//googlesql/parser:parse_tree_serializer",
        "//googlesql/public:analyzer",
        "//googlesql/public:analyzer_options",
        "//googlesql/public:analyzer_output",
        "//googlesql/public:builtin_function_options",
        "//googlesql/public:error_helpers",
        "//googlesql/public:language_options",
        "//googlesql/public:parse_resume_location",
        "//googlesql/public:formatter_options",
        "//googlesql/public:lenient_formatter",
        "//googlesql/public:simple_catalog",
        "//googlesql/public:simple_catalog_util",
        "//googlesql/public:type",
        "//googlesql/resolved_ast",
        "//googlesql/resolved_ast:serialization_cc_proto",
    ],
)
B
export USE_BAZEL_VERSION="$(cat .bazelversion)"
OUT="$WORK/bazel-out-root"; LOG="$WORK/logs/bridge_${TAG}_$(date +%s)"; mkdir -p "$WORK/logs"
( while sleep 5; do ps -eo rss,comm | awk '{s+=$1} END {print s}'; done > "$LOG.rss" ) &
SAMPLER=$!
START=$(date +%s)
"$WORK/bin/bazelisk" --output_user_root="$OUT" build -c opt --dynamic_mode=off --jobs="$JOBS" --check_visibility=false \
   --color=no --curses=no --show_progress_rate_limit=30 //flowtract_bridge:bridge_native > "$LOG.log" 2>&1
RC=$?
END=$(date +%s); kill $SAMPLER
echo "tag=$TAG target=bridge_native jobs=$JOBS exit=$RC wall_s=$((END-START)) peak_total_rss_mb=$(sort -n "$LOG.rss" | tail -1 | awk '{print int($1/1024)}')" | tee "$LOG.summary"
grep -n 'ERROR' "$LOG.log" | head -20; tail -5 "$LOG.log"
BIN="$WORK/bin/bridge_native_$TAG${FT_NO_FOLD:+_nofold}"
[ $RC = 0 ] && cp -f bazel-bin/flowtract_bridge/bridge_native "$BIN" && ls -l "$BIN"

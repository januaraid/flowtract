#!/usr/bin/env bash
# COMPARISON BUILD, not a product: the entry points of ../bridge/bridge.cc compiled natively (x86_64 Linux) together
# with the UNPATCHED official source at the pinned commit, with the repository's own toolchain. None of the patches
# of ../patches is applied, and no time zone database is embedded: this build reads the zoneinfo files of ${TZDIR}
# through Abseil's default code path. Its answers are what the module's answers are compared with (README.md).
#
# usage: build_native.sh <git worktree of google/googlesql at the pinned commit> <jobs> <output executable>
#   BAZEL=<bazel or bazelisk command, with startup options>   default: bazelisk
# The worktree gets one new package, ft_bridge/; nothing else in it is touched.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; A="$HERE/.."
WT="$(realpath "$1")"; JOBS="$2"; OUT="$3"
pin() { sed -n "s/^$1 = \"\(.*\)\"\$/\1/p" "$A/MODULE.bazel"; }
[ "$(git -C "$WT" rev-parse HEAD)" = "$(pin GOOGLESQL_COMMIT)" ] || { echo "the worktree is not at the pinned commit" >&2; exit 1; }
P="$WT/ft_bridge"; mkdir -p "$P/bridge"
cp "$A/bridge/bridge.cc" "$A/bridge/tz_host.cc" "$HERE/native_main.cc" "$P/"
cp "$A/bridge/tz_embedded.h" "$P/bridge/"
cat > "$P/ft_build_identity.h" <<H
#define FT_GOOGLESQL_TAG "$(pin GOOGLESQL_TAG)"
#define FT_GOOGLESQL_COMMIT "$(pin GOOGLESQL_COMMIT)"
#define FT_TZ_VERSION "host"
#define FT_TZDATA_SHA256 ""
#define FT_TZCODE_SHA256 ""
#define FT_EMSDK_VERSION ""
#define FT_PATCHES_SHA256 "no patch applied"
#define FT_BRIDGE_SOURCES_SHA256 "$(sha256sum < "$A/bridge/bridge.cc" | cut -d' ' -f1) (bridge.cc only)"
H
cat > "$P/BUILD" <<'B'
load("@rules_cc//cc:cc_binary.bzl", "cc_binary")

cc_binary(
    name = "ft_bridge_native",
    srcs = [
        "bridge.cc",
        "bridge/tz_embedded.h",
        "ft_build_identity.h",
        "native_main.cc",
        "tz_host.cc",
    ],
    includes = ["."],
    deps = [
        "//googlesql/common:errors",
        "//googlesql/local_service:local_service_cc_proto",
        "//googlesql/parser",
        "//googlesql/parser:parse_tree_serializer",
        "//googlesql/public:analyzer",
        "//googlesql/public:analyzer_options",
        "//googlesql/public:analyzer_output",
        "//googlesql/public:error_helpers",
        "//googlesql/public:language_options",
        "//googlesql/public:simple_catalog",
        "//googlesql/public:type",
        "//googlesql/resolved_ast",
        "//googlesql/resolved_ast:serialization_cc_proto",
        "@com_google_absl//absl/status",
        "@com_google_absl//absl/status:statusor",
        "@com_google_absl//absl/strings",
        "@com_google_protobuf//:protobuf",
    ],
)
B
cd "$WT"
export USE_BAZEL_VERSION="$(cat .bazelversion)"
# -c opt --dynamic_mode=off: the options of the official release build (docker_build.sh release)
${BAZEL:-bazelisk} build --repo_env=DO_NOT_TRACK=1 -c opt --dynamic_mode=off --jobs="$JOBS" --check_visibility=false --color=no --curses=no \
    //ft_bridge:ft_bridge_native
cp -f bazel-bin/ft_bridge/ft_bridge_native "$OUT"
sha256sum "$OUT"

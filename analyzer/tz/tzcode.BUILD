# Build file of the IANA tzcode release archive (public domain, a few files BSD-3-Clause; see its LICENSE).
# Only zic, the zone compiler, is built, and only as a tool of the build host.
load("@rules_cc//cc:defs.bzl", "cc_binary")

package(default_visibility = ["//visibility:public"])

# What the Makefile of the release generates for zic.c
genrule(
    name = "generated_headers",
    srcs = ["version"],
    outs = [
        "version.h",
        "tzdir.h",
    ],
    cmd = """
        read -r V < $(location version)
        printf '%s\\n' 'static char const PKGVERSION[]="(tzcode) ";' \
            "static char const TZVERSION[]=\\"$$V\\";" \
            'static char const REPORT_BUGS_TO[]="tz@iana.org";' > $(location version.h)
        printf '%s\\n' '#define TZDEFAULT "/etc/localtime"' '#define TZDIR "/usr/share/zoneinfo"' > $(location tzdir.h)
    """,
)

cc_binary(
    name = "zic",
    srcs = [
        "private.h",
        "tzdir.h",
        "tzfile.h",
        "version.h",
        "zic.c",
    ],
    copts = ["-w"],
)

exports_files(["LICENSE"])

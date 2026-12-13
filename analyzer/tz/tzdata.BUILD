# Build file of the IANA tzdata release archive (public domain; see its LICENSE).
package(default_visibility = ["//visibility:public"])

# The source files `make install` of the release compiles in its default form (TDATA of its Makefile:
# the primary data, etcetera, factory, and the links of backward). No leap-second ("right") zones.
filegroup(
    name = "zone_sources",
    srcs = [
        "africa",
        "antarctica",
        "asia",
        "australasia",
        "backward",
        "etcetera",
        "europe",
        "factory",
        "northamerica",
        "southamerica",
    ],
)

exports_files([
    "version",
    "LICENSE",
])

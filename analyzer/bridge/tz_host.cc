// Part of Flowtract (Apache License 2.0, see /LICENSE).
//
// COMPARISON BUILDS ONLY (compare/build_native.sh): no embedded time zone database. Abseil's default factory
// stays in place and reads the zoneinfo files of ${TZDIR}, as the unmodified official source does.
#include "bridge/tz_embedded.h"

namespace flowtract {
const char* TzVersion() { return "host"; }
const char* TzContentSha256() { return ""; }
unsigned TzZoneCount() { return 0; }
}  // namespace flowtract

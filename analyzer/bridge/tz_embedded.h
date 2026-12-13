// Part of Flowtract (Apache License 2.0, see /LICENSE).
#ifndef FLOWTRACT_ANALYZER_BRIDGE_TZ_EMBEDDED_H_
#define FLOWTRACT_ANALYZER_BRIDGE_TZ_EMBEDDED_H_

namespace flowtract {

// Identification of the time zone database linked into this program (tz_embedded.cc), or of the fact that none
// is linked (tz_host.cc, comparison builds only).
const char* TzVersion();        // IANA release name, e.g. "2026f"; "host" when the host's files are read
const char* TzContentSha256();  // see tz/embed_tz.cc for what is hashed; "" when the host's files are read
unsigned TzZoneCount();         // number of zone names; 0 when the host's files are read

}  // namespace flowtract

#endif  // FLOWTRACT_ANALYZER_BRIDGE_TZ_EMBEDDED_H_

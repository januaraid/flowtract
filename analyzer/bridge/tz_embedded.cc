// Part of Flowtract (Apache License 2.0, see /LICENSE).
//
// The time zone database of the module: a strong definition of cctz_extension::zone_info_source_factory, the
// extension point Abseil's time library documents for "zoneinfo data embedded in the program"
// (absl/time/internal/cctz/include/cctz/zone_info_source.h). Every load of a named zone inside the analyzer
// (absl::LoadTimeZone) asks this factory, and this factory answers from the generated table only.
//
// It never calls the fallback factory: the file system, ${TZDIR}, ${TZ} and /etc/localtime of whatever runs the
// module are not consulted, and a name that is not in the table does not exist.
//
// Name lookup is exact (bytes, case sensitive), like a lookup in a zoneinfo directory on a case-sensitive file
// system. Nothing is stripped or normalised: a "file:" prefix, an absolute or relative path, "posix/..." or
// "right/..." are not names of the table and are therefore not found. (The names Abseil would answer without
// asking a factory, "localtime" and "libc:...", are removed by patches/abseil_no_host_time_zone.patch.)
#include <cstddef>
#include <cstring>
#include <functional>
#include <memory>
#include <string>

#include "absl/base/config.h"
#include "absl/time/internal/cctz/include/cctz/zone_info_source.h"
#include "bridge/tz_embedded.h"

namespace {

#include "tz/tz_embedded_data.inc"

using absl::time_internal::cctz::ZoneInfoSource;

class EmbeddedZoneInfoSource final : public ZoneInfoSource {
 public:
  EmbeddedZoneInfoSource(const unsigned char* data, std::size_t size) : data_(data), left_(size) {}

  std::size_t Read(void* ptr, std::size_t size) override {
    if (size > left_) size = left_;
    std::memcpy(ptr, data_, size);
    data_ += size;
    left_ -= size;
    return size;
  }

  // Like the file source of Abseil: skipping past the end stops at the end and is not an error.
  int Skip(std::size_t offset) override {
    if (offset > left_) offset = left_;
    data_ += offset;
    left_ -= offset;
    return 0;
  }

 private:
  const unsigned char* data_;
  std::size_t left_;
};

const TzEntry* Find(const char* name) {
  std::size_t lo = 0, hi = kTzZoneCount;
  while (lo < hi) {
    const std::size_t mid = lo + (hi - lo) / 2;
    const int c = std::strcmp(kTzEntries[mid].name, name);
    if (c == 0) return &kTzEntries[mid];
    if (c < 0) {
      lo = mid + 1;
    } else {
      hi = mid;
    }
  }
  return nullptr;
}

std::unique_ptr<ZoneInfoSource> EmbeddedFactory(
    const std::string& name, const std::function<std::unique_ptr<ZoneInfoSource>(const std::string&)>&) {
  // A name with an embedded NUL cannot be a table entry
  if (name.find('\0') != std::string::npos) return nullptr;
  const TzEntry* e = Find(name.c_str());
  if (e == nullptr) return nullptr;
  return std::make_unique<EmbeddedZoneInfoSource>(kTzBlob + e->offset, e->size);
}

}  // namespace

namespace flowtract {
const char* TzVersion() { return kTzVersion; }
const char* TzContentSha256() { return kTzContentSha256; }
unsigned TzZoneCount() { return kTzZoneCount; }
}  // namespace flowtract

namespace absl {
ABSL_NAMESPACE_BEGIN
namespace time_internal {
namespace cctz_extension {
ZoneInfoSourceFactory zone_info_source_factory = EmbeddedFactory;
}  // namespace cctz_extension
}  // namespace time_internal
ABSL_NAMESPACE_END
}  // namespace absl

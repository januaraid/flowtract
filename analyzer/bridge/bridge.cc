// Part of Flowtract (Apache License 2.0, see /LICENSE). See ../README.md for what is derived from other work.
//
// The interface of Flowtract's analyzer module: the official GoogleSQL analyzer (google/googlesql, unmodified
// analysis code) behind three calls. The module is built by Flowtract from the official source; Google does not
// build, test or support this WebAssembly form.
//
//   uint32 ft_abi_version()                    version of this interface (kAbiVersion)
//   void*  malloc(uint32 size), void free(void* p)   the C library's; for request bytes and to release answers
//   void*  ft_identity()                       answer block: what this module is (see Identity())
//   void*  ft_analyze(const void* p, uint32 n) answer block for one googlesql.local_service.AnalyzeRequest
//   void*  ft_extract_table_names(const void* p, uint32 n)
//                                              answer block for one
//                                              googlesql.local_service.ExtractTableNamesFromStatementRequest
//   const void* ft_diagnostics()               (host_stubs.c) static area: uint32 length, then the first bytes the
//                                              module wrote to its discarded standard streams; readable after a trap
//
// Answer block (released by the caller with free):
//     bytes 0..3   size = 1 + payload length, uint32 little endian
//     byte  4      status
//     bytes 5..    payload
//   status 0  kAccepted        payload = serialized googlesql.local_service.AnalyzeResponse with
//                              resolved_statement set, or ExtractTableNamesFromStatementResponse
//                              (deterministic serialization); for ft_identity the identity text
//   status 1  kRejected        the analyzer rejected the statement (absl status INVALID_ARGUMENT);
//                              payload = its message, UTF-8, formatted as the request's error_message_mode says
//   status 2  kInvalidRequest  the bridge refused the request before analysis; payload = reason, UTF-8
//   status 3  kAnalyzerFailure the analyzer ended with any other status (INTERNAL, UNIMPLEMENTED,
//                              RESOURCE_EXHAUSTED, ...) or the answer could not be serialized;
//                              payload = "<STATUS_CODE>: <message>", UTF-8. Not a verdict about the statement.
//
// A request is analysed only if it states everything that selects the meaning of the statement: nothing is
// completed with a default that this file chooses. Refused with status 2 (see CheckRequest):
//   * bytes that are not an AnalyzeRequest, or carry fields this build does not know (top level, options,
//     language options);
//   * a target other than one sql_statement (no resume location, no expression);
//   * a registered catalog or descriptor pool list (the module keeps no state between calls);
//   * no options.language_options, or no language_options.product_mode;
//   * no options.default_timezone, or an empty one;
//   * no options.prune_unused_columns or no options.preserve_column_aliases (both change the resolved tree; a
//     request without preserve_column_aliases would get false, while the C++ class has true);
//   * no simple_catalog, or a simple_catalog without builtin_function_options (the builtin functions are then
//     exactly the ones those options select, through the official SimpleCatalog::Deserialize).
// The language features, the supported statement kinds and the rewrites are the lists of the request as they are.
// Every other option of AnalyzerOptionsProto is taken from the request by the official
// AnalyzerOptions::Deserialize; a field the request leaves out has the default of the proto (which, for
// replace_table_not_found_error_with_tvf_error_if_applicable, is also not the default of the C++ class). Options that exist only in the C++ class
// cannot be set by a request; this file sets none of them, and Identity() reports the value of fold_literal_cast.
//
// ft_extract_table_names (the official ExtractTableNamesFromStatement: parser only, no catalog) is refused unless
// the request has sql_statement and options (LanguageOptionsProto with product_mode) and allow_script is not set.
//
// The call keeps no state: catalog, type factory and options are built from the request and dropped after it.
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <string>
#include <vector>

#include "absl/status/status.h"
#include "absl/status/statusor.h"
#include "absl/strings/str_cat.h"
#include "absl/strings/string_view.h"
#include "bridge/tz_embedded.h"
#include "ft_build_identity.h"
#include "google/protobuf/descriptor.h"
#include "google/protobuf/io/coded_stream.h"
#include "google/protobuf/io/zero_copy_stream_impl_lite.h"
#include "google/protobuf/message.h"
#include "googlesql/local_service/local_service.pb.h"
#include "googlesql/public/analyzer.h"
#include "googlesql/public/analyzer_options.h"
#include "googlesql/public/analyzer_output.h"
#include "googlesql/public/simple_catalog.h"
#include "googlesql/public/type.h"
#include "googlesql/resolved_ast/resolved_ast.h"
#include "googlesql/resolved_ast/serialization.pb.h"

#ifdef __EMSCRIPTEN__
#include <emscripten.h>
#define FT_EXPORT EMSCRIPTEN_KEEPALIVE
extern "C" void __wasm_call_ctors();
#else
#define FT_EXPORT
#endif

namespace {

constexpr uint32_t kAbiVersion = 1;

constexpr uint8_t kAccepted = 0;
constexpr uint8_t kRejected = 1;
constexpr uint8_t kInvalidRequest = 2;
constexpr uint8_t kAnalyzerFailure = 3;

using googlesql::local_service::AnalyzeRequest;
using googlesql::local_service::AnalyzeResponse;

// The module is a library without main(): the C++ global constructors run on the first call of any entry.
void EnsureInitialized() {
#ifdef __EMSCRIPTEN__
  static bool done = false;  // constant initialization: valid before the constructors ran
  if (!done) {
    done = true;
    __wasm_call_ctors();
  }
#endif
}

void* Pack(uint8_t status, absl::string_view payload) {
  const uint32_t size = static_cast<uint32_t>(1 + payload.size());
  auto* buffer = static_cast<uint8_t*>(malloc(5 + payload.size()));
  if (buffer == nullptr) abort();
  const uint8_t head[5] = {static_cast<uint8_t>(size), static_cast<uint8_t>(size >> 8),
                           static_cast<uint8_t>(size >> 16), static_cast<uint8_t>(size >> 24), status};
  memcpy(buffer, head, 5);
  if (!payload.empty()) memcpy(buffer + 5, payload.data(), payload.size());
  return buffer;
}

void* PackProto(const google::protobuf::Message& message) {
  std::string serialized;
  {
    google::protobuf::io::StringOutputStream stream(&serialized);
    google::protobuf::io::CodedOutputStream coded(&stream);
    coded.SetSerializationDeterministic(true);
    if (!message.SerializeToCodedStream(&coded)) return Pack(kAnalyzerFailure, "the answer could not be serialized");
  }
  return Pack(kAccepted, serialized);
}

void* PackStatus(const absl::Status& status) {
  if (status.code() == absl::StatusCode::kInvalidArgument) return Pack(kRejected, status.message());
  return Pack(kAnalyzerFailure, absl::StrCat(absl::StatusCodeToString(status.code()), ": ", status.message()));
}

bool HasUnknownFields(const google::protobuf::Message& m) {
  return !m.GetReflection()->GetUnknownFields(m).empty();
}

// Empty when the request states everything this bridge requires; otherwise the reason of the refusal.
std::string CheckRequest(const AnalyzeRequest& request) {
  if (HasUnknownFields(request)) return "AnalyzeRequest has fields this build does not know";
  if (request.target_case() != AnalyzeRequest::kSqlStatement) {
    return "AnalyzeRequest needs sql_statement (exactly one statement); other targets are not served";
  }
  if (request.has_registered_catalog_id()) return "registered_catalog_id is not served: the module keeps no state";
  if (request.has_descriptor_pool_list()) return "descriptor_pool_list is not served";
  if (!request.has_options()) return "AnalyzeRequest needs options";
  const auto& options = request.options();
  if (HasUnknownFields(options)) return "options has fields this build does not know";
  if (!options.has_language_options()) return "options.language_options must be stated";
  const auto& language = options.language_options();
  if (HasUnknownFields(language)) return "options.language_options has fields this build does not know";
  if (!language.has_product_mode()) return "options.language_options.product_mode must be stated";
  if (!options.has_default_timezone() || options.default_timezone().empty()) {
    return "options.default_timezone must be stated";
  }
  if (!options.has_prune_unused_columns()) return "options.prune_unused_columns must be stated";
  if (!options.has_preserve_column_aliases()) return "options.preserve_column_aliases must be stated";
  if (!request.has_simple_catalog()) return "AnalyzeRequest needs simple_catalog";
  if (!request.simple_catalog().has_builtin_function_options()) {
    return "simple_catalog.builtin_function_options must be stated";
  }
  return "";
}

std::string Identity() {
  // What a default-constructed AnalyzerOptions of THIS build says, read back at run time (not a hand-written
  // claim). These settings have no field in AnalyzerOptionsProto: a request cannot change them.
  const googlesql::AnalyzerOptions defaults;
  std::string s;
  const auto line = [&s](absl::string_view key, absl::string_view value) { absl::StrAppend(&s, key, "=", value, "\n"); };
  line("flowtract_analyzer_abi", absl::StrCat(kAbiVersion));
  line("googlesql_tag", FT_GOOGLESQL_TAG);
  line("googlesql_commit", FT_GOOGLESQL_COMMIT);
  line("patches_sha256", FT_PATCHES_SHA256);
  line("bridge_sources_sha256", FT_BRIDGE_SOURCES_SHA256);
  line("tzdata_version", flowtract::TzVersion());
  line("tzdata_source_sha256", FT_TZDATA_SHA256);
  line("tzcode_source_sha256", FT_TZCODE_SHA256);
  line("tzdata_content_sha256", flowtract::TzContentSha256());
  line("tzdata_zone_count", absl::StrCat(flowtract::TzZoneCount()));
  line("emsdk_version", FT_EMSDK_VERSION);
#ifdef __EMSCRIPTEN__
  line("target", "wasm32-emscripten");
#else
  line("target", "native-comparison-build");
#endif
  line("fold_literal_cast", defaults.fold_literal_cast() ? "true" : "false");
  line("builtin_default_timezone", defaults.default_time_zone().name());
  return s;
}

}  // namespace

extern "C" {

FT_EXPORT
uint32_t ft_abi_version() { return kAbiVersion; }

FT_EXPORT
void* ft_identity() {
  EnsureInitialized();
  return Pack(kAccepted, Identity());
}

FT_EXPORT
void* ft_analyze(const void* request_bytes, uint32_t request_size) {
  EnsureInitialized();
  AnalyzeRequest request;
  if (!request.ParseFromArray(request_bytes, static_cast<int>(request_size))) {
    return Pack(kInvalidRequest, "the bytes are not an AnalyzeRequest");
  }
  const std::string refusal = CheckRequest(request);
  if (!refusal.empty()) return Pack(kInvalidRequest, refusal);

  const std::vector<const google::protobuf::DescriptorPool*> pools = {
      google::protobuf::DescriptorPool::generated_pool()};
  googlesql::TypeFactory type_factory;

  googlesql::AnalyzerOptions options;
  const absl::Status options_status =
      googlesql::AnalyzerOptions::Deserialize(request.options(), pools, &type_factory, &options);
  if (!options_status.ok()) return Pack(kInvalidRequest, absl::StrCat("options: ", options_status.message()));

  absl::StatusOr<std::unique_ptr<googlesql::SimpleCatalog>> catalog = googlesql::SimpleCatalog::Deserialize(
      request.simple_catalog(), pools, &type_factory, /*extended_type_deserializer=*/nullptr);
  if (!catalog.ok()) return Pack(kInvalidRequest, absl::StrCat("simple_catalog: ", catalog.status().message()));

  std::unique_ptr<const googlesql::AnalyzerOutput> output;
  const absl::Status status =
      googlesql::AnalyzeStatement(request.sql_statement(), options, catalog->get(), &type_factory, &output);
  if (!status.ok()) return PackStatus(status);

  AnalyzeResponse response;
  googlesql::FileDescriptorSetMap file_descriptor_set_map;
  const absl::Status saved =
      output->resolved_statement()->SaveTo(&file_descriptor_set_map, response.mutable_resolved_statement());
  if (!saved.ok()) return Pack(kAnalyzerFailure, absl::StrCat("SaveTo: ", saved.message()));
  // Types that need a descriptor set outside the generated pool cannot be carried by this answer
  if (file_descriptor_set_map.size() > 1) {
    return Pack(kAnalyzerFailure, "the resolved statement refers to a descriptor pool the answer cannot carry");
  }

  return PackProto(response);
}

FT_EXPORT
void* ft_extract_table_names(const void* request_bytes, uint32_t request_size) {
  EnsureInitialized();
  googlesql::local_service::ExtractTableNamesFromStatementRequest request;
  if (!request.ParseFromArray(request_bytes, static_cast<int>(request_size))) {
    return Pack(kInvalidRequest, "the bytes are not an ExtractTableNamesFromStatementRequest");
  }
  if (HasUnknownFields(request)) return Pack(kInvalidRequest, "the request has fields this build does not know");
  if (!request.has_sql_statement()) return Pack(kInvalidRequest, "the request needs sql_statement");
  if (request.allow_script()) return Pack(kInvalidRequest, "allow_script is not served: exactly one statement");
  if (!request.has_options()) return Pack(kInvalidRequest, "options (the language options) must be stated");
  if (HasUnknownFields(request.options())) return Pack(kInvalidRequest, "options has fields this build does not know");
  if (!request.options().has_product_mode()) return Pack(kInvalidRequest, "options.product_mode must be stated");

  // As the official local service does it: default analyzer options carrying the language options of the request
  googlesql::AnalyzerOptions options{googlesql::LanguageOptions(request.options())};
  googlesql::TableNamesSet table_names;
  const absl::Status status = googlesql::ExtractTableNamesFromStatement(request.sql_statement(), options, &table_names);
  if (!status.ok()) return PackStatus(status);
  googlesql::local_service::ExtractTableNamesFromStatementResponse response;
  // TableNamesSet is an ordered set: the order of the answer is the order of the name paths
  for (const std::vector<std::string>& name : table_names) {
    auto* out = response.add_table_name();
    for (const std::string& segment : name) out->add_table_name_segment(segment);
  }
  return PackProto(response);
}

}  // extern "C"

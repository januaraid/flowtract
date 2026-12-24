// Part of Flowtract (Apache License 2.0, see /LICENSE). See ../README.md for what is derived from other work.
//
// The interface of Flowtract's analyzer module: the official GoogleSQL analyzer (google/googlesql, with the patches
// ../README.md lists) behind three calls. The module is built by Flowtract from the official source; Google does not
// build, test or support this WebAssembly form.
//
//   uint32 ft_abi_version()                    version of this interface (kAbiVersion)
//   void*  malloc(uint32 size), void free(void* p)   the C library's; for request bytes and to release answers
//   void*  ft_identity()                       answer block: what this module is (see Identity())
//   void*  ft_analyze(const void* p, uint32 n) answer block for one googlesql.local_service.AnalyzeRequest
//   void*  ft_extract_table_names(const void* p, uint32 n)
//                                              answer block for one
//                                              googlesql.local_service.ExtractTableNamesFromStatementRequest
//   void*  ft_parse_script(const void* p, uint32 n)
//                                              answer block for one googlesql.local_service.ParseRequest with
//                                              allow_script
//   const void* ft_diagnostics()               (host_stubs.c) static area: uint32 length, then the first bytes the
//                                              module wrote to its discarded standard streams; readable after a trap
//
// Answer block (released by the caller with free):
//     bytes 0..3   size = 1 + payload length, uint32 little endian
//     byte  4      status
//     bytes 5..    payload
//   status 0  kAccepted        payload = serialized googlesql.local_service.AnalyzeResponse with
//                              resolved_statement set, ExtractTableNamesFromStatementResponse, or
//                              ParseResponse with parsed_script set (deterministic serialization); for ft_identity the identity text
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
// ft_parse_script (the official ParseScript and ParseTreeSerializer: parser only, no catalog, no name or type is
// resolved) is refused unless the request has sql_statement and options as above and allow_script = true; a
// parse_resume_location is refused. An accepted script is one the parser accepts, never a verdict about its meaning.
//
// Declared table functions. The official SimpleCatalog::Deserialize cannot build a table function whose output
// columns depend on its arguments unless the relation is the first argument (ML.PREDICT has its MODEL there). So a
// custom_tvf of type BASIS_TVF, anywhere in simple_catalog, is built by this file (see AddDeclaredTableFunction).
// Its one signature states the output columns in return_type.options.relation_input_schema, in output order:
//   * an entry with is_passthrough_column = true and an argument number (decimal, from 0) as its name stands for
//     all columns of that argument: the output columns of a MODEL, the columns of a relation;
//   * every other entry is one column, with its name and type.
// A top-level sub-catalog that holds nothing but custom functions and table functions is a namespace: its functions
// are added after the builtin ones, so that a namespace the builtin functions also use (AI) can be extended. A
// function that exists already is never replaced: status 2.
//
// The call keeps no state: catalog, type factory and options are built from the request and dropped after it.
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "absl/container/flat_hash_set.h"
#include "absl/status/status.h"
#include "absl/status/statusor.h"
#include "absl/strings/ascii.h"
#include "absl/strings/numbers.h"
#include "absl/strings/str_cat.h"
#include "absl/strings/string_view.h"
#include "bridge/tz_embedded.h"
#include "ft_build_identity.h"
#include "google/protobuf/descriptor.h"
#include "google/protobuf/io/coded_stream.h"
#include "google/protobuf/io/zero_copy_stream_impl_lite.h"
#include "google/protobuf/message.h"
#include "googlesql/common/errors.h"
#include "googlesql/local_service/local_service.pb.h"
#include "googlesql/parser/parse_tree_serializer.h"
#include "googlesql/parser/parser.h"
#include "googlesql/public/analyzer.h"
#include "googlesql/public/analyzer_options.h"
#include "googlesql/public/analyzer_output.h"
#include "googlesql/public/catalog.h"
#include "googlesql/public/error_helpers.h"
#include "googlesql/public/function.h"
#include "googlesql/public/function.pb.h"
#include "googlesql/public/function_signature.h"
#include "googlesql/public/language_options.h"
#include "googlesql/public/simple_catalog.h"
#include "googlesql/public/table_valued_function.h"
#include "googlesql/public/type.h"
#include "googlesql/public/types/type_deserializer.h"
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

constexpr uint32_t kAbiVersion = 2;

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

// The same for the requests that need the parser only (sql_statement and the language options, no catalog).
template <typename Request>
std::string CheckParserRequest(const Request& request) {
  if (HasUnknownFields(request)) return "the request has fields this build does not know";
  if (!request.has_sql_statement()) return "the request needs sql_statement";
  if (!request.has_options()) return "options (the language options) must be stated";
  if (HasUnknownFields(request.options())) return "options has fields this build does not know";
  if (!request.options().has_product_mode()) return "options.product_mode must be stated";
  return "";
}

// A declaration taken out of the catalog of the request, with the path of the sub-catalog it stands in.
struct Declared {
  std::vector<std::string> path;
  googlesql::FunctionProto function;       // set if !is_table_function
  googlesql::TableValuedFunctionProto tvf;  // set if is_table_function
  bool is_table_function = false;
};

bool IsArgumentDependent(const googlesql::TableValuedFunctionProto& tvf) {
  return tvf.type() == googlesql::FunctionEnums::BASIS_TVF;
}

// True if the sub-catalog holds nothing but custom functions and table functions.
bool IsNamespace(const googlesql::SimpleCatalogProto& catalog) {
  googlesql::SimpleCatalogProto rest = catalog;
  rest.clear_name();
  rest.clear_custom_function();
  rest.clear_custom_tvf();
  return rest.ByteSizeLong() == 0 && catalog.custom_function_size() + catalog.custom_tvf_size() > 0;
}

// Moves the table functions this file builds out of `catalog` and its sub-catalogs; at the top level also the
// namespaces. Everything else stays for the official deserializer. The order of the request is kept.
void TakeDeclared(googlesql::SimpleCatalogProto* catalog, std::vector<std::string>* path, std::vector<Declared>* out) {
  google::protobuf::RepeatedPtrField<googlesql::TableValuedFunctionProto> tvfs;
  tvfs.Swap(catalog->mutable_custom_tvf());
  for (auto& tvf : tvfs) {
    if (!IsArgumentDependent(tvf)) {
      *catalog->add_custom_tvf() = std::move(tvf);
      continue;
    }
    Declared& d = out->emplace_back();
    d.path = *path;
    d.tvf = std::move(tvf);
    d.is_table_function = true;
  }
  google::protobuf::RepeatedPtrField<googlesql::SimpleCatalogProto> subs;
  subs.Swap(catalog->mutable_catalog());
  for (auto& sub : subs) {
    path->push_back(sub.name());
    if (path->size() == 1 && IsNamespace(sub)) {
      for (auto& function : *sub.mutable_custom_function()) {
        Declared& d = out->emplace_back();
        d.path = *path;
        d.function = std::move(function);
      }
      for (auto& tvf : *sub.mutable_custom_tvf()) {
        Declared& d = out->emplace_back();
        d.path = *path;
        d.tvf = std::move(tvf);
        d.is_table_function = true;
      }
    } else {
      TakeDeclared(&sub, path, out);
      *catalog->add_catalog() = std::move(sub);
    }
    path->pop_back();
  }
}

// One entry of the declared output: a column, or all columns of an argument.
struct OutputEntry {
  int argument = -1;  // >= 0: all columns of this argument
  std::vector<googlesql::TVFSchemaColumn> column;  // exactly one if argument < 0
};

absl::StatusOr<std::shared_ptr<googlesql::TVFSignature>> ComputeOutput(
    const std::string& name, const std::vector<OutputEntry>& entries,
    const std::vector<googlesql::TVFInputArgumentType>& arguments) {
  std::vector<googlesql::TVFSchemaColumn> columns;
  for (const OutputEntry& entry : entries) {
    if (entry.argument < 0) {
      columns.push_back(entry.column.front());
      continue;
    }
    if (entry.argument >= static_cast<int>(arguments.size())) {
      return absl::InvalidArgumentError(absl::StrCat("declaration of ", name, ": no argument ", entry.argument));
    }
    const googlesql::TVFInputArgumentType& argument = arguments[entry.argument];
    if (argument.is_model()) {
      const googlesql::Model* model = argument.model().model();
      for (uint64_t i = 0; i < model->NumOutputs(); ++i) {
        const googlesql::Column* column = model->GetOutput(static_cast<int>(i));
        columns.emplace_back(column->Name(),
                             googlesql::AnnotatedType(column->GetType(), column->GetTypeAnnotationMap()));
      }
    } else if (argument.is_relation()) {
      if (argument.relation().is_value_table()) {
        return absl::InvalidArgumentError(absl::StrCat("declaration of ", name, ": argument ", entry.argument,
                                                       " is a value table, whose columns have no names"));
      }
      for (const googlesql::TVFSchemaColumn& column : argument.relation().columns()) {
        if (column.is_pseudo_column) continue;
        // Not marked as passed through: the resolver leaves such a column out of the names of the call
        columns.emplace_back(column.name, column.annotated_type());
      }
    } else {
      return absl::InvalidArgumentError(
          absl::StrCat("declaration of ", name, ": argument ", entry.argument, " is neither a model nor a relation"));
    }
  }
  // Which of two columns of one name is meant, or how a nameless one is called, no declaration says
  absl::flat_hash_set<std::string> seen;
  for (const googlesql::TVFSchemaColumn& column : columns) {
    if (column.name.empty() || column.name.front() == '$') {  // $: a name the analyzer made up
      return absl::InvalidArgumentError(absl::StrCat("output of ", name, ": a column without a name"));
    }
    if (!seen.insert(absl::AsciiStrToLower(column.name)).second) {
      return absl::InvalidArgumentError(absl::StrCat("output of ", name, ": two columns named ", column.name));
    }
  }
  return googlesql::TVFSignature::Create(arguments, googlesql::TVFRelation(std::move(columns)));
}

// Builds a declared table function whose output columns depend on its arguments.
absl::StatusOr<std::unique_ptr<googlesql::TableValuedFunction>> BuildTableFunction(
    googlesql::TableValuedFunctionProto proto, const googlesql::TypeDeserializer& types) {
  const std::vector<std::string> name_path(proto.name_path().begin(), proto.name_path().end());
  if (name_path.empty()) return absl::InvalidArgumentError("a table function without a name");
  const std::string name = name_path.back();
  if (!proto.has_signature() || proto.signatures_size() > 0) {
    return absl::InvalidArgumentError(absl::StrCat("table function ", name, ": exactly one signature must be stated"));
  }
  auto* result = proto.mutable_signature()->mutable_return_type()->mutable_options();
  if (!result->has_relation_input_schema()) {
    return absl::InvalidArgumentError(absl::StrCat("table function ", name, ": the output columns must be stated"));
  }
  if (result->relation_input_schema().is_value_table()) {
    return absl::InvalidArgumentError(absl::StrCat("table function ", name, ": a value table is not served"));
  }
  std::vector<OutputEntry> entries;
  for (const auto& column : result->relation_input_schema().column()) {
    OutputEntry& entry = entries.emplace_back();
    if (column.is_passthrough_column()) {
      if (column.has_type() || !absl::SimpleAtoi(column.name(), &entry.argument) || entry.argument < 0) {
        return absl::InvalidArgumentError(
            absl::StrCat("table function ", name, ": an entry for an argument has its number as name and no type"));
      }
      continue;
    }
    absl::StatusOr<googlesql::TVFSchemaColumn> parsed = googlesql::TVFSchemaColumn::FromProto(column, types);
    if (!parsed.ok()) return parsed.status();
    entry.column.push_back(*std::move(parsed));
  }
  result->clear_relation_input_schema();  // the signature then returns some relation; its columns come from `entries`
  absl::StatusOr<std::unique_ptr<googlesql::FunctionSignature>> signature =
      googlesql::FunctionSignature::Deserialize(proto.signature(), types);
  if (!signature.ok()) return signature.status();
  const absl::Status valid = (*signature)->IsValidForTableValuedFunction();
  if (!valid.ok()) return valid;
  googlesql::TableValuedFunctionOptions options;
  options.set_compute_result_type_callback(
      [name, entries](googlesql::Catalog*, googlesql::TypeFactory*, const googlesql::FunctionSignature&,
                      const std::vector<googlesql::TVFInputArgumentType>& arguments,
                      const googlesql::AnalyzerOptions&) { return ComputeOutput(name, entries, arguments); });
  return std::make_unique<googlesql::TableValuedFunction>(
      name_path, proto.group(), std::vector<googlesql::FunctionSignature>{**signature}, std::move(options));
}

absl::Status AddDeclared(const Declared& declared, const googlesql::TypeDeserializer& types,
                         googlesql::SimpleCatalog* root) {
  googlesql::SimpleCatalog* catalog = root;
  for (const std::string& name : declared.path) {
    googlesql::Catalog* next = nullptr;
    const absl::Status found = catalog->GetCatalog(name, &next);
    if (!found.ok() && !absl::IsNotFound(found)) return found;
    if (next == nullptr) {
      catalog = catalog->MakeOwnedSimpleCatalog(name);
    } else if (next->Is<googlesql::SimpleCatalog>()) {
      catalog = next->GetAs<googlesql::SimpleCatalog>();
    } else {
      return absl::InvalidArgumentError(absl::StrCat("the catalog ", name, " cannot be extended"));
    }
  }
  if (declared.is_table_function) {
    std::unique_ptr<googlesql::TableValuedFunction> tvf;
    if (IsArgumentDependent(declared.tvf)) {
      absl::StatusOr<std::unique_ptr<googlesql::TableValuedFunction>> built = BuildTableFunction(declared.tvf, types);
      if (!built.ok()) return built.status();
      tvf = *std::move(built);
    } else {
      const absl::Status read = googlesql::TableValuedFunction::Deserialize(declared.tvf, types, &tvf);
      if (!read.ok()) return read;
    }
    const std::string name = tvf->Name();
    if (!catalog->AddOwnedTableValuedFunctionIfNotPresent(&tvf)) {
      return absl::InvalidArgumentError(absl::StrCat("the table function ", name, " exists already"));
    }
    return absl::OkStatus();
  }
  absl::StatusOr<std::unique_ptr<googlesql::Function>> function =
      googlesql::Function::Deserialize(declared.function, types);
  if (!function.ok()) return function.status();
  const std::string name = (*function)->Name();
  if (!catalog->AddOwnedFunctionIfNotPresent(&*function)) {
    return absl::InvalidArgumentError(absl::StrCat("the function ", name, " exists already"));
  }
  return absl::OkStatus();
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

  std::vector<Declared> declared;
  std::vector<std::string> path;
  TakeDeclared(request.mutable_simple_catalog(), &path, &declared);
  absl::StatusOr<std::unique_ptr<googlesql::SimpleCatalog>> catalog = googlesql::SimpleCatalog::Deserialize(
      request.simple_catalog(), pools, &type_factory, /*extended_type_deserializer=*/nullptr);
  if (!catalog.ok()) return Pack(kInvalidRequest, absl::StrCat("simple_catalog: ", catalog.status().message()));
  const googlesql::TypeDeserializer types(&type_factory, pools);
  for (const Declared& declaration : declared) {
    const absl::Status added = AddDeclared(declaration, types, catalog->get());
    if (!added.ok()) return Pack(kInvalidRequest, absl::StrCat("simple_catalog: ", added.message()));
  }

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
  const std::string refusal = CheckParserRequest(request);
  if (!refusal.empty()) return Pack(kInvalidRequest, refusal);
  if (request.allow_script()) return Pack(kInvalidRequest, "allow_script is not served: exactly one statement");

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

FT_EXPORT
void* ft_parse_script(const void* request_bytes, uint32_t request_size) {
  EnsureInitialized();
  googlesql::local_service::ParseRequest request;
  if (!request.ParseFromArray(request_bytes, static_cast<int>(request_size))) {
    return Pack(kInvalidRequest, "the bytes are not a ParseRequest");
  }
  const std::string refusal = CheckParserRequest(request);
  if (!refusal.empty()) return Pack(kInvalidRequest, refusal);
  if (!request.allow_script()) return Pack(kInvalidRequest, "allow_script must be true: this entry parses a script");

  // As the official local service does it (GoogleSqlLocalServiceImpl::ParseScriptImpl)
  const googlesql::ParserOptions options(/*id_string_pool=*/nullptr, /*arena=*/nullptr,
                                         googlesql::LanguageOptions(request.options()));
  std::unique_ptr<googlesql::ParserOutput> output;
  const absl::Status status = googlesql::ParseScript(
      request.sql_statement(), options,
      googlesql::ErrorMessageOptions{.mode = googlesql::ERROR_MESSAGE_ONE_LINE,
                                     .stability = googlesql::GetDefaultErrorMessageStability()},
      &output);
  if (!status.ok()) return PackStatus(status);
  googlesql::local_service::ParseResponse response;
  const absl::Status serialized =
      googlesql::ParseTreeSerializer::Serialize(output->script(), response.mutable_parsed_script());
  if (!serialized.ok()) return Pack(kAnalyzerFailure, absl::StrCat("Serialize: ", serialized.message()));
  return PackProto(response);
}

}  // extern "C"

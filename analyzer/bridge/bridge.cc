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
// Its declaration is the list `signatures`; `signature` is not served. The entries with one context_id belong
// together. The first of them is a signature the official resolver matches calls with; several (each with a
// context_id of its own) are overloads. The others are its cases: a case states what the arguments of a call are,
// and the columns such a call has. A call has the columns of the first case it fits, else those of the first entry.
// Every entry states output columns in return_type.options.relation_input_schema, in output order:
//   * an entry with is_passthrough_column = true and an argument number (decimal, from 0) as its name stands for
//     all columns of that argument: the output columns of a MODEL, the columns of a relation;
//   * the same with "number:name" stands for one column `name`, a STRUCT of the columns of that relation;
//   * every other entry is one column, with its name and type.
// What a case states of the argument at the same place (see Fits):
//   * ARG_KIND_MODEL: it is the model with the id num_occurrences;
//   * ARG_KIND_RELATION: it has the columns named in options.relation_input_schema, letter case ignored: exactly
//     these in this order, or, with options.extra_relation_input_columns_allowed, these among others;
//   * ARG_KIND_EXPR_FIXED: it has this type, names of STRUCT fields included, or is a NULL without a type of its
//     own (a literal NULL); it is not the default value of the signature, which stands for an argument that is
//     left out; with options.default_value it is a literal with this value, where a part of the stated value that
//     is not set (value_case 0) leaves that part open;
//   * ARG_KIND_VOID: it is left out, which is the default value of the signature;
//   * ARG_KIND_EXPR_ARBITRARY: nothing.
// The choice needs no trust: the reader of the answer compares the columns with those of the contract it chooses
// itself.
// A top-level sub-catalog that holds nothing but custom functions and table functions is a namespace: its functions
// are added after the builtin ones, so that a namespace the builtin functions also use (AI) can be extended. A
// function that exists already is never replaced: status 2.
//
// The call keeps no state: catalog, type factory and options are built from the request and dropped after it.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "absl/container/flat_hash_map.h"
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
#include "googlesql/public/input_argument_type.h"
#include "googlesql/public/language_options.h"
#include "googlesql/public/simple_catalog.h"
#include "googlesql/public/table_valued_function.h"
#include "googlesql/public/type.h"
#include "googlesql/public/types/type_deserializer.h"
#include "googlesql/public/value.h"
#include "googlesql/public/value.pb.h"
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

// One entry of the declared output: a column, all columns of an argument, or a STRUCT of them.
struct OutputEntry {
  int argument = -1;  // >= 0: the columns of this argument
  std::string record;  // not empty: as one column of this name
  std::vector<googlesql::TVFSchemaColumn> column;  // exactly one if argument < 0
};

// What a case states of one argument. The kinds are those of the header of this file.
struct Condition {
  googlesql::SignatureArgumentKind kind = googlesql::ARG_KIND_EXPR_ARBITRARY;
  int64_t model = 0;
  std::vector<std::string> columns;  // in lower case
  bool others = false;
  const googlesql::Type* type = nullptr;
  bool has_value = false;
  googlesql::ValueProto value;
};

struct Case {
  std::vector<Condition> conditions;
  std::vector<OutputEntry> output;
};

// The entries with one context_id.
struct Overload {
  std::vector<std::optional<googlesql::Value>> defaults;  // of the arguments of the signature
  std::vector<OutputEntry> output;
  std::vector<Case> cases;
};

// True if the literal has the stated value; parts that are not set are open.
bool HasValue(const googlesql::Value& literal, const googlesql::ValueProto& stated) {
  if (stated.value_case() == googlesql::ValueProto::VALUE_NOT_SET) return true;
  if (literal.is_null()) return false;
  if (stated.has_struct_value()) {
    if (!literal.type()->IsStruct() || literal.num_fields() != stated.struct_value().field_size()) return false;
    for (int i = 0; i < literal.num_fields(); ++i) {
      if (!HasValue(literal.field(i), stated.struct_value().field(i))) return false;
    }
    return true;
  }
  googlesql::ValueProto actual;
  return literal.Serialize(&actual).ok() && actual.SerializeAsString() == stated.SerializeAsString();
}

bool Fits(const googlesql::TVFInputArgumentType& argument, const Condition& c,
          const std::optional<googlesql::Value>& left_out) {
  if (c.kind == googlesql::ARG_KIND_EXPR_ARBITRARY) return true;
  if (c.kind == googlesql::ARG_KIND_MODEL) {
    return argument.is_model() && argument.model().model()->GetSerializationId() == c.model;
  }
  if (c.kind == googlesql::ARG_KIND_RELATION) {
    if (!argument.is_relation() || argument.relation().is_value_table()) return false;
    std::vector<std::string> names;
    for (const googlesql::TVFSchemaColumn& column : argument.relation().columns()) {
      if (!column.is_pseudo_column) names.push_back(absl::AsciiStrToLower(column.name));
    }
    if (!c.others) return names == c.columns;
    for (const std::string& name : c.columns) {
      if (std::find(names.begin(), names.end(), name) == names.end()) return false;
    }
    return true;
  }
  if (!argument.is_scalar()) return false;
  absl::StatusOr<googlesql::InputArgumentType> scalar = argument.GetScalarArgType();
  if (!scalar.ok()) return false;
  const googlesql::Value* literal = scalar->literal_value();
  const bool absent = left_out.has_value() && literal != nullptr && literal->Equals(*left_out);
  if (c.kind == googlesql::ARG_KIND_VOID) return absent;
  if (absent) return false;
  const bool null = literal != nullptr && literal->is_null();
  if (!null && !scalar->type()->Equals(c.type)) return false;
  return !c.has_value || (literal != nullptr && HasValue(*literal, c.value));
}

const std::vector<OutputEntry>& Choose(const Overload& overload,
                                       const std::vector<googlesql::TVFInputArgumentType>& arguments) {
  for (const Case& c : overload.cases) {
    bool fits = c.conditions.size() == arguments.size();
    for (size_t i = 0; fits && i < arguments.size(); ++i) {
      fits = Fits(arguments[i], c.conditions[i], overload.defaults[i]);
    }
    if (fits) return c.output;
  }
  return overload.output;
}

absl::StatusOr<std::shared_ptr<googlesql::TVFSignature>> ComputeOutput(
    const std::string& name, const std::vector<OutputEntry>& entries, googlesql::TypeFactory* types,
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
    if (argument.is_model() && entry.record.empty()) {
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
      std::vector<googlesql::StructField> fields;
      for (const googlesql::TVFSchemaColumn& column : argument.relation().columns()) {
        if (column.is_pseudo_column) continue;
        if (!entry.record.empty()) {
          if (column.name.empty() || column.name.front() == '$') {
            return absl::InvalidArgumentError(absl::StrCat("argument of ", name, ": a column without a name"));
          }
          if (column.annotated_type().annotation_map != nullptr) {
            return absl::InvalidArgumentError(
                absl::StrCat("argument of ", name, ": the column ", column.name, " has an annotation"));
          }
          fields.emplace_back(column.name, column.type);
          continue;
        }
        // Not marked as passed through: the resolver leaves such a column out of the names of the call
        columns.emplace_back(column.name, column.annotated_type());
      }
      if (!entry.record.empty()) {
        const googlesql::Type* record = nullptr;
        const absl::Status made = types->MakeStructType(fields, &record);
        if (!made.ok()) return made;
        columns.emplace_back(entry.record, record);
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

// The output columns an entry of the declaration states.
absl::StatusOr<std::vector<OutputEntry>> ReadOutput(const std::string& name,
                                                    const googlesql::FunctionSignatureProto& signature,
                                                    const googlesql::TypeDeserializer& types) {
  const auto& options = signature.return_type().options();
  if (!options.has_relation_input_schema()) {
    return absl::InvalidArgumentError(absl::StrCat("table function ", name, ": the output columns must be stated"));
  }
  if (options.relation_input_schema().is_value_table()) {
    return absl::InvalidArgumentError(absl::StrCat("table function ", name, ": a value table is not served"));
  }
  std::vector<OutputEntry> entries;
  for (const auto& column : options.relation_input_schema().column()) {
    OutputEntry& entry = entries.emplace_back();
    if (column.is_passthrough_column()) {
      const std::string& stated = column.name();
      const size_t colon = stated.find(':');
      if (colon != std::string::npos) entry.record = stated.substr(colon + 1);
      if (column.has_type() || !absl::SimpleAtoi(stated.substr(0, colon), &entry.argument) || entry.argument < 0 ||
          (colon != std::string::npos && entry.record.empty())) {
        return absl::InvalidArgumentError(absl::StrCat(
            "table function ", name, ": an entry for an argument has its number, or number:name, as name and no type"));
      }
      continue;
    }
    absl::StatusOr<googlesql::TVFSchemaColumn> parsed = googlesql::TVFSchemaColumn::FromProto(column, types);
    if (!parsed.ok()) return parsed.status();
    entry.column.push_back(*std::move(parsed));
  }
  return entries;
}

absl::StatusOr<Condition> ReadCondition(const std::string& name, const googlesql::FunctionArgumentTypeProto& stated,
                                        const googlesql::TypeDeserializer& types) {
  Condition c;
  c.kind = stated.kind();
  const auto& options = stated.options();
  switch (stated.kind()) {
    case googlesql::ARG_KIND_EXPR_ARBITRARY:
    case googlesql::ARG_KIND_VOID:
      return c;
    case googlesql::ARG_KIND_MODEL:
      c.model = stated.num_occurrences();
      return c;
    case googlesql::ARG_KIND_RELATION:
      for (const auto& column : options.relation_input_schema().column()) {
        c.columns.push_back(absl::AsciiStrToLower(column.name()));
      }
      c.others = options.extra_relation_input_columns_allowed();
      return c;
    case googlesql::ARG_KIND_EXPR_FIXED: {
      absl::StatusOr<const googlesql::Type*> type = types.Deserialize(stated.type());
      if (!type.ok()) return type.status();
      c.type = *type;
      c.has_value = options.has_default_value();
      if (c.has_value) c.value = options.default_value();
      return c;
    }
    default:
      return absl::InvalidArgumentError(absl::StrCat("table function ", name, ": a case states an argument kind that is not served"));
  }
}

// Builds a declared table function whose output columns depend on its arguments.
absl::StatusOr<std::unique_ptr<googlesql::TableValuedFunction>> BuildTableFunction(
    googlesql::TableValuedFunctionProto proto, const googlesql::TypeDeserializer& types) {
  const std::vector<std::string> name_path(proto.name_path().begin(), proto.name_path().end());
  if (name_path.empty()) return absl::InvalidArgumentError("a table function without a name");
  const std::string name = name_path.back();
  if (proto.has_signature() || proto.signatures_size() == 0) {
    return absl::InvalidArgumentError(absl::StrCat("table function ", name, ": its entries must be stated in signatures"));
  }
  std::vector<googlesql::FunctionSignature> signatures;
  auto overloads = std::make_shared<absl::flat_hash_map<int64_t, Overload>>();
  for (googlesql::FunctionSignatureProto& stated : *proto.mutable_signatures()) {
    absl::StatusOr<std::vector<OutputEntry>> output = ReadOutput(name, stated, types);
    if (!output.ok()) return output.status();
    const auto known = overloads->find(stated.context_id());
    if (known != overloads->end()) {
      Case c;
      c.output = *std::move(output);
      for (const auto& argument : stated.argument()) {
        absl::StatusOr<Condition> condition = ReadCondition(name, argument, types);
        if (!condition.ok()) return condition.status();
        c.conditions.push_back(*std::move(condition));
      }
      if (c.conditions.size() != known->second.defaults.size()) {
        return absl::InvalidArgumentError(
            absl::StrCat("table function ", name, ": a case states another number of arguments than its signature"));
      }
      known->second.cases.push_back(std::move(c));
      continue;
    }
    // The signature then returns some relation; its columns come from the entries
    stated.mutable_return_type()->mutable_options()->clear_relation_input_schema();
    absl::StatusOr<std::unique_ptr<googlesql::FunctionSignature>> signature =
        googlesql::FunctionSignature::Deserialize(stated, types);
    if (!signature.ok()) return signature.status();
    const absl::Status valid = (*signature)->IsValidForTableValuedFunction();
    if (!valid.ok()) return valid;
    Overload& overload = (*overloads)[stated.context_id()];
    overload.output = *std::move(output);
    for (const googlesql::FunctionArgumentType& argument : (*signature)->arguments()) {
      overload.defaults.push_back(argument.GetDefault());
    }
    signatures.push_back(**signature);
  }
  googlesql::TableValuedFunctionOptions options;
  options.set_compute_result_type_callback(
      [name, overloads](googlesql::Catalog*, googlesql::TypeFactory* factory, const googlesql::FunctionSignature& matched,
                        const std::vector<googlesql::TVFInputArgumentType>& arguments, const googlesql::AnalyzerOptions&)
          -> absl::StatusOr<std::shared_ptr<googlesql::TVFSignature>> {
        const auto overload = overloads->find(matched.context_id());
        if (overload == overloads->end()) {
          return absl::InternalError(absl::StrCat("table function ", name, ": a signature that was not declared"));
        }
        return ComputeOutput(name, Choose(overload->second, arguments), factory, arguments);
      });
  return std::make_unique<googlesql::TableValuedFunction>(name_path, proto.group(), std::move(signatures),
                                                          std::move(options));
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

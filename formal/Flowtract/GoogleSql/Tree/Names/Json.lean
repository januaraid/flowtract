import Flowtract.GoogleSql.Tree.Names.Op

/-! # Flowtract.GoogleSql.Tree.Names.Json — names of the functions on JSON -/

namespace Flowtract.GoogleSql.Tree

/-- 意味: JSON の関数の表。`STRING` は、日付や時刻の値にも使う。 -/
def jsonOps : List ((String × List Int) × Op) :=
  ([("to_json", .toJson), ("to_json_string", .toJsonString), ("parse_json", .parseJson),
    ("json_value", .value false), ("json_extract_scalar", .value true), ("json_query", .query false), ("json_extract", .query true),
    ("json_value_array", .valueArray false), ("json_extract_string_array", .valueArray true),
    ("json_query_array", .queryArray false), ("json_extract_array", .queryArray true),
    ("$subscript", .subscript), ("json_type", .jsonType),
    ("bool", .toBool), ("int64", .toInt), ("float64", .toFloat), ("string", .toText),
    ("lax_bool", .laxBool), ("lax_int64", .laxInt), ("lax_float64", .laxFloat), ("lax_string", .laxText),
    ("json_array", .array), ("json_object", .object), ("json_set", .set), ("json_array_append", .arrayAppend),
    ("json_array_insert", .arrayInsert), ("json_remove", .remove), ("json_strip_nulls", .stripNulls), ("json_keys", .keys),
    ("json_flatten", .flatten)] : List (String × Core.JsonFact)).map
    fun (n, f) => (("GoogleSQL:" ++ n, []), .fn (.builtin (.json f)))

end Flowtract.GoogleSql.Tree

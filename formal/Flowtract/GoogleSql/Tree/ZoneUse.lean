import Flowtract.GoogleSql.Tree.Convert
import Flowtract.GoogleSql.Tree.Zone

/-!
# Flowtract.GoogleSql.Tree.ZoneUse — which functions use the default time zone, by the documentation

The rewriting of a statement behind `SET @@time_zone` has lists of its own of the functions into which the zone is to be written (`zoneForms`, `zonedNow`, `zoneGrounds`). What a body means under
a default time zone (`Meaning.under`) must not rest on these lists, or a mistake in them would stand on both sides and no comparison would show it. So the dependence is stated here once more, function by function,
from the pages of the GoogleSQL reference of BigQuery, and nothing of the rewriting is used.

`callDepends_documented`: the rewriting agrees with this table, for every call of a function in it. That the table names every built-in function with a meaning in the model is checked at every build, at the end
of this file. A function it does not name counts as dependent, and has no meaning under a zone (`Fn.onZone`).

Trusted is that the table says what the pages say, and that BigQuery does what the pages say.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)

/-- **How a function uses the default time zone.** A place is the number of arguments of a call that names the zone; the part of a date counts as one.

意味: 関数が、既定のタイムゾーンを使うかどうかと、タイムゾーンを書く引数の場所。

* `never` — どの形も使わない
* `plain` — TIMESTAMP を取らず返さない形は使わない。文書に、TIMESTAMP の形は無いか、タイムゾーンについて述べていないので、そのような呼び出しは使うものとみる
* `now k` — `k` 番目の引数にタイムゾーンが無ければ、使う
* `stamp k` — TIMESTAMP を取るか返す形は、`k` 番目の引数にタイムゾーンが無ければ、使う。ほかの形は使わない
* `text k` — `stamp k` と同じ。ただし、TIMESTAMP の値だけを取る形は使わない
* `origin k` — TIMESTAMP の形は、`k` 番目の引数の起点が無ければ、起点を既定のタイムゾーンで読む -/
inductive ZoneUse where
  | never
  | plain
  | now (k : Nat)
  | stamp (k : Nat)
  | text (k : Nat)
  | origin (k : Nat)
  deriving DecidableEq, Repr

/-- 意味: 関数の呼び出しの形のうち、既定のタイムゾーンを使うかどうかを決めるもの。 -/
structure CallShape where
  /-- 意味: 引数か結果の型に TIMESTAMP があること。 -/
  stamped : Bool
  /-- 意味: 書かれた引数の数。 -/
  count : Nat
  /-- 意味: 書かれた最後の引数が文字列であること。 -/
  text : Bool
  /-- 意味: 書かれた引数が TIMESTAMP の値 1 つだけであること。 -/
  alone : Bool

/-- 意味: `k` 番目の引数にタイムゾーンが書かれていること。 -/
def CallShape.zoned (s : CallShape) (k : Nat) : Bool := decide (k ≤ s.count) && s.text

/-- 意味: 使い方が `u` の関数の、形が `s` の呼び出しの結果が、既定のタイムゾーンによりうること。 -/
def ZoneUse.depends (s : CallShape) : ZoneUse → Bool
  | .never => false
  | .plain => s.stamped
  | .now k => !s.zoned k
  | .stamp k => s.stamped && !s.zoned k
  | .text k => s.stamped && !s.zoned k && !s.alone
  | .origin k => s.stamped && !decide (k ≤ s.count)

/-- 意味: 既定のタイムゾーンの代わりに、タイムゾーンを書ける引数の場所。 -/
def ZoneUse.place : ZoneUse → Option Nat
  | .now k | .stamp k | .text k => some k
  | _ => none

/-- 意味: 文書のページと、そこにある関数の、既定のタイムゾーンの使い方。 -/
structure ZoneEntry where
  page : String
  use : ZoneUse
  names : List String

/-- What the pages say of a call without a zone: TIMESTAMP, DATE, DATETIME, TIME, CURRENT_DATE and the three TRUNC name the default time zone; FORMAT_TIMESTAMP, STRING, EXTRACT, CURRENT_DATETIME and
CURRENT_TIME only have the argument, and the ground is the page "System variables" (`Meaning.under`). That the origin of TIMESTAMP_BUCKET is read in the default time zone was observed: after SET @@time_zone
it is 1950-01-01 00:00:00 in that zone, for Asia/Tokyo in a call, for Asia/Tokyo and America/New_York inside a temporary function (BigQuery, 2026-12-28). In the same runs DATE_TRUNC and DATETIME_TRUNC of
a TIMESTAMP gave what the forms with 'Asia/Tokyo' written give. These are finitely many observations.

意味: 形式モデルに意味のある組み込みの関数のすべてと、既定のタイムゾーンの使い方。根拠は公式文書「GoogleSQL reference」のページで、書き入れる処理の一覧（`zoneForms`、`zonedNow`、`zoneGrounds`）は使わない。 -/
def zoneTable : List ZoneEntry := ([
    ⟨"Date functions; Datetime functions; Time functions", .now 1, ["current_date", "current_datetime", "current_time"]⟩,
    ⟨"Date functions; Datetime functions; Time functions; Timestamp functions, STRING", .stamp 2, ["date", "datetime", "time", "string"]⟩,
    ⟨"Timestamp functions, EXTRACT: the forms of DATE, DATETIME and TIME, which the analyzer names by themselves", .stamp 2, ["$extract_date", "$extract_time", "$extract_datetime"]⟩,
    ⟨"Timestamp functions, EXTRACT, TIMESTAMP_TRUNC, FORMAT_TIMESTAMP, PARSE_TIMESTAMP; Date functions, DATE_TRUNC; Datetime functions, DATETIME_TRUNC", .stamp 3, ["$extract", "timestamp_trunc", "date_trunc", "datetime_trunc", "format_timestamp", "parse_timestamp"]⟩,
    ⟨"no page: the pages of FORMAT_DATE and FORMAT_DATETIME list no TIMESTAMP, but the analyzer has such forms, with the arguments of FORMAT_TIMESTAMP", .stamp 3, ["format_date", "format_datetime"]⟩,
    ⟨"Timestamp functions, TIMESTAMP; the page lists no form that takes a TIMESTAMP, which gives back its argument", .text 2, ["timestamp"]⟩,
    ⟨"no page: the function that reads a text as TIMESTAMP(text, zone) does, written by Flowtract", .stamp 2, ["$timestamp_in"]⟩,
    ⟨"Time series functions, TIMESTAMP_BUCKET", .origin 3, ["timestamp_bucket"]⟩,
    ⟨"Timestamp functions: a number of seconds, milliseconds or microseconds since 1970-01-01 00:00:00 UTC, and the present moment", .never, ["current_timestamp", "unix_seconds", "unix_millis", "unix_micros", "timestamp_seconds", "timestamp_millis", "timestamp_micros"]⟩,
    ⟨"Timestamp functions, TIMESTAMP_ADD and TIMESTAMP_SUB: independent of any time zone, a DAY is 24 hours. TIMESTAMP_DIFF: a DAY is 24 hours. Array functions, Range functions: the steps, with no word on a zone", .never, ["timestamp_add", "timestamp_sub", "timestamp_diff", "generate_timestamp_array", "generate_range_array"]⟩,
    ⟨"Data types: a TIMESTAMP is an absolute point in time, independent of any time zone. Operators: moments are compared", .never, ["$equal", "$not_equal", "$less", "$less_or_equal", "$greater", "$greater_or_equal", "$between", "$in", "$in_array", "$is_null", "$is_distinct_from",
      "$is_not_distinct_from"]⟩,
    ⟨"Conditional expressions; Mathematical functions, GREATEST, LEAST, RANGE_BUCKET: a value is chosen by comparing, or counted", .never, ["if", "ifnull", "nullif", "coalesce", "$case_no_value", "$case_with_value", "greatest", "least", "range_bucket"]⟩,
    ⟨"Aggregate functions; Approximate aggregate functions; Navigation functions: values are counted, compared and handed on", .never, ["count", "min", "max", "any_value", "max_by", "min_by", "array_agg", "array_concat_agg", "approx_count_distinct", "approx_quantiles", "approx_top_count", "lag", "lead",
      "first_value", "last_value", "nth_value", "percentile_disc"]⟩,
    ⟨"Array functions; Range functions: values are put together, taken out and compared", .never, ["$make_array", "array_length", "array_concat", "array_reverse", "array_slice", "array_first", "array_last", "$array_at_offset", "$array_at_ordinal",
      "$safe_array_at_offset", "$safe_array_at_ordinal", "range", "range_contains", "range_overlaps", "range_intersect", "range_start", "range_end", "range_is_start_unbounded",
      "range_is_end_unbounded"]⟩,
    ⟨"JSON functions, JSON encodings: a TIMESTAMP is written with Z, the sign of UTC", .never, ["to_json", "to_json_string", "json_object", "json_array"]⟩,
    ⟨"String functions, FORMAT: the examples of %t show UTC, no rule is stated; the public source of GoogleSQL writes UTC (public/types/simple_type.cc)", .never, ["format"]⟩,
    ⟨"Debugging functions, ERROR: no value is returned", .never, ["error"]⟩,
    ⟨"Operators", .plain, ["$and", "$or", "$not", "$is_true", "$is_false", "$concat_op", "$like", "$like_any", "$like_all", "$not_like_any", "$not_like_all", "$like_any_array", "$like_all_array",
      "$not_like_any_array", "$not_like_all_array", "$interval", "$add", "$subtract", "$multiply", "$divide", "$unary_minus", "$bitwise_not", "$bitwise_and", "$bitwise_or",
      "$bitwise_xor", "$bitwise_left_shift", "$bitwise_right_shift", "$count_star"]⟩,
    ⟨"String functions; Utility functions; Search functions", .plain, ["concat", "length", "starts_with", "ends_with", "byte_length", "char_length", "substr", "left", "right", "lpad", "rpad", "trim", "ltrim", "rtrim", "replace", "split",
      "strpos", "reverse", "repeat", "translate", "edit_distance", "to_hex", "from_hex", "to_base64", "to_base32", "unicode", "to_code_points", "code_points_to_bytes", "upper",
      "lower", "initcap", "soundex", "ascii", "chr", "code_points_to_string", "instr", "safe_convert_bytes_to_string", "from_base64", "from_base32", "regexp_contains",
      "regexp_extract", "regexp_extract_all", "regexp_instr", "regexp_replace", "normalize", "normalize_and_casefold", "zstd_compress", "zstd_decompress_to_bytes",
      "zstd_decompress_to_string", "contains_substr", "regexp_extract_groups"]⟩,
    ⟨"Hash functions", .plain, ["md5", "sha1", "sha256", "sha512", "farm_fingerprint"]⟩,
    ⟨"Date functions; Datetime functions; Time functions; Interval functions; Time series functions", .plain, ["date_add", "datetime_add", "date_sub", "datetime_sub", "date_diff", "datetime_diff", "last_day", "time_add", "time_sub", "time_diff", "time_trunc",
      "generate_date_array", "unix_date", "date_from_unix_date", "format_time", "parse_date", "parse_datetime", "parse_time", "make_interval", "justify_hours", "justify_days",
      "justify_interval", "date_bucket", "datetime_bucket"]⟩,
    ⟨"no page: functions that the analyzer or Flowtract writes for the name of a zone, for lengths and digits of a type, and for a field of JSON", .plain, ["$zone_name", "$type_length", "$type_digits", "$json_field", "$column_limits"]⟩,
    ⟨"Mathematical functions; Conversion functions", .plain, ["div", "mod", "abs", "safe_add", "safe_subtract", "safe_multiply", "safe_divide", "safe_negate", "sign", "ceil", "floor", "is_nan", "is_inf", "ieee_divide", "bit_count",
      "round", "trunc", "sqrt", "cbrt", "pow", "exp", "ln", "log", "log10", "cos", "cosh", "acos", "acosh", "sin", "sinh", "asin", "asinh", "tan", "tanh", "atan", "atanh",
      "atan2", "sec", "sech", "csc", "csch", "cot", "coth", "parse_numeric", "parse_bignumeric", "pi"]⟩,
    ⟨"Array functions; Mathematical functions", .plain, ["array_to_string", "generate_array", "cosine_distance", "euclidean_distance", "array_is_distinct"]⟩,
    ⟨"JSON functions", .plain, ["parse_json", "json_value", "json_extract_scalar", "json_query", "json_extract", "json_value_array", "json_extract_string_array", "json_query_array",
      "json_extract_array", "$subscript", "json_type", "bool", "int64", "float64", "lax_bool", "lax_int64", "lax_float64", "lax_string", "json_set", "json_array_append",
      "json_array_insert", "json_remove", "json_strip_nulls", "json_keys", "json_flatten"]⟩,
    ⟨"Net functions", .plain, ["net.ip_net_mask", "net.ip_trunc", "net.ipv4_from_int64", "net.ipv4_to_int64", "net.host", "net.public_suffix", "net.reg_domain", "net.ip_from_string",
      "net.safe_ip_from_string", "net.ip_to_string"]⟩,
    ⟨"Security functions; Utility functions; Mathematical functions", .plain, ["session_user", "typeof", "rand", "generate_uuid"]⟩,
    ⟨"Geography functions", .plain, ["s2_cellidfrompoint", "s2_coveringcellids", "st_angle", "st_azimuth", "st_area", "st_length", "st_perimeter", "st_asbinary", "st_asgeojson", "st_astext", "st_boundary",
      "st_boundingbox", "st_buffer", "st_bufferwithtolerance", "st_centroid", "st_closestpoint", "st_contains", "st_within", "st_covers", "st_coveredby", "st_intersects",
      "st_disjoint", "st_touches", "st_equals", "st_dwithin", "st_distance", "st_maxdistance", "st_hausdorffdistance", "st_hausdorffdwithin", "st_convexhull", "st_difference",
      "st_intersection", "st_union", "st_dimension", "st_dump", "st_geometrytype", "st_isempty", "st_isclosed", "st_iscollection", "st_isring", "st_numgeometries",
      "st_numpoints", "st_startpoint", "st_endpoint", "st_pointn", "st_exteriorring", "st_interiorrings", "st_lineinterpolatepoint", "st_linelocatepoint", "st_linesubstring",
      "st_makeline", "st_makepolygon", "st_makepolygonoriented", "st_geogpoint", "st_geogfrom", "st_geogfromtext", "st_geogfromgeojson", "st_geogfromwkb", "st_geohash",
      "st_geogpointfromgeohash", "st_x", "st_y", "st_intersectsbox", "st_simplify", "st_snaptogrid"]⟩,
    ⟨"AEAD encryption functions; DLP encryption functions", .plain, ["keys.new_keyset", "keys.add_key_from_raw_bytes", "keys.keyset_from_json", "keys.keyset_to_json", "keys.keyset_length", "keys.rotate_keyset", "keys.new_wrapped_keyset",
      "keys.rewrap_keyset", "keys.rotate_wrapped_keyset", "keys.keyset_chain", "aead.encrypt", "aead.decrypt_string", "aead.decrypt_bytes", "deterministic_encrypt",
      "deterministic_decrypt_string", "deterministic_decrypt_bytes", "fpe_encrypt", "fpe_decrypt"]⟩,
    ⟨"HyperLogLog++ functions", .plain, ["hll_count.extract", "hll_count.init", "hll_count.merge", "hll_count.merge_partial"]⟩,
    ⟨"KLL quantile functions", .plain, ["kll_quantiles.extract_int64", "kll_quantiles.extract_float64", "kll_quantiles.extract_point_int64", "kll_quantiles.extract_point_float64", "kll_quantiles.init_int64",
      "kll_quantiles.init_float64", "kll_quantiles.merge_partial", "kll_quantiles.merge_int64", "kll_quantiles.merge_float64", "kll_quantiles.merge_point_int64",
      "kll_quantiles.merge_point_float64"]⟩,
    ⟨"Aggregate functions; Statistical aggregate functions; Bit functions; Approximate aggregate functions", .plain, ["countif", "sum", "avg", "logical_or", "logical_and", "string_agg", "bit_and", "bit_or", "bit_xor", "stddev_pop", "stddev_samp", "var_pop", "var_samp", "corr",
      "covar_pop", "covar_samp", "approx_top_sum"]⟩,
    ⟨"The ML.DISTANCE function (BigQuery ML reference): numbers and text only", .plain, ["ml.distance"]⟩,
    ⟨"Numbering functions; Navigation functions", .plain, ["row_number", "rank", "dense_rank", "percent_rank", "cume_dist", "ntile", "percentile_cont"]⟩] : List ZoneEntry).map fun e => { e with names := e.names.map ("GoogleSQL:" ++ ·) }

/-- 意味: 関数 `n` の、既定のタイムゾーンの使い方。表に無ければ「なし」。 -/
def zoneUse? (n : String) : Option ZoneUse := (zoneTable.find? (·.names.contains n)).map (·.use)

-- No function stands in the table twice.
#guard (zoneTable.flatMap (·.names)).eraseDups.length == (zoneTable.flatMap (·.names)).length

/-! ## The rewriting agrees -/

theorem lookup_named {α : Type} {n : String} : ∀ {l : List (String × α)}, (l.lookup n).isSome = true → n ∈ l.map (·.1)
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · simp_all
    · exact List.mem_cons_of_mem _ (lookup_named h)

/-- 意味: 使い方が `u` であることと、書き入れる処理の一覧で関数 `n` について分かることとが、同じであること。 -/
def ZoneUse.listedB (n : String) (u : ZoneUse) : Bool :=
  zonedNow.contains n == (match u with | .now _ => true | _ => false) &&
    zoneFree n 0 == decide (u = .never) && zoneFree n 3 == (match u with | .never | .origin 3 => true | _ => false) &&
    decide (zoneForms.lookup n = u.place) && (n == "GoogleSQL:timestamp") == (match u with | .text _ => true | _ => false) &&
    match u with | .origin k => k == 3 | _ => true

/-- 意味: 名前 `s` に割り当てる番号。違う名前が同じ番号になりうる。 -/
def nameSlot (s : String) : Nat := s.toByteArray.data.toList.foldl (fun a b => (a * 31 + b.toNat) % 1000003) 7

/-- 意味: 名前の並びにある名前の番号の桁を 1 にした数。 -/
def nameMask : List String → Nat
  | [] => 0
  | s :: l => Nat.lor (Nat.shiftLeft 1 (nameSlot s)) (nameMask l)

theorem nameMask_mem {s : String} : ∀ {l : List String}, s ∈ l → (nameMask l).testBit (nameSlot s) = true
  | a :: l, h => by
    show (Nat.shiftLeft 1 (nameSlot a) ||| nameMask l).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl (by show (1 <<< nameSlot s).testBit (nameSlot s) = true; simp)
    · exact .inr (nameMask_mem h)

/-- Comparing every name of one list with every name of the other is too much for the kernel; one number for each list is not. -/
theorem names_apart {l m : List String} (h : Nat.land (nameMask l) (nameMask m) = 0) {s : String} (hl : s ∈ l) (hm : s ∈ m) : False := by
  have h1 : (nameMask l &&& nameMask m).testBit (nameSlot s) = true := by rw [Nat.testBit_and, nameMask_mem hl, nameMask_mem hm]; rfl
  rw [show nameMask l &&& nameMask m = 0 from h] at h1
  simp at h1

/-- 意味: 書き入れる処理の一覧のどれかにある名前。 -/
def listedNames : List String := zonedNow ++ (zoneForms.map (·.1) ++ zoneGrounds.flatMap (·.rule.2))

theorem plain_apart : Nat.land (nameMask ((zoneTable.filter (·.use = .plain)).flatMap (·.names))) (nameMask listedNames) = 0 := by decide +kernel

theorem used_listed : ((zoneTable.filter (·.use ≠ .plain)).all fun e => e.names.all fun n => e.use.listedB n) = true := by decide +kernel

theorem zoneFree_unlisted {n : String} (h : n ∉ zoneGrounds.flatMap (·.rule.2)) (k : Nat) : zoneFree n k = false := by
  unfold zoneFree
  rw [List.any_eq_false]
  intro g hg hn
  rw [Bool.and_eq_true, List.contains_iff_mem] at hn
  exact h (List.mem_flatMap.2 ⟨g, hg, hn.2⟩)

theorem zoneUse_listed {n : String} {u : ZoneUse} (h : zoneUse? n = some u) : u.listedB n = true := by
  unfold zoneUse? at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_find?_eq_some he
  have hn : n ∈ e.names := by simpa using List.find?_some he
  by_cases hp : e.use = .plain
  · have h1 : n ∉ listedNames := fun h2 => names_apart plain_apart (List.mem_flatMap.2 ⟨e, List.mem_filter.2 ⟨hm, by simpa using hp⟩, hn⟩) h2
    simp only [listedNames, List.mem_append, not_or] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    have h4 : zoneForms.lookup n = none := by
      cases hl : zoneForms.lookup n with
      | none => rfl
      | some k => exact absurd (lookup_named (by rw [hl]; rfl)) h2
    have h5 : n ≠ "GoogleSQL:timestamp" := by rintro rfl; exact h2 (by simp [zoneForms])
    simp [ZoneUse.listedB, hp, zoneFree_unlisted h3, h4, h5, h1, ZoneUse.place]
  · exact List.all_eq_true.1 (List.all_eq_true.1 used_listed e (List.mem_filter.2 ⟨hm, by simpa using hp⟩)) n hn

/-- The reasons of the rewriting look at the number of arguments only to ask whether there are three. -/
theorem zoneFree_three (n : String) (k : Nat) : zoneFree n k = if 3 ≤ k then zoneFree n 3 else zoneFree n 0 := by
  have h : ∀ g ∈ zoneGrounds, g.rule.1.holds k = if 3 ≤ k then g.rule.1.holds 3 else g.rule.1.holds 0 := by
    unfold zoneGrounds
    simp only [List.map_cons, List.map_nil, List.forall_mem_cons, ZoneGround.holds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> split <;> simp_all
  unfold zoneFree
  split <;> rename_i hk <;> (rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]; constructor <;> rintro ⟨g, hg, h1⟩ <;> refine ⟨g, hg, ?_⟩ <;>
    (have := h g hg; simp only [hk, ite_true, ite_false] at this) <;> simp_all)

/-- 意味: 解析器の答えの中の、関数の呼び出し `c` の形。 -/
def callShape (c : Msg) : CallShape :=
  ⟨(oneMsg c "signature").any hasTimestamp, (argumentTypes c).length, (argumentTypes c).getLast?.any fun t => enumsIn t == ["TYPE_STRING"],
    (argumentTypes c).length == 1 && (argumentTypes c).all fun t => enumsIn t == ["TYPE_TIMESTAMP"]⟩

/-- **The rewriting and the documentation.** The zone is written into a call just where the table, made from the pages alone, says that the call depends on the default.

題名: 形式モデルに意味のある組み込みの関数のどの呼び出しでも、既定のタイムゾーンによると書き入れる処理が判断するのは、公式文書から作った表がそう述べるときであり、そのときに限る

変数:
* `c` — 解析器の答えの中の呼び出し
* `n` — 関数の名前
* `k` — シグネチャの番号
* `u` — 表の述べる使い方 -/
theorem callDepends_documented {c : Msg} {n : String} {k : Int} {u : ZoneUse} (hc : calledName c = some (n, k)) (hu : zoneUse? n = some u) :
    callDepends c = u.depends (callShape c) := by
  have h := zoneUse_listed hu
  simp only [ZoneUse.listedB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have h7 : namesZone n (argumentTypes c) = u.place.any (callShape c).zoned := by
    unfold namesZone
    rw [h4]
    cases u.place <;> cases hl : (argumentTypes c).getLast? <;> simp [CallShape.zoned, callShape, hl]
  simp only [callDepends, hc, zoneFree_three n (argumentTypes c).length, h1, h2, h3, h7, keepsStamp, h5]
  clear h1 h2 h3 h4 h5 h7 hu hc
  simp only [callShape]
  generalize (oneMsg c "signature").any hasTimestamp = b
  generalize (argumentTypes c).length = l
  generalize ((argumentTypes c).getLast?.any fun t => enumsIn t == ["TYPE_STRING"]) = q
  generalize ((argumentTypes c).all fun t => enumsIn t == ["TYPE_TIMESTAMP"]) = r
  cases u <;> simp_all [ZoneUse.depends, ZoneUse.place]

-- Every built-in function that has a meaning in the model stands in the table. A name left out is refused behind a `SET`, so no proof rests on this. `castFormatName` is the reader's name of a cast,
-- of which `Fn.onZone` speaks by itself.
#guard (lazyNames ++ ops.map (·.1.1) ++ typedAll ++ freshNames.map (·.1) ++ aggNames.map (·.1) ++ posNames.map (·.1) ++ [maxByName, minByName]).all fun n =>
  hasMeaning n && (!"GoogleSQL:".toList.isPrefixOf n.toList || n == castFormatName || (zoneUse? n).isSome)
#guard (zoneTable.flatMap (·.names)).all hasMeaning

end Flowtract.GoogleSql.Tree

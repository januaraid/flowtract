import Flowtract.GoogleSql.Core.Grounds

/-!
# Flowtract.GoogleSql.Core.Grounds.Values — why texts, casts, aggregates and stored values are taken to have these values

`Core.Grounds` says why a function is taken not to fail; here stands on what its **result** rests, for functions of texts, casts, aggregate and window functions and the limits of columns. The lists go through all
constructors, so a new one has to be given its grounds here. What rests on observations only is in `observedValues`; no rule without any ground is left. An observation is finite and no proof; nothing here is used by a
decision.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 文字列とバイト列の関数ごとの、結果の根拠。 -/
def TextFn.valueGrounds : TextFn → List Ground
  | .startsWith => [.states "string_functions#starts_with"]
  | .endsWith => [.states "string_functions#ends_with"]
  | .byteLength => [.states "string_functions#byte_length"]
  | .charLength => [.states "string_functions#char_length"]
  | .substr => [.states "string_functions#substr"]
  | .left => [.states "string_functions#left"]
  | .right => [.states "string_functions#right"]
  | .lpad => [.states "string_functions#lpad"]
  | .rpad => [.states "string_functions#rpad"]
  | .trim => [.states "string_functions#trim"]
  | .ltrim => [.states "string_functions#ltrim"]
  | .rtrim => [.states "string_functions#rtrim"]
  | .replace => [.states "string_functions#replace", .seen "results larger than the limit in the published source"]
  | .split => [.states "string_functions#split"]
  | .strpos => [.states "string_functions#strpos"]
  | .reverse => [.states "string_functions#reverse"]
  | .repeated => [.states "string_functions#repeat"]
  | .translate => [.states "string_functions#translate"]
  | .editDistance => [.states "string_functions#edit_distance"]
  | .toHex => [.states "string_functions#to_hex"]
  | .fromHex => [.states "string_functions#from_hex"]
  | .toBase64 => [.states "string_functions#to_base64"]
  | .toBase32 => [.states "string_functions#to_base32"]
  | .unicode => [.states "string_functions#unicode"]
  | .toCodePoints => [.states "string_functions#to_code_points"]
  | .codePointsToBytes => [.states "string_functions#code_points_to_bytes"]

/-- 意味: 型の変換ごとの、結果の根拠。先の型のページの項目である。 -/
def CastFn.valueGrounds : CastFn → List Ground
  | .boolToInt | .numericToInt | .bignumericToInt | .floatToInt => [.states "conversion_functions#cast_as_integer (halfway cases go away from zero)"]
  | .intToNumeric | .bignumericToNumeric | .floatToNumeric => [.states "conversion_functions#cast_numeric (rounds half away from zero)"]
  | .intToBignumeric | .numericToBignumeric | .floatToBignumeric => [.states "conversion_functions#cast_bignumeric (rounds half away from zero)"]
  | .numericToFloat | .bignumericToFloat => [.states "conversion_functions#cast_as_floating_point"]
  | .intToBool | .stringToBool => [.states "conversion_functions#cast_as_bool"]
  | .stringToBytes => [.states "conversion_functions#cast_as_bytes"]
  | .stringToDate | .datetimeToDate | .timestampToDate => [.states "conversion_functions#cast_as_date"]
  | .dateToDatetime | .timestampToDatetime => [.states "conversion_functions#cast_as_datetime"]
  | .datetimeToTime | .timestampToTime => [.states "conversion_functions#cast_as_time"]
  | .dateToTimestamp | .datetimeToTimestamp => [.states "conversion_functions#cast_as_timestamp"]
  | .boolToString | .intToString | .numericToString | .bignumericToString | .bytesToString | .dateToString | .datetimeToString | .timeToString | .timestampToString | .intervalToString
  | .dateRangeToString | .datetimeRangeToString | .timestampRangeToString => [.states "conversion_functions#cast_as_string", .source "public/cast.cc"]

/-- 意味: 結果がすべての値では定まらない型の変換の、述べている事実の根拠。 -/
def CastFact.valueGrounds : CastFact → List Ground
  | .stringToInt => [.states "conversion_functions#cast_as_integer", .source "public/numeric_parser.cc"]
  | .stringToNumeric | .parseNumeric => [.states "conversion_functions#parse_numeric", .source "public/numeric_value.cc"]
  | .stringToBignumeric | .parseBignumeric => [.states "conversion_functions#parse_bignumeric", .source "public/numeric_value.cc"]
  | .stringToFloat => [.states "conversion_functions#cast_as_floating_point"]
  | .stringToTime => [.states "conversion_functions#cast_as_time"]
  | .stringToDatetime => [.states "conversion_functions#cast_as_datetime"]
  | .stringToTimestamp => [.states "conversion_functions#cast_as_timestamp", .states "data-types#canonical_format_for_timestamp_literals"]
  | .stringToInterval => [.states "conversion_functions#cast_as_interval"]
  | .stringToDateRange | .stringToDatetimeRange | .stringToTimestampRange => [.states "conversion_functions#cast_as_range"]
  | .floatToString => [.states "conversion_functions#cast_as_string", .conservative "the digits are not written there, so that only facts are stated"]

/-- 意味: 長さと桁数の制限の根拠。 -/
def TypeLimit.grounds : TypeLimit → List Ground
  | .chars => [.states "data-types#parameterized_string_type"]
  | .octets => [.states "data-types#parameterized_bytes_type"]
  | .digits _ => [.states "data-types#parameterized_decimal_type (1.125 becomes 1.13)", .states "data-definition-language#column_option_list (rounding_mode)"]

/-- 意味: 事前の要約（スケッチ）を使う集約の結果の根拠。 -/
def Sketch.valueGrounds : Sketch → List Ground
  | .hllInit | .hllMerge | .hllMergePartial => [.states "hll_functions", .conservative "the bytes of a sketch are not documented"]
  | .kllInitInt | .kllInitFloat | .kllMergePartial | .kllMergeInt | .kllMergeFloat | .kllPointInt | .kllPointFloat => [.states "kll_functions", .conservative "the bytes of a sketch are not documented"]

/-- 意味: 集約関数の一覧の、関数ごとの結果の根拠。 -/
def AggLib.valueGrounds : AggLib → List Ground
  | .countIf => [.states "aggregate_functions#countif"]
  | .exactSum _ => [.states "aggregate_functions#sum"]
  | .exactAvg _ => [.states "aggregate_functions#avg", .source "public/numeric_value.cc (DivAndRoundAwayFromZero)", .seen "three averages (`avgValue`)"]
  | .bits o => match o with
    | .and => [.states "aggregate_functions#bit_and"]
    | .or => [.states "aggregate_functions#bit_or"]
    | .xor => [.states "aggregate_functions#bit_xor"]
  | .extreme true _ => [.states "aggregate_functions#max", .seen "q10: NaN wins"]
  | .extreme false _ => [.states "aggregate_functions#min", .seen "q10: NaN wins"]
  | .concat => [.states "aggregate_functions#array_concat_agg"]
  | .join _ => [.states "aggregate_functions#string_agg", .seen "g04 (LIMIT does not count NULL)"]
  | .openSum | .openAvg => [.states "data-types#floating_point_semantics (the order of adding is not fixed)", .conservative "every sum that some order gives is permitted"]
  | .openAvgInterval => [.states "aggregate_functions#avg", .conservative "the rest below a microsecond is not documented"]
  | .stat _ | .pairStat _ => [.states "statistical_aggregate_functions", .conservative "only facts are stated, no value"]
  | .approxCount | .approxQuantiles _ | .approxTopCount _ | .approxTopSum _ _ => [.states "approximate_aggregate_functions", .conservative "only facts are stated, no value"]
  | .sketch s => s.valueGrounds

/-- 意味: 集約関数の呼び出しの結果の根拠。外部の集約関数の結果は、契約の述べるものである。 -/
def AggFn.valueGrounds : AggFn → List Ground
  | .countStar | .count | .countDistinct => [.states "aggregate_functions#count"]
  | .sum => [.states "aggregate_functions#sum", .seen "h08: whether a sum on the way overflows differs from run to run"]
  | .min => [.states "aggregate_functions#min"]
  | .max => [.states "aggregate_functions#max"]
  | .anyValue => [.states "aggregate_functions#any_value"]
  | .arrayAgg | .arrayAggBy _ _ => [.states "aggregate_functions#array_agg", .seen "g05 (LIMIT counts NULL)"]
  | .stringAgg _ _ _ => [.states "aggregate_functions#string_agg", .seen "g04 (LIMIT does not count NULL)"]
  | .ext _ _ => [.conservative "whatever the declared contract permits"]
  | .of _ a => .states "aggregate-function-calls" :: a.valueGrounds
  | .lib f => f.valueGrounds

/-- 意味: 位置で決まる窓関数の結果の根拠。 -/
def PosFn.valueGrounds : PosFn → List Ground
  | .rowNumber => [.states "numbering_functions#row_number"]
  | .rank => [.states "numbering_functions#rank"]
  | .denseRank => [.states "numbering_functions#dense_rank"]
  | .percentRank => [.states "numbering_functions#percent_rank"]
  | .cumeDist => [.states "numbering_functions#cume_dist"]
  | .ntile => [.states "numbering_functions#ntile"]
  | .shift true => [.states "navigation_functions#lag"]
  | .shift false => [.states "navigation_functions#lead"]
  | .first _ => [.states "navigation_functions#first_value"]
  | .last _ => [.states "navigation_functions#last_value"]
  | .nth _ => [.states "navigation_functions#nth_value"]
  | .percentileCont _ _ => [.states "navigation_functions#percentile_cont"]
  | .percentileDisc _ => [.states "navigation_functions#percentile_disc"]
  | .fresh f => f.allowed.grounds

/-- 題名: 文字列の関数、型の変換、長さと桁数の制限、集約関数、位置で決まる窓関数には、結果の根拠が 1 つは書いてある -/
theorem values_grounded : (∀ f : TextFn, f.valueGrounds ≠ []) ∧ (∀ f : CastFn, f.valueGrounds ≠ []) ∧ (∀ f : CastFact, f.valueGrounds ≠ []) ∧ (∀ l : TypeLimit, l.grounds ≠ []) ∧
    (∀ a : AggFn, a.valueGrounds ≠ []) ∧ ∀ f : PosFn, f.valueGrounds ≠ [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; cases f <;> exact List.cons_ne_nil _ _
  · intro f; cases f <;> exact List.cons_ne_nil _ _
  · intro f; cases f <;> exact List.cons_ne_nil _ _
  · intro f; cases f <;> exact List.cons_ne_nil _ _
  · intro a
    cases a with
    | lib f =>
      cases f with
      | bits o => cases o <;> exact List.cons_ne_nil _ _
      | extreme m => cases m <;> exact List.cons_ne_nil _ _
      | sketch s => cases s <;> exact List.cons_ne_nil _ _
      | _ => exact List.cons_ne_nil _ _
    | _ => exact List.cons_ne_nil _ _
  · intro f
    cases f with
    | shift b => cases b <;> exact List.cons_ne_nil _ _
    | fresh f => exact f.allowed.held
    | _ => exact List.cons_ne_nil _ _

/-- 意味: 値についての規則のうち、関数ごとではないものと、その根拠。 -/
def observedValues : List (Grounded String) :=
  [{ rule := "a stored array is not NULL, and an array with a NULL element is not stored (`Row.write`)", grounds := [.states "data-types#array_nulls", .seen "q08, q08s, q08t, q09, q09s"] },
   { rule := "a stored FLOAT64 -0.0 is 0.0 (`plusZero`)", grounds := [.states "data-types#floating_point_types (it cannot be stored)", .seen "CREATE TABLE AS SELECT, INSERT, UPDATE, MERGE, also inside arrays and STRUCT values"] },
   { rule := "equal values form one group: 0 and -0, NaN and NaN, arrays and STRUCT values by their parts (`SqlType.canGroup`)",
     grounds := [.states "data-types#groupable_data_types", .states "data-types#grouping_with_floating_point_types", .seen "q10z"] },
   { rule := "the value shown for a group is one of its values (`Tree.keyedAggregate`)", grounds := [.seen "a finite number of groups"] },
   { rule := "the range variable of the optional side of an outer join is a STRUCT of NULLs in a row without a partner (`Tree.Expr.Ev.makeStruct`)", grounds := [.seen "once"] },
   { rule := "IN over no rows is FALSE and NOT IN TRUE, also for a NULL or a failing operand", grounds := [.states "operators#in_operators", .seen "i03, i04"] },
   { rule := "SAFE_CAST hides an error of the conversion, not one of its operand", grounds := [.states "conversion_functions#safe_casting", .states "functions-reference#safe_prefix"] },
   { rule := "a declared primary or foreign key is not enforced, and a query over rows that violate it may give a wrong result (`Tree.Keys` and the premises on keys)",
     grounds := [.states "primary-foreign-keys", .seen "bigquery-d18"] },
   { rule := "JSON_SET, JSON_ARRAY_APPEND and JSON_ARRAY_INSERT have one result for one argument that holds -0.0", grounds := [.seen "bigquery-d20, Z1 to Z3, once each: -0.0 at both readings; before for TO_JSON, JSON_ARRAY, JSON_OBJECT"] },
   { rule := "a value computed once for a row is the same at every reading (`Tree.evaluatedOnce`; stated as a premise, `Tree.onceNote`)",
     grounds := [.seen "RAND and GENERATE_UUID; bigquery-d20, O1, once, for KEYS.NEW_KEYSET; the other functions of `Tree.drawnNames` were not tried"] },
   { rule := "a volatile call that the SELECT list repeats from GROUP BY is computed anew, one that names the key of the group is the key, as the analyzer resolves them",
     grounds := [.seen "bigquery-d20, O2, once each: 1000 groups and 633 values; with GROUP BY f and GROUP BY 1, 1000 and 1000"] }]

end Flowtract.GoogleSql.Core

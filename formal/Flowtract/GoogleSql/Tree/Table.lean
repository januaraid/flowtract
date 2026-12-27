import Flowtract.GoogleSql.Tree.Syntax
import Flowtract.GoogleSql.Core.Rel
import Flowtract.GoogleSql.Tree.Names.Text
import Flowtract.GoogleSql.Tree.Names.Time
import Flowtract.GoogleSql.Tree.Names.Number
import Flowtract.GoogleSql.Tree.Names.Arr
import Flowtract.GoogleSql.Tree.Names.Cast
import Flowtract.GoogleSql.Tree.Names.Json
import Flowtract.GoogleSql.Tree.Names.Other
import Flowtract.GoogleSql.Tree.Names.Geo

/-!
# Flowtract.GoogleSql.Tree.Table — which function of GoogleSQL is meant by which name

The analyzer names every function. This file says, for the names Flowtract has a meaning for, what
the function computes from the values of its arguments (`Op.value`), stated as the documentation
states it. The names are the only place where a function of the analyzer is recognised: the reader
(`Decls.callReasons`), the meaning of the tree and the conversion all use `opOf` and `aggOf`.

The functions whose arguments are not all evaluated (AND, OR, IF, COALESCE, IFNULL, CASE) are not
here: they have rules of their own (`Flowtract.GoogleSql.Tree.Sem`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Datum Err SqlType AggFn PosFn)

/-- 意味: 解析器での関数名と、引数のうち日付や時刻の部分（DAY など）の番号の組から、関数を決める表。 -/
def ops : List ((String × List Int) × Op) :=
  [(("GoogleSQL:$equal", []), .fn .eq),
   (("GoogleSQL:$less", []), .fn .lt),
   (("GoogleSQL:$less_or_equal", []), .fn .le),
   (("GoogleSQL:$greater", []), .greater true),
   (("GoogleSQL:$greater_or_equal", []), .greater false),
   (("GoogleSQL:$not_equal", []), .notEqual),
   (("GoogleSQL:$between", []), .between),
   (("GoogleSQL:$in", []), .inList),
   (("GoogleSQL:$not", []), .fn .not),
   (("GoogleSQL:$is_null", []), .fn .isNull),
   (("GoogleSQL:$is_true", []), .fn (.is true)),
   (("GoogleSQL:$is_false", []), .fn (.is false)),
   (("GoogleSQL:nullif", []), .nullIf),
   (("GoogleSQL:concat", []), .concat),
   (("GoogleSQL:$concat_op", []), .concat),
   (("GoogleSQL:length", []), .fn .length),
   (("GoogleSQL:array_length", []), .fn .arrayLength),
   (("GoogleSQL:$array_at_offset", []), .fn .offset),
   (("GoogleSQL:$safe_array_at_offset", []), .safe .offset)] ++ textOps ++ timeOps ++ numberOps ++ arrOps ++ castOps ++
     jsonOps ++ otherOps ++ geoOps ++ cryptOps ++ sketchOps

/-- 意味: 解析器での関数名と、引数のうち日付や時刻の部分の番号から、関数を決める。定めていないものは「なし」。 -/
def opOf (name : String) (parts : List Int) : Option Op := ops.lookup (name, parts)

/-- 意味: 名前 `name` の関数が取る、日付や時刻の部分の番号の並びのすべて。 -/
def partsOf (name : String) : List (List Int) := ((ops.map (·.1)).filter (·.1 == name)).map (·.2)

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} : ∀ {l : List (α × β)}, (l.lookup a).isSome = true ↔ a ∈ l.map (·.1)
  | [] => by simp
  | x :: l => by
    rw [List.lookup_cons]
    by_cases h : a = x.1
    · simp [h]
    · rw [beq_eq_false_iff_ne.2 h]
      simpa only [List.map_cons, List.mem_cons, h, false_or] using lookup_mem (l := l)

theorem mem_partsOf {name : String} {parts : List Int} : parts ∈ partsOf name ↔ (opOf name parts).isSome = true := by
  rw [opOf, lookup_mem]
  simp [partsOf]

/-- 意味: 解析器での型 `a` から `t` への変換を計算する関数。`safe` は `SAFE_CAST` であること。定めていないものは「なし」。 -/
def castOf (a t : Ty) (safe : Bool) : Option Core.Fn := do castFn (← a.sql?) (← t.sql?) safe

/-- 意味: 関数 `f` で行う変換。`SAFE_CAST`（`safe`）では、変換のエラーが NULL になる。 -/
def castOp (safe : Bool) (f : Core.Fn) : Op := if safe then .safe f else .fn f

/-- `SAFE.` in front of a function: only for a function whose own errors are those of the table. `NULLIF` and `CONCAT` have no error of their own that
the analyzer lets through (`plain_error`), so `SAFE.` changes nothing for them. Operators cannot be written with `SAFE.` -/
def Op.withSafe : Bool → Op → Option Op
  | false, o => some o
  | true, .fn f => some (.safe f)
  | true, .safe f => some (.safe f)
  | true, .byForm _ l => some (.byForm true l)
  | true, .nullIf => some .nullIf
  | true, .concat => some .concat
  | true, _ => none

/-- 意味: 名前 `name`、日付や時刻の部分の番号 `parts`、`SAFE.` の有無、結果の型 `t`、引数の数 `n` で決まる、行ごとの関数の意味。 -/
def calledOp (name : String) (parts : List Int) (safe : Bool) (t : Option SqlType) (n : Nat) : Option Op :=
  ((opOf name parts).bind (·.withSafe safe)).bind (·.at t n)

/-- 意味: 意味が、引数の型によって変わる関数。`FORMAT`（NULL の引数で失敗するかどうかが型による）、STRUCT を含む値（欄の名前が要る）や RANGE を渡した
JSON の関数、種類の違う値を並べた `JSON_ARRAY` と `JSON_OBJECT`、`TYPEOF`、`CONTAINS_SUBSTR`、`REGEXP_EXTRACT_GROUPS`、一部の引数での結果が文書だけでは決まらない `ARRAY_SLICE` と `RANGE_BUCKET`、INT64 のほかの型の場所に書かれた `ERROR`。および、解析器では関数の呼び出しでない式で、読み取りが、次の名前の呼び出しとして書くもの。
* `$cast_format` — 書式を指定した `CAST`。引数は、値、書式、あればタイムゾーン。
* `$type_length`、`$type_digits` — `STRING(L)`、`NUMERIC(P, S)` などの引数付きの型への `CAST` の、制限の部分。引数は、変換した値と、その数。
* `$column_limits` — テーブルの列に書く値への、配列や STRUCT の中に書かれた制限。引数は、値。制限は、署名の 2 番目の引数の型の形にある（`shapeType`）。
* `$json_field` — JSON の欄の参照 `j.name`。引数は、JSON と、欄の名前。
ほかの表（`ops`）で意味が決まる呼び出しでは「なし」。 -/
def typedOf (f : Fn) : Option Core.Fn := do
  let t ← f.sig.ret.type.bind (·.sql?)
  let ts ← (expand f.sig.args []).mapM (·.bind (·.sql?))
  let typed (k : Core.TypedKind) : Option Core.Fn := if Core.TypedFact.wellFormed k ts then some (.builtin (.typed ⟨k, ts⟩)) else none
  let beyond (g : Core.BuiltinFn) (k : Core.TypedKind) : Option Core.Fn := if (g.sig ts).isSome then none else typed k
  let open2 (g : Core.TwofoldFact) : Option Core.Fn := if (g.entry.sig ts).isSome then some (.builtin (.twofold g)) else none
  match f.name with
  | "GoogleSQL:$cast_format" => typed (.castTo t)
  | "GoogleSQL:$type_length" => match t with
    | .string => some (.lib (.nested (.limit .chars)))
    | .bytes => some (.lib (.nested (.limit .octets)))
    | _ => none
  | "GoogleSQL:$type_digits" => match t with
    | .numeric => some (.lib (.nested (.limit (.digits false))))
    | .bignumeric => some (.lib (.nested (.limit (.digits true))))
    | _ => none
  | "GoogleSQL:$json_field" => some (.builtin (.json .subscript))
  | "GoogleSQL:$column_limits" => match ts with
    | [_, s] => (shapeOf? shapeDepth s).map fun c => .lib (.nested (.convert c))
    | _ => none
  | "GoogleSQL:typeof" => typed .typeName
  | "GoogleSQL:error" => if t = .int64 then none else typed (.raiseAs t)
  | "GoogleSQL:date" => typed .date
  | "GoogleSQL:to_json" => beyond (.json .toJson) .toJson
  | "GoogleSQL:to_json_string" => beyond (.json .toJsonString) .toJsonString
  | "GoogleSQL:json_array" => beyond (.json .array) .jsonArray
  | "GoogleSQL:json_object" => beyond (.json .object) .jsonObject
  | "GoogleSQL:json_set" => beyond (.json .set) .jsonSet
  | "GoogleSQL:json_array_append" => beyond (.json .arrayAppend) .jsonArrayAppend
  | "GoogleSQL:json_array_insert" => beyond (.json .arrayInsert) .jsonArrayInsert
  | "GoogleSQL:format" => typed .format
  | "GoogleSQL:contains_substr" => typed .contains
  | "GoogleSQL:regexp_extract_groups" => typed (.groups t)
  | "GoogleSQL:array_slice" => match ts with
    | .array u :: _ => open2 (.slice u)
    | _ => none
  | "GoogleSQL:range_bucket" => match ts with
    | u :: _ => open2 (.rangeBucket u)
    | _ => none
  | _ => none

/-- 意味: `ops` に無く、`typedOf` だけで意味が決まる関数の、解析器での名前。 -/
def typedNames : List String := ["GoogleSQL:typeof", "GoogleSQL:contains_substr", "GoogleSQL:regexp_extract_groups"]

/-- 意味: `typedOf` が意味を定める呼び出しの、解析器での名前のすべて。 -/
def typedAll : List String :=
  typedNames ++ [castFormatName, typeLengthName, typeDigitsName, jsonFieldName, columnLimitsName, "GoogleSQL:date", "GoogleSQL:to_json", "GoogleSQL:to_json_string", "GoogleSQL:json_array",
    "GoogleSQL:json_object", "GoogleSQL:json_set", "GoogleSQL:json_array_append", "GoogleSQL:json_array_insert", "GoogleSQL:format",
    "GoogleSQL:array_slice", "GoogleSQL:range_bucket", "GoogleSQL:error"]

theorem typedOf_name {f : Fn} {g : Core.Fn} (h : typedOf f = some g) : f.name ∈ typedAll := by
  simp only [typedOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h <;> first | (rename_i e; rw [e]; decide) | (split at h <;> first | (rename_i e _ _ _; rw [e]; decide) | cases h) | cases h

/-- 意味: 関数 `f` の、日付や時刻の部分の番号 `parts`、結果の型 `t`、引数の数 `n` での意味。引数の型によって意味の変わる関数では、その関数。 -/
def calledFor (f : Fn) (parts : List Int) (t : Option SqlType) (n : Nat) : Option Op :=
  match typedOf f with
  | some g => some (castOp f.safe g)
  | none => calledOp f.name parts f.safe t n

/-- 意味: `a = b` の値。比べる型でない組はエラー。 -/
def eqValue (a b : Value) : Except Err Value := Core.equal [a, b]

/-- TRUE if one is TRUE, else NULL if one is NULL, else FALSE. -/
def anyTrue (vs : List Value) : Value :=
  if some (.bool true) ∈ vs then some (.bool true) else if none ∈ vs then none else some (.bool false)
/-- FALSE if one is FALSE, else NULL if one is NULL, else TRUE. -/
def allTrue (vs : List Value) : Value :=
  if some (.bool false) ∈ vs then some (.bool false) else if none ∈ vs then none else some (.bool true)

/-- All results, or the first error. -/
def allOk : List (Except Err Value) → Except Err (List Value)
  | [] => .ok []
  | r :: rs => do .ok ((← r) :: (← allOk rs))

/-- 意味: `SAFE.` を付けた関数の値。関数のエラーを NULL にする。 -/
def made : Except Err Value → Except Err Value
  -- a length beyond INT64 is a matter of the environment, not an error of the function
  | .error (.size k) => .error (.size k)
  | .error _ => .ok none
  | .ok v => .ok v

/-- 意味: 関数の値。引数の値の並びから、値かエラーが 1 つ決まる。

* `x BETWEEN a AND b` は `a <= x AND x <= b`、`x IN (a, b)` は `x = a OR x = b` と同じ。
* `NULLIF(a, b)` は、`a = b` が TRUE のとき NULL、そうでなければ `a`。
* `CONCAT` は、引数の 1 つでも NULL なら NULL。 -/
def Op.value (env : Core.Env) : Op → List Value → Except Err Value
  | .fn f, vs => f.app env vs
  | .atNow false f, vs => f.app env (some (.timestamp env.now) :: vs)
  | .atNow true f, vs => made (f.app env (some (.timestamp env.now) :: vs))
  | .safe f, vs => made (f.app env vs)
  | .greater true, [a, b] => Core.cmp Core.ltD [b, a]
  | .greater false, [a, b] => Core.cmp Core.leD [b, a]
  | .notEqual, [a, b] => do Core.Fn.app env .not [← eqValue a b]
  | .between, [x, a, b] => do
    let vs ← allOk [Core.cmp Core.leD [a, x], Core.cmp Core.leD [x, b]]
    .ok (allTrue vs)
  | .inList, x :: vs => do .ok (anyTrue (← allOk (vs.map (eqValue x))))
  | .nullIf, [a, b] => do if (← eqValue a b) = some (.bool true) then .ok none else .ok a
  | .concat, v :: vs => vs.foldlM (fun a b => Core.Fn.app env .concat [a, b]) v
  | .dateSub, [d, n] => match d, n with
    | some (.date d), some (.int n) => Core.date? (d - n)
    | none, _ | _, none => .ok none
    | _, _ => .error .typeMismatch
  | _, _ => .error .typeMismatch

/-- SUM: exact but for FLOAT64. -/
def sumOf : SqlType → Option AggFn
  | .int64 => some .sum
  | .float64 => some (.lib .openSum)
  | .numeric => some (.lib (.exactSum .numeric))
  | .bignumeric => some (.lib (.exactSum .bignumeric))
  | .interval => some (.lib (.exactSum .interval))
  | _ => none

def avgOf : SqlType → Option AggFn
  | .float64 => some (.lib .openAvg)
  | .numeric => some (.lib (.exactAvg .numeric))
  | .bignumeric => some (.lib (.exactAvg .bignumeric))
  | .interval => some (.lib (.exactAvg .interval))
  | _ => none

def extremeOf (max : Bool) (t : SqlType) : Option AggFn :=
  if t = .float64 ∨ t = .interval then some (.lib (.extreme max t)) else some (if max then .max else .min)

def textJoinOf : SqlType → Option AggFn
  | .string => some (.lib (.join false))
  | .bytes => some (.lib (.join true))
  | _ => none

/-- 意味: 集約関数の、解析器での名前と、結果の型から決まる中核の関数。LOGICAL_OR と LOGICAL_AND は、FALSE < TRUE の順での最大値と
最小値である。 -/
def aggNames : List (String × (SqlType → Option AggFn)) :=
  [("GoogleSQL:$count_star", fun _ => some .countStar), ("GoogleSQL:count", fun _ => some .count),
   ("GoogleSQL:countif", fun _ => some (.lib .countIf)), ("GoogleSQL:sum", sumOf), ("GoogleSQL:avg", avgOf),
   ("GoogleSQL:min", extremeOf false), ("GoogleSQL:max", extremeOf true),
   ("GoogleSQL:logical_or", fun _ => some .max), ("GoogleSQL:logical_and", fun _ => some .min),
   ("GoogleSQL:any_value", fun _ => some .anyValue), ("GoogleSQL:array_agg", fun _ => some .arrayAgg),
   ("GoogleSQL:array_concat_agg", fun _ => some (.lib .concat)), ("GoogleSQL:string_agg", textJoinOf),
   ("GoogleSQL:bit_and", fun _ => some (.lib (.bits .and))), ("GoogleSQL:bit_or", fun _ => some (.lib (.bits .or))),
   ("GoogleSQL:bit_xor", fun _ => some (.lib (.bits .xor))),
   ("GoogleSQL:stddev_pop", fun _ => some (.lib (.stat .stddevPop))), ("GoogleSQL:stddev_samp", fun _ => some (.lib (.stat .stddevSamp))),
   ("GoogleSQL:var_pop", fun _ => some (.lib (.stat .varPop))), ("GoogleSQL:var_samp", fun _ => some (.lib (.stat .varSamp))),
   ("GoogleSQL:corr", fun _ => some (.lib (.pairStat .corr))), ("GoogleSQL:covar_pop", fun _ => some (.lib (.pairStat .covarPop))),
   ("GoogleSQL:covar_samp", fun _ => some (.lib (.pairStat .covarSamp))),
   ("GoogleSQL:approx_count_distinct", fun _ => some (.lib .approxCount)),
   ("GoogleSQL:approx_quantiles", fun | .array t => some (.lib (.approxQuantiles t)) | _ => none),
   ("GoogleSQL:approx_top_count", fun | .array (.struct [(_, t), _]) => some (.lib (.approxTopCount t)) | _ => none),
   ("GoogleSQL:approx_top_sum", fun | .array (.struct [(_, t), (_, w)]) => some (.lib (.approxTopSum t w)) | _ => none),
   ("GoogleSQL:hll_count.init", fun _ => some (.lib (.sketch .hllInit))), ("GoogleSQL:hll_count.merge", fun _ => some (.lib (.sketch .hllMerge))),
   ("GoogleSQL:hll_count.merge_partial", fun _ => some (.lib (.sketch .hllMergePartial))),
   ("GoogleSQL:kll_quantiles.init_int64", fun _ => some (.lib (.sketch .kllInitInt))),
   ("GoogleSQL:kll_quantiles.init_float64", fun _ => some (.lib (.sketch .kllInitFloat))),
   ("GoogleSQL:kll_quantiles.merge_partial", fun _ => some (.lib (.sketch .kllMergePartial))),
   ("GoogleSQL:kll_quantiles.merge_int64", fun _ => some (.lib (.sketch .kllMergeInt))),
   ("GoogleSQL:kll_quantiles.merge_float64", fun _ => some (.lib (.sketch .kllMergeFloat))),
   ("GoogleSQL:kll_quantiles.merge_point_int64", fun _ => some (.lib (.sketch .kllPointInt))),
   ("GoogleSQL:kll_quantiles.merge_point_float64", fun _ => some (.lib (.sketch .kllPointFloat)))]

/-- 意味: 名前 `name` の、結果の型が `t` の集約関数。 -/
def aggOf (name : String) (t : SqlType) : Option AggFn := (aggNames.lookup name).bind (· t)

/-- 意味: 意味を定めた集約関数の名前であること。 -/
def isAgg (name : String) : Bool := (aggNames.lookup name).isSome

def defaultNulls (s : String) : Bool := s = "" || s = "DEFAULT_NULL_HANDLING"

/-- 意味: 番号付けや前後の行の窓関数の、解析器での名前と、結果の型と NULL の扱いの指定（`IGNORE_NULLS`、`RESPECT_NULLS`、指定なし）から決まる中核の関数。 -/
def posNames : List (String × (SqlType → String → Option PosFn)) :=
  [("GoogleSQL:row_number", plain .rowNumber), ("GoogleSQL:rank", plain .rank), ("GoogleSQL:dense_rank", plain .denseRank),
   ("GoogleSQL:percent_rank", plain .percentRank), ("GoogleSQL:cume_dist", plain .cumeDist), ("GoogleSQL:ntile", plain .ntile),
   ("GoogleSQL:lag", plain (.shift true)), ("GoogleSQL:lead", plain (.shift false)),
   ("GoogleSQL:first_value", fun _ n => (ignores false n).map .first), ("GoogleSQL:last_value", fun _ n => (ignores false n).map .last),
   ("GoogleSQL:nth_value", fun _ n => (ignores false n).map .nth),
   ("GoogleSQL:percentile_cont", fun t n => (ignores true n).map fun i => .percentileCont t !i),
   ("GoogleSQL:percentile_disc", fun _ n => (ignores true n).map fun i => .percentileDisc !i)]
where
  plain (f : PosFn) (_ : SqlType) (n : String) : Option PosFn := if defaultNulls n then some f else none
  /-- Whether NULLs are left out; `usual` is what the function does without a modifier. -/
  ignores (usual : Bool) (n : String) : Option Bool :=
    if defaultNulls n then some usual else if n = "IGNORE_NULLS" then some true else if n = "RESPECT_NULLS" then some false else none

/-- 意味: 名前 `name` の、結果の型が `t` の、番号付けや前後の行の窓関数。`nulls` は NULL の扱いの指定。 -/
def posOf (name : String) (t : SqlType) (nulls : String) : Option PosFn := (posNames.lookup name).bind fun f => f t nulls

/-- 意味: 意味を定めた、番号付けや前後の行の窓関数の名前であること。 -/
def isPos (name : String) : Bool := (posNames.lookup name).isSome

/-- 意味: 呼び出すたびに新しい値を返す関数の、解析器での名前。列の既定の値の現在の時刻は、読み取りが付け加える名前（`writtenNames`）による。 -/
def freshNames : List (String × Core.FreshFn) :=
  [("GoogleSQL:rand", .rand), ("GoogleSQL:generate_uuid", .uuid), ("Flowtract:$written_timestamp", .writtenTimestamp),
    ("Flowtract:$written_date", .writtenDate), ("Flowtract:$written_datetime", .writtenDatetime), ("Flowtract:$written_time", .writtenTime), (zeroName, .zero)]

/-- 意味: 名前 `name` の、呼び出すたびに新しい値を返す関数。 -/
def freshOf (name : String) : Option Core.FreshFn := freshNames.lookup name

/-- 意味: 解析器での `MAX_BY` と `MIN_BY` の名前。 -/
def maxByName : String := "GoogleSQL:max_by"
def minByName : String := "GoogleSQL:min_by"

/-- 意味: `MAX_BY` は `HAVING MAX`、`MIN_BY` は `HAVING MIN` の付いた `ANY_VALUE` である。ほかの名前では「なし」。 -/
def byKind (name : String) : Option String := if name = maxByName then some "MAX" else if name = minByName then some "MIN" else none

theorem aggNames_known : ∀ e ∈ aggNames, ∀ (t : Core.SqlType) (a : AggFn), e.2 t = some a → a.external = false := by
  simp only [aggNames, List.forall_mem_cons]
  refine_lift ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩
  all_goals
    intro t a h
    try dsimp only [sumOf, avgOf, extremeOf, textJoinOf] at h
    (repeat' split at h) <;> cases h <;> rfl

/-- 意味: 表にある集約関数の形。外部の関数、指定の付いた関数、キーや上限を持つ古い形ではない。 -/
def plainAgg : AggFn → Bool
  | .ext .. | .of .. | .arrayAggBy .. | .stringAgg .. => false
  | _ => true

theorem aggNames_plain : ∀ e ∈ aggNames, ∀ (t : Core.SqlType) (a : AggFn), e.2 t = some a → plainAgg a = true := by
  simp only [aggNames, List.forall_mem_cons]
  refine_lift ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩
  all_goals
    intro t a h
    try dsimp only [sumOf, avgOf, extremeOf, textJoinOf] at h
    (repeat' split at h) <;> cases h <;> rfl

theorem lookup_pair {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => nomatch h
  | x :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (lookup_pair h)

theorem aggOf_known {name : String} {t : Option Core.SqlType} {a : AggFn} (h : t.bind (aggOf name) = some a) : a.external = false := by
  cases t with
  | none => cases h
  | some t =>
    simp only [Option.bind_some, aggOf, Option.bind_eq_some_iff] at h
    obtain ⟨f, h1, h2⟩ := h
    exact aggNames_known _ (lookup_pair h1) t a h2

theorem aggOf_plain {name : String} {t : Core.SqlType} {a : AggFn} (h : aggOf name t = some a) : plainAgg a = true := by
  simp only [aggOf, Option.bind_eq_some_iff] at h
  obtain ⟨f, h1, h2⟩ := h
  exact aggNames_plain _ (lookup_pair h1) t a h2

theorem posNames_agg : ∀ e ∈ posNames, aggNames.lookup e.1 = none := by decide

/-- No name is a numbering or navigation function and an aggregate function. -/
theorem posOf_agg {name : String} {t : Option Core.SqlType} {n : String} {p : PosFn} (h : t.bind (posOf name · n) = some p) : t.bind (aggOf name) = none := by
  cases t with
  | none => rfl
  | some t =>
    simp only [Option.bind_some, posOf, Option.bind_eq_some_iff] at h
    obtain ⟨f, h1, _⟩ := h
    simp only [Option.bind_some, aggOf, posNames_agg _ (lookup_pair h1), Option.bind_none]

/-- 意味: 意味を持つ関数の、解析器での名前のすべて。行ごと（日付の部分を取るものを含む）、集約、窓、呼び出すたびに新しい値を返すものの順。引数をすべては評価しない
関数（`lazyNames`）は含まない。 -/
def tableNames : List String :=
  (ops.map (·.1.1) ++ aggNames.map (·.1) ++ posNames.map (·.1) ++ freshNames.map (·.1)).eraseDups

/-- 意味: 解析器の答えには現れず、読み取りだけが書く関数の名前。`GROUP BY` のキー、TO_JSON_STRING の引数、タイムゾーンを決めた後の TIMESTAMP の文字列、`SET @@time_zone` の値、中に制限のある列に書く値に付け加える。 -/
def readerNames : List String := addedNames ++ ["GoogleSQL:$timestamp_in", "GoogleSQL:$zone_name", columnLimitsName]

/-- 意味: `tableNames` のうち、SQL の文に現れうるもの。読み取りだけが書くもの（`readerNames`）を除く。 -/
def sqlNames : List String := tableNames.filter (· ∉ readerNames)

theorem mem_tableNames {n : String} (h : n ∈ tableNames) (hk : n ∉ readerNames) : n ∈ sqlNames :=
  List.mem_filter.2 ⟨h, by simpa using hk⟩

end Flowtract.GoogleSql.Tree

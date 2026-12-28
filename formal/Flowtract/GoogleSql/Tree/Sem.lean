import Flowtract.GoogleSql.Tree.Syntax
import Flowtract.GoogleSql.Core.Rel

/-!
# Flowtract.GoogleSql.Tree.Sem — what a resolved query means, stated on the analyzer's tree

This is the meaning a conversion is measured against. It follows the GoogleSQL documentation scan by
scan, on the tree as the analyzer gives it: a row assigns values to **column ids**, and everything is
a relation ("this outcome is permitted"). It uses neither the conversion nor an operator of the core;
shared with the core are only the values, the order and equality of two values, the rule for the
outcomes of AND and OR, and two constants: the number of iterations of a recursive query and the name under which it reads itself.

* `Expr.Ev`, `Scan.Ev`, … are defined together, because a subquery is an expression.
* An outcome is a result or an error. A result of a scan is a **list** of rows: its order is any
  order where the documentation promises none, so that LIMIT, ARRAY(subquery) and ROW_NUMBER need no
  special treatment.
* Functions, aggregate functions, window functions and table functions are looked up in `Meaning`.

**What this file does not say.**
* A node, option or function without a rule here has *no* outcome. So a statement "every outcome of the
  tree is one of the model" would be empty for it. `Tree.Progress` shows that a converted statement always has
  an outcome.
* Of the errors of an earlier evaluation, only one kind is here: a subquery or an external call inside IF, CASE, COALESCE,
  IFNULL, AND or OR may fail on a row that does not need it (`Expr.Ev.early`). An engine may also evaluate expressions on rows a
  condition drops afterwards, or a subquery once by itself although there is no row. The reference for those errors is `Core.Early` (`Rel.Fault`), stated on the plan; a plan proved
  free of failures has none of them (`Closure.Holds.no_fault`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Datum Err SqlType)

/-! ## Rows by column id -/

/-- 意味: 行。列の識別番号に値を割り当てる。割り当ての無い列は `none` で、SQL の NULL（`some none`）
とは違う。 -/
abbrev Asn := ColId → Option Value

/-- A row without columns. -/
def Asn.empty : Asn := fun _ => none

/-- 意味: 列の並びに、値を順に割り当てた行。 -/
def Asn.of : List ColId → List Value → Asn
  | c :: cs, v :: vs => fun i => if i = c then some v else Asn.of cs vs i
  | _, _ => Asn.empty

/-- 意味: 2 つの行を合わせた行。両方にある列は `b` の値。 -/
def Asn.with (a b : Asn) : Asn := fun i => (b i).or (a i)

/-- The columns of a row that a scan passes on. -/
def Asn.only (cs : List ColId) (a : Asn) : Asn := fun i => if i ∈ cs then a i else none

/-- The values of the given columns, if the row has all of them. -/
def Asn.vals (a : Asn) (cs : List ColId) : Option (List Value) := cs.mapM a

def Head.ids (h : Head) : List ColId := h.cols.map (·.id)

/-! ## Types and constants -/

/-! ### Values as the analyzer writes them

The encodings are those of the official source: `ValueProto`, `NumericValue`, `IntervalValue` and `CivilTime`
(googlesql/public). They are part of what is trusted of the analyzer; `Encoded.datum?` gives no value where the content
does not have the form. -/

/-- Bytes as a number, the lowest first. -/
def littleEndian : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * littleEndian bs

/-- The same in two's complement. -/
def signedLittleEndian (bs : List UInt8) : Int :=
  let n := littleEndian bs
  if 2 * n < 256 ^ bs.length then n else (n : Int) - 256 ^ bs.length

/-- Hours, minutes and seconds as 5, 6 and 6 bits, in seconds. -/
def packedSeconds (n : Nat) : Option Nat :=
  let h := n / 4096 % 32
  let m := n / 64 % 64
  let s := n % 64
  if h < 24 ∧ m < 60 ∧ s < 60 then some (h * 3600 + m * 60 + s) else none

/-- Whole microseconds only. A TIME, a DATETIME and a TIMESTAMP of the model have no smaller unit: a constant with one gives `none` here, so that it is
refused. An INTERVAL has one, and is not read by this. -/
def microsOfNanos (n : Int) : Option Int :=
  if 0 ≤ n ∧ n < 1000000000 ∧ n % 1000 = 0 then some (n / 1000) else none

/-- An integer field that is left out where it is 0. -/
def intField (fs : List (String × List Proto.Val)) (f : String) : Option Int := match fs.lookup f with
  | none => some 0
  | some [.int i] => some i
  | _ => none

/-- 意味: 解析器の書き方で表された値が、どの値か。書き方に合わない中身なら「なし」。

* NUMERIC と BIGNUMERIC — 10⁹ 倍、10³⁸ 倍した整数。下の桁のバイトから順に並べる（2 の補数）。
* TIME — 時、分、秒を 5、6、6 ビットに、その下の 30 ビットにナノ秒を詰めた数。
* DATETIME — 年、月、日の下に、時、分、秒を同じように詰めた数と、ナノ秒。
* TIMESTAMP — 1970-01-01 00:00:00 UTC からの秒と、ナノ秒。
* INTERVAL — マイクロ秒（8 バイト）、日（4 バイト）、最後の 4 バイトに、下の 10 ビットのナノ秒（0 から 999。マイクロ秒に足す）と、月（最上位のビットが符号）。
* GEOGRAPHY — 中身の決まりを定めないので、値にしない。 -/
def Encoded.datum? (e : Encoded) : Option Core.Datum := match e.field, e.value with
  | "bytes_value", .bytes b => some (.bytes b.toList)
  | "numeric_value", .bytes b => some (.numeric (signedLittleEndian b.toList))
  | "bignumeric_value", .bytes b => some (.bignumeric (signedLittleEndian b.toList))
  | "time_value", .int i =>
    if i < 0 then none else do
      let us ← microsOfNanos (i % 1073741824)
      let s ← packedSeconds (i.toNat / 1073741824)
      if i.toNat / 1073741824 < 131072 then some (.time (s * 1000000 + us)) else none
  | "datetime_value", .msg m => do
    let p ← intField m.fields "bit_field_datetime_seconds"
    let us ← microsOfNanos (← intField m.fields "nanos")
    if p < 0 then none else
      let n := p.toNat
      let s ← packedSeconds n
      let y : Nat := n / 67108864
      let mo : Nat := n / 4194304 % 16
      let d : Nat := n / 131072 % 32
      let day := Core.daysFromCivil y mo d
      if Core.civil day = ((y : Int), (mo : Int), (d : Int)) then some (.datetime (day * Core.dayMicros + s * 1000000 + us)) else none
  | "timestamp_value", .msg m => do
    let s ← intField m.fields "seconds"
    let us ← microsOfNanos (← intField m.fields "nanos")
    some (.timestamp (s * 1000000 + us))
  | "interval_value", .bytes b =>
    let bs := b.toList
    if bs.length ≠ 16 then none else
      let mn := littleEndian (bs.drop 12)
      if 1000 ≤ mn % 8192 then none else
        let months : Int := mn / 8192 % 262144
        some (.interval (if mn / 2147483648 = 1 then -months else months) (signedLittleEndian ((bs.drop 8).take 4))
          (signedLittleEndian (bs.take 8) * 1000 + (mn % 8192 : Nat)))
  | _, _ => none

/-- One end of a range; none inside for an end that is not there. -/
def Lit.bound? : Lit → Option (Option Int)
  | .null => some none
  | .date d => some (some d)
  | .encoded e => match e.datum? with
    | some (.datetime t) | some (.timestamp t) => some (some t)
    | _ => none
  | _ => none

/-- 意味: 定数の値。列挙型の値は SQL の値ではないので「なし」。 -/
def Lit.value? : Lit → Option Value
  | .null => some none
  | .bool b => some (some (.bool b))
  | .int i => some (some (.int i))
  | .double b => some (some (.float (Float.Model.ofBits b)))
  | .string s => some (some (.str s))
  | .date d => some (some (.date d))
  | .json t => some (some (.json t))
  | .enum _ => none
  | .encoded e => e.datum?.map some
  | .range a b => do some (some (.range (← a.bound?) (← b.bound?)))
  | .array ls => (all ls).map fun vs => some (.arr vs)
  | .struct ls => (all ls).map fun vs => some (.struct vs)
where
  all : List Lit → Option (List Value)
    | [] => some []
    | l :: ls => do some ((← l.value?) :: (← all ls))

/-! ## Order -/

/-- 意味: 並べ替えの 1 項目の下で、`a` が `b` より必ず前に来るか。NULL の位置は、指定が無ければ、
昇順で先頭、降順で末尾。値の順は並べ替えの順で、NaN はほかの数より前。 -/
def OrderItem.before (i : OrderItem) (a b : Value) : Bool :=
  match a, b with
  | none, none => false
  | none, some _ => nullsFirst
  | some _, none => !nullsFirst
  | some x, some y => if i.descending then !Core.Value.le (some x) (some y) else !Core.Value.le (some y) (some x)
where
  nullsFirst : Bool :=
    if i.nulls = "NULLS_FIRST" then true
    else if i.nulls = "NULLS_LAST" then false
    else !i.descending

/-- 意味: 行 `a` が、並べ替えの項目の並びの下で、`b` より必ず前に来ること。 -/
def Before (o : Asn) : List OrderItem → Asn → Asn → Prop
  | [], _, _ => False
  | i :: is, a, b => ∃ x y, get i a = some x ∧ get i b = some y ∧
      (i.before x y = true ∨ (i.before x y = false ∧ i.before y x = false ∧ Before o is a b))
where
  get (i : OrderItem) (r : Asn) : Option Value := if i.correlated then o i.col.id else r i.col.id

/-- 意味: `l'` は、`l` の行を並べ替えたもので、必ず前に来る行が後ろに置かれていない。同順位の行の順は
決まらない。項目が無ければ、任意の並べ替え。 -/
def Arranged (o : Asn) (items : List OrderItem) (l l' : List Asn) : Prop :=
  l'.Perm l ∧ l'.Pairwise fun a b => ¬ Before o items b a

/-- 意味: 走査が行を渡す順。順序に意味があると解析器が述べる走査だけが、計算した順を保つ。 -/
def Delivered (h : Head) (l l' : List Asn) : Prop :=
  if h.ordered then l' = l.map (Asn.only h.ids) else l'.Perm (l.map (Asn.only h.ids))

/-! ## Functions -/

/-- 意味: テーブル関数に渡る引数の値。表は、渡す列の値の並びの集まり。 -/
inductive ArgVal where
  | scalar (v : Value)
  | relation (rows : List (List Value))
  | model (name : String) (id : Int)

/-- 意味: 関数の意味。どれも「この引数に対して、この結果が許される」という関係。

* `scalar` — 行ごとの関数。`SAFE.` の付いた呼び出しは `fn.safe` で分かる。2 つ目は、日付の部分（YEAR など）のように、
  値ではなく関数の働きを選ぶ引数の番号。
* `form` — 行ごとの関数のうち、引数のどれかがエラーでも、ほかの引数だけで結果が決まりうるもの。引数の値ではなく、引数の
  結果（値かエラー）の並びを受け取る。`scalar` の結果に加えて許される結果を述べる。
* `cast` — 型変換。
* `agg` — 集約関数。引数の値の並びを、行の並びとして、読む順に受け取る。
* `win` — 外部の窓関数。区画の行の引数の並びを受け取り、行ごとの値の並びを返す。
* `pos` — 番号付けや前後の行の窓関数。NULL の扱いの指定と、行の場所を受け取る。
* `tvf` — テーブル関数。名前と、シグネチャで決まる。3 つ目は、解析器が引数を述べたもので、渡された表の列の名前を持つ。
* `apart` — 外部の処理が答える、行ごとの関数。式の中にあっても、式とは別に計算される。
* `inside` — 関数の中に、呼び出しを囲む式とは別に計算される部分があり、その部分が、これらの位置の引数だけを使うこと。スクリプトの関数の本体に副問い合わせがあるとき。その部分の失敗は、関数
  `Fn.inside` の結果として `scalar` が述べる。エンジンの関数には無い。
* `moment` — 文が、スクリプトの外のテーブルをいつの内容で見つけるかの番号。関数の意味ではなく、どの評価も読まない（`Meaning.Wider.moment`）。 -/
structure Meaning where
  scalar : Fn → List Int → Ty → List Value → Except Err Value → Prop
  form : Fn → List Int → List (Except Err Value) → Except Err Value → Prop
  cast : Ty → Ty → Bool → Value → Except Err Value → Prop
  agg : Fn → Ty → List (List Value) → Except Err Value → Prop
  win : Fn → Ty → List (List Value) → Except Err (List Value) → Prop
  pos : Fn → Ty → String → Core.Spot → Except Err Value → Prop
  tvf : String → Sig → List Kept → List ArgVal → Except Err (List (List Value)) → Prop
  apart : Fn → Prop
  inside : Fn → List Nat → Prop := fun _ _ => False
  moment : Nat := 0

/-- The name begins like that of a read of a variable (`variablePrefix`), so no statement calls it.

意味: 関数 `f` の中の、呼び出しを囲む式とは別に計算される部分を表す関数。解析器の答えには無い名前を持つ。 -/
def Fn.inside (f : Fn) : Fn := { f with name := "Flowtract:$variable:$inside:" ++ f.name }

/-- 意味: 日付の部分などの列挙型の定数の番号。SQL の値ではない引数で、関数の働きを選ぶ。 -/
def partOf : Expr → Option Int
  | .lit _ (.enum n) _ _ => some n
  | _ => none

/-- The arguments that are values. -/
def valueArgs (as : List Expr) : List Expr := as.filter fun a => (partOf a).isNone

/-- 意味: 関数の中の、位置 `is` の引数を使う部分に渡す引数。先に 0 と位置を番号の定数として置き、その後に、その位置の引数を置く。 -/
def insideArgs (is : List Nat) (as : List Expr) : List Expr :=
  ((0 :: is).map fun i => .lit (.simple "INT64") (.enum i) false 0) ++ is.filterMap ((valueArgs as)[·]?)

/-- 意味: 関数 `f` の呼び出しの、位置 `is` の引数を使う、別に計算される部分。 -/
def insideCall (f : Fn) (t : Ty) (is : List Nat) (as : List Expr) : Expr := .call f.inside t (insideArgs is as)

theorem insideArgs_parts (is : List Nat) (as : List Expr) : (insideArgs is as).filterMap partOf = (0 :: is).map fun i : Nat => (i : Int) := by
  have h : (is.filterMap ((valueArgs as)[·]?)).filterMap partOf = [] := by
    refine List.filterMap_eq_nil_iff.2 fun a ha => ?_
    obtain ⟨i, _, h1⟩ := List.mem_filterMap.1 ha
    simpa using (List.mem_filter.1 (List.mem_of_getElem? h1)).2
  simp only [insideArgs, List.filterMap_append, h, List.append_nil, List.filterMap_map]
  exact congrFun (List.filterMap_eq_map (f := fun i : Nat => (i : Int))) _

theorem insideArgs_values (is : List Nat) (as : List Expr) : valueArgs (insideArgs is as) = is.filterMap ((valueArgs as)[·]?) := by
  simp only [insideArgs, valueArgs, List.filter_append]
  rw [List.filter_eq_nil_iff.2, List.nil_append, List.filter_eq_self.2]
  · intro a ha
    obtain ⟨i, _, h1⟩ := List.mem_filterMap.1 ha
    exact (List.mem_filter.1 (List.mem_of_getElem? h1)).2
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
    simp [partOf]

theorem insideArgs_mem {is : List Nat} {as : List Expr} {a : Expr} (h : a ∈ insideArgs is as) : (∃ t n, a = .lit t (.enum n) false 0) ∨ a ∈ valueArgs as := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 h; exact .inl ⟨_, _, rfl⟩
  · obtain ⟨i, _, h1⟩ := List.mem_filterMap.1 h; exact .inr (List.mem_of_getElem? h1)

/-- 意味: 関数の中に、別に計算される部分が無いこと。エンジンの関数だけの意味は、これを満たす。 -/
class Meaning.Whole (M : Meaning) : Prop where
  inside : ∀ f is, ¬ M.inside f is

/-- 意味: 関数 `f` が、外部の処理の答えるものでも、別に計算される部分を中に持つものでもないこと。 -/
def Meaning.Plain (M : Meaning) (f : Fn) : Prop := ¬ M.apart f ∧ ∀ is, ¬ M.inside f is

/-- 意味: `x IN (値の並び)` の値。比べる値の型は、`=` で比べられる型であること（そうでない型には意味を
定めない。変換が断る）。等しい値があれば TRUE、無くて、比べられない（NULL の）組があれば
NULL、そのほかは FALSE。 -/
def inValue (x : Value) (vs : List Value) : Value :=
  let eq (v : Value) : Option Bool := Core.equal? x v
  if vs.any fun v => eq v == some true then some (.bool true)
  else if vs.any fun v => eq v == none then none
  else some (.bool false)

/-- The value a comparison of `CASE x WHEN w` takes as a match. -/
def sameValue (x w : Value) : Bool := Core.equal? x w == some true

/-! ## Context -/

/-- 意味: 表の行。宣言での列の位置から値を得る。値の意味を定めていない型の列には、値が無い（`none`）。それを読む
問い合わせには結果が無く、変換が断る。 -/
abbrev Stored := Nat → Option Value

/-- 意味: 名前を読んだときに許される結果。保存された表なら、その内容。ビューなら、その問い合わせに許される結果のどれか。
読むたびに別の評価である。 -/
abbrev Tables := String → Except Err (List Stored) → Prop

/-- 意味: 保存された表だけを読めるとき。 -/
def Tables.stored (db : String → Option (List Stored)) : Tables := fun n r => ∃ t, db n = some t ∧ r = .ok t

/-- 意味: 問い合わせを評価する場所。表の内容、WITH で名付けた問い合わせ（それが置かれた場所の外側の行と、
そこから見える WITH とともに）。 -/
inductive Ctx where
  | mk (tables : Tables) (withs : List (String × Scan × Asn × Ctx))

def Ctx.tables : Ctx → Tables
  | .mk t _ => t
def Ctx.withs : Ctx → List (String × Scan × Asn × Ctx)
  | .mk _ w => w
def Ctx.add (c : Ctx) (n : String) (s : Scan) (o : Asn) : Ctx := .mk c.tables ((n, s, o, c) :: c.withs)
/-- Every entry sees the entries before it. -/
def Ctx.addAll (c : Ctx) (o : Asn) (es : List (String × Scan)) : Ctx :=
  es.foldl (fun c e => c.add e.1 e.2 o) c

/-- 意味: 再帰する問い合わせの 1 回の繰り返しから見えるもの。自分自身の名前は、直前の回で得た行 `rows` を返す。ほかの名前は変わらない。 -/
def Ctx.bind (c : Ctx) (rows : List (List Value)) : Ctx :=
  .mk (fun n r => if n = Core.workName then r = .ok (rows.map fun v i => v[i]?) else c.tables n r) c.withs

/-- The special forms: calls whose arguments are not all evaluated. -/
def isAnd (f : Fn) : Prop := f.name = "GoogleSQL:$and"
def isOr (f : Fn) : Prop := f.name = "GoogleSQL:$or"
def lazyNames : List String :=
  ["GoogleSQL:$and", "GoogleSQL:$or", "GoogleSQL:if", "GoogleSQL:ifnull", "GoogleSQL:coalesce",
    "GoogleSQL:$case_no_value", "GoogleSQL:$case_with_value"]

/-- ARRAY_AGG keeps NULLs also without the modifier. APPROX_QUANTILES leaves NULLs out without it: the meaning of the function (`Core.approxQuantiles`)
permits the arrays with and without NULL elements whenever a NULL is passed, so no NULL has to be removed first.

意味: `RESPECT NULLS` と書いてよく、書いても、NULL の行を除かずに関数に渡すだけでよい集約関数であること。 -/
def Fn.respectsNulls (f : Fn) : Bool := ["GoogleSQL:array_agg", "GoogleSQL:approx_quantiles"].contains f.name

/-- 意味: `IGNORE NULLS` なら、引数が NULL の行を除く。 -/
def withoutNulls (nulls : String) (rows : List (List Value)) : List (List Value) :=
  if nulls = "IGNORE_NULLS" then rows.filter fun r => (r.headD none).isSome else rows

/-- 意味: `DISTINCT` なら、等しい引数の行を 1 つずつにする。最初に出てきたものを残す。FLOAT64 では、NaN どうし、`0` と `-0` が等しい。INTERVAL は、
長さが同じなら等しい（`Core.Value.standard`）。 -/
def once (distinct : Bool) (rows : List (List Value)) : List (List Value) := if distinct then Core.distinctRows rows else rows

/-- **How a call treats NULL.** "A `NULL` string isn't counted", "a `NULL` array isn't counted" (aggregate-function-calls, `LIMIT`): for the
functions that skip NULL and take a LIMIT, STRING_AGG and ARRAY_CONCAT_AGG, the limit is taken of the values that are not NULL.
ARRAY_AGG keeps NULL and counts it.

意味: 呼び出しでの NULL の扱い。`LIMIT` の付いた STRING_AGG と ARRAY_CONCAT_AGG は、`IGNORE NULLS` と同じに、NULL を先に除く。ほかは、書かれたとおり。 -/
def nullsRead (f : Fn) (nulls : String) (limit : Option Expr) : String :=
  if limit.isSome ∧ (f.name = "GoogleSQL:string_agg" ∨ f.name = "GoogleSQL:array_concat_agg") then "IGNORE_NULLS" else nulls

/-- The rows an aggregate function reads in a window, in any order, after IGNORE NULLS and DISTINCT. -/
def ReadBy (distinct : Bool) (nulls : String) (rows used : List (List Value)) : Prop :=
  ∃ rows', rows'.Perm rows ∧ used = once distinct (withoutNulls nulls rows')

/-- 意味: `ORDER BY` のキーの値の並び `a` が、`b` より必ず前に来ること。 -/
def KeysBefore : List OrderItem → List Value → List Value → Prop
  | i :: is, a :: as, b :: bs => i.before a b = true ∨ (i.before a b = false ∧ i.before b a = false ∧ KeysBefore is as bs)
  | _, _, _ => False

/-- 意味: 位置 `k` の値が NULL でなく、行の並び `rows` の中の値の `MAX`（または `MIN`）と、SQL の `=` で等しいこと。値の中に NaN があれば、`MAX` も `MIN` も NaN で、
それと等しい値は無い。 -/
def Extreme (kind : String) (k : Nat) (rows : List (List Value)) (r : List Value) : Prop :=
  ∃ x, r[k]? = some (some x) ∧ ∀ r' ∈ rows, ∀ y, r'[k]? = some (some y) → Core.Value.isNaN (some y) = false ∧
    if kind = "MAX" then Core.Value.le (some y) (some x) = true else Core.Value.le (some x) (some y) = true

open Classical in
/-- 意味: `HAVING MAX`・`HAVING MIN` に合う行。`WHERE` では、位置 `k` の値が TRUE の行。指定が無ければ、すべての行。 -/
noncomputable def chosenRows (having : Option String) (k : Nat) (rows : List (List Value)) : List (List Value) :=
  match having with
  | none => rows
  | some kind => rows.filter fun r => if kind = "WHERE" then r[k]? = some (some (.bool true)) else Extreme kind k rows r

open Classical in
/-- 意味: 位置 `k` の値が NULL でなく、`x` と SQL の `=` で等しい行。 -/
noncomputable def rowsWith (k : Nat) (x : Core.Datum) (rows : List (List Value)) : List (List Value) :=
  rows.filter fun r => ∃ y, r[k]? = some (some y) ∧ Core.Value.le (some y) (some x) = true ∧ Core.Value.le (some x) (some y) = true

/-! ## Parts of the rules that evaluate nothing -/

/-- 意味: サブクエリに渡る列の値からなる行。 -/
def Params (o r : Asn) (ps : List (Col × Bool)) (p : Asn) : Prop :=
  ∃ vs, ps.mapM (fun c => if c.2 then o c.1.id else r c.1.id) = some vs ∧ p = .of (ps.map (·.1.id)) vs

/-- 意味: 配列の要素の並び。NULL の配列には要素が無い。 -/
def elements : Value → List Value
  | some (.arr vs) => vs
  | _ => []

/-- A row of NULLs in the columns of a scan. -/
def nullRow (h : Head) : Asn := .of h.ids (h.ids.map fun _ => none)

/-- 意味: LIMIT と OFFSET の数。書かれていなければ「なし」。0 以上の定数だけに意味がある。 -/
def CountOf : Option Expr → Option Nat → Prop
  | none, n => n = none
  | some (.lit _ (.int k) _ _), n => 0 ≤ k ∧ n = some k.toNat
  | some _, _ => False

/-- 意味: 解析器での `ANY_VALUE` の名前。 -/
def anyValueName : String := "GoogleSQL:any_value"

/-- 意味: 集約関数 `f` が読む行の並び `rows'`。グループの行 `rows` を任意の順に並べたもの。`HAVING` の付いた `ANY_VALUE`（`MAX_BY` と `MIN_BY` を含む）では、値が NULL の行を先に除いた
ものでもよい。文書が、どちらとも読めるからである（`Core.AggFn.given`）。引数の列の数を `k` とする。 -/
def ReadFrom (f : Fn) (having : Option String) (k : Nat) (rows rows' : List (List Value)) : Prop :=
  rows'.Perm rows ∨ (f.name = anyValueName ∧ having.isSome ∧ rows'.Perm (rows.filter fun r => ((r.take k).headD none).isSome))

theorem ReadFrom.bare {f : Fn} {k : Nat} {rows rows' : List (List Value)} : ReadFrom f none k rows rows' ↔ rows'.Perm rows :=
  ⟨fun h => h.elim id fun h => (nomatch h.2.1), .inl⟩

/-- 意味: 集約関数 `f` が読む引数の並び `used`。`From` を満たす行の並びを、`ORDER BY` のキーの順（同順位は任意の順、キーが無ければ任意の順）に並べ、
`choose` が選ぶ行を残し、引数の列だけを取り出し、`IGNORE NULLS`、`DISTINCT`、`LIMIT` の順に減らす。 -/
def ReadOf (choose : List (List Value) → List (List Value)) (From : List (List Value) → Prop) (f : Fn) (width : Nat) (distinct : Bool) (nulls : String)
    (having : Option String) (order : List OrderItem) (limit : Option Expr) (used : List (List Value)) : Prop :=
  let k := width - order.length - having.toList.length
  let keys (r : List Value) := r.drop (k + having.toList.length)
  ∃ rows' n, CountOf limit n ∧ (nulls = "RESPECT_NULLS" → f.respectsNulls = true) ∧
    (∀ kind, having = some kind → kind = "MAX" ∨ kind = "MIN" ∨ kind = "WHERE") ∧
    From rows' ∧ (rows'.Pairwise fun a b => ¬ KeysBefore order (keys b) (keys a)) ∧
    let l := once distinct (withoutNulls (nullsRead f nulls limit) ((choose rows').map (·.take k)))
    used = match n with
      | none => l
      | some n => l.take n

/-- **What an aggregate function reads of the rows of a group.** A row has `width` columns: the arguments, the value of HAVING, the
order keys.

意味: グループの行の値の並び `rows` から、集約関数 `f` が読む引数の並び `used`。行を、`ORDER BY` のキーの順（同順位は任意の順、キーが無ければ任意の
順）に並べ、`HAVING MAX`・`HAVING MIN`（`PIVOT` では、条件）に合う行を選び、引数の列だけを取り出し、`IGNORE NULLS`、`DISTINCT`、`LIMIT` の順に減らす。NULL を読み飛ばす関数の
`LIMIT` は、NULL を数えない（`nullsRead`）。`HAVING` の付いた `ANY_VALUE` では、値が NULL の行を、先に除くこともある（`ReadFrom`）。
`RESPECT NULLS` は、ARRAY_AGG と APPROX_QUANTILES にだけ、ここでの意味がある（`Fn.respectsNulls`）。 -/
def ReadRows (f : Fn) (width : Nat) (distinct : Bool) (nulls : String) (having : Option String) (order : List OrderItem)
    (limit : Option Expr) (rows used : List (List Value)) : Prop :=
  let k := width - order.length - having.toList.length
  ReadOf (chosenRows having k) (ReadFrom f having k rows) f width distinct nulls having order limit used

/-- **What an aggregate function with HAVING MAX or HAVING MIN may have read before the greatest or least value came.** Neither the documents nor
the engine fix the order in which the rows of a group are read; the reference implementation (`HavingExtremalValueAccumulator`,
googlesql/reference_impl/aggregate_op.cc) lets the function read the rows with the greatest value so far, and says of an error there that an
engine may fail the statement with it.

意味: `HAVING MAX`、`HAVING MIN` の付いた集約関数が、最大（最小）の値の行に出会う前に読んだかもしれない引数の並び `used`。グループのどれかの行の、NULL でも NaN でも
ない `HAVING` の値について、その値の行だけを選ぶ。ほかは `ReadRows` と同じ。 -/
def ReadBefore (f : Fn) (width : Nat) (distinct : Bool) (nulls : String) (having : Option String) (order : List OrderItem)
    (limit : Option Expr) (rows used : List (List Value)) : Prop :=
  let k := width - order.length - having.toList.length
  (having = some "MAX" ∨ having = some "MIN") ∧ ∃ x, Core.Value.isNaN (some x) = false ∧
    ReadOf (rowsWith k x) (fun rows' => ReadFrom f having k rows rows' ∧ ∃ r ∈ rows', r[k]? = some (some x)) f width distinct nulls having order limit used

/-- 意味: グループの行の値の並び `rows` に対する、集約関数の結果。読む行（`ReadRows`）の並びに関数を適用した結果か、`HAVING MAX`、`HAVING MIN` で
最後には選ばれない行を先に読んだ（`ReadBefore`）ときの、関数のエラー。 -/
def Called (M : Meaning) (f : Fn) (t : Ty) (width : Nat) (distinct : Bool) (nulls : String) (having : Option String) (order : List OrderItem)
    (limit : Option Expr) (rows : List (List Value)) (res : Except Err Value) : Prop :=
  (∃ used, ReadRows f width distinct nulls having order limit rows used ∧ M.agg f t used res) ∨
    ∃ used e, res = .error e ∧ ReadBefore f width distinct nulls having order limit rows used ∧ M.agg f t used (.error e)

/-- 意味: `INTERSECT DISTINCT` と `EXCEPT DISTINCT` の行。`vss` は、入力ごとの行の並び。

* `INTERSECT DISTINCT` — すべての入力に現れる行を、1 つずつ。
* `EXCEPT DISTINCT` — 最初の入力に現れ、残りのどの入力にも現れない行を、1 つずつ。`a EXCEPT DISTINCT b EXCEPT DISTINCT c` は、左から順に除く
  ことなので、`b` か `c` に現れる行を除くことと同じ。

行が同じとは、すべての列の値が同じこと。NULL どうしは同じ値とする。同じ組に入る値が 1 つとは限らない型（FLOAT64、INTERVAL と、それらを含む型）の列が
あるときは、この意味は使わない。読み取りが、組を表す文字列でまとめる書き方を添え（`readSetOp`）、走査の意味はその書き方の意味になる。 -/
def SetRows (kind : String) (vss : List (List (List Value))) (ds : List (List Value)) : Prop :=
  ds.Nodup ∧ match kind, vss with
    | "INTERSECT_DISTINCT", a :: rest => ∀ v, v ∈ ds ↔ v ∈ a ∧ ∀ vs ∈ rest, v ∈ vs
    | "EXCEPT_DISTINCT", a :: rest => ∀ v, v ∈ ds ↔ v ∈ a ∧ ∀ vs ∈ rest, v ∉ vs
    | _, _ => False

/-! ### PIVOT and UNPIVOT -/

/-- The function PIVOT compares with (`Agg.whereSame`). -/
def sameFn : Fn := ⟨"GoogleSQL:$is_not_distinct_from", ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩

/-- 意味: `PIVOT` の列に入る集約。`FOR` の式の値が、`IN` に並べた値と同じ行だけを読む。NULL は NULL と同じ値とする。 -/
def Agg.whereSame (target value : Expr) : Agg → Option Agg
  | .mk f t as d n none is l =>
    let k := as.length - is.length
    let same : Expr := .call ⟨"GoogleSQL:$is_not_distinct_from", ⟨[], ⟨"", none, 0, none⟩, 0, none⟩, false⟩ (.simple "BOOL") [target, value]
    some (.mk f t (as.take k ++ same :: as.drop k) d n (some "WHERE") is l)
  | .mk _ _ _ _ _ (some _) _ _ => none

/-- 意味: `PIVOT` の作る列のすべて。列は、集約の番号と、`IN` に並べた値の番号で決まる。 -/
def pivotAggs (calls : List Agg) (target : Expr) (values : List Expr) (cols : List (Col × Int × Int)) : Option (List (Col × Agg)) :=
  cols.mapM fun (c, i, j) => do some (c, ← (← calls[i.toNat]?).whereSame target (← values[j.toNat]?))

/-- 意味: 定数の式の値。 -/
def litOf? : Expr → Option Value
  | .lit _ l _ _ => l.value?
  | _ => none

/-- 意味: `UNPIVOT` が行 `r` から作る行。`IN` に並べた列の組ごとに 1 行で、元の行に、組の列の値を入れた列 `values` と、組の名前を入れた列 `label` を
足す。組の列の値がすべて NULL の行は、`nulls`（`INCLUDE NULLS`）のときだけ作る。 -/
def unpivoted (values : List ColId) (label : ColId) (nulls : Bool) (args : List (List ColId × Value)) (r : Asn) : Option (List Asn) := do
  let rows ← args.mapM fun a => do some (← r.vals a.1, a.2)
  some ((rows.filter fun p => nulls || p.1.any (·.isSome)).map fun p => r.with (.of (values ++ [label]) (p.1 ++ [p.2])))

/-- The rows UNPIVOT reads: those of its input, with the columns it passes on. -/
def passedOn (i : Scan) (ps : List (Col × Expr)) : Scan := .project ⟨i.head.all ++ ps.map (·.1), false, []⟩ ps i

/-! ### Window frames -/

/-- For FLOAT64 a distance of 2⁹⁷⁰ or more, infinity among them, is left out: only there can a finite key and the distance give an infinite
sum, and the documentation does not say which rows are in the frame then.

意味: 範囲の端に書かれた数。ROWS では 0 以上の INT64 の定数で、行の数。RANGE では、ただ 1 つの `ORDER BY` のキーと同じ型の、0 以上の数の定数。
FLOAT64 の数は、64 ビットの表現で書き、2⁹⁷⁰ より小さいものに限る。ほかの書き方では「なし」。 -/
def offsetOf (range : Bool) (is : List OrderItem) : Expr → Option Nat
  | .lit _ l _ _ => match l.value? with
    | some (some (.int n)) => if 0 ≤ n ∧ (range = false ∨ keyType = some .int64) then some n.toNat else none
    | some (some (.numeric n)) => if 0 ≤ n ∧ range = true ∧ keyType = some .numeric then some n.toNat else none
    | some (some (.bignumeric n)) => if 0 ≤ n ∧ range = true ∧ keyType = some .bignumeric then some n.toNat else none
    | some (some (.float x)) =>
      if (0 ≤ Core.floatKey x ∧ Core.floatKey x < 0x7C90000000000000) ∧ range = true ∧ keyType = some .float64 then some (Core.floatKey x).toNat else none
    | _ => none
  | _ => none
where
  keyType : Option Core.SqlType := match is with
    | [i] => i.col.type.sql?
    | _ => none

/-- 意味: 範囲の端の書き方。`start` は、始まりの端であること。 -/
def boundOf (start range : Bool) (is : List OrderItem) : Bound → Option Core.Bnd
  | .mk k none =>
    if k = "CURRENT_ROW" then some .cur
    else if k = (if start then "UNBOUNDED_PRECEDING" else "UNBOUNDED_FOLLOWING") then some .free else none
  | .mk k (some e) =>
    if k = "OFFSET_PRECEDING" then (offsetOf range is e).map .back
    else if k = "OFFSET_FOLLOWING" then (offsetOf range is e).map .ahead else none

/-- 意味: 書かれた窓の範囲。ROWS か RANGE で、両端が意味を持つ書き方であるもの。 -/
def windowFrame (is : List OrderItem) : String × Bound × Bound → Option Core.Frame
  | (u, s, e) => if u = "ROWS" then both s e false else if u = "RANGE" then both s e true else none
where
  both (s e : Bound) (range : Bool) : Option Core.Frame := do some ⟨range, ← boundOf true range is s, ← boundOf false range is e⟩

/-- 意味: 並んだ区画の `i` 番目の行が、`ORDER BY` の順で、`j` 番目の行より必ず前に来ること。 -/
def Precedes (o : Asn) (is : List OrderItem) (part : List Asn) (i j : Nat) : Prop :=
  ∃ a b, part[i]? = some a ∧ part[j]? = some b ∧ Before o is a b

/-- 意味: `i` 番目の行のキーから、順の先へ `k` だけ進めた（負なら戻した）ところより、`j` 番目の行のキーが前にあること（`start` のとき）、または後ろに
あること。降順では、先へ進むと値が小さくなる。NULL のキーは、進めても NULL のまま。 -/
def Beyond (o : Asn) (is : List OrderItem) (part : List Asn) (start : Bool) (k : Int) (i j : Nat) : Prop :=
  ∃ it a b x y, is = [it] ∧ part[i]? = some a ∧ part[j]? = some b ∧ Before.get o it a = some x ∧ Before.get o it b = some y ∧
    (if start then it.before y (Core.Value.plus (if it.descending then -k else k) x)
      else it.before (Core.Value.plus (if it.descending then -k else k) x) y) = true

/-- 意味: 窓の範囲。並んだ区画の `i` 番目の行に対して、`j` 番目の行が範囲に入ること。ROWS は行の位置で、RANGE は `ORDER BY` のキーで数える。RANGE の
`CURRENT ROW` は、同順位の行をすべて含む。 -/
def InFrame (o : Asn) (is : List OrderItem) (part : List Asn) (f : Core.Frame) (i j : Nat) : Prop :=
  j < part.length ∧ starts ∧ ends
where
  starts : Prop := match f.lo, f.range with
    | .free, _ => True
    | .cur, false => i ≤ j
    | .back k, false => i ≤ j + k
    | .ahead k, false => i + k ≤ j
    | .cur, true => ¬ Precedes o is part j i
    | .back k, true => ¬ Beyond o is part true (-k) i j
    | .ahead k, true => ¬ Beyond o is part true k i j
  ends : Prop := match f.hi, f.range with
    | .free, _ => True
    | .cur, false => j ≤ i
    | .back k, false => j + k ≤ i
    | .ahead k, false => j ≤ i + k
    | .cur, true => ¬ Precedes o is part i j
    | .back k, true => ¬ Beyond o is part false (-k) i j
    | .ahead k, true => ¬ Beyond o is part false k i j

/-- 意味: `l` が、`p` に当てはまる番号を、小さい順にすべて並べたものであること。 -/
def Lists (l : List Nat) (p : Nat → Prop) : Prop := l.Pairwise (· < ·) ∧ ∀ j, j ∈ l ↔ p j

/-- 意味: 並んだ区画の `i` 番目の行の、窓関数から見た場所。行ごとの引数の値 `vals` と、範囲の指定 `fr` に対するもの。 -/
def SpotAt (o : Asn) (is : List OrderItem) (part : List Asn) (vals : List (List Value)) (fr : Option Core.Frame) (i : Nat) (s : Core.Spot) : Prop :=
  s.rows = vals ∧ s.row = i ∧
  (∃ l, Lists l (fun j => j < part.length ∧ Precedes o is part j i) ∧ s.before = l.length) ∧
  (∃ l, Lists l (fun j => j < part.length ∧ ¬ Precedes o is part i j) ∧ s.upto = l.length) ∧
  (∃ l, Lists l (fun j => j < part.length ∧ j ≤ i ∧ (j = 0 ∨ Precedes o is part (j - 1) j)) ∧ s.group = l.length) ∧
  match fr with
    | none => s.frame = []
    | some f => Lists s.frame (InFrame o is part f i)

/-- 意味: 範囲の指定が、無いか、意味を持つこと。 -/
def FrameRead (is : List OrderItem) : Option (String × Bound × Bound) → Option Core.Frame → Prop
  | none, f => f = none
  | some fr, f => ∃ g, windowFrame is fr = some g ∧ f = some g

/-- 意味: 行を、区画の列の値が等しいものどうしにまとめ、それぞれを並べたもの。NULL どうしは同じ区画。
区画の指定が無ければ、すべての行が 1 つの区画。 -/
def Partitioned (o : Asn) (by_ : List (Col × Bool)) (is : List OrderItem) (l : List Asn)
    (parts : List (List Asn)) : Prop :=
  let key (r : Asn) := by_.map fun c => if c.2 then o c.1.id else r c.1.id
  parts.flatten.Perm l ∧
  (∀ p ∈ parts, p ≠ [] ∧ (∀ a ∈ p, ∀ b ∈ p, key a = key b) ∧ Arranged o is p p) ∧
  parts.Pairwise fun p q => ∀ a ∈ p, ∀ b ∈ q, key a ≠ key b

/-- 意味: 窓関数の引数の式。 -/
def Win.args : Win → List Expr
  | .mk _ _ as _ _ _ => as

/-- The functions of a group, each with its partition and order. -/
def WinGroup.flat : WinGroup → List (List (Col × Bool) × List OrderItem × Col × Win)
  | .mk p is fs => fs.map fun f => (p.getD [], is.getD [], f)

/-- The scans a scan reads directly. -/
def Scan.inputs : Scan → List Scan
  | .filter _ i _ | .project _ _ i | .aggregate _ i _ _ | .analytic _ i _ | .orderBy _ i _
  | .limit _ i _ _ => [i]
  | .join _ _ l r _ _ => [l, r]
  | .array _ (some i) .. => [i]
  | _ => []

/-! ## The meaning -/

variable (M : Meaning)

/-- 意味: `x IN (SELECT …)` と、同じ意味の `x = ANY (SELECT …)` の、解析器での種類の名前。 -/
abbrev Compares (kind : String) : Prop := kind = "IN" ∨ kind = "EQ_ANY"

/-- **The parts of an expression that are computed apart from it**: its subqueries and its external calls, and those inside a function of the script it calls (`inside`). On BigQuery
`SELECT IF(k = 0, 0, f(k)) FROM UNNEST([0]) k` was seen to fail where the body of `f` has a subquery that fails for 0, also through another function.

意味: 式 `a` の中の、式とは別に計算される部分 `s`。副問い合わせ（`IN` の左の式を含む）と、外部の処理の呼び出しと、呼び出す関数の中のそのような部分。副問い合わせの
問い合わせの中には入らない（そこにある式は、その問い合わせの行の上で評価される）。

例: `IF(x = 0, FALSE, DIV(10, x) IN (SELECT y FROM u))` の中の、`DIV(10, x) IN (SELECT y FROM u)`。 -/
inductive Apart : Expr → Expr → Prop
  | sub {t k ps i s} : Apart (.subquery t k ps i s) (.subquery t k ps i s)
  | operand {t k ps a s p} : Compares k → Apart a p → Apart (.subquery t k ps (some a) s) p
  | extern {f t as} : M.apart f → Apart (.call f t as) (.call f t as)
  | call {f t as a p} : a ∈ valueArgs as → Apart a p → Apart (.call f t as) p
  | inside {f t as is} : M.inside f is → Apart (.call f t as) (insideCall f t is as)
  | cast {t a s p} : Apart a p → Apart (.cast t a s) p
  | makeStruct {t as a p} : a ∈ as → Apart a p → Apart (.makeStruct t as) p
  | getField {t a i p} : Apart a p → Apart (.getField t a i) p
  | withExpr {t vs a b p} : Apart b p → Apart (.withExpr t vs a b) p

mutual

/-- 意味: 外側の行 `o` と行 `r` の下で、式の評価に許される結果（値かエラー）。 -/
inductive Expr.Ev : Ctx → Asn → Asn → Expr → Except Err Value → Prop
  | lit {x o r t l e f v} : l.value? = some v → Expr.Ev x o r (.lit t l e f) (.ok v)
  | col {x o r c v} : r c.id = some v → Expr.Ev x o r (.col c false) (.ok v)
  | outer {x o r c v} : o c.id = some v → Expr.Ev x o r (.col c true) (.ok v)
  /-- An ordinary function: all arguments, then the function. -/
  | call {x o r f t as vs res} : f.name ∉ lazyNames → Exprs.Ev x o r (valueArgs as) (.ok vs) →
      M.scalar f (as.filterMap partOf) t vs res →
      Expr.Ev x o r (.call f t as) res
  | callErr {x o r f t as e} : f.name ∉ lazyNames → Exprs.Ev x o r (valueArgs as) (.error e) →
      Expr.Ev x o r (.call f t as) (.error e)
  /-- A function defined by others, on the outcomes of all arguments. -/
  | callForm {x o r f t as rs res} : f.name ∉ lazyNames → Operands.Ev x o r (valueArgs as) rs →
      M.form f (as.filterMap partOf) rs res → Expr.Ev x o r (.call f t as) res
  /-- AND and OR on the outcomes of all operands. -/
  | conn {x o r f t as rs res abs} : (isAnd f ∧ abs = false) ∨ (isOr f ∧ abs = true) →
      Operands.Ev x o r as rs → Core.OutN abs rs res → Expr.Ev x o r (.call f t as) res
  /-- An operand that is no BOOL: not possible in SQL the analyzer accepts, but said here, so that no form is left without an outcome. -/
  | connBad {x o r f t as rs v} : isAnd f ∨ isOr f → Operands.Ev x o r as rs → .ok v ∈ rs → v.isBoolish = false →
      Expr.Ev x o r (.call f t as) (.error .typeMismatch)
  | ifTrue {x o r f t c a b res} : f.name = "GoogleSQL:if" → Expr.Ev x o r c (.ok (some (.bool true))) →
      Expr.Ev x o r a res → Expr.Ev x o r (.call f t [c, a, b]) res
  | ifElse {x o r f t c a b v res} : f.name = "GoogleSQL:if" → Expr.Ev x o r c (.ok v) →
      v ≠ some (.bool true) → Expr.Ev x o r b res → Expr.Ev x o r (.call f t [c, a, b]) res
  | ifErr {x o r f t c a b e} : f.name = "GoogleSQL:if" → Expr.Ev x o r c (.error e) →
      Expr.Ev x o r (.call f t [c, a, b]) (.error e)
  /-- A condition that is no BOOL: as for `connBad`. -/
  | ifBad {x o r f t c a b v} : f.name = "GoogleSQL:if" → Expr.Ev x o r c (.ok v) → v.isBoolish = false →
      Expr.Ev x o r (.call f t [c, a, b]) (.error .typeMismatch)
  /-- COALESCE and IFNULL: the first operand that is not NULL; the later ones are not evaluated. -/
  | first {x o r f t as res} : f.name = "GoogleSQL:coalesce" ∨ f.name = "GoogleSQL:ifnull" →
      FirstNonNull.Ev x o r as res → Expr.Ev x o r (.call f t as) res
  | caseNo {x o r f t as res} : f.name = "GoogleSQL:$case_no_value" →
      Case.Ev x o r (some (.bool true)) as res → Expr.Ev x o r (.call f t as) res
  | caseWith {x o r f t a as v res} : f.name = "GoogleSQL:$case_with_value" → Expr.Ev x o r a (.ok v) →
      Case.Ev x o r v as res → Expr.Ev x o r (.call f t (a :: as)) res
  | caseErr {x o r f t a as e} : f.name = "GoogleSQL:$case_with_value" → Expr.Ev x o r a (.error e) →
      Expr.Ev x o r (.call f t (a :: as)) (.error e)
  /-- **None of these forms protects a subquery or an external call**: it is computed apart from the expression around it, and may
  fail on a row for which that expression does not need it. On BigQuery `IF(x = 0, FALSE, DIV(10, x) IN (SELECT …))` was seen to fail
  for `x = 0`, and so were EXISTS, ARRAY, CASE, COALESCE and OR; that some other forms succeeded promises nothing. -/
  | early {x o r f t as a p e} : f.name ∈ lazyNames → a ∈ valueArgs as → Apart M a p → Expr.Ev x o r p (.error e) →
      Expr.Ev x o r (.call f t as) (.error e)
  | cast {x o r t a s v res} : Expr.Ev x o r a (.ok v) → M.cast a.type t s v res →
      Expr.Ev x o r (.cast t a s) res
  /-- SAFE_CAST hides an error of the conversion, not one of its operand. -/
  | castErr {x o r t a s e} : Expr.Ev x o r a (.error e) → Expr.Ev x o r (.cast t a s) (.error e)
  /-- Also for the range variable of the optional side of an outer join: a STRUCT of NULLs, not NULL (observed; the documentation says nothing). -/
  | makeStruct {x o r t as vs} : Exprs.Ev x o r as (.ok vs) →
      Expr.Ev x o r (.makeStruct t as) (.ok (some (.struct vs)))
  | makeErr {x o r t as e} : Exprs.Ev x o r as (.error e) → Expr.Ev x o r (.makeStruct t as) (.error e)
  | getField {x o r t a i xs v} : Expr.Ev x o r a (.ok (some (.struct xs))) → xs[i]? = some v →
      Expr.Ev x o r (.getField t a i) (.ok v)
  | getNull {x o r t a i} : Expr.Ev x o r a (.ok none) → Expr.Ev x o r (.getField t a i) (.ok none)
  /-- No STRUCT, or one without that field: as for `connBad`. -/
  | getBad {x o r t a i d} : Expr.Ev x o r a (.ok (some d)) → (∀ xs, d = .struct xs → xs[i]? = none) →
      Expr.Ev x o r (.getField t a i) (.error .typeMismatch)
  | getErr {x o r t a i e} : Expr.Ev x o r a (.error e) → Expr.Ev x o r (.getField t a i) (.error e)
  /-- `WITH(…)` means the expression the reader wrote for it (`withBody`); `With.Ev` states the meaning by itself. -/
  | withExpr {x o r t vs a b res} : Expr.Ev x o r b res → Expr.Ev x o r (.withExpr t vs a b) res
  /-- The subquery sees the columns handed to it, and no other of the rows around it. -/
  | exists {x o r t ps s l p} : Params o r ps p → Scan.Ev x p s (.ok l) →
      Expr.Ev x o r (.subquery t "EXISTS" ps none s) (.ok (some (.bool !l.isEmpty)))
  | scalarNone {x o r t ps s p} : Params o r ps p → Scan.Ev x p s (.ok []) →
      Expr.Ev x o r (.subquery t "SCALAR" ps none s) (.ok none)
  | scalarOne {x o r t ps s p a v} : Params o r ps p → Scan.Ev x p s (.ok [a]) →
      a.vals s.head.ids = some [v] → Expr.Ev x o r (.subquery t "SCALAR" ps none s) (.ok v)
  | scalarMany {x o r t ps s p a b l} : Params o r ps p → Scan.Ev x p s (.ok (a :: b :: l)) →
      Expr.Ev x o r (.subquery t "SCALAR" ps none s) (.error .manyRows)
  | array {x o r t ps s p l vs} : Params o r ps p → Scan.Ev x p s (.ok l) →
      l.mapM (Asn.vals · s.head.ids) = some (vs.map fun v => [v]) →
      Expr.Ev x o r (.subquery t "ARRAY" ps none s) (.ok (some (.arr vs)))
  /-- More rows than INT64 can count: a limit of the execution environment, as for the aggregate functions. -/
  | arrayMany {x o r t ps s p l} : Params o r ps p → Scan.Ev x p s (.ok l) → ¬ Core.InInt64 l.length →
      Expr.Ev x o r (.subquery t "ARRAY" ps none s) (.error (.size .length))
  | in {x o r t k ps a s p l v vs} : Compares k → Expr.Ev x o r a (.ok v) → Params o r ps p → Scan.Ev x p s (.ok l) →
      l.mapM (Asn.vals · s.head.ids) = some (vs.map fun v => [v]) →
      Expr.Ev x o r (.subquery t k ps (some a) s) (.ok (inValue v vs))
  /-- With no row to compare with, the operand need not be evaluated. -/
  | inNone {x o r t k ps a s p e} : Compares k → Expr.Ev x o r a (.error e) → Params o r ps p → Scan.Ev x p s (.ok []) →
      Expr.Ev x o r (.subquery t k ps (some a) s) (.ok (some (.bool false)))
  | inErr {x o r t k ps a s e} : Compares k → Expr.Ev x o r a (.error e) →
      Expr.Ev x o r (.subquery t k ps (some a) s) (.error e)
  | subErr {x o r t k ps i s p e} : Params o r ps p → Scan.Ev x p s (.error e) →
      Expr.Ev x o r (.subquery t k ps i s) (.error e)

/-- 意味: 式の並びの値の並び。どれかがエラーなら、そのエラー。 -/
inductive Exprs.Ev : Ctx → Asn → Asn → List Expr → Except Err (List Value) → Prop
  | nil {x o r} : Exprs.Ev x o r [] (.ok [])
  | cons {x o r a as v vs} : Expr.Ev x o r a (.ok v) → Exprs.Ev x o r as (.ok vs) →
      Exprs.Ev x o r (a :: as) (.ok (v :: vs))
  | err {x o r as a e} : a ∈ as → Expr.Ev x o r a (.error e) → Exprs.Ev x o r as (.error e)

/-- The outcomes of the operands of AND and OR, each on its own. -/
inductive Operands.Ev : Ctx → Asn → Asn → List Expr → List (Except Err Value) → Prop
  | nil {x o r} : Operands.Ev x o r [] []
  | cons {x o r a as v vs} : Expr.Ev x o r a v → Operands.Ev x o r as vs → Operands.Ev x o r (a :: as) (v :: vs)

/-- 意味: 最初の、NULL でない値。 -/
inductive FirstNonNull.Ev : Ctx → Asn → Asn → List Expr → Except Err Value → Prop
  | nil {x o r} : FirstNonNull.Ev x o r [] (.ok none)
  | found {x o r a as d} : Expr.Ev x o r a (.ok (some d)) → FirstNonNull.Ev x o r (a :: as) (.ok (some d))
  | next {x o r a as res} : Expr.Ev x o r a (.ok none) → FirstNonNull.Ev x o r as res →
      FirstNonNull.Ev x o r (a :: as) res
  | err {x o r a as e} : Expr.Ev x o r a (.error e) → FirstNonNull.Ev x o r (a :: as) (.error e)

/-- 意味: CASE の枝。比べる値 `v`（値の無い CASE では TRUE）と等しい最初の WHEN の値。引数は、WHEN と
THEN が交互に並び、最後が ELSE。 -/
inductive Case.Ev : Ctx → Asn → Asn → Value → List Expr → Except Err Value → Prop
  | else {x o r v a res} : Expr.Ev x o r a res → Case.Ev x o r v [a] res
  | hit {x o r v w a rest u res} : Expr.Ev x o r w (.ok u) → sameValue v u = true → Expr.Ev x o r a res →
      Case.Ev x o r v (w :: a :: rest) res
  | miss {x o r v w a rest u res} : Expr.Ev x o r w (.ok u) → sameValue v u = false → Case.Ev x o r v rest res →
      Case.Ev x o r v (w :: a :: rest) res
  | err {x o r v w a rest e} : Expr.Ev x o r w (.error e) → Case.Ev x o r v (w :: a :: rest) (.error e)
  /-- Two values that cannot be compared: as for `connBad`. -/
  | bad {x o r v w a rest u e} : Expr.Ev x o r w (.ok u) → Core.equal [v, u] = .error e →
      Case.Ev x o r v (w :: a :: rest) (.error e)

/-- 意味: 行ごとに計算した列を足す。 -/
inductive Computed.Ev : Ctx → Asn → List (Col × Expr) → List Asn → Except Err (List Asn) → Prop
  | nil {x o cs} : Computed.Ev x o cs [] (.ok [])
  | cons {x o cs r rs vs l} : Exprs.Ev x o r (cs.map (·.2)) (.ok vs) → Computed.Ev x o cs rs (.ok l) →
      Computed.Ev x o cs (r :: rs) (.ok (r.with (.of (cs.map (·.1.id)) vs) :: l))
  | err {x o cs rs r e} : r ∈ rs → Exprs.Ev x o r (cs.map (·.2)) (.error e) → Computed.Ev x o cs rs (.error e)

/-- 意味: 条件が TRUE になる行だけを、順に残す。FALSE と NULL の行は落とす。条件が無ければすべて残す。 -/
inductive Keep.Ev : Ctx → Asn → Option Expr → List Asn → Except Err (List Asn) → Prop
  | all {x o l} : Keep.Ev x o none l (.ok l)
  | nil {x o p} : Keep.Ev x o (some p) [] (.ok [])
  | yes {x o p r rs l} : Expr.Ev x o r p (.ok (some (.bool true))) → Keep.Ev x o (some p) rs (.ok l) →
      Keep.Ev x o (some p) (r :: rs) (.ok (r :: l))
  | no {x o p r rs l v} : Expr.Ev x o r p (.ok v) → v ≠ some (.bool true) → Keep.Ev x o (some p) rs (.ok l) →
      Keep.Ev x o (some p) (r :: rs) (.ok l)
  | err {x o p r rs e} : r ∈ rs → Expr.Ev x o r p (.error e) → Keep.Ev x o (some p) rs (.error e)

/-- The values of the arguments of a function on each of the rows. -/
inductive ArgRows.Ev : Ctx → Asn → List Expr → List Asn → Except Err (List (List Value)) → Prop
  | nil {x o as} : ArgRows.Ev x o as [] (.ok [])
  | cons {x o as r rs v vs} : Exprs.Ev x o r as (.ok v) → ArgRows.Ev x o as rs (.ok vs) →
      ArgRows.Ev x o as (r :: rs) (.ok (v :: vs))
  | err {x o as r rs e} : r ∈ rs → Exprs.Ev x o r as (.error e) → ArgRows.Ev x o as rs (.error e)

/-- 意味: 1 つのグループの行に対する集約関数の値。行ごとに引数と `HAVING`・`ORDER BY` の式を計算し、読む行の並びに関数を適用する（`Called`）。 -/
inductive Agg.Ev : Ctx → Asn → Agg → List Asn → Except Err Value → Prop
  | mk {x o f t as d n hv is l rows vs res} : ArgRows.Ev x o as rows (.ok vs) →
      Called M f t as.length d n hv is l vs res → Agg.Ev x o (.mk f t as d n hv is l) rows res
  | err {x o f t as d n hv is l rows e} : ArgRows.Ev x o as rows (.error e) →
      Agg.Ev x o (.mk f t as d n hv is l) rows (.error e)

/-- 意味: 1 つのグループの、集約の列の値の並び。 -/
inductive Aggs.Ev : Ctx → Asn → List (Col × Agg) → List Asn → Except Err (List Value) → Prop
  | nil {x o rows} : Aggs.Ev x o [] rows (.ok [])
  | cons {x o c a as rows v vs} : Agg.Ev x o a rows (.ok v) → Aggs.Ev x o as rows (.ok vs) →
      Aggs.Ev x o ((c, a) :: as) rows (.ok (v :: vs))
  | err {x o as c a rows e} : (c, a) ∈ as → Agg.Ev x o a rows (.error e) → Aggs.Ev x o as rows (.error e)

/-- 意味: グループごとに 1 行。`keyed` は、行と、その行のキーの値の並び。`ks` は、処理するキー。 -/
inductive Groups.Ev : Ctx → Asn → List ColId → List (Col × Agg) → (keyed : List (Asn × List Value)) →
    (ks : List (List Value)) → Except Err (List Asn) → Prop
  | nil {x o cs as rows} : Groups.Ev x o cs as rows [] (.ok [])
  | cons {x o cs as rows k ks vs l} :
      Aggs.Ev x o as ((rows.filter fun r => r.2 = k).map (·.1)) (.ok vs) → Groups.Ev x o cs as rows ks (.ok l) →
      Groups.Ev x o cs as rows (k :: ks) (.ok ((Asn.of cs k).with (.of (as.map (·.1.id)) vs) :: l))
  | err {x o cs as rows k ks e} : k ∈ ks →
      Aggs.Ev x o as ((rows.filter fun r => r.2 = k).map (·.1)) (.error e) →
      Groups.Ev x o cs as rows ks (.error e)

/-- 意味: 並んだ 1 つの区画に対する、窓関数の行ごとの値。外部の関数は、区画に対して 1 度に答える。番号付けや前後の行の関数は、行ごとに、その行の
場所から決まる。集約関数は、行ごとに、その範囲の行を集約する。結果が 1 つに決まらない関数では、行ごとに別の値になりうる。 -/
inductive Win.Ev : Ctx → Asn → List OrderItem → Win → List Asn → Except Err (List Value) → Prop
  | whole {x o is f t as n part vs res} : ArgRows.Ev x o as part (.ok vs) → M.win f t vs res →
      Win.Ev x o is (.mk f t as false n none) part res
  | place {x o is f t as n fr part vs out} {g : Option Core.Frame} : ArgRows.Ev x o as part (.ok vs) → FrameRead is fr g → out.length = part.length →
      (∀ i v, out[i]? = some v → ∃ s, SpotAt o is part vs g i s ∧ M.pos f t n s (.ok v)) →
      Win.Ev x o is (.mk f t as false n fr) part (.ok out)
  | placeErr {x o is f t as n fr part vs i} {g : Option Core.Frame} {s err} : ArgRows.Ev x o as part (.ok vs) → FrameRead is fr g → i < part.length →
      SpotAt o is part vs g i s → M.pos f t n s (.error err) →
      Win.Ev x o is (.mk f t as false n fr) part (.error err)
  | frame {x o is f t as d n fr part vs out} {g : Core.Frame} : ArgRows.Ev x o as part (.ok vs) → windowFrame is fr = some g → out.length = part.length →
      (∀ i v, out[i]? = some v → ∃ (idx : List Nat) (used : List (List Value)), Lists idx (InFrame o is part g i) ∧
        ReadBy d n (idx.filterMap (vs[·]?)) used ∧ M.agg f t used (.ok v)) →
      Win.Ev x o is (.mk f t as d n (some fr)) part (.ok out)
  | frameErr {x o is f t as d n fr part vs i} {g : Core.Frame} {idx : List Nat} {used : List (List Value)} {err} : ArgRows.Ev x o as part (.ok vs) →
      windowFrame is fr = some g → i < part.length → Lists idx (InFrame o is part g i) →
      ReadBy d n (idx.filterMap (vs[·]?)) used → M.agg f t used (.error err) →
      Win.Ev x o is (.mk f t as d n (some fr)) part (.error err)
  | err {x o is f t as d n fr part e} : ArgRows.Ev x o as part (.error e) →
      Win.Ev x o is (.mk f t as d n fr) part (.error e)

/-- 意味: 1 つの窓関数の列を、すべての行に足す。`parts` は、区画に分けて、それぞれを並べたもの。 -/
inductive Parts.Ev : Ctx → Asn → List OrderItem → Col × Win → (parts : List (List Asn)) →
    Except Err (List Asn) → Prop
  | nil {x o is w} : Parts.Ev x o is w [] (.ok [])
  | cons {x o is c w p ps vs l} : Win.Ev x o is w p (.ok vs) → Parts.Ev x o is (c, w) ps (.ok l) →
      Parts.Ev x o is (c, w) (p :: ps) (.ok (List.zipWith (fun r v => r.with (.of [c.id] [v])) p vs ++ l))
  | err {x o is c w p ps e} : p ∈ ps → Win.Ev x o is w p (.error e) → Parts.Ev x o is (c, w) ps (.error e)

/-- 意味: 窓関数の列を、組の並びの順に足していく。関数ごとに、同順位の行の並びは別に決まってよい。 -/
inductive Wins.Ev : Ctx → Asn → List (List (Col × Bool) × List OrderItem × Col × Win) → List Asn →
    Except Err (List Asn) → Prop
  | nil {x o l} : Wins.Ev x o [] l (.ok l)
  | cons {x o p is w ws l parts l' res} : Partitioned o p is l parts → Parts.Ev x o is w parts (.ok l') →
      Wins.Ev x o ws l' res → Wins.Ev x o ((p, is, w) :: ws) l res
  | err {x o p is w ws l parts e} : Partitioned o p is l parts → Parts.Ev x o is w parts (.error e) →
      Wins.Ev x o ((p, is, w) :: ws) l (.error e)

/-- 意味: 配列の展開。入力の行ごとに、要素と位置（0 から）の列を足し、条件に合うものを残す。1 つも
残らない行は、`outer` のとき NULL を足して残す。NULL の配列は、空の配列と同じ。 -/
inductive Unnest.Ev : Ctx → Asn → Expr → List ColId → Option Expr → Bool → List Asn →
    Except Err (List Asn) → Prop
  | nil {x o a cs on out} : Unnest.Ev x o a cs on out [] (.ok [])
  | cons {x o a cs on out r rs v kept l} : Expr.Ev x o r a (.ok v) →
      Keep.Ev x o on ((elements v).zipIdx.map fun e => r.with (.of cs [e.1, Value.int e.2])) (.ok kept) →
      Unnest.Ev x o a cs on out rs (.ok l) →
      Unnest.Ev x o a cs on out (r :: rs) (.ok
        ((if kept.isEmpty && out then [r.with (.of cs [none, none])] else kept) ++ l))
  | err {x o a cs on out r rs e} : r ∈ rs → Expr.Ev x o r a (.error e) →
      Unnest.Ev x o a cs on out rs (.error e)
  | onErr {x o a cs on out r rs v e} : r ∈ rs → Expr.Ev x o r a (.ok v) →
      Keep.Ev x o on ((elements v).zipIdx.map fun e => r.with (.of cs [e.1, Value.int e.2])) (.error e) →
      Unnest.Ev x o a cs on out rs (.error e)

/-- 意味: 結合。左の行ごとに、条件に合う右の行との組。`k` は、相手の無い左の行を、NULL の行 `n` と組に
して残すか。結果の 2 つ目は、左の行ごとの、右の各行が条件に合ったかどうかの並び。 -/
inductive Pairs.Ev : Ctx → Asn → Option Expr → (k : Bool) → (n : Asn) → List Asn → (right : List Asn) →
    Except Err (List Asn × List (List Bool)) → Prop
  | nil {x o on k n rs} : Pairs.Ev x o on k n [] rs (.ok ([], []))
  | cons {x o on k n a as rs bs l hits} : OnEach.Ev x o on a rs (.ok bs) →
      Pairs.Ev x o on k n as rs (.ok (l, hits)) →
      Pairs.Ev x o on k n (a :: as) rs (.ok
        ((if bs.any id then ((rs.zip bs).filter (·.2)).map fun b => a.with b.1
          else if k then [a.with n] else []) ++ l, bs :: hits))
  | err {x o on k n as rs a e} : a ∈ as → OnEach.Ev x o on a rs (.error e) →
      Pairs.Ev x o on k n as rs (.error e)

/-- 意味: 左の 1 行と右の各行の組で、条件が TRUE か。条件が無ければ、どの組も合う。 -/
inductive OnEach.Ev : Ctx → Asn → Option Expr → Asn → List Asn → Except Err (List Bool) → Prop
  | cross {x o a rs} : OnEach.Ev x o none a rs (.ok (rs.map fun _ => true))
  | nil {x o p a} : OnEach.Ev x o (some p) a [] (.ok [])
  | cons {x o p a b rs v bs} : Expr.Ev x o (a.with b) p (.ok v) → OnEach.Ev x o (some p) a rs (.ok bs) →
      OnEach.Ev x o (some p) a (b :: rs) (.ok (decide (v = some (.bool true)) :: bs))
  | err {x o p a b rs e} : b ∈ rs → Expr.Ev x o (a.with b) p (.error e) →
      OnEach.Ev x o (some p) a rs (.error e)

/-- 意味: 集合演算の入力。それぞれの行の、並べて渡す列の値の並びを、全部つなげたもの。 -/
inductive Inputs.Ev : Ctx → Asn → List (Scan × List Col) → Except Err (List (List Value)) → Prop
  | nil {x o} : Inputs.Ev x o [] (.ok [])
  | cons {x o s cs rest l vs l'} : Scan.Ev x o s (.ok l) → l.mapM (Asn.vals · ((kept cs).map (·.id))) = some vs →
      Inputs.Ev x o rest (.ok l') → Inputs.Ev x o ((s, cs) :: rest) (.ok (vs ++ l'))
  | err {x o is s cs e} : (s, cs) ∈ is → Scan.Ev x o s (.error e) → Inputs.Ev x o is (.error e)

/-- 意味: `WITH RECURSIVE … UNION ALL` の繰り返し。`f` は残りの回数、`seen` はそれまでに得たすべての行、`new` は直前の回で得た行。毎回、`new` だけを
自分自身の名前の中身として問い合わせを評価し、行が得られなくなったら `seen` が結果になる。上限の回数を終えても行が得られているときは、必ず
エラーになる。文書は「500 回」が何回目の終わりを指すかを述べないので、残りが 2 回以下になってまだ行があるときから、エラーを許す。 -/
inductive Rounds.Ev : Ctx → Asn → List (Scan × List Col) → Nat → List (List Value) → List (List Value) → Except Err (List (List Value)) → Prop
  | done {x o st f seen} : Rounds.Ev x o st f seen [] (.ok seen)
  | next {x o st f seen new vs res} : new ≠ [] → Inputs.Ev (x.bind new) o st (.ok vs) → Rounds.Ev x o st f (seen ++ vs) vs res →
      Rounds.Ev x o st (f + 1) seen new res
  | err {x o st f seen new e} : new ≠ [] → Inputs.Ev (x.bind new) o st (.error e) → Rounds.Ev x o st (f + 1) seen new (.error e)
  | limit {x o st f seen new} : new ≠ [] → f ≤ 2 → Rounds.Ev x o st f seen new (.error .iterations)

/-- 意味: テーブル関数の引数の値の並び。 -/
inductive TvfArgs.Ev : Ctx → Asn → List TvfArg → Except Err (List ArgVal) → Prop
  | nil {x o} : TvfArgs.Ev x o [] (.ok [])
  | scalar {x o e as v vs} : Expr.Ev x o .empty e (.ok v) → TvfArgs.Ev x o as (.ok vs) →
      TvfArgs.Ev x o (.scalar e :: as) (.ok (.scalar v :: vs))
  /-- A table has no order: the function may meet the rows in any. -/
  | relation {x o s cs as l rows₀ rows vs} : Scan.Ev x o s (.ok l) →
      l.mapM (Asn.vals · (cs.map (·.id))) = some rows₀ → rows.Perm rows₀ → TvfArgs.Ev x o as (.ok vs) →
      TvfArgs.Ev x o (.relation s cs :: as) (.ok (.relation rows :: vs))
  | model {x o n i as vs} : TvfArgs.Ev x o as (.ok vs) → TvfArgs.Ev x o (.model n i :: as) (.ok (.model n i :: vs))
  | scalarErr {x o as e err} : .scalar e ∈ as → Expr.Ev x o .empty e (.error err) →
      TvfArgs.Ev x o as (.error err)
  | relationErr {x o as s cs err} : .relation s cs ∈ as → Scan.Ev x o s (.error err) →
      TvfArgs.Ev x o as (.error err)

/-- 意味: 外側の行 `o` の下で、走査に許される結果（行の並びかエラー）。 -/
inductive Scan.Ev : Ctx → Asn → Scan → Except Err (List Asn) → Prop
  | singleRow {x o h} : Scan.Ev x o (.singleRow h) (.ok [.empty])
  /-- The columns of the scan are the declared columns at `is`. -/
  | table {x o h n a is t l rows} : x.tables n (.ok t) → t.mapM (fun r => (h.at is).mapM r) = some rows →
      l.Perm (rows.map (Asn.of h.ids)) → Scan.Ev x o (.table h n a is) (.ok l)
  | tableErr {x o h n a is e} : x.tables n (.error e) → Scan.Ev x o (.table h n a is) (.error e)
  | filter {x o h i p l k l'} : Scan.Ev x o i (.ok l) → Keep.Ev x o (some p) l (.ok k) → Delivered h k l' →
      Scan.Ev x o (.filter h i p) (.ok l')
  | filterErr {x o h i p l e} : Scan.Ev x o i (.ok l) → Keep.Ev x o (some p) l (.error e) →
      Scan.Ev x o (.filter h i p) (.error e)
  | project {x o h cs i l k l'} : Scan.Ev x o i (.ok l) → Computed.Ev x o cs l (.ok k) → Delivered h k l' →
      Scan.Ev x o (.project h cs i) (.ok l')
  | projectErr {x o h cs i l e} : Scan.Ev x o i (.ok l) → Computed.Ev x o cs l (.error e) →
      Scan.Ev x o (.project h cs i) (.error e)
  /-- Rows of a side without a partner are kept, filled with NULL, by an outer join of that side. -/
  | join {x o h k l r on u ls rs ps hits l'} : k ∈ ["INNER", "LEFT", "RIGHT", "FULL"] →
      Scan.Ev x o l (.ok ls) → Scan.Ev x o r (.ok rs) →
      Pairs.Ev x o on (k = "LEFT" ∨ k = "FULL") (nullRow r.head) ls rs (.ok (ps, hits)) →
      Delivered h (ps ++ if k = "RIGHT" ∨ k = "FULL" then
        (rs.zipIdx.filter fun b => hits.all fun bs => bs[b.2]? != some true).map
          fun b => (nullRow l.head).with b.1
        else []) l' →
      Scan.Ev x o (.join h k l r on u) (.ok l')
  | joinErr {x o h k l r on u ls rs e} : Scan.Ev x o l (.ok ls) → Scan.Ev x o r (.ok rs) →
      Pairs.Ev x o on (k = "LEFT" ∨ k = "FULL") (nullRow r.head) ls rs (.error e) →
      Scan.Ev x o (.join h k l r on u) (.error e)
  /-- One row per different key; NULL is a key like any other. Without keys exactly one row. -/
  | aggregate {x o h i keys as l kv ks g l'} : Scan.Ev x o i (.ok l) →
      ArgRows.Ev x o (keys.map (·.2)) l (.ok kv) →
      (if keys = [] then ks = [[]] else ks.Nodup ∧ ∀ k, k ∈ ks ↔ k ∈ kv) →
      Groups.Ev x o (keys.map (·.1.id)) as (l.zip kv) ks (.ok g) → Delivered h g l' →
      Scan.Ev x o (.aggregate h i keys as) (.ok l')
  | keyErr {x o h i keys as l e} : Scan.Ev x o i (.ok l) → ArgRows.Ev x o (keys.map (·.2)) l (.error e) →
      Scan.Ev x o (.aggregate h i keys as) (.error e)
  | aggErr {x o h i keys as l kv ks e} : Scan.Ev x o i (.ok l) →
      ArgRows.Ev x o (keys.map (·.2)) l (.ok kv) →
      (if keys = [] then ks = [[]] else ks.Nodup ∧ ∀ k, k ∈ ks ↔ k ∈ kv) →
      Groups.Ev x o (keys.map (·.1.id)) as (l.zip kv) ks (.error e) →
      Scan.Ev x o (.aggregate h i keys as) (.error e)
  | analytic {x o h i gs l k l'} : Scan.Ev x o i (.ok l) → Wins.Ev x o (gs.flatMap WinGroup.flat) l (.ok k) →
      Delivered h k l' → Scan.Ev x o (.analytic h i gs) (.ok l')
  | analyticErr {x o h i gs l e} : Scan.Ev x o i (.ok l) →
      Wins.Ev x o (gs.flatMap WinGroup.flat) l (.error e) → Scan.Ev x o (.analytic h i gs) (.error e)
  /-- The columns of the inputs correspond by position. -/
  | unionAll {x o h is vs l} : Inputs.Ev x o is (.ok vs) → l.Perm (vs.map (Asn.of h.ids)) →
      Scan.Ev x o (.setOp h "UNION_ALL" is) (.ok l)
  | unionDistinct {x o h is vs} {ds : List (List Value)} : Inputs.Ev x o is (.ok vs) → ds.Nodup → (∀ v, v ∈ ds ↔ v ∈ vs) →
      Scan.Ev x o (.setOp h "UNION_DISTINCT" is) (.ok (ds.map (Asn.of h.ids)))
  /-- INTERSECT and EXCEPT: the rows of every input on its own. -/
  | setRows {x o h k is} {vss ds : List (List _)} : vss.length = is.length →
      (∀ (j : Nat) i vs, is[j]? = some i → vss[j]? = some vs → Inputs.Ev x o [i] (.ok vs)) → SetRows k vss ds →
      Scan.Ev x o (.setOp h k is) (.ok (ds.map (Asn.of h.ids)))
  | unionErr {x o h k is e} : Inputs.Ev x o is (.error e) → Scan.Ev x o (.setOp h k is) (.error e)
  | array {x o h i a c off on out l k l'} : InputOf.Ev x o i (.ok l) →
      Unnest.Ev x o a (c.id :: (off.map (·.id)).toList) on out l (.ok k) → Delivered h k l' →
      Scan.Ev x o (.array h i [a] [c] off on out) (.ok l')
  | arrayErr {x o h i a c off on out l e} : InputOf.Ev x o i (.ok l) →
      Unnest.Ev x o a (c.id :: (off.map (·.id)).toList) on out l (.error e) →
      Scan.Ev x o (.array h i [a] [c] off on out) (.error e)
  /-- A name of WITH stands for its query; every reference may evaluate it anew. The order of the
  rows says something only where the analyzer calls the scan itself ordered. -/
  | withs {x o h es q l l'} : Scan.Ev (x.addAll o es) o q (.ok l) → (if h.ordered then l' = l else l'.Perm l) →
      Scan.Ev x o (.withs h es q) (.ok l')
  /-- GROUPING SETS, ROLLUP and CUBE mean the union the reader wrote for them (`groupingBody`). -/
  | grouping {x o h i ks as gs cs b l l'} : Scan.Ev x o b (.ok l) → (if h.ordered then l' = l else l'.Perm l) →
      Scan.Ev x o (.grouping h i ks as gs cs b) (.ok l')
  | groupingErr {x o h i ks as gs cs b e} : Scan.Ev x o b (.error e) → Scan.Ev x o (.grouping h i ks as gs cs b) (.error e)
  /-- The body the reader wrote (`Tree.Keys`, `Tree.ArrayOn`). -/
  | keyed {x o h s b l l'} : Scan.Ev x o b (.ok l) → (if h.ordered then l' = l else l'.Perm l) → Scan.Ev x o (.keyed h s b) (.ok l')
  | keyedErr {x o h s b e} : Scan.Ev x o b (.error e) → Scan.Ev x o (.keyed h s b) (.error e)
  | withsErr {x o h es q e} : Scan.Ev (x.addAll o es) o q (.error e) → Scan.Ev x o (.withs h es q) (.error e)
  | withRef {x o h n s o' x' l vs l'} : x.withs.lookup n = some (s, o', x') → Scan.Ev x' o' s (.ok l) →
      l.mapM (Asn.vals · s.head.ids) = some vs → l'.Perm (vs.map (Asn.of h.ids)) →
      Scan.Ev x o (.withRef h n) (.ok l')
  | withErr {x o h n s o' x' e} : x.withs.lookup n = some (s, o', x') → Scan.Ev x' o' s (.error e) →
      Scan.Ev x o (.withRef h n) (.error e)
  /-- `WITH RECURSIVE`: first the base, then the recursive part again and again on the rows of the iteration before. The working table
  holds the rows by the positions of the columns. -/
  | recursive {x o h b st vs r l} : Inputs.Ev x o b (.ok vs) → Rounds.Ev x o st Core.iterationLimit vs vs (.ok r) →
      l.Perm (r.map (Asn.of h.ids)) → Scan.Ev x o (.recursive h b st) (.ok l)
  | recursiveBaseErr {x o h b st e} : Inputs.Ev x o b (.error e) → Scan.Ev x o (.recursive h b st) (.error e)
  | recursiveErr {x o h b st vs e} : Inputs.Ev x o b (.ok vs) → Rounds.Ev x o st Core.iterationLimit vs vs (.error e) →
      Scan.Ev x o (.recursive h b st) (.error e)
  /-- Inside the recursive part the name reads the working table, like a table with these columns. -/
  | recursiveRef {x o h res} : Scan.Ev x o (.table h Core.workName "" (List.range h.all.length)) res → Scan.Ev x o (.recursiveRef h) res
  /-- `is`: which columns of the function's output the scan passes on. -/
  | tvf {x o h n a rs out as is sig vs t rows l} : TvfArgs.Ev x o as (.ok vs) → M.tvf n sig rs vs (.ok t) →
      (∀ r ∈ t, r.length = out.length) → t.mapM (fun r => is.mapM (r[·]?)) = some rows →
      l.Perm (rows.map (Asn.of h.ids)) → Scan.Ev x o (.tvf h n a rs out as is sig) (.ok l)
  | tvfErr {x o h n a rs out as is sig vs e} : TvfArgs.Ev x o as (.ok vs) → M.tvf n sig rs vs (.error e) →
      Scan.Ev x o (.tvf h n a rs out as is sig) (.error e)
  | tvfArgErr {x o h n a rs out as is sig e} : TvfArgs.Ev x o as (.error e) →
      Scan.Ev x o (.tvf h n a rs out as is sig) (.error e)
  /-- PIVOT: a grouping by the keys. Each column holds an aggregate of the rows of the group that match its value. -/
  | pivot {x o h i ks calls t vs cs as res} : pivotAggs calls t vs cs = some as → Scan.Ev x o (.aggregate h i ks as) res →
      Scan.Ev x o (.pivot h i ks calls t vs cs) res
  | unpivot {x o h i vs c ls as ps n k l rows l'} : ls.mapM litOf? = some l → ls.length = as.length → (∀ a ∈ as, a.length = vs.length) →
      Scan.Ev x o (passedOn i ps) (.ok k) →
      k.mapM (unpivoted (vs.map (·.id)) c.id n ((as.map fun a => a.map (·.id)).zip l)) = some rows → Delivered h rows.flatten l' →
      Scan.Ev x o (.unpivot h i vs c ls as ps n) (.ok l')
  | unpivotErr {x o h i vs c ls as ps n e} : Scan.Ev x o (passedOn i ps) (.error e) → Scan.Ev x o (.unpivot h i vs c ls as ps n) (.error e)
  /-- TABLESAMPLE: any of the rows. Which rows are taken, and how many, depends on how the table is stored. -/
  | sample {x o h i m z u l k l'} : Scan.Ev x o i (.ok l) → k.Sublist l → Delivered h k l' → Scan.Ev x o (.sample h i m z u) (.ok l')
  | sampleErr {x o h i m z u e} : Scan.Ev x o i (.error e) → Scan.Ev x o (.sample h i m z u) (.error e)
  | orderBy {x o h i is l k l'} : Scan.Ev x o i (.ok l) → Arranged o is l k → Delivered h k l' →
      Scan.Ev x o (.orderBy h i is) (.ok l')
  /-- The first rows of the input in the order it delivers them. -/
  | limit {x o h i c d n m l l'} : Scan.Ev x o i (.ok l) → CountOf c n → CountOf d m →
      Delivered h (let r := l.drop (m.getD 0); match n with | some n => r.take n | none => r) l' →
      Scan.Ev x o (.limit h i c d) (.ok l')
  /-- An error of an input is an error of the scan. -/
  | input {x o s i e} : i ∈ s.inputs → Scan.Ev x o i (.error e) → Scan.Ev x o s (.error e)

/-- UNNEST without an input reads one row without columns. -/
inductive InputOf.Ev : Ctx → Asn → Option Scan → Except Err (List Asn) → Prop
  | none {x o} : InputOf.Ev x o none (.ok [.empty])
  | some {x o s l} : Scan.Ev x o s (.ok l) → InputOf.Ev x o (some s) (.ok l)

end

/-- 意味: 問い合わせ文に許される結果。出力の列の順に値を並べた行の集まり（順序は観測しない）か、エラー。 -/
inductive Stmt.Ev (tables : Tables) (s : Stmt) :
    Except Err (List (List Value)) → Prop
  | rows {l vs t} : Scan.Ev M (.mk tables []) .empty s.scan (.ok l) →
      l.mapM (Asn.vals · (s.output.map (·.2.id))) = some vs → t.Perm vs → Stmt.Ev tables s (.ok t)
  | err {e} : Scan.Ev M (.mk tables []) .empty s.scan (.error e) → Stmt.Ev tables s (.error e)

end Flowtract.GoogleSql.Tree

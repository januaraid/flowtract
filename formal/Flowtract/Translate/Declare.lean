import Flowtract.Translate.Delivered
import Flowtract.GoogleSql.Tree.Convert
import Flowtract.GoogleSql.Analyzer.Request

/-!
# Flowtract.Translate.Declare — the contracts of a project as declarations for the analyzer

The analyzer resolves a call of an external function only if the catalog of the request declares
it. Every declaration is built here from the data of the contracts (`ContractDecl`); nobody writes
one by hand, and nothing of it is taken from elsewhere.

* `names` — a contract is about `ML.F`, `AI.F` or a routine `project.dataset.f`. Every one of the ways
  to write such a call is one **registration** (`Place`): a routine is found as one quoted name and
  as a path.
* `refusals` — what cannot be declared, or not without confusing it with something else.
* `registrations` — one per function and place, each with a number of its own. The analyzer repeats
  the number in its answer; name and number together say which contract is meant.
* `externs` — the same list as the conversion uses it.

A declared function never has the name of a function of GoogleSQL (`externs_not_builtin`), a number
stands for one registration (`context_unique`), and a contract that is found for a call is one of
the function whose registration the answer names (`extern_registered`).

## What a declaration says

* Scalar, aggregate and window functions have exactly the declared arguments; none is optional. The
  analyzer converts an argument where GoogleSQL converts implicitly, and the answer shows it.
* A table function has the model first (if it has one), then the table, then the constant arguments.
  To the analyzer the constant arguments may have any type and may be missing. The conversion then accepts only a call
  with exactly the declared ones, field names included, and with the declared input columns (`Tree.Decls.callFits`): the
  analyzer would convert one STRUCT to another by position. So a call that leaves out an argument the contract
  states is refused; nothing is filled in for it.
* The output of a `rowwise` function is all columns of the table and the columns of the contract, in the order the
  contract states (`placement`). The table may have columns the contract does not name; they are copied. The
  documentation of BigQuery states no order, so there is no default: without `placement` the conversion refuses
  the call. The order, and that the columns of the table are copied, have to be confirmed outside.
* The columns a function with a model adds are declared as the output of the model. A request declares the models of
  the functions its statement names (`mentions`). So two functions that give different columns for one model can
  have contracts in one project, but one statement cannot use both (`modelClash`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql
open Flowtract.GoogleSql.Core (SqlType Form Callee)
open Flowtract.Proto (Msg Val)

/-! ## Names -/

/-- 意味: 契約を宣言できる名前空間。ここに無い外部の関数は、`project.dataset.name` の形のルーチンとして宣言できる。 -/
def namespaces : List String := ["ML", "AI"]

/-- 意味: 解析器のカタログの中での、登録の場所 1 つ。`path` はカタログの名前の並び、`name` はその中での名前。 -/
structure Place where
  path : List String
  name : String
  deriving DecidableEq, Repr

/-- A name that needs no quotes: a letter or `_`, then letters, digits, `_`. -/
def isIdent (s : String) : Bool := match s.toList with
  | c :: cs => (c.isAlpha || c = '_') && cs.all fun c => c.isAlphanum || c = '_'
  | [] => false

/-- The name of a project: letters, digits and `-`. -/
def isProject (s : String) : Bool := match s.toList with
  | c :: cs => c.isAlpha && cs.all fun c => c.isAlphanum || c = '-'
  | [] => false

/-- Equal except for letter case. The analyzer finds names that way. -/
def fold (s : String) : String := s.toLower

/-- 意味: `project.dataset.name` の 3 つの部分。その形でなければ「なし」。 -/
def routine? (s : String) : Option (String × String × String) := do
  let (p, d, f) ← Analyzer.nameParts? s
  if isProject p ∧ isIdent d ∧ isIdent f ∧ ':' ∉ f.toList ∧ fold p ∉ namespaces.map fold ∧ ':' ∉ s.toList then some (p, d, f) else none

/-- The two places of a routine, a model: as one quoted name, and as a path. -/
def routinePlaces (s : String) : Option (List Place) := (routine? s).map fun (p, d, f) => [⟨[], s⟩, ⟨[p, d], f⟩]

/-- 意味: 関数の登録の場所。`ML.PREDICT` は名前空間 `ML` の中の 1 つ、`p.d.f` は 2 つ。どちらの形でもなければ「なし」。 -/
def names (fn : String) : Option (List Place) :=
  match fn.splitOn "." with
  | [ns, f] => if ns ∈ namespaces ∧ isIdent f ∧ f.toUpper = f ∧ ':' ∉ f.toList then some [⟨[ns], f⟩] else none
  | _ => routinePlaces fn

/-! ## What cannot be declared -/

/-- 意味: 契約を解析器に宣言できない理由。

* `name` — 相手の名前が、宣言できる形でない。
* `builtin` — 解析器が、GoogleSQL の関数として既に持っている名前である。
* `model` — モデルの名前が `project.dataset.name` の形でない。
* `modelOfScalar` — 表関数でない関数の契約に、モデルが書かれている。
* `constsOfScalar` — 表関数でない関数の契約に、定数の引数が書かれている。
* `inputNames` — 表関数の契約の、入力の列の名前と型の数が違う。または、同じ名前の列がある。
* `outputNames` — 出力の列に、名前が無いか、同じ名前がある。
* `type` — 解析器に見せられない型がある（配列の配列）。
* `twice` — 同じ相手の契約が 2 つある。大文字と小文字だけの違いも同じ相手とみなす。
* `letterCase` — 2 つの契約が、同じ関数かモデルを、大文字と小文字だけが違う名前で書いている。
* `mixed` — 1 つの関数の契約どうしで、形か、モデルの有無が違う。
* `placements` — 1 つの関数の契約どうしで、新しい列の置き場所が違う。
* `placementOfOther` — 行ごとの表関数でないのに、新しい列の置き場所を述べている。効果が無いので、書いた人の思い違いである。
* `sharedModel` — 1 つの文が、1 つのモデルについての、出力の列が違う 2 つの契約の関数を使っている。 -/
inductive DeclareRefusal where
  | name (fn : String)
  | builtin (fn : String)
  | model (fn model : String)
  | modelOfScalar (fn : String)
  | constsOfScalar (fn : String)
  | inputNames (fn : String)
  | outputNames (fn : String)
  | type (fn : String)
  | twice (fn : String)
  | letterCase (a b : String)
  | mixed (fn : String)
  | placements (fn : String)
  | placementOfOther (fn : String)
  | sharedModel (model fn fn' : String)
  deriving DecidableEq, Repr

def DeclareRefusal.describe : DeclareRefusal → String
  | .name f => "the contract of " ++ f ++ ": the name is neither ML.NAME or AI.NAME, in capital letters, nor project.dataset.name"
  | .builtin f => "the contract of " ++ f ++ ": the analyzer knows this name as a function of GoogleSQL, and a declaration cannot replace it"
  | .model f m => "the contract of " ++ f ++ ": the name of the model, " ++ m ++ ", is not of the form project.dataset.name"
  | .modelOfScalar f => "the contract of " ++ f ++ ": only a table function has a model"
  | .constsOfScalar f => "the contract of " ++ f ++ ": constant arguments are declared for table functions only; they are ordinary parameters of any other function"
  | .inputNames f => "the contract of " ++ f ++ ": the columns of the input table need one name each, all different (inputs)"
  | .outputNames f => "the contract of " ++ f ++ ": the columns of the output need one name each, all different, also from those of the input that it keeps"
  | .type f => "the contract of " ++ f ++ ": it has an array of arrays, which GoogleSQL does not have"
  | .twice f => "two contracts are about " ++ f ++ " (letter case is ignored)"
  | .letterCase a b => "the contracts write " ++ a ++ " and " ++ b ++ ", which differ in letter case only and are one name for the analyzer: write one of them everywhere"
  | .mixed f => "the contracts of " ++ f ++ " differ in their form (rowwise, table, scalar, aggregate or window), or only some of them name a model"
  | .placements f => "the contracts of " ++ f ++ " state different places of the new columns (placement); one function has one order"
  | .placementOfOther f => "the contract of " ++ f ++ ": only a table function that works row by row (rowwise) keeps the columns of its input, so that it has a place of the new ones (placement); in any other form the statement has no effect"
  | .sharedModel m f f' => "the statement names the functions " ++ f ++ " and " ++ f' ++ ", whose contracts give the model " ++ m ++
      " different output columns; the analyzer can be told only one list of output columns for a model in one statement"

/-- All values are different, letter case ignored. -/
def distinctNames (l : List String) : Bool := decide (l.map fold).Nodup

mutual
/-- No array has arrays as elements. -/
def declarable : SqlType → Bool
  | .array (.array _) => false
  | .array t => declarable t
  | .struct fs => declarableFields fs
  | _ => true
def declarableFields : List (String × SqlType) → Bool
  | [] => true
  | (_, t) :: fs => declarable t && declarableFields fs
end

/-- 意味: 契約が、行ごとの値を返す関数か、集約関数か、窓関数か、表関数（行ごとか、表の全体か）か。 -/
inductive Kind where
  | scalar | aggregate | window | rowwise | table
  deriving DecidableEq, Repr

def kindOf : Form → Kind
  | .scalar .. => .scalar | .aggregate .. => .aggregate | .window .. => .window
  | .rowwise .. => .rowwise | .table .. => .table

def Kind.isTable (k : Kind) : Bool := k = .rowwise || k = .table

/-- The output columns of a table function that the contract states. -/
def outOf : Form → List (String × SqlType)
  | .rowwise _ o | .table _ o => o
  | _ => []

/-- Names of the namespaces that the pinned module has itself. Found by declaring the documented names of
BigQuery one by one (25 names, finite). A name that is missing here makes the module refuse the
whole request (status 2). -/
def taken : List String := ["AI.IF"]

/-- 意味: 契約 1 つを断る理由。 -/
def refusal (c : ContractDecl) : List DeclareRefusal :=
  let f := c.callee.fn
  (if (names f).isNone then [.name f] else if f ∈ taken then [.builtin f] else []) ++
  (if (c.form.input ++ c.form.output ++ c.consts).all declarable then [] else [.type f]) ++
  (if c.placement.isSome ∧ kindOf c.form ≠ .rowwise then [.placementOfOther f] else []) ++
  if (kindOf c.form).isTable then
    (match c.callee.model with
      | some m => if (routinePlaces m).isNone then [.model f m] else []
      | none => []) ++
    (if c.inputs.length = c.form.input.length ∧ distinctNames c.inputs ∧ "" ∉ c.inputs then [] else [.inputNames f]) ++
    (let out := (outOf c.form).map (·.1)
     if distinctNames ((if kindOf c.form = .rowwise then c.inputs else []) ++ out) ∧ "" ∉ out then [] else [.outputNames f])
  else
    (if c.callee.model.isSome then [.modelOfScalar f] else []) ++ (if c.consts = [] then [] else [.constsOfScalar f])

/-- One contract and the ones after it. -/
def clash (c c' : ContractDecl) : List DeclareRefusal :=
  let same := fold c.callee.fn = fold c'.callee.fn
  let sameModel := c.callee.model.map fold = c'.callee.model.map fold
  (if same ∧ sameModel then [.twice c.callee.fn] else []) ++
  (if same ∧ c.callee.fn ≠ c'.callee.fn then [.letterCase c.callee.fn c'.callee.fn] else []) ++
  (if same ∧ (kindOf c.form ≠ kindOf c'.form ∨ c.callee.model.isSome ≠ c'.callee.model.isSome) then [.mixed c.callee.fn] else []) ++
  (if same ∧ c.placement.isSome ∧ c'.placement.isSome ∧ c.placement ≠ c'.placement then [.placements c.callee.fn] else []) ++
  (match c.callee.model, c'.callee.model with
    | some m, some m' => if fold m = fold m' ∧ m ≠ m' then [.letterCase m m'] else []
    | _, _ => [])

/-- 意味: 契約の並びを宣言できない理由の、すべて。 -/
def refusals : List ContractDecl → List DeclareRefusal
  | [] => []
  | c :: cs => refusal c ++ cs.flatMap (clash c) ++ refusals cs

/-! ## Registrations -/

/-- 意味: 解析器への登録 1 つ。

* `decls` — その関数についての契約。モデルごとに 1 つ。
* `context` — 登録の番号。解析器の答えは、呼び出しごとにこの番号を述べる。 -/
structure Registration where
  fn : String
  place : Place
  decls : List ContractDecl
  context : Nat

/-- The first number. The numbers of the functions of GoogleSQL are smaller; nothing depends on that,
because a contract is found by the name as well. -/
def firstContext : Nat := 1000001

/-- The functions the contracts are about, in the order of their first contract. -/
def functions (cs : List ContractDecl) : List String := (cs.map (·.callee.fn)).eraseDups

/-- 意味: すべての登録。関数の順に、その場所の順。番号は、前から順に付ける。 -/
def registrations (cs : List ContractDecl) : List Registration :=
  ((functions cs).flatMap fun f => ((names f).getD []).map fun p => (f, p)).zipIdx.map fun x =>
    ⟨x.1.1, x.1.2, cs.filter (·.callee.fn = x.1.1), firstContext + x.2⟩

/-- The group of the functions of a place: the namespace, or `routine`. It is never `GoogleSQL`. -/
def groupOf (p : Place) : String := match p.path with
  | [ns] => ns
  | _ => "routine"

def Registration.kind (r : Registration) : Kind := (r.decls.head?.map (kindOf ·.form)).getD .scalar

/-- 意味: 解析器の答えの中での名前。表関数は、登録した名前そのもの。ほかは、群の名前が前に付く。 -/
def Registration.answered (r : Registration) : String :=
  if r.kind.isTable then r.place.name else groupOf r.place ++ ":" ++ r.place.name

/-- 意味: 変換が使う、登録と契約の対応。 -/
def externs (cs : List ContractDecl) : List Tree.Extern :=
  (registrations cs).flatMap fun r => r.decls.map fun c => ⟨r.answered, r.context, c.contract, ⟨r.fn, r.place.path.head?.all (· ∉ namespaces)⟩⟩

/-- 意味: モデルの登録。モデルの名前、場所、出力の列、番号。解析器の答えは、モデルを、場所での名前と番号で述べる。 -/
def models (cs : List ContractDecl) : List (String × Place × List (String × SqlType) × Int) :=
  (((cs.filterMap fun c => c.callee.model.map (·, outOf c.form)).eraseDups).flatMap fun m =>
    ((routinePlaces m.1).getD []).map fun p => (m.1, p, m.2)).zipIdx.map fun ((m, p, out), i) => (m, p, out, Int.ofNat i + 1)

/-! ### What the conversion knows -/

/-- The places of the columns with value semantics among themselves, from `n` on. -/
def placesFrom : Nat → List Schema.Column → List (Option Nat)
  | _, [] => []
  | n, c :: cs => if (columnType? c).isSome then some n :: placesFrom (n + 1) cs else none :: placesFrom n cs

/-- 意味: 宣言された表を、変換が使う形にしたもの。値の意味を持つ列だけに、行での位置がある。 -/
def layout (t : Schema.Table) : Tree.Layout := ⟨t.columns.map (·.name), (modelColumns t).map (·.2), placesFrom 0 t.columns⟩

/-- 意味: 変換が使う宣言。文が参照しうる表と、契約。 -/
def treeDecls (tables : List Schema.Table) (cs : List ContractDecl) : Tree.Decls where
  tables n := (tables.find? (·.table = n)).map layout
  externs := externs cs
  contracts := cs.map (·.contract)
  models := (models cs).map fun (m, p, _, i) => (p.name, i, m)

/-! ### A declaration is not taken for anything else -/

/-- 題名: 登録の番号は、すべて異なる

変数:
* `cs` — 契約の並び -/
theorem context_unique (cs : List ContractDecl) : ((registrations cs).map (·.context)).Nodup := by
  have h : ∀ (l : List (String × Place)), (l.zipIdx.map fun x => firstContext + x.2).Nodup := fun l => by
    have : (l.zipIdx.map fun x => firstContext + x.2) = (List.range l.length).map (firstContext + ·) := by
      rw [List.range_eq_range', ← List.zipIdx_map_snd 0 l, List.map_map]; rfl
    rw [this]
    exact List.Pairwise.map _ (fun a b h e => h (Nat.add_left_cancel e)) List.nodup_range
  unfold registrations
  rw [List.map_map]
  exact h _

/-- 題名: 宣言した外部の関数は、番号 0 の関数として見つかることは無い

The parts the reader adds (`Tree.addedFn`) have the number 0, so they are never taken for a declared function.

変数:
* `tables` — 宣言された表
* `cs` — 契約の並び
* `n` — 関数の名前 -/
theorem extern_not_added (tables : List Schema.Table) (cs : List ContractDecl) (n : String) : (treeDecls tables cs).extern? n 0 = none := by
  unfold Tree.Decls.extern? Tree.Decls.registered?
  refine Option.map_eq_none_iff.2 (List.find?_eq_none.2 fun e he => ?_)
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
  simp only [decide_eq_true_eq, not_and]
  intro _ h
  simp only [firstContext] at h
  omega

theorem place_of {fn : String} {p : Place} (h : p ∈ (names fn).getD []) :
    ':' ∉ p.name.toList ∧ (groupOf p = "routine" ∨ groupOf p ∈ namespaces) := by
  have hr : p ∈ (routinePlaces fn).getD [] → ':' ∉ p.name.toList ∧ (groupOf p = "routine" ∨ groupOf p ∈ namespaces) := fun h => by
    unfold routinePlaces routine? at h
    cases h1 : Analyzer.nameParts? fn with
    | none => simp [h1] at h
    | some x =>
      obtain ⟨a, b, c⟩ := x
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i h2
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨h2.2.2.2.2.2, .inl rfl⟩
        · obtain rfl := List.mem_singleton.1 h
          exact ⟨h2.2.2.2.1, .inl rfl⟩
      · simp at h
  unfold names at h
  split at h
  · split at h
    · rename_i h1
      obtain rfl := List.mem_singleton.1 h
      exact ⟨h1.2.2.2, .inr h1.1⟩
    · simp at h
  · exact hr h

/-- 題名: 登録される契約は、どれも宣言された契約であり、その相手の名前の場所に置かれる -/
theorem registered {cs : List ContractDecl} {r : Registration} (h : r ∈ registrations cs) :
    r.place ∈ (names r.fn).getD [] ∧ ∀ c ∈ r.decls, c ∈ cs ∧ c.callee.fn = r.fn := by
  obtain ⟨⟨⟨f, p⟩, i⟩, h1, rfl⟩ := List.mem_map.1 h
  obtain ⟨f', _, h2⟩ := List.mem_flatMap.1 (List.fst_mem_of_mem_zipIdx h1)
  obtain ⟨p', h3, e⟩ := List.mem_map.1 h2
  cases e
  exact ⟨h3, fun c hc => by simpa using List.mem_filter.1 hc⟩

/-- **No declaration can be taken for a function of GoogleSQL**: the names of those start with
`GoogleSQL:` in every answer.

題名: 宣言した外部の関数の、答えの中での名前は、GoogleSQL の関数の名前と決して一致しない

変数:
* `cs` — 契約の並び
* `e` — 登録と契約の対応の 1 つ
* `s` — GoogleSQL の関数の名前 -/
theorem externs_not_builtin (cs : List ContractDecl) : ∀ e ∈ externs cs, ∀ s, e.name ≠ "GoogleSQL:" ++ s := by
  intro e he s hs
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
  obtain ⟨h1, h2⟩ := place_of (registered hr).1
  have hs : r.answered.toList = ("GoogleSQL:" ++ s).toList := congrArg _ hs
  unfold Registration.answered at hs
  split at hs
  · exact h1 (by rw [hs, String.toList_append]; simp)
  · simp only [String.toList_append] at hs
    rcases h2 with h2 | h2
    · rw [h2] at hs; simp at hs
    · simp only [namespaces, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2 <;> · rw [h2] at hs; simp at hs

/-- 題名: 答えの中の呼び出しに対して見つかる契約は、答えが述べた番号の登録の、その関数についての契約である

変数:
* `cs` — 契約の並び
* `D` — 変換が使う宣言
* `n` — 答えの中での関数の名前
* `k` — 答えの中での番号
* `m` — モデル
* `c` — 見つかった契約 -/
theorem extern_registered {cs : List ContractDecl} {D : Tree.Decls} (hD : D.externs = externs cs) {n : String} {k : Int} {m : Option String}
    {c : Core.Contract} (h : D.extern? n k m = some c) :
    ∃ r ∈ registrations cs, (r.context : Int) = k ∧ r.answered = n ∧ c.callee = ⟨r.fn, m⟩ ∧ ∃ d ∈ cs, c = d.contract := by
  unfold Tree.Decls.extern? Tree.Decls.registered? at h
  rw [hD] at h
  obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  have h2 := List.find?_some h1
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some h1)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  obtain ⟨h3, h4, h5⟩ := of_decide_eq_true h2
  obtain ⟨h6, h7⟩ := (registered hr).2 d hd
  refine ⟨r, hr, h4, h3, ?_, d, h6, rfl⟩
  show d.callee = _
  rw [← h7, ← h5]; rfl

/-! ## The messages -/

mutual
/-- 意味: 値の型の、解析器の型（`googlesql.TypeProto`）。 -/
def typeMsg : SqlType → Msg
  | .bool => Analyzer.simpleType "TYPE_BOOL"
  | .int64 => Analyzer.simpleType "TYPE_INT64"
  | .float64 => Analyzer.simpleType "TYPE_DOUBLE"
  | .string => Analyzer.simpleType "TYPE_STRING"
  | .date => Analyzer.simpleType "TYPE_DATE"
  | .timestamp => Analyzer.simpleType "TYPE_TIMESTAMP"
  | .json => Analyzer.simpleType "TYPE_JSON"
  | .numeric => Analyzer.simpleType "TYPE_NUMERIC"
  | .bignumeric => Analyzer.simpleType "TYPE_BIGNUMERIC"
  | .bytes => Analyzer.simpleType "TYPE_BYTES"
  | .time => Analyzer.simpleType "TYPE_TIME"
  | .datetime => Analyzer.simpleType "TYPE_DATETIME"
  | .interval => Analyzer.simpleType "TYPE_INTERVAL"
  | .geography => Analyzer.simpleType "TYPE_GEOGRAPHY"
  | .range r => Analyzer.rangeType (Analyzer.simpleType ("TYPE_" ++ r.text))
  | .array t => Analyzer.arrayType (typeMsg t)
  | .struct fs => .mk "googlesql.TypeProto"
      [("type_kind", [.enum "TYPE_STRUCT"]),
       ("struct_type", [.msg (.mk "googlesql.StructTypeProto" (match fieldMsgs fs with | [] => [] | l => [("field", l)]))])]
def fieldMsgs : List (String × SqlType) → List Val
  | [] => []
  | (n, t) :: fs => .msg (.mk "googlesql.StructFieldProto" [("field_name", [.str n]), ("field_type", [.msg (typeMsg t)])]) :: fieldMsgs fs
end

def argMsg (kind cardinality : String) (type : Option SqlType) (options : List (String × List Val)) : Msg :=
  .mk "googlesql.FunctionArgumentTypeProto"
    ([("kind", [.enum kind])] ++ (match type with | some t => [("type", [.msg (typeMsg t)])] | none => []) ++
      [("num_occurrences", [.int (-1)]),
       ("options", [.msg (.mk "googlesql.FunctionArgumentTypeOptionsProto" ([("cardinality", [.enum cardinality])] ++ options))])])

def signatureMsg (args : List Msg) (ret : Msg) (context : Nat) : Msg :=
  .mk "googlesql.FunctionSignatureProto"
    ((if args.isEmpty then [] else [("argument", args.map Val.msg)]) ++ [("return_type", [.msg ret]), ("context_id", [.int context])])

/-- A function that is no table function. -/
def functionMsg (r : Registration) (mode : String) (params : List SqlType) (ret : SqlType) : Msg :=
  .mk "googlesql.FunctionProto"
    ([("name_path", [.str r.place.name]), ("group", [.str (groupOf r.place)]), ("mode", [.enum mode]),
      ("signature", [.msg (signatureMsg (params.map fun t => argMsg "ARG_KIND_EXPR_FIXED" "REQUIRED" (some t) [])
        (.mk "googlesql.FunctionArgumentTypeProto"
          [("kind", [.enum "ARG_KIND_EXPR_FIXED"]), ("type", [.msg (typeMsg ret)]), ("num_occurrences", [.int 1])]) r.context)])] ++
      if mode = "ANALYTIC" then [("options", [.msg (.mk "googlesql.FunctionOptionsProto"
        [("supports_over_clause", [.bool true]), ("window_ordering_support", [.enum "ORDER_OPTIONAL"])])])] else [])

/-- All columns of the argument at the place `i`. -/
def copied (i : Nat) : Val :=
  .msg (.mk "googlesql.TVFRelationColumnProto" [("name", [.str (toString i)]), ("is_passthrough_column", [.bool true])])

def columnMsgs (type : String) (cols : List (String × SqlType)) : List Val :=
  cols.map fun c => .msg (.mk type [("name", [.str c.1]), ("type", [.msg (typeMsg c.2)])])

/-- A table function. The model, if there is one, says the columns it adds. -/
def tableFunctionMsg (r : Registration) (c : ContractDecl) : Msg :=
  let model := c.callee.model.isSome
  let relation := argMsg "ARG_KIND_RELATION" "REQUIRED" none [("extra_relation_input_columns_allowed", [.bool true])]
  let args := (if model then [argMsg "ARG_KIND_MODEL" "REQUIRED" none []] else []) ++ [relation] ++
    List.replicate ((r.decls.map (·.consts.length)).max?.getD 0) (argMsg "ARG_KIND_EXPR_ARBITRARY" "OPTIONAL" none [])
  let table := if kindOf c.form = .rowwise then [copied (if model then 1 else 0)] else []
  let new := if model then [copied 0] else columnMsgs "googlesql.TVFRelationColumnProto" (outOf c.form)
  let cols := if r.decls.findSome? (·.placement) = some .before then new ++ table else table ++ new
  .mk "googlesql.TableValuedFunctionProto"
    [("name_path", [.str r.place.name]), ("type", [.enum "BASIS_TVF"]),
     ("signature", [.msg (signatureMsg args (.mk "googlesql.FunctionArgumentTypeProto"
       [("kind", [.enum "ARG_KIND_RELATION"]), ("num_occurrences", [.int (-1)]),
        ("options", [.msg (.mk "googlesql.FunctionArgumentTypeOptionsProto"
          [("cardinality", [.enum "REQUIRED"]),
           ("relation_input_schema", [.msg (.mk "googlesql.TVFRelationProto"
             ((if cols.isEmpty then [] else [("column", cols)]) ++ [("is_value_table", [.bool false])]))])])])]) r.context)])]

/-- 意味: カタログに載せるもの 1 つ。`path` のカタログの、項目 `field` に置く。 -/
structure Entry where
  path : List String
  field : String
  name : String
  msg : Msg

def Registration.entry? (r : Registration) : Option Entry := do
  let c ← r.decls.head?
  let (field, msg) := match c.form with
    | .scalar ps t => ("custom_function", functionMsg r "SCALAR" ps t)
    | .aggregate ps t => ("custom_function", functionMsg r "AGGREGATE" ps t)
    | .window ps t => ("custom_function", functionMsg r "ANALYTIC" ps t)
    | .rowwise .. | .table .. => ("custom_tvf", tableFunctionMsg r c)
  some ⟨r.place.path, field, r.place.name, msg⟩

/-- 意味: 文の中の語の並び。語は、英数字と `_` の続く部分で、大文字と小文字を区別しない。

例: ``ML.`Generate_Text`(MODEL m`` の語は、`ml`、`generate_text`、`model`、`m`。 -/
def words (s : String) : List (List Char) :=
  ((fold s).toList.splitOnP fun c => !(c.isAlphanum || c = '_')).filter (· ≠ [])

/-- 意味: 文に、契約の関数の名前の全体が、語の並びとして現れること。コメントの中でもよい。`AI.GENERATE_TEXT` だけを書いた文は、
`ML.GENERATE_TEXT` を挙げていない。名前を特別な書き方（エスケープや、名前の途中のコメント）で書いた呼び出しは見落とすが、そのときは
モデルが宣言されず、解析器が文を断る。 -/
def mentions (sql : String) (c : ContractDecl) : Bool := within (words c.callee.fn) (words sql)
where
  within (n : List (List Char)) : List (List Char) → Bool
    | [] => false
    | w :: ws => n.isPrefixOf (w :: ws) || within n ws

/-- 意味: `cs` のうち、同じモデルに違う出力の列を与える組。 -/
def modelClash : List ContractDecl → List DeclareRefusal
  | [] => []
  | c :: cs => (cs.filterMap fun c' => match c.callee.model with
      | some m => if c'.callee.model = some m ∧ outOf c.form ≠ outOf c'.form then some (.sharedModel m c.callee.fn c'.callee.fn) else none
      | none => none) ++ modelClash cs

/-- The models of the contracts `used`, with the numbers they have among all contracts `cs`. -/
def modelEntries (cs used : List ContractDecl) : List Entry :=
  let es := ((models cs).filter fun (m, _, out, _) => used.any fun c => c.callee.model = some m ∧ outOf c.form = out).map fun (_, p, out, i) =>
  (⟨p.path, "model", p.name, .mk "googlesql.SimpleModelProto"
    ([("id", [.int i]), ("name", [.str p.name])] ++
      if out.isEmpty then [] else [("output", columnMsgs "googlesql.SimpleColumnProto" out)])⟩ : Entry)
  es.eraseDupsBy fun a b => a.path = b.path ∧ a.name = b.name

/-- 意味: 契約から作る、カタログに載せるもののすべて。モデルは、文が名前を挙げる関数の契約のものだけを載せる。 -/
def contractEntries (cs : List ContractDecl) (sql : String) : List Entry :=
  (registrations cs).filterMap (·.entry?) ++ modelEntries cs (cs.filter (mentions sql))

/-! ### Functions of BigQuery the analyzer does not know

`MAX_BY`, `MIN_BY` and `CONTAINS_SUBSTR` are functions of BigQuery that the GoogleSQL source does not have. The request declares them with the types of
their pages. An optional argument is not declared (`json_scope` of `CONTAINS_SUBSTR`): the analyzer refuses a call that gives it. -/

/-- 意味: 解析器の知らない、BigQuery の関数 1 つの宣言。名前は、GoogleSQL の関数と同じ形で答えに現れる。 -/
def ownFunction (name mode : String) (args : List Msg) (ret : Msg) : Entry :=
  ⟨[], "custom_function", name, .mk "googlesql.FunctionProto"
    [("name_path", [.str name]), ("group", [.str "GoogleSQL"]), ("mode", [.enum mode]), ("signature", [.msg (signatureMsg args ret 1)])]⟩

/-- 意味: 解析器の知らない、BigQuery の関数の宣言のすべて。どの要求にも載せる。`MAX_BY` と `MIN_BY` は、任意の型の値と、順序のある型のキーを取り、値の型を返す。`CONTAINS_SUBSTR` は、任意の
型の値と文字列を取り、BOOL を返す。 -/
def ownFunctions : List Entry :=
  let result (kind : String) (t : List (String × List Val)) : Msg := .mk "googlesql.FunctionArgumentTypeProto" ([("kind", [.enum kind])] ++ t ++ [("num_occurrences", [.int 1])])
  let by_ (name : String) := ownFunction name "AGGREGATE" [argMsg "ARG_KIND_EXPR_ANY_1" "REQUIRED" none [],
    argMsg "ARG_KIND_EXPR_ANY_2" "REQUIRED" none [("must_support_ordering", [.bool true])]] (result "ARG_KIND_EXPR_ANY_1" [])
  [by_ "max_by", by_ "min_by",
   ownFunction "contains_substr" "SCALAR" [argMsg "ARG_KIND_EXPR_ARBITRARY" "REQUIRED" none [], argMsg "ARG_KIND_EXPR_FIXED" "REQUIRED" (some .string) []]
     (result "ARG_KIND_EXPR_FIXED" [("type", [.msg (typeMsg .bool)])])]

/-- The tables, each in its two places. -/
def tableEntries (tables : List Schema.Table) : Except Analyzer.RequestRefusal (List Entry) := do
  let ls ← tables.mapM fun t => match Analyzer.nameParts? t.table with
    | none => .error (.tableName t.table)
    | some (p, d, n) => do
      .ok [⟨[], "table", t.table, ← Analyzer.tableProto t t.table⟩, ⟨[p, d], "table", n, ← Analyzer.tableProto t n⟩]
  .ok ls.flatten

/-! ## The catalog -/

/-- What a catalog holds itself, field by field. -/
def fieldsAt (es : List Entry) : List (String × List Val) :=
  ["table", "custom_function", "custom_tvf", "model"].filterMap fun f =>
    match es.filter fun e => e.path = [] ∧ e.field = f with
    | [] => none
    | l => some (f, l.map (Val.msg ·.msg))

/-- 意味: カタログ。`path` の先頭の名前ごとに、その名前のカタログを中に作る。`depth` は入れ子の深さ。 -/
def catalogMsg : (depth : Nat) → (name : String) → (extra : List (String × List Val)) → List Entry → Msg
  | 0, name, extra, es => .mk "googlesql.SimpleCatalogProto" ([("name", [.str name])] ++ fieldsAt es ++ extra)
  | depth + 1, name, extra, es =>
    let subs := (es.filterMap (·.path.head?)).eraseDups.map fun n =>
      Val.msg (catalogMsg depth n [] ((es.filter (·.path.head? = some n)).map fun e => { e with path := e.path.tail }))
    .mk "googlesql.SimpleCatalogProto"
      ([("name", [.str name])] ++ fieldsAt es ++ (if subs.isEmpty then [] else [("catalog", subs)]) ++ extra)

/-- 意味: 大文字と小文字だけが違う、カタログの中の名前の組。解析器はこれらを区別できない。同じ場所の同じ名前も含む。 -/
def confused : List Entry → List (String × String)
  | [] => []
  | e :: es => (es.filterMap fun e' =>
      if e.field = e'.field ∧ e.path.map fold = e'.path.map fold ∧ fold e.name = fold e'.name then some (e.name, e'.name)
      else match (e.path.zip e'.path).find? fun x => x.1 ≠ x.2 with
        | some (a, b) => if fold a = fold b then some (a, b) else none
        | none => none) ++ confused es

/-! ## The request -/

/-- 意味: 要求を作れない理由。 -/
inductive AskRefusal where
  | table (r : Analyzer.RequestRefusal)
  | contract (r : DeclareRefusal)
  /-- Names that differ in letter case only. -/
  | confused (a b : String)
  /-- Two columns of one table with the same name, letter case ignored. -/
  | columns (table : String)
  deriving DecidableEq, Repr

def AskRefusal.describe : AskRefusal → String
  | .table r => r.describe
  | .contract r => r.describe
  | .confused a b => "the names " ++ a ++ " and " ++ b ++ " are the same for the analyzer, which ignores letter case"
  | .columns t => "table " ++ t ++ ": two columns have the same name (letter case is ignored)"

/-- 意味: 1 つの文を解析する要求。文が参照しうるテーブルと、契約から作った宣言を、カタログに載せる。どの節がどこに書かれて
いるかも答えさせる（定数の書き方と、呼び出しの名前の書き方を確かめるため）。 -/
def ask (s : Analyzer.Settings) (tables : List Schema.Table) (cs : List ContractDecl) (sql : String) :
    Except (List AskRefusal) Msg := do
  let ts ← (tableEntries tables).mapError fun r => [.table r]
  let es := ts ++ ownFunctions ++ contractEntries cs sql
  let bad := (refusals cs ++ modelClash (cs.filter (mentions sql))).map .contract ++
    (tables.filter fun t => !distinctNames (t.columns.map (·.name))).map (.columns ·.table) ++
    (confused es).map fun x => .confused x.1 x.2
  if bad ≠ [] then .error bad
  let lang := Analyzer.languageOptions s
  let cat := catalogMsg 2 "root" [("builtin_function_options", [.msg (.mk "googlesql.GoogleSQLBuiltinFunctionOptionsProto"
    [("language_options", [.msg lang])])])] es
  .ok (.mk "googlesql.local_service.AnalyzeRequest"
    [("options", [.msg (.mk "googlesql.AnalyzerOptionsProto"
      [("language_options", [.msg lang]), ("error_message_mode", [.enum s.errorMessageMode]),
       ("default_timezone", [.str s.defaultTimeZone]), ("prune_unused_columns", [.bool s.pruneUnusedColumns]),
       ("preserve_column_aliases", [.bool s.preserveColumnAliases]),
       ("parse_location_record_type", [.enum "PARSE_LOCATION_RECORD_FULL_NODE_SCOPE"])])]),
     ("simple_catalog", [.msg cat]), ("sql_statement", [.str sql])])

end Flowtract.Translate

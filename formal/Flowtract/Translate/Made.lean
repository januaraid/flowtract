import Flowtract.Translate.Interface
import Flowtract.GoogleSql.Tree.Named
import Flowtract.GoogleSql.Tree.Convert
import Flowtract.GoogleSql.Tree.Template
import Flowtract.Proto.Decode
import Flowtract.GoogleSql.Analyzer.Request

/-!
# Flowtract.Translate.Made — the contracts Flowtract makes for calls of `VECTOR_SEARCH`

A project that states no contract for `VECTOR_SEARCH` can use the function all the same. The columns of the result are those of the two tables
that are handed over, and the reference page says how the rows are made of theirs (`Core.Clause.searched`). So the shape of a call — the columns
of both tables, the types and the names of its constant arguments — is all that is needed.

The shapes are read off the answers of the analyzer (`searches`) and handed to the conversion with them (`StepInput.made`). **Nothing is trusted in
the reading of the shapes**: a contract is made of a shape alone, it says the same of every shape, and the conversion uses it for a call only where the call has this
shape, names, letter case and types (`Tree.shapeFits`); no two shapes fit one call (`made_one`). A shape that is read wrongly, or not at all, leaves the call without a contract, and the statement is refused.

The shapes are read before the conversion starts and are not part of what identifies the semantics; the contract made from them is.

One contract of the project for `VECTOR_SEARCH` turns this off for the whole project: whoever states one says what holds of all calls.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql (Tree.oneMsg)
open Flowtract.GoogleSql.Core (SqlType)
open Flowtract.GoogleSql.Tree.Template (vectorOptions valueOptions queryValue)
open Flowtract.Proto (Msg Val)

/-- The table function with a fixed place for its first constant argument. -/
def vectorSearch : String := "VECTOR_SEARCH"

/-- 意味: `VECTOR_SEARCH` の呼び出し 1 つの形。探される表と検索の表の、列の名前と型、渡した定数の引数の型と名前。値は含まない。`value` は、検索の表の代わりに、
1 つの値（`query_value`）を渡していること。このとき、検索の表の列は無い。 -/
structure Searched where
  value : Bool := false
  base : List (String × SqlType) := []
  query : List (String × SqlType) := []
  consts : List SqlType := []
  options : List String := []
  deriving DecidableEq

/-- 意味: 形 `s` の呼び出しで、宣言する定数の引数の名前。 -/
def Searched.declared (s : Searched) : List String := if s.value then valueOptions else vectorOptions

/-- 意味: 形の中の定数の引数が、`VECTOR_SEARCH` の引数を、その順に、多くても 1 度ずつ並べたもので、どれにも型があること。検索の行を 1 つの値で渡すなら、その値は数の配列である。文書は
ほかに文字列と STRUCT を挙げるが、それが使えるのは、埋め込みを自動で作る表だけであり、扱わない。 -/
def Searched.listed (s : Searched) : Bool := s.options.isSublist s.declared && s.consts.length = s.options.length &&
  (!s.value || (s.query.isEmpty && (s.options.zip s.consts).any fun x => x.1 = queryValue && [.array .float64, .array .int64].contains x.2))

/-- 意味: 形 `s` を書いた文。契約の識別値の代わりに使う。 -/
def Searched.text (s : Searched) : String :=
  let columns (l : List (String × SqlType)) := "[" ++ ", ".intercalate (l.map fun x => x.1.quote ++ " " ++ x.2.text) ++ "]"
  "base " ++ columns s.base ++ (if s.value then ", one query value" else ", query " ++ columns s.query) ++ ", constants " ++ columns (s.options.zip s.consts)

/-- 意味: 形 `s` の呼び出しの契約のデータの部分。結果の列は、参照文書のとおり、検索の行（`query`）、探される行（`base`）、距離（`distance`）。検索の行を 1 つの値で渡すなら、
`query` は無い。結果の行について述べることは、`ContractDecl.builtin` が加える。`i` は、同じ関数のほかの形と見分けるための番号。 -/
def Searched.contract (s : Searched) (i : Nat) : ContractDecl where
  index := 0
  callee := ⟨vectorSearch, none, "from the BigQuery documentation, shape " ++ toString (i + 1)⟩
  form := .tables (s.base.map (·.2) :: if s.value then [] else [s.query.map (·.2)])
    ((if s.value then [] else [("query", .struct s.query)]) ++ [("base", .struct s.base), ("distance", .float64)])
  inputs := (s.base ++ s.query).map (·.1)
  consts := s.consts
  options := s.options
  rows := {}
  same := none
  digest := s.text
  made := true

/-- 意味: プロジェクトの契約 `cs` に、形 `made` から作った契約を加えたもの。プロジェクトが `VECTOR_SEARCH` の契約を述べていれば、加えない。 -/
def withSearches (cs : List ContractDecl) (made : List Searched) : List ContractDecl :=
  if cs.any (·.callee.fn = vectorSearch) then cs else cs ++ (made.eraseDups.filter (·.listed)).zipIdx.map fun x => x.1.contract x.2

@[simp] theorem withSearches_nil (cs : List ContractDecl) : withSearches cs [] = cs := by simp [withSearches]

/-- 題名: Flowtract が契約を加えるのは、プロジェクトが契約を述べていない `VECTOR_SEARCH` についてだけであり、プロジェクトの契約は、どれもそのまま残る

変数:
* `cs` — プロジェクトの契約
* `made` — 答えの中の、`VECTOR_SEARCH` の呼び出しの形
* `c` — 変換が使う契約の 1 つ -/
theorem withSearches_only {cs : List ContractDecl} {made : List Searched} :
    (∀ c ∈ cs, c ∈ withSearches cs made) ∧
    ∀ c ∈ withSearches cs made, c ∈ cs ∨ ((∀ x ∈ cs, x.callee.fn ≠ vectorSearch) ∧ ∃ s ∈ made, ∃ i, c = s.contract i) := by
  unfold withSearches
  split
  · exact ⟨fun _ h => h, fun _ h => .inl h⟩
  · rename_i hn
    refine ⟨fun _ h => List.mem_append_left _ h, fun c h => (List.mem_append.1 h).imp_right fun h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    exact ⟨by simpa using hn, x.1, List.mem_eraseDups.1 (List.mem_filter.1 (List.fst_mem_of_mem_zipIdx hx)).1, x.2, rfl⟩

/-! ## The shapes in an answer -/

/-- 意味: 答えの中の引数が、渡していないことの印（`Tree.omitted`）であること。 -/
def isOmitted (a : Msg) : Bool :=
  let text := do
    let v ← GoogleSql.Tree.oneMsg (← GoogleSql.Tree.oneMsg (← GoogleSql.Tree.oneMsg a "expr") "resolved_literal_node") "value"
    match (← GoogleSql.Tree.oneMsg v "value").get? "string_value" with
    | some [.str s] => some s
    | _ => none
  match text, GoogleSql.Tree.omitted with
  | some s, some (.str o) => s = o
  | _, _ => false

/-- 意味: 答えの中の表関数の呼び出し `c` が、`VECTOR_SEARCH` のものなら、その形。 -/
def searchOf (c : Msg) : Option Searched := do
  let some [.str n] := (← GoogleSql.Tree.oneMsg c "tvf").get? "name" | none
  if n ≠ vectorSearch then none
  let handed := (((← GoogleSql.Tree.oneMsg c "signature").get? "argument").getD []).filterMap fun
    | .msg a => some (⟨a⟩ : GoogleSql.Tree.Kept)
    | _ => none
  let (value, base, query) ← match ← (GoogleSql.Tree.relationColumns handed).mapM (·.mapM fun x => do pure (← x.1, ← x.2)) with
    | [base, query] => some (false, base, query)
    | [base] => some (true, base, [])
    | _ => none
  let .ok sig := GoogleSql.Tree.sigRule.parse (← GoogleSql.Tree.oneMsg c "function_call_signature") | none
  let args := ((c.get? "argument_list").getD []).filterMap fun
    | .msg a => if (GoogleSql.Tree.oneMsg a "expr").isSome then some a else none
    | _ => none
  let given := ((args.zip (GoogleSql.Tree.constTypes sig)).zip (if value then valueOptions else vectorOptions)).filter fun x => !isOmitted x.1.1
  some ⟨value, base, query, ← given.mapM (·.1.2), given.map (·.2)⟩

/-- 意味: 答え `m` の中の、`VECTOR_SEARCH` の呼び出しの形のすべて。 -/
def searches (m : Msg) : List Searched :=
  ((GoogleSql.Tree.callsOf m).filter (·.type = "googlesql.ResolvedTVFScanProto")).filterMap searchOf

/-- 意味: バイト列 `b` の中に、`VECTOR_SEARCH` の名前があること。 -/
def namesSearch (b : ByteArray) : Bool :=
  let name := vectorSearch.toUTF8
  Nat.any (b.size + 1 - name.size) fun i _ => b.get! i = name.get! 0 && b.extract i (i + name.size) = name

/-- 意味: 解析器の答えのバイト列のうち、`VECTOR_SEARCH` を呼ぶものにある、呼び出しの形のすべて。読めない答えには、形は無い。 -/
def searchesIn (descriptor : ByteArray) (payloads : List ByteArray) : List Searched :=
  match payloads.filter namesSearch with
  | [] => []
  | ps => match Proto.Descriptors.ofFileDescriptorSet descriptor with
    | .error _ => []
    | .ok ds => (ps.flatMap fun p => match Proto.decode ds GoogleSql.Analyzer.Entry.analyze.responseType p with
      | .ok m => searches m
      | .error _ => []).eraseDups

end Flowtract.Translate

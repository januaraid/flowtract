import Flowtract.GoogleSql.CoreFns

/-!
# Flowtract.GoogleSql.Resolved.Builtins — which built-in functions of the analyzer have a meaning

The analyzer names the function of a call by a name (`GoogleSQL:$add`) and a signature
number (`context_id`, the number of the signature in the analyzer's own list of built-in
signatures). The table of this file says which of these pairs stand for which function of
the function registry (`Flowtract.GoogleSql.Registry`). A pair that is not in the table has no
formal meaning here: the call is refused, never mapped to a function with a similar name.

The table decides only **which** function is meant. Whether the registry gives the call a
meaning for the argument and result types the analyzer resolved is decided, per call, by
the registry itself (`Registry.core.entry`, in `Flowtract.GoogleSql.Resolved.read`): the table
states no types of its own.

That the analyzer's pair means the registered function — that `GoogleSQL:$add` with
signature number 4 is the addition of two INT64 values as the registry defines it — is
**not** proved; it is part of the statement that the formal semantics is the meaning of
GoogleSQL, which is a trust boundary (`Flowtract.TrustBoundary`). The numbers were read
from answers of the pinned analyzer build.
-/

namespace Flowtract.GoogleSql.Resolved

open Flowtract.GoogleSql (FnId Registry)

/-- 意味: 解析器の組み込み関数の表の 1 行。解析器での関数の名前、シグネチャの番号、対応する
レジストリの関数。

例: （`GoogleSQL:$add`、4、`$add`）。 -/
structure Builtin where
  name : String
  contextId : Int
  fn : FnId
  deriving DecidableEq, Repr

/-- 意味: 意味を定めている、解析器の組み込み関数の表。ここに無い名前と番号の組は、対応範囲の外。

例: INT64 どうしの `+` は（`GoogleSQL:$add`、4）で、レジストリの `$add`。 -/
def builtins : List Builtin :=
  [ ⟨"GoogleSQL:$add", 4, "$add"⟩,
    ⟨"GoogleSQL:$and", 5, "$and"⟩,
    ⟨"GoogleSQL:$equal", 42, "$equal"⟩,
    ⟨"GoogleSQL:$less", 105, "$less"⟩,
    ⟨"GoogleSQL:$is_null", 101, "$is_null"⟩,
    ⟨"GoogleSQL:$not", 45, "$not"⟩,
    ⟨"GoogleSQL:$or", 46, "$or"⟩,
    ⟨"GoogleSQL:abs", 1301, "ABS"⟩ ]

/-- 意味: 解析器の関数の名前とシグネチャの番号から、対応するレジストリの関数。表に無ければ「なし」。

例: （`GoogleSQL:$less`、105）は `$less`。（`GoogleSQL:$less`、106）は「なし」。 -/
def builtin? (name : String) (contextId : Int) : Option FnId :=
  (builtins.find? fun b => b.name == name && b.contextId == contextId).map (·.fn)

/-- The functions the table names, and the functions of the core registry. -/
def builtinFns : List FnId := builtins.map (·.fn)

/-- 題名: 解析器の関数の対応表は中核の登録簿の関数だけを指し、（名前、番号）の重複が無く、中核の関数をすべて含む

**表の関数は、どれもレジストリに登録されている関数であり、表は同じ（名前、番号）の組を 2 度
持たない。** 表が、レジストリに無い関数を指すことは無い。逆に、中核のレジストリの関数は、どれも
表のどこかの行が指している。 -/
theorem builtins_registered :
    (∀ b ∈ builtins, b.fn ∈ Registry.core.specs.map (·.id)) ∧
      (builtins.map fun b => (b.name, b.contextId)).Nodup ∧
      (∀ id ∈ Registry.core.specs.map (·.id), id ∈ builtinFns) := by
  refine ⟨?_, by decide, ?_⟩
  · intro b hb
    simp only [builtins, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Registry.core, GoogleSql.addSpec, GoogleSql.equalSpec, GoogleSql.lessSpec, GoogleSql.notSpec,
        GoogleSql.isNullSpec, GoogleSql.absSpec, GoogleSql.andSpec, GoogleSql.orSpec]
  · intro id hid
    simp only [Registry.core, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hid
    rcases hid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Flowtract.GoogleSql.Resolved

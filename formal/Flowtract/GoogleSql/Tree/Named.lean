import Flowtract.GoogleSql.Tree.Constant

/-!
# Flowtract.GoogleSql.Tree.Named — a call names exactly the function and the model that were declared

The analyzer finds functions and models without regard to letter case and answers with the declared
name. BigQuery tells `p.d.score` and `p.d.Score` apart. So a statement that writes one of them could be
given the contract of the other. The answer does not say how the name was written; the statement does,
at the place of the call.

`nameReasons` compares the two: before the opening parenthesis stands the declared name and nothing
else but quotes and white space; if a model is handed over, `MODEL` and its declared name are the first
argument. Anything else (a comment in between, an escape in a quoted name) is refused. The names of
the functions in a namespace (`ML.PREDICT`) have no letter case in BigQuery, so there it is ignored.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: 宣言した外部の関数の、文での名前。`cased` は、大文字と小文字を区別するか。 -/
structure Spelling where
  name : String
  cased : Bool
  deriving DecidableEq, Repr

/-- 意味: 答えの中の名前と番号から、宣言した名前を得る対応。関数についてと、モデルについて。 -/
structure Spellings where
  fn : String → Int → Option Spelling := fun _ _ => none
  model : String → Int → Option String := fun _ _ => none

mutual
/-- 意味: 答えの中の、どの深さにあるものも含めた、すべての関数と表関数の呼び出し。 -/
def callsOf : Msg → List Msg
  | .mk t fs => (if t = "googlesql.ResolvedFunctionCallBaseProto" ∨ t = "googlesql.ResolvedTVFScanProto" then [.mk t fs] else []) ++ callsOfF fs
def callsOfF : List (String × List Val) → List Msg
  | [] => []
  | (_, vs) :: rest => callsOfV vs ++ callsOfF rest
def callsOfV : List Val → List Msg
  | [] => []
  | .msg m :: vs => callsOf m ++ callsOfV vs
  | _ :: vs => callsOfV vs
end

/-- 意味: 答えが述べる、呼び出された関数の名前と、シグネチャの番号。 -/
def calledName (c : Msg) : Option (String × Int) := do
  let (f, s) := if c.type = "googlesql.ResolvedTVFScanProto" then ("tvf", "function_call_signature") else ("function", "signature")
  match (← oneMsg c f).get? "name", (← oneMsg c s).get? "context_id" with
  | some [.str n], some [.int k] => some (n, k)
  | _, _ => none

/-- 意味: 呼び出しの引数の中のモデルの、宣言した名前。宣言に無いモデルは、空の名前になり、どの書き方とも合わない。 -/
def modelsOf (spelling : Spellings) (c : Msg) : List String := ((c.get? "argument_list").getD []).filterMap fun
  | .msg a => (oneMsg a "model").map fun x => ((oneMsg x "model").bind fun m => match m.get? "name", m.get? "serialization_id" with
    | some [.str n], some [.int i] => spelling.model n i
    | _, _ => none).getD ""
  | _ => none

/-- Without quotes and white space. -/
def bareChars (cs : List Char) : List Char := cs.filter fun c => c ≠ '`' && !c.isWhitespace

/-- 意味: 呼び出しの文字列 `t` が、書かれるべき名前で始まり、開き括弧が続くこと。モデルがあれば、最初の引数が
`MODEL` とその名前であること。 -/
def writtenAs (s : Spelling) (models : List String) (t : String) : Bool :=
  let head := bareChars (t.toList.takeWhile (· ≠ '('))
  let rest := (t.toList.dropWhile (· ≠ '(')).drop 1 |>.dropWhile (·.isWhitespace)
  let arg := (rest.drop 5).takeWhile fun c => c ≠ ',' && c ≠ ')'
  (if s.cased then head = s.name.toList else head.map (·.toLower) = s.name.toList.map (·.toLower)) &&
  match models with
  | [] => true
  | [m] => (rest.take 5).map (·.toLower) = "model".toList && (arg.head?.any fun c => c = '`' || c.isWhitespace) && bareChars arg = m.toList
  | _ => false

/-- 意味: 1 つの呼び出しの名前の書き方が、宣言した名前と合っていること。宣言した関数でなければ、確かめることは無い。 -/
def Named (spelling : Spellings) (sql : String) (c : Msg) : Prop :=
  ∀ n k s, calledName c = some (n, k) → spelling.fn n k = some s →
    ∃ p t, placeOf c = some p ∧ textAt sql p = some t ∧ writtenAs s (modelsOf spelling c) t = true

/-- 意味: 1 つの呼び出しを、名前の書き方のために断る理由。 -/
def nameReason (spelling : Spellings) (sql : String) (c : Msg) : List ReadRefusal :=
  match (calledName c).bind fun x => spelling.fn x.1 x.2 with
  | none => []
  | some s => match (placeOf c).bind (textAt sql) with
    | some t => if writtenAs s (modelsOf spelling c) t then [] else [.spelled s.name (modelsOf spelling c)]
    | none => [.spelled s.name (modelsOf spelling c)]

def nameReasons (spelling : Spellings) (sql : String) (m : Msg) : List ReadRefusal :=
  (callsOf m).flatMap (nameReason spelling sql)

/-- 題名: 断る理由が無ければ、宣言した関数のどの呼び出しも、宣言したとおりの名前で書かれている

変数:
* `spelling` — 答えの中の名前と番号から、宣言した名前を得る対応
* `sql` — 解析した文
* `m` — 解析器の答え
* `c` — その中の、どの深さかにある呼び出し -/
theorem names_ok {spelling : Spellings} {sql : String} {m : Msg} (h : nameReasons spelling sql m = []) :
    ∀ c ∈ callsOf m, Named spelling sql c := by
  intro c hc n k s h1 h2
  have h := List.flatMap_eq_nil_iff.1 h c hc
  unfold nameReason at h
  rw [h1, Option.bind_some, h2] at h
  cases hp : placeOf c with
  | none => simp [hp] at h
  | some p =>
    cases ht : textAt sql p with
    | none => simp [hp, ht] at h
    | some t => exact ⟨p, t, rfl, ht, by simpa [hp, ht] using h⟩

/-! ## Cases -/

example : writtenAs ⟨"p.d.f", true⟩ [] "`p.d.f`(x)" = true := by decide +kernel
example : writtenAs ⟨"p.d.f", true⟩ [] "p.`d`.f (x)" = true := by decide +kernel
example : writtenAs ⟨"p.d.f", true⟩ [] "`p.d.F`(x)" = false := by decide +kernel
example : writtenAs ⟨"p.d.f", true⟩ [] "p.d /* f( */ .F(x)" = false := by decide +kernel
example : writtenAs ⟨"ML.PREDICT", false⟩ ["p.d.m"] "ml.predict(MODEL `p.d.m`, TABLE t)" = true := by decide +kernel
example : writtenAs ⟨"ML.PREDICT", false⟩ ["p.d.m"] "ML.PREDICT(MODEL `p.d.M`, TABLE t)" = false := by decide +kernel
example : writtenAs ⟨"ML.PREDICT", false⟩ ["p.d.m"] "ML.PREDICT(MODEL `p.d.M` /* `p.d.m`, */, TABLE t)" = false := by decide +kernel

end Flowtract.GoogleSql.Tree

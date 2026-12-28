import Flowtract.GoogleSql.Tree.Script.Body
import Flowtract.Adapter.Library

/-!
# Flowtract.Translate.BodyReads — no contract is used for a function that reads what the pipeline writes

An external contract is a premise. The owner's rule is that no premise is stated about data the pipeline makes itself. A function whose body reads a table or a view of the
pipeline gives results that depend on such data, so a contract about it would be such a premise. The conversion therefore refuses it (4), and it refuses as well where the names
in the body do not decide what is read. The tables are looked for through the other functions that the body calls (`Reads`).

Open work: such a function has a meaning, that of its query on the tables of the run. To read it (put the query in the place of the call, as the analyzer does for scalar
functions) is the better way out than this refusal; it needs a statement for `CREATE TABLE FUNCTION` in the requests to the analyzer and a rule for a query over parameters.
-/

namespace Flowtract.Translate
open Flowtract.GoogleSql (mayName routineParts)
open Flowtract.GoogleSql.Tree (BodyNames bodyTables routineNames outerTables unclear? tableBase languageOf?)

/-- 意味: 残る関数の名前と、本体に書かれた名前の並び。`EXECUTE IMMEDIATE` の文字列が作る関数では、本体の名前は「なし」。 -/
abbrev Bodies := List (String × Option BodyNames)

/-- 意味: ワイルドカードの名前 `t`（`p.raw.events_*`）が、テーブル `w` の行を読みうること。英字の大文字と小文字は区別しない。 -/
def wildOver (t w : String) : Bool :=
  let covers (n n' : String) : Bool := n.toList.getLast? == some '*' && n.toList.dropLast.isPrefixOf n'.toList
  match routineParts t, routineParts w with
  | [d, n], [_, d', n'] | [_, d, n], [d', n'] | [d, n], [d', n'] => d == d' && covers n n'
  | [p, d, n], [p', d', n'] => p == p' && d == d' && covers n n'
  | _, _ => false

/-- 意味: 本体に書かれたテーブルの名前 `t` が、既定のプロジェクトのどれかで、テーブル `w` を指しうること。分割を選ぶ `$` から後は見ない。 -/
def mayRead (t w : String) : Bool := mayName (tableBase t) w || wildOver t w

/-- **What a function reads, through every function it calls.**

意味: 関数 `f` の本体か、それが呼ぶ関数の本体（何段でも）が、テーブルの名前 `t` を読むこと。`f` と同じ関数でありうる定義は、すべて数える。 -/
inductive Reads (bs : Bodies) : (f t : String) → Prop
  | here {f t b ns} : b ∈ bs → mayName f b.1 = true → b.2 = some ns → t ∈ bodyTables ns → Reads bs f t
  | through {f g t b ns} : b ∈ bs → mayName f b.1 = true → b.2 = some ns → g ∈ routineNames ns → Reads bs g t → Reads bs f t

/-- 意味: 関数の名前の並び `fs` に、それぞれの本体が呼ぶ関数の名前を加えたもの。 -/
def callsFrom (bs : Bodies) (fs : List String) : List String :=
  (fs ++ fs.flatMap fun f => (bs.filter fun b => mayName f b.1).flatMap fun b => (b.2.map routineNames).getD []).eraseDups

/-- 意味: 関数 `f` から、本体の呼び出しをたどって着く関数の名前。すべてに着いたかどうかは、`bodyFault?` が確かめる。 -/
def reached (bs : Bodies) (f : String) : List String := (List.range (bs.length + 1)).foldl (fun fs _ => callsFrom bs fs) [f]

/-- 意味: 関数を断る文に添える、できること。 -/
def bodyWay : String :=
  ". No external contract is accepted here, because no premise may be stated about data that the pipeline makes itself. Write the query of the function into the statements that call it, or make it a table or a view of the project that they read"

/-- 意味: 着いた関数 `f` の、名前 `n` の定義の本体 `body` に、契約を使えない理由があれば、その文。`written` は、プロジェクトのノードが書くテーブルとビュー、`made` は、プロジェクトのノードが作る関数、
`fs` は、着いた関数のすべて。 -/
def oneFault? (written made : List String) (bs : Bodies) (fs : List String) (n : String) (body : Option BodyNames) : Option String :=
  match body with
  | none => some ("what the body of the function " ++ n ++ " reads is not known, because the text of an EXECUTE IMMEDIATE makes it" ++ bodyWay)
  | some ns =>
    (((bodyTables ns).findSome? fun t => (written.find? (mayRead t)).map fun w =>
      "the body of the function " ++ n ++ " reads " ++ t ++ (if t = w then "" else ", which can be " ++ w) ++ ", and a node of this project writes that table or view" ++ bodyWay).or
    ((unclear? ns).map fun x => "what the body of the function " ++ n ++ " reads cannot be decided: it reads " ++ x ++
      ". An external contract can be used only where it is known that the function reads nothing that the pipeline writes: write every table as project.dataset.table, and what is no table (metadata, a model, a property graph, EXTERNAL_QUERY) in the statement that calls the function")).or
    ((routineNames ns).findSome? fun g =>
      if !fs.contains g then some ("the functions that " ++ n ++ " calls could not be followed to their end, at " ++ g)
      else if bs.any fun b => mayName g b.1 then none
      else (made.find? (mayName g)).map fun m => "the body of the function " ++ n ++ " calls " ++ g ++ ", and an operation of this project makes " ++ m ++
        ", outside the dependency closure, so that the tables it reads are not known. Declare that operation as a dependency of the operation that makes " ++ n)

/-- 意味: 関数 `f` の契約を使えない理由。`f` か、それが呼ぶ関数の本体が、プロジェクトのノードが書くテーブルかビューを読むか、何を読むかが決まらないこと。無ければ「なし」。 -/
def bodyFault? (written made : List String) (bs : Bodies) (f : String) : Option String :=
  let fs := reached bs f
  if !fs.contains f then some ("the functions that " ++ f ++ " calls could not be followed") else
  fs.findSome? fun g => bs.findSome? fun b => if mayName g b.1 then oneFault? written made bs fs b.1 b.2 else none

/-- 題名: 契約を使えない理由が無い関数は、呼ぶ関数を通しても、プロジェクトのノードが書くテーブルやビューを読まない

変数:
* `written` — プロジェクトのノードが書くテーブルとビューの名前
* `made` — プロジェクトのノードが作る関数の名前
* `bs` — 関数の名前と、本体に書かれた名前
* `f` — 契約の相手の関数
* `t` — 本体に書かれたテーブルの名前
* `w` — ノードが書くテーブル -/
theorem reads_apart {written made : List String} {bs : Bodies} {f t w : String} (h : bodyFault? written made bs f = none) (ht : Reads bs f t) (hw : w ∈ written) :
    mayRead t w = false := by
  unfold bodyFault? at h
  dsimp only at h
  split at h
  · cases h
  rename_i h1
  have h0 : f ∈ reached bs f := by simpa using h1
  clear h1
  generalize reached bs f = fs at h h0
  have key : ∀ g ∈ fs, ∀ b ∈ bs, mayName g b.1 = true → ∀ ns, b.2 = some ns → (∀ x ∈ bodyTables ns, mayRead x w = false) ∧ ∀ x ∈ routineNames ns, x ∈ fs := by
    intro g hg b hb hn ns he
    have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h g hg) b hb
    rw [ite_eq_left hn, he] at h1
    unfold oneFault? at h1
    simp only [Option.or_eq_none_iff] at h1
    obtain ⟨⟨h2, -⟩, h3⟩ := h1
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h2 x hx)) w hw
      simpa using this
    · have := List.findSome?_eq_none_iff.1 h3 x hx
      split at this
      · cases this
      · rename_i h4; simpa using h4
  clear h
  induction ht with
  | here hb hn he hx => exact (key _ h0 _ hb hn _ he).1 _ hx
  | through hb hn he hg _ ih => exact ih ((key _ h0 _ hb hn _ he).2 _ hg)

/-- 題名: 読みうると判定しないテーブルの名前は、既定のプロジェクトが何であっても、別のテーブルを指す

変数:
* `t` — 本体に書かれたテーブルの名前
* `w` — ノードが書くテーブル
* `p`、`q` — それぞれの名前を書いた文を実行するプロジェクト -/
theorem apart_resolved {t w : String} (h : mayRead t w = false) (p q : String) : GoogleSql.resolved p (tableBase t) ≠ GoogleSql.resolved q w := fun he => by
  have := GoogleSql.mayName_iff.2 (.inr ⟨p, q, he⟩)
  simp [mayRead, this] at h

#guard (bodyFault? ["p.mart.sales"] [] [("p.f.a", some [("function", "p.f.b")]), ("p.f.b", some [("path_expr", "mart.Sales")])] "p.f.a").isSome &&
    (bodyFault? ["p.mart.sales_2024"] [] [("p.f.a", some [("path_expr", "p.mart.sales_*")])] "p.f.a").isSome &&
    bodyFault? ["p.mart.sales"] [] [("p.f.a", some [("function", "p.f.b")]), ("p.f.b", some [("path_expr", "p.raw.orders")])] "p.f.a" == none

end Flowtract.Translate

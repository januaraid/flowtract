import Flowtract.GoogleSql.Tree.Script.Body
import Flowtract.Adapter.Library

/-!
# Flowtract.Translate.BodyReads — no contract is used for a function that reads what the pipeline writes

An external contract is a premise. The owner's rule is that no premise is stated about data the pipeline makes itself. A function whose body reads a table or a view of the
pipeline gives results that depend on such data, so a contract about it would be such a premise. The conversion therefore refuses it (4), and it refuses as well where the names
in the body do not decide what is read. The tables are looked for through the other functions that the body calls (`Reached`). Where such a function may be one that a node outside the dependency closure
makes, its body is not seen here, although the artifact has it; this is refused as well.

Open work: such a function has a meaning, that of its query on the tables of the run. To read it (put the query in the place of the call, as the analyzer does for scalar
functions) is the better way out than this refusal; it needs a statement for `CREATE TABLE FUNCTION` in the requests to the analyzer and a rule for a query over parameters.
-/

namespace Flowtract.Translate
open Flowtract.GoogleSql (mayName routineParts)
open Flowtract.GoogleSql.Tree (BodyNames bodyTables routineNames unclear? tableBase)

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

/-- **What a function calls, through every function it calls.**

意味: 関数の名前 `g` が、`f` であるか、`f` の本体か、それが呼ぶ関数の本体（何段でも）で呼ばれること。同じ関数でありうる定義は、すべてたどる。 -/
inductive Reached (bs : Bodies) (f : String) : (g : String) → Prop
  | self : Reached bs f f
  | call {g h : String} {b : String × Option BodyNames} {ns : BodyNames} : Reached bs f g → b ∈ bs → mayName g b.1 = true → b.2 = some ns → h ∈ routineNames ns → Reached bs f h

/-- 意味: 関数と手続きの名前と、それを作るノードの名前の並び。 -/
abbrev Makers := List (String × String)

/-- 意味: 関数の名前の並び `fs` に、それぞれの本体が呼ぶ関数の名前を加えたもの。 -/
def callsFrom (bs : Bodies) (fs : List String) : List String :=
  (fs ++ fs.flatMap fun f => (bs.filter fun b => mayName f b.1).flatMap fun b => (b.2.map routineNames).getD []).eraseDups

/-- 意味: 関数 `f` から、本体の呼び出しをたどって着く関数の名前。すべてに着いたかどうかは、`bodyFault?` が確かめる。 -/
def reached (bs : Bodies) (f : String) : List String := (List.range (bs.length + 1)).foldl (fun fs _ => callsFrom bs fs) [f]

/-- 意味: 関数を断る文に添える、できること。 -/
def bodyWay : String :=
  ". No external contract is accepted here, because no premise may be stated about data that the pipeline makes itself. Write the query of the function into the statements that call it, or make it a table or a view of the project that they read"

/-- 意味: 着いた関数の、名前 `n` の定義の本体 `body` に、契約を使えない理由があれば、その文。`written` は、プロジェクトのノードが書くテーブルとビュー、`made` は、プロジェクトのノードが作る関数、
`outside` は、そのうち依存閉包の外のノードが作るもの、`fs` は、着いた関数のすべて。 -/
def oneFault? (written : List String) (made outside : Makers) (bs : Bodies) (fs : List String) (n : String) (body : Option BodyNames) : Option String :=
  match body with
  | none => some ("what the body of the function " ++ n ++ " reads is not known, because the text of an EXECUTE IMMEDIATE makes it" ++ bodyWay)
  | some ns =>
    (((bodyTables ns).findSome? fun t => (written.find? (mayRead t)).map fun w =>
      "the body of the function " ++ n ++ " reads " ++ t ++ (if t = w then "" else ", which can be " ++ w) ++ ", and a node of this project writes that table or view" ++ bodyWay).or
    ((unclear? ns).map fun x => "what the body of the function " ++ n ++ " reads cannot be decided: it has " ++ x ++
      ". An external contract can be used only where it is known that the function reads nothing that the pipeline writes: write every table as project.dataset.table, and what is no table (metadata, a model, a property graph, EXTERNAL_QUERY) in the statement that calls the function")).or
    ((routineNames ns).findSome? fun g =>
      if !fs.contains g then some ("the functions that " ++ n ++ " calls could not be followed to their end, at " ++ g)
      else ((outside.find? (mayName g ·.1)).or (if bs.any fun b => mayName g b.1 then none else made.find? (mayName g ·.1))).map fun m =>
        "the body of the function " ++ n ++ " calls " ++ g ++ ", and " ++ m.2 ++ " of this project makes " ++ m.1 ++
          ", which is not among the functions that the dependency closure makes, so that the tables it reads are not known. If " ++ m.2 ++ " is a node, declare it as a dependency of the node that makes " ++ n ++
          "; if it is a hook of the whole project, no node can wait for it: make the function in a node, or in a hook on-run-start that is a plain list of statements and the only one to make it, with CREATE OR REPLACE FUNCTION")

/-- 意味: 関数 `f` の契約を使えない理由。`f` か、それが呼ぶ関数の本体が、プロジェクトのノードが書くテーブルかビューを読むか、何を読むかが決まらないこと。無ければ「なし」。 -/
def bodyFault? (written : List String) (made outside : Makers) (bs : Bodies) (f : String) : Option String :=
  let fs := reached bs f
  if !fs.contains f then some ("the functions that " ++ f ++ " calls could not be followed") else
  fs.findSome? fun g => bs.findSome? fun b => if mayName g b.1 then oneFault? written made outside bs fs b.1 b.2 else none

/-- **Every body that is reached is seen, and reads nothing of the pipeline.**

題名: 契約を使えない理由が無い関数では、その関数と、呼ぶ関数を何段でもたどって着くどの関数についても、依存閉包の文が作る定義の本体は、書かれた名前が分かり、何を読むかが決まり、プロジェクトのノードが書くテーブルやビューを読まず、依存閉包の外のノードが作る関数を呼ばない

言語が SQL でない本体では、書かれた名前は、その言語だけである。

変数:
* `written` — プロジェクトのノードが書くテーブルとビューの名前
* `made` — プロジェクトのノードが作る関数
* `outside` — そのうち、依存閉包の外のノードが作るもの
* `bs` — 関数の名前と、本体に書かれた名前
* `f` — 契約の相手の関数
* `g` — `f` から着く関数
* `b` — `g` でありうる定義
* `ns` — その本体に書かれた名前
* `t` — 本体に書かれたテーブルの名前
* `w` — ノードが書くテーブル
* `h` — 本体が呼ぶ関数
* `m` — 依存閉包の外で作られる関数 -/
theorem reached_apart {written : List String} {made outside : Makers} {bs : Bodies} {f g : String} (hf : bodyFault? written made outside bs f = none) (hg : Reached bs f g) :
    ∀ b ∈ bs, mayName g b.1 = true → ∃ ns, b.2 = some ns ∧ unclear? ns = none ∧ (∀ t ∈ bodyTables ns, ∀ w ∈ written, mayRead t w = false) ∧
      ∀ h ∈ routineNames ns, ∀ m ∈ outside, mayName h m.1 = false := by
  unfold bodyFault? at hf
  dsimp only at hf
  split at hf
  · cases hf
  rename_i h1
  have h0 : f ∈ reached bs f := by simpa using h1
  clear h1
  generalize reached bs f = fs at hf h0
  have key : ∀ g ∈ fs, ∀ b ∈ bs, mayName g b.1 = true → ∃ ns, b.2 = some ns ∧ unclear? ns = none ∧ (∀ t ∈ bodyTables ns, ∀ w ∈ written, mayRead t w = false) ∧
      ∀ h ∈ routineNames ns, h ∈ fs ∧ ∀ m ∈ outside, mayName h m.1 = false := by
    intro g hg b hb hn
    have h1 := List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 hf g hg) b hb
    rw [ite_eq_left hn] at h1
    unfold oneFault? at h1
    split at h1
    · cases h1
    rename_i ns he
    simp only [Option.or_eq_none_iff] at h1
    obtain ⟨⟨h2, h4⟩, h3⟩ := h1
    refine ⟨ns, he, Option.map_eq_none_iff.1 h4, fun t ht w hw => ?_, fun x hx => ?_⟩
    · simpa using List.find?_eq_none.1 (Option.map_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h2 t ht)) w hw
    · have := List.findSome?_eq_none_iff.1 h3 x hx
      split at this
      · cases this
      · rename_i h5
        refine ⟨by simpa using h5, fun m hm => ?_⟩
        simpa using List.find?_eq_none.1 (Option.or_eq_none_iff.1 (Option.map_eq_none_iff.1 this)).1 m hm
  have hin : g ∈ fs := by
    clear hf
    induction hg with
    | self => exact h0
    | call _ hb hn he hh ih =>
      obtain ⟨ns, h1, -, -, h2⟩ := key _ ih _ hb hn
      rw [he] at h1; cases h1
      exact (h2 _ hh).1
  intro b hb hn
  obtain ⟨ns, h1, h2, h3, h4⟩ := key g hin b hb hn
  exact ⟨ns, h1, h2, h3, fun h hh => (h4 h hh).2⟩

/-- 題名: 読みうると判定しないテーブルの名前は、既定のプロジェクトが何であっても、別のテーブルを指す。ワイルドカードの名前なら、その始まりは、テーブルの名前の始まりではない

述べていないこと: 値の分からない文字のある名前（`GoogleSql.hidden`）が、別の文字で何を表すか。そのような名前は、同じでありうると判定すれば断る（`GoogleSql.hiddenName`）。

変数:
* `t` — 本体に書かれたテーブルの名前。例: `p.raw.events_*`
* `w` — ノードが書くテーブル
* `p`、`q` — それぞれの名前を書いた文を実行するプロジェクト
* `a`、`d` — プロジェクトとデータセット
* `n`、`n'` — 名前の最後の部分
* `pre` — ワイルドカードの `*` より前 -/
theorem apart_resolved {t w : String} (h : mayRead t w = false) (p q : String) :
    GoogleSql.resolved p (tableBase t) ≠ GoogleSql.resolved q w ∧
    ∀ a d n n' : String, ∀ pre, GoogleSql.resolved p t = [a, d, n] → n.toList = pre ++ ['*'] → GoogleSql.resolved q w = [a, d, n'] → ¬ pre <+: n'.toList := by
  unfold mayRead at h
  rw [Bool.or_eq_false_iff] at h
  refine ⟨fun he => ?_, fun a d n n' pre h1 h2 h3 h4 => ?_⟩
  · rw [GoogleSql.mayName_iff.2 (.inr ⟨p, q, he⟩)] at h; exact absurd h.1 (by simp)
  · have h5 := h.2
    unfold wildOver at h5
    unfold GoogleSql.resolved at h1 h3
    have h6 : pre.isPrefixOf n'.toList = true := List.isPrefixOf_iff_prefix.2 h4
    have key : ∀ m m' : String, m = n → m' = n' → (m.toList.getLast? == some '*' && m.toList.dropLast.isPrefixOf m'.toList) = true := by
      rintro _ _ rfl rfl; simp [h2, h6]
    split at h1 <;> split at h3 <;> (try simp only [List.cons.injEq, and_true] at h1) <;> (try simp only [List.cons.injEq, and_true] at h3)
    · rw [‹routineParts t = _›, ‹routineParts w = _›] at h5; simp [key _ _ h1.2.2 h3.2.2, h1.2.1, h3.2.1] at h5
    · rw [‹routineParts t = _›, h3] at h5; simp [key _ _ h1.2.2 rfl, h1.2.1] at h5
    · rw [h1, ‹routineParts w = _›] at h5; simp [key _ _ rfl h3.2.2, h3.2.1] at h5
    · rw [h1, h3] at h5; simp [key _ _ rfl rfl] at h5

#guard bodyFault? ["p.mart.sales"] [] [] [("p.f.a", some [("function", "p.f.b")]), ("p.f.b", some [("table", "p.raw.orders"), ("table", "sales")])] "p.f.a" == none &&
    (bodyFault? ["p.mart.sales"] [] [] [("p.f.a", some [("function", "p.f.b")]), ("p.f.b", some [("table", "mart.Sales")])] "p.f.a").isSome &&
    (bodyFault? ["p.mart.sales_2024"] [] [] [("p.f.a", some [("table", "p.mart.sales_*")])] "p.f.a").isSome &&
    (bodyFault? [] [("p.f.b", "p.ops.b")] [("p.f.b", "p.ops.b")] [("p.f.a", some [("function", "f.b")])] "p.f.a").isSome

end Flowtract.Translate

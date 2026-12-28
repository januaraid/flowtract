import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.GoogleSql.Tree.Script.Body — what the body of a function names

A function that stays and has an external contract is used through that contract; its body gets no meaning. Which tables the body reads still matters: a contract is a premise,
and a premise is never stated about data that the pipeline makes itself. The names come from the tree of the official parser (`bodyNames`), which exists for every body in
SQL, also where the analyzer resolves none (a parameter of `ANY TYPE`, a table function). The code of a function in another language, or behind a connection, has no names here.

**Which nodes can name a table, a function or a model is not listed here.** It is what `Tree.Marks` says of the pinned descriptors (`settledFields`, `nodeKind`), the same that the names
of the statements are checked with. A node of a kind it does not know is `unclear`, and so the body is refused; it is never one that reads nothing (`names_shown`). Nothing is trusted for this
beyond what stands in `Tree.Marks`: that the parser says what is written.

**A name of one word in FROM is no table.** BigQuery makes no function whose body names a table without its dataset: it refused every one of the four forms tried, also where a table of that name was
in the dataset of the function, and where the word is a `WITH` name used outside the query that defines it (research/googlesql-full/bigquery-d20, one run each); it asks the same of the body
of a procedure (`Script.unseenName`). So such a word is a `WITH` name or a parameter wherever the function exists. A name of two words can be a table or an array column of an alias (`o.items`); it counts as a table.
-/

namespace Flowtract.GoogleSql.Tree
open Flowtract.Proto (Msg Descriptors)
open Flowtract.GoogleSql.Analyzer (isSyntax holdsContent pinnedKinds)

/-! ## Every name is there -/

theorem held_named {x : Msg} {f label : String} {u : FieldUse} {w : WrittenName} (hu : (u, label) ∈ [(FieldUse.table, "table"), (.function, "function"), (.model, "model")])
    (h : fieldUse (fieldKey x.type) f = some u) (hw : w ∈ namesAt x f) :
    (match w.name with | some n => (label, n) | none => ("unclear", "a name that cannot be read")) ∈ nodeNames x := by
  have key : (match w.name with | some n => (label, n) | none => ("unclear", "a name that cannot be read")) ∈
      ((placesOf u).filter (·.1 == fieldKey x.type)).flatMap fun p => (namesAt x p.2).map fun w =>
        match w.name with | some n => (label, n) | none => ("unclear", "a name that cannot be read") :=
    List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨place_listed h, by simp⟩, List.mem_map.2 ⟨w, hw, rfl⟩⟩
  unfold nodeNames
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hu
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ key))
  · exact List.mem_append_left _ (List.mem_append_right _ key)
  · exact List.mem_append_right _ key

/-- **What the body names is seen, or the body is unclear.** The fields that can hold a name are computed from the descriptors with which the answer of the parser is read; no person chose them.

題名: 本体に「分からないもの」が無ければ、本体のどの節も知っている種類であり、名前、型、文字列を持つどの項目も何を持つかが決めてあり、テーブル、関数、モデルの名前は、どれも、本体に書かれた名前に入っている

変数:
* `ds` — 答えを読むのに使う記述子
* `b` — 本体の構文木
* `x` — その中の、どの深さかにある節
* `d` — 節の型
* `f` — 節の項目
* `u`、`label` — 項目が何の名前を持つかと、それを表す語
* `w` — 項目に書かれた名前 -/
theorem names_shown {ds : Descriptors} (hp : ds.syntaxKinds = pinnedKinds) {b x : Msg} (hx : Within x b) (hn : ∀ n ∈ partNames b, n.1 ≠ "unclear") :
    nodeKind x ≠ .unknown ∧
    (∀ d ∈ ds.messages.toList, isSyntax d.name = true → x.type = d.name → ∀ f ∈ d.fields.toList, holdsContent d.name f = true → (x.get? f.name).isSome = true →
      ∃ u, fieldUse (fieldKey x.type) f.name = some u) ∧
    ∀ u label, (u, label) ∈ [(FieldUse.table, "table"), (.function, "function"), (.model, "model")] → ∀ f, fieldUse (fieldKey x.type) f = some u →
      ∀ w ∈ namesAt x f, ∃ n, w.name = some n ∧ (label, n) ∈ partNames b := by
  have hin : ∀ n ∈ nodeNames x, n ∈ partNames b := fun n h => List.mem_flatMap.2 ⟨x, subs_all hx, h⟩
  have hk : nodeKind x ≠ .unknown := fun h => hn _ (hin ("unclear", _) (by
    unfold nodeNames
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by rw [ite_eq_left h]; exact .head _)))))) rfl
  refine ⟨hk, fun d hd hs ht f hf hc hv => (content_settled hp hd hs hf hc ht hv).resolve_left hk, fun u label hu f hf w hw => ?_⟩
  have h1 := hin _ (held_named hu hf hw)
  cases hw : w.name with
  | none => rw [hw] at h1; exact absurd rfl (hn _ h1)
  | some n => rw [hw] at h1; exact ⟨n, rfl, h1⟩

/-! ## What the names mean -/

/-- 意味: 本体が、言語 `l` の関数か、リモートの関数で、中が見えなければ、その言語。 -/
def languageOf? (ns : BodyNames) : Option String := ns.lookup "language"

/-- 意味: 名前 `t` のうち、分割を選ぶ `$` より前。 -/
def tableBase (t : String) : String := String.ofList (t.toList.takeWhile (· ≠ '$'))

/-- 意味: 本体の問い合わせが、テーブルかビューとして読む名前。本体の中のもの（`WITH` の名前、引数、配列の列）も入る。 -/
def bodyTables (ns : BodyNames) : List String := ((ns.filter (·.1 == "table")).map (·.2)).eraseDups

/-- 意味: 本体が呼ぶ、データセットの中の関数と表関数の名前。`SAFE.` は除く。BigQuery の関数は、名前空間の付いたもの（`NET.HOST` など）も入らない。 -/
def routineNames (ns : BodyNames) : List String :=
  ((ns.filter (·.1 == "function")).filterMap fun x =>
    let l := x.2.toList
    let n := if (l.take 5).map Char.toUpper == "SAFE.".toList then String.ofList (l.drop 5) else x.2
    match routineParts n with
    | [] | [_] => none
    | [d, _] => if functionSpaces.any (·.toLower == d) then none else some n
    | _ => some n).eraseDups

/-- 意味: 本体が読むものを決められない所と、その言葉。無ければ「なし」。知らない節、読めない名前、データセットの情報（`INFORMATION_SCHEMA` など）、モデル、外部のデータベースへの問い合わせがある。 -/
def unclear? (ns : BodyNames) : Option String :=
  (ns.findSome? fun x =>
    if x.1 == "unclear" then some x.2
    else if x.1 == "model" then some ("the model " ++ x.2)
    else if x.1 == "function" && x.2.toUpper == "EXTERNAL_QUERY" then some "EXTERNAL_QUERY"
    else none).or
  ((bodyTables ns).findSome? fun t =>
    match routineParts t with
      | [] | [_] => none
      | l => if (t.splitOn ".").any fun p => p.toUpper == "INFORMATION_SCHEMA" || p.startsWith "__" then some ("the metadata " ++ t)
        else match l with
          | p :: _ :: _ :: _ => if '.' ∈ p.toList && ':' ∉ p.toList then some ("the name " ++ t ++ ", which has more than three parts") else none
          | _ => none)

theorem unclear?_none {ns : BodyNames} (h : unclear? ns = none) : ∀ n ∈ ns, n.1 ≠ "unclear" := fun n hn he => by
  have h1 := List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).1 n hn
  simp [he] at h1

/-- 意味: 本体が読むテーブルかビューでありうる名前。1 語の名前は、本体の中のものなので、入らない。 -/
def outerTables (ns : BodyNames) : List String := (bodyTables ns).filter fun t => 1 < (routineParts t).length

/-- **The premise of a contract about a function whose body is seen.** Behind a call this text stands in a report only if the pipeline makes none of these tables
(`Translate.bodyFault?`).

意味: 残る関数 `name` を作る文の本体が、テーブルを読むか、データセットの中の関数を呼ぶときに、その契約について、外部で確認する前提の文。 -/
def bodyNote (name tables routines : String) : String :=
  "The body of the function " ++ name ++ " reads the tables [" ++ tables ++ "] (a name of two words can also be an array column of an alias) and calls the functions [" ++ routines ++
    "]. Flowtract uses the external contract about the function, not the body. Confirm outside that the function gives what the contract says for the content that these tables have in this run, and that no function in the second list whose definition is not in this project reads a table or a view that this pipeline writes."

/-- 意味: 残る関数 `name` の本体の中が見えないときに、その契約について、外部で確認する前提の文。`language` は、その言語。 -/
def closedBodyNote (name language : String) : String :=
  "The body of the function " ++ name ++ " cannot be looked into (the language " ++ language ++
    "). Confirm outside that the function reads no table or view that this pipeline writes, also not through a connection or another service: what such a function gives would depend on data that the pipeline makes itself, and no external contract may state that."

/-- 意味: 本体を読まずに契約で使う関数 `name` について、本体に書かれた名前 `ns` から述べる前提の並び。本体がテーブルも、データセットの中の関数も名前で挙げなければ、無い。 -/
def bodyNotes (name : String) (ns : BodyNames) : List String :=
  match languageOf? ns with
  | some l => [closedBodyNote name l]
  | none => match outerTables ns, routineNames ns with
    | [], [] => []
    | ts, fs => [bodyNote name (", ".intercalate ts) (", ".intercalate fs)]

#guard outerTables [("table", "a"), ("table", "p.raw.orders"), ("table", "o.items"), ("function", "p.f.g")] == ["p.raw.orders", "o.items"]
#guard routineNames [("function", "SAFE.p.f.g"), ("function", "NET.HOST"), ("function", "upper"), ("function", "f.h")] == ["p.f.g", "f.h"]
#guard (unclear? [("table", "p.raw.INFORMATION_SCHEMA.TABLES")]).isSome && (unclear? [("table", "orders")]).isNone && (unclear? [("table", "raw.orders")]).isNone && (unclear? [("unclear", "x")]).isSome

end Flowtract.GoogleSql.Tree

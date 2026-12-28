import Flowtract.Obligation
import Flowtract.Translate.ReadNames
import Flowtract.Adapter.Logs

/-!
# Flowtract.Verify.ReadNames — the names of the readings, where an author writes them

`Translate.ReadNames` gives the names. Here: what an assumption may declare, and which names a statement may look up. With the plain name of an input that several
statements read, a statement is proved only if it holds whichever reading is meant, and the report says so.
-/

namespace Flowtract.Verify

open Flowtract.GoogleSql.Core
open Flowtract.Translate (InputNames WrittenInRun rowsBefore)

/-! ## What an assumption declares -/

/-- 意味: 前提の宣言するテーブルの名前の、誤り。

* `plain` — 複数の文が読む入力 `t` を、テーブル名だけで挙げ、読み取り `names` のすべてを挙げてはいない
* `gone` — 入力 `t` の読み取りを指す形の名前 `name` が、読み取りの名前 `names` のどれでもない
* `made` — 要件の文が内容を引く名前 `name` が、パイプラインが途中で作るテーブルを指す。`names` は、文が使える名前
* `final` — 要件の文が内容を引く名前 `name` が、対象そのものを指し、対象は実行の前の状態を持たない
* `written` — 前提の宣言する名前 `name` のテーブルに、読むより先に、同じ実行で、`before` が書くか、`perhaps` が書いたかもしれない。`free` は、同じ入力の、そうでない読み取りの名前
* `nowhere` — 要件の文が内容を引く名前 `name` が、入力でも、宣言されたテーブルでも、実行の前の状態でもない。`names` は、文が使える名前 -/
inductive NameFault where
  | plain (t : String) (names : List String)
  | gone (name t : String) (names : List String)
  | made (name : String) (names : List String)
  | final (name : String)
  | nowhere (name : String) (names : List String)
  | unread (name : String) (names : List String)
  | untimed (name : String) (names : List String)
  | written (name : String) (before perhaps free : List String)
  deriving DecidableEq, Repr

/-- 意味: 宣言された名前 `n` が、入力 `x` について誤っていれば、その誤り。`declared` は、同じ前提の宣言する名前のすべて、`known` は、入力とその読み取りの名前のすべて。 -/
def nameFault? (known declared : List String) (n : String) (x : InputNames) : Option NameFault :=
  if n = x.table then
    if x.several && !x.names.all declared.contains then some (.plain x.table x.names) else none
  else if (x.table ++ "@").toList.isPrefixOf n.toList && !known.contains n then some (.gone n x.table x.names)
  else none

/-- 意味: 入力とその読み取りの名前のすべて。過去の時点の内容の名前（`raw.orders@past:…`）は、それ自身が入力の名前である。 -/
def knownNames (inputs : List InputNames) : List String := inputs.flatMap fun x => x.table :: x.names

/-- 意味: 前提の宣言する名前 `declared` の、最初の誤り。 -/
def declaredFault? (inputs : List InputNames) (declared : List String) : Option NameFault :=
  declared.findSome? fun n => inputs.findSome? (nameFault? (knownNames inputs) declared n)

/-- 題名: 前提の宣言する名前に誤りが無いなら、複数の文が読む入力をテーブル名だけで挙げる前提は、その読み取りのすべてを挙げており、読み取りを指す形の名前は、どれも入力かその読み取りの名前である

変数:
* `inputs` — 入力と、その読み取りの名前
* `declared` — 前提の宣言するテーブルの名前 -/
theorem declaredFault_none {inputs : List InputNames} {declared : List String} (h : declaredFault? inputs declared = none) {x : InputNames} (hx : x ∈ inputs) :
    (x.table ∈ declared → x.table ∉ x.names → ∀ r ∈ x.names, r ∈ declared) ∧
      ∀ n ∈ declared, (x.table ++ "@").toList <+: n.toList → n ∈ knownNames inputs := by
  have key : ∀ n ∈ declared, nameFault? (knownNames inputs) declared n x = none := fun n hn => List.findSome?_eq_none_iff.1 (List.findSome?_eq_none_iff.1 h n hn) x hx
  refine ⟨fun ht hs r hr => ?_, fun n hn hp => ?_⟩
  · have := key _ ht
    by_cases hd : r ∈ declared
    · exact hd
    · have hc : (!x.names.contains x.table && !x.names.all declared.contains) = true := by
        rw [Bool.and_eq_true]
        exact ⟨by simpa using hs, by simpa using ⟨r, hr, hd⟩⟩
      simp only [nameFault?, ↓reduceIte, InputNames.several, hc] at this
      cases this
  · by_cases hne : n = x.table
    · subst hne; exact List.mem_flatMap.2 ⟨x, hx, List.mem_cons_self⟩
    have := key _ hn
    simp only [nameFault?, hne, ↓reduceIte] at this
    split at this
    · cases this
    · rename_i hc
      by_cases hd : n ∈ knownNames inputs
      · exact hd
      · exact absurd (show ((x.table ++ "@").toList.isPrefixOf n.toList && !(knownNames inputs).contains n) = true by
          rw [Bool.and_eq_true]
          exact ⟨List.isPrefixOf_iff_prefix.2 hp, by simpa using hd⟩) hc

/-- 意味: 前提の宣言する名前 `declared` のうち、`held`（読まれる入力とその読み取り、実行の前の状態）に無い最初のもの。 -/
def unreadFault? (held declared : List String) : Option NameFault := (declared.find? fun n => !held.contains n).map (.unread · held)

/-- 題名: 前提の宣言する名前に、読まれないテーブルについての誤りが無いのは、どれも、パイプラインに与えられるテーブルの名前であるときに限る

変数:
* `held` — 読まれる入力とその読み取り、実行の前の状態の名前
* `declared` — 前提の宣言するテーブルの名前。例: `raw.orders@mart.sales` -/
theorem unreadFault_none {held declared : List String} : unreadFault? held declared = none ↔ ∀ n ∈ declared, n ∈ held := by
  simp [unreadFault?]

/-- **An assumption is about rows from before the run only.** Where the text of an entry of the project shows that it writes the table, and it is not certain that it does so after the reading, the rows found
there may be rows of this run. What they are like follows from what writes them and is no premise. It makes no difference whether the write is known to come before or only possible, and who writes.

意味: 前提の宣言する名前 `declared` のうち、この実行の文が先に書くか、書いたかもしれないテーブルを指しうる最初のもの（`WrittenInRun.untouched` でないもの）。書くことが文に見える要素についてだけ調べる。実行するもののすべては
成果物から分からない要素は、警告と、外部で確認する前提に名前が挙がる。 -/
def writtenFault? (inputs : List InputNames) (kept : List (String × WrittenInRun)) (declared : List String) : Option NameFault :=
  declared.findSome? fun n => let ws := rowsBefore inputs kept n
    if ws.all (·.untouched) then none else
      some (.written n ((if ws.any (·.own) then ["an earlier statement of the node that reads it"] else []) ++ (ws.flatMap (·.earlier)).eraseDups) (ws.flatMap (·.perhaps)).eraseDups
        ((inputs.filter fun x => x.table == Translate.inputNamed inputs n).flatMap fun x => x.names.filter fun m => (rowsBefore inputs kept m).all (·.untouched)))

/-- 題名: 前提の宣言する名前に、この実行の行についての誤りが無いのは、どの名前についても、読むより先に書くか、書いたかもしれないと文から分かる要素が、どの読み取りにも無いときに限る

変数:
* `inputs` — 入力と、その読み取りの名前
* `kept` — 実行をまたいで内容を持つテーブルに、この実行の文が先に書いていること
* `declared` — 前提の宣言するテーブルの名前 -/
theorem writtenFault_none {inputs : List InputNames} {kept : List (String × WrittenInRun)} {declared : List String} :
    writtenFault? inputs kept declared = none ↔ ∀ n ∈ declared, ∀ w ∈ rowsBefore inputs kept n, w.untouched = true := by
  unfold writtenFault?
  rw [List.findSome?_eq_none_iff]
  refine forall_congr' fun n => forall_congr' fun _ => ?_
  rw [← List.all_eq_true]
  dsimp only
  split <;> rename_i h
  · exact iff_of_true rfl h
  · exact iff_of_false nofun h

/-! ## What a statement looks up -/

/-- **A name a statement may not look up.** The database a statement speaks about has the inputs, their readings and the tables that are there
before the run. Under any other name it may hold anything or nothing, so a condition on it says nothing about the pipeline.

意味: 要件の文が内容を引く名前 `n` の、誤り。`held` は、証明目標のデータベースが内容を定める名前（入力とその読み取り、実行の前の状態）、`makes` は、パイプラインが
作るテーブルの名前、`target` は、対象の名前。宣言されたテーブルは、SQL が読まなくても、証明目標の入力になるので、`held` に入る（`Verify.unreadOf`）。 -/
def lookedFault? (inputs : List InputNames) (held makes : List String) (target n : String) : Option NameFault :=
  if held.contains n then none
  else match inputs.find? fun x => (x.table ++ "@").toList.isPrefixOf n.toList with
    | some x => some (.gone n x.table x.names)
    | none => some (if n = target then .final n else if makes.contains n then .made n held else .nowhere n held)

/-- 題名: 要件の文が内容を引く名前に誤りが無いのは、それが、証明目標のデータベースが内容を定める名前であるときに限る

変数:
* `inputs` — 入力と、その読み取りの名前
* `held` — 内容の定まる名前。例: `raw.orders`
* `makes` — パイプラインが作るテーブルの名前。例: `mart.customers`
* `target` — 対象の名前。例: `mart.sales`
* `n` — 文が内容を引く名前 -/
theorem lookedFault_none {inputs : List InputNames} {held makes : List String} {target n : String} : lookedFault? inputs held makes target n = none ↔ n ∈ held := by
  unfold lookedFault?
  split
  · rename_i h; simpa using h
  · rename_i h
    refine iff_of_false ?_ (by simpa using h)
    split <;> simp

/-- 意味: 名前 `n` の指す入力テーブル。読み取りの名前なら、その入力テーブル。ほかの名前なら、そのもの。作成者の前提（出どころ `o`）で、宣言する名前 `declared` に
誤りがあれば、無い。Flowtract が置くスキーマの前提は、テーブル名だけの内容についても、それぞれの読み取りの内容についても、1 つずつ述べるので、テーブル名だけでも誤りでない。 -/
def inputOf (inputs : List InputNames) (o : PremiseOrigin) (declared : List String) (n : String) : Option String :=
  if o = .author ∧ (declaredFault? inputs declared).isSome then none
  else some (Translate.inputNamed inputs n)

/-- 題名: 読み取りを取り違えうる名前を宣言する、作成者の前提は、受け付けられない

変数:
* `inputs` — 入力と、その読み取りの名前
* `declared` — 前提の宣言するテーブルの名前
* `n`、`t` — そのうちの名前と、それが指す入力テーブル -/
theorem inputOf_ok {inputs : List InputNames} {declared : List String} {n t : String} (h : inputOf inputs .author declared n = some t) :
    declaredFault? inputs declared = none := by
  unfold inputOf at h
  split at h
  · cases h
  · rename_i h1; simpa using h1

/-! ## What people read -/

/-- The names in a message. -/
def listed (ns : List String) : String := ", ".intercalate ns

def NameFault.text : NameFault → String
  | .untimed n [] => "the moment of the statement " ++ n ++ " is named, but no statement of this pipeline uses the current date or time"
  | .untimed n ns => n ++ " is no statement whose moment can be named. Those that use the current date or time, and the one that makes the target: " ++ listed ns
  | .plain t ns => "the assumption is about " ++ t ++ ", which several statements read, each perhaps with another content. Name the readings it is about: " ++ listed ns ++
      ". For a property that every reading has, such as unique order numbers, state Flowtract.Verify.everyRead with all of them; for other relations between the readings, from the weakest to the strongest, see docs/verify-guide.md 3.5. If it is not clear which reading is meant, ask the person who owns the requirement"
  | .gone n t ns =>
    if ns = [t] then n ++ " is no reading: only one statement reads " ++ t ++ " now, and its reading has the plain name " ++ t
    else if ns.isEmpty then n ++ " is no reading: no statement reads " ++ t
    else n ++ " is no reading of " ++ t ++ "; its readings are " ++ listed ns
  | .made n ns => "the statement looks up " ++ n ++ ", which the pipeline makes. A requirement speaks about the inputs and the final table: what holds of a table made on the way is said of the inputs it is made from. The names a statement can look up here: " ++ listed ns
  | .final n => "the statement looks up " ++ n ++ ", which is the target itself, and the target keeps no rows between runs. Speak of its rows as the output"
  | .nowhere n ns => "the statement looks up " ++ n ++ ", which is no declared table and no table the pipeline finds before the run, so a condition on it would say nothing about the pipeline. If it is a table from outside the project, declare its schema. If a node of the project makes it, the SQL of the target does not depend on that node: do not declare it as an input. The names a statement can look up here: " ++ listed ns
  | .unread n ns => "the assumption is about " ++ n ++ ", which no statement of the pipeline reads and which is no table with rows from before the run. An assumption can only be about what the pipeline is given. If the SQL read this table before, check whether a join was lost; if the name is misspelt, correct it. The names an assumption can be about here: " ++ listed ns
  | .written n bs ps fs => "the assumption is about " ++ n ++ (if bs.isEmpty then "" else ", which this run writes before it is read, or makes as an empty table where it is missing, by " ++ Translate.shownNames bs) ++
      (if ps.isEmpty then "" else (if bs.isEmpty then ", which " else ", and which ") ++ Translate.shownNames ps ++ " of the project can write or make too, so that the reading may find rows of this run, or an empty table: no declared order makes the writer run after the reading, or the writer makes a view or an external table there, through which a later run reads what it has itself just written") ++
      ". An assumption can only be about rows from before the run, and these may be rows of this run. What they are like follows from the statements that write them; and where a statement only makes the table if it is missing (CREATE TABLE IF NOT EXISTS), a first run finds no rows, whatever the assumption says. " ++
      (if fs.isEmpty then "" else "The readings of the table that no statement of the run writes before, about which an assumption can be: " ++ listed fs ++ ". ") ++
      "Ways out: make the table or view a node of the project (a model), so that its rows are derived from its SQL; or state the requirement so that it holds for any rows there; or, if the writer stores rows (no view, no external table) that are meant for the next run, make it run after the reader by a declared dependency (Dataform: dependencies; dbt: a hook after all models, on-run-end); or, if it only makes the table, take that statement out of the project and make the table outside it" ++
      (if (bs ++ ps).any fun x => Adapter.orderWay x "" != "" then "; or, for a statement in a procedure, whose calls have no declared place in the order, " ++ Adapter.orderWay (Adapter.callerOf "") "" else "") ++ ". " ++
      "Running after the reader is no way where the target itself is a view: it is read after the run, at any time, so that every write of the run comes first. Store the rows of the view in a table then"

/-! ## Examples -/

example : declaredFault? [⟨"a", ["a@x", "a@y"], [], [], [], []⟩] ["a"] = some (.plain "a" ["a@x", "a@y"]) ∧
    declaredFault? [⟨"a", ["a@x", "a@y"], [], [], [], []⟩] ["a", "a@x", "a@y"] = none ∧ declaredFault? [⟨"a", ["a"], [], [], [], []⟩] ["a@x"] = some (.gone "a@x" "a" ["a"]) ∧
    declaredFault? [⟨"a", ["a"], [], [], [], []⟩, ⟨"a@past:5", ["a@past:5"], [], [], [], []⟩] ["a@past:5"] = none := by decide +kernel

example : lookedFault? [⟨"a", ["a@x", "a@y"], [], [], [], []⟩] ["a", "a@x", "a@y"] ["m"] "o" "a@z" = some (.gone "a@z" "a" ["a@x", "a@y"]) ∧
    lookedFault? [⟨"a", ["a"], [], [], [], []⟩] ["a"] ["m"] "o" "m" = some (.made "m" ["a"]) ∧ lookedFault? [⟨"a", ["a"], [], [], [], []⟩] ["a"] ["m"] "o" "b" = some (.nowhere "b" ["a"]) ∧
    lookedFault? [⟨"a", ["a"], [], [], [], []⟩] ["a"] ["m", "o"] "o" "o" = some (.final "o") := by
  decide +kernel

end Flowtract.Verify

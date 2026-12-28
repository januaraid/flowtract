import Flowtract.GoogleSql.Tree.Script.Lossy
import Flowtract.GoogleSql.Tree.Script.Shared

/-!
# Flowtract.GoogleSql.Tree.Script.Plan — where the losses of a list of statements are written, and what is checked of them

* `planOf` writes the losses of every table a script or an operation makes or changes, in one pass: each table has one expiration, and a declared table that a statement of an operation has written
  is, from then on, the one the operation made, with the columns it has there.
* `planFits` is what the conversion checks of the statements that were read. `Script/Enough.lean` shows that, where it is true, nothing is left out, wherever rows go (`Script.Free`).
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 文に、`ess` の 1 つずつについて順に、走査で行が欠けていてもよいことを書き加えたもの。 -/
def Command.lossyAll (ess : List (List Fading)) (c : Command) : Command := ess.foldl (fun c es => c.lossy es) c

/-- 意味: 読んだ文 1 つと、それに書き加えたもの。時点を除いて、`Block` と同じ。 -/
structure Frame where
  read : Command
  within : List (List Fading)
  after : List (Target × Fading)

/-- 意味: 書き加えた後の文の並び。 -/
def Frame.written (f : Frame) : List Command := f.read.lossyAll f.within :: f.after.map fun x => x.1.loseRows x.2

/-- 意味: 在るテーブル `now` が、期限 `e` で失いうる行。 -/
def goes (e : Schema.Expiry) (now : Option Target) : List (Target × Fading) := (now.bind fun t => (t.fading e).map (t, ·)).toList

/-! ## What is known of the tables -/

/-- 意味: 文が、テーブル `n` を書くか消すこと。 -/
def Command.touches (c : Command) (n : String) : Bool := c.writes.contains n || c.dropped.contains n

/-- What is known of the tables before a statement.

意味: 文の前に分かっていること。
* `table` — スクリプトが作るか変えたか、初めから在ると分かっているテーブル
* `used` — スクリプトが書いたか消したこと
* `has` — テーブルが在るかどうか。分からなければ「なし」 -/
structure Known where
  table : String → Option Target
  used : String → Bool
  has : String → Option Bool

/-- 意味: 文の後に、テーブル `n` が在るかどうか。`h` は、文の前のもの。 -/
def Command.stands (n : String) (h : Option Bool) (c : Command) : Option Bool :=
  if c.dropped.contains n then some false else if c.writes.contains n then some true else h

/-- 意味: 文の後に分かっていること。ほかの者も書くテーブルは、スクリプトの中に残らない。 -/
def Known.after (ws : List String) (k : Known) (c : Command) : Known where
  table n := c.leaves n (k.table n)
  used n := k.used n || c.touches n && !ws.contains n
  has n := if ws.contains n then k.has n else c.stands n (k.has n)

/-- 意味: 文が、変数として `n` を設定すること。 -/
def Command.assigns (n : String) : Command → Bool
  | .set ns _ => ns.contains n
  | .gated _ c => c.assigns n
  | .dml .. | .create .. | .empty .. | .drop .. | .assert _ | .query .. => false

/-- **What the additions need of a statement**, beyond what they compute themselves.

意味: 文 `c` について、(1) 期限のあるテーブル `names` の名前を、変数として設定しない。(2) 在れば作らない文（`CREATE TABLE IF NOT EXISTS`）が、行の消えうるテーブルについてのものなら、それが在るかどうかが分かっている。
外でその行が消えうるテーブル（`outs`）なら、無いと分かっているか、スクリプトが、すでに書いたか消したものである。(3) `outs` のテーブルで、ほかの者も書くもの（`shared`）には、行を変えることと、
在ると分かっているので行わない `CREATE TABLE IF NOT EXISTS` のほかは、何もしない。`k` は、文の前に分かっていること、`E` は、スクリプトの前のこと。 -/
def Command.placeable (shared names : List String) (outs : List Fading) (E : String → Option Bool) (k : Known) (c : Command) : Bool :=
  names.all (fun n => !c.assigns n) &&
  (c.creates.all fun x => x.2.1 != .keep || shared.contains x.1 ||
    ((!(names.contains x.1 || outs.any (·.table == x.1)) || ((k.has x.1).or (if x.2.2 then some false else none)).isSome) &&
      (!outs.any (·.table == x.1) || k.has x.1 == some false || k.used x.1))) &&
  outs.all fun f => !shared.contains f.table || !c.touches f.table || c.target?.any (·.name == f.table) ||
    c.creates.any fun x => x.1 == f.table && x.2.1 == .keep && E f.table == some true

/-- 意味: 文の並びのどれも、テーブル `n` を、並びの中の文が初めて書くか消すまでは、読まないこと。`n` を初めて書く文も、それを読まない。 -/
def unseen (n : String) : List Command → Bool
  | [] => true
  | c :: cs => c.only (· != n) && (c.touches n || unseen n cs)

/-! ## The losses of several tables -/

/-- 意味: 文の前に分かっていること `k` のとき、文の走査に書き加える、消えうる行。`names` のうち、在ると分かっているテーブルのものと、`outs` のうち、まだどの文も書いていないテーブルのもの。 -/
def addedIn (names : List String) (age : String → Schema.Expiry) (outs : List Fading) (k : Known) : List Fading :=
  names.flatMap (fun n => ((k.table n).bind (Target.fading (age n))).toList) ++ outs.filter fun f => !k.used f.table

/-- 意味: 文 `c` の後に書き加える、`names` のテーブルから消えうる行。1 つの SQL の文の一部である計算（`Command.isBeside`）の後には、書き加えない。 -/
def addedAfter (names : List String) (age : String → Schema.Expiry) (k : Known) (c : Command) : List (Target × Fading) :=
  if c.isBeside then [] else names.flatMap fun n => goes (age n) (c.leaves n (k.table n))

/-- 意味: 最初の文の前に書き加える、消えうる行。`table` は、`names` のうち、最初の文の前に在ると分かっているテーブル。 -/
def addedFirst (names : List String) (age : String → Schema.Expiry) (table : String → Option Target) : List (Target × Fading) := names.flatMap fun n => goes (age n) (table n)

/-- 意味: 最初の文の前に、テーブル `table` が在ると分かっていること。それは、スクリプトが初めから変えるものとして扱う。`E` は、スクリプトの前にテーブルが在るかどうか。 -/
def Known.first (table : String → Option Target) (E : String → Option Bool) : Known := ⟨table, fun n => (table n).isSome, E⟩

/-- 意味: ほかの者も書くテーブル `ws` と、その写し。スクリプトがそれを書いても、後の文は、外に在る内容を読む。 -/
def aside (ws : List String) : List String := ws ++ ws.map copyName

/-- **The losses of every table, statement by statement.**

意味: 文の並びのそれぞれに書き加えるもの。`names` は、スクリプトの作るか変えるテーブルのうち、期限のあるかもしれないもの、`age` は、その期限、`outs` は、文が読むだけのテーブルの消えうる行。文の走査には `addedIn` の行を、
文の後には `addedAfter` の行を書き加える。`ws` は、書かれても、後の文が外に在る内容を読むテーブル（`aside`）。 -/
def planOf (ws names : List String) (age : String → Schema.Expiry) (outs : List Fading) : Known → List Command → List Frame
  | _, [] => []
  | k, c :: cs => ⟨c, [addedIn names age outs k], addedAfter names age k c⟩ :: planOf ws names age outs (k.after ws c) cs

/-- **The list that is written for a script.** Statements that change a table that others write too work on a copy; the rows that can go are gone before the first statement, in every scan and after every statement.

意味: 読んだ文 `cs` に、ほかの者も書くテーブル `ws` の写しと、行が期限で消えることを書き加えた並び。`k` は、最初の文の前に分かっていること。 -/
def plannedOf (ws names : List String) (age : String → Schema.Expiry) (outs : List Fading) (k : Known) (cs : List Command) : List Command :=
  (addedFirst names age k.table).map (fun x => x.1.loseRows x.2) ++ (planOf (aside ws) names age outs k (onCopies ws [] cs)).flatMap Frame.written

/-- 意味: 書き加えたものが足りるために、読んだ文の並びに要ることのすべて。文のどれもが `Command.placeable` のとおりで、書き加えた後の文と、後に行が消えるテーブルが、直せる形をしていること（`sound`）。
`ws` は、ほかの者も書くテーブル、`E` は、スクリプトの前にテーブルが在るかどうか。 -/
def planFits (ws names : List String) (age : String → Schema.Expiry) (outs : List Fading) (E : String → Option Bool) : Known → List Command → Bool
  | _, [] => true
  | k, c :: cs => c.placeable ws names outs E k && (c.lossyAll [addedIn names age outs k]).sound && (addedAfter names age k c).all (·.1.sound) && planFits ws names age outs E (k.after ws c) cs

theorem planOf_read {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} : ∀ (cs : List Command) (k : Known), (planOf ws names age outs k cs).map (·.read) = cs
  | [], _ => rfl
  | c :: cs, k => by rw [planOf, List.map_cons, planOf_read cs]

/-- 題名: 期限で行が消えるテーブルが無ければ、何も書き加えない -/
theorem planOf_none {ws : List String} {age : String → Schema.Expiry} : ∀ (cs : List Command) (k : Known), (planOf ws [] age [] k cs).flatMap Frame.written = cs
  | [], _ => rfl
  | c :: cs, k => by
    rw [planOf, List.flatMap_cons, planOf_none cs]
    simp [Frame.written, Command.lossyAll, addedIn, addedAfter, Command.lossy_nil]

/-- 題名: どのテーブルの行も期限で消えないなら、文の並びは、読んだもののままである -/
theorem plannedOf_never {names : List String} {age : String → Schema.Expiry} (h : ∀ n ∈ names, age n = .never) (k : Known) (cs : List Command) : plannedOf [] names age [] k cs = cs := by
  have no : ∀ t : Option Target, ∀ n ∈ names, t.bind (Target.fading (age n)) = none := fun t n hn => by rw [h n hn]; cases t <;> rfl
  have no' : ∀ t : Option Target, ∀ n ∈ names, goes (age n) t = [] := fun t n hn => by rw [h n hn]; cases t <;> rfl
  have go : ∀ (cs : List Command) (k : Known), (planOf (aside []) names age [] k cs).flatMap Frame.written = cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => rfl
    | cons c cs ih =>
      intro k
      have e1 : addedIn names age [] k = [] := by
        rw [addedIn, List.filter_nil, List.append_nil]
        exact List.flatMap_eq_nil_iff.2 fun n hn => by rw [no _ n hn]; rfl
      have e2 : addedAfter names age k c = [] := by
        unfold addedAfter
        split
        · rfl
        · exact List.flatMap_eq_nil_iff.2 fun n hn => no' _ n hn
      rw [planOf, List.flatMap_cons, ih, e1, e2]
      simp [Frame.written, Command.lossyAll, Command.lossy_nil]
  have e : addedFirst names age k.table = [] := List.flatMap_eq_nil_iff.2 fun n hn => no' _ n hn
  rw [plannedOf, e, go, onCopies_none, List.map_nil, List.nil_append, List.nil_append]

end Flowtract.GoogleSql.Tree

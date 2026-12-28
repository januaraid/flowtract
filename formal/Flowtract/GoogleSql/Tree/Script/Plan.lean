import Flowtract.GoogleSql.Tree.Script.Lossy
import Flowtract.GoogleSql.Tree.Script.Shared

/-!
# Flowtract.GoogleSql.Tree.Script.Plan — where the losses of a list of statements are written, and what is checked of them

* `withLoss` (`Script/Lossy.lean`) writes the losses of the one table of a script. `planOf` writes those of every table an operation makes, in one pass: each table has one expiration, and a declared
  table that a statement has written is, from then on, the one the script made, with the columns it has there.
* `scriptFits` and `planFits` are what the conversion checks of the statements that were read. `Script/Enough.lean` shows that, where they are true, nothing is left out, wherever rows go
  (`Script.Free`).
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

/-! ## A script: one table -/

/-- 意味: 文の並びのどれもが、書き加えるものが足りるために要る形をしていること。`ws` は、ほかの者も書くテーブル、`es` は、読むだけのテーブルの消えうる行、`e` と `n` は、スクリプトのテーブルの期限と名前。
書き加えた後の文と、後に行が消えるテーブルが、直せる形をしていること（`sound`）と、`es` のテーブルを、ほかの者も書くもののほかは、書きも消しもしないことを含む。 -/
def scriptFits (ws : List String) (es : List Fading) (e : Schema.Expiry) (n : String) (E : String → Option Bool) : Known → List Command → Bool
  | _, [] => true
  | k, c :: cs => c.placeable ws (if e = .never then [] else [n]) es E k && (c.lossyAll [((k.table n).bind (Target.fading e)).toList ++ es]).sound && (goes e (c.leaves n (k.table n))).all (·.1.sound) &&
      es.all (fun f => ws.contains f.table || !noCopy ws f.table || !c.touches f.table) && scriptFits ws es e n E (k.after ws c) cs

/-! ## An operation: several tables -/

/-- **The losses of every table, statement by statement.**

意味: 文の並びのそれぞれに書き加えるもの。`names` は、期限のあるかもしれないテーブル、`age` は、その期限、`outs` は、文が読むだけのテーブルの消えうる行。文の走査には、文の前に在ると分かっている `names` のテーブルの消えうる行と、
`outs` のうち、まだどの文も書いていないテーブルのものを、文の後には、在ると分かっている `names` のテーブルの消えうる行を書き加える。1 つの SQL の文の一部である計算（`Command.isBeside`）の後には、書き加えない。 -/
def planOf (names : List String) (age : String → Schema.Expiry) (outs : List Fading) : Known → List Command → List Frame
  | _, [] => []
  | k, c :: cs => ⟨c, [names.flatMap (fun n => ((k.table n).bind (Target.fading (age n))).toList) ++ outs.filter fun f => !k.used f.table],
      if c.isBeside then [] else names.flatMap fun n => goes (age n) (c.leaves n (k.table n))⟩ :: planOf names age outs (k.after [] c) cs

/-- 意味: 書き加えたものが足りるために、文の並びに要ることのすべて。文のどれもが `Command.placeable` のとおりで、書き加えた後も、直せる形をしていること。`E` は、スクリプトの前にテーブルが在るかどうか。 -/
def planFits (names : List String) (outs : List Fading) (E : String → Option Bool) : Known → List Frame → Bool
  | _, [] => true
  | k, f :: fs => f.read.placeable [] names outs E k && (f.read.lossyAll f.within).sound && f.after.all (·.1.sound) && planFits names outs E (k.after [] f.read) fs

theorem planOf_read {names : List String} {age : String → Schema.Expiry} {outs : List Fading} : ∀ (cs : List Command) (k : Known), (planOf names age outs k cs).map (·.read) = cs
  | [], _ => rfl
  | c :: cs, k => by rw [planOf, List.map_cons, planOf_read cs]

/-- 題名: 期限で行が消えるテーブルが無ければ、何も書き加えない -/
theorem planOf_none {age : String → Schema.Expiry} : ∀ (cs : List Command) (k : Known), (planOf [] age [] k cs).flatMap Frame.written = cs
  | [], _ => rfl
  | c :: cs, k => by
    rw [planOf, List.flatMap_cons, planOf_none cs]
    simp [Frame.written, Command.lossyAll, Command.lossy_nil]

end Flowtract.GoogleSql.Tree

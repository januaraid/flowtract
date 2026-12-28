import Flowtract.GoogleSql.Tree.Script.Translate
import Flowtract.GoogleSql.Tree.Script.Moved
import Flowtract.GoogleSql.Tree.Convert

/-!
# Flowtract.GoogleSql.Tree.Script.Nodes — a script, as nodes of a pipeline

`Script.nodes` turns the statements of a script into queries that are run one after the other. Every version of a table is a node
of its own: after the third statement has written `t`, later statements read `t@2` (the position of the statement, from 0). The
last version of the table the pipeline is about gets the name the caller asks for, and so does the last version of every other table the
caller wants to keep (`Script.tables`); the other versions, the variables and the helpers
have the name of the first one as a prefix, so that two scripts of a pipeline share none. A name of a table of BigQuery has no `@` and no `#`. That the nodes have the outcomes of the script is
proved in `Script.Equiv`.

What is refused here, with a reason:
* a statement that writes a table other than the one the pipeline is about, a table that lives as long as the script, or one the
  caller names as a helper;
* CREATE TABLE without OR REPLACE, and DROP TABLE without IF EXISTS, if it is not known whether the table exists;
* a statement that reads a table the script has dropped, or that does not have the shape the queries need (`Command.sound`).
-/

namespace Flowtract.GoogleSql.Tree

open Build

/-! ## Names in a statement -/

/-- 意味: 文が読むテーブルの名前を、`σ` で置き換えたもの。書くテーブルの名前は変えない（DML の対象と、値を入れる変数は、条件が偽のときに読む名前でもある）。 -/
def Command.rename (σ : String → String) : Command → Command
  | .dml t d => .dml (t.rename σ) (d.rename σ)
  | .create n m p q => .create n m p (q.rename σ)
  | .set ns q => .set (ns.map σ) (q.rename σ)
  | .assert q => .assert (q.rename σ)
  | .query b q => .query b (q.rename σ)
  | .gated f c => .gated (σ f) (c.rename σ)
  | .empty n m p cs => .empty n m p cs
  | .drop n q => .drop n q

/-- 意味: 文が、`p` を満たす名前のテーブルだけを読むこと。 -/
def Command.only (p : String → Bool) : Command → Bool
  | .dml t d => p t.name && d.only p
  | .create _ _ _ q | .set _ q | .assert q | .query _ q => q.scan.only p
  | .gated f c => p f && c.only p && (c.kept.getD []).all fun t => p t.name
  | .empty .. | .drop .. => true

/-- 意味: テーブル `source` を読む DML の文が、`own` のほかの変数を読むこと。変数のテーブルの名前は `@` で始まる。

例: `source` が途中のテーブルで、更新先を絞る条件が、前処理で宣言した変数を読む `MERGE`。分岐の条件は、文の外で計算するので、数えない。 -/
def Command.leaks (source own : String) : Command → Bool
  | .dml _ d => !d.only (fun n => n != source) && !d.only (fun n => !n.startsWith "@" || n == own)
  | .gated _ c => c.leaks source own
  | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => false

/-- 意味: ノードが、`p` を満たす名前のテーブルだけを読むこと。条件のテーブルと、文を行わないときに残す直前の版も、読むものに数える。 -/
def Node.only (p : String → Bool) (y : Node) : Bool := y.stmt.scan.only p && y.gate.all fun g => p g.flag && g.before.all p

/-! ## The queries of one statement -/

/-- 意味: いつも 1 行を渡す走査。 -/
def Scan.single : Scan → Bool
  | .singleRow _ => true
  | .project _ _ i => i.single
  | _ => false

/-- 意味: 結果を保存する文で、出力の列が、どれも値の意味を持つ型であること。 -/
def Stmt.kept (q : Stmt) : Bool := !q.asRead && q.output.all fun c => c.2.type.sql?.isSome

/-- 意味: 文が翻訳できる形であること。 -/
def Command.sound : Command → Bool
  | .dml t d => t.sound && d.sound t
  | .create _ _ _ q | .query _ q => q.kept
  | .empty _ _ _ cs => cs.all fun c => c.type.sql?.isSome
  | .drop .. => true
  | .set ns q => q.kept && q.scan.single && q.output.length == ns.length
  | .assert q => q.kept && q.scan.single && q.output.length == 1
  | .gated _ c => c.sound && c.kept.isSome

/-- 意味: 文が書くテーブルの、列の型。`Command.writes` の順。 -/
def Command.types : Command → List (List Core.SqlType)
  | .dml t _ => [t.types]
  | .create _ _ _ q => [q.types]
  | .empty _ _ _ cs => [cs.filterMap (·.type.sql?)]
  | .set _ q => q.types.map ([·])
  | .gated _ c => c.types
  | .drop .. | .assert _ | .query .. => []

/-- An author can give a column of a query this name (BigQuery ran ``SELECT x AS `$key` `` on 2026-12-28, once), so such a name alone never says where a statement comes from: `Node.asksIn` and `Node.keyedIn` do.

意味: ASSERT と RAISE の条件の値を入れる列の名前。作者も、問い合わせの列に、この名前を付けられる。 -/
def holdsColumn : String := "$holds"

/-- 意味: Flowtract が計算したことを確かめる ASSERT（`guessed`）の、条件の値を入れる列の名前。 -/
def guessColumn : String := "$guess"

/-- 意味: 宣言されたキーを確かめる ASSERT（`Scope.keyChecks`）の、条件の値を入れる列の名前。 -/
def keyColumn : String := "$key"

/-- 意味: 条件の値を確かめるノードの列の名前。 -/
def guardColumn : String := "$guard"

/-- 意味: ノードの問い合わせの出力が、`holdsColumn`、`guessColumn`、`keyColumn`、`guardColumn` のどれかの名前の列 1 つであること。ASSERT のノードは、どれもそうである。作者の問い合わせにも、そのようなものがありうる（`Node.asksIn`）。 -/
def Node.namesCheck (x : Node) : Bool := match x.stmt.output with
  | [(n, _)] => n == holdsColumn || n == guessColumn || n == keyColumn || n == guardColumn
  | _ => false

/-- 意味: `ERROR` に渡す文。 -/
def untrue : Expr := .lit (.simple "STRING") (.string "the condition is not TRUE") false 0

/-- **A statement decides on the settled value of its condition.** `h` has the value first: what a query of the condition meets on rows that it drops is no
value of the condition. A value that is not TRUE is certain to fail, so the failure is no subquery, which would be a failure that is only possible.

意味: 1 行のテーブル `h` の列 `c` が、TRUE でなければエラーになる問い合わせ。`h` には、条件の値が入っている。

例: `ASSERT (SELECT COUNT(*) FROM t WHERE a > 100) = 0` は、数え終えた値だけで決まる。条件の計算そのものが失敗すれば、`h` のノードがエラーになる。 -/
def checkStmt (h : String) (c : Col) : Stmt :=
  let guard := new (c.id + 1) guardColumn intT
  ⟨[(guardColumn, guard)], Scan.plus (.table ⟨[c], false, []⟩ h "" [0]) [(guard, ifE intT (at_ c) (nullOf guard) (.call (fn "GoogleSQL:error") intT [untrue]))], false⟩

/-- 意味: 宣言されたキーを確かめるノードの名前の終わり。 -/
def keyMark : String := "#keyed"

/-- **A declared key that the rows break.** BigQuery does not check it, so that no statement fails there, but it may rely on the key when it plans a later query.

意味: ノード `n` が、作者の SQL の文ではなく、宣言されたキーを行が守ることを確かめるものであること。 -/
def isKeyed (n : String) : Bool := keyMark.toList.isSuffixOf n.toList

/-- 意味: ノード `h` の、列 `c` の条件の値を確かめるノードの名前。Flowtract が計算したことを確かめるなら `Core.isGuess`、宣言されたキーを確かめるなら `isKeyed` の成り立つ名前。 -/
def checkName (h c : String) : String := h ++ if c = guessColumn then Core.guessMark else if c = keyColumn then keyMark else "#check"

/-- 意味: 条件の値を確かめるノードの名前の、終わりのすべて（`checkName`）。どれも 6 文字である。 -/
def checkMarks : List String := [Core.guessMark, keyMark, "#check"]

/-- 意味: ノードの名前が、条件の値を確かめるノードの名前の終わり（`checkMarks`）で終わること。 -/
def isMarked (n : String) : Bool := checkMarks.any fun m => m.toList.isSuffixOf n.toList

/-- **A node of an ASSERT is told by the node beside it, not by its column.** `Command.nodes` makes a check for an ASSERT and for nothing else, under the name of the condition with a mark, and `Command.write` refuses every other name with
such a mark; so no text of an author makes a statement look like one (`steps_marked`).

意味: 文の並び `xs` の中で、`x` が、ASSERT か RAISE か、Flowtract が確かめるために書いた ASSERT の、2 つのノードのどちらかであること。 -/
def Node.asksIn (xs : List Node) (x : Node) : Bool := x.namesCheck && (isMarked x.name || checkMarks.any fun m => xs.any (·.name == x.name ++ m))

theorem ends_mark {h : String} {m k : String} (hk : k.toList.length = 6) (hm : m.toList.length = 6) :
    k.toList.isSuffixOf (h ++ m).toList = decide (k.toList = m.toList) := by
  rw [Bool.eq_iff_iff, List.isSuffixOf_iff_suffix, String.toList_append, decide_eq_true_eq]
  exact ⟨fun hs => (List.suffix_of_suffix_length_le hs (List.suffix_append _ _) (by rw [hm, hk]; decide)).eq_of_length (by rw [hm, hk]),
    fun e => e ▸ List.suffix_append _ _⟩

/-- 題名: 条件の値を確かめるノードは、Flowtract が計算したことを確かめるときだけ、また、宣言されたキーを確かめるときだけ、それぞれ、そうと分かる名前を持つ -/
theorem checkName_guess (h c : String) : Core.isGuess (checkName h c) = decide (c = guessColumn) ∧ isKeyed (checkName h c) = decide (c = keyColumn) := by
  unfold checkName Core.isGuess isKeyed
  split
  · rename_i hc; subst hc
    rw [ends_mark (by decide) (by decide), ends_mark (by decide) (by decide)]; decide
  · rename_i hc; rw [decide_eq_false hc]; split
    · rename_i hk; rw [decide_eq_true hk, ends_mark (by decide) (by decide), ends_mark (by decide) (by decide)]; decide
    · rename_i hk; rw [decide_eq_false hk, ends_mark (by decide) (by decide), ends_mark (by decide) (by decide)]; decide

/-- 意味: `checkStmt` のノード。 -/
def checkNode (h : String) (c : String × Col) : Node := ⟨checkName h c.1, false, checkStmt h c.2, none⟩

/-- 意味: 1 行のテーブル `h` の、`i` 番目の列を取り出すノード。 -/
def nth (h : String) (p : (String × String × Col) × Nat) : Node := ⟨p.1.1, false, ⟨[p.1.2], .table ⟨[p.1.2.2], false, []⟩ h "" [p.2], false⟩, none⟩

/-- 意味: 行を変える文の式を計算するノードの名前。 -/
def Dml.main (next : String) : Dml → String
  | .merge .. => next ++ "#acts"
  | _ => next

/-- 意味: 条件 `flag` を付けたノード。`before` は、文の後の版の名前と、直前の版の名前の組。文の後の版を作るノードは、文を行わないとき、直前の版の行を持つ。ほかのノードは、行を持たない。 -/
def Node.under (flag : String) (before : List (String × String)) (x : Node) : Node :=
  { x with gate := some ⟨flag, before.lookup x.name⟩ }

/-- **The nodes of a statement**, from the one that is run first, and the node whose functions are those of the statement.

意味: 文のノード。`vers` は、書くテーブルの新しい版の名前、`h` は、補助のノードの名前。2 つ目は、文の式を計算するノードの名前。 -/
def Command.nodes (vers : List String) (h : String) : Command → List Node × String
  | .dml t d =>
    (d.nodes (vers.headD h) t, d.main (vers.headD h))
  | .create _ _ _ q => ([⟨vers.headD h, false, q, none⟩], vers.headD h)
  | .empty _ _ _ cs => ([⟨vers.headD h, false, stmtOf cs (noRows cs), none⟩], vers.headD h)
  | .drop .. => ([], h)
  | .set [_] q => ([⟨vers.headD h, false, q, none⟩], vers.headD h)
  | .set _ q => (⟨h, false, q, none⟩ :: (vers.zip q.output).zipIdx.map (nth h), h)
  | .assert q => ([⟨h, false, q, none⟩, checkNode h (q.output.headD ("", new 0 "" boolT))], h)
  | .query _ q => ([⟨h, false, q, none⟩], h)
  | .gated f c => ((c.nodes vers h).1.map (Node.under f (vers.zip ((c.kept.getD []).map (·.name)))), (c.nodes vers h).2)

/-! ## The names a script has given -/

/-- **What the translation knows between two statements.**

意味: 文と文の間で、翻訳が知っていること。

* `cur` — テーブルの名前と、いまの内容を持つノードの名前。
* `has` — テーブルがあるかどうか。書かれていなければ、分からない。
* `temps` — スクリプトの間だけのテーブル。
* `types` — テーブルの列の型。文が行を変えてよいのは、型の分かっているテーブルだけである。
* `used` — 使った名前。
* `made` — スクリプトの中で内容を書いた名前。 -/
structure Names where
  cur : List (String × String) := []
  has : List (String × Bool) := []
  temps : List String := []
  types : List (String × List Core.SqlType) := []
  used : List String := []
  made : List String := []

namespace Names

/-- 意味: 名前のいまの内容を持つノードかテーブルの名前。 -/
def now (s : Names) (n : String) : String := (s.cur.lookup n).getD n

/-- 意味: `now` の逆。 -/
def back (s : Names) (m : String) : String := ((s.cur.find? fun c => c.2 = m).map (·.1)).getD m

/-- 意味: 読んでよい名前。消したテーブルと、翻訳が使う名前を除く。`new` は、これから使う名前。 -/
def reads (s : Names) (new : List String) (n : String) : Bool := s.has.lookup n != some false && ((s.cur.lookup n).isSome || !(new ++ s.used).contains n)

/-- 意味: テーブルがあるかどうか。 -/
def there (s : Names) (n : String) (temp : Bool) : Option Bool := match s.has.lookup n with
  | some b => some b
  | none => if temp then some false else none

/-- 意味: 文の後の、翻訳が知っていること。`vers` は、書いたテーブルの新しい版の名前、`new` は、使った名前のすべて。 -/
def after (s : Names) (c : Command) (vers new : List String) : Names where
  cur := c.writes.zip vers ++ s.cur
  has := c.writes.map (·, true) ++ s.has
  temps := (match c.creates with | some (n, _, true) => [n] | _ => []) ++ s.temps
  types := c.writes.zip c.types ++ s.types
  used := new ++ s.used
  made := c.writes ++ s.made

end Names

/-- 意味: 文が、書いてよいテーブルだけを書くこと。`may` は、対象と、呼び出し側が挙げた補助のテーブル。変数は、いつでもよい。 -/
def Command.allowed (may : List String) (s : Names) : Command → Bool
  | .dml t _ => (may ++ s.temps).contains t.name
  | .create n _ p _ | .empty n _ p _ => p || (may ++ s.temps).contains n
  | .drop n _ => (may ++ s.temps).contains n
  | .gated _ c => c.allowed may s
  | .set .. | .assert _ | .query .. => true

/-- 意味: 行を変える文の対象の列の型が、いまのテーブルの列の型と同じであること。文の条件は、スクリプトの中で値を入れた、真偽値の変数であること。条件の付いた文が値を入れる変数も、
同じ型の値をもう持つこと。 -/
def Command.fits (s : Names) : Command → Bool
  | .dml t _ => s.types.lookup t.name == some t.types
  | .gated f c => s.made.contains f && s.types.lookup f == some [.bool] && c.fits s && (c.kept.getD []).all fun t => s.types.lookup t.name == some t.types
  | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => true

/-- 意味: スクリプトの文を断る理由。 -/
def noScript {α : Type} (what found expected : String) : V α := refuse (.value "script" what found expected)

/-- 意味: 文の作る名前が使えないときに示すもの。書くテーブル `writes` に `#` を含むものがあれば、それ。無ければ、モデルが作る名前 `new`。 -/
def badNames (writes new : List String) : String :=
  let marked := writes.filter (·.toList.contains '#')
  ", ".intercalate (if marked.isEmpty then new else marked)

/-- 意味: 書く文 1 つの翻訳。 -/
def Command.write (may : List String) (s : Names) (version : String → String) (h : String) (c : Command) : V (List Node × String × Names) := do
  let vers := c.writes.map version
  let c' := c.rename s.now
  let ns := c'.nodes vers h
  let new := ns.1.map (·.name)
  if !c.allowed may s then noScript "statement" ("writes " ++ ", ".intercalate c.writes) "the table of the pipeline, or a temporary one"
  if !c.fits s then noScript "statement" ("changes " ++ ", ".intercalate c.writes) "a table whose columns are known, with their types"
  if !c'.sound then noScript "statement" "has a shape that is not known" "one expression for every column, on the columns of the statement"
  if !(c.only (s.reads new) && s.reads new Core.workName && s.now Core.workName == Core.workName) then noScript "statement" "reads a table that was dropped, or a name used here" "a table that is there"
  if !(decide new.Nodup && decide vers.Nodup && (decide c.writes.Nodup && ((h :: vers).all (!isMarked ·) && c.writes.all (!·.toList.contains '#'))) && new.all (!s.used.contains ·) && vers.all new.contains) then noScript "name" (badNames c.writes new) "a name without #, which no other table of the script has; BigQuery accepts no # in the name of a table"
  .ok (ns.1, ns.2, s.after c vers new)

/-- 意味: 文 1 つの翻訳。ノード、文の式を計算するノードの名前、文の後に知っていること。 -/
def Command.step (may : List String) (s : Names) (version : String → String) (h : String) (c : Command) : V (List Node × String × Names) := match c with
  | .drop n quiet =>
    if !c.allowed may s then noScript "statement" ("drops " ++ n) "the table of the pipeline, or a temporary one"
    else if quiet || s.there n false == some true then .ok ([], h, { s with has := (n, false) :: s.has })
    else noScript "DROP TABLE" n "IF EXISTS, or a table that is known to exist"
  | .dml .. | .create .. | .empty .. | .set .. | .assert _ | .query .. | .gated .. => match c.creates with
    | some (n, m, p) =>
      if m = .replace || s.there n p == some false then c.write may s version h
      else if m = .keep && s.there n p == some true then .ok ([], h, s)
      else noScript "CREATE TABLE" n "OR REPLACE, or a table that is known not to exist"
    | none => c.write may s version h

/-- 意味: テーブルか変数 `n` の、ノード `node` の版の名前。 -/
abbrev below (node n : String) : String := node ++ "/" ++ n

/-! ## Which queries are one statement

BigQuery runs a statement on one state of the tables. A statement that changes rows can become several commands (`Target.beside`), and a command several
nodes. All of them have the name of the table version the statement writes, up to `#`, so that the names of the nodes say which queries read one state.
That they do is checked (`Script.together`). -/

/-- 意味: ノードの名前のうち、1 つの SQL の文に共通の部分。`#` の前。名前を付けるのは `Script.steps` で、違う文には違うものが付くことを確かめる（`Script.together`）。 -/
def statementOf (k : String) : String := String.ofList (k.toList.takeWhile (· != '#'))

/-- 意味: `i` 番目の文が書く、テーブルか変数 `n` の、新しい版の名前。`cs` は、後の文。 -/
def Script.version (others : List (String × String)) (target final : String) (i : Nat) (cs : List Command) (n : String) : String :=
  let last := !cs.any fun d => d.writes.contains n
  if n = target then (if last then final else s!"{n}@{i}") else ((if last then others.lookup n else none).getD (below s!"{final}@{i}" n))

/-- 意味: 書かれた文のうち、次のものが書くテーブルの、新しい版の名前。`i` は、並びの最初の位置。 -/
def Script.nextWritten (others : List (String × String)) (target final : String) : Nat → List Command → Option String
  | _, [] => none
  | i, c :: cs => if c.isBeside then Script.nextWritten others target final (i + 1) cs else c.writes.head?.map (Script.version others target final i cs)

/-- 意味: `i` 番目の文 `c` の、補助のノードの名前。次の文の一部である計算では、次の文の書くテーブルの名前に、`#` と番号を付ける。 -/
def Script.helper (others : List (String × String)) (target final : String) (i : Nat) (c : Command) (cs : List Command) : String :=
  match if c.isBeside then Script.nextWritten others target final (i + 1) cs else none with
  | some n => s!"{n}#{i}"
  | none => s!"{final}@{i}"

/-- 意味: 文の並びの、書かれた文の番号。次の文の一部である計算には、次の文と同じ番号が付く。 -/
def Script.numbers : Nat → List Command → List Nat
  | _, [] => []
  | i, c :: cs => i :: Script.numbers (if c.isBeside then i else i + 1) cs

/-- 意味: 並びの最後が、次の文の一部である計算でないこと。書かれた文 1 つの `Command` の並びは、そうである。 -/
def Script.closed (cs : List Command) : Bool := cs.getLast?.all (!·.isBeside)

/-- The names are distinct because `Script.steps` puts the number of the statement into those that are no table's last version, and `Command.write` takes only unused ones; the check says so once for all.

意味: 文の式を計算するノードの名前 `ms` が、どれも違い、`statementOf` が同じものは、書かれた同じ文のものであること。 -/
def Script.together (cs : List Command) (ms : List String) : Bool :=
  let l := (ms.map statementOf).zip (Script.numbers 0 cs)
  decide ms.Nodup && l.all fun a => l.all fun b => a.1 != b.1 || a.2 == b.2

/-- 題名: 書かれた文の番号は、並びの途中で文が終わるなら、その前と後で違う

変数:
* `as` — 書かれた文がそこで終わる並び。例: 1 つの `MERGE` の、落とす行の上の計算と、行を変える文
* `bs` — 後の文 -/
theorem Script.numbers_apart {as bs : List Command} (h : Script.closed as = true) : ∀ i, ∃ k, Script.numbers i (as ++ bs) = Script.numbers i as ++ Script.numbers k bs ∧
    (∀ a ∈ Script.numbers i as, a < k ∨ as = []) ∧ (∀ b ∈ Script.numbers k bs, k ≤ b) ∧ i ≤ k := by
  have low : ∀ (cs : List Command) k, ∀ b ∈ Script.numbers k cs, k ≤ b := by
    intro cs
    induction cs with
    | nil => intro k b h; cases h
    | cons c cs ih =>
      intro k b h
      rcases List.mem_cons.1 h with rfl | h
      · exact Nat.le_refl _
      · have := ih _ b h; split at this <;> omega
  induction as with
  | nil => exact fun i => ⟨i, rfl, nofun, low bs i, Nat.le_refl _⟩
  | cons a as ih =>
    intro i
    cases as with
    | nil =>
      have ha : a.isBeside = false := by simpa [Script.closed] using h
      exact ⟨i + 1, by simp [Script.numbers, ha], fun x hx => .inl (by simp [Script.numbers] at hx; omega), low bs _, by omega⟩
    | cons b as =>
      obtain ⟨k, h1, h2, h3, h4⟩ := ih (by simpa [Script.closed] using h) (if a.isBeside then i else i + 1)
      have hk : i < k := by
        have := (h2 _ (.head _)).resolve_right nofun
        split at this <;> omega
      refine ⟨k, by rw [List.cons_append, Script.numbers, h1]; rfl, fun x hx => .inl ?_, h3, by omega⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hk
      · exact (h2 x hx).resolve_right nofun

/-- 意味: 文の並びの翻訳。`i` は最初の文の位置、`target` は対象の名前、`final` は、その最後の版の名前。文ごとの、式を計算する
ノードの名前も返す。 -/
def Script.steps (may : List String) (others : List (String × String)) (target final : String) : Nat → Names → List Command → V (List Node × List String × Names)
  | _, s, [] => .ok ([], [], s)
  | i, s, c :: cs => do
    let (ns, m, s) ← c.step may s (Script.version others target final i cs) (Script.helper others target final i c cs)
    let (ns', ms, s) ← Script.steps may others target final (i + 1) s cs
    .ok (ns ++ ns', m :: ms, s)

/-- 意味: `n` が、変数の値を持つテーブルの名前であること。`@` で始まる。条件の値も、このようなテーブルに持つ。 -/
def ofVariable (n : String) : Bool := n.toList.head? == some '@'

/-- 意味: 文が値を入れる変数の名前。SET でなければ「なし」。 -/
def Command.sets : Command → Option (List String)
  | .set ns _ => some ns
  | .gated _ c => c.sets
  | .dml .. | .create .. | .empty .. | .drop .. | .assert _ | .query .. => none

/-- 意味: スクリプトの前に読む名前が `start` のとき、文の並び `cs` が値を入れる変数の、スクリプトの前の内容を読む名前が、どれも変数の名前（`ofVariable`）であること。そうでなければ、変数とテーブルを取り違えうる。 -/
def Script.variablesApart (start : Names) (cs : List Command) : Bool := cs.all fun c => (c.sets.getD []).all fun n => ofVariable (start.now n)

/-- **A script, as nodes.**

意味: スクリプトを、パイプラインのノードにしたもの。

変数:
* `helpers` — 対象のほかに、スクリプトが書いてよいテーブル
* `start` — スクリプトの前に分かっていること（前の内容を持つテーブルの名前、テーブルがあるかどうか、列の型）
* `target` — 対象のテーブル
* `final` — その最後の版の名前

ノードと、文ごとの、式を計算するノードの名前を返す。 -/
def Script.nodes (helpers : List String) (start : Names) (target final : String) (cs : List Command) : V (List Node × List String) := do
  if !Script.variablesApart start cs then noScript "name" "a variable whose table has a name without @" "one name for every table and variable"
  if !(decide (start.cur.map (·.2)).Nodup && (start.cur.all fun c => start.used.contains c.2 && c.2 != final) &&
      (start.types.all fun c => (start.cur.lookup c.1).isSome) && start.made.isEmpty) then noScript "name" "a table twice" "one name for every table"
  let (ns, ms, s) ← Script.steps (target :: helpers) [] target final 0 start cs
  if s.cur.lookup target ≠ some final then noScript "script" ("does not write " ++ target) "a statement that writes it"
  if s.has.lookup target = some false then noScript "script" ("drops " ++ target) "a statement that writes it"
  if Script.together cs ms = false then noScript "name" "# in the name of a table" "a name without it"
  .ok (ns, ms)

/-! ## A script that writes several tables -/

/-- No case for the rest, as in `Command.lossy`: a new kind of statement has to say here what it writes.

意味: 文 1 つが、テンポラリでないテーブルとして作るか、変えるか、消すテーブルの名前。`temps` は、それまでに作ったテンポラリテーブルの名前。
条件の付いた文では、条件が成り立つときに書くもの。 -/
def Command.outside (temps : List String) : Command → List String
  | .dml t _ => if temps.contains t.name then [] else [t.name]
  | .create n _ p _ | .empty n _ p _ => if p then [] else [n]
  | .drop n _ => if temps.contains n then [] else [n]
  | .gated _ c => c.outside temps
  | .set .. | .assert _ | .query .. => []

/-- 意味: 文 1 つが作る、テンポラリテーブルの名前。 -/
def Command.makesTemp : Command → List String
  | .create n _ p _ | .empty n _ p _ => if p then [n] else []
  | .gated _ c => c.makesTemp
  | .dml .. | .drop .. | .set .. | .assert _ | .query .. => []

/-- 意味: スクリプトが、テンポラリでないテーブルとして作るか、変えるか、消すテーブルの名前。`temps` は、それまでに作ったテンポラリテーブルの
名前。

例: `CREATE TEMP TABLE w …`、`CREATE OR REPLACE TABLE p.d.a …`、`DROP TABLE IF EXISTS p.d.b` のスクリプトでは、`p.d.a` と `p.d.b`。 -/
def Script.outside : (temps : List String) → List Command → List String
  | _, [] => []
  | temps, c :: cs =>
    (c.outside temps ++ Script.outside (c.makesTemp ++ temps) cs).eraseDups

/-- 意味: スクリプトの後に、`outs` のうちで、スクリプトが書いた最後の版が残っているもの。`outs` は、テーブルと、その最後の版の名前の組。
消したテーブルと、書いていないテーブルは入らない。 -/
def Names.kept (s : Names) (outs : List (String × String)) : List (String × String) :=
  outs.filter fun o => s.cur.lookup o.1 == some o.2 && s.has.lookup o.1 != some false

/-- **A script that writes several tables, as nodes.**

意味: いくつものテーブルを書くスクリプトを、パイプラインのノードにしたもの。どのテーブルも、スクリプトの前の内容を読めない。

変数:
* `others` — `target` のほかに書いてよいテーブルと、その最後の版の名前
* `start` — スクリプトの前に分かっていること
* `target` — 途中の版の名前の頭に付ける名前。この名前のテーブルを書いてもよく、書かなくてもよい
* `cs` — スクリプトの文

ノード、文ごとの、式を計算するノードの名前、スクリプトの後に分かっていることを返す。後に残るテーブルは `Names.kept` で分かる。 -/
def Script.tables (others : List (String × String)) (start : Names) (target : String) (cs : List Command) : V (List Node × List String × Names) := do
  if !Script.variablesApart start cs then noScript "name" "a variable whose table has a name without @" "one name for every table and variable"
  if !(decide (start.cur.map (·.2)).Nodup && (start.cur.all fun c => start.used.contains c.2) &&
      (start.types.all fun c => (start.cur.lookup c.1).isSome) && start.made.isEmpty &&
      ((target, target) :: others).all fun o => (start.cur.lookup o.1).isNone) then noScript "name" "a table twice" "one name for every table"
  let x ← Script.steps (target :: others.map (·.1)) others target target 0 start cs
  if Script.together cs x.2.1 = false then noScript "name" "# in the name of a table" "a name without it"
  .ok x

end Flowtract.GoogleSql.Tree

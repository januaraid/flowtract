import Flowtract.Translate.Stops
import Flowtract.Translate.Places
import Flowtract.Translate.Declare
import Flowtract.Adapter.Library
import Flowtract.GoogleSql.Tree.Stages
import Flowtract.GoogleSql.Tree.Script
import Flowtract.GoogleSql.Tree.Created

/-!
# Flowtract.Translate.Scripts — the jobs of a node, read statement by statement

A node that sends more than one query — statements before or after it, or an update of the table that exists — is a sequence of
jobs, each a script (`Adapter.RawNode.jobs`). This module asks the analyzer for the statements of these scripts, one round after
the other, and reads the answers. What a statement can see depends on the statements before it, so the request for a statement
is made of the commands read so far.

* **The syntax of a script** is asked for first (`parseId`). `Tree.Script.items` cuts the text into statements. It is given what the contracts declare of processing
  outside the script (`Desk.served`).
* **Every statement** is analyzed with the tables of the dependencies and with what the script has made so far
  (`Tree.Scope`). Statements that do not change the scope are asked for in the same round.

A statement that writes a table other than its own, or reads one that is not declared, is refused: the first by
`Tree.Script.nodes`, the second by the analyzer, which knows no other table.

`Jobs` says where the commands come from: each is what `Tree.Item.read` made of the answer to the request for its statement.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode RunPath Destination)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Command Scope Refusals)

/-! ## Requests -/

def pathName : RunPath → String
  | .create => "create"
  | .refresh => "refresh"
  | .incremental => "incremental"

/-- 意味: 実行の種類 `path` の、`j` 番目のジョブの構文木を求める要求の名前。 -/
def parseId (node path : String) (j : Nat) : String := "parse:" ++ node ++ ":" ++ path ++ ":" ++ toString j

/-- 意味: `j` 番目のジョブの、`k` 番目の文の解析を求める要求の名前。 -/
def statementId (node path : String) (j k : Nat) : String := "statement:" ++ node ++ ":" ++ path ++ ":" ++ toString j ++ ":" ++ toString k

/-- 意味: ジョブの部分のそれぞれの、つないだ後のバイト数と呼び名。`main` は「なし」。`seen` は、前にある部分の役割。2 つ目の結果は、後のジョブに渡す `seen`。 -/
def placedPieces (run : String) : List Adapter.Role → List Adapter.Piece → List (Option (Nat × String)) × List Adapter.Role
  | seen, [] => ([], seen)
  | seen, .main :: ps =>
    let x := placedPieces run seen ps
    (none :: x.1, x.2)
  | seen, .sql role s :: ps =>
    let x := placedPieces run (role :: seen) ps
    (some (if Adapter.blankText s then 0 else (Adapter.sentText s).utf8ByteSize, Adapter.placeName (some role) (seen.count role + 1) run) :: x.1, x.2)

/-- 意味: ジョブの並びの、もとの文字列。`mains` は、`main` の場所に入る文のジョブの数。`Adapter.Piece.fill` と同じく、前の部分は最初の、後の部分は最後のジョブに入る。空白だけのジョブは送られない。 -/
def placedJobs (mains : Nat) (run ofMain : String) : List Adapter.Role → List (List Adapter.Piece) → List GoogleSql.Tree.JobTexts
  | _, [] => []
  | seen, job :: jobs =>
    let x := placedPieces run seen job
    let before := (x.1.takeWhile (·.isSome)).filterMap id
    let after := (x.1.dropWhile (·.isSome)).filterMap id
    (if x.1.all (·.isSome) then if before.all (·.1 == 0) then [] else [⟨before, some (Adapter.placeName none 1 ofMain), []⟩]
      else (List.range mains).map fun k => ⟨if k = 0 then before else [], some (Adapter.placeName none (k + 1) ofMain), if k + 1 = mains then after else []⟩) ++
      placedJobs mains run ofMain x.2 jobs

/-- The places are for a reader only; nothing is decided from them. How many jobs the statements of a run are does not depend on the columns of the table.

意味: ノードの、実行の種類 `path`（`runPath`）で送るジョブの、もとの文字列の並び。作成の実行と同じ部分を送る実行では、同じ呼び名を使う。 -/
def jobPlaces (n : Adapter.RawNode) (path : String) : List GoogleSql.Tree.JobTexts :=
  let p : Adapter.RunPath := if path == "incremental" then .incremental else if path == "refresh" then .refresh else .create
  let mains := ((n.mainJobs (n.destination []) p).map (·.length)).getD 1
  placedJobs mains (if n.runs.on p == n.runs.create then "" else Adapter.runWords p) (Adapter.runWords p) [] (n.runs.on p)

/-- What the replay of a script is given: the descriptors, the answers so far, the tables of the dependencies, the contracts and
what the reading of a tree asks for outside of it.

意味: スクリプトの読み取りに渡すもの。`tables` は、宣言された依存先のテーブル。`sources` は、ジョブごとの、もとの文字列の並び（`jobPlaces`）で、文の場所を書くためだけに使う。`own` は、ツールが
設定から書く、テーブルを作る文の、解析する形と送る形（`RawNode.creations`）。`queries` は、作者の書いた問い合わせと呼び名（`authored`）で、解析器の文の中の場所を書くためだけに使う。 -/
structure Desk where
  ds : Descriptors
  responses : List Response
  tables : List Schema.Table
  contracts : List ContractDecl
  env : GoogleSql.Tree.Env
  node : String
  path : String
  sources : List GoogleSql.Tree.JobTexts
  own : List (String × String)
  queries : List (String × String)
  ordering : List String

/-- 意味: `j` 番目のジョブの、もとの文字列の並び。 -/
def Desk.joined (t : Desk) (j : Nat) : GoogleSql.Tree.JobTexts := t.sources.getD j {}

/-- 意味: 契約 1 つが宣言した、スクリプトの外の処理の効果。 -/
def ContractDecl.served? (c : ContractDecl) : Option GoogleSql.Tree.Served :=
  c.effect.map fun e =>
    { effect := e, fn := c.callee.fn, inputs := c.inputs,
      widths := if c.callee.model.isSome || !c.consts.isEmpty then none
        else match c.form with | .table is _ => some [is.length] | .tables is _ => some (is.map List.length) | _ => none
      outputs := match c.form with | .table _ o | .tables _ o => o.map (·.1) | _ => [] }

/-- 意味: 契約が宣言した、スクリプトの外の処理の効果。 -/
def Desk.served (t : Desk) : List GoogleSql.Tree.Served := t.contracts.filterMap (·.served?)

/-- 意味: 本体を読んだ関数のうち、文 `sql` が、同じ関数でありうる名前（`GoogleSql.mayName`）の契約も使うもの。どちらに従うかを選ばないために断る。
契約を使うとは、契約の書くとおりの名前で呼ぶこと。解析器に同じ名前を 2 度登録することになる契約（文が名前を挙げるもの、`mentions`）も数える。使わない契約は数えない。 -/
def declaredTwice? (cs : List ContractDecl) (s : Scope) (sql : String) : Option String :=
  let called := (Adapter.calledPaths sql).map fold
  let used := cs.filter fun c => called.contains (fold c.callee.fn) || mentions sql c
  s.callable.find? fun f => used.any fun c => GoogleSql.mayName c.callee.fn f && (called.contains (fold c.callee.fn) || fold c.callee.fn == fold f)

/-- 意味: 文の前に見えるテーブル `n` の列の名前。スクリプトが作ったテーブルが、同じ名前の依存先に代わる。どちらでもなければ「なし」。宣言が挙げる疑似列も入る。 -/
def columnsSeen (tables : List Schema.Table) (s : Scope) (n : String) : Option (List String) :=
  match s.table? n with
  | some t => some (t.cols.map (·.1))
  | none => (tables.find? (·.table == n)).map (·.columns.map (·.name))

/-- 意味: `names` のうち、どの `known` とも（大文字と小文字を除いて）違うもの。 -/
def notAmong (known names : List String) : List String := names.filter fun x => !known.any (GoogleSql.Tree.sameColumn x)

/-- 意味: 効果 `e` が、テーブル `t` について、結果に影響しないと述べる列。 -/
def ignoredOf (e : GoogleSql.Core.OutsideEffect) (t : String) : List String := (e.ignores.filter (·.1 == t)).map (·.2)

/-- 意味: 契約 `c` の関数に渡す、読むテーブルと、その列のうち `inputs` が挙げるもの。 -/
def ContractDecl.readParts (c : ContractDecl) (e : GoogleSql.Core.OutsideEffect) : List (String × List String) :=
  e.reads.zip (match c.form with | .tables is _ => GoogleSql.Tree.cutNames (is.map List.length) c.inputs | _ => [c.inputs])

/-- **What `same` leaves unsaid.** A contract with an effect that promises equal results has to name every column of every table it reads: among its inputs, or among those without influence.

意味: 同じ引数に同じ結果を約束する、効果の契約 `c` の、読むテーブルの列について、足りないか誤っていること。約束が列を番号で選ぶこと、結果に影響しないと述べる列が、読まないテーブルのものか、
テーブルに無いか、`inputs` にも在ること、挙げていない列が在ること、テーブルの列が分からないこと。 -/
def unsaid? (tables : List Schema.Table) (s : Scope) (c : ContractDecl) : Option String :=
  match c.effect, c.same with
  | some e, some k =>
    if k.columns.isSome then some "its `same` chooses columns by their numbers; write `same := some ⟨…, none⟩`, and list the columns that have no influence on the result in `ignores` of the effect, as (\"table\", \"column\")"
    else match e.ignores.find? fun x => !e.reads.contains x.1 with
      | some x => some ("`ignores` lists a column of " ++ x.1 ++ ", which is not in `reads`")
      | none => (c.readParts e).findSome? fun x => match columnsSeen tables s x.1 with
        | none => some ("the columns of " ++ x.1 ++ ", which it reads, are not known here, so that nothing shows whether `inputs` and `ignores` name all of them: declare the table, write its name as it is declared, or leave `same` out")
        | some cols => match notAmong (x.2 ++ ignoredOf e x.1) cols, (ignoredOf e x.1).filter fun n => !(notAmong x.2 cols).any (GoogleSql.Tree.sameColumn n) with
        | [], [] => none
        | [], ns => some ("`ignores` lists columns that " ++ x.1 ++ " does not have, or that `inputs` names for it: " ++ ", ".intercalate ns)
        | ns, _ => some ("these columns of " ++ x.1 ++ ", which it reads, are named neither in `inputs` nor in `ignores` of the effect: " ++ ", ".intercalate ns ++
            ". Add each to `inputs` if the result can depend on it; if it cannot, list it in `ignores` as (\"" ++ x.1 ++ "\", \"column\"), which the report names among what to confirm outside; or leave `same` out")
  | _, _ => none

/-- 意味: 文字の並び `p` が、もう 1 つの並びのどこかに、続いて現れること。 -/
def occurs (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || occurs p cs

theorem occurs_of {p : List Char} : ∀ {l : List Char}, p <:+: l → occurs p l = true
  | [], h => by simp [occurs, List.infix_nil.1 h]
  | c :: cs, h => by
    rw [occurs, Bool.or_eq_true]
    exact (List.infix_cons_iff.1 h).imp List.isPrefixOf_iff_prefix.2 occurs_of

/-- **A call that Flowtract writes is always found**: it writes the name of the function as the contract has it, between back quotes (`Tree.quotedName`), and the text is searched for just that. The words of the
SQL (`Adapter.calledPaths`) find the calls that the author writes in other ways too.

意味: 文 `sql` が、契約 `c` の関数を呼びうること。`called` は、文の語から見つけた、呼ばれる関数の名前。 -/
def mayCall (called : List String) (sql : String) (c : ContractDecl) : Bool :=
  called.contains (fold c.callee.fn) || (c.effect.isSome && occurs ("`" ++ c.callee.fn ++ "`").toList sql.toList)

/-- 意味: 文 `sql` が関数を呼ぶ契約のうち、同じ結果の約束に、言っていないこと（`unsaid?`）があるもの。関数の名前と、その説明。 -/
def unsaidCall? (cs : List ContractDecl) (tables : List Schema.Table) (s : Scope) (sql : String) : Option (String × String) :=
  let called := (Adapter.calledPaths sql).map fold
  (cs.filter (mayCall called sql)).findSome? fun c => (unsaid? tables s c).map (c.callee.fn, ·)

/-- 意味: SQL が、見える関数 `f` を指しうる、`f` と違う名前で呼ぶとき、その書かれた名前と `f` の名前。違いは、大文字と小文字か、プロジェクトの
有無である。BigQuery は関数の名前の大文字と小文字を区別するが、解析器は区別しない。プロジェクトの無い名前が指すものは、実行するプロジェクトで決まる。一時的な関数は、違えば BigQuery が拒否するだけなので調べない。 -/
def miswritten? (s : Scope) (sql : String) : Option (String × String) :=
  let called := Adapter.calledPaths sql
  (s.callable.filter fun f => (GoogleSql.Tree.lastingParts? f).isSome).findSome? fun f =>
    (called.find? fun c => GoogleSql.mayName c f && c != f).map (·, f)

/-! ### Calls of functions that the analyzer puts in place -/

/-- 意味: 文と、それに続ける関数の本体の間に書くもの。全体が、構文解析できる文の並びになる。 -/
def between : String := "\n;\nSELECT 1,\n"

/-- 意味: 文 `sql` の後に、関数 `fs` の本体の文字列を 1 つずつ続けたもの。解析器は、展開した本体の中の場所を、この文字列の中の場所として答えるので、定数や名前の
書き方を、本体についても同じに確かめられる。本体は、別の文の中の式として続ける（`between`）ので、全体の構文木も得られる。 -/
def withBodies (sql : String) (fs : List GoogleSql.Tree.ScopeTemplate) : String := fs.foldl (fun t f => t ++ between ++ f.code) sql

theorem withBodies_split (sql : String) (fs : List GoogleSql.Tree.ScopeTemplate) : withBodies sql fs = sql ++ withBodies "" fs := by
  have : ∀ (fs : List GoogleSql.Tree.ScopeTemplate) (a b : String), withBodies (a ++ b) fs = a ++ withBodies b fs := by
    intro fs
    induction fs with
    | nil => exact fun _ _ => rfl
    | cons f fs ih =>
      intro a b
      show withBodies (a ++ b ++ between ++ f.code) fs = a ++ withBodies (b ++ between ++ f.code) fs
      rw [← ih, String.append_assoc, String.append_assoc, String.append_assoc]
  rw [← this, String.append_empty]

/-- 意味: 関数 `used` のそれぞれと、その本体で終わる文字列、その中で本体が始まる場所。どの文字列も、文 `sql` に本体を順に続けたもの（`withBodies`）の、始めの部分である。 -/
def placedBodies : (used : List GoogleSql.Tree.ScopeTemplate) → (sql : String) → List (GoogleSql.Tree.ScopeTemplate × String × Nat)
  | [], _ => []
  | f :: fs, sql => (f, sql ++ between ++ f.code, sql.utf8ByteSize + between.utf8ByteSize) :: placedBodies fs (sql ++ between ++ f.code)

/-- 題名: 解析器に渡す関数の本体は、構文木を求める文字列の、同じ場所に書かれている

変数:
* `used` — 関数
* `sql` — 文
* `x` — 関数の 1 つと、解析器に渡す文字列、その中で本体が始まる場所 -/
theorem placedBodies_same {used : List GoogleSql.Tree.ScopeTemplate} {sql : String} {x : GoogleSql.Tree.ScopeTemplate × String × Nat} (h : x ∈ placedBodies used sql) :
    x.1 ∈ used ∧ ∃ before after, x.2.1 = before ++ x.1.code ∧ x.2.2 = before.utf8ByteSize ∧ withBodies sql used = x.2.1 ++ after := by
  induction used generalizing sql with
  | nil => cases h
  | cons f fs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨List.mem_cons_self, sql ++ between, withBodies "" fs, rfl, (String.utf8ByteSize_append ..).symm, withBodies_split _ fs⟩
    · obtain ⟨h1, b, a, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, b, a, h2⟩

/-- The text of the statement stays at the beginning, so the places in it stay the same. -/
def usedFrom (fs : List GoogleSql.Tree.ScopeTemplate) (sql : String) : Nat → List GoogleSql.Tree.ScopeTemplate → List GoogleSql.Tree.ScopeTemplate
  | 0, used => used
  | n + 1, used =>
    let called := Adapter.calledPaths (withBodies sql used)
    let next := fs.filter fun f => called.any (GoogleSql.mayName · f.name)
    if next.length ≤ used.length then used else usedFrom fs sql n next

/-- 意味: 解析器が本体を展開する関数のうち、文 `sql` が呼びうるもの。呼ばれる関数の本体が呼ぶものも含む。 -/
def usedTemplates (s : Scope) (sql : String) : List GoogleSql.Tree.ScopeTemplate :=
  if s.templates.isEmpty then [] else usedFrom s.templates sql s.templates.length []

/-- 意味: 文 `it` の `sql` を、呼びうる `ScopeTemplate` の本体を後に続けたものにしたもの。答えは、この文字列について読む。そういう関数が無ければ、`it` そのもの。 -/
def widened (s : Scope) (it : GoogleSql.Tree.Script.Item) : GoogleSql.Tree.Script.Item := { it with sql := withBodies it.sql (usedTemplates s it.sql) }

/-- Only a request for a statement that can call such a function is changed.

意味: 要求 `m` に、`ScopeTemplate` の関数 `used` の宣言と、呼び出しを本体に置き換える指定を加え、解析する文を `sql` にしたもの。`used` が空なら、要求は変わらない。 -/
def asked (used : List GoogleSql.Tree.ScopeTemplate) (sql : String) (m : Msg) : Msg :=
  if used.isEmpty then m else
  -- the analyzer reads a body up to the end of the text it is given, so the text of a function ends with its own body
  let declared (cat : Msg) : Msg := (placedBodies used sql).foldl (fun c (f, text, start) =>
    let c := GoogleSql.Tree.catalogWith "custom_function" (f.msg [f.name] text start) [] c
    match GoogleSql.Tree.lastingParts? f.name with
    | some (p, d, n) => [[p, d], [p ++ "." ++ d]].foldl (fun c path => GoogleSql.Tree.catalogWith "custom_function" (f.msg [p ++ "." ++ d, n] text start) path c) c
    | none => c) cat
  match m with
  | .mk t fs => .mk t (fs.map fun (f, vs) =>
    if f = "simple_catalog" then (f, vs.map fun | .msg c => .msg (declared c) | v => v)
    else if f = "options" then (f, vs.map fun | .msg (.mk o gs) => .msg (.mk o (gs ++ [("enabled_rewrites", [.enum "REWRITE_INLINE_SQL_FUNCTIONS"])])) | v => v)
    else if f = "sql_statement" then (f, [.str sql])
    else (f, vs))

/-- 意味: 文 `sql` が `CONNECTION` の後に書く、接続の名前。`DEFAULT` は、解析器が既定の接続を探すときの名前になる。

例: `REMOTE WITH CONNECTION `p.us.c`` では `p.us.c`。 -/
def connectionsIn (sql : String) : List String :=
  ((Adapter.suffixes (Adapter.wordsOf sql)).filterMap fun
    | w :: ws => if w.is "connection" then (Adapter.pathAt ws).map fun x => if (ws.head?.map (·.is "default")).getD false then "$connection_default" else x.1 else none
    | [] => none).foldl (fun l n => if l.any (·.toLower == n.toLower) then l else l ++ [n]) []

/-- The analyzer refuses a connection that its catalog does not have. A name in the catalog says nothing about the connection, and only the clause WITH CONNECTION can
name it; that it exists belongs to the success of the statement, which is a premise.

意味: 要求 `m` のカタログに、文 `sql` の挙げる接続の名前を加えたもの。挙げる接続が無ければ、要求は変わらない。 -/
def connected (sql : String) (m : Msg) : Msg :=
  let ns := connectionsIn sql
  if ns.isEmpty then m else match m with
  | .mk t fs => .mk t (fs.map fun (f, vs) =>
    if f = "simple_catalog" then (f, vs.map fun
      | .msg c => .msg (ns.foldl (fun c n => GoogleSql.Tree.catalogWith "connection" (.mk "googlesql.SimpleConnectionProto" [("name", [.str n])]) [] c) c)
      | v => v)
    else (f, vs))

private theorem lookup_set {α : Type} {k : String} {g : String × α → String × α} {w w' : α} (hg : ∀ x, (g x).1 = x.1) (hk : ∀ v, g (k, v) = (k, w')) :
    ∀ fs : List (String × α), fs.lookup k = some w → (fs.map g).lookup k = some w'
  | [], h => nomatch h
  | (j, v) :: rest, h => by
    by_cases e : j = k
    · subst e; rw [List.map_cons, hk, List.lookup_cons, beq_self_eq_true]
    · have h1 : (k == j) = false := beq_eq_false_iff_ne.2 fun x => e x.symm
      have h2 : (k == (g (j, v)).1) = false := by rw [hg]; exact h1
      rw [List.lookup_cons, h1] at h
      rw [List.map_cons, List.lookup_cons, h2]
      exact lookup_set hg hk rest h

theorem asked_statement {used : List GoogleSql.Tree.ScopeTemplate} {sql : String} {m : Msg} (h : m.get? "sql_statement" = some [.str (withBodies sql used)]) :
    (asked used sql m).get? "sql_statement" = some [.str sql] := by
  unfold asked
  split
  · rename_i hu
    rw [List.isEmpty_iff.1 hu] at h
    exact h
  · obtain ⟨t, fs⟩ := m
    refine lookup_set (fun x => ?_) (fun v => ?_) fs h
    · obtain ⟨f, v⟩ := x
      dsimp only
      repeat' split
      all_goals rfl
    · rfl

/-- The connections change the catalog alone. -/
theorem connected_statement {sql : String} {m : Msg} {vs : List Proto.Val} (h : m.get? "sql_statement" = some vs) : (connected sql m).get? "sql_statement" = some vs := by
  unfold connected
  dsimp only
  split
  · exact h
  · obtain ⟨t, fs⟩ := m
    exact Eq.trans (GoogleSql.Tree.lookup_mapped (fun ⟨f, v⟩ => by dsimp only; split <;> rfl) (fun v => rfl) fs) h

/-- The analyzer would take the call; BigQuery answers "SAFE with function f is not supported" (observed, 2026-12-26).

意味: 文 `sql` が `SAFE.` を付けて呼ぶ、解析器が本体を展開する関数 `used` の 1 つ。 -/
def safeCall? (used : List GoogleSql.Tree.ScopeTemplate) (sql : String) : Option String := if used.isEmpty then none else go (GoogleSql.Tree.tokensSeen sql.toList)
where
  path : List GoogleSql.Tree.Token → String
    | .word w :: ts => w ++ path ts
    | .sign '.' :: ts => "." ++ path ts
    | _ => ""
  go : List GoogleSql.Tree.Token → Option String
    | [] => none
    | t :: ts =>
      let here := if t == .word "SAFE" && ts.head? == some (.sign '.') then (used.find? fun f => GoogleSql.mayName (path ts.tail) f.name).map (·.name) else none
      here.or (go ts)

/-- 意味: SQL で書かれた関数 `f` を `SAFE.` 付きで呼ぶ文を断るときの説明。 -/
def safeText (f : String) : String :=
  "SAFE. before the function " ++ f ++ ", which is written in SQL; BigQuery does not support this either. Write SAFE. before the functions inside its body, for example SAFE_DIVIDE or SAFE.PARSE_DATE"

/-- BigQuery does not allow the two CREATE statements in this order in one script (observed, 2026-12-26); the function would call one that ends with the job (`Scope.shortLived` says so of the calls that stay in the answer).

意味: 残る関数を作る文 `sql` が書く呼び出しのうち、一時的な関数のもの。 -/
def shortLived? (s : Scope) (sql : String) : Option String :=
  if (Adapter.definedFunctions sql).isEmpty then none else
  let called := Adapter.calledPaths sql
  -- a function whose body the analyzer resolves here is checked by its answer (`Scope.shortLived`)
  let typed := !(GoogleSql.Tree.tokensSeen sql.toList).contains (.word "ANY")
  ((if typed then [] else s.funs.map (·.name)) ++ s.templates.map (·.name)).find? fun f =>
    (GoogleSql.Tree.lastingParts? f).isNone && called.any (GoogleSql.Tree.sameName f)

/-- **The expansion touches only what was asked for.** The tables, constants and names of an expanded body are checked like those of the statement. A call that is still
there, or a body of a function that was not handed over, is refused.

意味: 答え `m` のうち、`ScopeTemplate` の関数 `used` の展開について断るもの。順に、展開されずに残った呼び出し、渡していない関数の本体、本体の中で読むテーブル、
本体の中で読む変数（場所の分からない変数の読み取りも断る）。 -/
def expansionReasons (used : List GoogleSql.Tree.ScopeTemplate) (sql text : String) (m : Msg) : List GoogleSql.Tree.ReadRefusal :=
  let count (f : Msg → Bool) : Nat := GoogleSql.Tree.tally (fun _ => false) f m
  let left : Msg → Bool := fun x => x.type == "googlesql.FunctionRefProto" && match x.get? "name" with
    | some [.str n] => (GoogleSql.Tree.templateGroup ++ ":").toList.isPrefixOf n.toList
    | _ => false
  let foreign : Msg → Bool := fun x => x.type == "googlesql.ResolvedColumnProto" && match x.get? "table_name" with
    | some [.str n] => GoogleSql.Tree.inlinedPrefix.toList.isPrefixOf n.toList && !used.any fun f =>
        n == GoogleSql.Tree.inlinedPrefix ++ f.name || (match GoogleSql.Tree.lastingParts? f.name with | some (_, _, l) => n == GoogleSql.Tree.inlinedPrefix ++ l | none => false)
    | _ => false
  let captured : Msg → Bool := fun x => x.type == "googlesql.ResolvedConstantProto" &&
    match (((GoogleSql.Tree.oneMsg x "parent").bind (GoogleSql.Tree.oneMsg · "parent")).bind (GoogleSql.Tree.oneMsg · "parse_location_range")).bind (·.get? "start") with
    | some [.int k] => decide (k ≥ sql.utf8ByteSize)
    | _ => true
  let names := ", ".intercalate (used.map (·.name))
  (if count left != 0 then [.value "script" "a call" ("a call of a function with a parameter of ANY TYPE or a query in its body (" ++ names ++ ") that the analyzer did not replace by its body") "a call without a hint, as an ordinary function"] else []) ++
    (if count foreign != 0 then [.value "script" "a name" "a column of a table whose name begins with $inlined_" "another name; the SQL analyzer uses it for the bodies of functions"] else []) ++
    (if GoogleSql.Tree.tableReasons sql m ≠ [] ∧ (used ≠ [] ∧ GoogleSql.Tree.tableReasons text m = []) then [.value "script" "CREATE FUNCTION" ("a query in the body of a function with a parameter of ANY TYPE or a query in its body (" ++ names ++ ") that reads a table")
      "a body that reads no table; the query can stand in the statement itself, or its result can be an argument of the function; for a function project.dataset.name an external contract is possible too"] else []) ++
    (if !used.isEmpty && count captured != 0 then [.value "script" "CREATE FUNCTION" ("the name of a variable of the script in the body of a function with a parameter of ANY TYPE or a query in its body (" ++ names ++ "); BigQuery does not allow it either") "the value as an argument of the function"] else [])

/-- 意味: スクリプトの文 1 つを、答え `m` から読む。`ScopeTemplate` の関数を呼びうる文は、その本体を続けた文字列（`widened`）について読む。 -/
def readItem (env : GoogleSql.Tree.Env) (s : Scope) (it : GoogleSql.Tree.Script.Item) (m : Msg) : GoogleSql.Tree.V (List Command × Scope) :=
  GoogleSql.Tree.withReasons (expansionReasons (usedTemplates s it.sql) it.sql (widened s it).sql m) ((widened s it).read env s m)

theorem readItem_ok {env : GoogleSql.Tree.Env} {s : Scope} {it : GoogleSql.Tree.Script.Item} {m : Msg} {x : List Command × Scope} (h : readItem env s it m = .ok x) :
    (widened s it).read env s m = .ok x := (GoogleSql.Tree.withReasons_ok.1 h).2

/-- 題名: 解析器が関数の本体を展開した答えにも、解析した文に無いテーブルは現れない

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの -/
theorem readItem_tables {env : GoogleSql.Tree.Env} {s : Scope} {it : GoogleSql.Tree.Script.Item} {m : Msg} {x : List Command × Scope} (h : readItem env s it m = .ok x) :
    ∀ c ∈ GoogleSql.Tree.tablesOf m, GoogleSql.Tree.TableNamed it.sql m c := by
  obtain ⟨h1, h2⟩ := GoogleSql.Tree.withReasons_ok.1 h
  have hw : GoogleSql.Tree.tableReasons (widened s it).sql m = [] := (List.append_eq_nil_iff.1 (GoogleSql.Tree.withReasons_ok.1 h2).1).1
  by_cases hu : usedTemplates s it.sql = []
  · have e : (widened s it).sql = it.sql := by simp [widened, hu, withBodies]
    exact GoogleSql.Tree.tables_ok (e ▸ hw)
  · refine GoogleSql.Tree.tables_ok (Classical.byContradiction fun hn => ?_)
    have h3 := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h1).1).2
    rw [ite_eq_left ⟨hn, hu, hw⟩] at h3
    cases h3

/-- What the options of the tool's own statement do is read from the settings (`RawNode.expires`, `RawNode.filterOn`, the premises of the settings), where more is known of them than in
the text. An author's statement with the same text does the same.

意味: 文 `it` の答え `m` のうち、文の意味として読むもの。ツールが設定から書いた文なら、`OPTIONS` を除いたもの（`Tree.undecorated`）。 -/
def Desk.view (t : Desk) (it : GoogleSql.Tree.Script.Item) (m : Msg) : Msg := if (t.own.lookup it.whole).isSome then GoogleSql.Tree.undecorated m else m

/-- 意味: 文 `it` を、答え `m` から読む（`readItem`）。ツールが設定から書いた文では、除いた部分にも、文に無いテーブルが現れないことと、クエリの列が、強制される契約の列と同じであること（`Tree.contractReasons`）を確かめる。 -/
def Desk.reads (t : Desk) (s : Scope) (it : GoogleSql.Tree.Script.Item) (m : Msg) : GoogleSql.Tree.V (List Command × Scope) :=
  GoogleSql.Tree.withReasons (if (t.own.lookup it.whole).isSome then GoogleSql.Tree.tableReasons it.sql m ++ GoogleSql.Tree.contractReasons m else []) (readItem t.env s it (t.view it m))

theorem Desk.reads_item {t : Desk} {s : Scope} {it : GoogleSql.Tree.Script.Item} {m : Msg} {x : List Command × Scope} (h : t.reads s it m = .ok x) :
    readItem t.env s it (t.view it m) = .ok x := (GoogleSql.Tree.withReasons_ok.1 h).2

theorem Desk.reads_ok {t : Desk} {s : Scope} {it : GoogleSql.Tree.Script.Item} {m : Msg} {x : List Command × Scope} (h : t.reads s it m = .ok x) :
    (widened s it).read t.env s (t.view it m) = .ok x := readItem_ok (Desk.reads_item h)

/-- 題名: 読めた文の答えに、文に書かれていないテーブルは現れない

ツールが設定から書いた文の、除いた部分についても言う。

変数:
* `t` — スクリプトの読み取りに渡すもの
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `x` — 文がすることと、次の文の前に見えるもの -/
theorem Desk.reads_tables {t : Desk} {s : Scope} {it : GoogleSql.Tree.Script.Item} {m : Msg} {x : List Command × Scope} (h : t.reads s it m = .ok x) :
    ∀ c ∈ GoogleSql.Tree.tablesOf m, GoogleSql.Tree.TableNamed it.sql m c := by
  obtain ⟨h1, h2⟩ := GoogleSql.Tree.withReasons_ok.1 h
  unfold Desk.view at h2
  split at h2
  · rename_i ho; rw [ite_eq_left ho] at h1; exact GoogleSql.Tree.tables_ok (List.append_eq_nil_iff.1 h1).1
  · exact readItem_tables h2

def Desk.parse (t : Desk) (j : Nat) (text : String) : M Request :=
  encodeRequest t.ds (parseId t.node t.path j) .parseScript (GoogleSql.Analyzer.scriptRequest GoogleSql.Analyzer.settings text)

/-- 意味: 文 1 つの解析の要求。スクリプトがそれまでに作ったテーブルは、同じ名前の依存先のテーブルに代わる。見えるテーブルどうしか、スクリプトが
作った関数どうしに、大文字と小文字だけが違う名前があれば、解析器が区別できないので断る。 -/
def Desk.statement (t : Desk) (j k : Nat) (s : Scope) (it : GoogleSql.Tree.Script.Item) : M Request :=
  let used := usedTemplates s it.sql
  let text := (widened s it).sql
  match safeCall? used text, shortLived? s it.sql with
  | some f, _ => stopUnsupported t.node "SQL" (safeText f)
  | none, some f => stopUnsupported t.node "CREATE FUNCTION" ("a call of the temporary function " ++ f ++ " in the body of a function that stays, which BigQuery does not allow in this order; let the body call functions that stay")
  | none, none =>
  match declaredTwice? t.contracts s text, miswritten? s text with
  | some f, _ => stopUnsupported t.node "SQL" ("the function " ++ f ++ " has a definition that Flowtract reads, in an operation of the project, and an external contract is about that name too, or about the same name without a project; remove the contract, and write the call as the function is defined")
  | none, some (c, f) => stopUnsupported t.node "SQL" ("the statement calls " ++ c ++ ", and the project defines " ++ f ++ ": BigQuery tells the names of functions apart by letter case, and gives a name without a project the project that runs the statement, which the artifact does not state; write the call as the function is defined")
  | none, none =>
  match unsaidCall? t.contracts t.tables s text with
  | some (f, why) => stopUnsupported t.node "SQL" ("the contract of " ++ f ++ " promises equal results for equal arguments (same), but " ++ why)
  | none =>
  match (GoogleSql.Tree.firstOnlyCase? (s.tables.map (·.name) ++ t.tables.map (·.table) ++
      (contractEntries t.contracts text).map fun e => ".".intercalate e.path)).or (GoogleSql.Tree.firstOnlyCase? s.callable) with
  | some (a, b) => stopAsk t.node [.confused a b]
  | none => match ask (GoogleSql.Tree.scriptSettings GoogleSql.Analyzer.settings) (t.tables.filter fun x => (s.table? x.table).isNone) t.contracts text with
  | .ok m => encodeAnalysis t.ds (statementId t.node t.path j k) (withBodies "" used) (asked used it.sql (connected it.sql ((s.hiding it.hides).extend m)))
  | .error l => stopAsk t.node l

/-- 題名: スクリプトの文の解析の要求は、その文の解析と、その文に、解析器が展開する関数の本体を続けた文字列の構文木を求める、2 つの呼び出しになる

答えは、この続けた文字列（`widened`）について読む。解析器に渡す関数の本体が、この文字列のどこにあるかは、`placedBodies_same` が述べる。

変数:
* `t` — 解析の状況
* `j`、`k` — ジョブと文の番号
* `s` — 文の前に見えるもの
* `it` — 文
* `r` — 要求 -/
theorem statement_text {t : Desk} {j k : Nat} {s : Scope} {it : GoogleSql.Tree.Script.Item} {r : Request} (h : t.statement j k s it = .ok r) :
    ∃ m a q, m.get? "sql_statement" = some [.str it.sql] ∧ Proto.encode t.ds m = .ok a ∧
      Proto.encode t.ds (GoogleSql.Analyzer.scriptRequest GoogleSql.Analyzer.settings (widened s it).sql) = .ok q ∧
      r.calls = [⟨meaningId (statementId t.node t.path j k), .analyze, a⟩, ⟨syntaxId (statementId t.node t.path j k), .parseScript, q⟩] := by
  unfold Desk.statement at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  split at h
  · cases h
  · cases h
  split at h
  · cases h
  split at h
  · exact absurd h stopAsk_ne
  split at h
  · rename_i m hm
    have hq := asked_statement (used := usedTemplates s it.sql) (sql := it.sql) (m := connected it.sql ((s.hiding it.hides).extend m)) (connected_statement (by
      obtain ⟨n, fs⟩ := m
      refine Eq.trans ?_ (ask_statement hm)
      exact GoogleSql.Tree.lookup_mapped (fun ⟨f, v⟩ => by dsimp only; split <;> rfl) (fun v => rfl) fs))
    obtain ⟨-, -, x, a, q, hx, ha, hs, hr⟩ := encodeAnalysis_ok h
    rw [hq] at hx
    cases hx
    exact ⟨_, a, q, hq, ha, by rwa [← withBodies_split] at hs, hr⟩
  · exact absurd h stopAsk_ne

/-- **Under `same` no column of a table that is read is passed over in silence.** Every column is handed over by name or listed by the author as having no influence; the report names the latter (`contractAsks_told`).

題名: 同じ結果を約束する契約の関数を呼ぶ文では、処理が読むテーブルの列のどれもが、契約の関数に渡す列か、作者が結果に影響しないと名前を挙げた列である。挙げられるのは、読むテーブルに在り、渡していない列だけであり、約束は列を番号で選ばない

述べていないこと: 宣言に無い疑似列。それが結果に影響しないことは、外部で確認する前提（`ignoredAsk`）に入る。Flowtract が CALL と EXECUTE IMMEDIATE の代わりに書く呼び出しのどれもが、ここで言う呼び出しであることは、`effects_columns` が述べる。

変数:
* `t` — 解析の状況
* `j`、`k` — ジョブと文の番号
* `s` — 文の前に見えるもの
* `it` — 文
* `r` — 要求
* `c` — 契約
* `e` — 契約の述べる効果
* `p` — 同じ引数に同じ結果を返すという約束
* `n` — 処理が読むテーブル
* `named` — 契約の関数に渡す、そのテーブルの列
* `cols` — そのテーブルの列のすべて -/
theorem statement_columns {t : Desk} {j k : Nat} {s : Scope} {it : GoogleSql.Tree.Script.Item} {r : Request} (h : t.statement j k s it = .ok r)
    {c : ContractDecl} (hc : c ∈ t.contracts) (hcall : fold c.callee.fn ∈ (Adapter.calledPaths (widened s it).sql).map fold ∨ ("`" ++ c.callee.fn ++ "`").toList <:+: it.sql.toList)
    {e : GoogleSql.Core.OutsideEffect} {p : GoogleSql.Core.Same} (he : c.effect = some e) (hp : c.same = some p) :
    p.columns = none ∧ (∀ x ∈ e.ignores, x.1 ∈ e.reads) ∧
      ∀ n named, (n, named) ∈ c.readParts e → ∃ cols, columnsSeen t.tables s n = some cols ∧
        (∀ x ∈ cols, (∃ y ∈ named, GoogleSql.Tree.sameColumn x y) ∨ ∃ y, (n, y) ∈ e.ignores ∧ GoogleSql.Tree.sameColumn x y) ∧
        ∀ y, (n, y) ∈ e.ignores → ∃ x ∈ cols, GoogleSql.Tree.sameColumn y x ∧ ∀ z ∈ named, ¬ GoogleSql.Tree.sameColumn x z := by
  have hu : unsaidCall? t.contracts t.tables s (widened s it).sql = none := by
    unfold Desk.statement at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    split at h
    · cases h
    · cases h
    split at h
    · cases h
    · assumption
  have hu : unsaid? t.tables s c = none := by
    have := List.findSome?_eq_none_iff.1 hu c (List.mem_filter.2 ⟨hc, by
      rw [mayCall, Bool.or_eq_true, Bool.and_eq_true]
      refine hcall.imp List.contains_iff_mem.2 fun hi => ⟨by rw [he]; rfl, occurs_of (hi.trans ?_)⟩
      rw [show (widened s it).sql = it.sql ++ withBodies "" (usedTemplates s it.sql) from withBodies_split _ _, String.toList_append]
      exact (List.prefix_append _ _).isInfix⟩)
    simpa using this
  unfold unsaid? at hu
  rw [he, hp] at hu
  dsimp only at hu
  split at hu
  · cases hu
  rename_i h1
  split at hu
  · cases hu
  rename_i h2
  refine ⟨by simpa using h1, fun x hx => by simpa using List.find?_eq_none.1 h2 x hx, fun n named hn => ?_⟩
  have h3 := List.findSome?_eq_none_iff.1 hu _ hn
  dsimp only at h3
  split at h3
  · cases h3
  rename_i cols hcols
  refine ⟨cols, hcols, ?_⟩
  split at h3
  · rename_i h4 h5
    simp only [notAmong, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false, List.any_append, Bool.or_eq_true, List.any_eq_true, ignoredOf, List.mem_map, List.mem_filter, beq_iff_eq] at h4 h5
    constructor
    · intro x hx
      rcases h4 x hx with h | ⟨y, ⟨⟨a, b⟩, ⟨ha, rfl⟩, rfl⟩, hy⟩
      · exact .inl h
      · exact .inr ⟨_, ha, hy⟩
    · intro y hy
      obtain ⟨x, ⟨hx, hx'⟩, hxy⟩ := h5 y ⟨(n, y), ⟨hy, rfl⟩, rfl⟩
      exact ⟨x, hx, hxy, fun z hz hs => by simpa [hs] using List.any_eq_false.1 hx' z hz⟩
  · cases h3
  · cases h3

/-- **What is written for a CALL or a text is among the calls that are examined.** With `step_effects`, which says that every such processing of a delivered translation is replaced so (`Tree.Declares`), no declared
effect escapes the check of `unsaid?`.

題名: 手続きの呼び出しや EXECUTE IMMEDIATE の代わりに書いた文の並びには、処理について宣言した契約のどれについても、その関数を呼ぶ文がある。その文を読んだなら、同じ結果の約束がある契約の、処理が読むテーブルの列は、どれも渡したか、影響しないと名前を挙げたものである

変数:
* `t` — 解析の状況
* `own` — 書き直した文の並び
* `what`、`statement` — 文の種類と、処理
* `exprs` — 引数の式
* `variable?`、`all` — 結果を受け取る変数
* `c` — 契約
* `e` — 契約の述べる効果
* `p` — 同じ引数に同じ結果を返すという約束 -/
theorem effects_columns {t : Desk} {own : List GoogleSql.Tree.Script.Item} {what statement : String} {exprs : List String} {variable? : Nat → Option String} {all : Option (List String)}
    (h : GoogleSql.Tree.Declares t.served own what statement exprs variable? all) {c : ContractDecl} (hc : c ∈ t.contracts) {e : GoogleSql.Core.OutsideEffect} {p : GoogleSql.Core.Same}
    (he : c.effect = some e) (hs : e.statement = statement) (hp : c.same = some p) :
    ∃ it ∈ own, ∀ (j k : Nat) (s : Scope) (r : Request), t.statement j k s it = .ok r → ∀ n named, (n, named) ∈ c.readParts e → ∃ cols, columnsSeen t.tables s n = some cols ∧
      ∀ x ∈ cols, (∃ y ∈ named, GoogleSql.Tree.sameColumn x y) ∨ ∃ y, (n, y) ∈ e.ignores ∧ GoogleSql.Tree.sameColumn x y := by
  obtain ⟨v, hv, h1, h2⟩ : ∃ v, c.served? = some v ∧ v.effect = e ∧ v.fn = c.callee.fn := by
    unfold ContractDecl.served?; rw [he]; exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨it, hit, hn⟩ := h.called (List.mem_filterMap.2 ⟨c, hc, hv⟩) (by rw [h1, hs])
  refine ⟨it, hit, fun j k s r hr n named hm => ?_⟩
  obtain ⟨cols, h3, h4, -⟩ := (statement_columns hr hc (.inr (h2 ▸ hn)) he hp).2.2 n named hm
  exact ⟨cols, h3, h4⟩

/-! ## The replay -/

/-- 意味: 人に見せるための、文の最初の行。空の行とコメントの行を除く。長ければ切る。 -/
def firstLine (sql : String) : String :=
  let ls := (sql.splitOn "\n").map fun l => l.trimAscii.toString
  let l := (ls.find? fun l => !(l.isEmpty || l.startsWith "--" || l.startsWith "#")).getD ""
  if l.length ≤ 100 then l else String.ofList (l.toList.take 100) ++ "…"

/-- 意味: スクリプトの読み取りの結果。`wait` は、まだ要る要求。`read` は、読んだ文と、最後の文の後に見えるもの。 -/
inductive Replay where
  | wait (requests : List Request)
  | read (commands : List Command) (scope : Scope) (exchanges : List (Request × ByteArray × List (String × String)))

/-- 意味: 「テーブルが見つからない」という解析器のメッセージに書かれた、テーブルの名前（引用符を除く）。ほかのメッセージでは「なし」。 -/
def tableNotFound? (message : String) : Option String :=
  match message.splitOn "Table not found: " with
  | _ :: rest :: _ => some (String.ofList ((rest.toList.takeWhile fun c => c != ' ' && c != ';').filter (· != '`')))
  | _ => none

/-- An operation that only deletes from its own table and inserts into it says nowhere what the table is. Declaring it as an input is refused, because the operation makes it.

意味: ノード `name` の文が、自分のテーブルを、まだ在ると分からない所で読むか変えることを述べる、断る理由の見出し。 -/
def ownAbsent (name : String) : String :=
  "a statement that reads or changes " ++ name ++ ", the table of this node itself, where the statements before it do not say that the table is there. An operation that changes its own table in every run has to begin with CREATE TABLE IF NOT EXISTS, the columns, and the PARTITION BY and CLUSTER BY that the existing table has: " ++
    "Flowtract then reads the statements for a run without the table and for a run with it. A statement sent before the query of a node (a dbt pre-hook, pre_operations of Dataform) finds no table in the first run: write it after the query, or into the query. " ++
    "If the statement is a CALL or an EXECUTE IMMEDIATE that itself makes the table, write `gives := .newTable` in its contract, not `.table`; a temporary table cannot be declared so. To declare the table as an input or a dependency does not help"

/-- 意味: 前の文が作ったか消した、テーブルでないもの `o` を、後の文が読むか変えることを述べる、断る理由の見出し。 -/
def besideOwn (o : GoogleSql.Tree.ScopeObject) : String :=
  "a statement that uses " ++ o.name ++ ", " ++ o.kind.said ++ " that a statement before it in the same operation " ++ (if o.there then "makes. Flowtract reads such a statement only alone with its table: put the statements that use it into another node"
    else "drops, so that it is not there")

/-- The text of `SET s = e` for a variable without a written type begins with an IF of Flowtract (`givenText`), so the message of the analyzer speaks of an IF the script does not have.

意味: 解析器がノード `node` の文 `it` を断ったことの見出し。型を書かずに宣言した変数への代入で、値の型が変数の型に合わないときは、解析器の文が道具の書いた `IF` についてのものなので、
その代入のことを述べる。見つからないテーブルが、前の文の作った外部テーブルかビューか、消したもの（`objects`）なら、そのことを述べる（`besideOwn`）。ノード自身のものなら、そのことを述べる（`ownAbsent`）。ノードが順序のためだけに依存するアサーションのビュー（`ordering` にあるもの）なら、
テーブルを作るクエリと同じ理由を述べる（`assertionReadText`）。

例: `DECLARE s DEFAULT 1; SET s = '5';` では、変数 `s` への代入。 -/
def rejectedItem (node : String) (ordering : List String) (objects : List GoogleSql.Tree.ScopeObject) (it : GoogleSql.Tree.Script.Item) (text : String) : String :=
  let own := text.startsWith "No matching signature for function IF" && (GoogleSql.Lex.lex it.whole.toList).all (·.upper != "IF")
  let assigned (to : String) : String :=
    "the assignment to " ++ to ++ " of a value whose type does not fit the variable. The DECLARE names no type, so the variable has the type of its DEFAULT; the IF in the message is Flowtract's way to compare the two types, and the SQL has none. An explicit CAST in the SET says which conversion is meant"
  match own, it.kind with
  | true, .set name => assigned ("the variable " ++ name)
  | true, .fields names => assigned ("one of the variables " ++ ", ".intercalate names)
  | _, _ => match (tableNotFound? text).bind fun n => (objects.find? (·.name == n)) with
    | some o => besideOwn o
    | none =>
    if tableNotFound? text = some node then ownAbsent node
    else match (tableNotFound? text).filter ordering.contains with
      | some view => "a statement that reads the view of an assertion: " ++ assertionReadText view
      | none => rejectedFeature text

/-- 意味: 解析器の文 `text` が、関数が見つからないと述べ、それまでの文の作る、本体を読まない関数 `made` のどれかの名前を挙げているときに、契約に書く、その関数を作る文。ほかでは空。 -/
def definitionHint (made : List (String × Option String)) (text : String) : String :=
  match ["Function not found: ", "Table-valued function not found: "].findSome? fun h => if text.startsWith h then some (String.ofList (((text.toList.drop h.length).takeWhile fun c => c != ' ' && c != ';').filter (· != '`'))) else none with
  | none => ""
  | some f => ((made.find? fun x => GoogleSql.mayName f x.1).bind (·.2)).elim "" fun t =>
    " The contract has to state the statement that makes the function, as it stands in this script: callee := { fn := " ++ f.quote ++ definitionPart t ++ " }"

/-- 意味: 文 `it` の要求への答え。解析器が文を断ったときの見出しと、`made`（それまでの文が作った、本体を読まない関数）について書き足すことのほかは、`answerOf` と同じである。 -/
def Desk.answer (t : Desk) (s : GoogleSql.Tree.Scope) (it : GoogleSql.Tree.Script.Item) (r : Request) (made : List (String × Option String) := []) : M (Option (Msg × ByteArray)) :=
  match (t.responses.find? (·.id == r.id)).map Response.reply with
  | some (.answer 1 payload) => stopUnsupported t.node (rejectedItem t.node t.ordering s.objects it (payloadText payload)) (itemPlaces t.queries it (payloadText payload) ++ definitionHint made (payloadText payload))
  | _ => answerOf t.ds t.responses t.node r (itemPlaces t.queries it)

/-- 題名: 文の要求への答えが読めるのは、答えそのものが同じに読めるときである

変数:
* `t` — スクリプトの読み取りに渡すもの
* `s` — 文の前に見えるもの
* `it`、`r` — 文と、その要求
* `made` — それまでの文が作った、本体を読まない関数
* `x` — 読めた答え -/
theorem Desk.answer_ok {t : Desk} {s : GoogleSql.Tree.Scope} {it : GoogleSql.Tree.Script.Item} {r : Request} {made : List (String × Option String)} {x : Option (Msg × ByteArray)} :
    t.answer s it r made = .ok x ↔ answerOf t.ds t.responses t.node r = .ok x := by
  unfold Desk.answer
  split
  · rename_i h
    obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.1 h
    simp [answerOf, h1, h2, stopUnsupported]
  · exact answerOf_say

/-- 意味: 人に見せるための、文 `it` の最初の行（`firstLine`）。ツールが設定から書いた文では、ツールが送る形のもの。繰り返しの 2 回目からの文は、書かれた文字列を持たないので（`whole` が空）、解析器に渡すものを使う。 -/
def Desk.shown (t : Desk) (it : GoogleSql.Tree.Script.Item) : String := firstLine ((t.own.lookup it.whole).getD (if it.whole.isEmpty then it.sql else it.whole))

/-- 意味: 命令 `c` が、行を作る問い合わせとして書くテーブル。すでに在るテーブルについての `CREATE TABLE IF NOT EXISTS` は、問い合わせにならないので、数えない。`s` は、文の前に見えるもの。 -/
def queriedWrites (s : Scope) (c : Command) : List String :=
  match c.creates with
  | some (n, .keep, _) => if (s.table? n).isSome then [] else c.writes
  | _ => c.writes

/-- 意味: ジョブの文を、順に読む。答えの無い文があれば、要求を集める。その文が、後の文に見えるものを変えるなら、そこで止まる。 -/
def Desk.items (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → List Request → M Replay
  | _, s, [], needed => .ok (if needed.isEmpty then .read [] s [] else .wait needed)
  | k, s, it :: its, needed => do
    let r ← t.statement j k s it
    match ← t.answer s it r s.unread with
    | none => if it.changesScope then .ok (.wait (needed ++ [r])) else t.items j (k + 1) s its (needed ++ [r])
    | some (m, payload) =>
      match t.reads s it m with
      | .error e => stopReasons t.node (e.known t.env.declared)
      | .ok (cs, s') =>
        match ← t.items j (k + 1) s' its needed with
        | .wait rs => .ok (.wait rs)
        | .read cs' s'' ex => .ok (.read (cs ++ cs') s'' ((r, payload, cs.flatMap fun c => (queriedWrites s c).map (·, t.shown it)) :: ex))

/-- 意味: ジョブを、順に読む。 -/
def Desk.jobs (t : Desk) : Nat → Scope → List String → M Replay
  | _, s, [] => .ok (.read [] s [])
  | j, s, text :: texts => do
    let r ← t.parse j text
    match ← answerOf t.ds t.responses t.node r (jobPlacesIn t.queries (t.joined j) text) with
    | none => .ok (.wait [r])
    | some (m, payload) =>
      match GoogleSql.Tree.Script.items t.served (t.joined j) text m with
      | .error e => stopReasons t.node (e.known t.env.declared)
      | .ok its =>
        match ← t.items j 0 s its [] with
        | .wait rs => .ok (.wait rs)
        | .read cs s' ex =>
          match ← t.jobs (j + 1) s'.nextJob texts with
          | .wait rs => .ok (.wait rs)
          | .read cs' s'' ex' => .ok (.read (cs ++ cs') s'' ((r, payload, []) :: ex ++ ex'))

/-! ## Where the commands come from -/

/-- 意味: 要求 `r` に、内容 `m` の答えが渡されていること。 -/
def Answered (ds : Descriptors) (rs : List Response) (r : Request) (m : Msg) : Prop :=
  ∃ resp payload, rs.find? (·.id == r.id) = some resp ∧ resp.reply = .answer 0 payload ∧ r.entry.decode ds payload = .ok m

/-- 意味: `cs` が、ジョブの文 `its` を順に、それぞれの要求への答えから読んだものであること。 -/
inductive Items (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → List Command → Scope → Prop
  | nil {k s} : Items t j k s [] [] s
  | cons {k s it its r m cs s' cs' s''} : t.statement j k s it = .ok r → Answered t.ds t.responses r m → t.reads s it m = .ok (cs, s') →
      Items t j (k + 1) s' its cs' s'' → Items t j k s (it :: its) (cs ++ cs') s''

/-- **The commands come from the texts.**

意味: `cs` が、ジョブの文字列 `texts` を順に、文に切り、それぞれの文の答えから読んだものであること。 -/
inductive Jobs (t : Desk) : Nat → Scope → List String → List Command → Scope → Prop
  | nil {j s} : Jobs t j s [] [] s
  | cons {j s text texts r m its cs s' cs' s''} : t.parse j text = .ok r → Answered t.ds t.responses r m →
      GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its → Items t j 0 s its cs s' → Jobs t (j + 1) s'.nextJob texts cs' s'' →
      Jobs t j s (text :: texts) (cs ++ cs') s''

theorem answered_of {ds : Descriptors} {rs : List Response} {n : String} {r : Request} {m : Msg} {payload : ByteArray} {say : String → String}
    (h : answerOf ds rs n r say = .ok (some (m, payload))) : Answered ds rs r m :=
  let ⟨resp, h1, h2, h3⟩ := answerOf_some h
  ⟨resp, payload, h1, h2, h3⟩

theorem Desk.items_ok {t : Desk} {j : Nat} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {needed : List Request} {cs s' ex},
    t.items j k s its needed = .ok (.read cs s' ex) → needed = [] ∧ Items t j k s its cs s'
  | [], k, s, needed, cs, s', ex, h => by
    simp only [Desk.items] at h
    split at h
    · rename_i h1; cases h; exact ⟨List.isEmpty_iff.1 h1, .nil⟩
    · cases h
  | it :: its, k, s, needed, cs, s', ex, h => by
    simp only [Desk.items] at h
    obtain ⟨r, h1, h⟩ := bind_ok h
    obtain ⟨a, h2, h⟩ := bind_ok h
    split at h
    · split at h
      · cases h
      · have := (Desk.items_ok h).1; simp at this
    · split at h
      · exact absurd h stopReasons_ne
      · rename_i h3
        obtain ⟨b, h4, h⟩ := bind_ok h
        split at h
        · cases h
        · cases h
          obtain ⟨h5, h6⟩ := Desk.items_ok h4
          exact ⟨h5, .cons h1 (answered_of (Desk.answer_ok.1 h2)) h3 h6⟩

/-- 題名: 読み終えたスクリプトの文は、どれも、ジョブの文字列から切り出した文についての、解析器への要求の答えを読んだものである

変数:
* `t` — スクリプトの読み取りに渡すもの
* `texts` — ジョブの文字列
* `j` — 最初のジョブの番号
* `s` — 最初の文の前に見えるもの
* `cs` — 読んだ文
* `s'` — 最後の文の後に見えるもの
* `ex` — やり取りの記録 -/
theorem Desk.jobs_ok {t : Desk} : ∀ {texts : List String} {j : Nat} {s : Scope} {cs s' ex},
    t.jobs j s texts = .ok (.read cs s' ex) → Jobs t j s texts cs s'
  | [], j, s, cs, s', ex, h => by cases h; exact .nil
  | text :: texts, j, s, cs, s', ex, h => by
    simp only [Desk.jobs] at h
    obtain ⟨r, h1, h⟩ := bind_ok h
    obtain ⟨a, h2, h⟩ := bind_ok h
    split at h
    · cases h
    · split at h
      · exact absurd h stopReasons_ne
      · rename_i h3
        obtain ⟨b, h4, h⟩ := bind_ok h
        split at h
        · cases h
        · obtain ⟨c, h5, h⟩ := bind_ok h
          split at h
          · cases h
          · cases h
            exact .cons h1 (answered_of h2) h3 (Desk.items_ok h4).2 (Desk.jobs_ok h5)

/-- 意味: 解析器の答え `m` が文 `sql` について挙げるどのテーブルの名前も、文に、大文字と小文字まで同じに書かれていること。 -/
def AsWritten (sql : String) (m : Msg) : Prop := ∀ c ∈ GoogleSql.Tree.tablesOf m, GoogleSql.Tree.TableNamed sql m c

/-- 意味: ジョブの文字列 `texts` のどれについても、切り出したどの文にも、要求への答えがあり、答えの挙げるどのテーブルの名前も、文に、大文字と小文字まで
同じに書かれていること。`EXECUTE IMMEDIATE` の文字列、手続きの本体、繰り返しの中の文も、切り出した文に含まれる。 -/
def Desk.AsWritten (t : Desk) (texts : List String) : Prop :=
  ∀ text ∈ texts, ∃ j r m its, t.parse j text = .ok r ∧ Answered t.ds t.responses r m ∧ GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its ∧
    ∀ it ∈ its, ∃ k s r m, t.statement j k s it = .ok r ∧ Answered t.ds t.responses r m ∧ Translate.AsWritten it.sql m

theorem Items.asWritten {t : Desk} {j k : Nat} {s : Scope} {its : List GoogleSql.Tree.Script.Item} {cs : List Command} {s' : Scope} (h : Items t j k s its cs s') :
    ∀ it ∈ its, ∃ k s r m, t.statement j k s it = .ok r ∧ Answered t.ds t.responses r m ∧ Translate.AsWritten it.sql m := by
  induction h with
  | nil => exact nofun
  | cons h1 h2 h3 _ ih =>
    intro it hit
    rcases List.mem_cons.1 hit with rfl | hit
    · exact ⟨_, _, _, _, h1, h2, Desk.reads_tables h3⟩
    · exact ih it hit

/-- Every table is written as it is named, in every statement of a script that was read. -/
theorem Jobs.asWritten {t : Desk} {j : Nat} {s : Scope} {texts : List String} {cs : List Command} {s' : Scope} (h : Jobs t j s texts cs s') : t.AsWritten texts := by
  induction h with
  | nil => exact nofun
  | cons h1 h2 h3 h4 _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, _, _, _, h1, h2, h3, h4.asWritten⟩
    · exact ih x hx

end Flowtract.Translate

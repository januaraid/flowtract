import Flowtract.Translate.Delivered
import Flowtract.Translate.Readings
import Flowtract.Translate.Said.Shape

/-!
# Flowtract.Translate.BranchCheck — the check of the statements written for the branches of a script

`Tree.jobs_permit` says that a list of statements permits what the script with its branches permits, where a check of the list succeeds. `followed` is this check for the statements a
translation was made from: `Desk.readJobs` reads the statements of a script once more, with the element of the list each belongs to. A run computes it (`Desk.follows`) and refuses a script that
does not pass (`Script.read`, `operationStep`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope Original ReadStmt ReadJob Part Target stmtsOf)

/-! ## The names of the variables -/

/-- 意味: 文字の並び `l` の中に、並び `x` が続けて現れること。 -/
def holdsChars (x : List Char) : List Char → Bool
  | [] => x.isPrefixOf []
  | c :: l => x.isPrefixOf (c :: l) || holdsChars x l

/-- 意味: 条件の変数の名前に入っている文字の並び。 -/
def flagMark : List Char := ":flowtract_if_".toList

/-- 意味: テーブルの名前 `n` が、条件の変数の名前の形であること。どのジョブの変数でもよい。 -/
def isFlag (n : String) : Bool := isScriptVar n && holdsChars flagMark n.toList

/-- 意味: ジョブ `j` の、並びのために加えた変数の名前。`declared` は、条件の下で宣言する変数。 -/
def addedNames (declared : List String) (j : Nat) : GoogleSql.Tree.Added.Names where
  name i := "@" ++ toString j ++ ":" ++ GoogleSql.Tree.variableKey (GoogleSql.Tree.openName i)
  flag := isFlag
  declared := declared

/-! ## The check of a script -/

/-- 意味: 条件の下で宣言する変数。条件の付いた部分のために書いた、条件の無い SET が書く変数である。 -/
def blanked (js : List (ReadJob Part)) : List String :=
  js.flatMap fun x => (x.1.zip x.2).flatMap fun y => match y.1 with
    | .run (some _) _ => y.2.flatMap fun e => match e.stmt with
      | .set a => a.tables
      | _ => []
    | _ => []

/-- 意味: 行を変える文の対象のテーブル。 -/
def changedTables (js : List (ReadJob Part)) : List Target :=
  ((stmtsOf js).filterMap fun e => match e.stmt with
    | .other (.dml t _) | .other (.gated _ (.dml t _)) => some t
    | _ => none).eraseDups

/-- 意味: 文が行を変えるテーブル `t` が、最初の文の前に `before` に見えるものと、同じ型の列を同じ順に持つこと。 -/
def startsAs (before : Scope) (t : Target) : Bool :=
  t.sound && (before.table? t.name).any fun x => decide (t.types = x.cols.filterMap (·.2.sql?))

/-- `Script.nodes` accepts CREATE TABLE IF NOT EXISTS only where it knows whether the table is there (`Command.step`). That what is said here holds where the script starts is
`Translate.Starts.hold`.

意味: スクリプトの前のテーブルについて、分かっていること。スクリプトが行を変えるもののうち、`before` に同じ型の列で見えるものは、在って、行が列の型に合う。途中の文が列を変えた後のテーブルは、入らない。見えない対象のテーブルは、
それを書くか消す最初の文が、一時的でないテーブルの `CREATE TABLE IF NOT EXISTS` なら、無い。変換は、そのような文を、テーブルが在るか無いかが分かっている場合ごとに読む。 -/
def startTables (before : Scope) (js : List (ReadJob Part)) : GoogleSql.Tree.KnownTables where
  fits := (changedTables js).filter (startsAs before)
  absent := if (before.table? before.target).isNone && ((stmtsOf js).find? fun e => e.stmt.touches.contains before.target).any (fun e => match e.stmt with
    | .other c => c.creates.any fun x => x.2.1 == .keep && !x.2.2
    | _ => false) then [before.target] else []

/-- 意味: 並びのために加えた変数の名前であること。条件の変数か、条件の下で宣言する変数である。 -/
def addedIn (js : List (ReadJob Part)) (n : String) : Bool := isFlag n || (blanked js).contains n

/-- 意味: 読んだスクリプト `js` に分岐が無いか、分岐のために書いた文の並びが、検査を通ること。 -/
def followed (before : Scope) (js : List (ReadJob Part)) : Bool :=
  (js.all fun x => GoogleSql.Tree.straight x.1 x.2) || (blanked js).all isScriptVar &&
    GoogleSql.Tree.checkJobs (addedNames (blanked js)) (changedTables js) 0 { tables := startTables before js } js

/-! ## The check in a run -/

/-- 意味: `j` 番から後のジョブの文字列 `texts` のどれにも、分岐が無いこと。読めなければ偽。文を読まずに決まる。 -/
def Desk.plain (t : Desk) : Nat → List String → Bool
  | _, [] => true
  | j, text :: texts =>
    match t.parse j text with
    | .error _ => false
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match GoogleSql.Tree.Script.grouped t.served (t.joined j) text m with
        | .error _ => false
        | .ok (ops, gs) => GoogleSql.Tree.straight ops (gs.map List.flatten) && t.plain (j + 1) texts
      | _ => false

/-- 意味: Flowtract が名前を付けたテーブルの名前であること。スクリプトの変数のものか、`ROLLBACK` のために行を控えるもの（`Saved.nameAt`）である。後のものは、`flowtract_saved_` の後ろが数字だけの名前で、部分が 1 つである。例: データセットの名前が `flowtract_saved_` で始まるテーブル `p.flowtract_saved_x.t` は、入らない。 -/
def heldName (n : String) : Bool :=
  isScriptVar n || "flowtract_saved_".toList.isPrefixOf n.toList && (n.toList.drop "flowtract_saved_".toList.length).all Char.isDigit

theorem heldName_saved (k : Nat) : heldName (GoogleSql.Tree.Saved.nameAt k) = true := by
  unfold heldName GoogleSql.Tree.Saved.nameAt
  have : (toString k).toList.all Char.isDigit = true := List.all_eq_true.2 fun c hc =>
    Nat.isDigit_of_mem_toDigits (b := 10) (n := k) (by decide) (by decide) (by rwa [Nat.toString_eq_repr, Nat.toList_repr] at hc)
  rw [String.toList_append, List.drop_left, this, Bool.and_true, List.isPrefixOf_iff_prefix.2 (List.prefix_append ..), Bool.or_true]

/-- 意味: 依存先のテーブルにも、スクリプトの対象にも、Flowtract が付ける名前（`heldName`）のものが無いこと。 -/
def Desk.apart (t : Desk) (before : Scope) : Bool := (before.target :: t.tables.map (·.table)).all (!heldName ·)

theorem Desk.apart_held {t : Desk} {before : Scope} (h : t.apart before = true) : heldName before.target = false ∧ ∀ x ∈ t.tables, heldName x.table = false := by
  have h := List.all_eq_true.1 h
  exact ⟨by simpa using h _ List.mem_cons_self, fun x hx => by simpa using h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))⟩

/-- 意味: 変数と同じ名前のテーブルが無く（`Desk.apart`）、ジョブ `texts` に分岐が無いか、分岐のために書いた文の並びが、読めて、検査（`followed`）を通ること。さらに、書かれたスクリプトの形の検査（`Desk.shaped`）を通ること。 -/
def Desk.follows (t : Desk) (before : Scope) (texts : List String) : Bool := t.apart before && (t.plain 0 texts || (t.readJobs 0 before texts).any (followed before)) && t.shaped before texts

/-- 意味: 並び `ops` のうち、検査が通らない最初の要素の番号（`k` から数える）。どれも通れば、最後の後の番号。断る理由に書くためだけに使う。 -/
def firstUnlike (N : GoogleSql.Tree.Added.Names) (tables : List Target) : Nat → GoogleSql.Tree.Stand → List (GoogleSql.Tree.Control.Op Part) → List (List ReadStmt) → Nat
  | k, p, op :: ops, es :: gs => match GoogleSql.Tree.checkOp N tables p es op with
    | some q => firstUnlike N tables (k + 1) q ops gs
    | none => k
  | k, _, _, _ => k

/-- 意味: ジョブの文字列 `texts` のうち、分岐のために書いた文の検査が止まる文。書かれたままの文と、分かれば、その場所。分からなければ「なし」。 -/
def Desk.stopsAt (t : Desk) (before : Scope) (texts : List String) : Option GoogleSql.Tree.Script.Item := do
  let js ← t.readJobs 0 before texts
  let names := addedNames (blanked js)
  let rec go (j : Nat) (p : GoogleSql.Tree.Stand) : List (String × ReadJob Part) → Option GoogleSql.Tree.Script.Item
    | [] => none
    | (text, x) :: l => match GoogleSql.Tree.checkOps (names j) (changedTables js) { p with flags := [], vars := [] } x.1 x.2 with
      | some q => go (j + 1) q l
      | none => match t.parse j text with
        | .error _ => none
        | .ok r => match answerOf t.ds t.responses t.node r with
          | .ok (some (m, _)) => match GoogleSql.Tree.Script.grouped t.served (t.joined j) text m with
            | .error _ => none
            | .ok (_, gs) => gs[firstUnlike (names j) (changedTables js) 0 { p with flags := [], vars := [] } x.1 x.2]?.bind fun g => g.flatten.head?
          | _ => none
  go 0 { tables := startTables before js } (texts.zip js)

/-- What a user can do about each cause that `Desk.shapes` names, by a part of its text; the first that fits counts. -/
def shapeWays : List (String × String) :=
  [("ROLLBACK", "decide with IF, before anything is written, what ROLLBACK would undo, and end the transaction with COMMIT"),
   ("transaction", "a transaction that only holds statements that BigQuery allows there, is not inside another one and ends with COMMIT, or no transaction"),
   ("EXECUTE IMMEDIATE", "the statements of the text in the script itself"),
   ("CREATE PROCEDURE", "the statements of the procedure in the script itself, in place of the CALL"),
   ("CALL", "the statements of the procedure in the script itself, in place of the CALL"),
   ("@@time_zone", "the time zone named in every function that depends on one, in place of the setting"),
   ("ALTER TABLE", "CREATE OR REPLACE TABLE with a query that gives the columns the table is to have"),
   ("TABLE FUNCTION", "the query of the function where it is called"),
   ("FUNCTION", "the query of the function where it is called, or arguments with their types and a body without a query"),
   ("a function that is made twice", "one CREATE OR REPLACE TEMP FUNCTION for every name, outside a transaction"),
   ("ends a variable", "the variable declared at the beginning of the script, under a name of its own"),
   ("already visible", "another name for the variable"),
   ("leaves a variable", "the variable declared, and the function made, before the branch"),
   ("conversion", "a CAST of the value to the type of the variable"),
   ("type is not covered", "a CAST of the value to a type that is supported"),
   ("without a type and a value", "DECLARE with a type or a DEFAULT"),
   ("SET of several variables", "one SET for each variable"),
   ("BREAK, CONTINUE or RETURN", "the condition that ends the loop or the script as an IF around the statements that follow"),
   ("nested too deeply", "fewer blocks and branches inside each other")]

/-- 意味: スクリプトを、書かれた形に戻して比べられなかったときの、断る文章。`why` は、比べるのが止まった理由。 -/
def shapeText (why : String) : String :=
  "a script whose statements Flowtract could not put back into the shape of the script as it is written, so that nothing would say that they do the same. What stopped the comparison: " ++ why ++
    ". This is a limit of its own check and no error of the script. Ways out: " ++ ((shapeWays.find? fun w => (why.splitOn w.1).length > 1).map (·.2)).getD "the script without the form that is named" ++
    "; where a node only makes one table, its query as a table without a script. That Flowtract compares this form as well is work that is still open"

/-- The message for a script whose branches or whose shape the check does not cover. -/
def Desk.branchesText (t : Desk) (before : Scope) (texts : List String) : String :=
  match t.apart before && (t.plain 0 texts || (t.readJobs 0 before texts).any (followed before)), t.shapes before texts with
  | true, .error why => shapeText why
  | _, _ =>
  "a script with IF, CASE, a loop or RAISE, where Flowtract could not confirm that the statements it writes for the branches do what the script does. This is a limit of its own check and no error of the script. " ++
    (match t.stopsAt before texts with
    | some it => "The check stopped at the statement or condition " ++ GoogleSql.Tree.clipped false 200 it.whole ++ (it.place.map (" (" ++ · ++ ")")).getD ""
    | none => "Which statement stops the check is not known") ++
    ". Ways out: another name for a variable that is declared in several places; the statement outside the branch, with the condition in it (a WHERE, or IF in an expression); where the statement changes a temporary table that the script makes with CREATE TEMP TABLE IF NOT EXISTS, CREATE TEMP TABLE without IF NOT EXISTS"

theorem straight_chunks {β : Type} (ops : List (GoogleSql.Tree.Control.Op Part)) : ∀ {its : List (List GoogleSql.Tree.Script.Item)} {es : List (List β)},
    GoogleSql.Tree.straight ops its = true → GoogleSql.Tree.straight ops ((GoogleSql.Tree.chunks (its.map (·.length)) es).map List.flatten) = true := by
  induction ops with
  | nil =>
    intro its es h
    cases its with
    | nil => rfl
    | cons _ _ => cases h
  | cons op ops ih =>
    intro its es h
    cases its with
    | nil => cases op <;> first | cases h | (rename_i g _; cases g <;> cases h)
    | cons it its =>
      cases op with
      | run g _ =>
        cases g with
        | none => exact ih (its := its) h
        | some _ => cases h
      | skip _ =>
        obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
        cases List.isEmpty_iff.1 h0
        exact Bool.and_eq_true_iff.2 ⟨rfl, ih h⟩
      | _ => cases h

theorem Desk.plain_straight {t : Desk} : ∀ {texts : List String} {j : Nat} {s : Scope} {js : List (ReadJob Part)}, t.plain j texts = true → t.readJobs j s texts = some js →
    (js.all fun x => GoogleSql.Tree.straight x.1 x.2) = true
  | [], _, _, _, _, h => by cases h; rfl
  | text :: texts, j, s, js, hp, h => by
    unfold Desk.plain at hp
    unfold Desk.readJobs at h
    split at h
    · cases h
    · rename_i r hr
      rw [hr] at hp
      dsimp only at hp
      split at h
      · rename_i m b hm
        rw [hm] at hp
        dsimp only at hp
        split at h
        · cases h
        · rename_i ops gs hg
          rw [hg] at hp
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hp
          dsimp only at h
          split at h
          · cases h
          · obtain ⟨js', h3, rfl⟩ := Option.map_eq_some_iff.1 h
            rw [List.all_cons, straight_chunks _ h1, plain_straight h2 h3]; rfl
      · cases h

/-- Where the script can be read, the answer is that of the check. -/
theorem Desk.follows_of {t : Desk} {before : Scope} {texts : List String} {js : List (ReadJob Part)} (hj : t.readJobs 0 before texts = some js) :
    t.follows before texts = (t.apart before && followed before js && t.shaped before texts) := by
  unfold Desk.follows
  rw [hj, Option.any_some]
  by_cases h : t.plain 0 texts = true
  · rw [show followed before js = true from by rw [followed, Desk.plain_straight h hj, Bool.true_or], h]; rfl
  · rw [Bool.eq_false_iff.2 h, Bool.false_or]

end Flowtract.Translate

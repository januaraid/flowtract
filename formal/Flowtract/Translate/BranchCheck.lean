import Flowtract.GoogleSql.Tree.Script.Checked
import Flowtract.Translate.Delivered
import Flowtract.Translate.Scripts

/-!
# Flowtract.Translate.BranchCheck — the check of the statements written for the branches of a script

`Tree.jobs_permit` says that a list of statements permits what the script with its branches permits, where a check of the list succeeds. `followed` is this check for the statements a
translation was made from: `Desk.readJobs` reads the statements of a script once more, with the element of the list each belongs to. A run computes it (`Desk.unlike`): a script that does not
pass is translated as before, and its node gets the outside premise `branchesNote`.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope Original ReadStmt ReadJob Part Target stmtsOf)

/-! ## Reading once more -/

/-- 意味: ジョブの文 `its` を順に、変数と関数の呼び出しを残したまま読んだもの。文ごとの並びと、最後の文の後に見えるもの。答えが無いか、読めなければ「なし」。 -/
def Desk.entries (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → Option (List (List ReadStmt) × Scope)
  | _, s, [] => some ([], s)
  | k, s, it :: its =>
    match t.statement j k s it with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match t.reads s it m, (widened s it).original t.env s (t.view it m) with
        | .ok (_, s'), .ok (os, ds) => match (widened s it).behind s os with
          | .ok gs => (t.entries j (k + 1) s' its).map fun y => (gs.map (⟨(s.hiding it.hides).types, ds, ·⟩) :: y.1, y.2)
          | .error _ => none
        | _, _ => none
      | _ => none

/-- 意味: スクリプトを順に読み、ジョブごとに、分岐の無い並びと、その要素ごとの、読んだ文を返す。読めなければ「なし」。 -/
def Desk.readJobs (t : Desk) : Nat → Scope → List String → Option (List (ReadJob Part))
  | _, _, [] => some []
  | j, s, text :: texts =>
    match t.parse j text with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match GoogleSql.Tree.Script.grouped t.served (t.joined j) text m with
        | .error _ => none
        | .ok (ops, gs) =>
          let its := gs.map List.flatten
          match t.entries j 0 s its.flatten with
          | none => none
          | some (es, s') => (t.readJobs (j + 1) s'.nextJob texts).map fun js => (ops, (GoogleSql.Tree.chunks (its.map (·.length)) es).map List.flatten) :: js
      | _ => none

/-! ## The names of the variables -/

/-- 意味: 文字の並び `l` の中に、並び `x` が続けて現れること。 -/
def holdsChars (x : List Char) : List Char → Bool
  | [] => x.isPrefixOf []
  | c :: l => x.isPrefixOf (c :: l) || holdsChars x l

/-- 意味: 条件の変数の名前に入っている文字の並び。 -/
def flagMark : List Char := ":flowtract_if_".toList

/-- 意味: テーブルの名前 `n` が、条件の変数の名前の形であること。どのジョブの変数でもよい。 -/
def isFlag (n : String) : Bool := n.toList.head? == some '@' && holdsChars flagMark n.toList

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

/-- 意味: スクリプトの前に在って、行が列の型に合うことを、仮定として使うテーブル。スクリプトが行を変えるもののうち、`before` に見えるものである。 -/
def startTables (before : Scope) (js : List (ReadJob Part)) : List Target := (changedTables js).filter fun t => (before.table? t.name).isSome

/-- 意味: 並びのために加えた変数の名前であること。条件の変数か、条件の下で宣言する変数である。 -/
def addedIn (js : List (ReadJob Part)) (n : String) : Bool := isFlag n || (blanked js).contains n

/-- 意味: 読んだスクリプト `js` に分岐が無いか、分岐のために書いた文の並びが、検査を通ること。 -/
def followed (before : Scope) (js : List (ReadJob Part)) : Bool :=
  (js.all fun x => GoogleSql.Tree.straight x.1 x.2) ||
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

/-- **What a run says of a script whose branches it could not compare**, once for a node.

意味: ジョブ `texts` の分岐のために書いた文の並びが、検査（`followed`）を通らないなら、そのことについての前提 `branchesNote`。分岐が無いか、検査を通れば、空。 -/
def Desk.unlike (t : Desk) (before : Scope) (texts : List String) : List String :=
  if t.plain 0 texts || (t.readJobs 0 before texts).any (followed before) then [] else [branchesNote]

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

/-- Where the script can be read, the line is there exactly if the check fails. -/
theorem Desk.unlike_of {t : Desk} {before : Scope} {texts : List String} {js : List (ReadJob Part)} (hj : t.readJobs 0 before texts = some js) :
    t.unlike before texts = if followed before js then [] else [branchesNote] := by
  unfold Desk.unlike
  rw [hj, Option.any_some]
  by_cases h : t.plain 0 texts = true
  · rw [show followed before js = true from by rw [followed, Desk.plain_straight h hj, Bool.true_or], h]; rfl
  · rw [Bool.eq_false_iff.2 h, Bool.false_or]

/-- **Silence means that the check succeeded.** -/
theorem Desk.unlike_none {t : Desk} {before : Scope} {texts : List String} {js : List (ReadJob Part)} (hj : t.readJobs 0 before texts = some js) :
    followed before js = true ∨ branchesNote ∈ t.unlike before texts := by
  rw [Desk.unlike_of hj]
  cases followed before js with
  | true => exact .inl rfl
  | false => exact .inr (List.mem_singleton.2 rfl)

end Flowtract.Translate

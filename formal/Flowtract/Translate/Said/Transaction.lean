import Flowtract.GoogleSql.Tree.Script.Said.Transaction
import Flowtract.Translate.Rollback

/-!
# Flowtract.Translate.Said.Transaction — a transaction of a script that was read has the form of `Reference.Restored`

`made_restored` has every field from what the conversion checks, but one, which it asks for as `fresh`: that a statement between BEGIN and ROLLBACK writes no variable from before BEGIN. The conversion refuses these statements where it cuts the
script (`kept_variables`: SET, SET @@time_zone and CALL with OUT or INOUT; `Cut.outsideOnly?`: EXECUTE IMMEDIATE, so INTO too). That the statements read of a cut write no other variable is not stated here.

`heldName` is wider than `isScriptVar`, which does not hold of the names of the copies. To use it, the contents before the script must have no table of such a name, as `KeepsWritten` has it for `isScriptVar`.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Saved Original Meaning ReadStmt ofVariable)
open Flowtract.GoogleSql.Tree.Reference (Restored Scope read_changes)
open Flowtract.GoogleSql.Tree.Control (Flow)

/-- 意味: Flowtract が名前を付けたテーブルの名前であること。スクリプトの変数のものか、`ROLLBACK` のために行を控えるもの（`Saved.nameAt`）である。 -/
def heldName (n : String) : Bool := isScriptVar n || "flowtract_saved_".toList.isPrefixOf n.toList

theorem heldName_saved (k : Nat) : heldName (Saved.nameAt k) = true := by
  have : "flowtract_saved_".toList.isPrefixOf (Saved.nameAt k).toList = true := by
    rw [Saved.nameAt, String.toList_append, List.isPrefixOf_iff_prefix]
    exact List.prefix_append ..
  rw [heldName, this, Bool.or_true]

/-- 題名: 控える文と、戻す文と、元に戻すテーブルのほかは変えない文から成るトランザクションを読んだものは、`ROLLBACK` の形（`Restored`）である

変数:
* `ts` — 元に戻すテーブルの名前
* `ss` — その列と、行を控えるテーブル
* `vars` — BEGIN の前に見える変数
* `xs`、`r`、`ys` — 行を控える文と、中の文と、行を戻す文を読んだもの
* `M` — 読まない部分に置く、関数の意味
* `p` — 書かれた中の文
* `gs` — 中の文のために読んだ文 -/
theorem made_restored {α : Type} {ts : List String} {ss : List Saved} {vars : Scope} {xs ys : List (GoogleSql.Tree.Reading α)} {M : Meaning} {u : Bool} {p : Flow α} {gs : List (List (Meaning × ReadStmt))} {r : Flow (GoogleSql.Tree.Reading α)}
    (made : Saved.Made ts ss) (saves : xs.map (·.stmt) = ss.map fun s => Original.other s.save) (backs : ys.map (·.stmt) = ss.map fun s => Original.other s.back)
    (hv : ∀ x ∈ vars, ofVariable x.1 = true) (ht : ∀ t ∈ ts, heldName t = false ∧ ofVariable t = false)
    (hr : p.Reads M u gs r) (mid : ∀ es ∈ gs, ∀ e ∈ es, e.2.stmt.undoable ss = true)
    (fresh : ∀ es ∈ gs, ∀ e ∈ es, ∀ n ∈ e.2.stmt.touches, ofVariable n = true → heldName n = true ∧ n ∉ vars.map (·.1)) :
    Restored heldName vars ss xs r ys := by
  have each : ∀ {f : Saved → Original} {xs : List (GoogleSql.Tree.Reading α)} {ss : List Saved}, xs.map (·.stmt) = ss.map f → GoogleSql.Core.Each (fun x s => x.stmt = f s) xs ss := by
    intro f xs
    induction xs with
    | nil => intro ss h; cases ss with | nil => trivial | cons => cases h
    | cons x xs ih => intro ss h; cases ss with | nil => cases h | cons s ss => exact ⟨(List.cons.inj h).1, ih (List.cons.inj h).2⟩
  have hn : ∀ n, ofVariable n = false → n ∉ vars.map (·.1) := fun n h hc => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    rw [hv x hx] at h; cases h
  refine ⟨made.fine, each saves, each backs, fun s hs => ?_, read_changes hr fun es he e hm n hn' => ?_⟩
  · have h1 : s.kept ∈ ss.map (·.kept) := List.mem_map_of_mem hs
    have h2 : s.target.name ∈ ts := made.targets ▸ List.mem_map_of_mem hs
    rw [made.names] at h1
    obtain ⟨k, -, hk⟩ := List.mem_map.1 h1
    exact ⟨hk ▸ heldName_saved k, hn _ (made.fine.others s hs), (ht _ h2).1, hn _ (ht _ h2).2⟩
  · have h1 := List.all_eq_true.1 (mid es he e hm) n hn'
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
    refine h1.imp id fun h1 => ⟨(fresh es he e hm n hn' h1).1, (fresh es he e hm n hn' h1).2, fun hk => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk
    rw [made.fine.others s hs] at h1; cases h1

/-- 意味: 変数の値か既定のタイムゾーンを変える文であること。 -/
def assigns (c : GoogleSql.Tree.Cut) : Bool := match c.duty with
  | .plain (.set ..) | .plain (.fields ..) | .plain (.zone _) => true
  | .plain (.back p) => !p.params.all (·.mode = .given)
  | _ => false

/-- 題名: `ROLLBACK` で終わるトランザクションの中には、変数の値か既定のタイムゾーンを変える文が無い

変数:
* `sql` — スクリプトの文字列
* `cs` — 始まりの後の文
* `e` — トランザクションの終わり
* `rest` — その後の文
* `ts` — 元に戻すテーブル -/
theorem kept_variables {sql : String} {e : GoogleSql.Tree.Cut} {rest : List GoogleSql.Tree.Cut} (he : (GoogleSql.Tree.Cut.begins? e).isSome = true) :
    ∀ {cs : List GoogleSql.Tree.Cut} {ts : List String}, (∀ c ∈ cs, GoogleSql.Tree.Cut.begins? c = none) →
      GoogleSql.Tree.undoneTables sql (cs ++ e :: rest) = .ok (some ts) → ∀ c ∈ cs, assigns c = false
  | [], _, _, _ => nofun
  | c :: cs, ts, hc, h => by
    have h0 := hc c List.mem_cons_self
    rw [List.cons_append, GoogleSql.Tree.undoneTables] at h
    split at h
    · rename_i h1; simp [GoogleSql.Tree.Cut.begins?, h1] at h0
    · obtain ⟨x, h2, h⟩ := GoogleSql.Tree.bind_ok.1 h
      cases x with
      | none => cases h
      | some x =>
        obtain ⟨y, h3, -⟩ := GoogleSql.Tree.map_ok.1 h
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · unfold GoogleSql.Tree.Cut.written at h3
          unfold assigns
          split <;> rename_i h4 <;> simp only [h4] at h3
          · cases h3
          · cases h3
          · cases h3
          · split at h3
            · rename_i h5; rw [h5]; rfl
            · cases h3
          · rfl
        · exact kept_variables he (fun c h => hc c (List.mem_cons_of_mem _ h)) h2 d hd

end Flowtract.Translate

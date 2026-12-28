import Flowtract.GoogleSql.Tree.Script.ReferenceAltered
import Flowtract.GoogleSql.Tree.Script.Inline
import Flowtract.GoogleSql.Tree.Script.Said.Checks

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Altered — ALTER TABLE on columns, and CREATE TABLE FUNCTION

* `altered_matched` — ALTER TABLE that adds, drops, renames or retypes columns, read as the statement that makes the table again (`ScopeTable.replaced`), with the reader's checks around it.
* `alteredAs` — computes those statements, where the actions and the types of the columns are covered.
* `table_function_matched` — CREATE TABLE FUNCTION, for which nothing is read.

**What is asked beyond the reading**: that nothing outside refuses the statement (`World.Alterable`, `World.Defines`; both follow from a sentence that was delivered), that the checks have an outcome, and, where the statement leaves the columns as
they are so that nothing is read for it, that reading the table does not fail.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Γ : Scene} {Can : List Nat × Reading α → Nat → Meaning → Prop}

/-! ## Columns -/

/-- 題名: 前と後に確かめを加えて読んだものは、確かめに結果があるなら、書かれた文のすることをする

変数:
* `S` — 前からあるものの内容
* `E` — テーブルが前からあるか
* `I` — 起こる意味と状態
* `A` — 書かれた文のすること
* `ks` — 前の確かめ
* `cs'` — 確かめのほかに読んだ文
* `ls` — 後の確かめ -/
theorem CoversBy.checked {E : String → Option Bool} {I : Meaning → Meaning → State → Prop} {A : Meaning → Meaning → State → Except Err State → Prop} {ks cs' ls : List Command} (h : CoversBy S E I A cs')
    (hk : ∀ M N st, I M N st → ∀ c ∈ ks, Weighs M (st.tables (S N)) c) (hl : ∀ M N st t, I M N st → Did E S M N st cs' (.ok t) → ∀ c ∈ ls, Weighs M (t.tables (S N)) c) : CoversBy S E I A (ks ++ (cs' ++ ls)) := fun M N st hi => by
  obtain ⟨h1, h2⟩ := h M N st hi
  rcases weighs_checks (E := E) (hk M N st hi) with h3 | ⟨e, h3⟩
  · have on : ∀ {x}, Did E S M N st (cs' ++ ls) x → Did E S M N st (ks ++ (cs' ++ ls)) x := fun h => did_append.2 (.inl ⟨st, h3, h⟩)
    refine ⟨fun t ht => ?_, fun e he => (h2 e he).imp fun e' h4 => on (did_append.2 (.inr ⟨e', rfl, h4⟩))⟩
    rcases h1 t ht with ⟨t', h4, h5⟩ | ⟨e, h4⟩
    · rcases weighs_checks (E := E) (hl M N st t' hi h4) with h6 | ⟨e, h6⟩
      · exact .inl ⟨t', on (did_append.2 (.inl ⟨t', h4, h6⟩)), h5⟩
      · exact .inr ⟨e, on (did_append.2 (.inl ⟨t', h4, h6⟩))⟩
    · exact .inr ⟨e, on (did_append.2 (.inr ⟨e, rfl, h4⟩))⟩
  · exact ⟨fun _ _ => .inr ⟨e, did_append.2 (.inr ⟨e, rfl, h3⟩)⟩, fun _ _ => ⟨e, did_append.2 (.inr ⟨e, rfl, h3⟩)⟩⟩

/-- 意味: テーブル `t` の列を `actions` のとおりに変える文を読んだもの。列が変わらなければ空。どの列の型にも値の意味があり、受け入れる操作の組み合わせである場合に限る。ほかは「なし」。計算できる。 -/
def alteredAs (t : ScopeTable) (temp : Bool) (actions : List RawAction) : Option (List Command) :=
  match actions.foldlM (alterStep t.even) (t.altered, []) with
  | .ok y => if t.meant && combined actions && actions.all (·.reshapes) && !y.1.isEmpty && y.1.all (·.type.sql?.isSome) then some (t.replaced temp y.1) else none
  | .error _ => none

theorem alteredAs_ok {t : ScopeTable} {temp : Bool} {actions : List RawAction} {cs : List Command} (h : alteredAs t temp actions = some cs) (E : String → Option Bool) :
    CoversBy S E (fun _ N st => cs = [] → ∀ e, ¬ st.tables (S N) t.name (.error e)) (fun M N st => Altered M (S N) t.name t.before (writtenActions t.even actions) st) cs ∧ ∀ c ∈ cs, c.writes ++ c.dropped = [t.name] := by
  unfold alteredAs at h
  split at h
  · rename_i y h7
    split at h
    · rename_i hx
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hx
      refine ⟨fun M N st hi => altered_read temp h1 h2 h3 h7 h4 h5 M N st fun h => hi (by rw [ScopeTable.replaced, h]; rfl), fun c hc => ?_⟩
      unfold ScopeTable.replaced at hc
      split at hc
      · cases hc
      · cases List.mem_singleton.1 hc; rfl
    · cases h
  · cases h

/-- **ALTER TABLE on columns.** A statement that leaves the columns as they are is read as nothing.

題名: 列を加え、消し、名前を変え、型を変える ALTER TABLE は、テーブルを新しい列で作り直す文として読んだものに対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd`、`wr` — 読む名前と、書く名前
* `Γ` — 文の前に見えるもの
* `Can` — 場所ごとの、選べる意味
* `as` — 読んだ文の場所
* `t` — 文の前のテーブル
* `actions` — 読んだ操作。例: `ADD COLUMN c INT64`
* `cs` — 確かめのほかに読んだ文
* `temp` — スクリプトの間だけのテーブルであること
* `I` — 起こる意味と状態
* `ks`、`ls` — 前と後の確かめ -/
theorem altered_matched {as : List (List Nat × Reading α)} {t : ScopeTable} {actions : List RawAction} {cs : List Command} {temp : Bool} {I : Meaning → Meaning → State → Prop} {ks ls : List Command}
    (hx : alteredAs t temp actions = some cs) (hn : rd t.name) (hw : wr t.name) (hs : Γ.saved = none) (hq : ∀ m, ¬ W.refuses m (.altered t.name (writtenActions t.even actions)))
    (hv : ∀ c ∈ cs, c.Leaves Γ.holds.written) (hc : ∀ j k, (Γ.saved = none → j = k) → ∀ a ∈ as, Can a j (W.meaning j k Γ.zone))
    (hi : ∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → (∀ a ∈ as, Can a k M) → I (m.meaning M) M m.tables) (he : ∀ M N st, I M N st → cs = [] → ∀ e, ¬ st.tables (S N) t.name (.error e))
    (hk : ∀ M N st, I M N st → ∀ c ∈ ks, Weighs M (st.tables (S N)) c) (hl : ∀ M N st u, I M N st → Did W.there S M N st (cs) (.ok u) → ∀ c ∈ ls, Weighs M (u.tables (S N)) c)
    (hks : ∀ c ∈ ks ++ ls, c.writes ++ c.dropped = []) (hr : Reads (places α) Γ P as (ks ++ (cs ++ ls))) :
    Matched W S P rd wr Can (places α) Γ (.alter t.name t.before (writtenActions t.even actions)) (as.foldr .stmt .done) Γ := by
  obtain ⟨key, only⟩ := alteredAs_ok (S := S) hx W.there
  have key : CoversBy S W.there I (fun M N st => Altered M (S N) t.name t.before (writtenActions t.even actions) st) cs := fun M N st hi => key M N st (he M N st hi)
  refine .alter hn hw (fun c hc' => ?_) hs hq (timely_all (W := W.frozen S) hc) (key.checked hk hl) hi hr
  have no : c ∈ ks ++ ls → (∀ n ∈ c.writes ++ c.dropped, wr n) ∧ c.Leaves Γ.holds.written := fun h => ⟨fun n hn => (by rw [hks c h] at hn; cases hn), leaves_nothing (hks c h)⟩
  rcases List.mem_append.1 hc' with h8 | h8
  · exact no (List.mem_append_left _ h8)
  rcases List.mem_append.1 h8 with h8 | h8
  · exact ⟨fun n hn => (by rw [only c h8] at hn; cases List.mem_singleton.1 hn; exact hw), hv c h8⟩
  · exact no (List.mem_append_right _ h8)

/-! ## Table functions -/

/-- **The premise on table functions that a script makes.** `ts` are the sentences that were delivered.

意味: 前提の文の並び `ts` が作れると言う表関数を作る文は、どの状態でも断られないこと。 -/
def World.Defines (W : World) (ts : List String) : Prop := ∀ name, tableFunctionNote name ∈ ts → ∀ m, ¬ W.refuses m (.passed "CREATE TABLE FUNCTION" name)

/-- A call of the function needs an external contract, so that what it was defined as is not used.

題名: 渡した前提の一覧が、成功することを挙げる CREATE TABLE FUNCTION には、読んだ側に何も無くてよい

変数:
* `W` — スクリプトの周り
* `Γ` — 文の前に見えるもの
* `ts` — 渡した前提の文の並び
* `name` — 表関数の名前 -/
theorem table_function_matched {ts : List String} {name : String} (hs : Γ.saved = none) (hc : W.Defines ts) (ht : tableFunctionNote name ∈ ts) :
    Matched W S P rd wr Can (places α) Γ (.passed "CREATE TABLE FUNCTION" name) .done Γ := .passed hs (hc name ht)

end Flowtract.GoogleSql.Tree.Reference

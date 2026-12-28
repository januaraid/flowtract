import Flowtract.GoogleSql.Tree.Script.ReferenceTables
import Flowtract.GoogleSql.Tree.Script.Equiv
import Flowtract.GoogleSql.Tree.Script.Shown

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceViews — a view is evaluated when it is read

`World.Still` was a premise: whatever the script writes, the content of the names it reads stays the content before the script. Here the world is one that evaluates every view when it is read, on what the script has written by
then (`live`), as the documentation says of logical views. `still_of_apart`: if no view of the nodes before the script shows a table the script writes (`viewsApart`, which the translation computes), then `World.Still` holds in
this world, for all names.

What is an input of its own stays outside: the past version of a table (`FOR SYSTEM_TIME AS OF`), a wildcard table and a view that the project does not declare as a node are names of the external input, with a content that no
statement of the script changes.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 内容 `T` の上に、スクリプトが書いたもの `st` を重ねたもの。テーブルは、その名前でも、更新した後の内容の名前でも、書いた内容を指す（`shows`）。消したテーブルを読むと、エラーになる。 -/
def State.over (st : State) (T : Tables) : Tables := fun k r => match st.find? fun x => shows k x.1 with
  | some (_, some rows) => r = .ok (rows.map store)
  | some (_, none) => r = .error .argument
  | none => T k r

/-- **What stood before the script, with every view evaluated now.**

意味: スクリプトがテーブルを `st` のように書いた時点で、前のノードの内容 `its` の名前を読んだときに許される結果。`seen` と同じだが、ビューの問い合わせは、その時点で書いてあるものを読む。ビューのビューも同じ。 -/
def live (st : State) (T : Tables) (M : Meaning) : List (String × Item) → Tables
  | [], n, r => T n r
  | (m, i) :: its, n, r => if n = m then
      match i with
      | .table rows => r = .ok (rows.map store)
      | .view s => ∃ res, Stmt.Ev M (st.over (live st T M its)) s res ∧ r = res.map (·.map store)
    else live st T M its n r

/-- 意味: 世界 `W` で、前からあるものを読むと、ビューはその時点で書いてあるものから計算されること。 -/
def Reference.World.Views (W : Reference.World) (T : Tables) (its : List (String × Item)) (start : Names) : Prop :=
  ∀ st M n, st.lookup n = none → ∀ r, W.before st M n r ↔ live st T M its (start.now n) r

/-- 意味: 内容 `its` のどのビューも、テーブル `ws` のどれも指さないこと。 -/
def ViewsOut (its : List (String × Item)) (ws : List String) : Prop := ∀ n s, (n, Item.view s) ∈ its → s.scan.only (unshown ws) = true ∧ unshown ws Core.workName = true

theorem over_same {st : State} {ws : List String} (hs : Reference.Wrote (· ∈ ws) st) (T : Tables) {k : String} (hk : unshown ws k = true) (r) : st.over T k r ↔ T k r := by
  have : st.find? (fun x => shows k x.1) = none := List.find?_eq_none.2 fun x hx e => by
    have hw : x.1 ∈ ws := hs _ fun hn => by
      rw [List.lookup_eq_none_iff] at hn
      exact absurd (hn x hx) (by simp)
    simp only [unshown, Bool.not_eq_true', List.any_eq_false] at hk
    exact hk _ hw e
  simp only [State.over, this]

/-- 題名: 前のノードのどのビューも、スクリプトの書くテーブルを指さなければ、ビューを読むたびに計算しても、内容は、スクリプトの前のままである

変数:
* `ws` — スクリプトが書くテーブルの名前
* `st` — スクリプトがそれまでに書いたもの
* `T` — 外部の入力の内容
* `M` — 読む文の、関数の意味
* `its` — 前のノードの内容 -/
theorem live_same {ws : List String} {st : State} (hs : Reference.Wrote (· ∈ ws) st) {T : Tables} {M : Meaning} : ∀ {its : List (String × Item)}, ViewsOut its ws → ∀ n r, live st T M its n r ↔ seen T M its n r
  | [], _, _, _ => .rfl
  | (m, i) :: its, h, n, r => by
    have ih := live_same hs (T := T) (M := M) (its := its) fun n s hx => h n s (List.mem_cons_of_mem _ hx)
    simp only [live, seen]
    split
    · cases i with
      | table rows => exact .rfl
      | view s =>
        obtain ⟨h1, h2⟩ := h m s List.mem_cons_self
        have hT : SameTables (unshown ws) id (st.over (live st T M its)) (seen T M its) := ⟨fun k hk r => (over_same hs _ hk r).trans (ih k r), h2, rfl⟩
        exact exists_congr fun res => and_congr_left fun _ => by simpa only [Stmt.rename, Scan.rename_id] using Stmt.ev_rename (τ := id) hT (fun _ _ => rfl) h1
    · exact ih n r

/-- **`World.Still` from the check.**

題名: 前のノードのどのビューも、スクリプトの書くテーブルを指さなければ、ビューを読むたびに計算する世界で、スクリプトの読むどの名前の内容も、スクリプトが何を書いても、始まる前のままである

変数:
* `W` — スクリプトの周り
* `T` — 外部の入力の内容
* `its` — 前のノードの内容
* `start` — スクリプトの前に分かっていること
* `ws` — スクリプトが書くテーブルの名前 -/
theorem still_of_apart {W : Reference.World} {T : Tables} {its : List (String × Item)} {start : Names} {ws : List String} (hW : W.Views T its start) (h : ViewsOut its ws) :
    W.Still (fun _ => True) (· ∈ ws) (before T its start) := fun st hs M n _ hn r => (hW st M n hn r).trans (live_same hs h _ r)

/-- The views that a run leaves are those of its nodes. -/
theorem Nodes.Ev.views {T : Tables} {M : String → Meaning} {its ns res} (h : Nodes.Ev T M its ns res) : ∀ {its'}, res = .ok its' → ∀ n s, (n, Item.view s) ∈ its' → (n, Item.view s) ∈ its ∨ ∃ y ∈ ns, y.isView = true ∧ y.stmt = s := by
  induction h with
  | nil => intro _ e n s hx; cases e; exact .inl hx
  | view _ ih =>
    intro _ e n s hx
    rcases ih e n s hx with h | ⟨y, hy, h⟩
    · rcases List.mem_cons.1 h with h | h
      · cases h; exact .inr ⟨_, List.mem_cons_self, rfl, rfl⟩
      · exact .inl h
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
  | table _ _ ih =>
    intro _ e n s hx
    rcases ih e n s hx with h | ⟨y, hy, h⟩
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · exact .inl h
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, h⟩
  | fail => intro _ e; cases e

end Flowtract.GoogleSql.Tree

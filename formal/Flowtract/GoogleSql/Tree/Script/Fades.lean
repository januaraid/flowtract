import Flowtract.GoogleSql.Tree.Script.Lossy
import Flowtract.GoogleSql.Tree.Script.Equiv

/-!
# Flowtract.GoogleSql.Tree.Script.Fades — a script whose tables lose rows by age, as a whole

`Stmt.losses_ev`, `Dml.losses_ev` and `Target.lose_some` speak about one statement and one DELETE. Here is the whole script.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each World)

/-! ## One statement -/

/-- No case for the rest: a new kind of statement has to say here what it reads by itself.

意味: 文が、問い合わせの走査としてではなく、それ自身で読むテーブルと変数の名前。行を変える文の対象と、条件の変数と、行わないときに残すもの。 -/
def Command.itself : Command → List String
  | .dml t _ => [t.name]
  | .gated f c => f :: (c.itself ++ (c.kept.getD []).map (·.name))
  | .create .. | .empty .. | .drop .. | .set .. | .assert _ | .query .. => []

section
variable {D : Decls} {w : World} {node : String} {p : String → Bool} {T T' : Tables} {es : List Fading} {base : String → String}

theorem losses_nil : losses [] = Swap.names id := rfl

theorem Stmt.lossy_ev (hD : Aging.Free D) (hT : Found p base es w.env.now T T') {s : Stmt} (hs : s.scan.only p = true) {res}
    (h : Stmt.Ev (meaning D w node) T' s res) : Stmt.Ev (meaning D w node) T ((s.rename base).lossy es) res := by
  have h1 := Stmt.losses_ev hD hT hs h
  unfold Stmt.lossy
  split
  · rename_i he
    cases List.isEmpty_iff.1 he
    rw [losses_nil] at h1
    simpa only [Stmt.rename, Scan.rename_id] using h1
  · exact h1

theorem Dml.rename_id (d : Dml) : d.rename (id : String → String) = d := by
  cases d with
  | insert src =>
    simp only [Dml.rename, Scan.rename_id, Expr.renames_id]
    exact congrArg _ (List.map_id' _)
  | update c sets =>
    have : (fun e : Option Expr => e.map (Expr.rename (id : String → String))) = id := by
      funext e; cases e <;> simp [Expr.rename_id]
    simp only [Dml.rename, Expr.rename_id, this, List.map_id]
  | delete c => simp only [Dml.rename, Expr.rename_id]
  | truncate => rfl
  | merge s on cs =>
    have : (fun c : Clause => c.rename (id : String → String)) = id := by
      funext c
      obtain ⟨a, b, e⟩ := c
      cases e <;> simp [Clause.rename, Expr.rename_id, Expr.renames_id]
    simp only [Dml.rename, Scan.rename_id, Expr.rename_id, this, List.map_id]

theorem Dml.lossy_ev (hD : Aging.Free D) (hT : Found p base es w.env.now T T') {t : Target} (ht : ∀ r, T' t.name r → T (base t.name) r) {d : Dml}
    (hs : d.only p = true) {res} (h : Dml.Ev (meaning D w node) (.mk T' []) t d res) :
    Dml.Ev (meaning D w node) (.mk T []) (t.rename base) ((d.rename base).lossy es) res := by
  have h1 := Dml.losses_ev hD hT ht hs h
  unfold Dml.lossy
  split
  · rename_i he
    cases List.isEmpty_iff.1 he
    rwa [losses_nil, Dml.rename_id] at h1
  · exact h1

theorem Command.lossy_kept {c : Command} : (c.lossy es).kept = c.kept := by
  cases c with
  | set ns q => simp only [Command.lossy, Command.kept, Stmt.lossy]; split <;> rfl
  | _ => rfl

theorem Command.lossy_writes (c : Command) : (c.lossy es).writes = c.writes := by
  induction c with
  | gated f c ih => exact ih
  | _ => rfl

theorem Command.lossy_creates (c : Command) : (c.lossy es).creates = c.creates := by cases c <;> rfl

theorem Command.lossy_runs {E : String → Option Bool} {st : State} (c : Command) : (c.lossy es).runs E st ↔ c.runs E st := by cases c <;> rfl

theorem Stmt.lossy_types (s : Stmt) : (s.lossy es).types = s.types := by unfold Stmt.lossy; split <;> rfl

theorem Target.all_ev {M : Meaning} {t : Target} (h : ∀ r, T' t.name r → T (base t.name) r) {res} (h1 : Stmt.Ev M T' t.all res) : Stmt.Ev M T (t.rename base).all res := by
  have key : ∀ {r}, Scan.Ev M (.mk T' []) .empty t.scan r → Scan.Ev M (.mk T []) .empty (t.rename base).scan r := by
    intro r h
    cases h with
    | table h1 h2 h3 => exact .table (h _ h1) h2 h3
    | tableErr h1 => exact .tableErr (h _ h1)
    | input h1 _ => cases h1
  cases h1 with
  | rows h1 h2 h3 => exact .rows (key h1) h2 h3
  | err h1 => exact .err (key h1)

theorem Unmoved.lossy {M : Meaning} : ∀ {ts : List Target} {res}, (∀ t ∈ ts, ∀ r, T' t.name r → T (base t.name) r) → Unmoved M T' ts res →
    Unmoved M T (ts.map (·.rename base)) res := by
  intro ts res ht h
  have put : ∀ {t : Target} {r}, (∀ r, T' t.name r → T (base t.name) r) → Put t.types (Stmt.Ev M T' t.all) r → Put (t.rename base).types (Stmt.Ev M T (t.rename base).all) r :=
    fun h ⟨res, h1, h2⟩ => ⟨res, Target.all_ev h h1, h2⟩
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (put (ht _ (.head _)) h1) (ih fun t h => ht t (.tail _ h))
  | err h1 => exact .err (put (ht _ (.head _)) h1)
  | later h1 _ ih => exact .later (put (ht _ (.head _)) h1) (ih fun t h => ht t (.tail _ h))

/-- **A statement whose scans find tables that lost rows is one the model allows**, whatever kind of statement it is.

題名: 走査のそれぞれが、期限で消えうる行のいくつかを失ったテーブルを読んだ文の結果は、行が欠けていてもよいと書き加えた文に許される

`Stmt.losses_ev` と `Dml.losses_ev` を、テーブルを作る文、変数を設定する文、確かめる文、条件の付いた文を含む、スクリプトのどの文にも広げたもの。文がそれ自身で読むもの（行を変える文の対象と、条件の変数と、行わないときに残すもの）は、
もとの名前のテーブルにそのまま在るとする。

変数:
* `D` — 解析木の宣言
* `w` — 実行の間に決まる値
* `node` — ノードの名前。例: `p.mart.sales`
* `p` — 場所の名前
* `base` — 場所の名前から、テーブルの名前へ
* `es` — 行が期限で消えるテーブル
* `T` — テーブルの内容
* `T'` — 場所のそれぞれが見つける内容
* `c` — 場所のそれぞれに名前を付けた文
* `res` — 結果 -/
theorem Command.lossy_ev (hD : Aging.Free D) (hT : Found p base es w.env.now T T') {c : Command} (hs : c.only p = true)
    (hi : ∀ m ∈ c.itself, ∀ r, T' m r → T (base m) r) {res} (h : Command.Ev (meaning D w node) T' c res) :
    Command.Ev (meaning D w node) T ((c.rename base).lossy es) res := by
  have put : ∀ {q : Stmt} {r}, q.scan.only p = true → Put q.types (Stmt.Ev (meaning D w node) T' q) r →
      Put ((q.rename base).lossy es).types (Stmt.Ev (meaning D w node) T ((q.rename base).lossy es)) r := fun hq ⟨res, h1, h2⟩ =>
    ⟨res, Stmt.lossy_ev hD hT hq h1, by rw [Stmt.lossy_types]; exact h2⟩
  induction c generalizing res with
  | dml t d =>
    simp only [Command.only, Bool.and_eq_true] at hs
    have ht := hi t.name (.head _)
    have dp : ∀ {r}, Dml.Put (meaning D w node) (.mk T' []) t d r → Dml.Put (meaning D w node) (.mk T []) (t.rename base) ((d.rename base).lossy es) r := fun ⟨res, h1, h2⟩ =>
      ⟨res, Dml.lossy_ev hD hT ht hs.2 h1, h2⟩
    cases h with
    | dml h => exact .dml (dp h)
    | dmlErr h => exact .dmlErr (dp h)
  | create n m p q => cases h with | create h => exact .create (put hs h) | createErr h => exact .createErr (put hs h)
  | empty => cases h; exact .empty
  | drop => cases h
  | set ns q => cases h with | set h => exact .set (put hs h) | setErr h => exact .setErr (put hs h)
  | assert q =>
    cases h with
    | assert h => exact .assert (Stmt.lossy_ev hD hT hs h)
    | assertFails h h1 => exact .assertFails (Stmt.lossy_ev hD hT hs h) h1
    | assertErr h => exact .assertErr (Stmt.lossy_ev hD hT hs h)
  | query b q => cases h with | query h => exact .query (put hs h) | queryErr h => exact .queryErr (put hs h)
  | gated f c ih =>
    simp only [Command.only, Bool.and_eq_true] at hs
    have hf := hi f (.head _)
    cases h with
    | taken h1 h2 h3 => exact .taken (hf _ h1) h2 (ih hs.1.2 (fun m hm => hi m (.tail _ (List.mem_append_left _ hm))) h3)
    | shut h1 h2 h3 h4 =>
      refine .shut (hf _ h1) h2 (by rw [Command.lossy_kept, Command.rename_kept, h3]; rfl) (h4.lossy fun t ht => hi _ (.tail _ (List.mem_append_right _ ?_)))
      rw [h3]; exact List.mem_map_of_mem ht
    | flagErr h1 => exact .flagErr (hf _ h1)
end

end Flowtract.GoogleSql.Tree

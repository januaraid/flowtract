import Flowtract.GoogleSql.Tree.Script.Copies

/-!
# Flowtract.GoogleSql.Tree.Script.Borrowed — the source of a copy that the script does not see is asked about

What a table takes over from a source that is not in sight is read as nothing, and the name of the source is left in `Scope.assumed`, where the check over all nodes and the
premises about the outside find it (`Translate.takenFault?`, `Translate.takenPremises`). Here: every CREATE TABLE … LIKE, COPY or CLONE leaves it there.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 引き継いだものを後で調べる元のテーブルの、名前の一覧。 -/
def Scope.borrows (s : Scope) : List String := s.assumed.map (·.1)

/-- 意味: 名前 `n` のテーブルが、見えるものの中に無ければ、その名前だけの一覧。在れば、空の一覧。 -/
def Scope.unseen (s : Scope) (n : String) : List String := if (s.table? n).isNone then [n] else []

theorem inherited_borrows {s : Scope} {what name source : String} {cols : List (String × Ty)} {os : List RawOption} :
    LeavesAll Scope.borrows (s.unseen source) (s.inherited what name source cols os) := by
  intro r h
  unfold Scope.inherited at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i t ht
      simp [Scope.unseen, ht]
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          intro x hx
          unfold Scope.unseen at hx
          split at hx
          · cases List.mem_singleton.1 hx
            simp [Scope.borrows]
          · cases hx

theorem began_unseen (s : Scope) (n : String) (os : List RawOption) (x : String) : (s.began n os).unseen x = s.unseen x := by
  unfold Scope.began Scope.fades; dsimp only; split <;> split <;> rfl

theorem made_borrows {l : List String} {s : Scope} {c : Prop} [Decidable c] {asks temp : Bool} {n : String} {w : Option SplitForm} {t : ScopeTable} {filter timed : Bool} {laid : SplitForm}
    (h : l ⊆ s.borrows) : l ⊆ (if c then s else ((s.needing filter timed laid).replacing asks temp n w).withTable t).borrows := by
  split
  · exact h
  · intro x hx
    show x ∈ List.map (·.1) (s.assumed ++ _)
    rw [List.map_append]
    exact List.mem_append_left _ (h hx)

theorem createOf_borrows {s : Scope} {c : RawTable} {n : String} (hn : c.source? = some n) : LeavesAll Scope.borrows (s.unseen n) (s.createOf c) := by
  obtain ⟨⟨head, options, written, x3, x1, like, x2⟩, ⟨clone, copy⟩, part, clus, query⟩ := c
  unfold Scope.createOf
  unfold RawTable.source? at hn
  dsimp only at hn ⊢
  generalize RawTable.splitAfter _ = split
  refine retains_bind fun src hs => ?_
  have hl := likeName_written hs
  rw [← began_unseen s (pathName head.2.1) options n]
  generalize s.began (pathName head.2.1) options = s1 at *
  cases hc : clone.or copy with
  | some source =>
    rw [hc] at hn
    cases source <;> dsimp only at hn ⊢
    all_goals repeat' first
      | with_reducible exact retains_notCovered
      | with_reducible exact retains_refuse
      | with_reducible exact retains_uncovered
      | with_reducible exact retains_refused
      | (cases hn; done)
      | (cases hn; refine retains_next inherited_borrows fun _ _ => ?_)
      | with_reducible refine retains_ok ?_
      | with_reducible refine made_borrows ?_
      | with_reducible refine retains_ite ?_ ?_
      | assumption
      | with_reducible refine retains_bind fun _ _ => ?_
      | split
  | none =>
    rw [hc] at hn
    dsimp only at hn
    rw [hl] at hn
    subst hn
    dsimp only
    refine retains_bind fun temp _ => retains_bind fun mode _ => ?_
    repeat' first
      | exact inherited_borrows
      | with_reducible exact retains_notCovered
      | with_reducible exact retains_refuse
      | with_reducible exact retains_uncovered
      | with_reducible exact retains_refused
      | with_reducible refine retains_ite ?_ ?_
      | with_reducible refine retains_next (p := Scope.borrows) (l := s1.unseen n) ?_ fun _ _ => ?_
      | with_reducible refine retains_ok ?_
      | with_reducible refine made_borrows ?_
      | with_reducible refine retains_bind fun _ _ => ?_
      | assumption
      | split

/-- The safeguard of a first run is refused where the statement copies another table. -/
theorem beginOf_copy {s : Scope} {place : Option String} {c : RawTable} (h : c.copies = true) (y : List Command × Scope) : s.beginOf place c ≠ .ok y := by
  have hf : c.fills = true := by simp [RawTable.fills, h]
  unfold Scope.beginOf Scope.openFault?
  rw [hf]
  intro e
  dsimp only at e
  split at e
  · cases e
  · simp [notCovered, refuse] at e

/-- 題名: LIKE、COPY、CLONE で作る文を読み終えると、文が必ず何もしない CREATE TABLE IF NOT EXISTS でなければ、文に書かれた元のテーブルが、文の前に見えるものの中に無ければ、その名前が、引き継いだものを後で調べる元の一覧に入っている

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `ddl` — テーブルを作るか消す文かどうか
* `m` — 解析器の答え
* `r` — 読んだ結果
* `c` — CREATE TABLE の文。例: `CREATE TABLE p.d.t LIKE p.d.s`
* `joined` — ソースの行に値を足す変数のテーブル
* `n` — 元のテーブルの名前。例: `p.d.s` -/
theorem item_borrows {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : List Command × Scope} (h : it.read env s m = .ok r)
    {ddl : Bool} (hk : it.kind = .statement ddl) {c : RawTable} {joined : List (Col × String)} (hr : it.raw env s m = .ok (.create c, joined)) {n : String}
    (hn : c.source? = some n) (hs : s.table? n = none) (hi : s.idle c = false) : ∃ x ∈ r.2.assumed, x.1 = n := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  have hz : z.2.unzoned.assumed = z.2.assumed := by unfold Scope.unzoned; split <;> rfl
  dsimp only
  rw [hz]
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  rw [hr] at h1
  obtain ⟨a, h0, h1⟩ := bind_ok.1 h1
  cases h0
  obtain ⟨y, h4, h5⟩ := bind_ok.1 h1
  replace h4 := (show (if s.idle c then _ else if s.opens c then _ else _) = _ from h4)
  rw [hi, ite_eq_right Bool.false_ne_true] at h4
  split at h4
  · exact absurd h4 (beginOf_copy (by
      unfold RawTable.source? at hn
      unfold RawTable.copies
      split at hn
      · rename_i e
        rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩ <;> simp [e]
      · cases hn
      · unfold likeWritten at hn
        split at hn
        · simp_all
        · cases hn) y)
  obtain ⟨w, h6, rfl⟩ := map_ok.1 h4
  have hw : n ∈ w.2.borrows := createOf_borrows hn w h6 (by simp [Scope.unseen, hs])
  obtain ⟨_, -, h5⟩ := bind_ok.1 h5
  have e := congrArg Prod.snd (Except.ok.inj h5)
  dsimp only at e
  rw [← e]
  obtain ⟨x, hx, e⟩ := List.mem_map.1 hw
  exact ⟨x, hx, e⟩

end Flowtract.GoogleSql.Tree

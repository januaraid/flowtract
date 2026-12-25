import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Listed — a round of FOR has the row of its query

`Cut.pieces` puts the query of the FOR, as a statement of its own, before the statement that gives the variable the value of a round. `Script.Item.read` keeps the row that the query has for the
round (`Scope.await`) and lets the next statement pass only if it gives the variable that row (`Script.Item.follows`). `for_round` says what the two answers of the analyzer then mean.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Proto

/-- 題名: FOR の 1 回分は、その問い合わせと、すぐ後に続く、変数に値を入れる文の 2 つに書き直される

変数:
* `served` — 契約が宣言した効果
* `sql` — スクリプト
* `whole` — 書かれたままの文
* `st` — ここまでに覚えたこと
* `c` — FOR の 1 回分
* `r` — 書き直した結果
* `name` — FOR の変数
* `q` — 問い合わせの場所
* `k` — 何回目か（0 から）
* `n` — 全部の回数 -/
theorem row_pieces {served : List Served} {sql whole : String} {st : Cutting} {c : Cut} {r : Piece × List Piece × Cutting} {name : String}
    {fields : List (String × Option (Nat × Nat) × (Nat × Nat))} {q : Nat × Nat} {k n : Nat} (h : c.pieces served sql whole st = .ok r)
    (hc : c.duty = .plain (.row name fields q k n)) :
    r.1.kind = .listed k n ∧ textAt sql q = some r.1.sql ∧ ∃ p, r.2.1 = [p] ∧ p.kind = .declare [name] true := by
  unfold Cut.pieces at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  simp only [hc] at h
  obtain ⟨y, h1, h⟩ := bind_ok.1 h
  obtain ⟨t, h2, h⟩ := bind_ok.1 h
  cases h
  refine ⟨rfl, ?_, _, rfl, ?_⟩
  · unfold spanText at h2
    split at h2
    · rename_i e; cases h2; exact e
    · cases h2
  · unfold Cut.item at h1
    obtain ⟨_, _, h1⟩ := bind_ok.1 h1
    simp only [hc, itemOf] at h1
    obtain ⟨_, _, h1⟩ := bind_ok.1 h1
    obtain ⟨_, _, h1⟩ := bind_ok.1 h1
    cases h1; rfl

theorem await_ok {s s' : Scope} {k n : Nat} {q : Stmt} (h : s.await k n q = .ok s') :
    ∃ rs r, q.rounds = some rs ∧ rs.length = n ∧ rs[k]? = some r ∧ s'.awaited = some r := by
  unfold Scope.await at h
  split at h
  · cases h
  · rename_i rs h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i r h3; cases h; exact ⟨rs, r, h1, by simpa using h2, h3, rfl⟩

/-- What reading a statement went through. -/
theorem read_parts {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    ∃ y os, it.steps s m (it.raw env s) = .ok y ∧ it.original env s m = .ok os ∧ it.follows s os.1 = true ∧
      x.2.awaited = if it.kind.lists then y.2.awaited else none := by
  have h := (withReasons_ok.1 h).2
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨y, h1, h2⟩ := bind_ok.1 h
  split at h2
  · cases h2
  cases h2
  obtain ⟨z, h3, h4⟩ := bind_ok.1 h1
  obtain ⟨os, h5, h6⟩ := bind_ok.1 h4
  dsimp only at h6
  split at h6
  · cases h6
  split at h6
  · cases h6
  split at h6
  · cases h6
  split at h6
  · cases h6
  rename_i h7
  cases h6
  have h8 : z.2.unzoned.awaited = z.2.awaited := by unfold Scope.unzoned; split <;> rfl
  exact ⟨z, os, h3, h5, by simpa using h7, by simp only [h8]⟩

theorem listed_ok {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {k n : Nat} (h : it.read env s m = .ok x) (hk : it.kind = .listed k n) :
    ∃ q joined rs r, it.raw env s m = .ok (.query q, joined) ∧ q.rounds = some rs ∧ rs.length = n ∧ rs[k]? = some r ∧ x.2.awaited = some r := by
  obtain ⟨y, _, h1, _, _, h2⟩ := read_parts h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨⟨w, joined⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨q, h4, h1⟩ := bind_ok.1 h1
  obtain ⟨s', h5, h1⟩ := bind_ok.1 h1
  cases h1
  obtain ⟨rs, r, h6, h7, h8, h9⟩ := await_ok h5
  cases w <;> cases h4
  exact ⟨_, joined, rs, r, h3, h6, h7, h8, by rw [h2, hk]; exact h9⟩

theorem follows_ok {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {r : RoundRow} (h : it.read env s m = .ok x) (hs : s.awaited = some r) :
    ∃ o ds a, it.original env s m = .ok ([o], ds) ∧ (o = .set a ∨ ∃ g, o.unguarded g none = some (.set a)) ∧ (Original.set a).round = some r := by
  obtain ⟨_, ⟨os, ds⟩, _, h1, h2, _⟩ := read_parts h
  unfold Script.Item.follows at h2
  rw [hs] at h2
  simp only [Option.all_some] at h2
  split at h2
  · rename_i o
    obtain ⟨r', h3, h4⟩ := (Option.any_eq_true ..).1 h2
    obtain ⟨b, h5, h6⟩ := Option.bind_eq_some_iff.1 h3
    cases RoundRow.same_eq h4
    cases b with
    | set a =>
      refine ⟨o, ds, a, h1, ?_, h6⟩
      split at h5
      · exact .inr ⟨_, h5⟩
      · cases h5; exact .inl rfl
    | _ => simp [Original.round] at h6
  · cases h2

/-- The names and the types of a round's row are those of the fields of the STRUCT. -/
theorem round_fields {a : Assign} {r : RoundRow} (h : (Original.set a).round = some r) :
    ∃ fs, a.cols.map (·.type) = [.struct fs] ∧ (fs.map fun f => (variableKey f.1, f.2)) = r.map fun c => (c.1, c.2.1) := by
  unfold Original.round at h
  split at h
  · rename_i ha
    cases ha
    split at h
    · split at h
      · rename_i fs hb
        obtain ⟨cs, h4, h5⟩ := Option.bind_eq_some_iff.1 h
        split at h5
        · rename_i hl
          cases h5
          refine ⟨fs, by simp [hb], ?_⟩
          clear h hb h4
          induction fs generalizing cs with
          | nil => rfl
          | cons f fs ih => cases cs with
            | nil => cases hl
            | cons c cs =>
              simp only [List.map_cons, List.cons.injEq] at hl
              simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
              exact ⟨by rw [hl.1], ih cs hl.2⟩
        · cases h5
      · cases h
    · cases h
  · cases h

theorem rounds_names {q : Stmt} {rs : List RoundRow} (h : q.rounds = some rs) : ∀ r ∈ rs, r.map (·.1) = q.output.map fun o => variableKey o.1 := by
  unfold Stmt.rounds at h
  split at h
  · split at h
    · intro r hr
      obtain ⟨l, _, h1⟩ := each_member (each_mapM.1 h) r hr
      obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.1 h1
      have h3 := each_mapM.1 h2
      clear h h1 h2 hr
      generalize q.output = out at h3 ⊢
      induction out generalizing r with
      | nil => cases r with
        | nil => rfl
        | cons => cases h3
      | cons o out ih => cases r with
        | nil => cases h3
        | cons z r =>
          obtain ⟨w, _, h4⟩ := Option.map_eq_some_iff.1 h3.1
          simp only [List.map_cons, List.cons.injEq]
          exact ⟨by rw [← h4], ih r h3.2⟩
    · cases h
  · cases h

/-- 題名: FOR の問い合わせと、その直後の文が読めたなら、書き出した回数は問い合わせの行の数と同じで、その文が変数に入れる値は、その回の行である

行は、書かれた定数の配列の順に数える。問い合わせが返す行の全体は、この並びと、行の順序を除いて同じである。条件の下の FOR では、変数に値を入れる文から、条件の付いた部分を除いた
文について述べる。

変数:
* `M` — 関数の意味
* `T` — テーブルの内容
* `env` — 読み取りが木の外に尋ねること
* `s` — 問い合わせの前に見えるもの
* `it` — FOR の問い合わせ
* `it'` — 変数に値を入れる文
* `m` — 問い合わせへの、解析器の答え
* `m'` — 変数に値を入れる文への、解析器の答え
* `x` — 問い合わせを読んだ結果
* `y` — 変数に値を入れる文を読んだ結果
* `k` — 何回目か（0 から）
* `n` — 書き出した回数 -/
theorem for_round {M : Meaning} {T : Tables} {env : Env} {s : Scope} {it it' : Script.Item} {m m' : Msg} {x y : List Command × Scope} {k n : Nat}
    (h : it.read env s m = .ok x) (hk : it.kind = .listed k n) (h' : it'.read env x.2 m' = .ok y) :
    ∃ q joined rows row, it.raw env s m = .ok (.query q, joined) ∧ (∀ res, Stmt.Ev M T q res ↔ ∃ K, res = .ok K ∧ K.Perm rows) ∧ rows.length = n ∧ rows[k]? = some row ∧
      ∃ o ds a fs, it'.original env x.2 m' = .ok ([o], ds) ∧ (o = .set a ∨ ∃ g, o.unguarded g none = some (.set a)) ∧
        (∀ res, Stmt.Ev M T a.query res ↔ res = .ok [[some (.struct row)]]) ∧
        a.cols.map (·.type) = [.struct fs] ∧ (fs.map fun f => variableKey f.1) = q.output.map fun o => variableKey o.1 := by
  obtain ⟨q, joined, rs, r, h1, h2, h3, h4, h5⟩ := listed_ok h hk
  obtain ⟨o, ds, a, h6, h7, h8⟩ := follows_ok h' h5
  obtain ⟨rows, h9, h10⟩ := rounds_ev (M := M) (T := T) h2
  have h11 := each_mapM.1 h9
  obtain ⟨row, h12, h13⟩ := h11.get h4
  obtain ⟨fs, h14, h15⟩ := round_fields h8
  refine ⟨q, joined, rows, row, h1, h10, h11.length.symm.trans h3, h12, o, ds, a, fs, h6, h7, round_ev h8 h13, h14, ?_⟩
  rw [← rounds_names h2 r (List.mem_of_getElem? h4)]
  have h16 := congrArg (List.map Prod.fst) h15
  rw [List.map_map, List.map_map] at h16
  exact h16

end Flowtract.GoogleSql.Tree

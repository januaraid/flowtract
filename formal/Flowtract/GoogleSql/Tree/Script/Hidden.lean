import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.GoogleSql.Tree.Script.Hidden — the statement of a text that is run sees no variable of the script

`EXECUTE IMMEDIATE` runs a text that sees no variable of the script. `textPieces` writes the statements that stand for it; here is what each of them says of the
variables it may see. That a hidden variable is neither given to the analyzer nor read is `hidden_unseen` and `visible_seen`.
-/

namespace Flowtract.GoogleSql.Tree

theorem holders_pieces {hides : List String} {base : String} : ∀ {es : List String} {i : Nat} {known : Declared} {r : List Piece × Declared},
    holders hides base i known es = .ok r → ∀ p ∈ r.1, ∃ j : Nat, p.kind = .declare [base ++ toString j] true
  | [], _, _, _, h, _, hp => by cases h; cases hp
  | e :: es, i, known, r, h, p, hp => by
    unfold holders at h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨r', h2, h⟩ := bind_ok.1 h
    cases h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨i, rfl⟩
    · exact holders_pieces h2 p hp

theorem intoPieces_hides {st : Cutting} {hides : List String} {start : Nat} {q : String} {names : List String} {ps : List Piece}
    (h : intoPieces st hides start q names = .ok ps) : ∀ p ∈ ps, p.hides = hides := by
  unfold intoPieces at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  split at h
  · cases h
    intro p hp; cases List.mem_singleton.1 hp; rfl
  · obtain ⟨_, _, h⟩ := bind_ok.1 h
    cases h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl

theorem text_hides_all {sql : String} {st : Cutting} {gate : Option Nat} {x : Execute} {e t : String} {r : Piece × List Piece × Cutting}
    (h : textPieces sql st gate x e t = .ok r) : ∀ p ∈ r.2.1,
      (∃ j, p.kind = .declare ["flowtract_using_" ++ toString x.start ++ "_" ++ toString (j : Nat)] true) ∨ p.sql = "SELECT 1" ∨
        ∀ n ∈ st.known.map (·.1) ++ st.hides, n ∈ p.hides := by
  unfold textPieces at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨hs, h1, h⟩ := bind_ok.1 h
  have key : ∀ sure body : List Piece, (∀ p ∈ sure, p.hides = st.known.map (·.1) ++ st.hides) → (∀ p ∈ body, p.hides = st.known.map (·.1) ++ st.hides) → ∀ z : Piece, z.sql = "SELECT 1" →
      ∀ p ∈ hs.1 ++ (sure ++ body) ++ [z], (∃ j, p.kind = .declare ["flowtract_using_" ++ toString x.start ++ "_" ++ toString (j : Nat)] true) ∨ p.sql = "SELECT 1" ∨
        ∀ n ∈ st.known.map (·.1) ++ st.hides, n ∈ p.hides := by
    intro sure body a b z hz p hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact .inl (holders_pieces h1 p hp)
      · refine .inr (.inr fun n hn => ?_)
        rw [show p.hides = _ from (List.mem_append.1 hp).elim (a p) (b p)]
        exact hn
    · cases List.mem_singleton.1 hp; exact .inr (.inl hz)
  have one : ∀ {k s}, ∀ p ∈ [(⟨k, s, st.known.map (·.1) ++ st.hides⟩ : Piece)], p.hides = st.known.map (·.1) ++ st.hides := fun p hp => by cases List.mem_singleton.1 hp; rfl
  split at h
  · cases h
  repeat' split at h
  all_goals
    obtain ⟨body, h2, h⟩ := bind_ok.1 h
    first
      | cases h2; done
      | cases h2; cases h; exact key _ _ (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl) one _ rfl
      | cases h; exact key _ _ (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl) (intoPieces_hides h2) _ rfl

/-- **The text sees no variable of the script.**

題名: `EXECUTE IMMEDIATE` の代わりに書くどの文も、USING の値を変数に入れる文か、何もしない文か、その前に宣言されていたどの変数も見えない文である

USING の値は、文字列の外の式なので、スクリプトの変数が見える。文字列が計算したとおりであることを確かめる ASSERT は、その前の文（`r.1`）で、文字列の式を計算するので、スクリプトの変数が見える。

変数:
* `sql` — スクリプト
* `st` — 文の前に覚えていること
* `gate` — 文に付いた条件
* `x` — `EXECUTE IMMEDIATE` の文
* `e`、`t` — 実行する文字列の式と、その値の推測
* `r` — 書き直した文と、その後に覚えていること
* `p` — 書き直した文の 1 つ
* `n` — 変数の名前 -/
theorem text_hides {sql : String} {st : Cutting} {gate : Option Nat} {x : Execute} {e t : String} {r : Piece × List Piece × Cutting}
    (h : textPieces sql st gate x e t = .ok r) : ∀ p ∈ r.2.1,
      (∃ j, p.kind = .declare ["flowtract_using_" ++ toString x.start ++ "_" ++ toString (j : Nat)] true) ∨ p.sql = "SELECT 1" ∨
        ∀ n ∈ st.known.map (·.1), n ∈ p.hides :=
  fun p hp => (text_hides_all h p hp).imp id (.imp id fun h n hn => h n (List.mem_append_left _ hn))

end Flowtract.GoogleSql.Tree

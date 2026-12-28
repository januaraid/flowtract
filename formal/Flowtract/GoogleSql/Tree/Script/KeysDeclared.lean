import Flowtract.GoogleSql.Tree.Script.KeysStand
import Flowtract.GoogleSql.Tree.Script.Notes
import Flowtract.GoogleSql.Tree.Script.Replace

/-!
# Flowtract.GoogleSql.Tree.Script.KeysDeclared — a key that a statement declares is known from there on, until a statement can have ended it

The checks are written for the keys that `keysOf` gives. Whether that is every key that is there is said here without `keysOf`: `Adds` and `Takes` say from the answer of the analyzer alone which key a statement
puts on a table, and `MayEnd` which keys it can take away. A key that `keysOf` lost would make `item_key_added`, `item_key_taken` or `item_key_kept` false.

意味: 文が宣言するキーを、読み取りが 1 つも落とさないこと。
-/

namespace Flowtract.GoogleSql.Tree

open Core Build
open Proto (Msg)

/-! ## What a statement says of the keys -/

/-- 意味: `ADD PRIMARY KEY` か `ADD … FOREIGN KEY` が宣言するキー。`seen` は、テーブルの列。外部キーでは、答えが番号で挙げる参照先の列を、`seen` で名前にする。参照先の列が分からなければ、当てはまるキーは無い。 -/
inductive RawKey.Is (seen : String → Option (List (String × Option Core.SqlType))) : RawKey → TableKey → Prop
  | primary {a b c d cs} : RawKey.Is seen (.primary a b c d cs) ⟨none, cs, none⟩
  | foreign {n b t places e f g cs cols ps} : seen ((t.2.2.or t.1).getD "") = some cols → columnsAt? cols places = some ps →
      RawKey.Is seen (.foreign n b t places e f g cs) ⟨some (String.ofList (LetterCase.letterKey (n.getD ""))), cs, some ((t.2.2.or t.1).getD "", ps.map (·.1))⟩

/-- 意味: ALTER TABLE の操作 1 つが、テーブル `t` への操作のとき、テーブル `u` のキー `k` を消しうること。`DROP PRIMARY KEY` は、`t` の主キーと、`t` を指す外部キーを消しうる。`DROP CONSTRAINT` は、`t` の、その名前のキーを消しうる。 -/
inductive RawAction.MayEnd (t : String) : RawAction → String → TableKey → Prop
  | primary {q u k} : (u = t ∧ k.name = none) ∨ (∃ r, k.refers = some r ∧ r.1 = t) → RawAction.MayEnd t (.dropKey q none) u k
  | named {q n k} : k.name = some (String.ofList (LetterCase.letterKey n)) → RawAction.MayEnd t (.dropKey q (some n)) t k

/-- 意味: 文が、テーブル `t` のキー `k` を無くしうること。`t` か、キーの指すテーブルを、作り直すか消す文と、キーを消す ALTER TABLE である。前から在るテーブルをそのままにする CREATE TABLE IF NOT EXISTS は、含まない。 -/
inductive RawStmt.MayEnd : RawStmt → String → TableKey → Prop
  | create {c t k} : c.1.1.2.2.2 ≠ "CREATE_IF_NOT_EXISTS" → (pathName c.1.1.2.1 = t ∨ ∃ r, k.refers = some r ∧ r.1 = pathName c.1.1.2.1) → RawStmt.MayEnd (.create c) t k
  | drop {o q path m t k} : (pathName path = t ∨ ∃ r, k.refers = some r ∧ r.1 = pathName path) → RawStmt.MayEnd (.drop o q path m) t k
  | alter {v path as q a t k} : a ∈ as → a.MayEnd (pathName path) t k → RawStmt.MayEnd (.alter v (path, as, q)) t k

/-- 意味: ALTER TABLE の操作が、名前が `n` のキーを加えること。主キーの名前は「なし」。 -/
inductive RawAction.Names : RawAction → Option String → Prop
  | primary {q a b c d cs tb} : RawAction.Names (.addKey q (.primary a b c d cs) tb) none
  | foreign {q n b t places e f g cs tb} : RawAction.Names (.addKey q (.foreign n b t places e f g cs) tb) (some (String.ofList (LetterCase.letterKey (n.getD ""))))

/-- 意味: 文が、どれかのテーブルに、名前が `n` のキーを加えうること。 -/
inductive RawStmt.Names : RawStmt → Option String → Prop
  | alter {v path as q a n} : a ∈ as → a.Names n → RawStmt.Names (.alter v (path, as, q)) n
  | create {c : RawTable} {p} : c.1.2.2.2.1 = some p → RawStmt.Names (.create c) none
  | owed {c} : RawStmt.Names (.create c) (some "")

/-- 意味: 文が、テーブル `t` にキー `k` を加えること。`quiet` は、IF NOT EXISTS と書かれていて、その名前のキーが在れば何もしないこと。1 つの ALTER TABLE の中では、後の操作がそのキーを消さず、`quiet` なら前の操作が同じ名前のキーを加えないものだけ。CREATE TABLE IF NOT EXISTS は含まない。 -/
inductive RawStmt.Adds (seen : String → Option (List (String × Option Core.SqlType))) : (quiet : Bool) → RawStmt → String → TableKey → Prop
  | alter {v path xs ys q r tb quiet k} : r.Is seen k → (∀ y ∈ ys, ¬ y.MayEnd (pathName path) (pathName path) k) → (q.getD false = true → ∀ x ∈ xs, ¬ x.Names k.name) →
      RawStmt.Adds seen (q.getD false) (.alter v (path, xs ++ .addKey q r tb :: ys, quiet)) (pathName path) k
  | create {c : RawTable} {p} : c.1.1.2.2.2 ≠ "CREATE_IF_NOT_EXISTS" → c.1.2.2.2.1 = some p → RawStmt.Adds seen false (.create c) (pathName c.1.1.2.1) ⟨none, p.2.2.2.2, none⟩

/-- 意味: 文が、テーブル `from_` を元に、LIKE、COPY、CLONE で、テーブル `t` を作ること。 -/
def RawStmt.Takes (st : RawStmt) (t from_ : String) : Prop :=
  ∃ c : RawTable, st = .create c ∧ c.1.1.2.2.2 ≠ "CREATE_IF_NOT_EXISTS" ∧ pathName c.1.1.2.1 = t ∧ c.source? = some from_

/-- 意味: 文から見えるテーブルの列の、名前と型。 -/
def Scope.typesOf? (s : Scope) (n : String) : Option (List (String × Option Core.SqlType)) :=
  ((s.table? n).map fun t => t.cols.map fun c => (c.1, c.2.sql?)).or (s.seen.lookup n |>.map fun cs => cs.map fun c => (c.1, c.2.bind (·.sql?)))

/-! ## The list of facts -/

variable {known : List (String × TableKey)} {t : String} {k : TableKey}

/-- 意味: キー `k` を消すと分かる、テーブル `t` についての事実。 -/
def KeyFact.Spares (t : String) (k : TableKey) (x : String × KeyFact) : Prop :=
  (x.1 = t → x.2 ≠ .fresh ∧ (∀ s, x.2 ≠ .took s) ∧ x.2 ≠ .key k.name none) ∧ (x.2.ends = true → ∀ r, k.refers = some r → r.1 ≠ x.1)

theorem keysOf_within : ∀ {l : List (String × KeyFact)} {t gone over}, k ∈ keysOf known true t gone over l → k.name ∉ gone ∧ ∀ r, k.refers = some r → r.1 ∉ over
  | [], t, gone, over, h => by
    obtain ⟨x, -, h⟩ := List.mem_filterMap.1 h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
      exact ⟨hc.1.2, fun r hr => by have := hc.2; rw [hr] at this; simpa using this⟩
    · cases h
  | (n, f) :: l, t, gone, over, h => by
    have rest {u g} (hg : gone ⊆ g) (h : k ∈ keysOf known true u g (if true && f.ends then n :: over else over) l) : k.name ∉ gone ∧ ∀ r, k.refers = some r → r.1 ∉ over := by
      obtain ⟨h1, h2⟩ := keysOf_within h
      refine ⟨fun h => h1 (hg h), fun r hr h => h2 r hr ?_⟩
      split
      · exact List.mem_cons_of_mem _ h
      · exact h
    unfold keysOf at h
    dsimp only at h
    split at h
    · exact rest (fun _ h => h) h
    · split at h
      · cases h
      · exact rest (fun _ h => h) h
      · exact rest (List.subset_cons_self ..) h
      · rcases List.mem_append.1 h with h | h
        · split at h
          · cases h
          · rename_i hc
            cases List.mem_singleton.1 h
            exact ⟨by simpa using hc, fun _ h => by cases h⟩
        · exact rest (fun _ h => h) h
      · rcases List.mem_append.1 h with h | h
        · split at h
          · split at h
            · rename_i hc
              cases List.mem_singleton.1 h
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
              exact ⟨hc.1.2, fun _ h => by cases h; exact hc.2⟩
            · cases h
          · cases h
        · exact rest (fun _ h => h) h
      all_goals exact rest (fun _ h => h) h

/-- A key that is there stays there whatever other names have been taken away behind it. -/
theorem keysOf_widen : ∀ {l : List (String × KeyFact)} {t gone over gone' over'}, k ∈ keysOf known true t gone over l → k.name ∉ gone' → (∀ r, k.refers = some r → r.1 ∉ over') →
    k ∈ keysOf known true t gone' over' l
  | [], t, gone, over, gone', over', h, h1, h2 => by
    obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
    refine List.mem_filterMap.2 ⟨x, hx, ?_⟩
    split at h
    · rename_i hc
      cases h
      refine ite_eq_left ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc ⊢
      refine ⟨⟨hc.1.1, h1⟩, ?_⟩
      cases e : x.2.refers with
      | none => rfl
      | some r => simpa using h2 r e
    · cases h
  | (n, f) :: l, t, gone, over, gone', over', h, h1, h2 => by
    have over2 (h : ∀ r, k.refers = some r → r.1 ∉ (if true && f.ends then n :: over else over)) : ∀ r, k.refers = some r → r.1 ∉ (if true && f.ends then n :: over' else over') := fun r hr hm => by
      have := h r hr
      split at hm
      · rename_i e
        rw [ite_eq_left e] at this
        rcases List.mem_cons.1 hm with e' | hm
        · exact this (e' ▸ List.mem_cons_self)
        · exact h2 r hr hm
      · exact h2 r hr hm
    unfold keysOf at h ⊢
    dsimp only at h ⊢
    split
    · rename_i hn
      rw [ite_eq_left hn] at h
      exact keysOf_widen h h1 (over2 (keysOf_within h).2)
    · rename_i hn
      rw [ite_eq_right hn] at h
      cases f with
      | fresh => cases h
      | took s => exact keysOf_widen h h1 (over2 (keysOf_within h).2)
      | unsure => exact keysOf_widen h h1 (over2 (keysOf_within h).2)
      | touched c a => exact keysOf_widen h h1 (over2 (keysOf_within h).2)
      | refers to places ts cols =>
        rcases List.mem_append.1 h with h | h
        · refine List.mem_append_left _ ?_
          split at h
          · split at h
            · rename_i hc
              cases List.mem_singleton.1 h
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hc
              refine List.mem_of_mem_head? ?_
              rw [ite_eq_left (by simpa using ⟨⟨hc.1.1, h1⟩, h2 _ rfl⟩)]
              rfl
            · cases h
          · cases h
        · exact List.mem_append_right _ (keysOf_widen h h1 (over2 (keysOf_within h).2))
      | key m b =>
        cases b with
        | none =>
          have h3 := (keysOf_within h).1
          refine keysOf_widen h (fun h => ?_) (over2 (keysOf_within h).2)
          rcases List.mem_cons.1 h with e | h
          · exact h3 (e ▸ List.mem_cons_self)
          · exact h1 h
        | some cs =>
          cases m with
          | some m => exact keysOf_widen h h1 (over2 (keysOf_within h).2)
          | none =>
            rcases List.mem_append.1 h with h | h
            · refine List.mem_append_left _ ?_
              split at h
              · cases h
              · cases List.mem_singleton.1 h
                rw [ite_eq_right (by simpa using h1)]
                exact List.mem_singleton.2 rfl
            · exact List.mem_append_right _ (keysOf_widen h h1 (over2 (keysOf_within h).2))

/-- 意味: 事実を 1 つ加えても、それが消さないキーは、残る。 -/
theorem keysOf_cons {l : List (String × KeyFact)} {x : String × KeyFact} (h : k ∈ keysOf known true t [] [] l) (hx : KeyFact.Spares t k x) : k ∈ keysOf known true t [] [] (x :: l) := by
  obtain ⟨n, f⟩ := x
  have over2 : ∀ r, k.refers = some r → r.1 ∉ (if true && f.ends then [n] else []) := fun r hr hm => by
    split at hm
    · rename_i e; exact hx.2 (by simpa using e) r hr (List.mem_singleton.1 hm)
    · cases hm
  unfold keysOf
  dsimp only
  split
  · exact keysOf_widen h List.not_mem_nil over2
  · rename_i hn
    obtain ⟨h1, h2, h3⟩ := hx.1 (Classical.not_not.1 hn)
    cases f with
    | fresh => exact absurd rfl h1
    | took s => exact absurd rfl (h2 s)
    | unsure | touched => exact keysOf_widen h List.not_mem_nil over2
    | refers => exact List.mem_append_right _ (keysOf_widen h List.not_mem_nil over2)
    | key m b =>
      cases b with
      | none => exact keysOf_widen h (fun h => h3 (by rw [List.mem_singleton.1 h])) over2
      | some cs =>
        cases m with
        | some => exact keysOf_widen h List.not_mem_nil over2
        | none => exact List.mem_append_right _ (keysOf_widen h List.not_mem_nil over2)

theorem keysOf_prepend {l : List (String × KeyFact)} (h : k ∈ keysOf known true t [] [] l) : ∀ {xs : List (String × KeyFact)}, (∀ x ∈ xs, KeyFact.Spares t k x) → k ∈ keysOf known true t [] [] (xs ++ l)
  | [], _ => h
  | _ :: _, hx => keysOf_cons (keysOf_prepend h fun x hx' => hx x (List.mem_cons_of_mem _ hx')) (hx _ List.mem_cons_self)

/-- 意味: 並びの終わりに、キーを消さず、引き継がせもしない事実を加えても、キーは残る。 -/
theorem keysOf_append {xs : List (String × KeyFact)} (hx : ∀ x ∈ xs, x.2 = .unsure ∨ ∃ cs, x.2 = .key none (some cs)) :
    ∀ {l : List (String × KeyFact)} {t gone over}, k ∈ keysOf known true t gone over l → k ∈ keysOf known true t gone over (l ++ xs)
  | [], t, gone, over, h => by
    induction xs with
    | nil => exact h
    | cons x xs ih =>
      have h' := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
      obtain ⟨n, f⟩ := x
      have hf := hx _ List.mem_cons_self
      dsimp only at hf
      unfold List.append at *
      show k ∈ keysOf known true t gone over ((n, f) :: xs)
      unfold keysOf
      dsimp only
      rcases hf with rfl | ⟨cs, rfl⟩
      · split <;> exact h'
      · split
        · exact h'
        · exact List.mem_append_right _ h'
  | (n, f) :: l, t, gone, over, h => by
    rw [List.cons_append]
    unfold keysOf at h ⊢
    dsimp only at h ⊢
    split
    · rename_i hn; rw [ite_eq_left hn] at h; exact keysOf_append hx h
    · rename_i hn
      rw [ite_eq_right hn] at h
      cases f with
      | fresh => cases h
      | took | unsure | touched => exact keysOf_append hx h
      | refers to places ts cols =>
        rcases List.mem_append.1 h with h | h
        · refine List.mem_append_left _ ?_
          cases l with
          | nil => cases h
          | cons y l =>
            obtain ⟨m, g⟩ := y
            cases g with
            | key a b =>
              cases a <;> cases b <;> first
                | cases h; done
                | (generalize cols.bind (columnsAt? · places) = c at h ⊢; cases c <;> exact h)
            | _ => cases h
        · exact List.mem_append_right _ (keysOf_append hx h)
      | key m b =>
        cases b with
        | none => exact keysOf_append hx h
        | some cs =>
          cases m with
          | some => exact keysOf_append hx h
          | none => exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h => List.mem_append_right _ (keysOf_append hx h)

/-- 意味: キーが在ると分かっているなら、それを加えた事実がある。 -/
theorem hasKey_from {n : Option String} : ∀ {l : List (String × KeyFact)} {t}, hasKey? t n l = some true → ∃ u cs, (u, .key n (some cs)) ∈ l
  | (m, f) :: l, t, h => by
    have rest {u} (h : hasKey? u n l = some true) : ∃ u cs, (u, KeyFact.key n (some cs)) ∈ (m, f) :: l := by
      obtain ⟨u, cs, h⟩ := hasKey_from h; exact ⟨u, cs, List.mem_cons_of_mem _ h⟩
    unfold hasKey? at h
    split at h
    · exact rest h
    cases f with
    | fresh => cases h
    | unsure => cases h
    | took => exact rest h
    | refers => exact rest h
    | touched => exact rest h
    | key a b =>
      dsimp only at h
      split at h
      · rename_i e
        cases b with
        | none => cases h
        | some cs => exact ⟨m, cs, by rw [e]; exact List.mem_cons_self⟩
      · exact rest h

/-! ## One statement -/

/-- 意味: キー `k` の指すテーブルと、テーブル `t` が、どちらも、消されたか、まだ無いと分かっているものでないこと。 -/
def Scope.Stands (s : Scope) (t : String) (k : TableKey) : Prop := s.lacks t = false ∧ ∀ r, k.refers = some r → s.lacks r.1 = false

theorem spares_key {x : String} {m : Option String} {cs : List String} : KeyFact.Spares t k (x, .key m (some cs)) := ⟨fun _ => ⟨nofun, nofun, fun h => by cases h⟩, fun h => by cases m <;> cases h⟩

theorem spares_unsure {x : String} : KeyFact.Spares t k (x, .unsure) := ⟨fun _ => ⟨nofun, nofun, nofun⟩, nofun⟩

theorem spares_refers {x to : String} {places ts cols} : KeyFact.Spares t k (x, .refers to places ts cols) := ⟨fun _ => ⟨nofun, nofun, nofun⟩, nofun⟩

theorem spares_touched {x c : String} {a} : KeyFact.Spares t k (x, .touched c a) := ⟨fun _ => ⟨nofun, nofun, nofun⟩, nofun⟩

theorem spares_made {x : String} {f : KeyFact} (h : x ≠ t) (h' : ∀ r, k.refers = some r → r.1 ≠ x) : KeyFact.Spares t k (x, f) := ⟨fun e => absurd e h, fun _ => h'⟩

variable {name : String} {cols : List (String × Option Core.SqlType)} {seen : String → Option (List (String × Option Core.SqlType))} {ks ks' : List (String × KeyFact)}

theorem stepped {q : Option Bool} {n : Option String} {cs : List String} {what : String} (h : keyStep.step name q ks n cs what = .ok ks') :
    (ks' = ks ∧ q.getD false = true ∧ hasKey? name n ks = some true) ∨ ks' = (name, .key n (some cs)) :: ks := by
  unfold keyStep.step at h
  split at h
  · rename_i hc; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact .inl ⟨rfl, hc⟩
  · split at h
    · cases h; exact .inr rfl
    · cases h

/-- A foreign key without a name and one with a name are followed by the same fact about the table it refers to. -/
theorem owed_ok {n : String} {cs : List String} {w : ReadRefusal} {b : Bool} {y : V (List (String × KeyFact))} {f : String × KeyFact}
    (h : (if n = "" then (if b = true then (do let ks ← .ok ((name, .key (some "") (some cs)) :: ks); .ok (f :: ks)) else (do let ks ← refuse w; .ok (f :: ks)))
      else (do let ks ← y; .ok (f :: ks)) : V (List (String × KeyFact))) = .ok ks') :
    ∃ l, ((n = "" ∧ l = (name, .key (some "") (some cs)) :: ks) ∨ (n ≠ "" ∧ y = .ok l)) ∧ f :: l = ks' := by
  split at h
  · rename_i e
    split at h
    · cases h; exact ⟨_, .inl ⟨e, rfl⟩, rfl⟩
    · cases h
  · rename_i e
    obtain ⟨l, h1, h2⟩ := bind_ok.1 h
    cases h2; exact ⟨l, .inr ⟨e, h1⟩, rfl⟩

theorem keyStep_kept {a : RawAction} (h : keyStep name cols seen ks a = .ok ks') (hk : k ∈ keysOf known true t [] [] ks) (hn : ¬ a.MayEnd name t k) : k ∈ keysOf known true t [] [] ks' := by
  have one {q n cs what ks'} (h : keyStep.step name q ks n cs what = .ok ks') : k ∈ keysOf known true t [] [] ks' := by
    rcases stepped h with ⟨rfl, -⟩ | rfl
    · exact hk
    · exact keysOf_cons hk spares_key
  unfold keyStep at h
  split at h
  · split at h
    · cases h
    split at h
    · split at h
      · cases h
      · exact one h
    · dsimp only at h
      split at h
      · cases h
      · obtain ⟨l, h1, rfl⟩ := owed_ok h
        refine keysOf_cons ?_ spares_refers
        rcases h1 with ⟨-, rfl⟩ | ⟨-, h1⟩
        · exact keysOf_cons hk spares_key
        · exact one h1
  · rename_i q n
    dsimp only at h
    split at h
    · cases h
      refine keysOf_cons hk ⟨fun e => ⟨nofun, nofun, fun h => hn ?_⟩, fun h r hr e => hn ?_⟩
      · cases e
        cases n with
        | none => exact .primary (.inl ⟨rfl, by injection h with h; exact h.symm⟩)
        | some n => exact .named (by injection h with h; exact h.symm)
      · cases n with
        | none => exact .primary (.inr ⟨r, hr, e⟩)
        | some n => cases h
    · cases h
  · cases h; exact hk

theorem keyStep_added {q : Option Bool} {r : RawKey} {tb : Option RawLike} (h : keyStep name cols seen ks (.addKey q r tb) = .ok ks') (hr : r.Is seen k) :
    k ∈ keysOf known true name [] [] ks' ∨ (q.getD false = true ∧ hasKey? name k.name ks = some true) := by
  unfold keyStep at h
  dsimp only at h
  split at h
  · cases h
  cases hr with
  | primary =>
    dsimp only at h
    split at h
    · cases h
    · rcases stepped h with ⟨-, h⟩ | rfl
      · exact .inr h
      · refine .inl ?_
        unfold keysOf
        simp
  | @foreign n b t places e f g cs cols' ps h1 h2 =>
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨l, h3, rfl⟩ := owed_ok h
      have done {l} (e : l = (name, KeyFact.key (some (String.ofList (LetterCase.letterKey (n.getD "")))) (some cs)) :: ks) :
          (⟨some (String.ofList (LetterCase.letterKey (n.getD ""))), cs, some ((t.2.2.or t.1).getD "", ps.map (·.1))⟩ : TableKey) ∈
            keysOf known true name [] [] ((name, .refers ((t.2.2.or t.1).getD "") places (cs.map fun c => (cols.find? fun x => sameColumn x.1 c).bind (·.2)) (seen ((t.2.2.or t.1).getD ""))) :: l) := by
        subst e
        rw [h1]
        unfold keysOf
        simp [h2, KeyFact.ends]
      rcases h3 with ⟨e, rfl⟩ | ⟨-, h3⟩
      · exact .inl (done (by rw [e]))
      · rcases stepped h3 with ⟨-, h⟩ | rfl
        · exact .inr h
        · exact .inl (done rfl)

theorem keySteps_kept : ∀ {as : List RawAction} {ks ks' : List (String × KeyFact)}, as.foldlM (keyStep name cols seen) ks = .ok ks' → k ∈ keysOf known true t [] [] ks → (∀ a ∈ as, ¬ a.MayEnd name t k) →
    k ∈ keysOf known true t [] [] ks'
  | [], _, _, h, hk, _ => by cases h; exact hk
  | a :: as, ks, ks', h, hk, hn => by
    rw [List.foldlM_cons] at h
    obtain ⟨l, h1, h2⟩ := bind_ok.1 h
    exact keySteps_kept h2 (keyStep_kept h1 hk (hn a List.mem_cons_self)) fun b hb => hn b (List.mem_cons_of_mem _ hb)

theorem keptSteps_kept : ∀ {as : List RawAction} {ks ks' : List (String × KeyFact)}, as.foldlM (keptKeys name) ks = .ok ks' → k ∈ keysOf known true t [] [] ks → k ∈ keysOf known true t [] [] ks'
  | [], _, _, h, hk => by cases h; exact hk
  | a :: as, ks, ks', h, hk => by
    rw [List.foldlM_cons] at h
    obtain ⟨l, h1, h2⟩ := bind_ok.1 h
    refine keptSteps_kept h2 ?_
    unfold keptKeys at h1
    split at h1
    · cases h1; exact hk
    · split at h1
      · cases h1
      · cases h1
        split
        · exact hk
        · exact keysOf_cons hk spares_touched

variable {s : Scope}

theorem passOver_keys {what : String} {notes : List String} {kind : String} {quiet : Bool} {x : List Command × Scope} (h : s.passOver what name notes kind quiet = .ok x) : x.2.keys = s.keys := by
  unfold Scope.passOver at h
  repeat' split at h
  all_goals cases h
  rfl

theorem setOptions_keys {place : Option String} {view : Bool} {actions : List RawAction} {quiet : Bool} {x : List Command × Scope} (h : s.setOptions place view name actions quiet = .ok x) :
    s.rekeyed view (quiet && !view && s.lacks name) name actions = .ok x.2.keys := by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨l, h1, h2⟩ := bind_ok.1 (withReasons_ok.1 h).2
    obtain ⟨_, -, h1⟩ := bind_ok.1 h1
    rw [h1, passOver_keys h2]
    unfold Scope.fades
    split <;> rfl

theorem rekeyed_kept {view gone : Bool} {actions : List RawAction} (h : s.rekeyed view gone name actions = .ok ks') (hk : k ∈ keysOf known true t [] [] s.keys) (hn : ∀ a ∈ actions, ¬ a.MayEnd name t k) :
    k ∈ keysOf known true t [] [] ks' := by
  unfold Scope.rekeyed at h
  split at h
  · cases h; exact hk
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · exact keySteps_kept h hk hn

theorem dropObject_keys {kind : ObjectKind} {name : String} {quiet : Bool} {notes : List String} {x : List Command × Scope} (h : s.dropObject kind name quiet notes = .ok x) : x.2.keys = s.keys := by
  rw [(dropObject_ok h).1]

theorem filesOf_keys {c : RawFiles} {x : List Command × Scope} (h : s.filesOf c = .ok x) : x.2.keys = s.keys := by
  unfold Scope.filesOf at h
  dsimp only at h
  split at h
  · cases h
  replace h := (withReasons_ok.1 h).2
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem modelOf_keys {c : RawModel} {x : List Command × Scope} (h : s.modelOf c = .ok x) : x.2.keys = s.keys := by
  unfold Scope.modelOf at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem functionOf_keys {f : RawFunction} : Yields (fun r => r.2.keys = s.keys) (s.functionOf f) := by
  have hr : ∀ {α : Type} {r : ReadRefusal} {k : α → V (List Command × Scope)}, Yields (fun r => r.2.keys = s.keys) ((refuse r : V α) >>= k) := fun _ h => by cases h
  unfold Scope.functionOf notCovered
  dsimp only
  repeat' first
    | with_reducible refine yields_ite (fun _ => ?_) fun _ => ?_
    | with_reducible exact hr
    | with_reducible refine yields_bind fun _ _ => ?_
    | split
  all_goals
    intro y hy
    cases hy
  all_goals rfl

/-- A CREATE TABLE IF NOT EXISTS that is known to do nothing, or that only fills the gap of a first run, leaves the keys as they were. -/
theorem create_keys {c : RawTable} {place : Option String} {joined : List (Col × String)} {x : List Command × Scope} (h : (RawStmt.create c).commands s place joined = .ok x) :
    (c.1.1.2.2.2 = "CREATE_IF_NOT_EXISTS" ∧ x.2.keys = s.keys) ∨ x.2.keys = s.madeKeys c := by
  unfold RawStmt.commands at h
  dsimp only at h
  split at h
  · rename_i hi
    have := passOver_keys h
    exact .inl ⟨Scope.idle_mode hi, this⟩
  split at h
  · rename_i hi
    obtain ⟨-, -, _, e, -⟩ := Scope.beginOf_ok h
    exact .inl ⟨Scope.opens_mode hi, by rw [e]⟩
  obtain ⟨y, -, rfl⟩ := map_ok.1 h
  exact .inr rfl

/-- 題名: 文が消しえないキーは、文の後にも、在ると分かっているままである

文が何を消しうるかは、解析器の答えだけから言う（`RawStmt.MayEnd`）。

変数:
* `s` — 文の前に見えるもの
* `r` — 解析器の答えを読んだ文
* `x` — 文がすることと、文の後に見えるもの
* `known` — 最初の文の前から在りうるキー
* `t` — テーブル
* `k` — キー -/
theorem commands_kept {r : RawStmt} {place : Option String} {joined : List (Col × String)} {x : List Command × Scope} (h : r.commands s place joined = .ok x) (hs : s.Stands t k)
    (hk : k ∈ keysOf known true t [] [] s.keys) (hn : ¬ r.MayEnd t k) : k ∈ keysOf known true t [] [] x.2.keys := by
  have same (e : x.2.keys = s.keys) : k ∈ keysOf known true t [] [] x.2.keys := e ▸ hk
  have relies {u cs} : (s.relies u cs).keys = s.keys := by unfold Scope.relies; split <;> rfl
  cases r with
  | query => cases h; exact hk
  | insert =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    dsimp only at h
    obtain ⟨_, h⟩ := refuse_passed h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.1 h; cases h; exact same relies
    · obtain ⟨_, _, h⟩ := bind_ok.1 h; cases h; exact same relies
    · cases h
  | update =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;> (cases h; exact same relies)
  | delete =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;> (cases h; exact hk)
  | merge =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    cases h; exact same relies
  | truncate =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    cases h; exact hk
  | create c =>
    rcases create_keys h with ⟨-, e⟩ | e
    · exact same e
    rw [e]
    have written : ∀ y ∈ (c.1.2.2.2.1.toList.map fun p => (pathName c.1.1.2.1, KeyFact.key none (some p.2.2.2.2))), y.2 = .unsure ∨ ∃ cs, y.2 = .key none (some cs) := fun y hy => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact .inr ⟨_, rfl⟩
    have sparesW : ∀ y ∈ (c.1.2.2.2.1.toList.map fun p => (pathName c.1.1.2.1, KeyFact.key none (some p.2.2.2.2))), KeyFact.Spares t k y := fun y hy => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact spares_key
    unfold Scope.madeKeys
    dsimp only
    split
    · exact keysOf_cons hk spares_unsure
    split
    · refine keysOf_append (fun y hy => ?_) hk
      split at hy
      · cases hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inl rfl
        · exact written y hy
    split
    · exact keysOf_cons (keysOf_prepend hk sparesW) spares_unsure
    · rename_i h1 h2
      have hne : pathName c.1.1.2.1 ≠ t ∧ ∀ r, k.refers = some r → r.1 ≠ pathName c.1.1.2.1 := by
        by_cases hm : c.1.1.2.2.2 = "CREATE_IF_NOT_EXISTS"
        · have hl : s.lacks (pathName c.1.1.2.1) = true := by simpa [hm] using h2
          exact ⟨fun e => (by have := hs.1; rw [← e, hl] at this; cases this), fun r hr e => (by have := hs.2 r hr; rw [e, hl] at this; cases this)⟩
        · exact ⟨fun e => hn (.create hm (.inl e)), fun r hr e => hn (.create hm (.inr ⟨r, hr, e⟩))⟩
      refine keysOf_prepend (xs := _ ++ _) (l := _ :: _) (keysOf_cons hk (spares_made hne.1 hne.2)) fun y hy => ?_
      rcases List.mem_append.1 hy with hy | hy
      · split at hy
        · obtain ⟨_, -, hy⟩ := List.mem_flatMap.1 hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          exact spares_made (by rcases hy with rfl | rfl <;> exact hne.1) (by rcases hy with rfl | rfl <;> exact hne.2)
        · cases hy
      · exact sparesW y hy
  | function =>
    exact same (functionOf_keys _ h)
  | drop o q path m =>
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · exact same (dropObject_keys h)
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    exact keysOf_cons hk (spares_made (fun e => hn (.drop (.inl e))) fun r hr e => hn (.drop (.inr ⟨r, hr, e⟩)))
  | assert => cases h; exact hk
  | access g a =>
    obtain ⟨roles, object, path, who⟩ := a
    unfold RawStmt.commands at h
    cases g with
    | true => cases h
    | false =>
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      exact same (passOver_keys h)
  | alter v a =>
    obtain ⟨path, actions, quiet⟩ := a
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · exact rekeyed_kept (setOptions_keys h) hk fun a ha hm => hn (.alter ha hm)
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨y, h1, rfl⟩ := map_ok.1 h
    dsimp only
    unfold Scope.alterOf at h1
    split at h1
    · split at h1 <;> cases h1
      exact hk
    · obtain ⟨l, h2, h1⟩ := bind_ok.1 h1
      obtain ⟨_, -, h2⟩ := bind_ok.1 h2
      obtain ⟨_, h1⟩ := refuse_passed h1
      obtain ⟨_, _, h1⟩ := bind_ok.1 h1
      dsimp only at h1
      obtain ⟨_, h1⟩ := refuse_passed h1
      cases h1
      exact keptSteps_kept h2 hk
  | options path os quiet => exact rekeyed_kept (setOptions_keys h) hk fun a ha hm => by cases List.mem_singleton.1 ha; cases hm
  | index =>
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · cases h
    · exact same (passOver_keys h)
  | unstored c => cases c with
    | files => exact same (filesOf_keys h)
    | model => exact same (modelOf_keys h)
  | aside => exact same (by rw [asideOf_ok h])

theorem combined_keys {as : List RawAction} (h : combined as = true) {q r tb} (ha : RawAction.addKey q r tb ∈ as) : as.all (·.only?.isSome) = true := by
  have key {p : RawAction → Bool} (hp : p (.addKey q r tb) = false) (h : as.all p = true) : False := by
    rw [List.all_eq_true] at h; exact absurd (h _ ha) (by rw [hp]; exact Bool.false_ne_true)
  unfold combined at h
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h.2 with ((((h | h) | h) | h) | h) | h
  · cases as with
    | nil => cases ha
    | cons b l =>
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by have := of_decide_eq_true h; rw [List.length_cons] at this; omega)
      subst hl
      rw [← List.mem_singleton.1 ha]
      rfl
  · exact (key (p := (·.isRename)) rfl h).elim
  · exact (key (p := (·.isAdd)) rfl h).elim
  · exact (key (p := (·.isDrop)) rfl h).elim
  · exact (key (p := (·.annotates)) rfl h).elim
  · rw [List.all_eq_true] at h
    refine List.all_eq_true.2 fun a hm => ?_
    have := h a hm
    cases a <;> first | rfl | cases this

/-- The facts of the list that add a key come from the statements that name it. -/
def NewNamed (ns : Option String → Prop) (ks ks' : List (String × KeyFact)) : Prop := ∀ u n cs, (u, KeyFact.key n (some cs)) ∈ ks' → (u, KeyFact.key n (some cs)) ∈ ks ∨ ns n

theorem NewNamed.refl {ns : Option String → Prop} : NewNamed ns ks ks := fun _ _ _ h => .inl h

theorem NewNamed.trans {ns : Option String → Prop} {a b c : List (String × KeyFact)} (h : NewNamed ns a b) (h' : NewNamed ns b c) : NewNamed ns a c :=
  fun u n cs hm => (h' u n cs hm).elim (h u n cs) .inr

theorem NewNamed.cons {ns : Option String → Prop} {x : String × KeyFact} (hx : ∀ n cs, x.2 = .key n (some cs) → ns n) : NewNamed ns ks (x :: ks) := fun u n cs hm => by
  rcases List.mem_cons.1 hm with e | hm
  · exact .inr (hx n cs (by rw [← e]))
  · exact .inl hm

theorem keyStep_named {a : RawAction} (h : keyStep name cols seen ks a = .ok ks') : NewNamed a.Names ks ks' := by
  have one {q n cs what l} {ns : Option String → Prop} (hn : ns n) (h : keyStep.step name q ks n cs what = .ok l) : NewNamed ns ks l := by
    rcases stepped h with ⟨rfl, -⟩ | rfl
    · exact .refl
    · exact .cons fun _ _ e => by cases e; exact hn
  unfold keyStep at h
  split at h
  · split at h
    · cases h
    split at h
    · split at h
      · cases h
      · exact one .primary h
    · dsimp only at h
      split at h
      · cases h
      · obtain ⟨l, h1, rfl⟩ := owed_ok h
        refine NewNamed.trans ?_ (.cons fun _ _ e => by cases e)
        rcases h1 with ⟨e', rfl⟩ | ⟨-, h1⟩
        · exact .cons fun _ _ e => by cases e; rw [← e']; exact .foreign
        · exact one .foreign h1
  · dsimp only at h
    split at h
    · cases h; exact .cons fun _ _ e => by cases e
    · cases h
  · cases h; exact .refl

theorem keySteps_named {ns : Option String → Prop} : ∀ {as : List RawAction} {ks ks' : List (String × KeyFact)}, as.foldlM (keyStep name cols seen) ks = .ok ks' → (∀ a ∈ as, ∀ n, a.Names n → ns n) → NewNamed ns ks ks'
  | [], _, _, h, _ => by cases h; exact .refl
  | a :: as, ks, ks', h, hn => by
    rw [List.foldlM_cons] at h
    obtain ⟨l, h1, h2⟩ := bind_ok.1 h
    exact NewNamed.trans (fun u n cs hm => (keyStep_named h1 u n cs hm).imp_right (hn a List.mem_cons_self n)) (keySteps_named h2 fun b hb => hn b (List.mem_cons_of_mem _ hb))

theorem rekeyed_named {ns : Option String → Prop} {view gone : Bool} {actions : List RawAction} (h : s.rekeyed view gone name actions = .ok ks') (hn : ∀ a ∈ actions, ∀ n, a.Names n → ns n) : NewNamed ns s.keys ks' := by
  unfold Scope.rekeyed at h
  split at h
  · cases h; exact .refl
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · exact keySteps_named h hn

theorem keptSteps_named {ns : Option String → Prop} : ∀ {as : List RawAction} {ks ks' : List (String × KeyFact)}, as.foldlM (keptKeys name) ks = .ok ks' → NewNamed ns ks ks'
  | [], _, _, h => by cases h; exact .refl
  | a :: as, ks, ks', h => by
    rw [List.foldlM_cons] at h
    obtain ⟨l, h1, h2⟩ := bind_ok.1 h
    refine NewNamed.trans ?_ (keptSteps_named h2)
    unfold keptKeys at h1
    split at h1
    · cases h1; exact .refl
    · split at h1
      · cases h1
      · cases h1
        split
        · exact .refl
        · exact .cons fun _ _ e => by cases e

/-- 題名: 文が宣言するキーは、文の後に、在ると分かっている

文が宣言するキーは、解析器の答えだけから言う（`RawStmt.Adds`）。IF NOT EXISTS と書かれた文では、前の文が、同じ名前のキーを加えていないとする。

変数:
* `s` — 文の前に見えるもの
* `r` — 解析器の答えを読んだ文
* `x` — 文がすることと、文の後に見えるもの
* `known` — 最初の文の前から在りうるキー
* `q` — IF NOT EXISTS と書かれていること
* `t` — テーブル
* `k` — キー -/
theorem commands_added {r : RawStmt} {place : Option String} {joined : List (Col × String)} {x : List Command × Scope} {q : Bool} (h : r.commands s place joined = .ok x) (hg : t ∉ s.given)
    (ha : r.Adds s.typesOf? q t k) (hq : q = true → ∀ u cs, (u, KeyFact.key k.name (some cs)) ∉ s.keys) : k ∈ keysOf known true t [] [] x.2.keys := by
  cases ha with
  | @alter v path xs ys q r tb quiet _ hr hy hx =>
    have hm : RawAction.addKey q r tb ∈ xs ++ .addKey q r tb :: ys := List.mem_append_right _ List.mem_cons_self
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · have hre := setOptions_keys h
      unfold Scope.setOptions at h
      dsimp only at h
      split at h
      · cases h
      have hn := (withReasons_ok.1 h).1
      simp only [List.append_eq_nil_iff] at hn
      have hadj : (xs ++ RawAction.addKey q r tb :: ys).any (·.adjusts) = true := List.any_eq_true.2 ⟨_, hm, rfl⟩
      have hany : (xs ++ RawAction.addKey q r tb :: ys).any (·.keys) = true := List.any_eq_true.2 ⟨_, hm, rfl⟩
      have hv : (quiet.getD false && !v) = false := by
        have h2 := hn.1.1.1.1.2
        rw [hadj, Bool.and_true] at h2
        cases e : quiet.getD false && !v with
        | false => rfl
        | true => rw [e] at h2; cases h2
      unfold Scope.rekeyed at hre
      rw [hv, hany] at hre
      simp only [Bool.not_true, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hre
      split at hre
      · cases hre
      split at hre
      · cases hre
      split at hre
      · cases hre
      rw [List.foldlM_append] at hre
      obtain ⟨l, h1, h2⟩ := bind_ok.1 hre
      rw [List.foldlM_cons] at h2
      obtain ⟨l', h2, h3⟩ := bind_ok.1 h2
      refine keySteps_kept h3 ?_ hy
      refine (keyStep_added h2 hr).resolve_right fun ⟨e, h4⟩ => ?_
      obtain ⟨u, cs, h5⟩ := hasKey_from h4
      rcases keySteps_named (ns := fun n => ∃ a ∈ xs, a.Names n) h1 (fun a ha n hn => ⟨a, ha, hn⟩) u _ cs h5 with h6 | ⟨a, h6, h7⟩
      · exact hq e u cs h6
      · exact hx e a h6 h7
    · rename_i hall
      split at h
      · cases h
      split at h
      · cases h
      obtain ⟨y, h1, rfl⟩ := map_ok.1 h
      unfold Scope.alterOf at h1
      split at h1
      · split at h1
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          exact absurd (combined_keys hc.1.2 hm) hall
        · cases h1
      · obtain ⟨_, -, h1⟩ := bind_ok.1 h1
        obtain ⟨hc, -⟩ := refuse_passed h1
        exact absurd (combined_keys (by simpa using hc) hm) hall
  | @create c p hc hp =>
    rw [(create_keys h).resolve_left fun e => hc e.1]
    have hk : (c.1.1.2.2.2 == "CREATE_IF_NOT_EXISTS") = false := by simpa using hc
    unfold Scope.madeKeys
    dsimp only
    rw [ite_eq_right (by simpa using hg), hk]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hp, Option.toList_some, List.map_cons, List.map_nil, List.append_assoc]
    refine keysOf_prepend ?_ fun y hy => ?_
    · show _ ∈ keysOf known true _ [] [] ((_, .key none (some _)) :: _)
      unfold keysOf
      simp
    · split at hy
      · obtain ⟨_, -, hy⟩ := List.mem_flatMap.1 hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact spares_refers
        · exact spares_key
      · cases hy

theorem commands_taken {r : RawStmt} {place : Option String} {joined : List (Col × String)} {x : List Command × Scope} {from_ : String} (h : r.commands s place joined = .ok x) (hg : t ∉ s.given)
    (ha : r.Takes t from_) (hk : k ∈ keysOf known true from_ [] [] s.keys) (hr : ∀ r, k.refers = some r → r.1 ≠ t) : k ∈ keysOf known true t [] [] x.2.keys := by
  obtain ⟨c, rfl, hc, rfl, hs⟩ := ha
  rw [(create_keys h).resolve_left fun e => hc e.1]
  have hk' : (c.1.1.2.2.2 == "CREATE_IF_NOT_EXISTS") = false := by simpa using hc
  have hf : (c.2.1.1.isNone && c.2.1.2.isNone && (c.1.2.2.2.2.2.1.bind (·.1)).isNone) = false := by
    refine Bool.eq_false_iff.2 fun e => ?_
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at e
    unfold RawTable.source? at hs
    rw [e.1.1, e.1.2] at hs
    dsimp only [Option.or] at hs
    unfold likeWritten at hs
    split at hs
    · rename_i h1; rw [h1] at e; cases e.2
    · cases hs
  unfold Scope.madeKeys
  dsimp only
  rw [ite_eq_right (by simpa using hg), hk', hf, hs]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
  refine keysOf_prepend ?_ fun y hy => ?_
  · unfold keysOf
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact keysOf_widen hk List.not_mem_nil fun r hr' => by simpa [KeyFact.ends] using hr r hr'
  · rcases List.mem_append.1 hy with hy | hy
    · split at hy
      · obtain ⟨_, -, hy⟩ := List.mem_flatMap.1 hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact spares_refers
        · exact spares_key
      · cases hy
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact spares_key

/-! ## Which keys a statement can name -/

theorem commands_name_keys {r : RawStmt} {place : Option String} {joined : List (Col × String)} {x : List Command × Scope} (h : r.commands s place joined = .ok x) : NewNamed r.Names s.keys x.2.keys := by
  have same (e : x.2.keys = s.keys) : NewNamed r.Names s.keys x.2.keys := e ▸ .refl
  have relies {u cs} : (s.relies u cs).keys = s.keys := by unfold Scope.relies; split <;> rfl
  cases r with
  | query => cases h; exact .refl
  | insert =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    dsimp only at h
    obtain ⟨_, h⟩ := refuse_passed h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok.1 h; cases h; exact same relies
    · obtain ⟨_, _, h⟩ := bind_ok.1 h; cases h; exact same relies
    · cases h
  | update =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;> (cases h; exact same relies)
  | delete =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h <;> (cases h; exact .refl)
  | merge =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    cases h; exact same relies
  | truncate =>
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    cases h; exact .refl
  | create c =>
    rcases create_keys h with ⟨-, e⟩ | e
    · exact same e
    rw [e]
    show NewNamed _ s.keys (s.madeKeys c)
    have written : ∀ u n cs, (u, KeyFact.key n (some cs)) ∈ (c.1.2.2.2.1.toList.map fun p => (pathName c.1.1.2.1, KeyFact.key none (some p.2.2.2.2))) → (RawStmt.create c).Names n := fun u n cs hy => by
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hy
      cases e
      exact .create (Option.mem_toList.1 hp)
    intro u n cs hy
    unfold Scope.madeKeys at hy
    dsimp only at hy
    split at hy
    · rcases List.mem_cons.1 hy with e | hy
      · cases e
      · exact .inl hy
    split at hy
    · rcases List.mem_append.1 hy with hy | hy
      · exact .inl hy
      · split at hy
        · cases hy
        · rcases List.mem_cons.1 hy with e | hy
          · cases e
          · exact .inr (written u n cs hy)
    split at hy
    · rcases List.mem_cons.1 hy with e | hy
      · cases e
      · exact (List.mem_append.1 hy).elim (fun hy => .inr (written u n cs hy)) .inl
    · rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · split at hy
          · obtain ⟨_, -, hy⟩ := List.mem_flatMap.1 hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with e | e <;> cases e
            exact .inr .owed
          · cases hy
        · exact .inr (written u n cs hy)
      · rcases List.mem_cons.1 hy with e | hy
        · replace e := congrArg Prod.snd e
          dsimp only at e
          split at e
          · cases e
          · cases h1 : c.source? <;> rw [h1] at e <;> cases e
        · exact .inl hy
  | function =>
    exact same (functionOf_keys _ h)
  | drop o q path m =>
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · exact same (dropObject_keys h)
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    exact .cons fun _ _ e => by cases e
  | assert => cases h; exact .refl
  | access g a =>
    obtain ⟨roles, object, path, who⟩ := a
    unfold RawStmt.commands at h
    cases g with
    | true => cases h
    | false =>
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      exact same (passOver_keys h)
  | alter v a =>
    obtain ⟨path, actions, quiet⟩ := a
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · exact rekeyed_named (setOptions_keys h) fun a ha n hn => .alter ha hn
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨y, h1, rfl⟩ := map_ok.1 h
    dsimp only
    unfold Scope.alterOf at h1
    split at h1
    · split at h1 <;> cases h1
      exact .refl
    · obtain ⟨l, h2, h1⟩ := bind_ok.1 h1
      obtain ⟨_, -, h2⟩ := bind_ok.1 h2
      obtain ⟨_, h1⟩ := refuse_passed h1
      obtain ⟨_, _, h1⟩ := bind_ok.1 h1
      dsimp only at h1
      obtain ⟨_, h1⟩ := refuse_passed h1
      cases h1
      exact keptSteps_named h2
  | options path os quiet => exact rekeyed_named (setOptions_keys h) fun a ha n hn => by cases List.mem_singleton.1 ha; cases hn
  | index =>
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · cases h
    · exact same (passOver_keys h)
  | unstored c => cases c with
    | files => exact same (filesOf_keys h)
    | model => exact same (modelOf_keys h)
  | aside => exact same (by rw [asideOf_ok h])

/-! ## One item of a script -/

/-- 意味: スクリプトの文 `it` への解析器の答え `m` を読むと、文 `r` であること。文として読まないもの（DECLARE、SET、契約の述べる処理など）には、無い。 -/
def Script.Item.Writes (env : Env) (s : Scope) (it : Script.Item) (m : Msg) (r : RawStmt) : Prop :=
  ∃ ddl joined, it.kind = .statement ddl ∧ it.raw env s m = .ok (r, joined)

theorem unzoned_keys (s : Scope) : s.unzoned.keys = s.keys := by unfold Scope.unzoned; split <;> rfl

theorem setOf_keys {declared : Bool} {names : List String} {q : Stmt} {x : List Original × Scope} (h : s.setOf declared names q = .ok x) : x.2.keys = s.keys := by
  unfold Scope.setOf at h
  dsimp only at h
  obtain ⟨_, h⟩ := refuse_passed h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  split at h
  · cases h
  obtain ⟨_, h⟩ := refuse_passed h
  split at h
  · cases h
  cases h
  dsimp only
  split <;> rfl

/-- A call of a function that a contract describes in place of its code, and the words of an ASSERT, change nothing of a statement that makes a table or a key. -/
theorem coded_or {env : Env} {node : String} {r : RawStmt} : (r.coded env node = r) ∨ ((∃ f, r = .function f) ∧ ∃ f, r.coded env node = .function f) := by
  cases r with
  | function f =>
    refine .inr ⟨⟨_, rfl⟩, ?_⟩
    unfold RawStmt.coded
    dsimp only
    repeat' split
    all_goals exact ⟨_, rfl⟩
  | _ => exact .inl rfl

theorem function_keys {f} {place : Option String} {joined : List (Col × String)} {x : List Command × Scope} (h : (RawStmt.function f).commands s place joined = .ok x) : x.2.keys = s.keys :=
  functionOf_keys _ h

/-- 意味: 文を読んだ後の、キーについての事実は、読んだ文を実行した後のものか、文の前のままである。関数を定義する文では、前のままである。 -/
theorem item_keysLeft {env : Env} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    (∀ r, it.Writes env s m r → (∃ joined y, r.commands s it.place joined = .ok y ∧ x.2.keys = y.2.keys) ∨ ((∃ f, r = .function f) ∧ x.2.keys = s.keys)) ∧ ((∀ r, ¬ it.Writes env s m r) → x.2.keys = s.keys) := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  dsimp only
  rw [unzoned_keys]
  have h := p.steps
  obtain ⟨w, hw⟩ : ∃ w : List Original × Scope, w = (raw, z.2) := ⟨_, rfl⟩
  have hz : z.2 = w.2 := by rw [hw]
  rw [← hw] at h
  rw [hz]
  have told {r : RawStmt} {joined y} (h1 : ((r.coded env s.target).told it.guesses).commands s it.place joined = .ok y) : (∃ y', r.commands s it.place joined = .ok y' ∧ y.2.keys = y'.2.keys) ∨ ((∃ f, r = .function f) ∧ y.2.keys = s.keys) := by
    obtain ⟨cs, h2, -⟩ := told_commands h1
    rcases coded_or (env := env) (node := s.target) (r := r) with e | ⟨⟨f, rfl⟩, g, e⟩
    · rw [e] at h2; exact .inl ⟨_, h2, rfl⟩
    · rw [e] at h2; exact .inr ⟨⟨f, rfl⟩, (functionOf_keys _ h2 : _)⟩
  have stays (hk : ∀ ddl, it.kind ≠ .statement ddl) (e : w.2.keys = s.keys) :
      (∀ r, it.Writes env s m r → (∃ joined y, r.commands s it.place joined = .ok y ∧ w.2.keys = y.2.keys) ∨ ((∃ f, r = .function f) ∧ w.2.keys = s.keys)) ∧ ((∀ r, ¬ it.Writes env s m r) → w.2.keys = s.keys) :=
    ⟨fun _ ⟨ddl, _, h, _⟩ => absurd h (hk ddl), fun _ => e⟩
  unfold Script.Item.steps at h
  dsimp only at h
  split at h <;> rename_i hk
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    split at h
    · exact setOf_keys h
    · cases h
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    cases h; dsimp only; split <;> rfl
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    cases h; rfl
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    cases h; rfl
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨_, _, _, _, _, rfl⟩ := await_ok h1
    rfl
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    split at h <;> (obtain ⟨_, _, h⟩ := bind_ok.1 h; cases h; rfl)
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    cases h; exact unzoned_keys _
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    cases h
  · obtain ⟨⟨r, joined⟩, h0, h⟩ := bind_ok.1 h
    obtain ⟨y, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    refine ⟨fun r' ⟨_, joined', _, h2⟩ => ?_, fun hn => absurd ⟨_, joined, hk, h0⟩ (hn r)⟩
    cases h0.symm.trans h2
    have e : w.2.keys = y.2.keys := congrArg (fun q : List Original × Scope => q.2.keys) (Except.ok.inj h).symm
    rw [e]
    exact (told h1).imp_left fun ⟨y', h3, h4⟩ => ⟨joined, y', h3, h4⟩
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_keys h
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_keys h
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    exact setOf_keys h
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h
    split at h
    · exact setOf_keys h
    · cases h
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    obtain ⟨⟨r, joined⟩, _, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, _, _, hn, e⟩ := refilled_from h1
    cases h
    dsimp only
    rw [e]
  · refine stays (fun _ e => by rw [hk] at e; cases e) ?_
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    split at h
    · cases h; rfl
    · cases h

end Flowtract.GoogleSql.Tree

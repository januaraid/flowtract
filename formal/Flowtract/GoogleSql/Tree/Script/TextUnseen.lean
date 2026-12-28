import Flowtract.GoogleSql.Tree.Script.Ended
import Flowtract.GoogleSql.Tree.Script.Hidden

/-!
# Flowtract.GoogleSql.Tree.Script.TextUnseen — no text that is run sees a variable that was declared before it

`text_hides` says that the statements written for a text see none of the variables the cutting keeps in mind. Here: the cutting keeps every variable in mind that a statement before it declared (`Cutting.Had`),
through branches, rounds, blocks, calls and the ends of calls. A variable is either among the known ones or among the ended ones.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 変数 `n` が、いま宣言されているか、終わったものとして覚えられていること。 -/
def Cutting.Had (st : Cutting) (n : String) : Prop := n ∈ st.known.map (·.1) ∨ n ∈ st.ended

/-- 意味: 呼び出しの始まりに値を取っておいた変数が、どれも、呼び出しの前に宣言されていた変数であること。 -/
def Cutting.Framed (st : Cutting) : Prop := ∀ f ∈ st.frames, ∀ k ∈ f.2.2, variableKey k ∈ f.1.map (·.1)

variable {n : String}

theorem lower_lower (c : Char) : c.toLower.toLower = c.toLower := by
  unfold Char.toLower
  split
  · rename_i h
    rw [dite_eq_right]
    intro h'
    have h1 := UInt32.le_iff_toNat_le.1 h.1
    have h2 := UInt32.le_iff_toNat_le.1 h.2
    have h3 := UInt32.le_iff_toNat_le.1 h'.2
    simp only [UInt32.toNat_add, show ('A'.val).toNat = 65 from rfl, show ('Z'.val).toNat = 90 from rfl, show ('a'.val - 'A'.val).toNat = 32 from rfl] at h1 h2 h3
    omega
  · rfl

theorem variableKey_key (n : String) : variableKey (variableKey n) = variableKey n := by
  unfold variableKey
  rw [String.map_map]
  congr 1
  funext c
  exact lower_lower c

theorem lookup_none {known : Declared} (h : n ∉ known.map (·.1)) : known.lookup n = none :=
  List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2 fun e => h (List.mem_map.2 ⟨p, hp, e.symm⟩)

theorem had_without {known : Declared} {names : List String} (h : n ∈ known.map (·.1)) (hn : n ∉ names) : n ∈ (known.without names).map (·.1) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simpa using hn⟩, rfl⟩

theorem Cutting.Had.typed {st st' : Cutting} (he : st'.ended = st.ended) {known : Declared} (h : n ∈ known.map (·.1) ∨ n ∈ st.ended) : (st'.typed known).Had n := by
  by_cases hk : n ∈ known.map (·.1)
  · exact .inl hk
  · exact .inr (List.mem_filter.2 ⟨he ▸ h.resolve_left hk, by simp [lookup_none hk]⟩)

theorem Cutting.Had.closed {st : Cutting} (h : st.Had n) (names : List String) : (st.close names).Had n := by
  by_cases e : n ∈ names.map variableKey
  · exact .inr (List.mem_append_left _ e)
  · exact h.imp (had_without · e) (List.mem_append_right _)

theorem after_frames {st : Cutting} {sql : String} {gate : Option Nat} {s : Shape} : (st.after sql gate s).frames = st.frames := by
  have value : ∀ {names v}, (st.value sql gate names v).frames = st.frames := by
    intro names v
    unfold Cutting.value Cutting.learn
    split
    · dsimp only; split <;> rfl
    · rfl
    · rfl
  have row : ∀ {names v}, (st.row sql gate names v).frames = st.frames := by
    intro names v
    unfold Cutting.row
    split <;> rfl
  unfold Cutting.after
  split <;> first | exact value | exact row | rfl

/-! ## What a statement declares is known behind it -/

theorem own_key {p n : String} (hp : p ∈ ["flowtract_if_", "flowtract_case_", "flowtract_using_", "flowtract_arg_", "flowtract_into_", "flowtract_saved_"]) (h : p.toList.isPrefixOf n.toList = true) :
    Dynamic.isOwn (variableKey n) = true := by
  refine Dynamic.isOwn_of hp ?_
  obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 h
  have e : p.toList.map Char.toLower = p.toList := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine List.isPrefixOf_iff_prefix.2 ⟨r.map Char.toLower, ?_⟩
  unfold variableKey
  rw [String.toList_map, ← hr, List.map_append, e]

theorem own_arg (s : String) : Dynamic.isOwn (variableKey ("flowtract_arg_" ++ s)) = true :=
  own_key (p := "flowtract_arg_") (by simp) (List.isPrefixOf_iff_prefix.2 ⟨s.toList, (String.toList_append ..).symm⟩)

theorem declares_iff {names : List String} {b : Bool} : (ItemKind.declare names b).declares n = true ↔ n ∈ names.map variableKey := by simp [ItemKind.declares]

theorem withOwn_names {known known' : Declared} {name : String} {t : Option String} (h : known.withOwn name t = .ok known') : known'.map (·.1) = variableKey name :: known.map (·.1) := by
  unfold Declared.withOwn at h
  split at h <;> cases h; rfl

theorem itemOf_declared {sql whole : String} {known : Declared} {s : Shape} {x : ItemKind × String × Declared} (h : itemOf sql whole known s = .ok x) (hn : n ∈ known.map (·.1) ∨ x.1.declares n = true) :
    n ∈ x.2.2.map (·.1) := by
  have own : ∀ {name : String} {b : Bool} {k' : Declared} {t}, known.withOwn name t = .ok k' → n ∈ known.map (·.1) ∨ (ItemKind.declare [name] b).declares n = true → n ∈ k'.map (·.1) := fun h1 h => by
    rw [withOwn_names h1]
    exact h.elim (List.mem_cons_of_mem _) fun h => by obtain ⟨_, h2, rfl⟩ := List.mem_map.1 (declares_iff.1 h); cases List.mem_singleton.1 h2; exact List.mem_cons_self
  have named : ∀ {names : List String} {b : Bool} {t : Option String}, n ∈ known.map (·.1) ∨ (ItemKind.declare names b).declares n = true → n ∈ (((names.map variableKey).map (·, t)) ++ known : Declared).map (·.1) := fun h => by
    rw [List.map_append, List.map_map]
    exact h.elim (List.mem_append_right _) fun h => List.mem_append_left _ (by simpa [Function.comp_def] using declares_iff.1 h)
  have less : ∀ {k : ItemKind}, k.declares n = false → n ∈ known.map (·.1) ∨ k.declares n = true → n ∈ known.map (·.1) := fun h1 h => h.resolve_right (by simp [h1])
  unfold itemOf at h
  split at h
  all_goals try (cases h; done)
  all_goals try (cases h; exact less rfl hn)
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    exact less (by dsimp only; unfold zoneItem; split <;> rfl) hn
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨k', h1, h⟩ := bind_ok.1 h
    cases h
    exact own h1 hn
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨k', h1, h⟩ := bind_ok.1 h
    cases h
    exact own h1 hn
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        split at h <;>
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h
          exact named hn
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h
        exact named hn
  · split at h
    · cases h
    · obtain ⟨_, -, h⟩ := bind_ok.1 h; obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact less rfl hn
  · split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        split at h
        · cases h; exact less rfl hn
        · split at h
          · obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact less rfl hn
          · cases h; exact less rfl hn

theorem item_declared {sql whole : String} {known : Declared} {c : Cut} {x : ItemKind × String × Declared} (h : c.item sql whole known = .ok x) (hn : n ∈ known.map (·.1) ∨ x.1.declares n = true) :
    n ∈ x.2.2.map (·.1) := by
  have own : ∀ {name : String} {b : Bool} {k' : Declared} {t}, known.withOwn name t = .ok k' → n ∈ known.map (·.1) ∨ (ItemKind.declare [name] b).declares n = true → n ∈ k'.map (·.1) := fun h1 h => by
    rw [withOwn_names h1]
    exact h.elim (List.mem_cons_of_mem _) fun h => by obtain ⟨_, h2, rfl⟩ := List.mem_map.1 (declares_iff.1 h); cases List.mem_singleton.1 h2; exact List.mem_cons_self
  have less : ∀ {k : ItemKind}, k.declares n = false → n ∈ known.map (·.1) ∨ k.declares n = true → n ∈ known.map (·.1) := fun h1 h => h.resolve_right (by simp [h1])
  unfold Cut.item at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h
  · exact itemOf_declared h hn
  · cases h; exact less rfl hn
  · cases h; exact less rfl hn
  · obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact less rfl hn
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    exact own h1 hn
  · obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    exact own h1 hn

theorem holders_names {hides : List String} {base : String} : ∀ {es : List String} {i : Nat} {known : Declared} {r : List Piece × Declared},
    holders hides base i known es = .ok r → n ∈ known.map (·.1) ∨ (∃ p ∈ r.1, p.kind.declares n = true) → n ∈ r.2.map (·.1)
  | [], _, _, _, h, hn => by cases h; exact hn.elim id fun ⟨_, h, _⟩ => nomatch h
  | e :: es, i, known, r, h, hn => by
    unfold holders at h
    obtain ⟨k', h1, h⟩ := bind_ok.1 h
    obtain ⟨r', h2, h⟩ := bind_ok.1 h
    cases h
    show n ∈ r'.2.map (·.1)
    refine holders_names h2 ?_
    rw [withOwn_names h1]
    rcases hn with hn | ⟨p, hp, hd⟩
    · exact .inl (List.mem_cons_of_mem _ hn)
    · rcases List.mem_cons.1 hp with rfl | hp
      · obtain ⟨_, h3, rfl⟩ := List.mem_map.1 (declares_iff.1 hd); cases List.mem_singleton.1 h3; exact .inl List.mem_cons_self
      · exact .inr ⟨p, hp, hd⟩

theorem paramPieces_names {sql : String} {kept : List String} {d : Nat} (ho : Dynamic.isOwn n = false) : ∀ {ps : List (ProcParam × String)} {hides : List String} {known : Declared} {r : List Piece × Declared},
    paramPieces sql kept d hides known ps = .ok r → n ∈ known.map (·.1) ∨ n ∈ ps.map (variableKey ·.1.name) ∨ (∃ p ∈ r.1, p.kind.declares n = true) → n ∈ r.2.map (·.1)
  | [], _, _, _, h, hn => by cases h; exact hn.elim id fun h => h.elim (fun h => nomatch h) fun ⟨_, h, _⟩ => nomatch h
  | (p, e) :: ps, hides, known, r, h, hn => by
    unfold paramPieces at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨t, -, h⟩ := bind_ok.1 h
      obtain ⟨r', h2, h⟩ := bind_ok.1 h
      cases h
      show n ∈ r'.2.map (·.1)
      refine paramPieces_names ho h2 ?_
      rcases hn with hn | hn | ⟨q, hq, hd⟩
      · exact .inl (List.mem_cons_of_mem _ hn)
      · rcases List.mem_cons.1 hn with rfl | hn
        · exact .inl List.mem_cons_self
        · exact .inr (.inl hn)
      · rcases List.mem_cons.1 hq with rfl | hq
        · obtain ⟨m, h3, rfl⟩ := List.mem_map.1 (declares_iff.1 hd)
          cases List.mem_singleton.1 h3
          by_cases hk : kept.contains (variableKey p.name) = true
          · rw [ite_eq_left hk] at ho
            rw [show givenName d ps.length = "flowtract_arg_" ++ ("given_" ++ toString d ++ "_" ++ toString ps.length) by simp only [givenName, ← String.append_assoc]; rfl, own_arg] at ho
            cases ho
          · rw [ite_eq_right hk]; exact .inl List.mem_cons_self
        · exact .inr (.inr ⟨q, hq, hd⟩)

theorem call_names_key {c : ProcCall} {known : Declared} {k : String} (hk : k ∈ c.kept known) :
    variableKey k = k ∧ k ∈ known.map (·.1) := by
  refine ⟨?_, kept_known hk⟩
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 (List.mem_filter.1 hk).2)
  exact variableKey_key m

theorem renewed_names {kept hides : List String} {d : Nat} : ∀ {ps : List (ProcParam × String)}, ∀ p ∈ renewedPieces kept d hides ps, p.kind.declares n = true → n ∈ ps.map (variableKey ·.1.name)
  | [], _, h, _ => by cases h
  | (q, _) :: ps, p, h, hd => by
    unfold renewedPieces at h
    rcases List.mem_append.1 h with h | h
    · split at h
      · cases List.mem_singleton.1 h
        obtain ⟨m, h3, rfl⟩ := List.mem_map.1 (declares_iff.1 hd)
        cases List.mem_singleton.1 h3
        exact List.mem_cons_self
      · cases h
    · exact List.mem_cons_of_mem _ (renewed_names p h hd)

theorem keep_own {d : Nat} {hides kept : List String} {ps : List Piece} (h : keepPieces d hides kept = .ok ps) (ho : Dynamic.isOwn n = false) : ∀ p ∈ ps, p.kind.declares n = false := by
  intro p hp
  obtain ⟨x, -, e⟩ := mapV_from h p hp
  obtain ⟨_, _, rfl⟩ := map_ok.1 e
  refine Bool.eq_false_iff.2 fun hd => ?_
  · obtain ⟨m, h3, rfl⟩ := List.mem_map.1 (declares_iff.1 hd)
    cases List.mem_singleton.1 h3
    rw [show keptName d x.2 = "flowtract_arg_" ++ ("kept_" ++ toString d ++ "_" ++ toString x.2) by simp only [keptName, ← String.append_assoc]; rfl, own_arg] at ho
    cases ho

/-- 意味: 1 つの部分から作った文 `ps` の後の `st` に、前から覚えられていた変数も、`ps` が宣言した変数も、覚えられていて、取っておいた変数の並びも正しいこと。 -/
structure KeepsNames (st : Cutting) (ps : List Piece) (st' : Cutting) : Prop where
  framed : st'.Framed
  had : ∀ n, Dynamic.isOwn n = false → st.Had n ∨ (∃ p ∈ ps, p.kind.declares n = true) → st'.Had n

theorem into_declares {st : Cutting} {hides : List String} {start : Nat} {q : String} {names : List String} {ps : List Piece}
    (h : intoPieces st hides start q names = .ok ps) : ∀ p ∈ ps, ∀ n, p.kind.declares n = false := by
  unfold intoPieces at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h
  · cases h; intro p hp n; cases List.mem_singleton.1 hp; rfl
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    intro p hp n
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl

/-- What begins with the values of USING, or with the arguments of a processing, and declares nothing behind them. -/
theorem keeps_holders {hides : List String} {base : String} {es : List String} {st st' : Cutting} {r : List Piece × Declared} (h1 : holders hides base 0 st.known es = .ok r) (hf : st.Framed)
    {ps : List Piece} (hp : ∀ p ∈ ps, p ∈ r.1 ∨ ∀ n, p.kind.declares n = false) (a4 : st'.frames = st.frames) (a5 : st'.ended = st.ended) (a6 : st'.known = r.2) : KeepsNames st ps st' := by
  refine ⟨by unfold Cutting.Framed; rw [a4]; exact hf, fun n _ hn => ?_⟩
  unfold Cutting.Had
  rw [a5, a6]
  rcases hn with (hn | hn) | ⟨p, hq, hd⟩
  · exact .inl (holders_names h1 (.inl hn))
  · exact .inr hn
  · rcases hp p hq with h | h
    · exact .inl (holders_names h1 (.inr ⟨p, h, hd⟩))
    · simp [h] at hd

theorem textPieces_keeps {sql : String} {st : Cutting} {gate : Option Nat} {x : Execute} {e t : String} {y} (h : textPieces sql st gate x e t = .ok y) (hf : st.Framed) :
    KeepsNames st (y.1 :: y.2.1) y.2.2 := by
  unfold textPieces at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨vs, -, h⟩ := bind_ok.1 h
    obtain ⟨r, h1, h⟩ := bind_ok.1 h
    split at h
    · cases h
    · have all : ∀ {body : List Piece} {first last : Piece} {st' : Cutting}, (∀ n, first.kind.declares n = false) → (∀ n, last.kind.declares n = false) →
          (∀ p ∈ body, ∀ n, p.kind.declares n = false) → st'.frames = st.frames → st'.ended = st.ended → st'.known = r.2 → KeepsNames st (first :: (r.1 ++ body ++ [last])) st' := by
        intro body first last st' a1 a2 a3 a4 a5 a6
        refine keeps_holders h1 hf (fun p hp => ?_) a4 a5 a6
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | (hp | hp) | rfl
        · exact .inr a1
        · exact .inl hp
        · exact .inr (a3 p hp)
        · exact .inr a2
      have zone : ∀ {v n}, (zoneItem v).1.declares n = false := by intro v n; unfold zoneItem; split <;> rfl
      repeat' split at h
      all_goals
        obtain ⟨body, hb, h⟩ := bind_ok.1 h
        first
        | (cases hb; done)
        | (cases hb; cases h
           refine all (fun _ => rfl) (fun _ => rfl) (fun p hp n => ?_) rfl rfl rfl
           rcases List.mem_append.1 hp with hp | hp
           · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl
           · cases List.mem_singleton.1 hp; first | rfl | exact zone)
        | (cases h
           refine all (fun _ => rfl) (fun _ => rfl) (fun p hp n => ?_) rfl rfl rfl
           rcases List.mem_append.1 hp with hp | hp
           · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl
           · exact into_declares hb p hp n)

theorem Served.pieces_declares {s : Served} {what name q temp : String} {own : Bool} {hides : List String} {ps : List Piece × Piece} (h : s.pieces what name q temp own hides = .ok ps) :
    ∀ p ∈ ps.1 ++ [ps.2], ∀ n, p.kind.declares n = false := by
  unfold Served.pieces at h
  split at h
  · cases h; intro p hp n; cases List.mem_singleton.1 hp; rfl
  · split at h
    · cases h
    · obtain ⟨cs, -, rfl⟩ := map_ok.1 h
      dsimp only
      split <;> simp [ItemKind.declares]

theorem written_declares {what base : String} {args hides : List String} : ∀ {ts : List (String × Served)} {written : List String} {ps : List Piece × List Piece},
    writtenPieces what base args hides written ts = .ok ps → ∀ p ∈ ps.1 ++ ps.2, ∀ n, p.kind.declares n = false
  | [], _, _, h => by cases h; exact nofun
  | (t, s) :: ts, written, ps, h => by
    simp only [writtenPieces] at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, h2, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    intro p hp
    have ha := s.pieces_declares h2 p
    have hb := written_declares h1 p
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ha hb
    rcases hp with (hp | hp) | hp | hp
    · exact ha (.inl hp)
    · exact hb (.inl hp)
    · exact ha (.inr hp)
    · exact hb (.inr hp)

theorem effectPieces_keeps {served : List Served} {st : Cutting} {what statement : String} {args : List String} {v : Nat → Option String} {all : Option (List String)}
    {start : Nat} {y} (h : effectPieces served st what statement args v all start = .ok y) (hf : st.Framed) : ∀ first : Piece, (∀ n, first.kind.declares n = false) → KeepsNames st (first :: y.2.1) y.2.2 := by
  intro first hq
  unfold effectPieces at h
  split at h
  · cases h
  · dsimp only at h
    obtain ⟨r, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    split at h
    · cases h
    · obtain ⟨sets, h4, h⟩ := bind_ok.1 h
      obtain ⟨quiet, h5, h⟩ := bind_ok.1 h
      obtain ⟨writes, h6, h⟩ := bind_ok.1 h
      cases h
      refine keeps_holders h1 hf (fun p hp => ?_) rfl rfl rfl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | (((hp | hp) | hp) | rfl) | hp
      · exact .inr hq
      · exact .inl hp
      · obtain ⟨_, _, h⟩ := mapV_from h5 p hp
        obtain ⟨_, _, rfl⟩ := map_ok.1 h
        exact .inr fun _ => rfl
      · obtain ⟨_, _, h⟩ := mapV_from h4 p hp
        obtain ⟨_, _, rfl⟩ := map_ok.1 h
        exact .inr fun _ => rfl
      · exact .inr fun _ => rfl
      · exact .inr (written_declares h6 p (List.mem_append.2 hp))

theorem callPieces_keeps {sql : String} {st : Cutting} {c : ProcCall} {y} (h : callPieces sql st c = .ok y) (hf : st.Framed) : KeepsNames st (y.1 :: y.2.1) y.2.2 := by
  unfold callPieces at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨r, h1, h⟩ := bind_ok.1 h
  obtain ⟨saves, h0, h⟩ := bind_ok.1 h
  cases h
  refine ⟨fun f hm k hk => ?_, fun n ho hn => ?_⟩
  · rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨e, h2⟩ := call_names_key hk
      exact e.symm ▸ h2
    · exact hf f hm k hk
  · refine Cutting.Had.typed rfl ?_
    rcases hn with (hn | hn) | ⟨p, hp, hd⟩
    · by_cases hk : n ∈ c.kept st.known
      · exact .inr (List.mem_append_left _ hk)
      · exact .inl (paramPieces_names ho h1 (.inl (had_without hn hk)))
    · exact .inr (List.mem_append_right _ hn)
    · simp only [List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | (hp | hp) | hp
      · cases hd
      · exact .inl (paramPieces_names ho h1 (.inr (.inr ⟨p, hp, hd⟩)))
      · rw [keep_own h0 ho p hp] at hd; cases hd
      · exact .inl (paramPieces_names ho h1 (.inr (.inl (renewed_names p hp hd))))

theorem backPieces_keeps {sql : String} {st : Cutting} {c : ProcCall} {y} (h : backPieces sql st c = .ok y) (hf : st.Framed) : KeepsNames st (y.1 :: y.2.1) y.2.2 := by
  unfold backPieces at h
  split at h
  · cases h
  · rename_i known texts kept frames e
    obtain ⟨outs, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨results, h0, h⟩ := bind_ok.1 h
    obtain ⟨sets, h1, h⟩ := bind_ok.1 h
    cases h
    unfold Cutting.Framed at hf
    rw [e] at hf
    refine ⟨fun f hm => hf f (List.mem_cons_of_mem _ hm), fun n ho hn => ?_⟩
    show n ∈ (known.without (st.ended.filter (!(kept.map variableKey).contains ·))).map (·.1) ∨ n ∈ st.bodyOnly known ++ st.ended.filter (!(kept.map variableKey).contains ·)
    have back : ∀ {n}, n ∈ known.map (·.1) → n ∈ (known.without (st.ended.filter (!(kept.map variableKey).contains ·))).map (·.1) ∨ n ∈ st.bodyOnly known ++ st.ended.filter (!(kept.map variableKey).contains ·) :=
      fun {n} h => by
        by_cases he : n ∈ st.ended.filter (!(kept.map variableKey).contains ·)
        · exact .inr (List.mem_append_right _ he)
        · exact .inl (had_without h he)
    have again : ∀ {n}, n ∈ kept.map variableKey → n ∈ known.map (·.1) := fun h => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
      exact hf _ List.mem_cons_self k hk
    rcases hn with (hn | hn) | ⟨p, hp, hd⟩
    · by_cases hk : n ∈ known.map (·.1)
      · exact back hk
      · exact .inr (List.mem_append_left _ (List.mem_filter.2 ⟨hn, by simp [lookup_none hk]⟩))
    · by_cases hk : n ∈ kept.map variableKey
      · exact back (again hk)
      · refine .inr (List.mem_append_right _ (List.mem_filter.2 ⟨hn, ?_⟩))
        simpa using hk
    · rcases List.mem_append.1 (show p ∈ (idle :: (results ++ restorePieces frames.length st.hides kept)) ++ sets from hp) with hp | hp
      · simp only [List.mem_cons, List.mem_append] at hp
        rcases hp with rfl | hp | hp
        · cases hd
        · obtain ⟨o, _, h⟩ := mapV_from h0 p hp
          obtain ⟨_, _, rfl⟩ := map_ok.1 h
          obtain ⟨m, h3, rfl⟩ := List.mem_map.1 (declares_iff.1 hd)
          cases List.mem_singleton.1 h3
          rw [show resultName frames.length o.2 = "flowtract_arg_" ++ ("result_" ++ toString frames.length ++ "_" ++ toString o.2) by simp only [resultName, ← String.append_assoc]; rfl, own_arg] at ho
          cases ho
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
          obtain ⟨m, h3, rfl⟩ := List.mem_map.1 (declares_iff.1 hd)
          cases List.mem_singleton.1 h3
          exact back (again (List.mem_map.2 ⟨x.1, (List.mem_zipIdx' hx).2 ▸ List.getElem_mem _, rfl⟩))
      · obtain ⟨_, _, h⟩ := mapV_from h1 p hp
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h
        cases hd

theorem pieces_keeps {served : List Served} {sql whole : String} {st : Cutting} {c : Cut} {y} (h : c.pieces served sql whole st = .ok y) (hf : st.Framed) : KeepsNames st (y.1 :: y.2.1) y.2.2 := by
  have same : ∀ {ps : List Piece}, (∀ p ∈ ps, ∀ n, p.kind.declares n = false) → KeepsNames st ps st := fun hp => ⟨hf, fun n _ hn => hn.elim id fun ⟨p, h1, h2⟩ => by simp [hp p h1] at h2⟩
  unfold Cut.pieces at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    split at h
    · split at h
      · cases h
      · obtain ⟨_, h1, h⟩ := bind_ok.1 h
        split at h
        · cases h
        cases h
        have k := textPieces_keeps h1 hf
        exact ⟨k.1, k.2⟩
    · split at h
      · cases h
      obtain ⟨_, -, h⟩ := bind_ok.1 h
      obtain ⟨z, h1, h⟩ := bind_ok.1 h
      cases h
      exact effectPieces_keeps h1 hf _ fun _ => rfl
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    have h1 : y.1 = idle := by
      unfold effectPieces at h
      split at h
      · cases h
      · dsimp only at h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        split at h
        · cases h
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h; rfl
    exact effectPieces_keeps h hf _ fun _ => by rw [h1]; rfl
  · split at h
    · cases h
    · exact callPieces_keeps h hf
  · obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    have k := backPieces_keeps h1 hf
    dsimp only
    split <;> exact ⟨k.1, k.2⟩
  · cases h; exact same (by simp [ItemKind.declares])
  · cases h; exact same (by simp [ItemKind.declares])
  · cases h; exact same (by simp [ItemKind.declares])
  · rename_i hd
    split at h
    · cases h
    · obtain ⟨x, h1, h⟩ := bind_ok.1 h
      cases h
      have e : ∀ n, x.1.declares n = false := by
        unfold Cut.item at h1
        obtain ⟨_, -, h1⟩ := bind_ok.1 h1
        simp only [hd, itemOf] at h1
        obtain ⟨_, -, h1⟩ := bind_ok.1 h1
        cases h1
        intro n; dsimp only; unfold zoneItem; split <;> rfl
      refine ⟨hf, fun n _ hn => ?_⟩
      rcases hn with hn | ⟨p, hp, hd⟩
      · exact hn
      · cases List.mem_singleton.1 hp; rw [e] at hd; cases hd
  · obtain ⟨x, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    refine ⟨fun f hm => hf f (after_frames ▸ (show f ∈ (Cutting.after st _ _ _).frames from hm)), fun n _ hn => Cutting.Had.typed after_ended ?_⟩
    rcases hn with (hn | hn) | ⟨p, hp, hd⟩
    · exact .inl (item_declared h1 (.inl hn))
    · exact .inr hn
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · cases hd
      · exact .inl (item_declared h1 (.inr hd))
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    exact same (by simp [ItemKind.declares])
  · rename_i s _ _ _ _ _ _ _ _ _ _ _
    by_cases h1 : (s.sets.any fun n => st.hides.contains (variableKey n)) = true
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h
      by_cases h2 : (c.away && s.makesFunction whole) = true
      · rw [ite_eq_left h2] at h; cases h
      · rw [ite_eq_right h2] at h
        obtain ⟨x, h1, h⟩ := bind_ok.1 h
        cases h
        refine ⟨fun f hm => hf f (after_frames ▸ (show f ∈ (Cutting.after st _ _ _).frames from hm)), fun n _ hn => Cutting.Had.typed after_ended ?_⟩
        rcases hn with (hn | hn) | ⟨p, hp, hd⟩
        · exact .inl (item_declared h1 (.inl hn))
        · exact .inr hn
        · cases List.mem_singleton.1 hp
          exact .inl (item_declared h1 (.inr hd))
  · obtain ⟨x, h1, h⟩ := bind_ok.1 h
    cases h
    refine ⟨hf, fun n _ hn => ?_⟩
    rcases hn with (hn | hn) | ⟨p, hp, hd⟩
    · exact .inl (item_declared h1 (.inl hn))
    · exact .inr hn
    · cases List.mem_singleton.1 hp
      exact .inl (item_declared h1 (.inr hd))

theorem Cutting.Had.again {st : Cutting} (h : st.Had n) (ho : Dynamic.isOwn n = false) (d : Duty) : (st.again d).Had n := by
  refine h.imp (fun h => ?_) id
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  refine List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, ?_⟩, rfl⟩
  have no : ∀ {q r : String}, q ∈ ["flowtract_if_", "flowtract_case_", "flowtract_using_", "flowtract_arg_", "flowtract_into_", "flowtract_saved_"] → (q ++ r).toList.isPrefixOf p.1.toList = false := fun {q r} hq => by
    refine Bool.eq_false_iff.2 fun h => ?_
    rw [Dynamic.isOwn_of hq (List.isPrefixOf_iff_prefix.2 (((String.toList_append (s := q) (t := r)).symm ▸ List.prefix_append q.toList r.toList).trans (List.isPrefixOf_iff_prefix.1 h)))] at ho
    cases ho
  have no2 : ∀ {q r t : String}, q ∈ ["flowtract_if_", "flowtract_case_", "flowtract_using_", "flowtract_arg_", "flowtract_into_", "flowtract_saved_"] → (q ++ r ++ t).toList.isPrefixOf p.1.toList = false := fun {q r t} hq => by
    rw [String.append_assoc]; exact no hq
  split
  · rename_i v
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    rintro e
    have h2 := no (q := "flowtract_case_") (r := toString v.1) (by simp)
    rw [e, show caseName v.1 = "flowtract_case_" ++ toString v.1 from rfl] at h2
    exact absurd (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)) (Bool.eq_false_iff.1 h2)
  · dsimp only
    rw [no2 (q := "flowtract_using_") (by simp), no2 (q := "flowtract_arg_") (by simp)]; rfl
  · dsimp only
    rw [no2 (q := "flowtract_arg_") (by simp)]; rfl
  · rfl

/-! ## The whole list -/

/-- 意味: 文の並び `before` の後で実行する文 `it` には、その文がどれも宣言した変数が、Flowtract が作る名前のものを除き、見えないこと。 -/
def Script.Item.UnseeingOf (it : Script.Item) (before : List Script.Item) : Prop :=
  ∀ n, Dynamic.isOwn n = false → (∃ j ∈ before, j.kind.declares n = true) → n ∈ it.hides

/-- 意味: `EXECUTE IMMEDIATE` の文 `x` の代わりの文 `g` が、`before` の後に置かれているとき、次のどちらかであること。
* 契約が答えるもの。最初の文は、文字列の式が NULL でないことを確かめる ASSERT である
* 最初の文が、文字列の式が計算した文字列であることを確かめる ASSERT で、残りのどの文も、USING の値を計算する文か、何もしない文か、`before` で宣言したどの変数も見えない文である -/
def TextUnseeing (sql : String) (x : Execute) (before g : List Script.Item) : Prop :=
  ∃ e first rest, spanText sql x.text = .ok e ∧ g = first :: rest ∧ first.kind = .statement false ∧
    (first.sql = "ASSERT (" ++ e ++ ") IS NOT NULL" ∨
      (∃ t, first.sql = "ASSERT (" ++ e ++ ") = " ++ Dynamic.literal t ++ guessed) ∧
        ∀ it ∈ rest, (∃ j, it.kind = .declare ["flowtract_using_" ++ toString x.start ++ "_" ++ toString (j : Nat)] true) ∨ it.sql = "SELECT 1" ∨ it.UnseeingOf before)

/-- 意味: 切り出すもの `cs` から作った文の組 `gs` が、`before` の後に続くとき、どの `EXECUTE IMMEDIATE` の組も `TextUnseeing` であること。 -/
def TextsUnseeingFrom (sql : String) : (before : List Script.Item) → List Cut → List (List Script.Item) → Prop
  | _, [], gs => gs = []
  | before, c :: cs, gs => ∃ g rest, gs = g :: rest ∧ (∀ x, c.duty = .plain (.execute x) → TextUnseeing sql x before g) ∧ TextsUnseeingFrom sql (before ++ g) cs rest

/-- 意味: `st` が、`before` で宣言した変数を、Flowtract が作る名前のものを除き、どれも覚えていること。 -/
structure Remembers (before : List Script.Item) (st : Cutting) : Prop where
  framed : st.Framed
  had : ∀ n, Dynamic.isOwn n = false → (∃ j ∈ before, j.kind.declares n = true) → st.Had n

theorem Remembers.hides {before : List Script.Item} {st : Cutting} (h : Remembers before st) : ∀ n, Dynamic.isOwn n = false → (∃ j ∈ before, j.kind.declares n = true) → n ∈ st.known.map (·.1) ++ st.hides :=
  fun n ho hj => List.mem_append.2 ((h.had n ho hj).imp id fun h => List.mem_filter.2 ⟨List.mem_append_right _ h, by simp [ho]⟩)

theorem Remembers.behind {before : List Script.Item} {st st' : Cutting} (h : Remembers before st) {ps : List Piece} (hk : KeepsNames st ps st') {g : List Script.Item}
    (hg : ∀ it ∈ g, ∃ p ∈ ps, it.kind = p.kind) : Remembers (before ++ g) st' := by
  refine ⟨hk.framed, fun n ho ⟨j, hj, hd⟩ => hk.had n ho ?_⟩
  rcases List.mem_append.1 hj with hj | hj
  · exact .inl (h.had n ho ⟨j, hj, hd⟩)
  · obtain ⟨p, hp, e⟩ := hg j hj
    exact .inr ⟨p, hp, e ▸ hd⟩

theorem items_kinds {c : Cut} {whole : String} {place : Option Spot} {p : Piece} {ps : List Piece} : ∀ it ∈ c.items whole place p ps, ∃ q ∈ p :: ps, it.kind = q.kind := by
  intro it hi
  rcases List.mem_cons.1 hi with rfl | hi
  · exact ⟨p, List.mem_cons_self, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hi
    exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

theorem pieces_unseeing {served : List Served} {sql whole shown : String} {place : Option Spot} {st : Cutting} {c : Cut} {y} (h : c.pieces served sql whole st = .ok y) {before : List Script.Item} (hr : Remembers before st)
    {x : Execute} (hd : c.duty = .plain (.execute x)) : TextUnseeing sql x before (c.items shown place y.1 y.2.1) := by
  unfold Cut.pieces at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  simp only [hd] at h
  obtain ⟨e, he, h⟩ := bind_ok.1 h
  split at h
  · rename_i t _
    split at h
    · cases h
    · obtain ⟨z, h3, h5⟩ := bind_ok.1 h
      split at h5
      · cases h5
      cases h5
      obtain ⟨k1, k2⟩ := textPieces_asserts h3
      refine ⟨e, _, _, he, rfl, k1, .inr ⟨⟨t, k2⟩, fun it hi => ?_⟩⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
      exact text_hides_all h3 p hp |>.imp id (.imp id fun h n ho hj => h n (hr.hides n ho hj))
  · split at h
    · cases h
    obtain ⟨es, hes, h⟩ := bind_ok.1 h
    obtain ⟨z, h3, h⟩ := bind_ok.1 h
    cases h
    exact ⟨e, _, _, he, rfl, rfl, .inl rfl⟩

theorem cutGroups_unseeing {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} : ∀ {cs : List Cut} {st : Cutting} {pos : Nat} {xs : List Char} {gs : List (List Script.Item)} {before : List Script.Item},
    cutGroups served w sql loops st pos xs cs = .ok gs → Remembers before st → TextsUnseeingFrom sql before cs gs
  | [], _, _, _, _, _, h, _ => by
    unfold cutGroups at h
    split at h <;> cases h; rfl
  | c :: cs, st, pos, xs, gs, before, h, hr => by
    have put : ∀ {whole shown place st' y rest}, c.pieces served sql whole st' = .ok y → Remembers before st' → (Remembers (before ++ c.items shown place y.1 y.2.1) y.2.2 → TextsUnseeingFrom sql (before ++ c.items shown place y.1 y.2.1) cs rest) →
        TextsUnseeingFrom sql before (c :: cs) (c.items shown place y.1 y.2.1 :: rest) := fun h1 hs hq =>
      ⟨_, _, rfl, fun _ hd => pieces_unseeing h1 hs hd, hq (hs.behind (pieces_keeps h1 hs.framed) items_kinds)⟩
    unfold cutGroups at h
    split at h
    · rename_i names hc
      obtain ⟨rest, h1, rfl⟩ := map_ok.1 h
      refine ⟨[], rest, rfl, fun x hd => by simp [Cut.closes, hd] at hc, ?_⟩
      rw [List.append_nil]
      exact cutGroups_unseeing h1 ⟨hr.framed, fun n ho hj => (hr.had n ho hj).closed names⟩
    · split at h
      · obtain ⟨y, h1, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h1⟩ := bind_ok.1 h1
        obtain ⟨rest, h2, h⟩ := bind_ok.1 h
        cases h
        exact put h1 ⟨hr.framed, fun n ho hj => (hr.had n ho hj).again ho _⟩ (cutGroups_unseeing h2)
      · dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · obtain ⟨y, h1, h⟩ := bind_ok.1 h
                obtain ⟨rest, h2, h⟩ := bind_ok.1 h
                cases h
                exact put h1 hr (cutGroups_unseeing h2)

/-- 意味: スクリプトの構文木 `m` から切り出したもの（`cuts`。トランザクションの終わりだけ、取り消すテーブルを書き入れてある）のそれぞれから作った文の組 `gs` を順に並べたものが、読んだ文の並び `its` であり、
どの `EXECUTE IMMEDIATE` の組も `TextUnseeing` であること。「前」は、並びの中でその組より前の、すべての文である。 -/
def TextsUnseeing (served : List Served) (w : JobTexts) (sql : String) (m : Msg) (its : List Script.Item) : Prop :=
  ∃ p ops cuts undone gs, Script.Made served w sql m its p ops cuts ∧ undoneTransactions sql none cuts = .ok undone ∧ cutGroups served w sql p.repeats {} 0 sql.toList undone = .ok gs ∧
    gs.flatten = its ∧ TextsUnseeingFrom sql [] undone gs

theorem items_unseeing {served : List Served} {w : JobTexts} {sql : String} {m : Msg} {its : List Script.Item} (h : Script.items served w sql m = .ok its) :
    TextsUnseeing served w sql m its := by
  obtain ⟨p, ops, cuts, hm⟩ := items_made h
  obtain ⟨undone, hu, hi⟩ := hm.items
  obtain ⟨gs, hg, rfl⟩ := map_ok.1 hi
  exact ⟨p, ops, cuts, undone, gs, hm, hu, hg, rfl, cutGroups_unseeing hg ⟨nofun, fun _ _ ⟨_, h, _⟩ => nomatch h⟩⟩

end Flowtract.GoogleSql.Tree

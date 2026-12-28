import Flowtract.GoogleSql.Tree.Script.Items

/-!
# Flowtract.GoogleSql.Tree.Script.Ended — variables that ended with their block or procedure

`Cutting.ended` keeps the names of such variables, and every statement behind the end is written with them among its hidden names, until the name is declared again
(`ended_hidden`). What is hidden is left out of the request to the analyzer, and the answer is compared with what is visible (`Scope.rewritten`), so a statement that reads such a
variable is refused. In BigQuery it fails when it is run.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 種類 `k` の文が、変数 `n`（小文字の名前）を宣言すること。 -/
def ItemKind.declares (n : String) : ItemKind → Bool
  | .declare names _ => (names.map variableKey).contains n
  | _ => false

/-- 意味: 種類 `k` の文が、解析器の答えから何も読まないこと。その文字列は、いつも `SELECT 1` である。 -/
def ItemKind.idle : ItemKind → Bool
  | .passed _ | .noted .. | .tableFunction _ | .transaction .. => true
  | _ => false

/-- 意味: 文の並びのうち、変数 `n` を宣言する最初の文までの、何かを読むどの文にも、`n` が見えないこと。 -/
def Unseen (n : String) : List Script.Item → Prop
  | [] => True
  | it :: its => (it.kind.idle = true ∨ n ∈ it.hides) ∧ (it.kind.declares n = true ∨ Unseen n its)

/-- 意味: 変数 `n` が終わっていて、まだ再び宣言されていないこと。 -/
structure Cutting.Gone (st : Cutting) (n : String) : Prop where
  ended : n ∈ st.ended
  unknown : st.known.lookup n = none

variable {n : String}

theorem Cutting.Gone.hidden {st : Cutting} (h : st.Gone n) (ho : Dynamic.isOwn n = false) : n ∈ st.hides :=
  List.mem_filter.2 ⟨List.mem_append_right _ h.ended, by simp [ho]⟩

theorem close_gone (st : Cutting) {names : List String} (h : n ∈ names.map variableKey) : (st.close names).Gone n :=
  ⟨List.mem_append_left _ h, Declared.lookup_without h⟩

theorem Cutting.Gone.closed {st : Cutting} (h : st.Gone n) (names : List String) : (st.close names).Gone n := by
  refine ⟨List.mem_append_right _ h.ended, List.lookup_eq_none_iff.2 fun p hp => ?_⟩
  exact List.lookup_eq_none_iff.1 h.unknown p (List.mem_filter.1 hp).1

theorem Cutting.Gone.typed {st st' : Cutting} (h : st.Gone n) (he : st'.ended = st.ended) {known : Declared} (hk : known.lookup n = none) :
    (st'.typed known).Gone n := ⟨List.mem_filter.2 ⟨he ▸ h.ended, by simp [hk]⟩, hk⟩

theorem Cutting.Gone.again {st : Cutting} (h : st.Gone n) (d : Duty) : (st.again d).Gone n :=
  ⟨h.ended, List.lookup_eq_none_iff.2 fun p hp => List.lookup_eq_none_iff.1 h.unknown p (List.mem_filter.1 hp).1⟩

theorem Cutting.Gone.note {st : Cutting} (h : st.Gone n) (gate : Option Nat) (vs : List (String × String)) : (st.note gate vs).Gone n := ⟨h.ended, h.unknown⟩

theorem Cutting.Gone.known {st : Cutting} (h : st.Gone n) (p : Prop) [Decidable p] (ts : Dynamic.Texts) : (if p then { st with texts := ts } else st).Gone n := by
  split
  · exact ⟨h.ended, h.unknown⟩
  · exact h

theorem after_ended {st : Cutting} {sql : String} {gate : Option Nat} {s : Shape} : (st.after sql gate s).ended = st.ended := by
  have value : ∀ {names v}, (st.value sql gate names v).ended = st.ended := by
    intro names v
    unfold Cutting.value Cutting.learn
    split
    · dsimp only; split <;> rfl
    · rfl
    · rfl
  have row : ∀ {names v}, (st.row sql gate names v).ended = st.ended := by
    intro names v
    unfold Cutting.row
    split <;> rfl
  unfold Cutting.after
  split <;> first | exact value | exact row | rfl

/-- What a statement declares is what the names behind it have more. -/
theorem withOwn_known {known known' : Declared} {name : String} {t : Option String} (h : known.withOwn name t = .ok known') (hk : known.lookup n = none) :
    known'.lookup n = none ∨ n = variableKey name := by
  unfold Declared.withOwn at h
  split at h
  · cases h
  · cases h
    by_cases e : n = variableKey name
    · exact .inr e
    · exact .inl (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact hk)

theorem lookup_names {known : Declared} {keys : List String} {t : Option String} (hk : known.lookup n = none) :
    ((keys.map (·, t)) ++ known : Declared).lookup n = none ∨ n ∈ keys := by
  by_cases e : n ∈ keys
  · exact .inr e
  · refine .inl (List.lookup_eq_none_iff.2 fun p hp => ?_)
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      exact bne_iff_ne.2 fun h => e (h ▸ hk)
    · exact List.lookup_eq_none_iff.1 hk p hp

theorem itemOf_known {sql whole : String} {known : Declared} {s : Shape} {x : ItemKind × String × Declared}
    (h : itemOf sql whole known s = .ok x) (hk : known.lookup n = none) : x.2.2.lookup n = none ∨ x.1.declares n = true := by
  have own : ∀ {name : String} {b : Bool}, n = variableKey name → (ItemKind.declare [name] b).declares n = true := by
    rintro name b rfl; simp [ItemKind.declares]
  have named : ∀ {names : List String} {b : Bool}, n ∈ names.map variableKey → (ItemKind.declare names b).declares n = true := fun h => by
    simpa [ItemKind.declares] using h
  unfold itemOf at h
  split at h
  all_goals try (cases h; done)
  all_goals try (cases h; exact .inl hk)
  · obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact .inl hk
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨k', h1, h⟩ := bind_ok.1 h
    cases h
    exact (withOwn_known h1 hk).imp id own
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨k', h1, h⟩ := bind_ok.1 h
    cases h
    exact (withOwn_known h1 hk).imp id own
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        split at h <;>
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h
          exact (lookup_names hk).imp id named
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h
        exact (lookup_names hk).imp id named
  · split at h
    · cases h
    · obtain ⟨_, -, h⟩ := bind_ok.1 h; obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact .inl hk
  · split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        split at h
        · cases h; exact .inl hk
        · split at h
          · obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact .inl hk
          · cases h; exact .inl hk

theorem item_known {sql whole : String} {known : Declared} {c : Cut} {x : ItemKind × String × Declared} (h : c.item sql whole known = .ok x)
    (hk : known.lookup n = none) : x.2.2.lookup n = none ∨ x.1.declares n = true := by
  have own : ∀ {name : String} {b : Bool}, n = variableKey name → (ItemKind.declare [name] b).declares n = true := by
    rintro name b rfl; simp [ItemKind.declares]
  unfold Cut.item at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h
  · exact itemOf_known h hk
  · cases h; exact .inl hk
  · cases h; exact .inl hk
  · obtain ⟨_, -, h⟩ := bind_ok.1 h; cases h; exact .inl hk
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    exact (withOwn_known h1 hk).imp id own
  · obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    exact (withOwn_known h1 hk).imp id own

/-- 意味: 1 つの部分から作った文 `ps` のうち、何かを読むどの文にも `n` が見えず、その後の `st` でも、どれかの文が宣言していなければ、`n` が終わったままであること。 -/
structure StaysGone (n : String) (ps : List Piece) (st : Cutting) : Prop where
  hidden : ∀ p ∈ ps, p.kind.idle = true ∨ n ∈ p.hides
  after : (∃ p ∈ ps, p.kind.declares n = true) ∨ st.Gone n

theorem holders_kept {hides : List String} {base : String} (hh : n ∈ hides) : ∀ {es : List String} {i : Nat} {known : Declared} {r : List Piece × Declared},
    holders hides base i known es = .ok r → known.lookup n = none → (∀ p ∈ r.1, n ∈ p.hides) ∧ ((∃ p ∈ r.1, p.kind.declares n = true) ∨ r.2.lookup n = none)
  | [], _, _, _, h, hk => by cases h; exact ⟨nofun, .inr hk⟩
  | e :: es, i, known, r, h, hk => by
    unfold holders at h
    obtain ⟨k', h1, h⟩ := bind_ok.1 h
    obtain ⟨r', h2, h⟩ := bind_ok.1 h
    cases h
    rcases withOwn_known h1 hk with h3 | h3
    · obtain ⟨h4, h5⟩ := holders_kept hh h2 h3
      refine ⟨fun p hp => ?_, h5.imp (fun ⟨p, hp, h⟩ => ⟨p, List.mem_cons_of_mem _ hp, h⟩) id⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hh
      · exact h4 p hp
    · refine ⟨fun p hp => ?_, .inl ⟨_, List.mem_cons_self .., by simp [ItemKind.declares, h3]⟩⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hh
      · exact holders_hides h2 hh p hp
where
  holders_hides {hides : List String} {base : String} : ∀ {es : List String} {i : Nat} {known : Declared} {r : List Piece × Declared},
      holders hides base i known es = .ok r → n ∈ hides → ∀ p ∈ r.1, n ∈ p.hides
    | [], _, _, _, h, _ => by cases h; exact nofun
    | e :: es, i, known, r, h, hh => by
      unfold holders at h
      obtain ⟨_, -, h⟩ := bind_ok.1 h
      obtain ⟨r', h2, h⟩ := bind_ok.1 h
      cases h
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hh
      · exact holders_hides h2 hh p hp

theorem paramPieces_kept {sql : String} {kept : List String} {d : Nat} (hn : n ∉ kept) : ∀ {ps : List (ProcParam × String)} {hides : List String}
    (_ : n ∈ hides) {known : Declared} {r : List Piece × Declared}, paramPieces sql kept d hides known ps = .ok r →
      (∀ p ∈ r.1, n ∈ p.hides) ∧ (known.lookup n = none → (∃ p ∈ r.1, p.kind.declares n = true) ∨ r.2.lookup n = none)
  | [], _, _, _, _, h => by cases h; exact ⟨nofun, .inr⟩
  | (p, e) :: ps, hides, hh, known, r, h => by
    unfold paramPieces at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨t, -, h⟩ := bind_ok.1 h
      obtain ⟨r', h2, h⟩ := bind_ok.1 h
      cases h
      obtain ⟨h4, h5⟩ := paramPieces_kept hn (by split <;> simp [hh]) h2
      refine ⟨fun q hq => ?_, fun hk => ?_⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hh
        · exact h4 q hq
      · by_cases e : n = variableKey p.name
        · exact .inl ⟨_, List.mem_cons_self .., by simp [ItemKind.declares, ← e, hn]⟩
        · exact (h5 (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e]; exact hk)).imp (fun ⟨q, hq, h⟩ => ⟨q, List.mem_cons_of_mem _ hq, h⟩) id

theorem renewed_hides {kept hides : List String} {d : Nat} : ∀ {ps : List (ProcParam × String)}, ∀ p ∈ renewedPieces kept d hides ps, p.hides = hides
  | [], _, h => by cases h
  | (q, _) :: ps, p, h => by
    unfold renewedPieces at h
    rcases List.mem_append.1 h with h | h
    · split at h
      · cases List.mem_singleton.1 h; rfl
      · cases h
    · exact renewed_hides p h

theorem kept_known {c : ProcCall} {known : Declared} (h : n ∈ c.kept known) : n ∈ known.map (·.1) := by
  unfold ProcCall.kept at h
  exact List.mem_eraseDups.1 (List.mem_filter.1 h).1

theorem lookup_known {known : Declared} (h : known.lookup n = none) : n ∉ known.map (·.1) := fun hn => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
  simpa using List.lookup_eq_none_iff.1 h p hp

theorem lookup_less {known : Declared} (h : known.lookup n = none) (names : List String) : (known.without names).lookup n = none :=
  List.lookup_eq_none_iff.2 fun p hp => List.lookup_eq_none_iff.1 h p (List.mem_filter.1 hp).1

theorem keep_hides {d : Nat} {hides kept : List String} {ps : List Piece} (h : keepPieces d hides kept = .ok ps) (hn : n ∉ kept) (hh : n ∈ hides) : ∀ p ∈ ps, n ∈ p.hides := by
  intro p hp
  obtain ⟨x, hx, e⟩ := mapV_from h p hp
  obtain ⟨_, _, rfl⟩ := map_ok.1 e
  exact List.mem_filter.2 ⟨hh, bne_iff_ne.2 fun e => hn (e ▸ (List.mem_zipIdx' hx).2 ▸ List.getElem_mem _)⟩

/-- 意味: 文 `ps` のうち、変数 `n` を宣言する最初の文までの、何かを読むどの文にも、`n` が見えないこと。 -/
def UnseenIn (n : String) : List Piece → Prop
  | [] => True
  | p :: ps => (p.kind.idle = true ∨ n ∈ p.hides) ∧ (p.kind.declares n = true ∨ UnseenIn n ps)

/-- 意味: 1 つの部分から作った文 `ps` では、`n` を宣言する文まで `n` が見えず（`UnseenIn`）、その後の `st` でも、どれかの文が宣言していなければ、`n` が終わったままであること。 -/
structure EndsGone (n : String) (ps : List Piece) (st : Cutting) : Prop where
  hidden : UnseenIn n ps
  after : (∃ p ∈ ps, p.kind.declares n = true) ∨ st.Gone n

theorem unseenIn_append : ∀ {ps qs : List Piece}, (∀ p ∈ ps, p.kind.idle = true ∨ n ∈ p.hides) → ((∃ p ∈ ps, p.kind.declares n = true) ∨ UnseenIn n qs) → UnseenIn n (ps ++ qs)
  | [], _, _, h => h.elim (fun ⟨_, h, _⟩ => nomatch h) id
  | p :: ps, qs, h1, h2 => by
    refine ⟨h1 p (List.mem_cons_self ..), ?_⟩
    by_cases hj : p.kind.declares n = true
    · exact .inl hj
    · refine .inr (unseenIn_append (fun k hk => h1 k (List.mem_cons_of_mem _ hk)) (h2.imp (fun ⟨k, hk, h⟩ => ?_) id))
      rcases List.mem_cons.1 hk with rfl | hk
      · exact absurd h hj
      · exact ⟨k, hk, h⟩

theorem StaysGone.ends {ps : List Piece} {st : Cutting} (h : StaysGone n ps st) : EndsGone n ps st :=
  ⟨by simpa using unseenIn_append (qs := []) h.hidden (.inr trivial), h.after⟩

theorem into_hides {st : Cutting} {hides : List String} {start : Nat} {q : String} {names : List String} {ps : List Piece}
    (h : intoPieces st hides start q names = .ok ps) : ∀ p ∈ ps, p.hides = hides := by
  unfold intoPieces at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h
  · cases h; simp
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; rfl

theorem Served.pieces_hides {s : Served} {what name q temp : String} {own : Bool} {hides : List String} {ps : List Piece × Piece} (h : s.pieces what name q temp own hides = .ok ps) :
    ∀ p ∈ ps.1 ++ [ps.2], p.hides = hides := by
  unfold Served.pieces at h
  split at h
  · cases h; intro p hp; cases List.mem_singleton.1 hp; rfl
  · split at h
    · cases h
    · obtain ⟨cs, -, rfl⟩ := map_ok.1 h
      dsimp only
      split <;> simp

theorem written_hides {what base : String} {args hides : List String} : ∀ {ts : List (String × Served)} {written : List String} {ps : List Piece × List Piece},
    writtenPieces what base args hides written ts = .ok ps → ∀ p ∈ ps.1 ++ ps.2, p.hides = hides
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
    have ha := s.pieces_hides h2 p
    have hb := written_hides h1 p
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ha hb
    rcases hp with (hp | hp) | hp | hp
    · exact ha (.inl hp)
    · exact hb (.inl hp)
    · exact ha (.inr hp)
    · exact hb (.inr hp)

theorem textPieces_gone {sql : String} {st : Cutting} {gate : Option Nat} {x : Execute} {e t : String} {y} (h : textPieces sql st gate x e t = .ok y) (hg : st.Gone n)
    (ho : Dynamic.isOwn n = false) : StaysGone n (y.1 :: y.2.1) y.2.2 := by
  have hh := hg.hidden ho
  unfold textPieces at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨vs, -, h⟩ := bind_ok.1 h
    obtain ⟨r, h1, h⟩ := bind_ok.1 h
    obtain ⟨h2, h3⟩ := holders_kept hh h1 hg.unknown
    split at h
    · cases h
    · have all : ∀ {body : List Piece} {first last : Piece} {st' : Cutting}, n ∈ first.hides → last.kind.idle = true → (∀ p ∈ body, n ∈ p.hides) →
          st'.ended = st.ended → st'.known = r.2 → StaysGone n (first :: (r.1 ++ body ++ [last])) st' := by
        intro body first last st' a1 a2 a3 a4 a5
        refine ⟨fun p hp => ?_, h3.imp (fun ⟨p, hp, h⟩ => ⟨p, by simp [hp], h⟩) fun h => ⟨a4 ▸ hg.ended, a5 ▸ h⟩⟩
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | (hp | hp) | rfl
        · exact .inr a1
        · exact .inr (h2 p hp)
        · exact .inr (a3 p hp)
        · exact .inl a2
      repeat' split at h
      all_goals
        obtain ⟨body, hb, h⟩ := bind_ok.1 h
        first
        | (cases hb; done)
        | (cases hb; cases h
           refine all hh rfl (fun p hp => ?_) rfl rfl
           rcases List.mem_append.1 hp with hp | hp
           · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; exact List.mem_append_right _ hh
           · cases List.mem_singleton.1 hp; exact List.mem_append_right _ hh)
        | (cases h
           refine all hh rfl (fun p hp => ?_) rfl rfl
           rcases List.mem_append.1 hp with hp | hp
           · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; exact List.mem_append_right _ hh
           · rw [into_hides hb p hp]; exact List.mem_append_right _ hh)

theorem effectPieces_gone {served : List Served} {st : Cutting} {what statement : String} {args : List String} {v : Nat → Option String} {all : Option (List String)}
    {start : Nat} {y} (h : effectPieces served st what statement args v all start = .ok y) (hg : st.Gone n) (ho : Dynamic.isOwn n = false) :
    y.1 = idle ∧ StaysGone n y.2.1 y.2.2 := by
  have hh := hg.hidden ho
  unfold effectPieces at h
  split at h
  · cases h
  · dsimp only at h
    obtain ⟨r, h1, h⟩ := bind_ok.1 h
    obtain ⟨h2, h3⟩ := holders_kept hh h1 hg.unknown
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    split at h
    · cases h
    · obtain ⟨sets, h4, h⟩ := bind_ok.1 h
      obtain ⟨quiet, h5, h⟩ := bind_ok.1 h
      obtain ⟨writes, h6, h⟩ := bind_ok.1 h
      cases h
      refine ⟨rfl, fun p hp => ?_, h3.imp (fun ⟨p, hp, h⟩ => ⟨p, by simp [hp], h⟩) fun h => ⟨hg.ended, h⟩⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (((hp | hp) | hp) | rfl) | hp
      · exact .inr (h2 p hp)
      · obtain ⟨_, _, h⟩ := mapV_from h5 p hp
        obtain ⟨_, _, rfl⟩ := map_ok.1 h
        exact .inr (List.mem_append_right _ hh)
      · obtain ⟨_, _, h⟩ := mapV_from h4 p hp
        obtain ⟨_, _, rfl⟩ := map_ok.1 h
        exact .inr (List.mem_append_right _ hh)
      · exact .inl rfl
      · rw [written_hides h6 p (List.mem_append.2 hp)]; exact .inr (List.mem_append_right _ hh)

theorem callPieces_gone {sql : String} {st : Cutting} {c : ProcCall} {y} (h : callPieces sql st c = .ok y) (hg : st.Gone n)
    (ho : Dynamic.isOwn n = false) : StaysGone n (y.1 :: y.2.1) y.2.2 := by
  have hn : n ∉ c.kept st.known := fun h => lookup_known hg.unknown (kept_known h)
  unfold callPieces at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  obtain ⟨r, h1, h⟩ := bind_ok.1 h
  obtain ⟨saves, h0, h⟩ := bind_ok.1 h
  cases h
  have hh := hg.hidden ho
  obtain ⟨h2, h3⟩ := paramPieces_kept hn hh h1
  refine ⟨fun p hp => ?_, (h3 (lookup_less hg.unknown _)).imp (fun ⟨p, hp, h⟩ => ⟨p, by simp [hp], h⟩) fun h => ?_⟩
  · simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | (hp | hp) | hp
    · exact .inl rfl
    · exact .inr (h2 p hp)
    · exact .inr (keep_hides h0 hn hh p hp)
    · exact .inr (renewed_hides p hp ▸ hh)
  · show Cutting.Gone (Cutting.typed _ r.2) n
    exact ⟨List.mem_filter.2 ⟨List.mem_append_right _ hg.ended, by simp [h]⟩, h⟩

theorem backPieces_gone {sql : String} {st : Cutting} {c : ProcCall} {y} (h : backPieces sql st c = .ok y) (hg : st.Gone n)
    (ho : Dynamic.isOwn n = false) : EndsGone n (y.1 :: y.2.1) y.2.2 := by
  have hh := hg.hidden ho
  unfold backPieces at h
  split at h
  · cases h
  · rename_i known texts kept frames _
    obtain ⟨outs, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨results, h0, h⟩ := bind_ok.1 h
    obtain ⟨sets, h1, h⟩ := bind_ok.1 h
    cases h
    have first : ∀ p ∈ idle :: (results ++ restorePieces frames.length st.hides kept), p.kind.idle = true ∨ n ∈ p.hides := by
      intro p hp
      simp only [List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · exact .inl rfl
      · obtain ⟨_, _, h⟩ := mapV_from h0 p hp
        obtain ⟨_, _, rfl⟩ := map_ok.1 h
        exact .inr hh
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp
        exact .inr hh
    by_cases hk : n ∈ kept.map variableKey
    · have hd : ∃ p ∈ idle :: (results ++ restorePieces frames.length st.hides kept), p.kind.declares n = true := by
        obtain ⟨k, hm, rfl⟩ := List.mem_map.1 hk
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨(k, i), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_some_iff.2 ⟨hi, e⟩), rfl⟩)),
          by simp [ItemKind.declares]⟩
      exact ⟨unseenIn_append (qs := sets) first (.inl hd), .inl (let ⟨p, hp, h⟩ := hd; ⟨p, List.mem_append_left sets hp, h⟩)⟩
    · have he : n ∈ st.ended.filter (!(kept.map variableKey).contains ·) := List.mem_filter.2 ⟨hg.ended, by
        cases e : (kept.map variableKey).contains n
        · rfl
        · exact absurd (List.contains_iff_mem.1 e) hk⟩
      refine StaysGone.ends ⟨fun p hp => ?_, .inr ⟨List.mem_append_right _ he, Declared.lookup_without he⟩⟩
      rcases List.mem_append.1 (show p ∈ (idle :: (results ++ restorePieces frames.length st.hides kept)) ++ sets from hp) with hp | hp
      · exact first p hp
      · obtain ⟨_, _, h⟩ := mapV_from h1 p hp
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h
        exact .inr (List.mem_filter.2 ⟨List.mem_append_right _ he, by simp [ho]⟩)

theorem pieces_stay {served : List Served} {sql whole : String} {st : Cutting} {c : Cut} {y} (hb : ∀ p, c.duty ≠ .plain (.back p))
    (h : c.pieces served sql whole st = .ok y) (hg : st.Gone n) (ho : Dynamic.isOwn n = false) : StaysGone n (y.1 :: y.2.1) y.2.2 := by
  have hh := hg.hidden ho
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
        have k := textPieces_gone h1 hg ho
        exact ⟨k.1, k.2.imp id fun h => h.note _ _⟩
    · split at h
      · cases h
      obtain ⟨_, -, h⟩ := bind_ok.1 h
      obtain ⟨z, h1, h⟩ := bind_ok.1 h
      cases h
      obtain ⟨-, h2, h3⟩ := effectPieces_gone h1 hg ho
      refine ⟨fun p hp => ?_, h3.imp (fun ⟨p, hp, h⟩ => ⟨p, List.mem_cons_of_mem _ hp, h⟩) id⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact .inr hh
      · exact h2 p hp
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨h1, h2, h3⟩ := effectPieces_gone h hg ho
    refine ⟨fun p hp => ?_, h3.imp (fun ⟨p, hp, h⟩ => ⟨p, List.mem_cons_of_mem _ hp, h⟩) id⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [h1]; exact .inl rfl
    · exact h2 p hp
  · split at h
    · cases h
    · exact callPieces_gone h hg ho
  · exact absurd ‹_› (hb _)
  · cases h; exact ⟨by simp [ItemKind.idle], .inr hg⟩
  · cases h; exact ⟨by simp [ItemKind.idle], .inr hg⟩
  · cases h; exact ⟨by simp [ItemKind.idle], .inr hg⟩
  · split at h
    · cases h
    · obtain ⟨x, h1, h⟩ := bind_ok.1 h
      cases h
      exact ⟨by simp [hh], .inr ⟨hg.ended, hg.unknown⟩⟩
  · obtain ⟨x, h1, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    refine ⟨by simp [hh], ?_⟩
    rcases item_known h1 hg.unknown with h2 | h2
    · exact .inr (hg.typed after_ended h2)
    · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), h2⟩
  · obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    exact ⟨by simp [hh], .inr hg⟩
  · rename_i s _ _ _ _ _ _ _ _ _ _ _
    by_cases h1 : (s.sets.any fun n => st.hides.contains (variableKey n)) = true
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h
      by_cases h2 : (c.away && s.makesFunction whole) = true
      · rw [ite_eq_left h2] at h; cases h
      · rw [ite_eq_right h2] at h
        obtain ⟨x, h1, h⟩ := bind_ok.1 h
        cases h
        refine ⟨by simp [hh], ?_⟩
        rcases item_known h1 hg.unknown with h2 | h2
        · exact .inr (hg.typed after_ended h2)
        · exact .inl ⟨_, List.mem_singleton.2 rfl, h2⟩
  · obtain ⟨x, h1, h⟩ := bind_ok.1 h
    cases h
    refine ⟨by simp [hh], ?_⟩
    rcases item_known h1 hg.unknown with h2 | h2
    · exact .inr ⟨hg.ended, h2⟩
    · exact .inl ⟨_, List.mem_singleton.2 rfl, h2⟩

theorem pieces_gone {served : List Served} {sql whole : String} {st : Cutting} {c : Cut} {y} (h : c.pieces served sql whole st = .ok y) (hg : st.Gone n)
    (ho : Dynamic.isOwn n = false) : EndsGone n (y.1 :: y.2.1) y.2.2 := by
  by_cases hb : ∃ p, c.duty = .plain (.back p)
  · obtain ⟨p, hb⟩ := hb
    unfold Cut.pieces at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    simp only [hb] at h
    obtain ⟨_, h1, h⟩ := bind_ok.1 h
    cases h
    have k := backPieces_gone h1 hg ho
    exact ⟨k.hidden, k.after.imp id fun h => (h.known _ _).note _ _⟩
  · exact (pieces_stay (fun p e => hb ⟨p, e⟩) h hg ho).ends

theorem unseen_items {c : Cut} {whole : String} {place : Option Spot} {p : Piece} {ps : List Piece} {st : Cutting} (h : EndsGone n (p :: ps) st)
    {its : List Script.Item} (hi : st.Gone n → Unseen n its) : Unseen n (c.items whole place p ps ++ its) := by
  have key : ∀ {f : Piece → Script.Item} (_ : ∀ q, (f q).kind = q.kind ∧ (f q).hides = q.hides) {ps : List Piece}, UnseenIn n ps →
      ((∃ q ∈ ps, q.kind.declares n = true) ∨ Unseen n its) → Unseen n (ps.map f ++ its) := by
    intro f hf ps
    induction ps with
    | nil => intro _ h; exact h.elim (fun ⟨_, h, _⟩ => nomatch h) id
    | cons q ps ih =>
      intro h1 h2
      refine ⟨by rw [(hf q).1, (hf q).2]; exact h1.1, ?_⟩
      rw [(hf q).1]
      by_cases hj : q.kind.declares n = true
      · exact .inl hj
      · refine .inr (ih (h1.2.resolve_left hj) (h2.imp (fun ⟨k, hk, h⟩ => ?_) id))
        rcases List.mem_cons.1 hk with rfl | hk
        · exact absurd h hj
        · exact ⟨k, hk, h⟩
  unfold Cut.items
  refine ⟨h.hidden.1, ?_⟩
  by_cases hj : p.kind.declares n = true
  · exact .inl hj
  · refine .inr (key (fun _ => ⟨rfl, rfl⟩) (h.hidden.2.resolve_left hj) (h.after.imp (fun ⟨k, hk, hd⟩ => ?_) hi))
    rcases List.mem_cons.1 hk with rfl | hk
    · exact absurd hd hj
    · exact ⟨k, hk, hd⟩

theorem cutItems_unseen {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} (ho : Dynamic.isOwn n = false) : ∀ {cs : List Cut} {st : Cutting} {pos : Nat}
    {xs : List Char} {its : List Script.Item}, cutItems served w sql loops st pos xs cs = .ok its → st.Gone n → Unseen n its
  | [], _, _, _, _, h, _ => by
    rw [cutItems_nil] at h
    split at h
    · cases h; trivial
    · cases h
  | c :: cs, st, pos, xs, its, h, hg => by
    simp only [cutItems_cons] at h
    split at h
    · exact cutItems_unseen ho h (hg.closed _)
    · split at h
      · obtain ⟨y, h1, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h1⟩ := bind_ok.1 h1
        obtain ⟨rest, h2, h⟩ := bind_ok.1 h
        cases h
        exact unseen_items (pieces_gone h1 (hg.again _) ho) (cutItems_unseen ho h2)
      · split at h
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
                exact unseen_items (pieces_gone h1 hg ho) (cutItems_unseen ho h2)

theorem cutItems_split {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} {c : Cut} {names : List String} (hc : c.closes = some names) {post : List Cut} :
    ∀ {pre : List Cut} {st : Cutting} {pos : Nat} {xs : List Char} {its : List Script.Item}, cutItems served w sql loops st pos xs (pre ++ c :: post) = .ok its →
      ∃ its1 its2 st' pos' xs', its = its1 ++ its2 ∧ cutItems served w sql loops (Cutting.close st' names) pos' xs' post = .ok its2
  | [], st, pos, xs, its, h => by
    simp only [List.nil_append, cutItems_cons, hc] at h
    exact ⟨[], its, st, pos, xs, rfl, h⟩
  | d :: pre, st, pos, xs, its, h => by
    have step : ∀ {st pos xs rest}, cutItems served w sql loops st pos xs (pre ++ c :: post) = .ok rest → ∀ js, ∃ its1 its2 st' pos' xs',
        js ++ rest = its1 ++ its2 ∧ cutItems served w sql loops (Cutting.close st' names) pos' xs' post = .ok its2 := fun h js => by
      obtain ⟨a, b, st', pos', xs', rfl, h2⟩ := cutItems_split hc h
      exact ⟨js ++ a, b, st', pos', xs', by simp, h2⟩
    simp only [List.cons_append, cutItems_cons] at h
    split at h
    · exact step h []
    · split at h
      · obtain ⟨y, h1, h⟩ := bind_ok.1 h
        obtain ⟨rest, h2, h⟩ := bind_ok.1 h
        cases h
        exact step h2 _
      · split at h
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
                exact step h2 _

/-- **What ended is not seen.**

題名: ブロックの終わりより後ろの文では、そのブロックで宣言した変数は、Flowtract が作る名前のものを除き、同じ名前が再び宣言されるまで、見えなくする変数に入っている

`its2` は、`c` より後ろの部分から作った文のすべてである（`cutItems`）。何も読まない文（`SELECT 1`）は除く。見えなくする変数が、解析の要求に渡す変数の中に無いことは、`hidden_unseen` が述べる。

変数:
* `served` — 契約が宣言した、スクリプトの外の処理の効果
* `w` — ジョブの文字列をつないだもとの文字列
* `sql` — スクリプトの文字列
* `loops` — 繰り返しがあること
* `st`、`pos`、`xs` — 切り出しの始まり
* `pre`、`post` — ブロックの終わりより前と後ろの、切り出すもの
* `c` — ブロックの終わり
* `names` — ブロックで宣言した変数
* `n` — そのうちの 1 つの名前（小文字）
* `its` — 作った文 -/
theorem ended_hidden {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} {st : Cutting} {pos : Nat} {xs : List Char} {pre post : List Cut} {c : Cut}
    {names : List String} {n : String} {its : List Script.Item} (h : cutItems served w sql loops st pos xs (pre ++ c :: post) = .ok its) (hc : c.closes = some names)
    (hn : n ∈ names.map variableKey) (ho : Dynamic.isOwn n = false) :
    ∃ its1 its2, its = its1 ++ its2 ∧ Unseen n its2 ∧ ∃ st' pos' xs', cutItems served w sql loops st' pos' xs' post = .ok its2 := by
  obtain ⟨a, b, st', pos', xs', rfl, h2⟩ := cutItems_split hc h
  exact ⟨a, b, rfl, cutItems_unseen ho h2 (close_gone _ hn), _, pos', xs', h2⟩

/-- 意味: 手続きの呼び出しが終わると、引数と、本体が宣言した変数は、終わった変数になること（`call_hidden` の補助）。

変数:
* `sql` — スクリプト
* `st` — 呼び出しの終わりの前に覚えていること
* `c` — 手続きの呼び出し
* `y` — 書き直した文と、その後に覚えていること
* `known` — 呼び出しの前に宣言されていた変数
* `n` — 変数の名前 -/
theorem call_ends {sql : String} {st : Cutting} {c : ProcCall} {y : Piece × List Piece × Cutting} {known : Declared}
    (h : backPieces sql st c = .ok y) (hf : (st.frames.head?.map (·.1)) = some known) {n : String} (hn : n ∈ st.known.map (·.1)) (hk : known.lookup n = none) :
    y.2.2.Gone n := by
  unfold backPieces at h
  split at h
  · cases h
  · rename_i known' texts kept frames e
    rw [e] at hf
    cases hf
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    cases h
    refine ⟨List.mem_append_left _ (List.mem_filter.2 ⟨hn, by simp [hk]⟩), List.lookup_eq_none_iff.2 fun p hp => ?_⟩
    exact List.lookup_eq_none_iff.1 hk p (List.mem_filter.1 hp).1

/-- 題名: 手続きの呼び出しより後ろの文では、引数と、本体が宣言した変数は、Flowtract が作る名前のものを除き、同じ名前が再び宣言されるまで、見えなくする変数に入っている

`rest` は、呼び出しの終わりより後ろの部分 `cs` から作った文のすべてである。

変数:
* `served` — 契約が宣言した、スクリプトの外の処理の効果
* `w` — ジョブの文字列をつないだもとの文字列
* `sql` — スクリプトの文字列
* `loops` — 繰り返しがあること
* `st`、`pos`、`xs` — 呼び出しの終わりの前に覚えていることと、位置
* `gate` — 呼び出しに付く条件
* `c` — 手続きの呼び出し
* `span` — 呼び出しの文の場所
* `cs` — 呼び出しの終わりより後ろの、切り出すもの
* `its` — 作った文
* `known` — 呼び出しの前に宣言されていた変数
* `n` — 引数か、本体が宣言した変数の名前（小文字） -/
theorem call_hidden {served : List Served} {w : JobTexts} {sql : String} {loops : Bool} {st : Cutting} {pos : Nat} {xs : List Char} {gate : Option Nat} {c : ProcCall}
    {span : Option (Nat × Nat)} {cs : List Cut} {its : List Script.Item} {known : Declared}
    (h : cutItems served w sql loops st pos xs (⟨gate, .plain (.back c), span, true⟩ :: cs) = .ok its) (hf : (st.frames.head?.map (·.1)) = some known)
    {n : String} (hn : n ∈ st.known.map (·.1)) (hk : known.lookup n = none) (ho : Dynamic.isOwn n = false) :
    ∃ js rest, its = js ++ rest ∧ Unseen n rest ∧ ∃ st', cutItems served w sql loops st' pos xs cs = .ok rest := by
  simp only [cutItems_cons, Cut.closes, Bool.true_or, ite_true] at h
  obtain ⟨y, h1, h⟩ := bind_ok.1 h
  obtain ⟨_, -, h1⟩ := bind_ok.1 h1
  obtain ⟨rest, h2, h⟩ := bind_ok.1 h
  cases h
  have e : st.again (.plain (.back c)) = st := by
    unfold Cutting.again
    simp only [Bool.not_false]
    rw [List.filter_eq_self.2 fun _ _ => rfl]
  rw [e] at h1
  simp only [Cut.pieces] at h1
  obtain ⟨_, -, h1⟩ := bind_ok.1 h1
  obtain ⟨_, h3, h1⟩ := bind_ok.1 h1
  cases h1
  exact ⟨_, rest, rfl, cutItems_unseen ho h2 (((call_ends h3 hf hn hk).known _ _).note _ _), _, h2⟩

end Flowtract.GoogleSql.Tree

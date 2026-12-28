import Flowtract.GoogleSql.Tree.Script.Steps

/-!
# Flowtract.GoogleSql.Tree.Script.Equiv — the nodes of a script have its outcomes

`script_nodes`: running the nodes of `Script.nodes` permits exactly the contents of the table the pipeline is about that the script
permits, and an error exactly where the script permits one. What the script has done before an error stays in the tables; the nodes
only say that there is an error, which no established pipeline has.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each Row)

/-! ## Names -/

section
variable {M : Meaning} {T T' : Tables} {p q : String → Bool} {σ τ : String → String}

theorem Command.rename_kept {c : Command} : (c.rename σ).kept = c.kept.map (·.map (·.rename σ)) := by
  cases c with
  | set ns q =>
    simp only [Command.rename, Command.kept, Option.map_some, List.map_map]
    show some (((ns.map σ).zip q.output).map _) = _
    rw [List.zip_map_left, List.map_map]; rfl
  | _ => rfl

theorem Command.ev_rename (hT : SameTables p σ T T') (hb : ∀ n, p n = true → τ (σ n) = n) : ∀ {c : Command}, c.only p = true → ∀ {res},
    (Command.Ev M T c res ↔ Command.Ev M T' (c.rename σ) res) := by
  have put : ∀ {ts E F r}, (∀ res, E res ↔ F res) → (Put ts E r ↔ Put ts F r) := fun h => exists_congr fun _ => and_congr_left fun _ => h _
  have hq : ∀ {q : Stmt}, q.scan.only p = true → ∀ res, Stmt.Ev M T q res ↔ Stmt.Ev M T' (q.rename σ) res := fun h _ => Stmt.ev_rename hT hb h
  intro c hc res
  induction c generalizing res with
  | gated f c ih =>
    simp only [Command.only, Bool.and_eq_true, List.all_eq_true] at hc
    have hf := hT.1 f hc.1.1
    have half : ∀ {T T' : Tables} {ρ : String → String} {ts : List Target} {r}, (∀ t ∈ ts, ∀ r, Put t.types (Stmt.Ev M T t.all) r → Put t.types (Stmt.Ev M T' (t.rename ρ).all) r) →
        Unmoved M T ts r → Unmoved M T' (ts.map (·.rename ρ)) r := by
      intro T T' ρ ts r ht h
      induction h with
      | nil => exact .nil
      | cons h1 _ ih => exact .cons (ht _ (.head _) _ h1) (ih fun t h => ht t (.tail _ h))
      | err h1 => exact .err (ht _ (.head _) _ h1)
      | later h1 _ ih => exact .later (ht _ (.head _) _ h1) (ih fun t h => ht t (.tail _ h))
    have back : ∀ {ts : List Target} {r}, (∀ t ∈ ts, ∀ r, Put t.types (Stmt.Ev M T' (t.rename σ).all) r → Put t.types (Stmt.Ev M T t.all) r) →
        Unmoved M T' (ts.map (·.rename σ)) r → Unmoved M T ts r := by
      intro ts
      induction ts with
      | nil => intro r _ h; cases h; exact .nil
      | cons t ts ih =>
        intro r ht h
        cases h with
        | cons h1 h2 => exact .cons (ht _ (.head _) _ h1) (ih (fun t h => ht t (.tail _ h)) h2)
        | err h1 => exact .err (ht _ (.head _) _ h1)
        | later h1 h2 => exact .later (ht _ (.head _) _ h1) (ih (fun t h => ht t (.tail _ h)) h2)
    have all : ∀ {ts}, c.kept = some ts → ∀ t ∈ ts, ∀ r, Put t.types (Stmt.Ev M T t.all) r ↔ Put t.types (Stmt.Ev M T' (t.rename σ).all) r := fun hk t ht r =>
      put (hq (q := t.all) (by simpa only [Target.all, Target.scan, Scan.only] using hc.2 t (by rw [hk]; exact ht)))
    constructor <;> intro h1
    · cases h1 with
      | taken h1 h2 h3 => exact .taken ((hf _).1 h1) h2 ((ih hc.1.2).1 h3)
      | shut h1 h2 h3 h4 => exact .shut ((hf _).1 h1) h2 (Command.rename_kept.trans (by rw [h3]; rfl)) (half (fun t h r => (all h3 t h r).1) h4)
      | flagErr h1 => exact .flagErr ((hf _).1 h1)
    · cases h1 with
      | taken h1 h2 h3 => exact .taken ((hf _).2 h1) h2 ((ih hc.1.2).2 h3)
      | shut h1 h2 h3 h4 =>
        rw [Command.rename_kept] at h3
        obtain ⟨ts, h5, rfl⟩ := Option.map_eq_some_iff.1 h3
        exact .shut ((hf _).2 h1) h2 h5 (back (fun t h r => (all h5 t h r).2) h4)
      | flagErr h1 => exact .flagErr ((hf _).2 h1)
  | dml t d =>
    simp only [Command.only, Bool.and_eq_true] at hc
    have h : ∀ {r}, Dml.Put M (.mk T []) t d r ↔ Dml.Put M (.mk T' []) (t.rename σ) (d.rename σ) r := put fun _ => Dml.ev_rename hT hb hc.1 hc.2
    constructor <;> intro h1 <;> cases h1 with
    | dml h1 => first | exact .dml (h.1 h1) | exact .dml (h.2 h1)
    | dmlErr h1 => first | exact .dmlErr (h.1 h1) | exact .dmlErr (h.2 h1)
  | create n m a q =>
    have h := fun {r} => put (ts := q.types) (r := r) (hq hc)
    constructor <;> intro h1 <;> cases h1 with
    | create h1 => first | exact .create (h.1 h1) | exact .create (h.2 h1)
    | createErr h1 => first | exact .createErr (h.1 h1) | exact .createErr (h.2 h1)
  | set ns q =>
    have h := fun {r} => put (ts := q.types) (r := r) (hq hc)
    constructor <;> intro h1 <;> cases h1 with
    | set h1 => first | exact .set (h.1 h1) | exact .set (h.2 h1)
    | setErr h1 => first | exact .setErr (h.1 h1) | exact .setErr (h.2 h1)
  | query _ q =>
    have h := fun {r} => put (ts := q.types) (r := r) (hq hc)
    constructor <;> intro h1 <;> cases h1 with
    | query h1 => first | exact .query (h.1 h1) | exact .query (h.2 h1)
    | queryErr h1 => first | exact .queryErr (h.1 h1) | exact .queryErr (h.2 h1)
  | assert q =>
    have h := hq hc
    constructor <;> intro h1 <;> cases h1 with
    | assert h1 => first | exact .assert ((h _).1 h1) | exact .assert ((h _).2 h1)
    | assertFails h1 h2 => first | exact .assertFails ((h _).1 h1) h2 | exact .assertFails ((h _).2 h1) h2
    | assertErr h1 => first | exact .assertErr ((h _).1 h1) | exact .assertErr ((h _).2 h1)
  | empty | drop => constructor <;> intro h1 <;> cases h1 <;> constructor

theorem Command.rename_only (hq : ∀ n, p n = true → q (σ n) = true) {c : Command} (hc : c.only p = true) : (c.rename σ).only q = true := by
  induction c with
  | gated f c ih =>
    simp only [Command.only, Bool.and_eq_true] at hc
    simp only [Command.rename, Command.only, Bool.and_eq_true]
    refine ⟨⟨hq _ hc.1.1, ih hc.1.2⟩, ?_⟩
    have h := hc.2
    rw [List.all_eq_true] at h ⊢
    intro t ht
    rw [Command.rename_kept] at ht
    cases hk : c.kept with
    | none => rw [hk] at ht; cases ht
    | some ts =>
      rw [hk] at ht h
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact hq _ (h u hu)
  | dml t d =>
    simp only [Command.only, Bool.and_eq_true] at hc
    simp only [Command.rename, Command.only, Bool.and_eq_true]
    exact ⟨hq _ hc.1, Dml.rename_only hq hc.2⟩
  | create | set | assert | query => exact Scan.rename_only hq _ hc
  | empty | drop => rfl

theorem Command.rename_writes {c : Command} : (c.rename σ).writes.length = c.writes.length := by
  induction c with
  | gated _ _ ih => exact ih
  | set => exact List.length_map ..
  | _ => rfl
theorem Command.rename_types {c : Command} : (c.rename σ).types = c.types := by
  induction c with
  | gated _ _ ih => exact ih
  | _ => rfl

end

/-! ## What the translation knows -/

/-- 意味: スクリプトの前の内容を、文が読む名前で読んだもの。 -/
def before (T : Tables) (its : List (String × Item)) (start : Names) (M : Meaning) : Tables := fun n => seen T M its (start.now n)

/-- 意味: 翻訳が知っていること `s` が、スクリプトの状態 `st` と、実行したノードの内容 `its` に合うこと。 -/
structure Keeps (T : Tables) (its0 : List (String × Item)) (start s : Names) (st : State) (its : List (String × Item)) : Prop where
  same : ∀ n, s.reads [] n = true → ∀ m r, st.tables (before T its0 start m) n r ↔ seen T m its (s.now n) r
  wrote : ∀ n rows, st.lookup n = some (some rows) → ∃ m, s.cur.lookup n = some m ∧ its.lookup m = some (.table rows)
  old : ∀ n, st.lookup n = none → s.cur.lookup n = start.cur.lookup n ∧ s.has.lookup n = start.has.lookup n
  has : ∀ n c, st.lookup n = some c → s.has.lookup n = some c.isSome
  typed : ∀ n ts, s.types.lookup n = some ts → (s.cur.lookup n).isSome = true ∧ (∀ q, its.lookup (s.now n) ≠ some (.view q)) ∧
    ∀ m, Fits ts (seen T m its (s.now n))
  made : ∀ n ∈ s.made, ∃ m rows, s.cur.lookup n = some m ∧ its.lookup m = some (.table rows)
  used : ∀ c ∈ s.cur, c.2 ∈ s.used
  nodup : (s.cur.map (·.2)).Nodup

/-- 意味: スクリプトの前に分かっているとしたことが、正しいこと。行を変えうるテーブルの内容は、書いてある型のテーブルに書き込んだ
ままの値を持つ。 -/
def Names.Right (T : Tables) (its : List (String × Item)) (start : Names) : Prop :=
  ∀ n ts, start.types.lookup n = some ts → (∀ q, its.lookup (start.now n) ≠ some (.view q)) ∧ ∀ m, Fits ts (seen T m its (start.now n))

variable {T : Tables} {M : String → Meaning} {its0 its : List (String × Item)} {start s s' : Names} {st : State}

theorem Keeps.there (h : Keeps T its0 start s st its) (n : String) (p : Bool) : st.has (start.has.lookup ·) n p = s.there n p := by
  unfold State.has Names.there
  cases h1 : st.lookup n with
  | none =>
    show (start.has.lookup n).or _ = _
    rw [← (h.old n h1).2]; cases s.has.lookup n <;> rfl
  | some c => rw [h.has n c h1]

theorem Names.now_cur {n m : String} (h : s.cur.lookup n = some m) : s.now n = m := by simp [Names.now, h]
theorem Names.now_none {n : String} (h : s.cur.lookup n = none) : s.now n = n := by simp [Names.now, h]

theorem lookup_in {α : Type} {l : List (String × α)} {n : String} {a : α} (h : l.lookup n = some a) : (n, a) ∈ l := by
  obtain ⟨l1, l2, h1, _⟩ := List.lookup_eq_some_iff.1 h
  exact h1 ▸ by simp

theorem Keeps.back (h : Keeps T its0 start s st its) {new : List String} {n : String} (hr : s.reads new n = true) : s.back (s.now n) = n := by
  simp only [Names.reads, Bool.and_eq_true, Bool.or_eq_true] at hr
  cases h1 : s.cur.lookup n with
  | some m =>
    rw [Names.now_cur h1]
    have h2 := lookup_in h1
    unfold Names.back
    cases h3 : s.cur.find? (fun c => c.2 = m) with
    | none => have := List.find?_eq_none.1 h3 _ h2; simp at this
    | some c =>
      have h4 : c.2 = m := by simpa using List.find?_some h3
      have h5 := List.mem_of_find?_eq_some h3
      have h6 : c = (n, m) := inj_of_nodup h.nodup h5 h2 h4
      rw [h6]; rfl
  | none =>
    rw [Names.now_none h1]
    rw [h1] at hr
    have h2 : n ∉ s.used := fun h2 => by simp [h2] at hr
    unfold Names.back
    rw [List.find?_eq_none.2 fun c hc => ?_]
    · rfl
    · simp only [decide_eq_true_eq]; exact fun he => h2 (he ▸ h.used c hc)
where
  inj_of_nodup : ∀ {l : List (String × String)} {a b : String × String}, (l.map (·.2)).Nodup → a ∈ l → b ∈ l → a.2 = b.2 → a = b
    | c :: l, a, b, hn, ha, hb, h => by
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
      · rw [ha', hb']
      · subst ha'; exact absurd (List.mem_map.2 ⟨b, hb', h.symm⟩ : a.2 ∈ l.map (·.2)) hn.1
      · subst hb'; exact absurd (List.mem_map.2 ⟨a, ha', h⟩ : b.2 ∈ l.map (·.2)) hn.1
      · exact inj_of_nodup hn.2 ha' hb' h

/-- A name that may be read is none of the new ones. -/
theorem Keeps.now_new (h : Keeps T its0 start s st its) {new : List String} (hf : ∀ n ∈ new, n ∉ s.used) {n : String}
    (hr : (s.cur.lookup n).isSome = true ∨ n ∉ new) : s.now n ∉ new := by
  cases h1 : s.cur.lookup n with
  | some m => rw [Names.now_cur h1]; exact fun h2 => hf _ h2 (h.used _ (lookup_in h1))
  | none => rw [Names.now_none h1]; simpa [h1] using hr

theorem lookup_map_append {α β : Type} {f : α → β} {g : α → String} {n : String} {l : List (String × β)} : ∀ {ks : List α},
    (ks.map (fun k => (g k, f k)) ++ l).lookup n = match ks.find? (fun k => g k = n) with | some k => some (f k) | none => l.lookup n
  | [] => rfl
  | k :: ks => by
    rw [List.map_cons, List.cons_append, List.lookup_cons, List.find?_cons]
    by_cases hk : g k = n
    · simp [hk]
    · rw [beq_eq_false_iff_ne.2 (Ne.symm hk)]
      simp only [hk, decide_false]
      exact lookup_map_append

/-- The first columns of a row that was written. -/
theorem write_prefix {r vs : Row} {ts : List SqlType} (h : Row.write r ts = some r) (hl : vs.length = ts.length) (hv : ∀ i < ts.length, store r i = vs[i]?) :
    Row.write vs ts = some vs := by
  have h1 : r.take ts.length = vs := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    split
    · exact hv i (by assumption)
    · rw [List.getElem?_eq_none (by omega)]
  have h2 : r = vs ++ r.drop ts.length := by rw [← h1]; exact (List.take_append_drop ..).symm
  have h3 := write_append (a := vs) (b := r.drop ts.length) (us := []) hl
  rw [List.append_nil, ← h2, h] at h3
  obtain ⟨a, h4, h5⟩ := Option.bind_eq_some_iff.1 h3.symm
  obtain ⟨b, _, h6⟩ := Option.map_eq_some_iff.1 h5
  rw [h4]
  rw [h2] at h6
  exact congrArg some (List.append_inj_left h6 (written_len h4))

/-- **What is known after a statement that wrote.** -/
theorem Keeps.write (h : Keeps T its0 start s st its) {c : Command} {version : String → String} {new : List String} {rs : List (List (List Value))}
    {extra : List (String × Item)} {ks : List (String × List SqlType × List (List Value))} (h1 : ks.map (·.1) = c.writes) (h2 : ks.map (·.2.1) = c.types)
    (h3 : ks.map (·.2.2) = rs) (h4 : ∀ k ∈ ks, ∀ r ∈ k.2.2, Row.write r k.2.1 = some r) (hx : Extra new (c.writes.map version) rs extra)
    (hf : ∀ n ∈ new, n ∉ s.used) (hv : ∀ v ∈ c.writes.map version, v ∈ new) (hvn : (c.writes.map version).Nodup) :
    Keeps T its0 start (s.after c (c.writes.map version) new) (c.writes.zip (rs.map some) ++ st) (extra ++ its) := by
  have e1 : c.writes.zip (rs.map some) = ks.map fun k => (k.1, some k.2.2) := by
    rw [← h1, ← h3, List.map_map, List.zip_map']; try rfl
  have e2 : c.writes.zip (c.writes.map version) = ks.map fun k => (k.1, version k.1) := by
    rw [← h1, List.map_map, List.zip_map']; try rfl
  have e3 : c.writes.map (·, true) = ks.map fun k => (k.1, true) := by rw [← h1, List.map_map]; rfl
  have e4 : c.writes.zip c.types = ks.map fun k => (k.1, k.2.1) := by rw [← h1, ← h2, List.zip_map']
  have l1 := fun n => lookup_map_append (f := fun k : String × List SqlType × List (List Value) => some k.2.2) (g := (·.1)) (n := n) (l := st) (ks := ks)
  have l2 := fun n => lookup_map_append (f := fun k : String × List SqlType × List (List Value) => version k.1) (g := (·.1)) (n := n) (l := s.cur) (ks := ks)
  have l3 := fun n => lookup_map_append (f := fun _ : String × List SqlType × List (List Value) => true) (g := (·.1)) (n := n) (l := s.has) (ks := ks)
  have l4 := fun n => lookup_map_append (f := fun k : String × List SqlType × List (List Value) => k.2.1) (g := (·.1)) (n := n) (l := s.types) (ks := ks)
  rw [← e1] at l1
  have c2 : ∀ n, (s.after c (c.writes.map version) new).cur.lookup n =
      match ks.find? (fun k => k.1 = n) with | some k => some (version k.1) | none => s.cur.lookup n := fun n => by
    show (c.writes.zip _ ++ s.cur).lookup n = _
    rw [e2, l2 n]; cases ks.find? (fun k => k.1 = n) <;> rfl
  have c3 : ∀ n, (s.after c (c.writes.map version) new).has.lookup n =
      match ks.find? (fun k => k.1 = n) with | some k => some (true) | none => s.has.lookup n := fun n => by
    show (c.writes.map _ ++ s.has).lookup n = _
    rw [e3, l3 n]; cases ks.find? (fun k => k.1 = n) <;> rfl
  have c4 : ∀ n, (s.after c (c.writes.map version) new).types.lookup n =
      match ks.find? (fun k => k.1 = n) with | some k => some (k.2.1) | none => s.types.lookup n := fun n => by
    show (c.writes.zip _ ++ s.types).lookup n = _
    rw [e4, l4 n]; cases ks.find? (fun k => k.1 = n) <;> rfl
  have hver : ∀ k ∈ ks, version k.1 ∈ new := fun k hk => hv _ (List.mem_map.2 ⟨k.1, h1 ▸ List.mem_map.2 ⟨k, hk, rfl⟩, rfl⟩)
  have hrow : ∀ k ∈ ks, (extra ++ its).lookup (version k.1) = some (.table k.2.2) := by
    intro k hk
    have : (version k.1, k.2.2) ∈ (c.writes.map version).zip rs := by
      rw [← h1, ← h3, List.map_map, List.zip_map']; exact List.mem_map.2 ⟨k, hk, rfl⟩
    rw [List.lookup_append, hx.holds _ this]; rfl
  have hlow : ∀ {n}, n ∉ new → (extra ++ its).lookup n = its.lookup n := by
    intro n hn
    rw [List.lookup_append, List.lookup_eq_none_iff.2 fun e he => ?_]
    · rfl
    · exact bne_iff_ne.2 (fun h5 : n = e.1 => hn (by rw [h5]; exact (hx.names e he).1))
  have hseen : ∀ {n m r}, n ∉ new → (seen T m (extra ++ its) n r ↔ seen T m its n r) :=
    fun hn => seen_extra fun e he h5 => hn (by rw [← h5]; exact (hx.names e he).1)
  constructor
  · intro n hr m r
    simp only [Names.reads, c2, c3, Bool.and_eq_true, Bool.or_eq_true, List.nil_append] at hr
    unfold State.tables
    rw [l1]
    cases hk : ks.find? (fun k => k.1 = n) with
    | some k =>
      have h5 := List.mem_of_find?_eq_some hk
      rw [Names.now_cur (m := version k.1) (by rw [c2, hk]), seen_table (hrow k h5)]
    | none =>
      simp only [hk] at hr
      have h6 : (s.cur.lookup n).isSome = true ∨ n ∉ new ++ s.used := by simpa [Names.after] using hr.2
      have h7 : s.reads [] n = true := by
        simp only [Names.reads, Bool.and_eq_true, Bool.or_eq_true, List.nil_append]
        refine ⟨hr.1, h6.imp id fun h8 => ?_⟩
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        exact fun h9 => h8 (List.mem_append_right _ h9)
      have h8 : (s.after c (c.writes.map version) new).now n = s.now n := by simp [Names.now, c2, hk]
      rw [h8, hseen (h.now_new hf (h6.imp id fun h8 h9 => h8 (List.mem_append_left _ h9))), ← h.same n h7 m r]
      rfl
  · intro n rows h5
    rw [l1] at h5
    cases hk : ks.find? (fun k => k.1 = n) with
    | some k =>
      rw [hk] at h5; cases h5
      exact ⟨version k.1, by rw [c2, hk], hrow k (List.mem_of_find?_eq_some hk)⟩
    | none =>
      rw [hk] at h5
      obtain ⟨m, h6, h7⟩ := h.wrote n rows h5
      exact ⟨m, by rw [c2, hk]; exact h6, by rw [hlow fun h8 => hf _ h8 (h.used _ (lookup_in h6))]; exact h7⟩
  · intro n h5
    rw [l1] at h5
    cases hk : ks.find? (fun k => k.1 = n) with
    | some k => rw [hk] at h5; cases h5
    | none => rw [hk] at h5; rw [c2, c3, hk]; exact h.old n h5
  · intro n a h5
    rw [l1] at h5
    cases hk : ks.find? (fun k => k.1 = n) with
    | some k => rw [hk] at h5; cases h5; rw [c3, hk]; rfl
    | none => rw [hk] at h5; rw [c3, hk]; exact h.has n a h5
  · intro n ts h5
    rw [c4] at h5
    cases hk : ks.find? (fun k => k.1 = n) with
    | some k =>
      rw [hk] at h5; cases h5
      have h6 := List.mem_of_find?_eq_some hk
      have h7 : (s.after c (c.writes.map version) new).cur.lookup n = some (version k.1) := by rw [c2, hk]
      rw [Names.now_cur h7, h7]
      refine ⟨rfl, fun q h8 => ?_, fun m l h8 r hr vs hl hvs => ?_⟩
      · rw [hrow k h6] at h8; cases h8
      · cases (seen_table (hrow k h6)).1 h8
        obtain ⟨r0, h9, rfl⟩ := List.mem_map.1 hr
        have h10 := h4 k h6 r0 h9
        exact write_prefix h10 hl hvs
    | none =>
      rw [hk] at h5
      obtain ⟨h6, h7, h8⟩ := h.typed n ts h5
      have h9 : (s.after c (c.writes.map version) new).now n = s.now n := by simp [Names.now, c2, hk]
      have h10 := h.now_new hf (.inl h6)
      rw [h9, c2, hk, hlow h10]
      exact ⟨h6, h7, fun m l h11 => h8 m l ((hseen h10).1 h11)⟩
  · intro n hn
    cases hk : ks.find? (fun k => k.1 = n) with
    | some k => exact ⟨version k.1, k.2.2, by rw [c2, hk], hrow k (List.mem_of_find?_eq_some hk)⟩
    | none =>
      have h5 : n ∉ c.writes := fun h5 => by
        obtain ⟨k, h6, h7⟩ := List.mem_map.1 (h1 ▸ h5)
        simpa [h7] using List.find?_eq_none.1 hk k h6
      obtain ⟨m, rows, h6, h7⟩ := h.made n ((List.mem_append.1 hn).resolve_left h5)
      exact ⟨m, rows, by rw [c2, hk]; exact h6, by rw [hlow fun h8 => hf _ h8 (h.used _ (lookup_in h6))]; exact h7⟩
  · intro a ha
    simp only [Names.after] at ha ⊢
    rcases List.mem_append.1 ha with ha | ha
    · exact List.mem_append_left _ (hv _ (List.of_mem_zip ha).2)
    · exact List.mem_append_right _ (h.used a ha)
  · simp only [Names.after]
    rw [List.map_append, List.map_snd_zip (by simp), List.nodup_append]
    refine ⟨hvn, h.nodup, fun a ha b hb he => ?_⟩
    obtain ⟨d, h5, rfl⟩ := List.mem_map.1 hb
    exact hf _ (hv _ ha) (he ▸ h.used d h5)

/-! ## One statement -/

/-- 意味: 文 1 つの翻訳が合っていること。ノードを実行した後の内容は、文の後の状態に合い、どちらの結果にも相手があり、エラーになりうる
のは、文がエラーになりうるときである。後の内容は、`T` のほかのどんな外の内容 `T'` についても、翻訳が知っていることに合う。文ごとに外の内容が違ってよい実行（`Script.steps_at`）が使う。 -/
structure StepOk (T : Tables) (M : String → Meaning) (its0 : List (String × Item)) (start s s' : Names) (st : State) (its : List (String × Item)) (c : Command)
    (ns : List Node) (m : String) : Prop where
  back : ∀ its', Nodes.Ev T M its ns (.ok its') →
    ∃ st', Step.Ev (M m) (start.has.lookup ·) (before T its0 start (M m)) st c (.ok st') ∧ Keeps T its0 start s' st' its'
  forth : ∀ st', Step.Ev (M m) (start.has.lookup ·) (before T its0 start (M m)) st c (.ok st') →
    ∃ its', Nodes.Ev T M its ns (.ok its') ∧ ∀ T', Keeps T' its0 start s st its → Keeps T' its0 start s' st' its'
  err : (∃ e, Nodes.Ev T M its ns (.error e)) ↔ ∃ e, Step.Ev (M m) (start.has.lookup ·) (before T its0 start (M m)) st c (.error e)

theorem write_spec {may : List String} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String}
    (hw : c.write may s version h = .ok (ns, m, s')) :
    let vers := c.writes.map version
    let c' := c.rename s.now
    let new := (c'.nodes vers h).1.map (·.name)
    ns = (c'.nodes vers h).1 ∧ m = (c'.nodes vers h).2 ∧ s' = s.after c vers new ∧ c.fits s = true ∧ c'.sound = true ∧ (c.only (s.reads new) = true ∧ s.reads new Core.workName = true ∧ s.now Core.workName = Core.workName) ∧
      new.Nodup ∧ vers.Nodup ∧ (∀ n ∈ new, n ∉ s.used) ∧ ∀ v ∈ vers, v ∈ new := by
  intro vers c' new
  unfold Command.write at hw
  simp only [bind, Except.bind, noScript, refuse] at hw
  repeat' split at hw
  all_goals first | (cases hw; done) | skip
  rename_i w1 w2 w3 w4
  cases hw
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq] at w1 w2 w3 w4
  exact ⟨rfl, rfl, rfl, w1, w2, ⟨w3.1.1, w3.1.2, w3.2⟩, w4.1.1.1.1, w4.1.1.1.2, w4.1.2, w4.2⟩

theorem runs_iff {c : Command} {E : String → Option Bool} (hd : ∀ n q, c ≠ .drop n q) :
    c.runs E st ↔ ∀ n m p, c.creates = some (n, m, p) → m = .replace ∨ st.has E n p ≠ some true := by
  cases c with
  | drop n q => exact absurd rfl (hd n q)
  | create | empty => simp [Command.runs, Command.creates]
  | _ => simp [Command.runs, Command.creates]

theorem write_step (hP : ∀ n, Helpers (M n)) {may : List String} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String}
    (hw : c.write may s version h = .ok (ns, m, s')) (hk : Keeps T its0 start s st its) (hd : ∀ n q, c ≠ .drop n q)
    (hc : ∀ n md p, c.creates = some (n, md, p) → md = .replace ∨ s.there n p = some false) : StepOk T M its0 start s s' st its c ns m := by
  obtain ⟨rfl, rfl, rfl, w1, w2, ⟨w3, wr, wn⟩, w4, w5, w6, w7⟩ := write_spec hw
  let vers := c.writes.map version
  let c' := c.rename s.now
  let new := (c'.nodes vers h).1.map (·.name)
  let m := (c'.nodes vers h).2
  have hr : ∀ {n}, s.reads new n = true → s.now n ∉ new ∧ s.reads [] n = true := by
    intro n hn
    simp only [Names.reads, Bool.and_eq_true, Bool.or_eq_true, List.nil_append] at hn ⊢
    have h1 : (s.cur.lookup n).isSome = true ∨ n ∉ new ++ s.used := by simpa using hn.2
    refine ⟨hk.now_new w6 (h1.imp id fun h2 h3 => h2 (List.mem_append_left _ h3)), hn.1, h1.imp id fun h2 => ?_⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    exact fun h3 => h2 (List.mem_append_right _ h3)
  have hev : ∀ {res}, Command.Ev (M m) (st.tables (before T its0 start (M m))) c res ↔ Command.Ev (M m) (seen T (M m) its) c' res :=
    Command.ev_rename (p := s.reads new) (τ := s.back) ⟨fun n hn r => hk.same n (hr hn).2 (M m) r, wr, wn⟩ (fun n hn => hk.back hn) w3
  have hdml : ∀ t d, (c' = .dml t d ∨ ∃ f, c' = .gated f (.dml t d)) → (∀ q, its.lookup t.name ≠ some (.view q)) ∧ t.Settled (M m) (.mk (seen T (M m) its) []) := by
    have one : ∀ {t0 d0}, (Command.dml t0 d0).fits s = true → ((Command.dml t0 d0).rename s.now).sound = true →
        (∀ q, its.lookup (s.now t0.name) ≠ some (.view q)) ∧ (t0.rename s.now).Settled (M m) (.mk (seen T (M m) its) []) := by
      intro t0 d0 w1 w2
      obtain ⟨_, h2, h3⟩ := hk.typed t0.name t0.types (by simpa [Command.fits] using w1)
      simp only [Command.rename, Command.sound, Bool.and_eq_true] at w2
      exact ⟨h2, settled_of (Target.sound_iff.1 w2.1) (h3 _)⟩
    rintro t d (he | ⟨f, he⟩) <;> change c.rename s.now = _ at he
    · cases c with
      | dml t0 d0 => cases he; exact one w1 w2
      | _ => cases he
    · cases c with
      | gated f0 c0 =>
        cases c0 with
        | dml t0 d0 =>
          cases he
          simp only [Command.fits, Bool.and_eq_true] at w1
          change (Command.gated _ _).sound = true at w2
          simp only [Command.sound, Bool.and_eq_true] at w2
          exact one (by simpa [Command.fits] using w1.1.2) w2.1
        | _ => cases he
      | _ => cases he
  have hflag : ∀ f d, c' = .gated f d → ∃ rows, its.lookup f = some (.table rows) := by
    intro f d he
    change c.rename s.now = _ at he
    cases c with
    | gated f0 c0 =>
      cases he
      simp only [Command.fits, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at w1
      obtain ⟨m, rows, h1, h2⟩ := hk.made f0 w1.1.1.1
      exact ⟨rows, by rw [Names.now_cur h1]; exact h2⟩
    | _ => cases he
  have hkt : ∀ f d, c' = .gated f d → ∀ t ∈ d.kept.getD [], ∀ q, its.lookup t.name ≠ some (.view q) := by
    intro f d he t ht
    change c.rename s.now = _ at he
    cases c with
    | gated f0 c0 =>
      cases he
      simp only [Command.fits, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at w1
      rw [Command.rename_kept] at ht
      cases h1 : c0.kept with
      | none => rw [h1] at ht; cases ht
      | some ts =>
        rw [h1] at ht w1
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        exact (hk.typed u.name u.types (w1.2 u hu)).2.1
    | _ => cases he
  have hcar := command_carries (its := its) (T := T) hP (c := c') (vers := vers) (h := h) w2 (fun n q he => by
      change c.rename s.now = _ at he
      cases c <;> first | exact hd _ _ rfl | cases he)
    (by rw [Command.rename_writes]; exact List.length_map ..) w4
    (Command.rename_only (p := s.reads new) (fun n hn => by have := (hr hn).1; simpa [new, c', vers] using this) w3) (by have := (hr wr).1; rwa [wn] at this) hflag hkt hdml
  have hrun : c.runs (start.has.lookup ·) st := (runs_iff hd).2 fun n md p h1 => (hc n md p h1).imp id fun h2 h3 => (by rw [hk.there, h2] at h3; cases h3)
  have keep : ∀ {rs extra}, Command.Ev (M m) (seen T (M m) its) c' (.ok rs) → Extra new vers rs extra → ∀ {T'}, Keeps T' its0 start s st its →
      Keeps T' its0 start (s.after c vers new) (c.writes.zip (rs.map some) ++ st) (extra ++ its) := by
    intro rs extra h1 hx T' hk
    obtain ⟨ks, k1, k2, k3, k4⟩ := command_typed w2 h1 (names := c.writes) Command.rename_writes.symm
    exact hk.write k1 (k2.trans Command.rename_types) k3 k4 hx w6 w7 w5
  constructor
  · intro its' h1
    obtain ⟨rs, extra, h2, rfl, h3⟩ := hcar.back _ h1
    exact ⟨_, .run hrun (hev.2 h2), keep h2 h3 hk⟩
  · intro st' h1
    cases h1 with
    | run _ h2 =>
      obtain ⟨extra, h3, h4⟩ := hcar.forth _ (hev.1 h2)
      exact ⟨_, h3, fun _ => keep (hev.1 h2) h4⟩
    | keep h2 h3 =>
      rcases hc _ _ _ h2 with h4 | h4
      · cases h4
      · exact absurd ((hk.there _ _).trans h4) h3
    | drop => exact absurd rfl (hd _ _)
  · refine hcar.err.trans ⟨fun ⟨e, h1⟩ => ⟨e, .fail hrun (hev.2 h1)⟩, fun ⟨e, h1⟩ => ?_⟩
    cases h1 with
    | fail _ h2 => exact ⟨e, hev.1 h2⟩
    | there h2 h3 =>
      rcases hc _ _ _ h2 with h4 | h4
      · cases h4
      · exact absurd ((hk.there _ _).trans h4) h3
    | dropErr => exact absurd rfl (hd _ _)

theorem Keeps.drop (h : Keeps T its0 start s st its) (n : String) : Keeps T its0 start { s with has := (n, false) :: s.has } ((n, none) :: st) its := by
  have hne : ∀ {α : Type} {a : α} {l : List (String × α)} {k : String}, k ≠ n → ((n, a) :: l).lookup k = l.lookup k := by
    intro α a l k hk; rw [List.lookup_cons, beq_eq_false_iff_ne.2 hk]
  have heq : ∀ {α : Type} {a : α} {l : List (String × α)}, ((n, a) :: l).lookup n = some a := by intro α a l; simp [List.lookup]
  refine ⟨fun k hr m r => ?_, fun k rows h1 => ?_, fun k h1 => ?_, fun k c h1 => ?_, h.typed, h.made, h.used, h.nodup⟩
  · by_cases hk : k = n
    · subst hk; simp [Names.reads, heq] at hr
    · have h1 := h.same k (by simpa only [Names.reads, hne hk] using hr) m r
      simp only [State.tables, hne hk] at h1 ⊢
      exact h1
  · by_cases hk : k = n
    · subst hk; rw [heq] at h1; cases h1
    · rw [hne hk] at h1; exact h.wrote k rows h1
  · by_cases hk : k = n
    · subst hk; rw [heq] at h1; cases h1
    · rw [hne hk] at h1; exact ⟨(h.old k h1).1, by rw [hne hk]; exact (h.old k h1).2⟩
  · by_cases hk : k = n
    · subst hk; rw [heq] at h1 ⊢; cases h1; rfl
    · rw [hne hk] at h1 ⊢; exact h.has k c h1

theorem step_ok (hP : ∀ n, Helpers (M n)) {may : List String} {version : String → String} {h : String} {c : Command} {ns : List Node} {m : String}
    (hs : c.step may s version h = .ok (ns, m, s')) (hk : Keeps T its0 start s st its) : StepOk T M its0 start s s' st its c ns m := by
  by_cases hdr : ∃ n q, c = .drop n q
  · obtain ⟨n, q, rfl⟩ := hdr
    simp only [Command.step] at hs
    split at hs
    · cases hs
    · split at hs
      · rename_i h1
        cases hs
        have h2 : q = true ∨ st.has (start.has.lookup ·) n false = some true := by rw [hk.there]; simpa using h1
        refine ⟨fun its' h3 => ?_, fun st' h3 => ?_, ?_⟩
        · cases nodes_nil.1 h3
          exact ⟨_, .drop (h2.imp id fun h4 h5 => by rw [h4] at h5; cases h5), hk.drop n⟩
        · cases h3 with
          | drop => exact ⟨_, .nil, fun _ hk => hk.drop n⟩
          | run h4 => exact h4.elim
          | keep h4 => cases h4
        · refine ⟨fun ⟨e, h3⟩ => (by cases h3), fun ⟨e, h3⟩ => ?_⟩
          cases h3 with
          | dropErr h4 => exact absurd (h2.resolve_left (by decide)) h4
          | fail h4 => exact h4.elim
          | there h4 => cases h4
      · cases hs
  · have hd : ∀ n q, c ≠ .drop n q := fun n q he => hdr ⟨n, q, he⟩
    have hs' : (match c.creates with
      | some (n, m, p) =>
        if m = CreateMode.replace || s.there n p == some false then c.write may s version h
        else if m = CreateMode.keep && s.there n p == some true then .ok ([], h, s)
        else noScript "CREATE TABLE" n "OR REPLACE, or a table that is known not to exist"
      | none => c.write may s version h) = .ok (ns, m, s') := by
      cases c <;> first | exact absurd rfl (hd _ _) | exact hs
    clear hs
    split at hs'
    · rename_i n md p h1
      split at hs'
      · rename_i h2
        refine write_step hP hs' hk hd fun n' md' p' h3 => ?_
        rw [h1] at h3; cases h3
        simpa using h2
      · split at hs'
        · rename_i h2 h3
          cases hs'
          have h3 : md = .keep ∧ s.there n p = some true := by simpa using h3
          obtain ⟨rfl, hth⟩ := h3
          have h4 : ¬ c.runs (start.has.lookup ·) st := fun h5 => by
            rcases (runs_iff hd).1 h5 _ _ _ h1 with h6 | h6
            · cases h6
            · exact h6 ((hk.there _ _).trans hth)
          refine ⟨fun its' h5 => ?_, fun st' h5 => ?_, ?_⟩
          · cases nodes_nil.1 h5
            exact ⟨st, .keep h1 (by rw [hk.there, hth]; decide), hk⟩
          · cases h5 with
            | run h6 => exact absurd h6 h4
            | keep => exact ⟨its, .nil, fun _ hk => hk⟩
            | drop => exact absurd rfl (hd _ _)
          · refine ⟨fun ⟨e, h5⟩ => (by cases h5), fun ⟨e, h5⟩ => ?_⟩
            cases h5 with
            | fail h6 => exact absurd h6 h4
            | there h6 => rw [h1] at h6; cases h6
            | dropErr => exact absurd rfl (hd _ _)
        · cases hs'
    · rename_i h1
      exact write_step hP hs' hk hd fun n md p h2 => by rw [h1] at h2; cases h2

/-! ## A script -/

/-- 意味: 文ごとの、使う関数の意味と文。`ms` は、文の式を計算するノードの名前。 -/
def withMeaning (M : String → Meaning) (ms : List String) (cs : List Command) : List (Meaning × Command) := (ms.map M).zip cs

theorem steps_ok (hP : ∀ n, Helpers (M n)) {may : List String} {others : List (String × String)} {target final : String} : ∀ {cs : List Command} {i : Nat} {s s' : Names} {st : State}
    {its : List (String × Item)} {ns : List Node} {ms : List String},
    Script.steps may others target final i s cs = .ok (ns, ms, s') → Keeps T its0 start s st its →
    let Run := Script.Ev (start.has.lookup ·) (before T its0 start) st (withMeaning M ms cs)
    (∀ its', Nodes.Ev T M its ns (.ok its') → ∃ st', Run (st', none) ∧ Keeps T its0 start s' st' its') ∧
    (∀ st', Run (st', none) → ∃ its', Nodes.Ev T M its ns (.ok its') ∧ Keeps T its0 start s' st' its') ∧
    ((∃ e, Nodes.Ev T M its ns (.error e)) ↔ ∃ st' e, Run (st', some e))
  | [], i, s, s', st, its, ns, ms, h, hk => by
    cases h
    refine ⟨fun its' h1 => ?_, fun st' h1 => ?_, ?_⟩
    · cases nodes_nil.1 h1; exact ⟨st, .done, hk⟩
    · cases h1; exact ⟨its, .nil, hk⟩
    · exact ⟨fun ⟨e, h1⟩ => (by cases h1), fun ⟨_, e, h1⟩ => (by cases h1)⟩
  | c :: cs, i, s, s', st, its, ns, ms, h, hk => by
    unfold Script.steps at h
    obtain ⟨⟨n1, m1, s1⟩, h1, h⟩ := bind_ok.1 h
    obtain ⟨⟨n2, m2, s2⟩, h2, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨b1, f1, e1⟩ := step_ok hP h1 hk
    refine ⟨fun its' h3 => ?_, fun st' h3 => ?_, ?_⟩
    · rcases nodes_append.1 h3 with ⟨i1, h4, h5⟩ | ⟨_, _, h5⟩
      · obtain ⟨st1, h6, h7⟩ := b1 _ h4
        obtain ⟨st2, h8, h9⟩ := (steps_ok hP h2 h7).1 _ h5
        exact ⟨st2, .next h6 h8, h9⟩
      · cases h5
    · cases h3 with
      | next h4 h5 =>
        obtain ⟨i1, h6, h7⟩ := f1 _ h4
        have h7 := h7 T hk
        obtain ⟨i2, h8, h9⟩ := (steps_ok hP h2 h7).2.1 _ h5
        exact ⟨i2, nodes_append.2 (.inl ⟨i1, h6, h8⟩), h9⟩
    · constructor
      · rintro ⟨e, h3⟩
        rcases nodes_append.1 h3 with ⟨i1, h4, h5⟩ | ⟨_, h4, _⟩
        · obtain ⟨st1, h6, h7⟩ := b1 _ h4
          obtain ⟨st2, e2, h8⟩ := (steps_ok hP h2 h7).2.2.1 ⟨_, h5⟩
          exact ⟨st2, e2, .next h6 h8⟩
        · obtain ⟨e2, h6⟩ := e1.1 ⟨_, h4⟩
          exact ⟨st, e2, .stop h6⟩
      · rintro ⟨st', e, h3⟩
        cases h3 with
        | next h4 h5 =>
          obtain ⟨i1, h6, h7⟩ := f1 _ h4
          have h7 := h7 T hk
          obtain ⟨e2, h8⟩ := (steps_ok hP h2 h7).2.2.2 ⟨_, _, h5⟩
          exact ⟨e2, nodes_append.2 (.inl ⟨i1, h6, h8⟩)⟩
        | stop h4 =>
          obtain ⟨e2, h6⟩ := e1.2 ⟨_, h4⟩
          exact ⟨e2, nodes_append.2 (.inr ⟨e2, h6, rfl⟩)⟩

/-- 意味: スクリプトの後の状態 `st` と、直したノードを実行した後の内容 `its` が、`outs` のどのテーブルについても、同じ行を持つこと。`outs` は、
テーブルと、その最後の版の名前の組。 -/
def SameRows (outs : List (String × String)) (st : State) (its : List (String × Item)) : Prop :=
  ∀ o ∈ outs, ∃ rows, st.lookup o.1 = some (some rows) ∧ its.lookup o.2 = some (.table rows)

/-- What the translation of a script that writes one table checked: what it knows fits before the first statement, and what is left fits after the last. -/
theorem nodes_spec {helpers : List String} {target final : String} {cs : List Command} {ns : List Node} {ms : List String}
    (h : Script.nodes helpers start target final cs = .ok (ns, ms)) :
    ∃ s', Script.steps (target :: helpers) [] target final 0 start cs = .ok (ns, ms, s') ∧ (∀ {T its}, start.Right T its → Keeps T its start start [] its) ∧
      ∀ {T its st its'}, Keeps T its start s' st its' → SameRows [(target, final)] st its' := by
  have hspec : ∃ s', Script.steps (target :: helpers) [] target final 0 start cs = .ok (ns, ms, s') ∧ (start.cur.map (·.2)).Nodup ∧
      (∀ c ∈ start.cur, c.2 ∈ start.used ∧ c.2 ≠ final) ∧ (∀ c ∈ start.types, (start.cur.lookup c.1).isSome = true) ∧ start.made = [] ∧ s'.cur.lookup target = some final ∧
      s'.has.lookup target ≠ some false := by
    unfold Script.nodes at h
    simp only [bind, Except.bind, noScript, refuse] at h
    repeat' split at h
    all_goals first | (cases h; done) | skip
    rename_i h1 _ v h2 h3 h4 _
    cases h
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem, bne_iff_ne, List.isEmpty_iff] at h1
    exact ⟨_, h2, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2, Classical.not_not.1 h3, h4⟩
  obtain ⟨s', h1, h2, h3, h4, hm, h5, h6⟩ := hspec
  refine ⟨s', h1, fun hr => ⟨fun _ _ _ _ => .rfl, fun _ _ h => (by cases h), fun _ _ => ⟨rfl, rfl⟩, fun _ _ h => (by cases h),
    fun n ts h => ⟨h4 _ (lookup_in h), hr n ts h⟩, by rw [hm]; nofun, fun c hc => (h3 c hc).1, h2⟩, fun {T its st its'} hk o ho => ?_⟩
  obtain rfl := List.mem_singleton.1 ho
  cases h7 : st.lookup target with
  | none => rw [(hk.old _ h7).1] at h5; exact absurd rfl (h3 _ (lookup_in h5)).2
  | some a =>
    cases a with
    | none => exact absurd (hk.has _ _ h7) h6
    | some rows =>
      obtain ⟨m, h8, h9⟩ := hk.wrote _ _ h7
      rw [h5] at h8; cases h8
      exact ⟨rows, rfl, h9⟩

/-- **A script and its nodes have the same outcomes.**

題名: スクリプトを直したノードには、スクリプトに許される結果がちょうど許される

変数:
* `helpers` — 対象のほかに、スクリプトが書いてよいテーブル
* `start` — スクリプトの前に分かっていること
* `target` — 対象のテーブル
* `final` — 対象の最後の版の名前
* `cs` — スクリプトの文
* `ns` — 直したノード
* `ms` — 文ごとの、式を計算するノードの名前
* `its` — スクリプトより前のノードの内容 -/
theorem script_nodes (hP : ∀ n, Helpers (M n)) {helpers : List String} {target final : String} {cs : List Command} {ns : List Node} {ms : List String}
    (h : Script.nodes helpers start target final cs = .ok (ns, ms)) (hr : start.Right T its) :
    let Run := Script.Ev (start.has.lookup ·) (before T its start) [] (withMeaning M ms cs)
    (∀ rows, (∃ its', Nodes.Ev T M its ns (.ok its') ∧ its'.lookup final = some (.table rows)) ↔ ∃ st, Run (st, none) ∧ st.lookup target = some (some rows)) ∧
    (∀ its', Nodes.Ev T M its ns (.ok its') → ∃ rows, its'.lookup final = some (.table rows)) ∧
    ((∃ e, Nodes.Ev T M its ns (.error e)) ↔ ∃ st e, Run (st, some e)) := by
  intro Run
  obtain ⟨s', h1, hk, hfin⟩ := nodes_spec h
  have hk := hk hr
  have hfin : ∀ {st its'}, Keeps T its start s' st its' → ∃ rows, st.lookup target = some (some rows) ∧ its'.lookup final = some (.table rows) :=
    fun hk => hfin hk _ (.head _)
  obtain ⟨b, f, e⟩ := steps_ok hP h1 hk
  refine ⟨fun rows => ⟨?_, ?_⟩, fun its' h7 => ?_, e⟩
  · rintro ⟨its', h7, h8⟩
    obtain ⟨st, h9, h10⟩ := b _ h7
    obtain ⟨rows', h11, h12⟩ := hfin h10
    rw [h12] at h8; cases h8
    exact ⟨st, h9, h11⟩
  · rintro ⟨st, h7, h8⟩
    obtain ⟨its', h9, h10⟩ := f _ h7
    obtain ⟨rows', h11, h12⟩ := hfin h10
    rw [h11] at h8; cases h8
    exact ⟨its', h9, h12⟩
  · obtain ⟨st, _, h10⟩ := b _ h7
    obtain ⟨rows', _, h12⟩ := hfin h10
    exact ⟨rows', h12⟩

/-- What the translation of a script that writes several tables checked, as `nodes_spec`. -/
theorem tables_spec {others : List (String × String)} {target : String} {cs : List Command} {ns : List Node} {ms : List String} {s' : Names}
    (h : Script.tables others start target cs = .ok (ns, ms, s')) :
    Script.steps (target :: others.map (·.1)) others target target 0 start cs = .ok (ns, ms, s') ∧ (∀ {T its}, start.Right T its → Keeps T its start start [] its) ∧
      ∀ {T its st its'}, Keeps T its start s' st its' → SameRows (s'.kept ((target, target) :: others)) st its' := by
  have hspec : Script.steps (target :: others.map (·.1)) others target target 0 start cs = .ok (ns, ms, s') ∧ (start.cur.map (·.2)).Nodup ∧
      (∀ c ∈ start.cur, c.2 ∈ start.used) ∧ (∀ c ∈ start.types, (start.cur.lookup c.1).isSome = true) ∧ start.made = [] ∧
      ∀ o ∈ (target, target) :: others, start.cur.lookup o.1 = none := by
    unfold Script.tables at h
    simp only [bind, Except.bind, noScript, refuse] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i h1
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem,
        Option.isNone_iff_eq_none, List.isEmpty_iff] at h1
      split at h
      · cases h
      rename_i v h2
      split at h <;> cases h
      exact ⟨h2, h1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
  obtain ⟨h1, h2, h3, h4, hm, h5⟩ := hspec
  refine ⟨h1, fun hr => ⟨fun _ _ _ _ => .rfl, fun _ _ h => (by cases h), fun _ _ => ⟨rfl, rfl⟩, fun _ _ h => (by cases h),
    fun n ts h => ⟨h4 _ (lookup_in h), hr n ts h⟩, by rw [hm]; nofun, h3, h2⟩, fun {T its st its'} hk o ho => ?_⟩
  obtain ⟨h6, h7⟩ := List.mem_filter.1 ho
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h7
  cases h8 : st.lookup o.1 with
  | none =>
    have h9 := (hk.old _ h8).1
    rw [h7.1, h5 o h6] at h9
    cases h9
  | some a =>
    cases a with
    | none => exact absurd (hk.has _ _ h8) h7.2
    | some rows =>
      obtain ⟨m, h9, h10⟩ := hk.wrote _ _ h8
      rw [h7.1] at h9
      cases h9
      exact ⟨rows, rfl, h10⟩

/-- **A script that writes several tables and its nodes have the same outcomes.**

題名: いくつものテーブルを書くスクリプトを直したノードには、残るどのテーブルについても、スクリプトに許される結果がちょうど許される

変数:
* `others` — `target` のほかに、スクリプトが書いてよいテーブルと、その最後の版の名前
* `start` — スクリプトの前に分かっていること
* `target` — 途中の版の名前の頭に付ける名前
* `cs` — スクリプトの文
* `ns` — 直したノード
* `ms` — 文ごとの、式を計算するノードの名前
* `s'` — スクリプトの後に分かっていること
* `its` — スクリプトより前のノードの内容 -/
theorem script_tables (hP : ∀ n, Helpers (M n)) {others : List (String × String)} {target : String} {cs : List Command} {ns : List Node}
    {ms : List String} {s' : Names} (h : Script.tables others start target cs = .ok (ns, ms, s')) (hr : start.Right T its) :
    let Run := Script.Ev (start.has.lookup ·) (before T its start) [] (withMeaning M ms cs)
    let outs := s'.kept ((target, target) :: others)
    (∀ its', Nodes.Ev T M its ns (.ok its') → ∃ st, Run (st, none) ∧ SameRows outs st its') ∧
    (∀ st, Run (st, none) → ∃ its', Nodes.Ev T M its ns (.ok its') ∧ SameRows outs st its') ∧
    ((∃ e, Nodes.Ev T M its ns (.error e)) ↔ ∃ st e, Run (st, some e)) := by
  intro Run outs
  obtain ⟨h1, hk, hfin⟩ := tables_spec h
  have hk := hk hr
  obtain ⟨b, f, e⟩ := steps_ok hP h1 hk
  exact ⟨fun its' h7 => let ⟨st, h8, h9⟩ := b _ h7; ⟨st, h8, hfin h9⟩, fun st h7 => let ⟨its', h8, h9⟩ := f _ h7; ⟨its', h8, hfin h9⟩, e⟩

end Flowtract.GoogleSql.Tree

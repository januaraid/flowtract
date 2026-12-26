import Flowtract.GoogleSql.Tree.Script.MergeSteps
import Flowtract.GoogleSql.Tree.Script.Nodes

/-!
# Flowtract.GoogleSql.Tree.Script.Steps — the nodes of one statement have its outcomes

`Carries` says it for a list of nodes that is run after `its`: the versions the statement writes get exactly the contents its meaning
permits, nothing that was there before changes, and an error is possible exactly where the statement permits one.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err SqlType Each Row)
open Build

/-! ## Running nodes -/

/-- 意味: 文が加えたもの。どの名前も `new` の 1 つで、テーブルであり、版 `vers` は順に内容 `rs` を持つ。 -/
structure Extra (new vers : List String) (rs : List (List (List Value))) (extra : List (String × Item)) : Prop where
  names : ∀ e ∈ extra, e.1 ∈ new ∧ ∃ rows, e.2 = .table rows
  holds : ∀ v ∈ vers.zip rs, extra.lookup v.1 = some (.table v.2)

/-- 意味: ノード `ns` を `its` の後に実行した結果が、`E` が許すものとちょうど同じであること。 -/
structure Carries (T : Tables) (M : String → Meaning) (its : List (String × Item)) (ns : List Node) (vers : List String)
    (E : Except Err (List (List (List Value))) → Prop) : Prop where
  back : ∀ its', Nodes.Ev T M its ns (.ok its') → ∃ rs extra, E (.ok rs) ∧ its' = extra ++ its ∧ Extra (ns.map (·.name)) vers rs extra
  forth : ∀ rs, E (.ok rs) → ∃ extra, Nodes.Ev T M its ns (.ok (extra ++ its)) ∧ Extra (ns.map (·.name)) vers rs extra
  err : (∃ e, Nodes.Ev T M its ns (.error e)) ↔ ∃ e, E (.error e)

variable {T : Tables} {M : String → Meaning} {its : List (String × Item)}

theorem put_written {m : Meaning} {q : Stmt} {res} (hq : q.asRead = false) : Written T m its q res ↔ Put q.types (Stmt.Ev m (seen T m its) q) res := by
  obtain ⟨o, s, _⟩ := q; cases hq; exact .rfl

theorem nodes_table {n : String} {q : Stmt} {rest : List Node} {res} (hq : q.asRead = false) : Nodes.Ev T M its (⟨n, false, q, none⟩ :: rest) res ↔
    (∃ rows, Put q.types (Stmt.Ev (M n) (seen T (M n) its) q) (.ok rows) ∧ Nodes.Ev T M ((n, .table rows) :: its) rest res) ∨
    ∃ e, Put q.types (Stmt.Ev (M n) (seen T (M n) its) q) (.error e) ∧ res = .error e := by
  constructor
  · intro h
    cases h with
    | table h1 h2 => exact .inl ⟨_, (put_written hq).1 h1, h2⟩
    | fail h1 => exact .inr ⟨_, (put_written hq).1 h1, rfl⟩
  · rintro (⟨rows, h1, h2⟩ | ⟨e, h, rfl⟩)
    · exact .table ((put_written hq).2 h1) h2
    · exact .fail ((put_written hq).2 h)

theorem nodes_nil {res} : Nodes.Ev T M its [] res ↔ res = .ok its := ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩

theorem nodes_append {ns ms : List Node} : ∀ {its : List (String × Item)} {res}, Nodes.Ev T M its (ns ++ ms) res ↔
    (∃ its', Nodes.Ev T M its ns (.ok its') ∧ Nodes.Ev T M its' ms res) ∨ ∃ e, Nodes.Ev T M its ns (.error e) ∧ res = .error e := by
  induction ns with
  | nil => intro its res; simp [nodes_nil]
  | cons n ns ih =>
    intro its res
    constructor
    · intro h
      cases h with
      | view h1 =>
        rcases ih.1 h1 with ⟨i, h2, h3⟩ | ⟨e, h2, h3⟩
        · exact .inl ⟨i, .view h2, h3⟩
        · exact .inr ⟨e, .view h2, h3⟩
      | table h0 h1 =>
        rcases ih.1 h1 with ⟨i, h2, h3⟩ | ⟨e, h2, h3⟩
        · exact .inl ⟨i, .table h0 h2, h3⟩
        · exact .inr ⟨e, .table h0 h2, h3⟩
      | fail h1 => exact .inr ⟨_, .fail h1, rfl⟩
    · rintro (⟨i, h1, h2⟩ | ⟨e, h1, rfl⟩)
      · cases h1 with
        | view h1 => exact .view (ih.2 (.inl ⟨i, h1, h2⟩))
        | table h0 h1 => exact .table h0 (ih.2 (.inl ⟨i, h1, h2⟩))
      · cases h1 with
        | view h1 => exact .view (ih.2 (.inr ⟨e, h1, rfl⟩))
        | table h0 h1 => exact .table h0 (ih.2 (.inr ⟨e, h1, rfl⟩))
        | fail h1 => exact .fail h1

theorem seen_extra {m : Meaning} {n : String} {r} : ∀ {extra : List (String × Item)}, (∀ e ∈ extra, e.1 ≠ n) →
    (seen T m (extra ++ its) n r ↔ seen T m its n r)
  | [], _ => .rfl
  | (k, i) :: extra, h => by
    have : n ≠ k := fun hk => h _ List.mem_cons_self hk.symm
    simp only [List.cons_append, seen, this, ite_false]
    exact seen_extra fun e he => h e (List.mem_cons_of_mem _ he)

theorem seen_table {m : Meaning} {n : String} {rows r} : ∀ {its : List (String × Item)}, its.lookup n = some (.table rows) →
    (seen T m its n r ↔ r = .ok (rows.map store))
  | (k, i) :: its, h => by
    rw [List.lookup_cons] at h
    simp only [seen]
    by_cases hk : n = k
    · subst hk; simp only [BEq.rfl, Option.some.injEq] at h; subst h; simp
    · rw [ite_eq_right hk]
      have : (n == k) = false := by simpa using hk
      rw [this] at h
      exact seen_table h

/-- A name that is no view has the same contents for every node. -/
theorem seen_any {m m' : Meaning} {n : String} {r} : ∀ {its : List (String × Item)}, (∀ s, its.lookup n ≠ some (.view s)) →
    (seen T m its n r ↔ seen T m' its n r)
  | [], _ => .rfl
  | (k, i) :: its, h => by
    simp only [List.lookup_cons] at h
    simp only [seen]
    by_cases hk : n = k
    · subst hk
      cases i with
      | table => simp only [ite_true]
      | view s => simp at h
    · have h2 : (n == k) = false := by simpa using hk
      rw [h2] at h
      rw [ite_eq_right hk, ite_eq_right hk]
      exact seen_any h

/-! ## Statements with one node -/

theorem Stmt.kept_stored {q : Stmt} (h : q.kept = true) : q.asRead = false := by
  simp only [Stmt.kept, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1

theorem carries_one {n : String} {q : Stmt} {vers : List String} {E : Except Err (List (List (List Value))) → Prop} (hq : q.asRead = false) (hv : vers = [n] ∨ vers = [])
    (f : List (List Value) → List (List (List Value)))
    (h1 : ∀ rows, Put q.types (Stmt.Ev (M n) (seen T (M n) its) q) (.ok rows) → E (.ok (f rows)) ∧ (vers = [n] → f rows = [rows]))
    (h2 : ∀ rs, E (.ok rs) → ∃ rows, Put q.types (Stmt.Ev (M n) (seen T (M n) its) q) (.ok rows) ∧ (vers = [n] → rs = [rows]))
    (h3 : (∃ e, Put q.types (Stmt.Ev (M n) (seen T (M n) its) q) (.error e)) ↔ ∃ e, E (.error e)) :
    Carries T M its [⟨n, false, q, none⟩] vers E := by
  have hx : ∀ {rows rs}, (vers = [n] → rs = [rows]) → Extra ([(⟨n, false, q, none⟩ : Node)].map (·.name)) vers rs [(n, .table rows)] := by
    intro rows rs h
    refine ⟨fun e he => ?_, fun v hv' => ?_⟩
    · cases List.mem_singleton.1 he; exact ⟨by simp, _, rfl⟩
    · rcases hv with hv | hv
      · rw [h hv, hv] at hv'
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hv'
        subst hv'; simp [List.lookup]
      · rw [hv] at hv'; simp at hv'
  constructor
  · intro its' h
    rcases (nodes_table hq).1 h with ⟨rows, h4, h5⟩ | ⟨e, _, h5⟩
    · cases nodes_nil.1 h5
      exact ⟨_, [(n, .table rows)], (h1 _ h4).1, rfl, hx (h1 _ h4).2⟩
    · cases h5
  · intro rs h
    obtain ⟨rows, h4, h5⟩ := h2 _ h
    exact ⟨[(n, .table rows)], (nodes_table hq).2 (.inl ⟨rows, h4, nodes_nil.2 rfl⟩), hx h5⟩
  · rw [← h3]
    refine exists_congr fun e => ?_
    rw [nodes_table hq]
    constructor
    · rintro (⟨_, _, h5⟩ | ⟨_, h4, h5⟩)
      · cases nodes_nil.1 h5
      · cases h5; exact h4
    · exact fun h => .inr ⟨e, h, rfl⟩

/-! ## Statements that change rows -/

theorem within_iff {e : Expr} {is : List ColId} : e.within is = true ↔ ∀ i ∈ e.reads, i ∈ is := by
  simp [Expr.within, List.all_eq_true]

theorem clauses_ok {t : Target} {s : Scan} {on : Expr} {cs : List Clause} (h : (Dml.merge s on cs).sound t = true) :
    (∀ i ∈ s.head.ids, i ∉ t.ids) ∧ (∀ i ∈ on.reads, i ∈ t.ids ++ s.head.ids) ∧ ClausesOk t s cs := by
  simp only [Dml.sound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, within_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun c hc => (h3 c hc).1, fun c hc a ha => ?_, fun c hc es he => ?_⟩
  · have h4 := (h3 c hc).2
    cases hact : c.act with
    | none => simp [Clause.values, hact] at ha
    | some es =>
      rw [hact] at h4
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, List.all_eq_true, within_iff] at h4
      exact h4.2 a (by simpa [Clause.values, hact] using ha)
  · have h4 := (h3 c hc).2
    rw [he] at h4
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq] at h4
    exact h4.1

theorem dml_put {m : Meaning} {T : Tables} {t : Target} {d : Dml} {q : Stmt} (hq : q.types = t.types) (h : Alike (Stmt.Ev m T q) (Dml.Ev m (.mk T []) t d)) :
    Alike (Put q.types (Stmt.Ev m T q)) (Dml.Put m (.mk T []) t d) := by rw [hq]; exact h.put

theorem carries_put {n : String} {q : Stmt} {t : Target} {d : Dml} (hq : q.asRead = false)
    (h : Alike (Put q.types (Stmt.Ev (M n) (seen T (M n) its) q)) (Dml.Put (M n) (.mk (seen T (M n) its) []) t d)) :
    Carries T M its [⟨n, false, q, none⟩] [n] (Command.Ev (M n) (seen T (M n) its) (.dml t d)) := by
  refine carries_one hq (.inl rfl) (fun rows => [rows]) (fun rows h1 => ⟨.dml ((h.1 _).1 h1), fun _ => rfl⟩) (fun rs h1 => ?_) ?_
  · cases h1 with | dml h1 => exact ⟨_, (h.1 _).2 h1, fun _ => rfl⟩
  · rw [h.2]
    exact exists_congr fun e => ⟨.dmlErr, fun h1 => by cases h1; assumption⟩

theorem scan_target {m m' : Meaning} {T T' : Tables} {t : Target} (h : ∀ r, T t.name r ↔ T' t.name r) {res} :
    Scan.Ev m (.mk T []) .empty t.scan res ↔ Scan.Ev m' (.mk T' []) .empty t.scan res := by
  have : ∀ {m m' : Meaning} {T T' : Tables}, (∀ r, T t.name r → T' t.name r) → Scan.Ev m (.mk T []) .empty t.scan res →
      Scan.Ev m' (.mk T' []) .empty t.scan res := by
    intro m m' T T' h h1
    unfold Target.scan at h1 ⊢
    cases h1 with
    | table h1 h2 h3 => exact .table (h _ h1) h2 h3
    | tableErr h1 => exact .tableErr (h _ h1)
    | input h1 _ => simp [Scan.inputs] at h1
  exact ⟨this fun r => (h r).1, this fun r => (h r).2⟩

/-- 題名: 行を変える文のノードには、その文に許される結果がちょうど許される

変数:
* `t` — 文が読む版のテーブル
* `d` — 文
* `next` — 書く版の名前 -/
theorem dml_carries (hP : ∀ n, Helpers (M n)) {t : Target} {d : Dml} (ht : t.sound = true) (hd : d.sound t = true) {next : String}
    (hview : ∀ s, its.lookup t.name ≠ some (.view s)) (hnd : ((d.nodes next t).map (·.name)).Nodup)
    (hon : d.only (fun n => !((d.nodes next t).map (·.name)).contains n) = true) (hname : t.name ∉ (d.nodes next t).map (·.name))
    (hw : Core.workName ∉ (d.nodes next t).map (·.name))
    (hk : t.Settled (M (d.main next)) (.mk (seen T (M (d.main next)) its) [])) :
    Carries T M its (d.nodes next t) [next] (Command.Ev (M (d.main next)) (seen T (M (d.main next)) its) (.dml t d)) := by
  have ht' := Target.sound_iff.1 ht
  have hb : ∀ is : List ColId, (∀ i ∈ t.ids, i ∈ is) → ∀ i ∈ t.ids, i < above is := fun is h i hi => above_gt (h i hi)
  cases d with
  | insert src =>
    refine carries_put rfl (dml_put stmtOf_types ((insert_settled ht' _ fun s hs => ?_).trans (insert_agree (hP _) ht' fun s hs => ?_)))
    all_goals
      simp only [Dml.sound, List.all_eq_true, beq_iff_eq] at hd
      exact hd s hs
  | delete c => exact carries_put rfl (dml_put stmtOf_types (delete_agree ht' (hb _ fun _ h => h)))
  | truncate => exact carries_put rfl (dml_put stmtOf_types truncate_agree)
  | update c sets =>
    simp only [Dml.sound, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.all_eq_true] at hd
    obtain ⟨⟨⟨_, h2⟩, h3⟩, h4⟩ := hd
    let b := above (Dml.ids t (.update c sets))
    have hlen : (t.cols.map (·.name)).length = t.cols.length := List.length_map ..
    have hq : ((t.cols.zip (fresh (b + 1) t.cols)).map fun c => (c.1.name, c.2)) = (t.cols.map (·.name)).zip (fresh (b + 1) t.cols) := by
      rw [List.zip_map_left]; rfl
    have h5 := (update_settled _ _ _ _).trans <| update_agree (T := seen T (M next) its) (hP next) ht' (b := b) (hb _ fun _ h => h) (c := c) h2
      (by obtain ⟨e, h5, h6⟩ := h3; obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h6; exact ⟨a, h5⟩)
      (fun e he => by have := h4 _ he; simpa only [Option.map_some, Option.getD_some, within_iff] using this) hlen
    rw [← hq] at h5
    refine carries_put rfl (dml_put ?_ h5)
    simp only [Stmt.types]
    rw [hq]
    refine (List.filterMap_map (f := Prod.snd) (g := fun c : Col => c.type.sql?)).symm.trans ?_
    rw [List.map_snd_zip (by simp [fresh]), fresh_types]
    rfl
  | merge s on cs =>
    obtain ⟨h1, h2, h3⟩ := clauses_ok hd
    let old := next ++ "#old"
    let acts := next ++ "#acts"
    have hnames : ((Dml.merge s on cs).nodes next t).map (·.name) = [old, acts, next] := rfl
    rw [hnames] at hnd hname hon hw
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd hname
    obtain ⟨⟨n1, n2⟩, n3⟩ := hnd
    have h3a : Apart3 t s (above (Dml.ids t (.merge s on cs))) :=
      ⟨hb _ fun i h => by simp [Dml.ids, h], fun c hc => above_gt (by simp only [Dml.ids, List.mem_append, List.mem_map]; exact .inr ⟨c, hc, rfl⟩), h1⟩
    have hgood : ∀ {n}, (!([old, acts, next].contains n)) = true → n ≠ old ∧ n ≠ acts ∧ n ≠ next := by intro n hn; simpa using hn
    have key := merge_steps (M0 := M old) (M1 := M acts) (M2 := M next) (hP _) (hP _) (hP _) ht' h3a h2 h3 (T0 := seen T (M old) its) (T := seen T (M acts) its)
      (T1 := fun R => seen T (M acts) ((old, .table R) :: its)) (T2 := fun R A => seen T (M next) ((acts, .table A) :: (old, .table R) :: its)) (old := old)
      (acts := acts) (p := fun n => !([old, acts, next].contains n)) (fun _ => scan_target fun _ => seen_any hview)
      (fun R => ⟨fun n hn r => (seen_extra (extra := [(old, .table R)]) (by simpa using (hgood hn).1.symm)).symm, by simpa using hw, rfl⟩)
      (fun R r => seen_table (by simp [List.lookup])) (fun R A r => seen_table (by rw [List.lookup_cons, beq_eq_false_iff_ne.2 n1]; simp [List.lookup]))
      (fun R A r => seen_table (by simp [List.lookup])) hon hk
    have hx : ∀ {rows A R}, Extra (((Dml.merge s on cs).nodes next t).map (·.name)) [next] [rows] [(next, .table rows), (acts, .table A), (old, .table R)] := by
      intro rows A R
      rw [hnames]
      refine ⟨fun e he => ?_, fun v hv => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact ⟨by simp, _, rfl⟩
      · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hv
        subst hv; simp [List.lookup]
    constructor
    · intro its' h
      rcases (nodes_table rfl).1 h with ⟨R, k1, h⟩ | ⟨_, _, h⟩
      · rcases (nodes_table rfl).1 h with ⟨A, k2, h⟩ | ⟨_, _, h⟩
        · rcases (nodes_table rfl).1 h with ⟨rows, k3, h⟩ | ⟨_, _, h⟩
          · cases nodes_nil.1 h
            exact ⟨[rows], [(next, .table rows), (acts, .table A), (old, .table R)], .dml ((key.1 rows).1 ⟨R, A, k1, k2, k3⟩), rfl, hx⟩
          · cases h
        · cases h
      · cases h
    · intro rs h
      cases h with
      | dml h =>
        obtain ⟨R, A, k1, k2, k3⟩ := (key.1 _).2 h
        exact ⟨[(next, .table _), (acts, .table A), (old, .table R)], (nodes_table rfl).2 (.inl ⟨R, k1, (nodes_table rfl).2 (.inl ⟨A, k2, (nodes_table rfl).2 (.inl ⟨_, k3, nodes_nil.2 rfl⟩)⟩)⟩), hx⟩
    · have he : (∃ e, Command.Ev (M acts) (seen T (M acts) its) (.dml t (.merge s on cs)) (.error e)) ↔
          ∃ e, Dml.Put (M acts) (.mk (seen T (M acts) its) []) t (.merge s on cs) (.error e) :=
        exists_congr fun e => ⟨fun h1 => by cases h1; assumption, .dmlErr⟩
      refine Iff.trans ?_ (key.2.trans he.symm)
      constructor
      · rintro ⟨e, h⟩
        rcases (nodes_table rfl).1 h with ⟨R, k1, h⟩ | ⟨_, k1, h⟩
        · rcases (nodes_table rfl).1 h with ⟨A, k2, h⟩ | ⟨_, k2, h⟩
          · rcases (nodes_table rfl).1 h with ⟨_, _, h⟩ | ⟨_, k3, h⟩
            · cases nodes_nil.1 h
            · exact .inr ⟨R, k1, .inr ⟨A, k2, _, k3⟩⟩
          · exact .inr ⟨R, k1, .inl ⟨_, k2⟩⟩
        · exact .inl ⟨_, k1⟩
      · rintro (⟨e, k1⟩ | ⟨R, k1, ⟨e, k2⟩ | ⟨A, k2, e, k3⟩⟩)
        · exact ⟨e, (nodes_table rfl).2 (.inr ⟨e, k1, rfl⟩)⟩
        · exact ⟨e, (nodes_table rfl).2 (.inl ⟨R, k1, (nodes_table rfl).2 (.inr ⟨e, k2, rfl⟩)⟩)⟩
        · exact ⟨e, (nodes_table rfl).2 (.inl ⟨R, k1, (nodes_table rfl).2 (.inl ⟨A, k2, (nodes_table rfl).2 (.inr ⟨e, k3, rfl⟩)⟩)⟩)⟩

/-! ## Queries of one row -/

theorem computed_length {m : Meaning} {x : Ctx} {o : Asn} {cs : List (Col × Expr)} : ∀ {l : List Asn} {res}, Computed.Ev m x o cs l res → ∀ {l'}, res = .ok l' →
    l'.length = l.length
  | _, _, .nil, _, rfl => rfl
  | _, _, .cons _ h, _, rfl => by simp [computed_length h rfl]

theorem single_length {m : Meaning} {x : Ctx} {o : Asn} : ∀ {s : Scan} {l}, s.single = true → Scan.Ev m x o s (.ok l) → l.length = 1
  | .singleRow _, l, _, h => by cases single_ok.1 h; rfl
  | .project .., l, hs, h => by
    cases h with
    | project h1 h2 h3 =>
      have h4 := single_length (by simpa [Scan.single] using hs) h1
      unfold Delivered at h3
      rw [← h4, ← computed_length h2 rfl]
      split at h3
      · subst h3; simp
      · simpa using h3.length_eq

theorem mapM_len {α β : Type} {f : α → Option β} : ∀ {l : List α} {m : List β}, l.mapM f = some m → m.length = l.length := by
  intro l m h
  exact (each_mapM.1 h).length.symm

theorem stmt_single {m : Meaning} {T : Tables} {q : Stmt} (hs : q.scan.single = true) {rows} (h : Stmt.Ev m T q (.ok rows)) :
    ∃ v, rows = [v] ∧ v.length = q.output.length := by
  cases h with
  | @rows l vs _ h1 h2 h3 =>
    have h4 := single_length hs h1
    match l, h4 with
    | [r], _ =>
      obtain ⟨v, h5⟩ : ∃ v, vs = [v] := List.length_eq_one_iff.1 (mapM_len h2)
      subst h5
      cases List.perm_singleton.1 h3
      refine ⟨v, rfl, ?_⟩
      have h6 : r.vals (q.output.map (·.2.id)) = some v := by
        cases h7 : r.vals (q.output.map (·.2.id)) with
        | none => simp [List.mapM_cons, h7] at h2
        | some w => simpa [List.mapM_cons, h7] using h2
      rw [mapM_len h6, List.length_map]

theorem put_single {m : Meaning} {T : Tables} {q : Stmt} (hs : q.scan.single = true) {rows} (h : Put q.types (Stmt.Ev m T q) (.ok rows)) :
    ∃ v, rows = [v] ∧ v.length = q.output.length ∧ Row.write v q.types = some v := by
  obtain ⟨res, h1, h2⟩ := put_ok.1 h
  obtain ⟨v, rfl, h3⟩ := stmt_single hs h1
  simp only [writeAll, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
  obtain ⟨w, h4, _, h5, h6⟩ := h2
  cases h5; cases h6
  exact ⟨w, rfl, (written_len h4).trans h3, Core.Row.write_again h4⟩

/-! ## The other statements -/

variable {n : String} {q : Stmt}

theorem create_carries {name : String} {md : CreateMode} {p : Bool} (hk : q.kept = true) :
    Carries T M its [⟨n, false, q, none⟩] [n] (Command.Ev (M n) (seen T (M n) its) (.create name md p q)) := by
  refine carries_one (Stmt.kept_stored hk) (.inl rfl) (fun rows => [rows]) (fun rows h1 => ⟨.create h1, fun _ => rfl⟩) (fun rs h1 => ?_) ?_
  · cases h1 with | create h1 => exact ⟨_, h1, fun _ => rfl⟩
  · exact exists_congr fun e => ⟨.createErr, fun h1 => by cases h1; assumption⟩

theorem query_carries {b : Bool} (hk : q.kept = true) : Carries T M its [⟨n, false, q, none⟩] [] (Command.Ev (M n) (seen T (M n) its) (.query b q)) := by
  refine carries_one (Stmt.kept_stored hk) (.inr rfl) (fun _ => []) (fun rows h1 => ⟨.query h1, fun h => by cases h⟩) (fun rs h1 => ?_) ?_
  · cases h1 with | query h1 => exact ⟨_, h1, fun h => by cases h⟩
  · exact exists_congr fun e => ⟨.queryErr, fun h1 => by cases h1; assumption⟩

theorem empty_carries {name : String} {md : CreateMode} {p : Bool} {cs : List Col} :
    Carries T M its [⟨n, false, stmtOf cs (noRows cs), none⟩] [n] (Command.Ev (M n) (seen T (M n) its) (.empty name md p cs)) := by
  have h := (truncate_agree (M := M n) (T := seen T (M n) its) (t := ⟨name, cs, []⟩)).put (ts := (stmtOf cs (noRows cs)).types)
  have h1 : ∀ rows, Put (stmtOf cs (noRows cs)).types (Dml.Ev (M n) (.mk (seen T (M n) its) []) ⟨name, cs, []⟩ .truncate) (.ok rows) ↔ rows = [] := by
    intro rows
    rw [put_ok]
    constructor
    · rintro ⟨_, h1, h2⟩; cases h1; cases h2; rfl
    · rintro rfl; exact ⟨[], .truncate, rfl⟩
  have h2 : ¬ ∃ e, Put (stmtOf cs (noRows cs)).types (Dml.Ev (M n) (.mk (seen T (M n) its) []) ⟨name, cs, []⟩ .truncate) (.error e) := by
    rw [put_err]
    rintro (⟨e, h1⟩ | ⟨_, h1, h2⟩)
    · cases h1 with | scanErr h _ => exact h rfl
    · cases h1; cases h2
  refine carries_one rfl (.inl rfl) (fun rows => [rows]) (fun rows h3 => ⟨?_, fun _ => rfl⟩) (fun rs h3 => ?_) ?_
  · cases (h1 _).1 ((h.1 _).1 h3); exact .empty
  · cases h3; exact ⟨[], (h.1 _).2 ((h1 _).2 rfl), fun _ => rfl⟩
  · rw [h.2]
    exact ⟨fun h3 => absurd h3 h2, fun ⟨e, h3⟩ => by cases h3⟩

theorem set_carries_one {name : String} (hk : q.kept = true) (hs : q.scan.single = true) (hl : q.output.length = 1) :
    Carries T M its [⟨n, false, q, none⟩] [n] (Command.Ev (M n) (seen T (M n) its) (.set [name] q)) := by
  have key : ∀ {rows}, Put q.types (Stmt.Ev (M n) (seen T (M n) its) q) (.ok rows) → ∃ a, rows = [[a]] := by
    intro rows h
    obtain ⟨v, rfl, h1, _⟩ := put_single hs h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (h1.trans hl)
    exact ⟨a, rfl⟩
  refine carries_one (Stmt.kept_stored hk) (.inl rfl) (fun rows => [rows]) (fun rows h1 => ⟨?_, fun _ => rfl⟩) (fun rs h1 => ?_) ?_
  · obtain ⟨a, rfl⟩ := key h1; exact .set h1
  · cases h1 with | set h1 => obtain ⟨a, h2⟩ := key h1; cases h2; exact ⟨_, h1, fun _ => rfl⟩
  · exact exists_congr fun e => ⟨.setErr, fun h1 => by cases h1; assumption⟩

theorem write_cons {a : Value} {v : Row} {ty : SqlType} {ts : List SqlType} (h : Row.write (a :: v) (ty :: ts) = some (a :: v)) :
    Row.write [a] [ty] = some [a] ∧ Row.write v ts = some v := by
  have h1 := write_append (a := [a]) (b := v) (ts := [ty]) (us := ts) rfl
  simp only [List.cons_append, List.nil_append] at h1
  rw [h1] at h
  obtain ⟨a', h2, h3⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b', h4, h5⟩ := Option.map_eq_some_iff.1 h3
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (written_len h2)
  cases h5
  exact ⟨h2, h4⟩

theorem lookup_nodup {α : Type} : ∀ {l : List (String × α)} {k : String} {a : α}, (l.map (·.1)).Nodup → (k, a) ∈ l → l.lookup k = some a
  | (k', b) :: l, k, a, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [List.lookup]
    · have : k ≠ k' := fun hk => hn.1 (hk ▸ List.mem_map.2 ⟨_, h, rfl⟩)
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 this]
      exact lookup_nodup hn.2 h

/-- One value of the row of a helper table. -/
theorem nth_ev {m : Meaning} {T : Tables} {h : String} {vs : Row} (hT : ∀ r, T h r ↔ r = .ok [store vs]) {name : String × Col} {k : Nat} {a : Value} {ty : SqlType}
    (ha : vs[k]? = some a) (hty : name.2.type.sql? = some ty) (hw : Row.write [a] [ty] = some [a]) {res} :
    Put (nth h ((n, name), k)).stmt.types (Stmt.Ev m T (nth h ((n, name), k)).stmt) res ↔ res = .ok [[a]] := by
  have ht : (nth h ((n, name), k)).stmt.types = [ty] := by simp [nth, Stmt.types, hty]
  have hc : kept [name.2] = [name.2] := AllKept.kept (by simpa [AllKept] using (by simp [hty] : name.2.type.sql?.isSome = true))
  have hh : Head.ids ⟨[name.2], false, []⟩ = [name.2.id] := by simp only [Head.ids, Head.cols, hc, List.map_cons, List.map_nil]
  have hat : (Head.mk [name.2] false []).at [k] = [k] := by simp [Head.at, hty]
  have hst : store vs k = some a := ha
  have hv : (Asn.of [name.2.id] [a]).vals [name.2.id] = some [a] := by simp [Asn.vals, Asn.of, List.mapM_cons]
  have hs : ∀ {res}, Stmt.Ev m T (nth h ((n, name), k)).stmt res ↔ res = .ok [[a]] := by
    intro res
    constructor
    · intro h1
      cases h1 with
      | rows h1 h2 h3 =>
        cases h1 with
        | table h4 h5 h6 =>
          cases (hT _).1 h4
          rw [hat] at h5
          simp only [List.mapM_cons, List.mapM_nil, hst, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h5
          subst h5
          rw [hh] at h6
          cases List.perm_singleton.1 h6
          simp only [nth, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, hv, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h2
          subst h2
          rw [List.perm_singleton.1 h3]
      | err h1 =>
        cases h1 with
        | tableErr h4 => cases (hT _).1 h4
        | input h4 _ => simp [nth, Scan.inputs] at h4
    · rintro rfl
      refine .rows (l := [Asn.of [name.2.id] [a]]) (vs := [[a]]) (.table ((hT _).2 rfl) (rows := [[a]]) ?_ ?_) ?_ (.refl _)
      · rw [hat]; simp [List.mapM_cons, hst]
      · rw [hh]; exact .refl _
      · simp [nth, List.mapM_cons, hv]
  have hst' : stored [ty] [[a]] = .ok [[a]] := by simp [stored, writeAll, List.mapM_cons, hw]
  rw [ht]
  constructor
  · rintro ⟨r, h1, h2⟩; cases hs.1 h1; exact h2.trans hst'
  · rintro rfl; exact ⟨_, hs.2 rfl, hst'.symm⟩

/-- 意味: 1 行の補助のテーブルの、位置 `k` の値。 -/
def valueAt (vs : Row) (k : Nat) : Value := vs[k]?.getD none

theorem picks_run {h : String} {vs : Row} : ∀ {ps : List ((String × (String × Col)) × Nat)} {its : List (String × Item)},
    its.lookup h = some (.table [vs]) → (∀ p ∈ ps, p.1.1 ≠ h ∧ ∃ ty a, vs[p.2]? = some a ∧ p.1.2.2.type.sql? = some ty ∧ Row.write [a] [ty] = some [a]) →
    ∀ {res}, Nodes.Ev T M its (ps.map (nth h)) res ↔ res = .ok ((ps.map fun p => (p.1.1, Item.table [[valueAt vs p.2]])).reverse ++ its)
  | [], its, _, _, res => by simp [nodes_nil]
  | ((v, nm), k) :: ps, its, hl, hp, res => by
    obtain ⟨h1, ty, a, ha, hty, hw⟩ := hp _ List.mem_cons_self
    have h2 := fun {r} => nth_ev (n := v) (m := M v) (T := seen T (M v) its) (h := h) (vs := vs) (fun r => seen_table hl) (name := nm) (k := k) ha hty hw (res := r)
    have h3 : List.lookup h ((v, Item.table [[a]]) :: its) = some (.table [vs]) := by
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 (Ne.symm h1)]; exact hl
    have ih := fun {res} => picks_run (ps := ps) h3 (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) (res := res)
    have hva : valueAt vs k = a := by simp [valueAt, ha]
    rw [List.map_cons]
    refine (nodes_table rfl).trans ?_
    change ((∃ rows, Put _ _ _ ∧ _) ∨ ∃ e, Put _ _ _ ∧ _) ↔ _
    constructor
    · rintro (⟨rows, h4, h5⟩ | ⟨e, h4, _⟩)
      · cases h2.1 h4; rw [ih.1 h5]; simp [hva]
      · cases h2.1 h4
    · rintro rfl
      refine .inl ⟨_, h2.2 rfl, ih.2 ?_⟩
      simp [hva]

theorem write_at : ∀ {v : Row} {ts : List SqlType} {k : Nat} {a : Value} {ty : SqlType}, Row.write v ts = some v → v[k]? = some a → ts[k]? = some ty →
    Row.write [a] [ty] = some [a]
  | _ :: _, _ :: _, 0, _, _, h, h1, h2 => by cases h1; cases h2; exact (write_cons h).1
  | _ :: _, _ :: _, _ + 1, _, _, h, h1, h2 => write_at (write_cons h).2 h1 h2

theorem kept_types {q : Stmt} (h : q.kept = true) : q.types.length = q.output.length ∧ ∀ (k : Nat) c, q.output[k]? = some c → c.2.type.sql? = q.types[k]? := by
  have key : ∀ {l : List (String × Col)}, (∀ c ∈ l, c.2.type.sql?.isSome = true) → (l.filterMap (·.2.type.sql?)).length = l.length ∧
      ∀ (k : Nat) c, l[k]? = some c → c.2.type.sql? = (l.filterMap (·.2.type.sql?))[k]? := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro h
      obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.1 (h c List.mem_cons_self)
      have ih := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
      rw [List.filterMap_cons, hty]
      refine ⟨by simpa using ih.1, fun k d hk => ?_⟩
      cases k with
      | zero => cases hk; simpa using hty
      | succ k => simpa using ih.2 k d (by simpa using hk)
  exact key (by simp only [Stmt.kept, Bool.and_eq_true, List.all_eq_true] at h; exact h.2)

theorem set_carries {h : String} {vers names : List String} (hk : q.kept = true) (hs : q.scan.single = true) (hl : q.output.length = names.length)
    (hv : vers.length = names.length) (hn : (h :: vers).Nodup) :
    Carries T M its (⟨h, false, q, none⟩ :: (vers.zip q.output).zipIdx.map (nth h)) vers (Command.Ev (M h) (seen T (M h) its) (.set names q)) := by
  obtain ⟨hh, hvn⟩ := List.nodup_cons.1 hn
  have hty := kept_types hk
  let ps := (vers.zip q.output).zipIdx
  have hlen : ps.length = vers.length := by simp [ps, hl, hv]
  have hp1 : ps.map (·.1.1) = vers := by
    have : (fun p : (String × (String × Col)) × Nat => p.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [this, ← List.map_map, List.zipIdx_map_fst, List.map_fst_zip (by omega)]
  have hget : ∀ p ∈ ps, vers[p.2]? = some p.1.1 ∧ q.output[p.2]? = some p.1.2 := by
    intro p hp
    have h1 := List.mem_zipIdx_iff_getElem?.1 hp
    rw [List.getElem?_zip_eq_some] at h1
    exact h1
  let ex := fun vs : Row => (ps.map fun p => (p.1.1, Item.table [[valueAt vs p.2]])).reverse
  have run : ∀ {vs : Row}, vs.length = q.output.length → Row.write vs q.types = some vs → ∀ {res}, Nodes.Ev T M ((h, .table [vs]) :: its) (ps.map (nth h)) res ↔
      res = .ok ((ex vs ++ [(h, .table [vs])]) ++ its) := by
    intro vs h1 h2 res
    rw [picks_run (h := h) (vs := vs) (by simp [List.lookup]) (fun p hp => ?_), List.append_assoc]
    · rfl
    · obtain ⟨h3, h4⟩ := hget p hp
      have hlt : p.2 < q.output.length := (List.getElem?_eq_some_iff.1 h4).1
      have ht := hty.2 _ _ h4
      have h5 : q.types[p.2]? = some (q.types[p.2]'(by rw [hty.1]; exact hlt)) := List.getElem?_eq_getElem _
      have h6 : vs[p.2]? = some (vs[p.2]'(by rw [h1]; exact hlt)) := List.getElem?_eq_getElem _
      exact ⟨fun he => hh (he ▸ List.mem_of_getElem? h3), _, _, h6, ht.trans h5, write_at h2 h6 h5⟩
  have hx : ∀ {vs : Row}, vs.length = q.output.length →
      Extra ((⟨h, false, q, none⟩ :: ps.map (nth h) : List Node).map (·.name)) vers (vs.map fun v => [[v]]) (ex vs ++ [(h, .table [vs])]) := by
    intro vs h1
    have hnames : (ps.map (nth h)).map (·.name) = vers := by rw [List.map_map]; exact hp1
    refine ⟨fun e he => ?_, fun v hv' => ?_⟩
    · rw [List.map_cons, hnames]
      rcases List.mem_append.1 he with he | he
      · obtain ⟨p, h2, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
        exact ⟨List.mem_cons_of_mem _ (List.mem_of_getElem? (hget p h2).1), _, rfl⟩
      · cases List.mem_singleton.1 he; exact ⟨List.mem_cons_self, _, rfl⟩
    · obtain ⟨k, h2⟩ := List.mem_iff_getElem?.1 hv'
      rw [List.getElem?_zip_eq_some, List.getElem?_map] at h2
      obtain ⟨h3, h4⟩ := h2
      obtain ⟨a, h5, h6⟩ := Option.map_eq_some_iff.1 h4
      have hlt : k < q.output.length := by have := (List.getElem?_eq_some_iff.1 h3).1; omega
      have hmem : ((v.1, q.output[k]), k) ∈ ps :=
        List.mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨h3, List.getElem?_eq_getElem _⟩)
      refine lookup_nodup ?_ (List.mem_append_left _ (List.mem_reverse.2 (List.mem_map.2 ⟨_, hmem, ?_⟩)))
      · rw [List.map_append, List.map_reverse, List.map_map]
        show ((ps.map (·.1.1)).reverse ++ [h]).Nodup
        rw [hp1, List.nodup_append]
        refine ⟨hvn.perm (List.reverse_perm _).symm, by simp, fun a ha b hb => ?_⟩
        cases List.mem_singleton.1 hb
        exact fun he => hh (he ▸ List.mem_reverse.1 ha)
      · simp [valueAt, h5, ← h6]
  constructor
  · intro its' h1
    rcases (nodes_table (Stmt.kept_stored hk)).1 h1 with ⟨rows, h2, h3⟩ | ⟨_, _, h3⟩
    · obtain ⟨vs, rfl, h4, h5⟩ := put_single hs h2
      cases (run h4 h5).1 h3
      exact ⟨_, _, .set h2, rfl, hx h4⟩
    · cases h3
  · intro rs h1
    cases h1 with
    | @set _ _ vs h2 =>
      obtain ⟨_, h3, h4, h5⟩ := put_single hs h2
      cases h3
      exact ⟨_, (nodes_table (Stmt.kept_stored hk)).2 (.inl ⟨_, h2, (run h4 h5).2 rfl⟩), hx h4⟩
  · refine exists_congr fun e => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rcases (nodes_table (Stmt.kept_stored hk)).1 h1 with ⟨rows, h2, h3⟩ | ⟨_, h2, h3⟩
      · obtain ⟨vs, rfl, h4, h5⟩ := put_single hs h2
        cases (run h4 h5).1 h3
      · cases h3; exact .setErr h2
    · cases h1 with | setErr h1 => exact (nodes_table (Stmt.kept_stored hk)).2 (.inr ⟨_, h1, rfl⟩)

/-! ## ASSERT -/

/-- The one row of a helper table. -/
theorem helper_row {m : Meaning} {T : Tables} {h : String} {a : Value} (hT : ∀ r, T h r ↔ r = .ok [store [a]]) {c : Col} {ty : SqlType} (hty : c.type.sql? = some ty) {res} :
    Scan.Ev m (.mk T []) .empty (.table ⟨[c], false, []⟩ h "" [0]) res ↔ res = .ok [Asn.of [c.id] [a]] := by
  have hc : kept [c] = [c] := AllKept.kept (by simpa [AllKept] using (by simp [hty] : c.type.sql?.isSome = true))
  have hh : Head.ids ⟨[c], false, []⟩ = [c.id] := by simp only [Head.ids, Head.cols, hc, List.map_cons, List.map_nil]
  have hat : (Head.mk [c] false []).at [0] = [0] := by simp [Head.at, hty]
  have hst : store [a] 0 = some a := rfl
  constructor
  · intro h1
    cases h1 with
    | table h4 h5 h6 =>
      cases (hT _).1 h4
      rw [hat] at h5
      simp only [List.mapM_cons, List.mapM_nil, hst, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h5
      subst h5
      rw [hh] at h6
      cases List.perm_singleton.1 h6; rfl
    | tableErr h4 => cases (hT _).1 h4
    | input h4 _ => simp [Scan.inputs] at h4
  · rintro rfl
    refine .table ((hT _).2 rfl) (rows := [[a]]) ?_ ?_
    · rw [hat]; simp [List.mapM_cons, hst]
    · rw [hh]; exact .refl _

/-- The check of a settled value: no error exactly where it is TRUE. -/
theorem check_ev {m : Meaning} {T : Tables} (hP : Helpers m) {h : String} {a : Value} (hT : ∀ r, T h r ↔ r = .ok [store [a]]) {c : String × Col} {ty : SqlType}
    (hty : c.2.type.sql? = some ty) :
    (∀ rows, Put (checkStmt h c.2).types (Stmt.Ev m T (checkStmt h c.2)) (.ok rows) ↔ rows = [[none]] ∧ a = some (.bool true)) ∧
      ((∃ e, Put (checkStmt h c.2).types (Stmt.Ev m T (checkStmt h c.2)) (.error e)) ↔ a ≠ some (.bool true)) := by
  obtain ⟨nm, c⟩ := c
  let guard := new (c.id + 1) guardColumn intT
  let r := Asn.of [c.id] [a]
  have hs : ∀ {res}, Scan.Ev m (.mk T []) .empty (.table ⟨[c], false, []⟩ h "" [0]) res ↔ res = .ok [r] := helper_row hT hty
  have hr : r c.id = some a := by simp [r, Asn.of]
  have hf : ∀ {res}, Expr.Ev m (.mk T []) .empty r (.call (fn "GoogleSQL:error") intT [untrue]) res ↔ res = .error .argument := by
    intro res
    have hu : Is m (.mk T []) .empty r untrue (some (.str "the condition is not TRUE")) := is_lit rfl
    rw [call_is (by decide) (fun _ _ _ => hP.form _ _ _ _ (by simp)) (fun x hx => by cases List.mem_singleton.1 hx; rfl) (each_one hu), hP.error]
  have quiet : ∀ x ∈ [at_ c, nullOf guard, .call (fn "GoogleSQL:error") intT [untrue]], Calm m x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨quiet_col, quiet_lit, quiet_call (hP.apart _ (by simp)) fun x hx => by cases List.mem_singleton.1 hx; exact quiet_lit⟩
  have hv : ∀ {res}, Expr.Ev m (.mk T []) .empty r (ifE intT (at_ c) (nullOf guard) (.call (fn "GoogleSQL:error") intT [untrue])) res ↔
      (a = some (.bool true) ∧ res = .ok none) ∨ (a ≠ some (.bool true) ∧ (res = .error .argument ∨ a.isBoolish = false ∧ res = .error .typeMismatch)) := by
    intro res
    rw [if_known (is_at hr)]
    have : ¬ EarlyErr m (.mk T []) .empty r [at_ c, nullOf guard, .call (fn "GoogleSQL:error") intT [untrue]] res := quiet_early quiet
    by_cases ha : a = some (.bool true)
    · subst ha; simp [is_null guard res, this, Core.Value.isBoolish]
    · simp [ha, hf, this]
  have hst : checkStmt h c = stmtOf [guard] (Scan.plus (.table ⟨[c], false, []⟩ h "" [0]) [(guard, ifE intT (at_ c) (nullOf guard) (.call (fn "GoogleSQL:error") intT [untrue]))]) := rfl
  have hguard : guard.id ∈ (hd (Head.all ⟨[c], false, []⟩ ++ [guard])).ids := mem_ids.2 ⟨guard, by simp, rfl, rfl⟩
  have hg : ∀ v, ((r.with (.of [guard.id] [v])).only (hd (Head.all ⟨[c], false, []⟩ ++ [guard])).ids) guard.id = some v := fun v => by
    rw [only_of hguard]; simp [Asn.with, Asn.of]
  have h9 : [((r.with (.of [guard.id] [none])).only (hd (Head.all ⟨[c], false, []⟩ ++ [guard])).ids)].mapM (Asn.vals · ([guard].map (·.id))) = some [[none]] := by
    simp only [List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, Asn.vals, hg]; rfl
  have ok : ∀ rows, Stmt.Ev m T (checkStmt h c) (.ok rows) ↔ rows = [[none]] ∧ a = some (.bool true) := by
    intro rows
    rw [hst, stmt_ok]
    constructor
    · rintro ⟨us, ⟨l, h1, h2⟩, h3⟩
      obtain ⟨l1, h4, qs, h5, h6, rfl⟩ := plus_ok.1 h1
      cases hs.1 h4
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 ((List.length_map ..).symm.trans (congrArg List.length h5))
      obtain ⟨p1, p2⟩ := p
      have h5 : p1 = r := by simpa using h5
      subst h5
      rcases hv.1 (h6 _ List.mem_cons_self) with ⟨h7, h8⟩ | ⟨_, h8 | ⟨_, h8⟩⟩ <;> cases h8
      cases h9.symm.trans h2
      exact ⟨List.perm_singleton.1 h3, h7⟩
    · rintro ⟨rfl, h1⟩
      refine ⟨[[none]], ⟨_, plus_ok.2 ⟨_, hs.2 rfl, [(r, none)], rfl, ?_, rfl⟩, ?_⟩, .refl _⟩
      · intro p hp; cases List.mem_singleton.1 hp; exact hv.2 (.inl ⟨h1, rfl⟩)
      · exact h9
  have hw : writeAll (checkStmt h c).types [[none]] = some [[none]] := rfl
  refine ⟨fun rows => ?_, ?_⟩
  · rw [put_ok]
    constructor
    · rintro ⟨_, h1, h2⟩
      obtain ⟨rfl, h3⟩ := (ok _).1 h1
      rw [hw] at h2; cases h2
      exact ⟨rfl, h3⟩
    · rintro ⟨rfl, h1⟩; exact ⟨_, (ok _).2 ⟨rfl, h1⟩, hw⟩
  · rw [put_err]
    constructor
    · rintro (⟨e, h1⟩ | ⟨_, h1, h2⟩)
      · rw [hst, stmt_err] at h1
        rcases plus_err.1 h1 with h1 | ⟨l, h1, x, h2, h3⟩
        · cases hs.1 h1
        · cases hs.1 h1
          cases List.mem_singleton.1 h2
          rcases hv.1 h3 with ⟨_, h4⟩ | ⟨h4, _⟩
          · cases h4
          · exact h4
      · rw [((ok _).1 h1).1, hw] at h2; cases h2
    · intro h1
      refine .inl ⟨.argument, ?_⟩
      rw [hst, stmt_err]
      exact plus_err.2 (.inr ⟨_, hs.2 rfl, r, List.mem_singleton.2 rfl, hv.2 (.inr ⟨h1, .inl rfl⟩)⟩)

/-- Writing a value neither makes nor loses the value TRUE. -/
theorem datum_write_true {d d' : Core.Datum} {t : SqlType} (h : d.write t = some d') : d' = .bool true ↔ d = .bool true := by
  unfold Core.Datum.write at h
  split at h
  · cases h; simp
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; simp
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; simp
  · cases h; rfl

/-- Writing a value into a table neither makes nor loses the value TRUE. -/
theorem write_true {w a : Value} {ts : List SqlType} (h : Row.write [w] ts = some [a]) : a = some (.bool true) ↔ w = some (.bool true) := by
  cases ts with
  | nil => simp only [Row.write, Core.Datum.writeFields, Option.some.injEq, List.cons.injEq, and_true] at h; rw [h]
  | cons t ts =>
    cases w with
    | none =>
      simp only [Row.write, Core.Datum.writeFields, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at h
      subst h
      unfold Core.SqlType.writtenNull; split <;> simp
    | some d =>
      simp only [Row.write, Core.Datum.writeFields] at h
      split at h
      · rename_i d' xs' h1 h2
        cases h2; cases h
        simpa using datum_write_true h1
      · cases h

/-- Its value has a table of its own, so the check sees the value and nothing else. -/
theorem assert_carries (hP : ∀ n, Helpers (M n)) (hk : q.kept = true) (hs : q.scan.single = true) (hl : q.output.length = 1) :
    Carries T M its [⟨n, false, q, none⟩, checkNode n (q.output.headD ("", new 0 "" boolT))] [] (Command.Ev (M n) (seen T (M n) its) (.assert q)) := by
  obtain ⟨c, hq⟩ := List.length_eq_one_iff.1 hl
  have hr := Stmt.kept_stored hk
  obtain ⟨ty, hty⟩ : ∃ ty, c.2.type.sql? = some ty := by
    simp only [Stmt.kept, Bool.and_eq_true, List.all_eq_true] at hk
    exact Option.isSome_iff_exists.1 (hk.2 c (by simp [hq]))
  have ht : q.types = [ty] := by simp [Stmt.types, hq, hty]
  rw [hq, List.headD_cons]
  have one : ∀ {rows}, Put q.types (Stmt.Ev (M n) (seen T (M n) its) q) (.ok rows) → ∃ a w, rows = [[a]] ∧ Row.write [a] [ty] = some [a] ∧
      Stmt.Ev (M n) (seen T (M n) its) q (.ok [[w]]) ∧ (a = some (.bool true) ↔ w = some (.bool true)) := by
    intro rows h
    obtain ⟨res, h1, h2⟩ := put_ok.1 h
    obtain ⟨v, rfl, h3⟩ := stmt_single hs h1
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 (h3.trans hl)
    simp only [writeAll, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h2
    obtain ⟨r, h4, _, h5, h6⟩ := h2
    cases h5; cases h6
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (written_len h4)
    exact ⟨a, w, rfl, ht ▸ Core.Row.write_again h4, h1, write_true h4⟩
  have chk : ∀ {a : Value} {res}, Nodes.Ev T M ((n, .table [[a]]) :: its) [checkNode n c] (.ok res) ↔
      a = some (.bool true) ∧ res = [(checkName n c.1, .table [[none]]), (n, .table [[a]])] ++ its := by
    intro a res
    have h1 := (check_ev (T := seen T (M (checkName n c.1)) ((n, .table [[a]]) :: its)) (hP (checkName n c.1)) (h := n) (c := c) (fun r => seen_table (rows := [[a]]) (by simp [List.lookup])) hty).1
    refine (nodes_table rfl).trans ⟨?_, ?_⟩
    · rintro (⟨rows, h2, h3⟩ | ⟨_, _, h3⟩)
      · obtain ⟨rfl, h4⟩ := (h1 _).1 h2
        cases nodes_nil.1 h3
        exact ⟨h4, rfl⟩
      · cases h3
    · rintro ⟨h2, rfl⟩
      exact .inl ⟨_, (h1 _).2 ⟨rfl, h2⟩, .nil⟩
  have bad : ∀ {a : Value}, (∃ e, Nodes.Ev T M ((n, .table [[a]]) :: its) [checkNode n c] (.error e)) ↔ a ≠ some (.bool true) := by
    intro a
    have h1 := (check_ev (T := seen T (M (checkName n c.1)) ((n, .table [[a]]) :: its)) (hP (checkName n c.1)) (h := n) (c := c) (fun r => seen_table (rows := [[a]]) (by simp [List.lookup])) hty).2
    rw [← h1]
    constructor
    · rintro ⟨e, h⟩
      rcases (nodes_table rfl).1 h with ⟨_, _, h3⟩ | ⟨e, h2, _⟩
      · cases nodes_nil.1 h3
      · exact ⟨e, h2⟩
    · rintro ⟨e, h⟩; exact ⟨e, (nodes_table rfl).2 (.inr ⟨e, h, rfl⟩)⟩
  constructor
  · intro its' h1
    rcases (nodes_table hr).1 h1 with ⟨rows, h2, h3⟩ | ⟨_, _, h3⟩
    · obtain ⟨a, w, rfl, h4, h5, h6⟩ := one h2
      obtain ⟨h7, rfl⟩ := chk.1 h3
      refine ⟨[], _, .assert (h6.1 h7 ▸ h5), rfl, ⟨fun e he => ?_, fun v hv => by cases hv⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨by simp [checkNode, checkName], _, rfl⟩
    · cases h3
  · intro rs h1
    cases h1 with
    | assert h1 =>
      have hw : Row.write [some (.bool true)] [ty] = some [some (.bool true)] := by
        simp only [Row.write, Core.Datum.writeFields, Core.Datum.write]
      refine ⟨[(checkName n c.1, .table [[none]]), (n, .table [[some (.bool true)]])],
        (nodes_table hr).2 (.inl ⟨_, put_ok.2 ⟨_, h1, by simp [writeAll, ht, hw]⟩, chk.2 ⟨rfl, rfl⟩⟩), ⟨fun e he => ?_, fun v hv => by cases hv⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨by simp [checkNode, checkName], _, rfl⟩
  · constructor
    · rintro ⟨e, h1⟩
      rcases (nodes_table hr).1 h1 with ⟨rows, h2, h3⟩ | ⟨e, h2, _⟩
      · obtain ⟨a, w, rfl, h4, h5, h6⟩ := one h2
        exact ⟨_, .assertFails h5 fun h => bad.1 ⟨e, h3⟩ (h6.2 h)⟩
      · rcases put_err.1 ⟨e, h2⟩ with ⟨e, h2⟩ | ⟨res, h2, h3⟩
        · exact ⟨e, .assertErr h2⟩
        · obtain ⟨v, rfl, h4⟩ := stmt_single hs h2
          obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 (h4.trans hl)
          refine ⟨_, .assertFails h2 ?_⟩
          rintro rfl
          have hw : Row.write [some (.bool true)] [ty] = some [some (.bool true)] := by
            simp only [Row.write, Core.Datum.writeFields, Core.Datum.write]
          simp [writeAll, ht, hw] at h3
    · rintro ⟨e, h1⟩
      cases h1 with
      | @assertFails _ v h2 h3 =>
        cases h4 : writeAll q.types [[v]] with
        | none =>
          obtain ⟨e, h5⟩ := put_err.2 (.inr ⟨_, h2, h4⟩)
          exact ⟨e, (nodes_table hr).2 (.inr ⟨e, h5, rfl⟩)⟩
        | some rows =>
          have h5 := put_ok.2 ⟨_, h2, h4⟩
          obtain ⟨a, w, rfl, h6, _, _⟩ := one h5
          simp only [writeAll, ht, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h4
          obtain ⟨r, h7, _, h8, h9⟩ := h4
          cases h8; cases h9
          obtain ⟨e, h8⟩ := bad.2 fun h => h3 ((write_true h7).1 h)
          exact ⟨e, (nodes_table hr).2 (.inl ⟨_, h5, h8⟩)⟩
      | assertErr h2 =>
        obtain ⟨e, h3⟩ := put_err.2 (.inl ⟨e, h2⟩)
        exact ⟨e, (nodes_table hr).2 (.inr ⟨e, h3, rfl⟩)⟩

/-! ## Every statement -/

/-- 意味: 列の型が `ts` のテーブルの内容として、読んだ行が書き込んだままの値を持つこと。 -/
def Fits (ts : List SqlType) (C : Except Err (List Stored) → Prop) : Prop :=
  ∀ l, C (.ok l) → ∀ r ∈ l, ∀ vs : Row, vs.length = ts.length → (∀ i < ts.length, r i = vs[i]?) → Row.write vs ts = some vs

/-- 題名: 条件の付いていない文のノードには、その文に許される結果がちょうど許される

変数:
* `c` — 文
* `vers` — 書くテーブルの新しい版の名前
* `h` — 補助のノードの名前
* `its` — それまでに実行したノードの内容 -/
theorem plain_carries (hP : ∀ n, Helpers (M n)) {c : Command} {vers : List String} {h : String} (hc : c.sound = true) (hd : ∀ n q, c ≠ .drop n q) (hu : ∀ f d, c ≠ .gated f d)
    (hv : vers.length = c.writes.length) (hnd : ((c.nodes vers h).1.map (·.name)).Nodup)
    (hon : c.only (fun n => !((c.nodes vers h).1.map (·.name)).contains n) = true)
    (hw : Core.workName ∉ (c.nodes vers h).1.map (·.name))
    (ht : ∀ t d, c = .dml t d → (∀ s, its.lookup t.name ≠ some (.view s)) ∧ t.Settled (M (c.nodes vers h).2) (.mk (seen T (M (c.nodes vers h).2) its) [])) :
    Carries T M its (c.nodes vers h).1 vers (Command.Ev (M (c.nodes vers h).2) (seen T (M (c.nodes vers h).2) its) c) := by
  have one : ∀ {n}, c.writes = [n] → ∃ v, vers = [v] := fun hn => List.length_eq_one_iff.1 (by rw [hv, hn]; rfl)
  cases c with
  | dml t d =>
    obtain ⟨v, rfl⟩ := one rfl
    obtain ⟨h1, h2⟩ := ht _ _ rfl
    simp only [Command.sound, Bool.and_eq_true] at hc
    simp only [Command.only, Bool.and_eq_true] at hon
    exact dml_carries hP hc.1 hc.2 h1 hnd hon.2 (fun h3 => by have h4 := List.contains_iff_mem.2 h3; exact absurd hon.1 (by simp only [Command.nodes, List.headD_cons] at h4 ⊢; rw [h4]; decide)) hw h2
  | create _ _ _ q => obtain ⟨v, rfl⟩ := one rfl; exact create_carries hc
  | empty _ _ _ cs => obtain ⟨v, rfl⟩ := one rfl; exact empty_carries
  | drop n q => exact absurd rfl (hd n q)
  | gated f d => exact absurd rfl (hu f d)
  | query _ q => cases List.length_eq_zero_iff.1 hv; exact query_carries hc
  | assert q =>
    cases List.length_eq_zero_iff.1 hv
    simp only [Command.sound, Bool.and_eq_true, beq_iff_eq] at hc
    exact assert_carries hP hc.1.1 hc.1.2 hc.2
  | set ns q =>
    simp only [Command.sound, Bool.and_eq_true, beq_iff_eq] at hc
    have many : (Command.nodes vers h (.set ns q)) = (⟨h, false, q, none⟩ :: (vers.zip q.output).zipIdx.map (nth h), h) →
        Carries T M its (Command.nodes vers h (.set ns q)).1 vers
          (Command.Ev (M (Command.nodes vers h (.set ns q)).2) (seen T (M (Command.nodes vers h (.set ns q)).2) its) (.set ns q)) := by
      intro he
      rw [he] at hnd ⊢
      refine set_carries hc.1.1 hc.1.2 hc.2 hv ?_
      have h2 : (vers.zip q.output).zipIdx.map (fun p => p.1.1) = vers := by
        have h3 : (fun p : (String × (String × Col)) × Nat => p.1.1) = Prod.fst ∘ Prod.fst := rfl
        have h4 : vers.length = ns.length := hv
        rw [h3, ← List.map_map, List.zipIdx_map_fst, List.map_fst_zip (by omega)]
      have h5 : ((⟨h, false, q, none⟩ :: (vers.zip q.output).zipIdx.map (nth h) : List Node).map (·.name)) = h :: vers := by
        rw [List.map_cons, List.map_map]; exact congrArg (h :: ·) h2
      rwa [h5] at hnd
    match ns, many, hv, hc with
    | [_], _, hv, hc =>
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
      exact set_carries_one hc.1.1 hc.1.2 hc.2
    | [], many, _, _ => exact many rfl
    | _ :: _ :: _, many, _, _ => exact many rfl

theorem mapM_from {α β : Type} {f : α → Option β} {b : β} : ∀ {l : List α} {m : List β}, l.mapM f = some m → b ∈ m → ∃ a ∈ l, f a = some b
  | [], m, h, hb => by cases h; cases hb
  | a :: l, m, h, hb => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, h1, m, h2, rfl⟩ := h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨d, h3, h4⟩ := mapM_from h2 hb
      exact ⟨d, List.mem_cons_of_mem _ h3, h4⟩

theorem mapM_get {α β : Type} {f : α → Option β} {a : α} : ∀ {l : List α} {m : List β} {i : Nat}, l.mapM f = some m → l[i]? = some a → f a = m[i]?
  | [], _, _, _, h => by simp at h
  | c :: l, m, i, h, hi => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, h1, m, h2, rfl⟩ := h
    cases i with
    | zero => cases hi; exact h1
    | succ i =>
      rw [List.getElem?_cons_succ] at hi ⊢
      exact mapM_get h2 hi

theorem unmoved_typed {m : Meaning} {T : Tables} : ∀ {ts : List Target} {rs : List (List (List Value))} {names : List String}, Unmoved m T ts (.ok rs) → names.length = ts.length →
    ∃ ks : List (String × List SqlType × List (List Value)), ks.map (·.1) = names ∧ ks.map (·.2.1) = ts.map (·.types) ∧ ks.map (·.2.2) = rs ∧
      ∀ k ∈ ks, ∀ r ∈ k.2.2, Row.write r k.2.1 = some r
  | [], _, _, h, hn => by cases h; cases List.length_eq_zero_iff.1 hn; exact ⟨[], rfl, rfl, rfl, nofun⟩
  | _ :: _, _, [], _, hn => by cases hn
  | t :: ts, _, n :: names, h, hn => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨ks, rfl, k2, rfl, k4⟩ := unmoved_typed h2 (Nat.succ.inj hn)
      refine ⟨(n, t.types, _) :: ks, rfl, by simp [k2], rfl, fun k hk r hr => ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · obtain ⟨res, _, h3⟩ := put_ok.1 h1
        obtain ⟨a, _, h4⟩ := mapM_from h3 hr
        exact Core.Row.write_again h4
      · exact k4 k hk r hr

/-- What stays as it is are the tables that the statement would write, with their types. -/
theorem Command.kept_ok {c : Command} {ts : List Target} (hc : c.sound = true) (h : c.kept = some ts) :
    ts.length = c.writes.length ∧ ts.map (·.types) = c.types ∧ ∀ t ∈ ts, t.Sound := by
  cases c with
  | dml t d => cases h; exact ⟨rfl, rfl, fun u hu => by cases List.mem_singleton.1 hu; exact Target.sound_iff.1 (Bool.and_eq_true_iff.1 hc).1⟩
  | query | assert => cases h; exact ⟨rfl, rfl, nofun⟩
  | set ns q =>
    cases h
    simp only [Command.sound, Bool.and_eq_true, beq_iff_eq] at hc
    have hk : ∀ c ∈ q.output, c.2.type.sql?.isSome = true := by
      have := hc.1.1; simp only [Stmt.kept, Bool.and_eq_true, List.all_eq_true] at this; exact this.2
    refine ⟨by simp [Command.writes, hc.2], ?_, fun t ht => ?_⟩
    · have key : ∀ {l : List (String × Col)} {ns : List String}, (∀ c ∈ l, c.2.type.sql?.isSome = true) → l.length = ns.length →
          ((ns.zip l).map fun p => (⟨p.1, [p.2.2], []⟩ : Target)).map (·.types) = (l.filterMap (·.2.type.sql?)).map ([·]) := by
        intro l
        induction l with
        | nil => intro ns _ h; cases List.length_eq_zero_iff.1 h.symm; rfl
        | cons c l ih =>
          intro ns hk hl
          cases ns with
          | nil => cases hl
          | cons n ns =>
            obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hk c List.mem_cons_self)
            rw [List.zip_cons_cons, List.map_cons, List.map_cons, ih (fun c hc => hk c (List.mem_cons_of_mem _ hc)) (Nat.succ.inj hl)]
            simp [Target.types, hu]
      exact key hk hc.2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact ⟨fun c hc => by cases List.mem_singleton.1 hc; exact hk _ (List.of_mem_zip hp).2, by simp [Target.ids], nofun⟩
  | _ => cases h

/-- **What a statement writes has the types of its table.**

意味: 文が書いた内容 1 つずつの、名前（`names`）と、列の型と、行。 -/
theorem command_typed {m : Meaning} {T : Tables} {c : Command} (hc : c.sound = true) {rs} (h : Command.Ev m T c (.ok rs)) {names : List String}
    (hn : names.length = c.writes.length) : ∃ ks : List (String × List SqlType × List (List Value)), ks.map (·.1) = names ∧ ks.map (·.2.1) = c.types ∧ ks.map (·.2.2) = rs ∧
      ∀ k ∈ ks, ∀ r ∈ k.2.2, Row.write r k.2.1 = some r := by
  induction c generalizing names with
  | gated f c ih =>
    simp only [Command.sound, Bool.and_eq_true] at hc
    cases h with
    | taken _ _ h1 => exact ih hc.1 h1 hn
    | shut _ _ h1 h2 =>
      obtain ⟨k1, k2, _⟩ := Command.kept_ok hc.1 h1
      have := unmoved_typed h2 (hn.trans k1.symm)
      rw [k2] at this; exact this
  | _ => exact plain (fun _ _ => nofun) hc h hn
where
 plain {m : Meaning} {T : Tables} {c : Command} {rs : List (List (List Value))} {names : List String} (hu : ∀ f d, c ≠ .gated f d) (hc : c.sound = true)
    (h : Command.Ev m T c (.ok rs)) (hn : names.length = c.writes.length) :
    ∃ ks : List (String × List SqlType × List (List Value)), ks.map (·.1) = names ∧ ks.map (·.2.1) = c.types ∧ ks.map (·.2.2) = rs ∧ ∀ k ∈ ks, ∀ r ∈ k.2.2, Row.write r k.2.1 = some r := by
  have put : ∀ {ts E} {rows : List (List Value)}, Put ts E (.ok rows) → ∀ r ∈ rows, Row.write r ts = some r := by
    intro ts E rows h r hr
    obtain ⟨res, _, h1⟩ := put_ok.1 h
    obtain ⟨a, _, h2⟩ := mapM_from h1 hr
    exact Core.Row.write_again h2
  have typed : ∀ {n : String} {ts : List SqlType} {rows : List (List Value)}, (∀ r ∈ rows, Row.write r ts = some r) →
      ∀ k ∈ [(n, ts, rows)], ∀ r ∈ k.2.2, Row.write r k.2.1 = some r := by
    intro n ts rows h k hk
    cases List.mem_singleton.1 hk; exact h
  cases h with
  | taken | shut => exact absurd rfl (hu _ _)
  | dml h1 => obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 hn; exact ⟨[(_, _, _)], rfl, rfl, rfl, typed (put h1)⟩
  | create h1 => obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 hn; exact ⟨[(_, _, _)], rfl, rfl, rfl, typed (put h1)⟩
  | empty => obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 hn; exact ⟨[(_, _, _)], rfl, rfl, rfl, by simp⟩
  | assert | query => cases List.length_eq_zero_iff.1 hn; exact ⟨[], rfl, rfl, rfl, by simp⟩
  | @set ns q vs h1 =>
    change names.length = ns.length at hn
    simp only [Command.sound, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨_, h2, h3, h4⟩ := put_single hc.1.2 h1
    cases h2
    have hty := kept_types hc.1.1
    have l1 : (q.types.zip vs).length = ns.length := by simp [hty.1, h3, hc.2]
    refine ⟨(names.zip (q.types.zip vs)).map fun k => (k.1, [k.2.1], [[k.2.2]]), ?_, ?_, ?_, ?_⟩
    · rw [List.map_map]; exact List.map_fst_zip (by omega)
    · rw [List.map_map]
      show (names.zip (q.types.zip vs)).map ((fun k : SqlType × Value => [k.1]) ∘ Prod.snd) = q.types.map ([·])
      rw [← List.map_map, List.map_snd_zip (by omega)]
      show (q.types.zip vs).map ((fun k : SqlType => [k]) ∘ Prod.fst) = _
      rw [← List.map_map, List.map_fst_zip (by omega)]
    · rw [List.map_map]
      show (names.zip (q.types.zip vs)).map ((fun k : SqlType × Value => [[k.2]]) ∘ Prod.snd) = vs.map fun v => [[v]]
      rw [← List.map_map, List.map_snd_zip (by omega)]
      show (q.types.zip vs).map ((fun k : Value => [[k]]) ∘ Prod.snd) = _
      rw [← List.map_map, List.map_snd_zip (by omega)]
    · intro k hk r hr
      obtain ⟨⟨a, ty, v⟩, h5, rfl⟩ := List.mem_map.1 hk
      cases List.mem_singleton.1 hr
      obtain ⟨i, h6⟩ := List.mem_iff_getElem?.1 (List.of_mem_zip h5).2
      obtain ⟨h7, h8⟩ := List.getElem?_zip_eq_some.1 h6
      exact write_at h4 h8 h7

theorem settled_of {m : Meaning} {T : Tables} {t : Target} (ht : t.Sound) (h : Fits t.types (T t.name)) : t.Settled m (.mk T []) := by
  intro as h1 r hr
  have hids : Head.ids ⟨t.cols, false, []⟩ = t.ids := ht.types.ids
  have hat : Head.at ⟨t.cols, false, []⟩ (List.range t.cols.length) = List.range t.cols.length := by
    simp only [Head.at]
    rw [List.filter_eq_self.2 fun p hp => ht.types _ (List.of_mem_zip hp).1, List.map_snd_zip (by simp)]
  have hlen : t.types.length = t.cols.length := allKept_types ht.types
  have hv := ht.vals h1 hr
  unfold Target.scan at h1
  cases h1 with
  | @table _ _ _ _ _ _ l _ rows h2 h3 h4 =>
    obtain ⟨vs, h5, rfl⟩ := List.mem_map.1 (h4.mem_iff.1 hr)
    obtain ⟨s, h6, h7⟩ := mapM_from h3 h5
    rw [hat] at h7
    have h8 : vs.length = t.cols.length := by simpa using mapM_len h7
    have h9 : t.val (Asn.of (Head.ids ⟨t.cols, false, []⟩) vs) = vs := by
      rw [hids] at hv ⊢
      have := vals_of ht.nodup (vs := vs) (by simp [Target.ids, h8])
      exact Option.some.inj (hv.symm.trans this)
    rw [h9]
    refine h _ h2 s h6 vs (h8.trans hlen.symm) fun i hi => mapM_get h7 ?_
    rw [List.getElem?_range (by omega)]

/-! ## Statements under a flag -/

theorem table_at {cs : List Col} (hk : AllKept cs) : Head.at ⟨cs, false, []⟩ (List.range cs.length) = List.range cs.length := by
  simp only [Head.at]
  rw [List.filter_eq_self.2 fun p hp => hk _ (List.of_mem_zip hp).1, List.map_snd_zip (by simp)]

theorem mapM_back {α β : Type} {f : β → Option α} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f (g a) = some a) → (l.map g).mapM f = some l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.mapM_cons, h a List.mem_cons_self, mapM_back fun b hb => h b (List.mem_cons_of_mem _ hb)]; rfl

/-- 意味: 列が `cs` のテーブル `n` のすべての行を、そのまま渡す文。 -/
abbrev whole_scan (cs : List Col) (n : String) : Stmt := stmtOf cs (.table ⟨cs, false, []⟩ n "" (List.range cs.length))

/-- **Every row, as it is.** Nothing but the number of the columns matters.

題名: テーブルをそのまま読む文の結果は、テーブルの行の、どれかの並びである

変数:
* `cs` — 列
* `n` — テーブルの名前
* `rows` — 結果の行 -/
theorem whole_ok {m : Meaning} {T : Tables} {cs : List Col} {n : String} {rows} (hk : AllKept cs) (hn : (cs.map (·.id)).Nodup) : Stmt.Ev m T (whole_scan cs n) (.ok rows) ↔
    ∃ t vs, T n (.ok t) ∧ t.mapM (fun r => (List.range cs.length).mapM r) = some vs ∧ rows.Perm vs := by
  have hids : Head.ids ⟨cs, false, []⟩ = cs.map (·.id) := hk.ids
  have back : ∀ {t : List Stored} {vs : List (List Value)}, t.mapM (fun r => (List.range cs.length).mapM r) = some vs →
      (vs.map (Asn.of (cs.map (·.id)))).mapM (Asn.vals · (cs.map (·.id))) = some vs := fun h => mapM_back fun v hv => by
    obtain ⟨s, _, h1⟩ := mapM_from h hv
    exact vals_of hn (by have := mapM_len h1; simp at this ⊢; exact this.symm)
  rw [stmt_ok]
  constructor
  · rintro ⟨us, ⟨l, h1, h2⟩, h3⟩
    cases h1 with
    | @table _ _ _ _ _ _ t _ vs h4 h5 h6 =>
      rw [table_at hk] at h5
      rw [hids] at h6
      obtain ⟨us', h7, h8⟩ := mapM_shuffle h6 h2
      rw [back h5] at h7; cases h7
      exact ⟨t, vs, h4, h5, h3.trans h8⟩
  · rintro ⟨t, vs, h1, h2, h3⟩
    exact ⟨vs, ⟨_, .table h1 (by rw [table_at hk]; exact h2) (by rw [hids]), back h2⟩, h3⟩

theorem whole_err {m : Meaning} {T : Tables} {cs : List Col} {n : String} {e} : Stmt.Ev m T (whole_scan cs n) (.error e) ↔ T n (.error e) := by
  rw [stmt_err]
  constructor
  · intro h
    cases h with
    | tableErr h => exact h
    | input h _ => simp [stmtOf, Scan.inputs] at h
  · exact fun h => .tableErr h

/-- Two statements that read all of a table under other names of columns have the same results. -/
theorem whole_same {m m' : Meaning} {T T' : Tables} {cs cs' : List Col} {n : String} (hk : AllKept cs) (hn : (cs.map (·.id)).Nodup) (hk' : AllKept cs')
    (hn' : (cs'.map (·.id)).Nodup) (hl : cs'.length = cs.length) (hT : ∀ r, T n r ↔ T' n r) {res} : Stmt.Ev m T (whole_scan cs n) res ↔ Stmt.Ev m' T' (whole_scan cs' n) res := by
  cases res with
  | error e => rw [whole_err, whole_err, hT]
  | ok rows => rw [whole_ok hk hn, whole_ok hk' hn', hl]; simp only [hT]

/-- 意味: 文 `s` の列が、テーブル `t` の列と、順に同じ型を持つこと。 -/
def Stmt.Over (s : Stmt) (t : Target) : Prop := s.asRead = false ∧ s.output.map (·.2.type) = t.cols.map (·.type)

theorem Stmt.Over.keeps {s : Stmt} {t : Target} (h : s.Over t) (ht : t.Sound) {m m' : Meaning} {T T' : Tables} (hT : ∀ r, T t.name r ↔ T' t.name r) {res} :
    Put (s.keeps t.name).types (Stmt.Ev m T (s.keeps t.name)) res ↔ Put t.types (Stmt.Ev m' T' t.all) res := by
  let cs : List Col := s.output.zipIdx.map fun (c, k) => ⟨k, "$before", c.1, c.2.type⟩
  have hs : s.keeps t.name = whole_scan cs t.name := by unfold Stmt.keeps; rw [h.1]; rfl
  have hty : cs.map (·.type) = t.cols.map (·.type) := by
    rw [← h.2]
    show (s.output.zipIdx.map _).map _ = _
    rw [List.map_map]
    exact (List.map_map (l := s.output.zipIdx) (f := Prod.fst) (g := fun c : String × Col => c.2.type)).symm.trans (by rw [List.zipIdx_map_fst])
  have hid : cs.map (·.id) = List.range s.output.length := by
    show (s.output.zipIdx.map _).map _ = _
    rw [List.map_map]
    exact (List.zipIdx_map_snd 0 s.output).trans (List.range_eq_range' ..).symm
  have hk : AllKept cs := fun c hc => by
    have : c.type ∈ t.cols.map (·.type) := hty ▸ List.mem_map_of_mem hc
    obtain ⟨d, h1, h2⟩ := List.mem_map.1 this
    rw [← h2]; exact ht.types d h1
  have h1 : (whole_scan cs t.name).types = t.types := by
    rw [stmtOf_types]
    exact (List.filterMap_map ..).symm.trans ((congrArg (List.filterMap Ty.sql?) hty).trans (List.filterMap_map ..))
  rw [hs, h1]
  exact exists_congr fun r => and_congr_left fun _ => whole_same hk (hid ▸ List.nodup_range) ht.types ht.nodup (by simpa using (congrArg List.length hty).symm) hT

/-- The last node of a statement that changes rows gives the version after it; the nodes before it only help. -/
theorem Dml.nodes_last {next : String} {t : Target} {d : Dml} : ∃ init s, d.nodes next t = init ++ [⟨next, false, s, none⟩] ∧ s.Over t ∧
    ∀ x ∈ init, x.isView = false ∧ x.gate = none := by
  have h0 : ∀ {s}, (stmtOf t.cols s).Over t := ⟨rfl, by simp [stmtOf, Function.comp_def]⟩
  cases d with
  | update c sets =>
    refine ⟨[], _, rfl, ⟨rfl, ?_⟩, nofun⟩
    have : ∀ {b : ColId}, (fresh b t.cols).map (·.type) = t.cols.map (·.type) := by
      intro b
      unfold fresh
      rw [List.map_map]
      exact (List.map_map (l := t.cols.zipIdx) (f := Prod.fst) (g := fun c : Col => c.type)).symm.trans (by rw [List.zipIdx_map_fst])
    dsimp only
    rw [List.map_map]
    exact (List.map_map (f := Prod.snd) (g := fun c : Col => c.type)).symm.trans (by rw [List.map_snd_zip (by simp [fresh]), this])
  | merge => exact ⟨[_, _], _, rfl, h0, by simp⟩
  | insert | delete | truncate => exact ⟨[], _, rfl, h0, nofun⟩

theorem nodes_cons {n : String} {q : Stmt} {g : Option Core.Gate} {rest : List Node} {res} : Nodes.Ev T M its (⟨n, false, q, g⟩ :: rest) res ↔
    (∃ rows, Ran T (M n) its g q (.ok rows) ∧ Nodes.Ev T M ((n, .table rows) :: its) rest res) ∨ ∃ e, Ran T (M n) its g q (.error e) ∧ res = .error e := by
  constructor
  · intro h
    cases h with
    | table h1 h2 => exact .inl ⟨_, h1, h2⟩
    | fail h1 => exact .inr ⟨_, h1, rfl⟩
  · rintro (⟨rows, h1, h2⟩ | ⟨e, h, rfl⟩)
    · exact .table h1 h2
    · exact .fail h

section Flag
variable {f : String} {rows0 : List (List Value)}

/-- What a node under a flag computes, where the flag is one table for every node. -/
theorem ran_flag {m : Meaning} (hf : its.lookup f = some (.table rows0)) {b : Option String} {q : Stmt} {res} : Ran T m its (some ⟨f, b⟩) q res ↔
    (Opened (rows0.map store) ∧ Written T m its q res) ∨ ¬ Opened (rows0.map store) ∧ match b with
      | some b => Written T m its (q.keeps b) res
      | none => res = .ok [] := by
  constructor
  · rintro ⟨r, h1, h2⟩; cases (seen_table hf).1 h1; exact h2
  · exact fun h => ⟨_, (seen_table hf).2 rfl, h⟩

theorem lookup_next {n : String} {rows : List (List Value)} (hf : its.lookup f = some (.table rows0)) (h : n ≠ f) : ((n, .table rows) :: its).lookup f = some (.table rows0) := by
  rw [List.lookup_cons, beq_eq_false_iff_ne.2 h.symm]; exact hf

theorem lookup_past {α : Type} {n : String} {m : List (String × α)} : ∀ {l : List (String × α)}, (∀ e ∈ l, e.1 ≠ n) → (l ++ m).lookup n = m.lookup n
  | [], _ => rfl
  | (k, v) :: l, h => by
    rw [List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.2 (h _ List.mem_cons_self).symm]
    exact lookup_past fun e he => h e (List.mem_cons_of_mem _ he)

theorem under_open (ho : Opened (rows0.map store)) {b : List (String × String)} : ∀ {ns : List Node} {its : List (String × Item)} {res},
    its.lookup f = some (.table rows0) → f ∉ ns.map (·.name) → (∀ x ∈ ns, x.isView = false ∧ x.gate = none) →
    (Nodes.Ev T M its (ns.map (Node.under f b)) res ↔ Nodes.Ev T M its ns res)
  | [], _, _, _, _, _ => .rfl
  | ⟨n, v, q, g⟩ :: ns, its, res, hf, hn, hx => by
    obtain ⟨rfl, rfl⟩ : v = false ∧ g = none := hx _ List.mem_cons_self
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    show Nodes.Ev T M its (⟨n, false, q, some _⟩ :: _) res ↔ _
    rw [nodes_cons, nodes_cons]
    have h1 : ∀ r, Ran T (M n) its (some ⟨f, b.lookup n⟩) q r ↔ Ran T (M n) its none q r := fun r => by
      rw [ran_flag hf]; exact ⟨fun h => h.elim (·.2) fun h => absurd ho h.1, fun h => .inl ⟨ho, h⟩⟩
    simp only [h1]
    refine or_congr (exists_congr fun rows => and_congr_right fun _ => ?_) .rfl
    exact under_open ho (lookup_next hf (Ne.symm hn.1)) hn.2 fun x h => hx x (List.mem_cons_of_mem _ h)

/-- The nodes that only help have no rows where the flag is not TRUE. -/
theorem under_shut (ho : ¬ Opened (rows0.map store)) {b : List (String × String)} : ∀ {ns : List Node} {its : List (String × Item)} {res},
    its.lookup f = some (.table rows0) → f ∉ ns.map (·.name) → (∀ x ∈ ns, x.isView = false ∧ b.lookup x.name = none) →
    (Nodes.Ev T M its (ns.map (Node.under f b)) res ↔ res = .ok ((ns.map fun x => (x.name, .table [])).reverse ++ its))
  | [], _, _, _, _, _ => nodes_nil
  | ⟨n, v, q, g⟩ :: ns, its, res, hf, hn, hx => by
    obtain ⟨rfl, h2⟩ : v = false ∧ b.lookup n = none := hx _ List.mem_cons_self
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    show Nodes.Ev T M its (⟨n, false, q, some ⟨f, b.lookup n⟩⟩ :: _) res ↔ _
    rw [nodes_cons]
    have h1 : ∀ r, Ran T (M n) its (some ⟨f, b.lookup n⟩) q r ↔ r = .ok [] := fun r => by
      rw [ran_flag hf, h2]; exact ⟨fun h => h.elim (fun h => absurd h.1 ho) (·.2), fun h => .inr ⟨ho, h⟩⟩
    simp only [h1]
    have h3 := under_shut ho (b := b) (res := res) (lookup_next (rows := []) hf (Ne.symm hn.1)) hn.2 fun x h => hx x (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    constructor
    · rintro (⟨_, h, h4⟩ | ⟨_, h, _⟩) <;> cases h
      exact h3.1 h4
    · exact fun h => .inl ⟨_, rfl, h3.2 h⟩

/-- What stays as it is does not depend on the functions, and only on the tables themselves. -/
theorem unmoved_same {m m' : Meaning} {T T' : Tables} : ∀ {ts : List Target} {res}, (∀ t ∈ ts, t.Sound ∧ ∀ r, T t.name r ↔ T' t.name r) → (Unmoved m T ts res ↔ Unmoved m' T' ts res) := by
  have one : ∀ {m m' : Meaning} {T T' : Tables} {t : Target} {r}, t.Sound → (∀ r, T t.name r ↔ T' t.name r) → Put t.types (Stmt.Ev m T t.all) r → Put t.types (Stmt.Ev m' T' t.all) r :=
    fun ht hT ⟨r, h1, h2⟩ => ⟨r, (whole_same ht.types ht.nodup ht.types ht.nodup rfl hT).1 h1, h2⟩
  have half : ∀ {m m' : Meaning} {T T' : Tables} {ts : List Target} {res}, (∀ t ∈ ts, t.Sound ∧ ∀ r, T t.name r ↔ T' t.name r) → Unmoved m T ts res → Unmoved m' T' ts res := by
    intro m m' T T' ts res ht h
    induction h with
    | nil => exact .nil
    | cons h1 _ ih => exact .cons (one (ht _ (.head _)).1 (ht _ (.head _)).2 h1) (ih fun t h => ht t (.tail _ h))
    | err h1 => exact .err (one (ht _ (.head _)).1 (ht _ (.head _)).2 h1)
    | later h1 _ ih => exact .later (one (ht _ (.head _)).1 (ht _ (.head _)).2 h1) (ih fun t h => ht t (.tail _ h))
  intro ts res ht
  exact ⟨half ht, half fun t h => ⟨(ht t h).1, fun r => ((ht t h).2 r).symm⟩⟩

/-- 意味: 文の後の版を作るノード 1 つ。名前と、文と、文を行わないときに残すテーブル。 -/
abbrev Last := String × Stmt × Target

/-- The nodes that give the versions after the statement have the versions before it where the flag is not TRUE. -/
theorem last_shut (ho : ¬ Opened (rows0.map store)) {m : Meaning} : ∀ {ls : List Last} {its : List (String × Item)} {res},
    its.lookup f = some (.table rows0) → f ∉ ls.map (·.1) → (∀ l ∈ ls, l.2.1.Over l.2.2 ∧ l.2.2.Sound ∧ (∀ s, its.lookup l.2.2.name ≠ some (.view s)) ∧ ∀ v ∈ ls.map (·.1), v ≠ l.2.2.name) →
    (Nodes.Ev T M its (ls.map fun l => ⟨l.1, false, l.2.1, some ⟨f, some l.2.2.name⟩⟩) res ↔
      (∃ rs, Unmoved m (seen T m its) (ls.map (·.2.2)) (.ok rs) ∧ res = .ok (((ls.map (·.1)).zip (rs.map Item.table)).reverse ++ its)) ∨
        ∃ e, Unmoved m (seen T m its) (ls.map (·.2.2)) (.error e) ∧ res = .error e)
  | [], its, res, _, _, _ => by
    rw [List.map_nil, nodes_nil]
    constructor
    · exact fun h => .inl ⟨[], .nil, h⟩
    · rintro (⟨_, h, e⟩ | ⟨_, h, _⟩) <;> cases h
      exact e
  | (v, s, t) :: ls, its, res, hf, hn, hl => by
    obtain ⟨h1, h2, h3, h4⟩ := hl _ List.mem_cons_self
    simp only [List.map_cons, List.mem_cons, not_or] at hn h4
    have h5 : ∀ r, Ran T (M v) its (some ⟨f, some t.name⟩) s r ↔ Put t.types (Stmt.Ev m (seen T m its) t.all) r := fun r => by
      rw [ran_flag hf]
      have h6 : Written T (M v) its (s.keeps t.name) r ↔ _ := (put_written (by exact h1.1)).trans (h1.keeps h2 (T' := seen T m its) (m' := m) fun r => seen_any h3)
      exact ⟨fun h => h.elim (fun h => absurd h.1 ho) fun h => h6.1 h.2, fun h => .inr ⟨ho, h6.2 h⟩⟩
    have ne : ∀ {l}, l ∈ ls → v ≠ l.2.2.name := fun h => (hl _ (List.mem_cons_of_mem _ h)).2.2.2 v (by simp)
    have ih := fun rows res => last_shut ho (m := m) (ls := ls) (its := (v, .table rows) :: its) (res := res) (lookup_next hf (Ne.symm hn.1)) hn.2 fun l h => by
      obtain ⟨a1, a2, a3, a4⟩ := hl l (List.mem_cons_of_mem _ h)
      exact ⟨a1, a2, fun q => by rw [List.lookup_cons, beq_eq_false_iff_ne.2 (ne h).symm]; exact a3 q, fun u hu => a4 u (List.mem_cons_of_mem _ hu)⟩
    have back : ∀ rows res, Unmoved m (seen T m ((v, .table rows) :: its)) (ls.map (·.2.2)) res ↔ Unmoved m (seen T m its) (ls.map (·.2.2)) res := fun rows res => by
      refine unmoved_same fun u hu => ?_
      obtain ⟨l, h, rfl⟩ := List.mem_map.1 hu
      exact ⟨(hl l (List.mem_cons_of_mem _ h)).2.1, fun r => seen_extra (extra := [(v, .table rows)]) fun e he => by cases List.mem_singleton.1 he; exact ne h⟩
    rw [List.map_cons, nodes_cons]
    simp only [h5, ih, back, List.map_cons]
    constructor
    · rintro (⟨rows, a1, ⟨rs, a2, rfl⟩ | ⟨e, a2, rfl⟩⟩ | ⟨e, a1, rfl⟩)
      · exact .inl ⟨rows :: rs, .cons a1 a2, by simp⟩
      · exact .inr ⟨e, .later a1 a2, rfl⟩
      · exact .inr ⟨e, .err a1, rfl⟩
    · rintro (⟨_, a1, rfl⟩ | ⟨e, a1, rfl⟩)
      · cases a1 with | cons a1 a2 => exact .inl ⟨_, a1, .inl ⟨_, a2, by simp⟩⟩
      · cases a1 with
        | err a1 => exact .inr ⟨e, a1, rfl⟩
        | later a1 a2 => exact .inl ⟨_, a1, .inr ⟨e, a2, rfl⟩⟩

end Flag

section Gated
variable {m : Meaning} {T : Tables} {f : String} {l : List Stored} {c : Command} {res}

theorem gated_open (hf : ∀ r, T f r ↔ r = .ok l) (ho : Opened l) : Command.Ev m T (.gated f c) res ↔ Command.Ev m T c res := by
  constructor
  · intro h
    cases h with
    | taken _ _ h => exact h
    | shut h1 h2 => cases (hf _).1 h1; exact absurd ho h2
    | flagErr h => cases (hf _).1 h
  · exact .taken ((hf _).2 rfl) ho

theorem gated_shut (hf : ∀ r, T f r ↔ r = .ok l) (ho : ¬ Opened l) {ts : List Target} (hk : c.kept = some ts) : Command.Ev m T (.gated f c) res ↔ Unmoved m T ts res := by
  constructor
  · intro h
    cases h with
    | taken h1 h2 => cases (hf _).1 h1; exact absurd h2 ho
    | shut _ _ h1 h2 => rw [hk] at h1; cases h1; exact h2
    | flagErr h => cases (hf _).1 h
  · exact .shut ((hf _).2 rfl) ho hk

end Gated

theorem Command.nodes_plain {c : Command} {vers : List String} {h : String} (hu : ∀ f d, c ≠ .gated f d) : ∀ x ∈ (c.nodes vers h).1, x.isView = false ∧ x.gate = none := by
  cases c with
  | gated f d => exact absurd rfl (hu f d)
  | dml t d =>
    obtain ⟨init, s, h1, _, h2⟩ := Dml.nodes_last (next := vers.headD h) (t := t) (d := d)
    intro x hx
    simp only [Command.nodes, h1, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h2 x hx
    · exact ⟨rfl, rfl⟩
  | drop => nofun
  | create | empty | query => intro x hx; cases List.mem_singleton.1 hx; exact ⟨rfl, rfl⟩
  | assert =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨rfl, rfl⟩
    · cases List.mem_singleton.1 hx; exact ⟨rfl, rfl⟩
  | set ns q =>
    have many : ∀ x ∈ (⟨h, false, q, none⟩ :: (vers.zip q.output).zipIdx.map (nth h) : List Node), x.isView = false ∧ x.gate = none := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨rfl, rfl⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, rfl⟩
    match ns with
    | [_] => intro x hx; cases List.mem_singleton.1 hx; exact ⟨rfl, rfl⟩
    | [] | _ :: _ :: _ => exact many

/-- The nodes of a statement that can stand under a flag: those that only help, and one for each table it writes. -/
theorem Command.nodes_split {c : Command} {vers : List String} {h : String} {ts : List Target} (hc : c.sound = true) (hk : c.kept = some ts) (hv : vers.length = ts.length) :
    ∃ init, ∃ ls : List Last, (c.nodes vers h).1 = init ++ ls.map (fun l => ⟨l.1, false, l.2.1, none⟩) ∧ ls.map (·.1) = vers ∧ ls.map (·.2.2) = ts ∧ ∀ l ∈ ls, l.2.1.Over l.2.2 := by
  cases c with
  | dml t d =>
    cases hk
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain ⟨init, s, h1, h2, _⟩ := Dml.nodes_last (next := v) (t := t) (d := d)
    exact ⟨init, [(v, s, t)], h1, rfl, rfl, fun l hl => by cases List.mem_singleton.1 hl; exact h2⟩
  | query => cases hk; cases List.length_eq_zero_iff.1 hv; exact ⟨[_], [], rfl, rfl, rfl, nofun⟩
  | assert => cases hk; cases List.length_eq_zero_iff.1 hv; exact ⟨[_, _], [], rfl, rfl, rfl, nofun⟩
  | set ns q =>
    cases hk
    simp only [Command.sound, Bool.and_eq_true, beq_iff_eq] at hc
    have hq : q.asRead = false := by have := hc.1.1; simp only [Stmt.kept, Bool.and_eq_true, Bool.not_eq_true'] at this; exact this.1
    have hl : vers.length = ns.length := hv.trans (by simp [hc.2])
    have many : (Command.nodes vers h (.set ns q)).1 = ⟨h, false, q, none⟩ :: (vers.zip q.output).zipIdx.map (nth h) →
        ∃ init, ∃ ls : List Last, (Command.nodes vers h (.set ns q)).1 = init ++ ls.map (fun l => ⟨l.1, false, l.2.1, none⟩) ∧ ls.map (·.1) = vers ∧
          ls.map (·.2.2) = (ns.zip q.output).map (fun p => ⟨p.1, [p.2.2], []⟩) ∧ ∀ l ∈ ls, l.2.1.Over l.2.2 := by
      intro he
      rw [he]
      have e1 : ((ns.zip (vers.zip q.output).zipIdx).map fun p => (p.2.1.1, ((nth h p.2).stmt, (⟨p.1, [p.2.1.2.2], []⟩ : Target)))).map
          (fun l : Last => (⟨l.1, false, l.2.1, none⟩ : Node)) = (vers.zip q.output).zipIdx.map (nth h) := by
        rw [List.map_map]
        exact (List.map_map (f := Prod.snd) (g := nth h)).symm.trans (by rw [List.map_snd_zip (by simp only [List.length_zipIdx, List.length_zip]; omega)])
      refine ⟨[_], _, by rw [List.singleton_append, e1], ?_, ?_, ?_⟩
      · rw [List.map_map]
        refine (List.map_map (f := Prod.snd) (g := fun p : (String × String × Col) × Nat => p.1.1)).symm.trans ?_
        rw [List.map_snd_zip (by simp only [List.length_zipIdx, List.length_zip]; omega)]
        refine (List.map_map (f := Prod.fst) (g := Prod.fst)).symm.trans ?_
        rw [List.zipIdx_map_fst, List.map_fst_zip (by omega)]
      · rw [List.map_map]
        refine List.ext_getElem (by simp only [List.length_map, List.length_zipIdx, List.length_zip]; omega) fun i a1 a2 => ?_
        simp
      · intro l hl
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hl
        exact ⟨rfl, rfl⟩
    match ns, many, hl, hc with
    | [n], _, hl, hc =>
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hl
      obtain ⟨c, hco⟩ := List.length_eq_one_iff.1 hc.2
      refine ⟨[], [(v, q, ⟨n, [c.2], []⟩)], rfl, rfl, by simp [hco], fun l hl => ?_⟩
      cases List.mem_singleton.1 hl; exact ⟨hq, by simp [hco]⟩
    | [], many, _, _ => exact many rfl
    | _ :: _ :: _, many, _, _ => exact many rfl
  | _ => cases hk

/-- **Every statement, one under a flag included.** The flag is one table for all nodes of the statement.

題名: 文のノードには、その文に許される結果がちょうど許される。条件の付いた文でも同じである

変数:
* `c` — 文
* `vers` — 書くテーブルの新しい版の名前
* `h` — 補助のノードの名前
* `its` — それまでに実行したノードの内容 -/
theorem command_carries (hP : ∀ n, Helpers (M n)) {c : Command} {vers : List String} {h : String} (hc : c.sound = true) (hd : ∀ n q, c ≠ .drop n q)
    (hv : vers.length = c.writes.length) (hnd : ((c.nodes vers h).1.map (·.name)).Nodup)
    (hon : c.only (fun n => !((c.nodes vers h).1.map (·.name)).contains n) = true)
    (hw : Core.workName ∉ (c.nodes vers h).1.map (·.name)) (hfl : ∀ f d, c = .gated f d → ∃ rows, its.lookup f = some (.table rows))
    (hkt : ∀ f d, c = .gated f d → ∀ t ∈ d.kept.getD [], ∀ s, its.lookup t.name ≠ some (.view s))
    (ht : ∀ t d, (c = .dml t d ∨ ∃ f, c = .gated f (.dml t d)) →
      (∀ s, its.lookup t.name ≠ some (.view s)) ∧ t.Settled (M (c.nodes vers h).2) (.mk (seen T (M (c.nodes vers h).2) its) [])) :
    Carries T M its (c.nodes vers h).1 vers (Command.Ev (M (c.nodes vers h).2) (seen T (M (c.nodes vers h).2) its) c) := by
  by_cases hu : ∀ f d, c ≠ .gated f d
  · exact plain_carries hP hc hd hu hv hnd hon hw fun t d h => ht t d (.inl h)
  simp only [ne_eq, Classical.not_forall, Classical.not_not] at hu
  obtain ⟨f, d, rfl⟩ := hu
  obtain ⟨rows0, hf⟩ := hfl f d rfl
  simp only [Command.sound, Bool.and_eq_true] at hc
  obtain ⟨ts, hk⟩ := Option.isSome_iff_exists.1 hc.2
  have hkt := hkt f d rfl
  let b : List (String × String) := vers.zip (ts.map (·.name))
  have hns : (Command.gated f d).nodes vers h = ((d.nodes vers h).1.map (Node.under f b), (d.nodes vers h).2) := by
    simp only [Command.nodes, hk, Option.getD_some]; rfl
  have hnames : ((d.nodes vers h).1.map (Node.under f b)).map (·.name) = (d.nodes vers h).1.map (·.name) := by
    rw [List.map_map]; rfl
  simp only [hns, hnames] at hnd hon hw ⊢
  rw [hk, Option.getD_some] at hkt
  simp only [Command.only, hk, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.all_eq_true] at hon
  have hu : ∀ g e, d ≠ .gated g e := by rintro g e rfl; cases hk
  have hdr : ∀ n q, d ≠ .drop n q := by rintro g e rfl; cases hk
  have hfs : ∀ m r, seen T m its f r ↔ r = .ok (rows0.map store) := fun m r => seen_table hf
  have hx := Command.nodes_plain (vers := vers) (h := h) hu
  by_cases ho : Opened (rows0.map store)
  · have key := plain_carries hP hc.1 hdr hu hv hnd (by simpa using hon.1.2) hw fun t e h => ht t e (.inr ⟨f, by rw [h]⟩)
    have hE : ∀ {res}, Command.Ev (M (d.nodes vers h).2) (seen T (M (d.nodes vers h).2) its) (.gated f d) res ↔ _ := gated_open (hfs _) ho
    have hN : ∀ {res}, Nodes.Ev T M its ((d.nodes vers h).1.map (Node.under f b)) res ↔ _ := under_open ho hf hon.1.1 hx
    constructor
    · intro its' h1
      obtain ⟨rs, extra, h2, h3, h4⟩ := key.back _ (hN.1 h1)
      exact ⟨rs, extra, hE.2 h2, h3, hnames ▸ h4⟩
    · intro rs h1
      obtain ⟨extra, h2, h3⟩ := key.forth _ (hE.1 h1)
      exact ⟨extra, hN.2 h2, hnames ▸ h3⟩
    · simp only [hN, hE]; exact key.err
  · obtain ⟨k1, _, k3⟩ := Command.kept_ok hc.1 hk
    have hvl : vers.length = ts.length := hv.trans k1.symm
    obtain ⟨init, ls, h1, h2, h3, h4⟩ := Command.nodes_split (h := h) hc.1 hk hvl
    have hln : (ls.map fun l => (⟨l.1, false, l.2.1, none⟩ : Node)).map (·.name) = vers := by rw [← h2, List.map_map]; rfl
    rw [h1] at hx
    rw [h1, List.map_append, hln] at hnd hon
    rw [h1, List.map_append]
    simp only [List.nodup_append, List.mem_append, not_or] at hnd hon
    have hmem : ∀ l ∈ ls, l.1 ∈ vers ∧ l.2.2 ∈ ts := fun l hl => ⟨h2 ▸ List.mem_map_of_mem hl, h3 ▸ List.mem_map_of_mem (f := fun l : Last => l.2.2) hl⟩
    -- the version before of every version after
    have hb : b = ls.map fun l => (l.1, l.2.2.name) := by
      show vers.zip (ts.map (·.name)) = _
      rw [← h2, ← h3, List.map_map, List.zip_map']; rfl
    have hbl : ∀ l ∈ ls, b.lookup l.1 = some l.2.2.name := by
      rw [hb]
      have hnl : (ls.map (·.1)).Nodup := h2 ▸ hnd.2.1
      clear hb h1 h2 h3 h4 hln hx hmem
      induction ls with
      | nil => nofun
      | cons a ls ih =>
        intro l hl
        rw [List.map_cons, List.nodup_cons] at hnl
        rw [List.map_cons, List.lookup_cons]
        rcases List.mem_cons.1 hl with rfl | hl
        · simp
        · rw [beq_eq_false_iff_ne.2 fun e => hnl.1 (List.mem_map.2 ⟨l, hl, e⟩)]; exact ih hnl.2 l hl
    let ex : List (String × Item) := (init.map fun x => (x.name, .table [])).reverse
    have hex : ∀ {n}, n ∉ init.map (·.name) → ∀ e ∈ ex, e.1 ≠ n := by
      intro n hn e he
      obtain ⟨x, h4, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
      rintro rfl; exact hn (List.mem_map_of_mem h4)
    have hin : ∀ {res}, Nodes.Ev T M its (init.map (Node.under f b)) res ↔ res = .ok (ex ++ its) :=
      under_shut ho hf hon.1.1.1 fun x h => ⟨(hx x (List.mem_append_left _ h)).1, by
        rw [hb, List.lookup_eq_none_iff]
        intro p hp
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
        exact bne_iff_ne.2 fun e => hnd.2.2 _ (List.mem_map_of_mem h) _ (hmem l hl).1 e⟩
    have hf' : (ex ++ its).lookup f = some (.table rows0) := by rw [lookup_past (hex hon.1.1.1)]; exact hf
    have htn : ∀ t ∈ ts, t.name ∉ init.map (·.name) ∧ t.name ∉ vers := fun t h => by
      have := hon.2 t h
      simpa [not_or] using this
    let m := M (d.nodes vers h).2
    have hls : (ls.map fun l => (⟨l.1, false, l.2.1, none⟩ : Node)).map (Node.under f b) = ls.map fun l => ⟨l.1, false, l.2.1, some ⟨f, some l.2.2.name⟩⟩ := by
      rw [List.map_map]; exact List.map_congr_left fun l hl => by simp [Node.under, hbl l hl]
    have hlast := fun res => last_shut (T := T) (M := M) ho (m := m) (ls := ls) (its := ex ++ its) (res := res) hf' (h2 ▸ hon.1.1.2) fun l hl =>
      ⟨h4 l hl, k3 _ (hmem l hl).2, fun s => by rw [lookup_past (hex (htn _ (hmem l hl).2).1)]; exact hkt _ (hmem l hl).2 s, fun v hv e => (htn _ (hmem l hl).2).2 (e ▸ h2 ▸ hv)⟩
    have hun : ∀ res, Unmoved m (seen T m (ex ++ its)) (ls.map (·.2.2)) res ↔ Unmoved m (seen T m its) ts res := fun res => by
      rw [h3]; exact unmoved_same fun t h => ⟨k3 t h, fun r => seen_extra (hex (htn t h).1)⟩
    have hE : ∀ {res}, Command.Ev m (seen T m its) (.gated f d) res ↔ Unmoved m (seen T m its) ts res := gated_shut (hfs _) ho hk
    have hN : ∀ {res}, Nodes.Ev T M its (init.map (Node.under f b) ++ (ls.map fun l => (⟨l.1, false, l.2.1, none⟩ : Node)).map (Node.under f b)) res ↔
        (∃ rs, Unmoved m (seen T m its) ts (.ok rs) ∧ res = .ok (((vers.zip (rs.map Item.table)).reverse ++ ex) ++ its)) ∨ ∃ e, Unmoved m (seen T m its) ts (.error e) ∧ res = .error e := by
      intro res
      rw [nodes_append]
      simp only [hin, hls]
      constructor
      · rintro (⟨_, h7, h6⟩ | ⟨_, h7, _⟩) <;> cases h7
        rw [hlast] at h6
        simpa only [hun, h2, List.append_assoc] using h6
      · intro h6
        refine .inl ⟨_, rfl, (hlast res).2 ?_⟩
        simpa only [hun, h2, List.append_assoc] using h6
    have hlen : ∀ {rs}, Unmoved m (seen T m its) ts (.ok rs) → rs.length = vers.length := fun h => by
      obtain ⟨ks, a1, _, a2, _⟩ := unmoved_typed h (names := vers) hvl
      rw [← a2, ← a1]; simp
    have hex' : ∀ {rs}, rs.length = vers.length →
        Extra (init.map (·.name) ++ vers) vers rs ((vers.zip (rs.map Item.table)).reverse ++ ex) := by
      intro rs hl
      refine ⟨fun e he => ?_, fun p hp => ?_⟩
      · rcases List.mem_append.1 he with he | he
        · have := List.of_mem_zip (List.mem_reverse.1 he)
          obtain ⟨rows, _, e2⟩ := List.mem_map.1 this.2
          exact ⟨List.mem_append_right _ this.1, rows, e2.symm⟩
        · obtain ⟨x, h4, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
          exact ⟨List.mem_append_left _ (List.mem_map_of_mem h4), _, rfl⟩
      · have h7 : (p.1, Item.table p.2) ∈ vers.zip (rs.map Item.table) := by
          rw [List.zip_map_right]; exact List.mem_map.2 ⟨p, hp, rfl⟩
        have h8 : (vers.zip (rs.map Item.table)).reverse.lookup p.1 = some (.table p.2) := by
          have nd : ((vers.zip (rs.map Item.table)).reverse.map (·.1)).Nodup := by
            rw [List.map_reverse, List.map_fst_zip (by simp [hl])]
            exact List.pairwise_reverse.2 (hnd.2.1.imp Ne.symm)
          exact lookup_nodup nd (List.mem_reverse.2 h7)
        rw [List.lookup_append, h8]; rfl
    show Carries T M its _ vers (Command.Ev m (seen T m its) (.gated f d))
    have hnn : ((init.map (Node.under f b) ++ (ls.map fun l => (⟨l.1, false, l.2.1, none⟩ : Node)).map (Node.under f b)).map (·.name)) = init.map (·.name) ++ vers := by
      rw [List.map_append]
      congr 1
      · rw [List.map_map]; rfl
      · rw [← hln, List.map_map]; rfl
    constructor
    · intro its' h4
      rcases hN.1 h4 with ⟨rs, h5, h6⟩ | ⟨_, _, h6⟩ <;> cases h6
      exact ⟨rs, _, hE.2 h5, rfl, hnn ▸ hex' (hlen h5)⟩
    · intro rs h4
      have h5 := hE.1 h4
      exact ⟨_, hN.2 (.inl ⟨rs, h5, rfl⟩), hnn ▸ hex' (hlen h5)⟩
    · refine exists_congr fun e => ?_
      rw [hE]
      refine hN.trans ⟨?_, fun h => .inr ⟨e, h, rfl⟩⟩
      rintro (⟨_, _, h⟩ | ⟨_, h7, h⟩) <;> cases h
      exact h7

end Flowtract.GoogleSql.Tree

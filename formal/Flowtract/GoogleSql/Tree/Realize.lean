import Flowtract.GoogleSql.Tree.CleanRows
import Flowtract.GoogleSql.Core.Order

/-!
# Flowtract.GoogleSql.Tree.Realize — every documented table is a run of the core

`Rel.Doc` says which tables the written plan may give, without saying which choices of the engine
and which places of the calls give them. Here both are found (`doc_run`): so nothing the
documented evaluation permits is missing in the core.
-/

namespace Flowtract.GoogleSql.Tree

open Core

/-! ## Order of rows -/

theorem insertBy_first {α : Type} {le : α → α → Bool} {x : α} : ∀ {l : List α}, (∀ y ∈ l, le x y = true) → insertBy le x l = x :: l
  | [], _ => rfl
  | y :: l, h => by unfold insertBy; rw [h y List.mem_cons_self]; rfl

/-- A list that is in order already is not changed. -/
theorem sortBy_id {α : Type} {le : α → α → Bool} : ∀ {l : List α}, l.Pairwise (fun a b => le a b = true) → sortBy le l = l
  | [], _ => rfl
  | x :: l, h => by
    have h := List.pairwise_cons.1 h
    unfold sortBy; rw [sortBy_id h.2, insertBy_first h.1]

/-- Every order the keys permit is the result of some shuffle. -/
theorem exists_sorted {α : Type} {order : α → Row} {dirs : List Dir} {l p : List α} (h : l.Perm p)
    (hp : p.Pairwise fun a b => keysLe dirs (order a) (order b) = true) : ∃ sh, Den.sorted order dirs sh l = p := by
  obtain ⟨sh, e⟩ := Closure.exists_shuffle h
  exact ⟨sh, by unfold Den.sorted; rw [e, sortBy_id hp]⟩

theorem eraseDups_perm {α : Type} [BEq α] [LawfulBEq α] {l l' : List α} (h : l.Perm l') : l.eraseDups.Perm l'.eraseDups :=
  (List.perm_ext_iff_of_nodup (nodup_eraseDups _ _ (Nat.le_refl _)) (nodup_eraseDups _ _ (Nat.le_refl _))).2 fun a => by
    rw [List.mem_eraseDups, List.mem_eraseDups]; exact h.mem_iff

/-- The new rows of an iteration, for the same rows in another order. -/
theorem _root_.Flowtract.GoogleSql.Core.Den.fresh_perm {d : Bool} {seen seen' new new' : List Row} (h : seen.Perm seen') (h' : new.Perm new') :
    (Den.fresh d seen new).Perm (Den.fresh d seen' new') := by
  unfold Den.fresh
  split
  · have e : (fun r => decide (r ∉ seen)) = fun r => decide (r ∉ seen') := funext fun r => by simp only [h.mem_iff]
    rw [e]; exact (eraseDups_perm h').filter _
  · exact h'

theorem leftRows_perm {outer : Bool} {n : Nat} {a : Row} {l l' : List Row} (h : l.Perm l') :
    (Den.leftRows outer n a l).Perm (Den.leftRows outer n a l') := by
  unfold Den.leftRows
  rw [h.isEmpty_eq]
  split
  · exact .refl _
  · exact h.map _

theorem joinRows_perm {k : JoinKind} {wl wr : Nat} {on : CellFn} {l l' r r' : Table} (hl : l.Perm l') (hr : r.Perm r') :
    (joinRows k wl wr on l r).Perm (joinRows k wl wr on l' r') := by
  unfold joinRows
  refine .append ((hl.flatMap_right _).trans (Den.flatMap_perm fun a _ => leftRows_perm (hr.filter _))) ?_
  split
  · refine List.Perm.map _ ?_
    have : (fun b => l.all fun a => !(on (Row.full (a ++ b))).val.isTrue) = fun b => l'.all fun a => !(on (Row.full (a ++ b))).val.isTrue := by
      funext b; exact hl.all_eq
    rw [this]; exact hr.filter _
  · exact .refl _

/-- The groups of the same rows in another order: the same keys, each with the same rows. -/
theorem groups_bag {α β : Type} [DecidableEq β] {key : α → β} {l l' : List α} (h : l.Perm l') :
    ∃ g', (Den.groups key l').Perm g' ∧ Each (fun a b => a.1 = b.1 ∧ a.2.Perm b.2) (Den.groups key l) g' := by
  refine ⟨(Den.keysOf key l).map fun k => (k, Den.groupOf key l' k), ?_, ?_⟩
  · unfold Den.groups; exact (eraseDups_perm (h.symm.map key)).map _
  · unfold Den.groups; exact Each.of_map _ _ fun k _ => ⟨rfl, h.filter _⟩

theorem keptGroups_bag {keys : List CellFn} {l l' : List Row} (h : l.Perm l') :
    ∃ g', (Den.keptGroups keys l').Perm g' ∧ Each (fun a b => a.1 = b.1 ∧ a.2.Perm b.2) (Den.keptGroups keys l) g' := by
  unfold Den.keptGroups
  split
  · exact ⟨_, .refl _, ⟨rfl, h⟩, trivial⟩
  · exact groups_bag h

theorem subVal_bag {k : SubKind} {d d' : Den} (hk : d.ok = true) (hk' : d'.ok = true) (h : d.rows.Perm d'.rows) :
    (Den.subVal k d).val = (Den.subVal k d').val := by
  unfold Den.subVal
  simp only [hk, hk', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases k with
  | «exists» => simp only [h.isEmpty_eq]
  | scalar =>
    match e : d.rows, e' : d'.rows, h.length_eq with
    | [], [], _ => rfl
    | [a], [b], _ => rw [e, e'] at h; simp only [List.singleton_perm, List.cons.injEq, and_true] at h; rw [h]
    | _ :: _ :: _, _ :: _ :: _, _ => rfl

/-! ## A plan that meets no error asks the world only below its place -/

theorem aggSpec_agree {w w' : World} {s : Site} (h : w.Agree s w') (aggs : List AggCall) (ch : Choice) (out : Cells) :
    aggSpec w' aggs ch s out = aggSpec w aggs ch s out := by
  unfold aggSpec
  simp only [h.1]
  refine List.map_congr_left fun a _ => ?_
  simp only [Prod.mk.injEq, true_and]
  funext i rows
  exact AggFn.run_agree ((h.at _).at _) _ _ _

theorem winRun_agree {w w' : World} {s : Site} (h : w.Agree s w') (f : WinFn) (ch : Choice) :
    winRun w' f ch s = winRun w f ch s := by
  funext j rows i; exact WinFn.run_agree ((h.at _).at _) _ _ _ _

theorem extRun_agree {w w' : World} {s : Site} (h : w.Agree s w') (f : Callee) (consts : Row) :
    extRun w' f consts s = extRun w f consts s := by
  funext i rows; unfold extRun; rw [((h.at 1).at i).here]

theorem clean_local {db : Database} : ∀ (q : Rel) {w w' : World} (ch : Choice) {s : Site} (_ : w.Agree s w') (o : Row),
    q.Clean w' db ch s o ↔ q.Clean w db ch s o
  | .scan _, _, _, _, _, _, _ | .values _ _, _, _, _, _, _, _ => .rfl
  | .filter p q, _, _, ch, _, h, o => by simp only [Rel.Clean, h.1, q.den_agree db (ch.kid 0) (h.under p.drops), clean_local q (ch.kid 0) (h.under p.drops)]
  | .project es q, _, _, ch, _, h, o => by
    simp only [Rel.Clean, h.1, q.den_agree db (ch.kid 0) (h.at 0), clean_local q (ch.kid 0) (h.at 0)]
  | .join k wl wr on l r, w, w', ch, s, h, o => by
    have hl : w.Agree (s.left k) w' := (h.at 0).under _
    have hr : w.Agree (s.right k) w' := (h.at 1).under _
    simp only [Rel.Clean, h.1, l.den_agree db (ch.kid 0) hl, r.den_agree db (ch.kid 1) hr,
      clean_local l (ch.kid 0) hl, clean_local r (ch.kid 1) hr]
  | .agg keys aggs q, _, _, ch, _, h, o => by
    simp only [Rel.Clean, h.1, aggSpec_agree h, q.den_agree db (ch.kid 0) (h.at 0), clean_local q (ch.kid 0) (h.at 0)]
  | .window part order f args q, _, _, ch, _, h, o => by
    simp only [Rel.Clean, h.1, winRun_agree h, q.den_agree db (ch.kid 0) (h.at 0), clean_local q (ch.kid 0) (h.at 0)]
  | .unnest e outer q, _, _, ch, _, h, o => by
    simp only [Rel.Clean, h.1, q.den_agree db (ch.kid 0) ((h.at 0).under (!outer)), clean_local q (ch.kid 0) ((h.at 0).under (!outer))]
  | .union l r, _, _, ch, _, h, o => by
    simp only [Rel.Clean, clean_local l (ch.kid 0) (h.at 0), clean_local r (ch.kid 1) (h.at 1)]
  | .distinct q, _, _, ch, _, h, o => by simp only [Rel.Clean, clean_local q (ch.kid 0) (h.at 0)]
  | .limit order n q, _, _, ch, _, h, o => by
    simp only [Rel.Clean, h.1, q.den_agree db (ch.kid 0) (h.at 0), clean_local q (ch.kid 0) (h.at 0)]
  | .apply k n sub q, _, _, ch, _, h, o => by
    simp only [Rel.Clean, q.den_agree db (ch.kid 0) (h.at 0), clean_local q (ch.kid 0) (h.at 0),
      sub.den_agree db _ ((h.at 1).at _), clean_local sub _ ((h.at 1).at _)]
  | .call f consts args q, _, _, ch, _, h, o => by
    simp only [Rel.Clean, h.1, extRun_agree h, q.den_agree db (ch.kid 0) (h.at 0), clean_local q (ch.kid 0) (h.at 0)]
  | .rowwise f consts is n q, _, _, ch, _, h, o => by
    simp only [Rel.Clean, extRun_agree h, q.den_agree db (ch.kid 0) (h.at 0), clean_local q (ch.kid 0) (h.at 0)]
  | .table f consts q, _, _, ch, _, h, o => by
    simp only [Rel.Clean, tableRun, extRun_agree h, q.den_agree db (ch.kid 0) (h.at 0), clean_local q (ch.kid 0) (h.at 0)]
  | .recur d b st, w, w', ch, s, h, o => by
    have hb := b.den_agree db (ch.kid 0) (h.at 0) o.full
    have hs := fun k t => st.den_agree (db.set workName t) (ch.kid (k + 1)) ((h.at 1).at k) o.full
    have ht : ∀ i seen new, Rel.Turns w' db d b st ch s o.full i seen new ↔ Rel.Turns w db d b st ch s o.full i seen new := fun i seen new =>
      ⟨fun a => a.agree hb.symm fun k _ t => (hs k t).symm, fun a => a.agree hb fun k _ t => hs k t⟩
    have hc := fun i t => clean_local (db := db.set workName t) st (ch.kid (i + 1)) ((h.at 1).at i) o
    simp only [Rel.Clean, clean_local b (ch.kid 0) (h.at 0), ht, hc]

/-! ## The run -/

/-- The world `f i` for the parts below `s.at i`. -/
theorem glue_den {w : World} {db : Database} {s : Site} {f : Nat → World} (hf : ∀ i, w.Varies (f i)) (q : Rel) (i : Nat)
    (ch : Choice) (o : Cells) : q.den (w.glue s f) db ch (s.at i) o = q.den (f i) db ch (s.at i) o :=
  q.den_agree db ch (World.glue_agree i (hf i).env) o

theorem glue_den_under {w : World} {db : Database} {s : Site} {f : Nat → World} (hf : ∀ i, w.Varies (f i)) (q : Rel) (i : Nat) (b : Bool)
    (ch : Choice) (o : Cells) : q.den (w.glue s f) db ch ((s.at i).under b) o = q.den (f i) db ch ((s.at i).under b) o :=
  q.den_agree db ch ((World.glue_agree i (hf i).env).under b) o

theorem glue_ext {w : World} {s : Site} {f : Nat → World} (i j : Nat) :
    (w.glue s f).ext ((s.at i).at j) = (f i).ext ((s.at i).at j) := by
  simp only [World.glue, Site.step_of_below (t := (s.at i).at j) (.of_at (.refl _))]

theorem Each.mono {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) : ∀ {l : List α} {l' : List β}, Each R l l' → Each S l l'
  | [], [], _ => trivial
  | _ :: _, _ :: _, e => ⟨h _ _ e.1, Each.mono h e.2⟩

theorem Each.comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} : ∀ {l : List α} {m : List β} {n : List γ},
    Each R l m → Each S m n → Each (fun a c => ∃ b, R a b ∧ S b c) l n
  | [], [], [], _, _ => trivial
  | _ :: _, b :: _, _ :: _, h, h' => ⟨⟨b, h.1, h'.1⟩, Each.comp h.2 h'.2⟩

/-- A list computed from the numbered elements is the list of their partners. -/
theorem each_zipIdx {α β : Type} {R : α → β → Prop} {f : α × Nat → β} : ∀ {l : List α} {l' : List β} (n : Nat), Each R l l' →
    (∀ i a b, l[i]? = some a → l'[i]? = some b → f (a, n + i) = b) → (l.zipIdx n).map f = l'
  | [], [], _, _, _ => rfl
  | a :: l, b :: l', n, h, hf => by
    rw [List.zipIdx_cons, List.map_cons, show f (a, n) = b from hf 0 a b rfl rfl]
    refine congrArg _ (each_zipIdx (n + 1) h.2 fun i x y hx hy => ?_)
    rw [show n + 1 + i = n + (i + 1) by omega]
    exact hf (i + 1) x y (by simpa using hx) (by simpa using hy)

/-- For every number a witness that fits the elements there. -/
theorem each_choose {α β γ : Type} [Nonempty γ] {R : α → β → Prop} {P : Nat → α → β → γ → Prop} {l : List α} {l' : List β}
    (h : Each R l l') (hP : ∀ i a b, l[i]? = some a → R a b → ∃ c, P i a b c) :
    ∃ g : Nat → γ, ∀ i a b, l[i]? = some a → l'[i]? = some b → P i a b (g i) := by
  have : ∀ i, ∃ c, ∀ a b, l[i]? = some a → l'[i]? = some b → P i a b c := by
    intro i
    cases ha : l[i]? with
    | none => exact ⟨Classical.ofNonempty, nofun⟩
    | some a =>
      obtain ⟨b, hb, hr⟩ := Each.get h ha
      obtain ⟨c, hc⟩ := hP i a b ha hr
      exact ⟨c, fun a' b' h1 h2 => by rw [hb] at h2; cases h1; cases h2; exact hc⟩
  exact ⟨fun i => (this i).choose, fun i => (this i).choose_spec⟩

theorem AggFn.run_ext {w w' : World} {s s' : Site} (h : w'.ext s' = w.ext s) (ord : Shuffle Row) (rows : List Row) :
    ∀ f : AggFn, f.run w' s' ord rows = f.run w s ord rows
  | .ext f consts => by simp only [AggFn.run, h]
  | .of m a => by simp only [AggFn.run, AggFn.run_ext h _ _ a]
  | .countStar | .count | .countDistinct | .sum | .min | .max | .anyValue | .arrayAgg | .arrayAggBy _ _ | .stringAgg _ _ _ | .lib _ => rfl

theorem WinFn.run_ext {w w' : World} {s s' : Site} (h : w'.ext s' = w.ext s) (ord : Shuffle Row) (rows : List Row) (i : Nat) :
    ∀ f : WinFn, f.run w' s' ord rows i = f.run w s ord rows i
  | .ext f consts => by simp only [WinFn.run, h]
  | .whole a | .frame a .. => by simp only [WinFn.run, AggFn.run_ext h]
  | .rowNumber | .lag | .lead | .sumRows | .pos .. => rfl

/-- A partition with its values, row by row. -/
theorem zip_values {α β : Type} (f : Row → α → β) (g : Nat → α) : ∀ (p : List Row) (n : Nat),
    (p.zipIdx n).map (fun y => f y.1 (g y.2)) = List.zipWith f p ((List.range' n p.length).map g)
  | [], _ => rfl
  | r :: p, n => by
    rw [List.zipIdx_cons, List.map_cons, zip_values f g p (n + 1), List.length_cons, List.range'_succ, List.map_cons, List.zipWith_cons_cons]

instance : Nonempty Site := ⟨(.top "")⟩
instance : Nonempty Choice := ⟨.plain⟩

variable {w : World} {db : Database} {node : String}

/-- 意味: 書かれたとおりの問い合わせが、どの選択でも、`w` と同じ答えをするどの世界でも、エラーに出会わないこと。 -/
def Always (w : World) (db : Database) (q : Rel) (s : Site) (o : Row) : Prop :=
  ∀ w', w.Varies w' → ∀ ch, q.Clean w' db ch s o

/-! ### The world of a recursion -/

/-- The world `w1` for the base of a recursion at `s`, `g k` for its iteration `k`. -/
def recWorld (w w1 : World) (s : Site) (g : Nat → World) : World := w.glue s fun j => if j = 0 then w1 else w.glue (s.at 1) g

/-- The choices `c0` for the base, `c k` for the iteration `k`. -/
def recChoice (c0 : Choice) (c : Nat → Choice) : Choice := .node {} fun j => match j with | 0 => c0 | j + 1 => c j

theorem recWorld_parts {w w1 : World} {s : Site} {g : Nat → World} (h1 : w.Varies w1) (hg : ∀ k, w.Varies (g k)) :
    ∀ j, w.Varies (if j = 0 then w1 else w.glue (s.at 1) g) := fun j => by
  split
  · exact h1
  · exact World.glue_varies hg

theorem recWorld_varies {w w1 : World} {s : Site} {g : Nat → World} (h1 : w.Varies w1) (hg : ∀ k, w.Varies (g k)) : w.Varies (recWorld w w1 s g) :=
  World.glue_varies (recWorld_parts h1 hg)

theorem recWorld_base {w w1 : World} {db : Database} {s : Site} {g : Nat → World} (h1 : w.Varies w1) (hg : ∀ k, w.Varies (g k)) (q : Rel) (ch : Choice) (o : Cells) :
    q.den (recWorld w w1 s g) db ch (s.at 0) o = q.den w1 db ch (s.at 0) o := glue_den (recWorld_parts h1 hg) q 0 ch o

theorem recWorld_agree {w w1 : World} {s : Site} {g : Nat → World} (hg : ∀ k, w.Varies (g k)) (k : Nat) :
    (g k).Agree ((s.at 1).at k) (recWorld w w1 s g) := by
  have a1 : (w.glue (s.at 1) g).Agree (s.at 1) (recWorld w w1 s g) :=
    World.glue_agree (w := w) (s := s) (f := fun j => if j = 0 then w1 else w.glue (s.at 1) g) 1 (World.glue_varies hg).env
  have a2 : (g k).Agree ((s.at 1).at k) (w.glue (s.at 1) g) := World.glue_agree k (hg k).env
  exact ⟨(a1.at k).1.trans a2.1, fun t ht => ((a1.at k).2 t ht).trans (a2.2 t ht)⟩

/-- The iterations, each in a world and with choices of its own. -/
abbrev roundIn (st : Rel) (db : Database) (s : Site) (o : Row) (g : Nat → World) (c : Nat → Choice) : Nat → List Row → Den :=
  fun k t => st.den (g k) (db.set workName t) (c k) ((s.at 1).at k) o.full

/-- 意味: どの回をどの世界でどう選んで計算しても、到達するどの繰り返しも、上限より手前にあって、エラーに出会わないこと。 -/
def Reached (w : World) (db : Database) (d : Bool) (b st : Rel) (s : Site) (o : Row) (w1 : World) (c0 : Choice) : Prop :=
  ∀ g c i seen new, (∀ k, w.Varies (g k)) → Den.Turns d (b.den w1 db c0 (s.at 0) o.full) (roundIn st db s o g c) i seen new → new ≠ [] →
    i + 2 < iterationLimit ∧ st.Clean (g i) (db.set workName new) (c i) ((s.at 1).at i) o

/-- A state with a world of its own for each iteration is a state in one world. -/
theorem turns_glued {w w1 : World} {db : Database} {d : Bool} {b st : Rel} {s : Site} {o : Row} {c0 : Choice} {g : Nat → World} {c : Nat → Choice}
    (h1 : w.Varies w1) (hg : ∀ k, w.Varies (g k)) {i : Nat} {seen new : List Row}
    (h : Den.Turns d (b.den w1 db c0 (s.at 0) o.full) (roundIn st db s o g c) i seen new) :
    Rel.Turns (recWorld w w1 s g) db d b st (recChoice c0 c) s o.full i seen new :=
  Den.Turns.agree h (recWorld_base h1 hg b c0 o.full) fun k _ t => st.den_agree (db.set workName t) (c k) (recWorld_agree hg k) o.full

theorem reached_of_always {w w1 : World} {db : Database} {d : Bool} {b st : Rel} {s : Site} {o : Row} {c0 : Choice}
    (H : Always w db (.recur d b st) s o) (h1 : w.Varies w1) : Reached w db d b st s o w1 c0 := fun _ c i seen new hg ht hn =>
  have h := (H _ (recWorld_varies h1 hg) (recChoice c0 c)).2 i seen new (turns_glued h1 hg ht) hn
  ⟨h.1, (clean_local st (c i) (recWorld_agree hg i) o).1 h.2⟩

/-- `f` with another value at `i`. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (a : α) (k : Nat) : α := if k = i then a else f k

theorem upd_varies {w w2 : World} {g : Nat → World} (hg : ∀ k, w.Varies (g k)) (h : w.Varies w2) (i : Nat) : ∀ k, w.Varies (upd g i w2 k) :=
  fun k => by
    unfold upd; split
    · exact h
    · exact hg k

/-- Another world and other choices for iteration `i` do not change the state it starts with. -/
theorem turns_upd {db : Database} {d : Bool} {st : Rel} {s : Site} {o : Row} {B : Den} {g : Nat → World} {c : Nat → Choice} {i : Nat}
    {seen new : List Row} (h : Den.Turns d B (roundIn st db s o g c) i seen new) (w2 : World) (c2 : Choice) :
    Den.Turns d B (roundIn st db s o (upd g i w2) (upd c i c2)) i seen new :=
  h.agree rfl fun k hk t => by simp only [roundIn, upd, ite_eq_right (Nat.ne_of_lt hk)]

theorem always_step {w w1 : World} {db : Database} {d : Bool} {b st : Rel} {s : Site} {o : Row} {c0 : Choice} (HR : Reached w db d b st s o w1 c0)
    {g : Nat → World} {c : Nat → Choice} (hg : ∀ k, w.Varies (g k)) {i : Nat} {seen new : List Row}
    (h : Den.Turns d (b.den w1 db c0 (s.at 0) o.full) (roundIn st db s o g c) i seen new) (hn : new ≠ []) :
    Always w (db.set workName new) st ((s.at 1).at i) o := fun w2 hv c2 => by
  have := (HR _ _ i seen new (upd_varies hg hv i) (turns_upd h w2 c2) hn).2
  simpa only [upd, ↓reduceIte] using this

/-- **Every state the documented iterations may reach is reached by a run**, up to the order of the rows. `IH`: the same for one
iteration (`doc_run` for the recursive part). -/
theorem loopAt_run {w w1 : World} {db : Database} {node : String} {d : Bool} {b st : Rel} {s : Site} {o : Row} {c0 : Choice}
    (HR : Reached w db d b st s o w1 c0)
    (IH : ∀ (i : Nat) (new : Table) (u : Table), Always w (db.set workName new) st ((s.at 1).at i) o →
      st.Doc w (db.set workName new : Database) node o u →
      ∃ w2 c2, w.Varies w2 ∧ (st.den w2 (db.set workName new) c2 ((s.at 1).at i) o.full).rows.Perm u)
    {j i : Nat} {x y seen new : List Row} (h : Den.LoopAt d (fun a u => st.Doc w ((db : Source).bind a) node o u) j x y i seen new) :
    ∀ {g : Nat → World} {c : Nat → Choice} {seen' new' : List Row}, (∀ k, w.Varies (g k)) → seen'.Perm seen → new'.Perm new →
      Den.Turns d (b.den w1 db c0 (s.at 0) o.full) (roundIn st db s o g c) i seen' new' →
      ∃ g' c' x' y', (∀ k, w.Varies (g' k)) ∧ x'.Perm x ∧ y'.Perm y ∧
        Den.Turns d (b.den w1 db c0 (s.at 0) o.full) (roundIn st db s o g' c') j x' y' := by
  induction h with
  | here => exact fun hg h1 h2 ht => ⟨_, _, _, _, hg, h1, h2, ht⟩
  | @next i seen new u hn hs _ ih =>
    intro g c seen' new' hg h1 h2 ht
    have hn' : new' ≠ [] := fun e => hn (by subst e; exact h2.symm.eq_nil)
    have hA := always_step HR hg ht hn'
    obtain ⟨w2, c2, hv, hp⟩ := IH i new' u hA ((Rel.doc_alike st (fun n _ => Source.set_gives h2 n) o u).2 hs)
    have ht' := turns_upd ht w2 c2
    have ho : (roundIn st db s o (upd g i w2) (upd c i c2) i new').ok = true := by
      simpa only [roundIn, upd, ↓reduceIte] using st.clean_ok (hA w2 hv c2)
    have hp' : (roundIn st db s o (upd g i w2) (upd c i c2) i new').rows.Perm u := by simpa only [roundIn, upd, ↓reduceIte] using hp
    exact ih (upd_varies hg hv i) (h1.append (Den.fresh_perm h1 hp')) (Den.fresh_perm h1 hp') ⟨ht'.1, ht'.2.snoc hn' ho⟩

/-- **Every table the documented evaluation permits is the result of a run of the core**, in a
world that keeps the same contracts, if the query meets no error as it is written.

意味: 書かれたとおりの評価が許すテーブルは、どれも、同じ契約に従うある世界での、中核の実行の結果である。中核の意味は、
文書が許す結果を落としていない。 -/
theorem doc_run {db : Database} : ∀ (q : Rel) {s : Site} {o : Row} {t : Table}, s.node = node →
    Always w db q s o → q.Doc w db node o t → ∃ w' ch, w.Varies w' ∧ (q.den w' db ch s o.full).rows.Perm t
  | .scan n, s, o, t, _, _, h => by
    obtain ⟨u, hu, hp⟩ := h
    obtain ⟨t', h1, e⟩ := Rel.scan_den (w := w) (ch := .plain) (s := s) (out := o.full) hu
    exact ⟨w, .plain, .refl w, by rw [e]; exact h1.trans hp⟩
  | .values _ rows, _, _, _, _, _, h => ⟨w, .plain, .refl w, by unfold Rel.den; exact h⟩
  | .filter p q, s, o, t, hs, H, ⟨u, hu, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.under p.drops) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    refine ⟨w1, .node {} fun _ => c, hv, ?_⟩
    rw [clean_filter (H w1 hv _), hv.env]; exact (hr.filter _).trans hp
  | .project es q, s, o, t, hs, H, ⟨u, hu, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    refine ⟨w1, .node {} fun _ => c, hv, ?_⟩
    rw [clean_project (H w1 hv _), hv.env]; exact (hr.map _).trans hp
  | .unnest e outer q, s, o, t, hs, H, ⟨u, hu, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := (s.at 0).under (!outer)) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    refine ⟨w1, .node {} fun _ => c, hv, ?_⟩
    rw [clean_unnest (H w1 hv _), hv.env]; exact (hr.flatMap_right _).trans hp
  | .distinct q, s, o, t, hs, H, ⟨u, hu, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs (fun w' hv ch => H w' hv (.node {} fun _ => ch)) hu
    exact ⟨w1, .node {} fun _ => c, hv, (eraseDups_perm hr).trans hp⟩
  | .limit order n q, s, o, t, hs, H, ⟨u, hu, p, h1, h2, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    obtain ⟨sh, e⟩ := exists_sorted (hr.trans h1.symm) h2
    refine ⟨w1, .node { order := fun _ => sh } fun _ => c, hv, ?_⟩
    rw [clean_limit (H w1 hv _), hv.env]
    exact (List.Perm.of_eq (congrArg n.cut e)).trans hp
  | .join k wl wr on l r, s, o, t, hs, H, ⟨a, b, ha, hb, hp⟩ => by
    obtain ⟨w1, c1, hv1, h1⟩ := doc_run l (s := s.left k) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) ha
    obtain ⟨w2, c2, hv2, h2⟩ := doc_run r (s := s.right k) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).2.1) hb
    have hf : ∀ i, w.Varies (if i = 0 then w1 else w2) := fun i => by split <;> assumption
    refine ⟨w.glue s fun i => if i = 0 then w1 else w2, .node {} fun i => if i = 0 then c1 else c2, World.glue_varies hf, ?_⟩
    rw [clean_join (H _ (World.glue_varies hf) _), Site.left, Site.right, glue_den_under hf l 0, glue_den_under hf r 1]
    exact (joinRows_perm h1 h2).trans hp
  | .union l r, s, o, t, hs, H, ⟨a, b, ha, hb, hp⟩ => by
    obtain ⟨w1, c1, hv1, h1⟩ := doc_run l (s := s.at 0) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) ha
    obtain ⟨w2, c2, hv2, h2⟩ := doc_run r (s := s.at 1) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).2) hb
    have hf : ∀ i, w.Varies (if i = 0 then w1 else w2) := fun i => by split <;> assumption
    refine ⟨w.glue s fun i => if i = 0 then w1 else w2, .node {} fun i => if i = 0 then c1 else c2, World.glue_varies hf, ?_⟩
    simp only [Rel.den, Den.union]
    rw [glue_den hf l 0, glue_den hf r 1]
    exact (h1.append h2).trans hp
  | .agg keys aggs q, s, o, t, hs, H, ⟨u, hu, out, ho, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    obtain ⟨g', hg1, hg2⟩ := keptGroups_bag (keys := exprsOf w.env o.full keys) hr
    obtain ⟨out', h1, h2⟩ := Each.perm hg1 ho
    -- for every group and aggregate a place and an order
    obtain ⟨σ, hσ⟩ := each_choose (γ := Nat → Site × Shuffle Row) (P := fun _ g r σ =>
        (∀ a, (σ a).1.node = node) ∧ r = g.1 ++ aggs.zipIdx.map fun a =>
          (a.1.fn.run w (σ a.2).1 (σ a.2).2 (g.2.map (rowOf (exprsOf w.env o.full a.1.args)))).val) (Each.comp hg2 h2) (by
      rintro i g r _ ⟨x, ⟨hk, hx⟩, vs, rfl, hvs⟩
      have : Nonempty {x : Site × Shuffle Row // x.1.node = node} := ⟨⟨((.top node), default), rfl⟩⟩
      obtain ⟨τ, hτ⟩ := each_choose (γ := {x : Site × Shuffle Row // x.1.node = node}) (P := fun _ (a : AggCall) v τ =>
          (a.fn.run w τ.1.1 τ.1.2 (g.2.map (rowOf (exprsOf w.env o.full a.args)))).val = v) hvs (by
        rintro j a v _ ⟨s', sh, h3, h4⟩
        obtain ⟨sh', h5⟩ := AggFn.run_bag (w := w) (s := s') (hx.symm.map (rowOf (exprsOf w.env o.full a.args))) a.fn sh
        exact ⟨⟨(s', sh'), h3⟩, by rw [h5]; exact h4⟩)
      refine ⟨fun a => (τ a).1, fun a => (τ a).2, ?_⟩
      rw [hk]
      refine congrArg _ (each_zipIdx 0 hvs fun j a v ha hv => ?_).symm
      rw [Nat.zero_add]; exact hτ j a v ha hv)
    let n := aggs.length
    let σ' : Nat → Nat → Site := fun a i => if (σ i a).1.node = s.node then (σ i a).1 else s
    have hf : ∀ j, w.Varies (match j with | 0 => w1 | a + 1 => w.move (s.at (1 + a)) (σ' a)) := fun j => by
      cases j with
      | zero => exact hv
      | succ => exact World.move_varies
    refine ⟨w.glue s fun j => match j with | 0 => w1 | a + 1 => w.move (s.at (1 + a)) (σ' a),
      .node { order := fun m => (σ (m / n) (m % n)).2 } fun _ => c, World.glue_varies hf, ?_⟩
    rw [clean_agg (H _ (World.glue_varies hf) _), glue_den hf q 0]
    refine (List.Perm.of_eq (each_zipIdx (l' := out') 0 (Each.comp hg2 h2) fun i g r hi hi' => ?_)).trans (h1.symm.trans hp)
    obtain ⟨h3, e⟩ := hσ i g r hi hi'
    rw [e, Nat.zero_add]
    refine congrArg _ ?_
    unfold Den.AggSpec.kept aggSpec
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have hlt : a.2 < n := by simpa using List.snd_lt_add_of_mem_zipIdx ha
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have hd : (i * n + a.2) / n = i := by rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hm : (i * n + a.2) % n = a.2 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hσ' : σ' a.2 i = (σ i a.2).1 := ite_eq_left ((h3 a.2).trans hs.symm)
    have hx : (w.glue s fun j => match j with | 0 => w1 | a + 1 => w.move (s.at (1 + a)) (σ' a)).ext ((s.at (1 + a.2)).at i) =
        w.ext (σ i a.2).1 := by
      rw [glue_ext, Nat.add_comm 1 a.2]
      show (w.move (s.at (1 + a.2)) (σ' a.2)).ext ((s.at (a.2 + 1)).at i) = _
      rw [Nat.add_comm 1 a.2, World.move_ext (by rw [hσ']; exact (h3 a.2).trans hs.symm), hσ']
    simp only [Function.comp_apply, Choice.here]
    rw [AggFn.run_ext hx, show aggs.length = n from rfl, hd, hm]
    rfl
  | .window part order f args q, s, o, t, hs, H, ⟨u, hu, out, ho, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    obtain ⟨g', hg1, hg2⟩ := groups_bag (key := rowOf (exprsOf w.env o.full part)) hr
    obtain ⟨out', h1, h2⟩ := Each.perm hg1 ho
    -- for every partition a place, an order of its rows and an order for its aggregate
    obtain ⟨σ, hσ⟩ := each_choose (γ := Site × Shuffle Row × Shuffle Row) (P := fun _ g rs σ => σ.1.node = node ∧
        rs = (Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) σ.2.1 g.2).zipIdx.map fun y =>
          y.1 ++ [(f.run w σ.1 σ.2.2 ((Den.sorted (rowOf (exprsOf w.env o.full (order.map (·.1)))) (order.map (·.2)) σ.2.1 g.2).map
            (rowOf (exprsOf w.env o.full args))) y.2).val]) (Each.comp hg2 h2) (by
      rintro i g r _ ⟨x, ⟨_, hx⟩, p, vs, h3, h4, ⟨s', sh, h5, rfl⟩, rfl⟩
      obtain ⟨sh1, e⟩ := exists_sorted (hx.trans h3.symm) h4
      refine ⟨(s', sh1, sh), h5, ?_⟩
      simp only [e]
      rw [zip_values (fun r v => r ++ [v]) (fun i => (f.run w s' sh (p.map (rowOf (exprsOf w.env o.full args))) i).val) p 0,
        List.length_map, List.range_eq_range'])
    have hf : ∀ j, w.Varies (if j = 0 then w1 else w.move (s.at 1) fun i => (σ i).1) := fun j => by
      split
      · exact hv
      · exact World.move_varies
    refine ⟨w.glue s fun j => if j = 0 then w1 else w.move (s.at 1) fun i => (σ i).1,
      .node { order := fun m => if m % 2 = 0 then (σ (m / 2)).2.1 else (σ (m / 2)).2.2 } fun _ => c, World.glue_varies hf, ?_⟩
    rw [clean_window (H _ (World.glue_varies hf) _), glue_den hf q 0]
    unfold Den.windowOf
    rw [List.flatMap_def, List.map_flatten, List.map_map]
    refine (List.Perm.of_eq (congrArg List.flatten (each_zipIdx (l' := out') 0 (Each.comp hg2 h2) fun i g r hi hi' => ?_))).trans
      (h1.symm.flatten.trans hp)
    obtain ⟨h3, e⟩ := hσ i g r hi hi'
    have hx : (w.glue s fun j => if j = 0 then w1 else w.move (s.at 1) fun i => (σ i).1).ext ((s.at 1).at i) = w.ext (σ i).1 := by
      rw [glue_ext]; exact World.move_ext (σ := fun i => (σ i).1) (h3.trans hs.symm)
    have o1 : 2 * i % 2 = 0 := by omega
    have o2 : 2 * i / 2 = i := by omega
    have o3 : ¬ (2 * i + 1) % 2 = 0 := by omega
    have o4 : (2 * i + 1) / 2 = i := by omega
    rw [e]
    simp only [Function.comp_apply, Nat.zero_add, Choice.here, List.map_map, winRun, id, o1, o2, o3, o4, ↓reduceIte, WinFn.run_ext hx]
    rfl
  | .apply k n sub q, s, o, t, hs, H, ⟨u, hu, out, ho, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    obtain ⟨out', h1, h2⟩ := Each.perm hr.symm ho
    have : Nonempty World := ⟨w⟩
    obtain ⟨g, hg⟩ := each_choose (γ := World × Choice) (P := fun i r r' x => w.Varies x.1 ∧
        r' = r ++ [(Den.subVal k (sub.den x.1 db x.2 ((s.at 1).at (i + 1)) (Row.full r))).val]) h2 (by
      rintro i r r' hi ⟨z, hz, rfl⟩
      have Hs : Always w db sub ((s.at 1).at (i + 1)) r := by
        intro w2 hv2 c2
        have hf2 : ∀ j, w.Varies (if j = i + 1 then w2 else w) := fun j => by split <;> first | assumption | exact .refl w
        have hf : ∀ j, w.Varies (if j = 0 then w1 else w.glue (s.at 1) fun j => if j = i + 1 then w2 else w) := fun j => by
          split
          · exact hv
          · exact World.glue_varies hf2
        have := (H _ (World.glue_varies (s := s) hf) (.node {} fun j => if j = 0 then c else c2)).2 (r, i) (by
          rw [glue_den hf q 0]; exact List.mem_zipIdx_iff_getElem?.2 hi)
        have a1 : (w.glue (s.at 1) fun j => if j = i + 1 then w2 else w).Agree ((s.at 1).at (i + 1))
            (w.glue s fun j => if j = 0 then w1 else w.glue (s.at 1) fun j => if j = i + 1 then w2 else w) := by
          have := World.glue_agree (w := w) (s := s) (f := fun j => if j = 0 then w1 else w.glue (s.at 1) fun j => if j = i + 1 then w2 else w) 1 rfl
          exact this.at _
        have a2 : w2.Agree ((s.at 1).at (i + 1)) (w.glue (s.at 1) fun j => if j = i + 1 then w2 else w) := by
          have := World.glue_agree (w := w) (s := s.at 1) (f := fun j => if j = i + 1 then w2 else w) (i + 1) (hf2 _).env
          simpa using this
        exact (clean_local sub c2 a2 r).1 ((clean_local sub c2 a1 r).1 this.1)
      obtain ⟨w2, c2, hv2, h3⟩ := doc_run sub (s := (s.at 1).at (i + 1)) hs Hs hz
      exact ⟨(w2, c2), hv2, by rw [subVal_bag (k := k) (sub.clean_ok (Hs w2 hv2 c2)) (d' := ⟨z, true, [], [], []⟩) rfl h3]⟩)
    classical
    let W : Nat → World := fun i => if w.Varies (g i).1 then (g i).1 else w
    have hW : ∀ j, w.Varies (W (j - 1)) := fun j => by
      show w.Varies (if _ then _ else _); split
      · assumption
      · exact .refl w
    have hf : ∀ j, w.Varies (if j = 0 then w1 else w.glue (s.at 1) fun j => W (j - 1)) := fun j => by
      split
      · exact hv
      · exact World.glue_varies hW
    refine ⟨w.glue s fun j => if j = 0 then w1 else w.glue (s.at 1) fun j => W (j - 1),
      .node {} fun j => if j = 0 then c else (g (j - 2)).2, World.glue_varies hf, ?_⟩
    rw [clean_apply (H _ (World.glue_varies hf) _), glue_den hf q 0]
    refine (List.Perm.of_eq (each_zipIdx (l' := out') 0 h2 fun i r r' hi hi' => ?_)).trans (h1.symm.trans hp)
    obtain ⟨hv3, e⟩ := hg i r r' hi hi'
    have e1 : ∀ c', sub.den (w.glue s fun j => if j = 0 then w1 else w.glue (s.at 1) fun j => W (j - 1)) db c'
        ((s.at 1).at (i + 1)) r.full = sub.den (g i).1 db c' ((s.at 1).at (i + 1)) r.full := by
      intro c'
      have a1 := (World.glue_agree (w := w) (s := s) (f := fun j => if j = 0 then w1 else w.glue (s.at 1) fun j => W (j - 1)) 1 rfl).at (i + 1)
      have a2 := World.glue_agree (w := w) (s := s.at 1) (f := fun j => W (j - 1)) (i + 1) (hW _).env
      rw [sub.den_agree db c' a1]
      refine (sub.den_agree db c' a2 _).trans ?_
      show sub.den (if w.Varies (g i).1 then (g i).1 else w) db c' _ _ = _
      rw [ite_eq_left hv3]
    simp only [Nat.zero_add, e1]
    exact e.symm
  | .call f consts args q, s, o, t, hs, H, ⟨u, hu, out, ho, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    obtain ⟨out', h1, h2⟩ := Each.perm hr.symm ho
    obtain ⟨σ, hσ⟩ := each_choose (γ := Site) (P := fun _ r r' σ => σ.node = node ∧
        r' = r ++ [(oneValue (w.ext σ f ⟨consts, [rowOf (exprsOf w.env o.full args) r]⟩)).val]) h2 (by
      rintro i r r' _ ⟨v, ⟨s', h3, h4⟩, rfl⟩
      exact ⟨s', h3, by rw [h4]; rfl⟩)
    have hf : ∀ j, w.Varies (if j = 0 then w1 else w.move (s.at 1) σ) := fun j => by
      split
      · exact hv
      · exact World.move_varies
    refine ⟨w.glue s fun j => if j = 0 then w1 else w.move (s.at 1) σ, .node {} fun _ => c, World.glue_varies hf, ?_⟩
    rw [clean_call (H _ (World.glue_varies hf) _), glue_den hf q 0]
    refine (List.Perm.of_eq (each_zipIdx (l' := out') 0 h2 fun i r r' hi hi' => ?_)).trans (h1.symm.trans hp)
    obtain ⟨h3, e⟩ := hσ i r r' hi hi'
    simp only [Nat.zero_add, extRun, glue_ext, Nat.one_ne_zero, ↓reduceIte, World.move_ext (h3.trans hs.symm : (σ i).node = (s.at 1).node)]
    exact e.symm
  | .rowwise f consts is n q, s, o, t, hs, H, ⟨u, hu, out, ho, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    obtain ⟨out', h1, h2⟩ := Each.perm hr.symm ho
    obtain ⟨σ, hσ⟩ := each_choose (γ := Site) (P := fun _ r r' σ => σ.node = node ∧
        r' = (Den.outRows (w.ext σ f ⟨consts, [Core.Den.argRow is r]⟩)).map (r ++ ·)) h2 (by
      rintro i r r' _ ⟨v, ⟨s', h3, h4⟩, rfl⟩
      exact ⟨s', h3, by rw [h4]; rfl⟩)
    have hf : ∀ j, w.Varies (if j = 0 then w1 else w.move (s.at 1) σ) := fun j => by
      split
      · exact hv
      · exact World.move_varies
    refine ⟨w.glue s fun j => if j = 0 then w1 else w.move (s.at 1) σ, .node {} fun _ => c, World.glue_varies hf, ?_⟩
    rw [clean_rowwise, glue_den hf q 0, List.flatMap_def]
    refine (List.Perm.of_eq (congrArg List.flatten (each_zipIdx (l' := out') 0 h2 fun i r r' hi hi' => ?_))).trans
      (h1.symm.flatten.trans hp)
    obtain ⟨h3, e⟩ := hσ i r r' hi hi'
    simp only [Nat.zero_add, extRun, glue_ext, Nat.one_ne_zero, ↓reduceIte, World.move_ext (h3.trans hs.symm : (σ i).node = (s.at 1).node)]
    exact e.symm
  | .table f consts q, s, o, t, hs, H, ⟨u, hu, a, ⟨s', h3, h4⟩, hp⟩ => by
    obtain ⟨w1, c, hv, hr⟩ := doc_run q (s := s.at 0) hs (fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1) hu
    obtain ⟨sh, e⟩ := Closure.exists_shuffle hr
    have hf : ∀ j, w.Varies (if j = 0 then w1 else w.move (s.at 1) fun _ => s') := fun j => by
      split
      · exact hv
      · exact World.move_varies
    refine ⟨w.glue s fun j => if j = 0 then w1 else w.move (s.at 1) fun _ => s', .node { order := fun _ => sh } fun _ => c,
      World.glue_varies hf, ?_⟩
    rw [clean_table (H _ (World.glue_varies hf) _), glue_den hf q 0]
    simp only [tableRun, extRun, glue_ext, Nat.one_ne_zero, ↓reduceIte, World.move_ext (σ := fun _ => s') (i := 0) (h3.trans hs.symm : s'.node = (s.at 1).node)]
    simp only [Choice.here, Choice.kid, e, h4]
    exact hp
  | .recur d b st, s, o, t, hs, H, h => by
    obtain ⟨u, hu, v, hl, hp⟩ := h
    have Hb : Always w db b (s.at 0) o := fun w' hv ch => (H w' hv (.node {} fun _ => ch)).1
    obtain ⟨w1, c0, hv1, h1⟩ := doc_run b (s := s.at 0) hs Hb hu
    obtain ⟨j, hj⟩ := hl.last 0
    obtain ⟨g, c, x, y, hg, hx, hy, hT⟩ := loopAt_run (reached_of_always (c0 := c0) H hv1)
      (fun i new u hA hd => doc_run (db := db.set workName new) st (s := (s.at 1).at i) hs hA hd) hj (g := fun _ => w) (c := fun _ => .plain)
      (fun _ => .refl w) (Den.fresh_perm (.refl []) h1) (Den.fresh_perm (.refl []) h1) ⟨b.clean_ok (Hb w1 hv1 c0), .here⟩
    cases hy.eq_nil
    have hk := (Rel.recur d b st).clean_ok (H _ (recWorld_varies (s := s) hv1 hg) (recChoice c0 c))
    have e : ((Rel.recur d b st).den (recWorld w w1 s g) db (recChoice c0 c) s o.full).rows = x := by
      rw [Rel.den] at hk ⊢; exact Den.recur_end hk (turns_glued hv1 hg hT)
    exact ⟨_, _, recWorld_varies hv1 hg, by rw [e]; exact hx.trans hp⟩

end Flowtract.GoogleSql.Tree

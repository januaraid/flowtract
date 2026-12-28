import Flowtract.GoogleSql.Tree.Script.Said.Serves

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Tagged — what serves the contracts, whatever its places are called

`Serves` speaks of readings that carry the mark of their place. It does not depend on the marks: `Serves.tag`. `Told` has readings without marks, and `told_matched` gives them any.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each SqlType)

variable {α : Type} {W : World} {S : Meaning → Tables} {P : String → Bool} {rd wr : String → Prop} {Q : Meaning → Prop} {Γ : Scene}

/-- 意味: 場所の印を `g` で付け替えたもの。 -/
def tag (g : List Nat → List Nat) (a : List Nat × Reading α) : List Nat × Reading α := (g a.1, a.2)

def Quiet.tag (g : List Nat → List Nat) (x : Quiet α) : Quiet α := { x with place := Reference.tag g x.place }

def Get.tag (g : List Nat → List Nat) (x : Get α) : Get α := { x with place := Reference.tag g x.place }

def Job.tag (g : List Nat → List Nat) (j : Job α) : Job α := { j with first := j.first.map (Reference.tag g), writes := j.writes.map (Reference.tag g) }

theorem tag_snd (g : List Nat → List Nat) (l : List (List Nat × Reading α)) : (l.map (tag g)).map (·.2) = l.map (·.2) := by rw [List.map_map]; rfl

theorem Job.Read.tag {hs : List (String × Ty)} {j : Job α} (g : List Nat → List Nat) (h : j.Read P wr Γ hs) : (j.tag g).Read P wr Γ hs where
  writes := by have := h.writes; rwa [← tag_snd g] at this
  table := h.table
  inside := h.inside
  length := h.length
  fits := h.fits
  first := by
    have := h.first
    change match j.temp with | none => j.first.map (Reference.tag g) = [] | some (n, w) => _
    split at this <;> rename_i e <;> simp only [e]
    · rw [this]; rfl
    · rw [← tag_snd g] at this; exact this

theorem temps_tag (g : List Nat → List Nat) (js : List (Job α)) : temps (js.map (·.tag g)) = temps js := by unfold temps; rw [List.filterMap_map]; rfl

theorem apart_tag (g : List Nat → List Nat) : ∀ {js : List (Job α)}, Apart js → Apart (js.map (·.tag g))
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨fun i hi => by obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hi; exact h1 k hk, apart_tag g h2⟩

/-- 題名: 読んだ文が契約の述べることをするものであることは、場所の印によらない -/
theorem Serves.tag (g : List Nat → List Nat) {text : Option Expr} {args : List Expr} {ts ns : List String} {C : Claims} {as xs : List (List Nat × Reading α)} {hs : List (String × Ty)} {qs : List (Quiet α)} {gs : List (Get α)} {js : List (Job α)}
    (h : Serves W S P rd wr Q Γ text args ts ns C as xs hs qs gs js) : Serves W S P rd wr Q Γ text args ts ns C (as.map (tag g)) (xs.map (tag g)) hs (qs.map (·.tag g)) (gs.map (·.tag g)) (js.map (·.tag g)) where
  worded := by cases h.worded with
    | call => exact .call
    | text h1 h2 h3 h4 => exact .text h1 h2 h3 h4
  args := by
    have : ∀ (xs : List (List Nat × Reading α)) (hs : List (String × Ty)) (es : List Expr), Each (fun (y : (List Nat × Reading α) × (String × Ty)) e => Argued (W.frozen S) S P wr Q Γ e y.1.2 y.2) (xs.zip hs) es →
        Each (fun (y : (List Nat × Reading α) × (String × Ty)) e => Argued (W.frozen S) S P wr Q Γ e y.1.2 y.2) ((xs.map (Reference.tag g)).zip hs) es := by
      intro xs
      induction xs with
      | nil => exact fun _ _ h => h
      | cons x xs ih => intro hs es h; match hs, es, h with
        | [], _, h => exact h
        | _ :: _, _ :: _, ⟨h1, h2⟩ => exact ⟨h1, ih _ _ h2⟩
        | _ :: _, [], h => exact h
    exact this _ _ _ h.args
  length := by rw [List.length_map]; exact h.length
  names := h.names
  fresh := h.fresh
  quiets := fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.quiets y hy
  gets := fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; have k := h.gets y hy; exact ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7⟩
  jobs := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
    refine ⟨(h.jobs k hk).1.tag g, fun a ha => ?_⟩
    change a ∈ k.first.map (Reference.tag g) ++ k.writes.map (Reference.tag g) at ha
    rw [← List.map_append] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (h.jobs k hk).2 b hb
  temps := by rw [temps_tag]; exact h.temps
  tables := by rw [List.map_map]; exact h.tables
  apart := apart_tag g h.apart
  reads := h.reads
  claims := by rw [h.claims, List.map_map, List.map_map, List.map_map]; rfl
  targets := ⟨by rw [h.targets.1, List.map_map]; rfl, by rw [h.targets.2, List.map_map]; rfl⟩

theorem served_tag (g : List Nat → List Nat) (as xs : List (List Nat × Reading α)) (qs : List (Quiet α)) (gs : List (Get α)) (js : List (Job α)) :
    served (as.map (tag g)) (xs.map (tag g)) (qs.map (·.tag g)) (gs.map (·.tag g)) (js.map (·.tag g)) = (served as xs qs gs js).map (tag g) := by
  have h1 : (js.map (·.tag g)).flatMap (·.first) = (js.flatMap (·.first)).map (tag g) := by rw [List.flatMap_map, List.map_flatMap]; rfl
  have h2 : (js.map (·.tag g)).flatMap (·.writes) = (js.flatMap (·.writes)).map (tag g) := by rw [List.flatMap_map, List.map_flatMap]; rfl
  unfold served
  rw [h1, h2]
  simp only [List.map_append, List.map_map]
  rfl

/-- Marks that differ from each other can be turned into any marks. -/
theorem retagged : ∀ {l m : List (List Nat × Reading α)}, (l.map (·.1)).Nodup → m.map (·.2) = l.map (·.2) → ∃ g, l.map (tag g) = m
  | [], [], _, _ => ⟨id, rfl⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h
  | a :: l, b :: m, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain ⟨g, hg⟩ := retagged hn.2 h2
    refine ⟨fun p => if p = a.1 then b.1 else g p, ?_⟩
    rw [List.map_cons, ← hg]
    refine List.cons_eq_cons.2 ⟨?_, List.map_congr_left fun x hx => ?_⟩
    · exact Prod.ext (ite_eq_left rfl) h1.symm
    · exact Prod.ext (ite_eq_right fun e => hn.1 (List.mem_map.2 ⟨x, hx, e⟩)) rfl

end Flowtract.GoogleSql.Tree.Reference

import Cost.Runs
import OnFlowtract.Splits

/-!
# What one reading keeps in its table

`Flowtract.Reading.parse` counts its work in the table (`Tab.work`) and gives up beyond `workLimit`. Shown here for the
function the product runs, for every grammar and every text: how far it can go beyond (the parts begun before the limit
was reached are still entered), and so how many parts the table holds. What the count leaves out: `parse_hit`,
the copy, hash and comparison of the text at each place tried, and the names in scope that an entry holds. So these bounds are about the parts held, neither about time nor about bytes. They
rest on the constant `workLimit` and say nothing of the way the search is made.
-/

namespace OnFlowtract
open Flowtract.Reading

variable {G : Grammar}

/-- The search keeps `P` of the table, for texts of at most `n` characters. -/
def Keeps (P : Tab G → Prop) (n : Nat) (rec : Rec G) : Prop :=
  ∀ scope c cs tab, cs.length ≤ n → P tab → P (rec scope c cs tab).2

def KeepsK (P : Tab G → Prop) (n : Nat) {hs : List (Cat × Txt)} (recK : RecK G hs) : Prop :=
  ∀ scope cs tab, cs.length ≤ n → P tab → P (recK scope cs tab).2

section
variable {P : Tab G → Prop} {n : Nat} {rec : Rec G}

theorem splits_keeps {hs : List (Cat × Txt)} {recK : RecK G hs} {c : Cat} {after : Txt}
    {scope : List Txt} {cs : Txt} {look : Bool} {hlook : look = plainKind G c} (hW : Keeps P n rec) (hK : KeepsK P n recK)
    (hn : cs.length ≤ n) :
    ∀ (rest : Txt) (i : Nat) (hi : i ≤ cs.length) (hr : rest = cs.drop i) (d : Nat) (s : Nat × Place) (hs' : Seen look (cs.take i) d s)
      (tab : Tab G), P tab → P (splits rec recK c after scope cs look hlook rest i hi hr d s hs' tab).2 := by
  have one : ∀ {rest : Txt} {i : Nat} {hi : i ≤ cs.length} {hr : rest = cs.drop i} {pr hpr} {tab : Tab G}, P tab →
      P (atSplit rec recK c after scope cs i hi rest hr pr hpr tab).2 := by
    intro rest i hi hr pr hpr tab h
    have hl : (rest.drop after.length).length ≤ n := by subst hr; rw [List.length_drop, List.length_drop]; omega
    exact atSplit_ind (hW _ _ _ _ (by rw [List.length_take]; omega)) (fun _ _ => hK _ _ _ hl) (fun _ h => h) (fun _ h => h) h
  intro rest
  induction rest with
  | nil =>
    intro i hi hr d s hs' tab h
    obtain ⟨hpr, e⟩ := splits_end (rec := rec) (recK := recK) (after := after) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab)
    rw [e]
    exact one h
  | cons x rest ih =>
    intro i hi hr d s hs' tab h
    obtain ⟨hpr, ⟨-, e⟩ | ⟨d', s', h1, h2, h3, -, e⟩⟩ := splits_step (rec := rec) (recK := recK) (after := after) (scope := scope)
      (hlook := hlook) (hi := hi) (hr := hr) (hs' := hs') (tab := tab) <;> rw [e]
    · exact one h
    · exact ih _ _ _ _ _ _ _ (one h)

theorem places_keeps (hW : Keeps P n rec) : ∀ hs : List (Cat × Txt), KeepsK P n (places rec hs)
  | [], _, _, _, _, h => h
  | (_, _) :: hs, _, _, _, hn, h => splits_keeps hW (places_keeps hW hs) hn _ _ _ _ _ _ _ _ h

theorem byRules_keeps (hW : Keeps P n rec) {scope : List Txt} {c : Cat} {cs : Txt} (hn : cs.length ≤ n) :
    ∀ (has) (hhas) (rs : List Rule) (hrs) (tab : Tab G), P tab → P (byRules rec scope c cs has hhas rs hrs tab).2
  | _, _, [], _, _, h => h
  | has, hhas, r :: rs, _, tab, h => by
    unfold byRules
    refine byRules_keeps hW hn has hhas rs _ _ ?_
    split
    · exact places_keeps hW r.holes _ _ _ (by rw [List.length_drop]; omega) h
    · exact h
end

-- the key of an entry is compared by its own equality
deriving instance ReflBEq, LawfulBEq for Key

/-- What `parse` does to the table: nothing, or it applies the rules while the limit is not reached and enters one part. -/
theorem parse_table (ix : Index G) (fuel : Nat) (scope : List Txt) (c : Cat) (cs : Txt) (tab : Tab G) :
    (parse ix (fuel + 1) scope c cs tab).2 = tab ∨ tab.work ≤ workLimit ∧ ∃ has hhas rs hrs f,
      (parse ix (fuel + 1) scope c cs tab).2 = (byRules (parse ix fuel) scope c cs has hhas rs hrs tab).2.insert ⟨scope, c, cs, f⟩ ∧
      rs.Sublist (G.rules.filter (·.cat == c)) := by
  rw [parse]
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    next h => exact .inr ⟨Nat.le_of_not_gt h, (Std.HashSet.ofList (pairs cs)).contains, fun q hq => by simpa [Std.HashSet.contains_ofList] using hq,
      (ix.get c cs.getLast?).1, fun r hr => by
        have hr := (ix.get c cs.getLast?).2 ▸ hr
        simp only [writers, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hr
        exact ⟨hr.1, hr.2.1⟩, _, rfl, by
        rw [(ix.get c cs.getLast?).2, writers, show (fun r : Rule => r.cat == c && (r.last.isNone || r.last == cs.getLast?)) = fun r => (r.last.isNone || r.last == cs.getLast?) && (r.cat == c) from funext fun r => Bool.and_comm .., ← List.filter_filter]
        exact List.filter_sublist⟩

/-- **Whatever the text, the work of a reading stays within the limit, up to one part for each level of the search**
(`fuel`): a part costs 100 and its length. -/
theorem parse_work (ix : Index G) (n : Nat) : ∀ fuel : Nat,
    Keeps (fun tab => tab.work ≤ workLimit + fuel * (100 + n)) n (parse ix fuel)
  | 0, _, _, _, _, _, h => h
  | fuel + 1, scope, c, cs, tab, hn, h => by
    dsimp only at h ⊢
    rcases parse_table ix fuel scope c cs tab with e | ⟨hw, has, hhas, rs, hrs, f, e, -⟩ <;> rw [e]
    · exact h
    · have := byRules_keeps (parse_work ix n fuel) (scope := scope) hn has hhas rs hrs tab (Nat.le_trans hw (Nat.le_add_right _ _))
      simp only [Tab.insert, Nat.succ_mul] at this ⊢
      omega

theorem parse_counted (ix : Index G) (n : Nat) : ∀ fuel : Nat, Keeps (fun tab => 100 * tab.map.size ≤ tab.work) n (parse ix fuel)
  | 0, _, _, _, _, _, h => h
  | fuel + 1, scope, c, cs, tab, hn, h => by
    dsimp only at h ⊢
    rcases parse_table ix fuel scope c cs tab with e | ⟨hw, has, hhas, rs, hrs, f, e, -⟩ <;> rw [e]
    · exact h
    · have := byRules_keeps (parse_counted ix n fuel) (scope := scope) hn has hhas rs hrs tab h
      have h2 := Std.HashMap.size_insert_le (m := (byRules (parse ix fuel) scope c cs has hhas rs hrs tab).2.map)
        (k := ⟨scope, c, cs⟩) (v := ⟨scope, c, cs, f⟩)
      simp only [Tab.insert] at this ⊢
      omega

/-- **Space: how many parts one reading holds**, for every text and every grammar. -/
theorem parse_entries (ix : Index G) (fuel : Nat) (scope : List Txt) (c : Cat) (cs : Txt) :
    100 * (parse ix fuel scope c cs {}).2.map.size ≤ workLimit + fuel * (100 + cs.length) :=
  Nat.le_trans (parse_counted ix _ fuel scope c cs {} (Nat.le_refl _) (by simp))
    (parse_work ix _ fuel scope c cs {} (Nat.le_refl _) (Nat.zero_le _))

/-- **What `Tab.work` does not see**: a part that is in the table already adds nothing, although finding it takes a hash
and a comparison of its whole text. The bounds above are about the parts entered, not about the time. -/
theorem parse_hit (ix : Index G) (fuel : Nat) {scope : List Txt} {c : Cat} {cs : Txt} {tab : Tab G} {f}
    (h : tab.find? scope c cs = some f) : (parse ix (fuel + 1) scope c cs tab).2 = tab := by
  rw [parse, h]

#runs Flowtract.Reading.parse

end OnFlowtract

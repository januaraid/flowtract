import Flowtract.Translate.Made
import Flowtract.Translate.Declare
import Flowtract.Translate.Step

/-!
# Flowtract.Translate.MadeApart — the contracts made from different shapes never fit one call

A call is converted only if exactly one contract fits it (`Tree.Decls.tvf?`). So this is what lets one closure hold several calls of `VECTOR_SEARCH` over tables
with different columns: none of them takes the contract of another away.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql
open Flowtract.GoogleSql.Core (SqlType)
open Flowtract.GoogleSql.Tree.Template (vectorOptions valueOptions queryValue)

theorem sublist_filter {α : Type _} [DecidableEq α] : ∀ {l s : List α}, l.Nodup → s.Sublist l → s = l.filter (decide <| · ∈ s)
  | [], s, _, h => by simp [List.sublist_nil.1 h]
  | a :: l, s, hn, h => by
    obtain ⟨ha, hn⟩ := List.nodup_cons.1 hn
    rcases List.sublist_cons_iff.1 h with h | ⟨r, rfl, h⟩
    · have : a ∉ s := fun hs => ha (h.subset hs)
      rw [List.filter_cons_of_neg (by simpa using this)]
      exact sublist_filter hn h
    · rw [List.filter_cons_of_pos (by simp)]
      refine congrArg (a :: ·) ((sublist_filter hn h.of_cons_cons).trans (List.filter_congr fun x hx => ?_))
      have : x ≠ a := fun e => ha (e ▸ hx)
      simp [this]

theorem mem_made {cs : List ContractDecl} {made : List Searched} (hp : ∀ x ∈ cs, x.made = false) {c : ContractDecl} (h : c ∈ withSearches cs made) (hm : c.made = true) :
    ∃ (s : Searched) (i : Nat), (made.eraseDups.filter (·.listed))[i]? = some s ∧ c = s.contract i := by
  unfold withSearches at h
  split at h
  · rw [hp c h] at hm; cases hm
  · rcases List.mem_append.1 h with h | h
    · rw [hp c h] at hm; cases hm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      exact ⟨x.1, x.2, List.mem_zipIdx_iff_getElem?.1 hx, rfl⟩

theorem some_inj {α : Type _} {l l' : List α} (h : l.map some = l'.map some) : l = l' :=
  List.map_inj_right (fun _ _ => Option.some.inj) |>.1 h

theorem zip_inj {α β : Type _} : ∀ {l l' : List (α × β)}, l.map (·.1) = l'.map (·.1) → l.map (·.2) = l'.map (·.2) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: l, y :: l', h, k => by
    simp only [List.map_cons, List.cons.injEq] at h k
    rw [Prod.ext h.1 k.1, zip_inj h.2 k.2]

/-- 意味: 契約の、渡す定数の引数の並び。形 `s` では、`VECTOR_SEARCH` の引数のそれぞれが、形にあるかどうか。 -/
theorem givenBy_shape {s : Searched} {i : Nat} (h : s.listed = true) : givenBy (s.contract i) s.declared = s.declared.map fun n => decide (n ∈ s.options) := by
  simp only [Searched.listed, Bool.and_eq_true, decide_eq_true_eq] at h
  replace h := h.1
  have ho : optionsOf (s.contract i) = s.options := by
    unfold optionsOf
    rw [ite_eq_right (show ¬ takesRow (s.contract i) = true by simp [takesRow, Searched.contract])]
    show (if s.options = [] then List.replicate s.consts.length "" else s.options) = s.options
    split
    · rename_i h0
      rw [show s.options = [] from h0] at h ⊢
      simp [h.2]
    · rfl
  unfold Searched.declared
  split <;> simp [givenBy, ho, vectorOptions, Tree.Template.vectorOptionsRule, valueOptions, Tree.Template.valueOptionsRule, queryValue]

/-- 意味: 形 `s` の契約が、検索の行を 1 つの値で渡す呼び出しについてのものであるのは、形がそうであるときだけである。 -/
theorem valued_shape {s : Searched} {i : Nat} (h : s.listed = true) : valued (s.contract i) = s.value := by
  simp only [Searched.listed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := List.isSublist_iff_sublist.1 h1
  have e : valued (s.contract i) = s.options.contains queryValue := by simp [valued, Searched.contract]
  rw [e]
  cases hv : s.value with
  | false =>
    rw [Bool.eq_false_iff]
    intro hc
    have := h1.subset (List.contains_iff_mem.1 hc)
    rw [Searched.declared, hv] at this
    revert this; decide
  | true =>
    simp only [hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h3
    obtain ⟨-, x, hx, hq, -⟩ := h3
    exact List.contains_iff_mem.2 (hq ▸ (List.of_mem_zip (a := x.1) (b := x.2) hx).1)

/-- 意味: プロジェクトの契約 `cs` のどれにも、Flowtract が作った印が無いなら、呼び出しの形から作った契約のうち、1 つの呼び出しに合うものは、1 つだけである。 -/
theorem made_apart {cs : List ContractDecl} {made : List Searched} (hp : ∀ x ∈ cs, x.made = false) {e e' : Tree.Extern}
    (h : e ∈ externs (withSearches cs made)) (h' : e' ∈ externs (withSearches cs made)) (x : e.exact = true) (x' : e'.exact = true)
    {name : String} {sig : Tree.Sig} {model : Option String} {rs : List Tree.Kept} {vs : Core.Row}
    (t : e.takes name sig model rs vs = true) (t' : e'.takes name sig model rs vs = true) : e.contract = e'.contract := by
  have key : ∀ {e : Tree.Extern}, e ∈ externs (withSearches cs made) → e.exact = true → e.takes name sig model rs vs = true →
      ∃ (s : Searched) (i : Nat), (made.eraseDups.filter (·.listed))[i]? = some s ∧ e.contract = (s.contract i).contract ∧ s.listed = true ∧
        (s.declared.map fun n => decide (n ∈ s.options)) = (vs.map fun v => decide (v ≠ Tree.omitted)) ∧
        ((Tree.relationColumns rs).map (·.map (·.2))) = (s.base.map (·.2)).map some :: (if s.value then [] else [(s.query.map (·.2)).map some]) ∧
        (Tree.relationColumns rs).flatten.map (·.1) = ((s.base ++ s.query).map (·.1)).map some ∧
        ((vs.zip (Tree.constTypes sig)).filter fun x => decide (x.1 ≠ Tree.omitted)).map (·.2) = s.consts.map some := by
    intro e h x t
    rcases List.mem_append.1 h with h | h
    · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := (registered hr).2 c hc
      obtain ⟨s, i, hs, rfl⟩ := mem_made hp h1 x
      have hl : s.listed = true := (List.mem_filter.1 (List.mem_of_getElem? hs)).2
      simp only [Tree.Extern.takes, Bool.and_eq_true, decide_eq_true_eq] at t
      obtain ⟨⟨⟨⟨⟨⟨⟨-, -, g⟩, -⟩, -⟩, ct⟩, -⟩, -⟩, ex⟩ := t
      have hf : r.fn = vectorSearch := h2.symm
      have ex' : Tree.shapeFits (s.contract i).contract sig rs vs = true := by simpa [Registration.extern, Searched.contract] using ex
      simp only [Tree.shapeFits, decide_eq_true_eq] at ex'
      refine ⟨s, i, hs, rfl, hl, ?_, ?_, ex'.1, ex'.2⟩
      · rw [← g, ← givenBy_shape (i := i) hl]
        have hk : r.kind.isTable = true := by
          have ho : ∀ x ∈ cs, x.callee.fn ≠ vectorSearch := (withSearches_only.2 _ h1).elim (fun hc => by cases hp _ hc) (·.1)
          unfold Registration.kind
          cases hd : r.decls with
          | nil => rw [hd] at hc; cases hc
          | cons d ds =>
            obtain ⟨d1, d2⟩ := (registered hr).2 d (by rw [hd]; exact List.mem_cons_self)
            rcases withSearches_only.2 _ d1 with d1 | ⟨-, s', -, i', rfl⟩
            · exact absurd (d2.trans hf) (ho d d1)
            · rfl
        have hd : declaredFor r.decls (s.contract i) = s.declared := by
          unfold declaredFor Searched.declared
          rw [valued_shape hl]
          rfl
        simp [Registration.extern, hk, hd]
      · have ct := of_decide_eq_true ct
        rw [ct]
        split <;> rfl
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      cases x
  obtain ⟨s, i, hs, h1, hl, a1, a2, a3, a4⟩ := key h x t
  obtain ⟨s', i', hs', h1', hl', b1, b2, b3, b4⟩ := key h' x' t'
  have e1 : s = s' := by
    have ev : s.value = s'.value := by
      have := congrArg List.length (a2.symm.trans b2)
      cases hv : s.value <;> cases hv' : s'.value <;> simp [hv, hv'] at this ⊢
    have ed : s.declared = s'.declared := by unfold Searched.declared; rw [ev]
    have o : s.options = s'.options := by
      have hn : s.declared.Nodup := by unfold Searched.declared; split <;> decide
      have sub : ∀ {s : Searched}, s.listed = true → s.options.Sublist s.declared := fun {s} h => by
        simp only [Searched.listed, Bool.and_eq_true] at h
        exact List.isSublist_iff_sublist.1 h.1.1
      rw [← ed] at b1
      rw [sublist_filter hn (sub hl), sublist_filter hn (show s'.options.Sublist s.declared from ed ▸ sub hl')]
      exact List.filter_congr fun n hn => List.map_inj_left.1 (a1.trans b1.symm) n hn
    have u := a2.symm.trans b2
    simp only [List.cons.injEq] at u
    have n := some_inj (a3.symm.trans b3)
    rw [List.map_append, List.map_append] at n
    have tb := some_inj u.1
    have tq : s.query.map (·.2) = s'.query.map (·.2) := by
      cases hv : s.value with
      | true =>
        have none {s : Searched} (h : s.listed = true) (hv : s.value = true) : s.query = [] := by
          simp only [Searched.listed, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at h
          exact h.2.1
        rw [none hl hv, none hl' (ev ▸ hv)]
      | false =>
        have u2 := u.2
        rw [← ev, hv] at u2
        exact some_inj (List.cons.inj u2).1
    obtain ⟨n1, n2⟩ := List.append_inj n (by simpa using congrArg List.length tb)
    have q := zip_inj n1 tb
    have q' := zip_inj n2 tq
    have q'' := some_inj (a4.symm.trans b4)
    cases s; cases s'; simp_all
  subst e1
  have hn : (made.eraseDups.filter (·.listed)).Nodup := (GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _)).filter _
  have : i = i' := by
    obtain ⟨p, q⟩ := List.getElem?_eq_some_iff.1 hs
    obtain ⟨p', q'⟩ := List.getElem?_eq_some_iff.1 hs'
    exact hn.getElem_inj.1 (q.trans q'.symm)
  rw [h1, h1', this]

open Flowtract.Schema in
/-- 意味: 受け渡しの文書から読んだ契約に、Flowtract が作った印は無い。 -/
theorem contractsOfJson_declared {j : Adapter.Json} {cs : List ContractDecl} (h : contractsOfJson j = .ok cs) : ∀ c ∈ cs, c.made = false := by
  have one : ∀ (x : Adapter.Json × Nat) (c : ContractDecl), (do pure { ← ContractDecl.ofJson x.2 x.1 with made := false } : Except String ContractDecl) = .ok c → c.made = false := by
    intro x c e
    cases hx : ContractDecl.ofJson x.2 x.1 with
    | error => rw [hx] at e; cases e
    | ok d => rw [hx] at e; cases e; rfl
  unfold contractsOfJson at h
  cases h1 : membersOf "contracts" ["schema", "contracts"] j with
  | error => rw [h1] at h; cases h
  | ok fs =>
    cases h2 : strOf "contracts" "schema" fs with
    | error => simp only [h1, h2, bind, Except.bind] at h; cases h
    | ok s =>
      cases h3 : arrOf "contracts" "contracts" fs with
      | error => simp only [h1, h2, h3, bind, Except.bind] at h; split at h <;> cases h
      | ok l =>
        simp only [h1, h2, h3, bind, Except.bind] at h
        split at h
        · cases h
        · exact fun c hc => by
            obtain ⟨x, -, hx⟩ := mapM_ok_mem _ _ _ h c hc
            exact one x c hx

/-- 題名: 1 つの `VECTOR_SEARCH` の呼び出しに、違う形から作った 2 つの契約が合うことはない

**No made contract takes another one's call away.** A call is converted only if exactly one contract fits it, so that otherwise a table upstream with other columns could have a statement refused.

変数:
* `sha` — SHA-256 の計算
* `i` — 変換に渡されたもの
* `cs` — 変換が使う契約のすべて。プロジェクトの契約と、呼び出しの形から作った契約
* `e`、`e'` — 契約と関数の対応で、作った契約のもの 2 つ
* `name`、`sig`、`model`、`rs`、`vs` — 呼び出しの、関数の名前、シグネチャ、モデル、渡した引数、定数の引数の値 -/
theorem made_one {sha : ByteArray → String} {i : StepInput} {cs : List ContractDecl} (hc : contractsOf sha i = .ok cs) {e e' : Tree.Extern}
    (h : e ∈ externs cs) (h' : e' ∈ externs cs) (x : e.exact = true) (x' : e'.exact = true)
    {name : String} {sig : Tree.Sig} {model : Option String} {rs : List Tree.Kept} {vs : Core.Row}
    (t : e.takes name sig model rs vs = true) (t' : e'.takes name sig model rs vs = true) : e.contract = e'.contract := by
  unfold contractsOf at hc
  split at hc
  · cases hc
    exact made_apart (by simp) h h' x x' t t'
  · split at hc
    · split at hc <;> cases hc
    · rename_i hd
      split at hc
      · cases hc
      · cases hc
        exact made_apart (withKnown_all (contractsOfJson_declared hd) (fun _ _ h => h) fun _ h => h) h h' x x' t t'

end Flowtract.Translate

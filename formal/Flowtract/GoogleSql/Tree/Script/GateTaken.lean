import Flowtract.GoogleSql.Tree.Preserve
import Flowtract.GoogleSql.Core.Taken
import Flowtract.GoogleSql.Tree.Script.Gate

/-!
# Flowtract.GoogleSql.Tree.Script.GateTaken — the condition of a branch is known in the converted query

`Core.Rel.taken` finds the filters that a branch put into a query by their shape (`Core.branchFlag?`). `Flag.only_known` and `Scan.under_known` say that
the conversion gives every filter of the two kinds this shape. So no source of a branch is overlooked, whichever way it is read.
-/

namespace Flowtract.GoogleSql.Tree

open Build

variable {D : Decls} {W : Withs} {o : Outer} {f : Flag} {b : ColId}

/-- 意味: 問い合わせ `r` が、変数 `n` が TRUE のときだけ行を通す所であると分かること。上に、列を選ぶだけの段があってもよい。 -/
def Known (n : String) (r : Core.Rel) : Prop :=
  ∃ p q, Core.branchFlag? p q = some n ∧ (r = .filter p q ∨ ∃ is : List Nat, r = .project (is.map .col) (.filter p q))

theorem checked_id {o : Outer} {p r : Plan} (h : checked D o p = .ok r) : r = p := by
  unfold checked at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  split at h
  · cases h; rfl
  · cases h

theorem picked_known {cur : Slots} {cols : List Col} {p q n} {r : Plan} (hk : Core.branchFlag? p q = some n) (h : pick cur cols (.filter p q) = .ok r) : Known n r.rel := by
  unfold pick at h
  obtain ⟨is, _, h⟩ := bind_ok.1 h
  cases h
  dsimp only
  split
  · exact ⟨p, q, hk, .inl rfl⟩
  · exact ⟨p, q, hk, .inr ⟨is, rfl⟩⟩

/-- 意味: `f` が分岐の変数で、そのテーブルが、宣言 `D` で、BOOL の列 1 つのテーブルであること。 -/
structure Flag.Declared (D : Decls) (f : Flag) : Prop where
  type : f.col.type = boolT
  name : Core.isBranchFlag f.table = true
  one : ∀ l, D.tables f.table = some l → l.pos = [some 0]

/-- The scan of the table of the flag. -/
theorem flag_conv (hf : f.Declared D) {o : Outer} {q : Plan} (h : Scan.conv D W o (.table ⟨[f.at b], false, []⟩ f.table "" [0]) = .ok q) :
    Core.flagRead? q.rel = some f.table := by
  have h1 : (f.at b).type.sql?.isSome = true := by simp [Flag.at, hf.type, boolT, Ty.sql?]
  have h2 : (⟨[f.at b], false, []⟩ : Head).cols = [f.at b] := by simp [Head.cols, kept, h1]
  have h3 : (⟨[f.at b], false, []⟩ : Head).at [0] = [0] := by simp [Head.at, h1]
  simp only [Scan.conv, h2, h3, bind_ok, orRefuse_ok, refuse_else, bad_else] at h
  obtain ⟨l, h4, _, _, _, _, ps, h5, h⟩ := h
  cases checked_id h
  have h6 := hf.one l h4
  have h7 : ps = [0] := by
    have h7 := mapM_ok h5
    rw [h6] at h7
    match ps, h7 with
    | [_], h7 => cases h7.1; rfl
  subst h7
  dsimp only
  split <;> simp [Core.flagRead?, hf.name]

theorem read_conv (hf : f.Declared D) {cur : Slots} {r} (h : Expr.conv D W o cur (f.read b) = .ok r) :
    ∃ sub, r = (.col cur.length, [.sub .scalar sub]) ∧ Core.flagRead? sub = some f.table := by
  unfold Flag.read at h
  rw [Expr.conv] at h
  · simp only [bind_ok, bad_else] at h
    obtain ⟨_, h1, _, h2, types, _, q, h3, _, h⟩ := h
    cases h1
    cases h2
    cases h
    exact ⟨q.rel, rfl, flag_conv hf h3⟩
  · decide

theorem Flag.only_known (hf : f.Declared D) {s : Scan} {r : Plan} (h : (f.only b s).conv D W o = .ok r) : Known f.table r.rel := by
  simp only [Flag.only, Scan.conv] at h
  obtain ⟨q, _, h⟩ := bind_ok.1 h
  obtain ⟨⟨e, hs⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨sub, h2, h3⟩ := read_conv hf h1
  cases h2
  obtain ⟨p, h4, h⟩ := bind_ok.1 h
  cases checked_id h
  refine picked_known ?_ h4
  simp [hoist, Hoist.over, Core.branchFlag?, slots, h3]

theorem Scan.under_known (hf : f.Declared D) {s : Scan} {r : Plan} (h : (s.under b f).conv D W o = .ok r) : Known f.table r.rel := by
  simp only [Scan.under, Scan.plus, List.map_cons, List.map_nil, Scan.conv, Build.at_, Expr.conv, colExpr, Computed.conv, bind_ok, refuse_else, bad_else, Bool.false_eq_true,
    ite_false] at h
  obtain ⟨_, ⟨q, _, _, ⟨⟨e, hs⟩, h1, _, h2, h3⟩, _, _, out, h4, h5⟩, _, ⟨_, ⟨k, h6, h7⟩, h8⟩, p, h9, h⟩ := h
  cases h2
  cases h3
  cases h7
  cases h8
  cases checked_id h5
  cases checked_id h
  obtain ⟨sub, h2, h3⟩ := read_conv hf h1
  cases h2
  refine picked_known ?_ h9
  have h6 := place_ok h6
  simp only [slots, List.getElem?_map, Option.map_eq_some_iff, Option.some.injEq] at h6
  obtain ⟨_, h6, rfl⟩ := h6
  obtain ⟨x, h7, h8⟩ := (mapM_ok h4).get h6
  simp only [outExpr, List.findIdx?_cons, decide_true, ite_true, List.getElem?_cons_zero] at h8
  cases h8
  simp [hoist, Hoist.over, Core.branchFlag?, slots, h3, h7]

end Flowtract.GoogleSql.Tree

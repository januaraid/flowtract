import Flowtract.GoogleSql.Core.Lemmas

/-!
# Flowtract.GoogleSql.Core.Cases.Dedup — the latest version of every order

    SELECT order_id, updated_on, status FROM raw.orders
    QUALIFY ROW_NUMBER() OVER (PARTITION BY order_id ORDER BY updated_on DESC) = 1

Proved: one row per order, every order is there, its row is one of the latest of the table.
Refuted: that the kept status is determined when two versions have the same date.
-/

namespace Flowtract.GoogleSql.Core.Cases.Dedup

/-- `order_id`, `updated_on`, `status`. -/
def decls : Decls := { tables := fun n => if n = "orders" then some [.int64, .date, .string] else none }

/-- The query; its condition stands where it is applied. -/
abbrev query : Rel := .project [.col 0, .col 1, .col 2]
  (.filter (.conn false [.call .eq [.col 3, .lit .int64 (Value.int 1)]])
    (.window [.col 0] [(.col 1, ⟨true, false⟩)] .rowNumber [] (.scan "orders")))
def nodes : Closure := [("latest", .table query [.int64, .date, .string])]

/-- 題名: どの注文も 1 行だけで、その行は注文の最新の版のどれかである -/
def OneLatest (_ : RunWorld) (db : Database) (out : Table) : Prop :=
  ∃ orders, db "orders" = some orders ∧ (out.map (·[0]?)).Nodup ∧ (∀ r ∈ orders, ∃ o ∈ out, o[0]? = r[0]?) ∧
    ∀ o ∈ out, o ∈ orders ∧ ∀ r ∈ orders, r[0]? = o[0]? → (r.getD 1 none).le (o.getD 1 none) = true

/-- 題名: 重複除去の結果では、どの注文も 1 行だけで、その行は最新の版のどれかである -/
theorem one_latest : Closure.Goal decls (fun _ => []) nodes "latest" (fun _ _ => True) OneLatest := by
  refine Closure.Goal.single (ts := [.int64, .date, .string]) (plan := query) (by decide) rfl fun E db _ hf _ _ ch => ?_
  obtain ⟨orders, ho, ht⟩ := hf.typed "orders" _ rfl
  refine ⟨⟨⟨⟨trivial, exprsSafe_static (by decide), fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩,
    exprsSafe_static (by decide)⟩, exprsSafe_static (by decide)⟩, fun he t hp => ?_⟩
  obtain ⟨he, h1⟩ := Rel.project_rows he
  have hs := Rel.scan_rows (w := E.at "latest") (ch := (((ch.kid 0).kid 0).kid 0)) (s := (Site.at (.top "latest") 0).at 0)
    (out := Row.full []) ho
  have width : ∀ r ∈ orders, ∃ a b c, r = [a, b, c] := fun r hr => match r, ht r hr with | [a, b, c], _ => ⟨a, b, c, rfl⟩
  obtain ⟨-, kept, h2, hn, hc, hl⟩ := Rel.first_rows (n := 3) he fun r hr => by
    obtain ⟨a, b, c, rfl⟩ := width r (hs.mem_iff.1 hr); rfl
  -- the output is the kept rows
  have hk : ∀ k ∈ kept, k ∈ orders := fun k h => hs.mem_iff.1 (hl k h).1
  have hout : t.Perm kept := by
    rw [h1, h2, List.map_map] at hp
    refine hp.symm.trans (.of_eq ((List.map_congr_left fun k h => ?_).trans (List.map_id _)))
    obtain ⟨a, b, c, rfl⟩ := width k (hk k h); rfl
  refine ⟨orders, ho, ?_, fun r hr => ?_, fun o hm => ?_⟩
  · refine (hout.map _).nodup_iff.2 (List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ (List.pairwise_map.1 hn)))
    intro x y hx hy hne he
    obtain ⟨a, b, c, rfl⟩ := width x (hk x hx)
    obtain ⟨a', b', c', rfl⟩ := width y (hk y hy)
    cases he; exact hne rfl
  · obtain ⟨k, hk', e⟩ := hc r (hs.mem_iff.2 hr)
    refine ⟨k, hout.mem_iff.2 hk', ?_⟩
    obtain ⟨a, b, c, rfl⟩ := width k (hk k hk')
    obtain ⟨a', b', c', rfl⟩ := width r hr
    have : a = a' := by simpa [rowOf, exprsOf, Expr.eval, cellAt, Row.full, EDen.pure] using e
    rw [this]; rfl
  · have hm := hout.mem_iff.1 hm
    refine ⟨hk o hm, fun r hr e => ?_⟩
    have := (hl o hm).2 r (hs.mem_iff.2 hr)
    obtain ⟨a, b, c, rfl⟩ := width o (hk o hm)
    obtain ⟨a', b', c', rfl⟩ := width r hr
    cases e
    simpa [rowOf, exprsOf, Expr.eval, cellAt, Row.full, EDen.pure, keysLe, keyLe] using this rfl

/-! ## The status of the kept row is not determined -/

/-- A world without external calls. -/
def world : RunWorld := ⟨fun _ => .ofDay 0 (by decide), .plain, fun _ _ _ => .error .external, fun _ => .plain⟩
/-- Two versions of order 1 with the same date. -/
def tied : Database := fun n => if n = "orders" then
  some [[Value.int 1, some (.date 5), some (.str "new")], [Value.int 1, some (.date 5), some (.str "paid")]] else none
def back : Shuffle Row := { run := List.reverse, perm := List.reverse_perm }
/-- The window sees the rows in the other order. -/
def other : Choice := .node {} fun _ => .node {} fun _ => .node { order := fun _ => back } fun _ => .plain

/-- 題名: 更新日が同じ版が 2 つあるとき、残る版の状態は 1 つに決まらない

**ORDER BY that leaves a tie does not decide.** For this table the status "new" may be kept
in one run and "paid" in another. -/
theorem status_not_determined : ¬ Closure.Goal decls (fun _ => []) nodes "latest" (fun _ db => db = tied)
    fun _ _ out => out = [[Value.int 1, some (.date 5), some (.str "new")]] := by
  refine Closure.Goal.refuted world tied (fun _ => { choice := other }) (fun _ => nofun) (fun n ts h => ?_)
    (fun _ _ _ i hi => nomatch hi) rfl (by decide) (.inr (by decide))
  simp only [decls] at h
  split at h <;> cases h
  rename_i e; subst e
  exact ⟨_, rfl, by decide⟩

end Flowtract.GoogleSql.Core.Cases.Dedup

import Flowtract.Catalog
import Flowtract.GoogleSql.Core.Groups

/-!
# Flowtract.Catalog.Named — the kind of a change that is shown is the kind that is there, and each is shown once

`itemChanges_nil`, `partChanges_nil` and `purposeChanges_nil` say that something is named when something differs. Here: what is named
differs, and what differs is named by its kind; and a list shows nothing twice.
-/

namespace Flowtract.Catalog

private theorem named {α : Type} [DecidableEq α] {p : Prop} [Decidable p] {a b : α} : (a ∈ if p then [] else [b]) ↔ ¬ p ∧ a = b := by
  split <;> simp_all

/-- 題名: 要件の違いとして挙がる種類は、どれも、実際に違うものであり、違うものは、どれもその種類で挙がる

前提の違いとその書き方だけの違い、命題の割り当ての違いは、それぞれの定義（`premisesDiffer`、`sameStatements`）による。

変数:
* `o` — 古い方の要件
* `n` — 新しい方の要件 -/
theorem itemChanges_named (o n : GeneralItem) :
    (.title ∈ itemChanges o n ↔ o.title ≠ n.title) ∧ (.category ∈ itemChanges o n ↔ o.category ≠ n.category) ∧
    (.purpose ∈ itemChanges o n ↔ o.purpose ≠ n.purpose) ∧ (.subject ∈ itemChanges o n ↔ o.subject ≠ n.subject) ∧
    (.attributes ∈ itemChanges o n ↔ o.attributes ≠ n.attributes) ∧ (.notes ∈ itemChanges o n ↔ o.notes ≠ n.notes) ∧
    (.guarantees ∈ itemChanges o n ↔ o.parts.map (fun p => (p.title, p.about, p.description)) ≠ n.parts.map fun p => (p.title, p.about, p.description)) ∧
    (.statements ∈ itemChanges o n ↔ ¬ sameStatements o n) ∧ (.description ∈ itemChanges o n ↔ o.description ≠ n.description) ∧
    (.premises ∈ itemChanges o n ↔ premisesDiffer o n = true) ∧
    (.premisePlacement ∈ itemChanges o n → premisesDiffer o n = false ∧ sameStatements o n) ∧
    (.unread ∈ itemChanges o n ↔ o.missing ≠ n.missing) := by
  have hp : ∀ c, (c ∈ if premisesDiffer o n then [ItemChange.premises]
      else if sameStatements o n ∧ ¬ (o.premises = n.premises ∧ o.commonPremises = n.commonPremises ∧
        o.parts.map (fun p => (p.statements, p.propositions)) = n.parts.map (fun p => (p.statements, p.propositions))) then [.premisePlacement]
      else []) → c = .premises ∧ premisesDiffer o n = true ∨ c = .premisePlacement ∧ premisesDiffer o n = false ∧ sameStatements o n := by
    intro c hc
    split at hc
    · rename_i h; exact .inl ⟨List.mem_singleton.1 hc, h⟩
    · rename_i h
      split at hc
      · rename_i h2; exact .inr ⟨List.mem_singleton.1 hc, by simpa using h, h2.1⟩
      · cases hc
  have hp' : ∀ c, c ≠ .premises → c ≠ .premisePlacement → ¬ (c ∈ if premisesDiffer o n then [ItemChange.premises]
      else if sameStatements o n ∧ ¬ (o.premises = n.premises ∧ o.commonPremises = n.commonPremises ∧
        o.parts.map (fun p => (p.statements, p.propositions)) = n.parts.map (fun p => (p.statements, p.propositions))) then [.premisePlacement]
      else []) := fun c h1 h2 h => (hp c h).elim (fun x => h1 x.1) fun x => h2 x.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_10 =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [itemChanges, List.mem_append, named, reduceCtorEq, and_false, false_or, or_false] at h
      exact (hp _ h).elim (·.2) fun x => by cases x.1
    · simp [itemChanges, h]
  case refine_11 =>
    intro h
    simp only [itemChanges, List.mem_append, named, reduceCtorEq, and_false, false_or, or_false] at h
    exact (hp _ h).elim (fun x => by cases x.1) (·.2)
  all_goals simp only [itemChanges, List.mem_append, named, reduceCtorEq, and_false, and_true, false_or, or_false, ne_eq, not_false_eq_true, hp']

/-- 題名: 条件の違いとして挙がる種類は、どれも、実際に違うものである。挙げている命題が同じなら、命題だけに置く前提の違いも必ず挙がる

命題も同時に変わっているときは、条件の違いとしては命題の違いだけを挙げる。前提の違いは、要件の違いとして名指す（`premise_change_named`）。

変数:
* `o` — 古い方の条件
* `n` — 新しい方の、同じ題名の条件 -/
theorem partChanges_named (o n : Part) :
    (.about ∈ partChanges o n ↔ ¬ (o.about = n.about ∧ o.description = n.description)) ∧
    (.premises ∈ partChanges o n ↔ o.propositions.map (·.core) = n.propositions.map (·.core) ∧
      o.propositions.map (fun p => (p.core, p.assumptions)) ≠ n.propositions.map fun p => (p.core, p.assumptions)) ∧
    (.formalized ∈ partChanges o n ↔ o.statements = [] ∧ n.statements ≠ []) ∧
    (.unformalized ∈ partChanges o n ↔ o.statements ≠ [] ∧ n.statements = []) ∧
    (.statements ∈ partChanges o n ↔ (o.statements = n.statements ∧ o.propositions.map (·.core) ≠ n.propositions.map (·.core)) ∨
      (o.statements ≠ n.statements ∧ o.statements ≠ [] ∧ n.statements ≠ [])) := by
  unfold partChanges
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> by_cases h1 : o.statements = n.statements <;> by_cases h2 : o.statements = [] <;>
    by_cases h3 : n.statements = [] <;>
    simp only [List.mem_append, named, h1, h2, h3, ite_true, ite_false, reduceCtorEq, and_false, false_or, or_false, not_or, ne_eq,
      List.mem_singleton] <;> grind

/-- 題名: 目的・目標・手段の違いとして挙がる種類は、どれも、実際に違うものであり、違うものは、どれもその種類で挙がる

変数:
* `o` — 古い方の項目
* `n` — 新しい方の、同じ識別子の項目 -/
theorem purposeChanges_named (o n : Purpose) :
    (.kind ∈ purposeChanges o n ↔ o.kind ≠ n.kind) ∧ (.title ∈ purposeChanges o n ↔ o.title ≠ n.title) ∧
    (.about ∈ purposeChanges o n ↔ ¬ (o.about = n.about ∧ o.description = n.description)) ∧
    (.parent ∈ purposeChanges o n ↔ o.parent ≠ n.parent) ∧ (.requirements ∈ purposeChanges o n ↔ o.requirements ≠ n.requirements) ∧
    (.targets ∈ purposeChanges o n ↔ o.targets ≠ n.targets) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [purposeChanges, List.mem_append, named, reduceCtorEq, and_false, and_true, false_or, or_false, ne_eq]

/-- 題名: 形式命題のあった条件が無くなるか、形式命題だけを失えば、その条件が、条件の違いの一覧に、削除または「形式命題が無くなった」として挙がる

変数:
* `o` — 古い方の要件
* `n` — 新しい方の要件
* `q` — 古い方の、形式命題を持つ条件 -/
theorem lost_condition_listed (o n : GeneralItem) (q : Part) (hq : q ∈ o.parts) (hs : q.statements ≠ []) :
    (∃ p ∈ n.parts, p.title = q.title ∧ p.statements ≠ []) ∨ q ∈ (conditionDelta o n).removed ∨
      ∃ p, (q, p, partChanges q p) ∈ (conditionDelta o n).changed ∧ .unformalized ∈ partChanges q p := by
  rcases (conditionDelta_covers o n).2 q hq with h | h | ⟨p, hpn, ht, hc⟩
  · exact .inl ⟨q, h, rfl, hs⟩
  · exact .inr (.inl h)
  · by_cases hp : p.statements = []
    · exact .inr (.inr ⟨p, hc, (partChanges_named q p).2.2.2.1.2 ⟨hs, hp⟩⟩)
    · exact .inl ⟨p, hpn, ht.symm, hp⟩

private theorem filterMap_keys {α β κ : Type} (f : α → Option β) (key : β → κ) (key' : α → κ) (h : ∀ a b, f a = some b → key b = key' a) :
    ∀ l : List α, ((l.filterMap f).map key).Sublist (l.map key')
  | [] => .slnil
  | a :: l => by
    cases hf : f a with
    | none => rw [List.filterMap_cons_none hf]; exact (filterMap_keys f key key' h l).cons _
    | some b => rw [List.filterMap_cons_some hf, List.map_cons, List.map_cons, h a b hf]; exact (filterMap_keys f key key' h l).cons_cons _

/-- 題名: 両方の集合にある要件の違いの一覧に、同じ要件の行は 2 つ無い

新しい方の集合に、同じキー（最終テーブルと識別子）の要件が 2 つ無いときの性質である。

変数:
* `old`、`new` — 比べる 2 つのプロジェクト
* `so`、`sn` — 入力テーブルの宣言
* `co`、`cn` — 契約の宣言
* `d` — 参照する宣言についての判定を持つ比較の結果 -/
theorem reviewList_once (old new : Project) (so sn : Schema.Declared) (co cn : DeclaredContracts.Declared) (d : Diff)
    (h : (new.general.map (·.key)).Nodup) : ((reviewList old new so sn co cn d).map (·.new.key)).Nodup := by
  have h1 : ((reviewList old new so sn co cn d).map (·.new.key)).Sublist ((commonItems old.general new.general).map (·.2.key)) := by
    refine filterMap_keys _ _ _ (fun a b hb => ?_) _
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hb; rfl
  refine List.Nodup.sublist h1 ?_
  have h2 : ((commonItems old.general new.general).map (·.2.key)).Sublist
      ((new.general.filter old.general.contains ++ new.general.filter fun x => !old.general.contains x).map (·.key)) := by
    simp only [commonItems, List.map_append, List.map_map]
    refine List.Sublist.append (List.Sublist.refl _) ?_
    refine filterMap_keys _ _ _ (fun a b hb => ?_) _
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hb; rfl
  exact ((List.filter_append_perm _ _).map _).symm.nodup h |>.sublist h2

end Flowtract.Catalog

namespace Flowtract.Schema

/-- 題名: 宣言の比較が挙げるテーブルに、同じ名前は 2 つ無い

変数:
* `old`、`new` — 比べる 2 つの宣言
* `ts` — 挙がったテーブルの一覧 -/
theorem compare_once (old new : Declared) (ts : List TableChange) (h : compare old new = .compared ts) : (ts.map (·.table)).Nodup := by
  unfold compare at h
  split at h
  · cases h
  · cases h
    rw [List.map_map]
    have key : ∀ (l : List String) (f : String → Option (String × List Table × List Table)), (∀ k x, f k = some x → x.1 = k) → l.Nodup →
        ((l.filterMap f).map (·.1)).Nodup := by
      intro l f hf hn
      induction l with
      | nil => exact .nil
      | cons k l ih =>
        have hn' := List.nodup_cons.1 hn
        cases hk : f k with
        | none => rw [List.filterMap_cons_none hk]; exact ih hn'.2
        | some x =>
          rw [List.filterMap_cons_some hk, List.map_cons, hf k x hk]
          refine List.nodup_cons.2 ⟨fun hm => hn'.1 ?_, ih hn'.2⟩
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
          obtain ⟨k', hk', hy'⟩ := List.mem_filterMap.1 hy
          rw [hf k' y hy']; exact hk'
    refine key _ _ (fun k x hx => ?_) (GoogleSql.Core.nodup_eraseDups _ _ (Nat.le_refl _))
    dsimp only at hx
    split at hx
    · cases hx
    · cases hx; rfl

end Flowtract.Schema

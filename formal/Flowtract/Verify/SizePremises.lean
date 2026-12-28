import Flowtract.Translate.Evaluations
import Flowtract.Verify.InputPremises

/-!
# Flowtract.Verify.SizePremises — the sentences on sizes and the hypotheses of the goals are about the same places

A goal speaks about runs in which no size exceeds INT64 (`Model.Fits`). `fits_iff_listed`: this hypothesis is, for every run, the
conjunction over the premises that the translation lists, so that no hypothesis on a size is without a printed sentence. `size_named`: the
sentence of a kind names every function whose size it is about; there is no operation that measures and that its sentence leaves out.
-/

namespace Flowtract.Verify

open GoogleSql.Core (RunWorld Database Step SizeKind Closure Fn AggFn PosFn WinFn Stages)
open Translate (Delivered aggName winName sizeAsk)

/-- 題名: 証明目標が仮定する「大きさが INT64 に収まること」は、変換が挙げる容量の前提のすべてと、どの実行についても過不足なく同じである

**No goal has a hypothesis on a size that is not listed, and none is listed that is no hypothesis of a goal.** The premise of a kind that a case does not measure holds by itself.

変数:
* `T` — 渡された変換
* `ts` — 要件の文だけが名前を挙げるテーブル
* `all` — 契約の一覧
* `p` — 場合
* `E` — 環境と、外部の処理の答え
* `db` — 入力データベース
* `st` — 実行の選択 -/
theorem fits_iff_listed {T : Delivered} {ts : List Schema.Table} {all : List GoogleSql.Core.Contract} (hw : (modelOf T ts).WellTyped all) (p : Case) (E : RunWorld)
    (db : Database) (st : Nat → Step) :
    ((modelOf T ts).at p).Fits E db st ↔ ∀ x ∈ T.premises, Closure.SizeFits E ((modelOf T ts).at p).nodes ((modelOf T ts).at p).target db st x.1 := by
  constructor
  · intro h x _
    by_cases hx : x.1 ∈ Closure.sizes ((modelOf T ts).at p).nodes ((modelOf T ts).at p).target
    · exact h _ hx
    · exact Closure.sizeFits_of_not_mem hx
  · intro h k hk
    have h1 : k ∈ T.premises.map (·.1) := by
      rw [Delivered.premises_kinds]
      exact Stages.sizes_all hw.nodes (p := p) ((modelOf T ts).nodes.final T.target) T.target (fun e => by simp [Stages.final, e]) k hk
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
    exact h x hx

/-- 意味: 種類 `k` の容量の前提の文が、英語でも日本語でも、`name` を含むこと。 -/
def NamedIn (k : SizeKind) (name : String) : Prop :=
  (∃ a b, (sizeAsk k).en = a ++ name ++ b) ∧ ∃ a b, (sizeAsk k).ja = a ++ name ++ b

private theorem join_mem {x : String} : ∀ {l : List String}, x ∈ l → ∃ a b, String.join l = a ++ x ++ b := by
  have cons : ∀ (y : String) l, String.join (y :: l) = y ++ String.join l := fun y l => by simp [String.join_cons]
  intro l h
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨"", String.join l, by simp⟩
    · obtain ⟨a, b, e⟩ := ih h
      exact ⟨y ++ a, b, by rw [e]; simp only [String.append_assoc]⟩

/-- The names are parts that the sentence is joined of. -/
private theorem named {k : SizeKind} {n : String} (h : n ∈ (Translate.sizeParts k).1 ∧ n ∈ (Translate.sizeParts k).2) : NamedIn k n := by
  obtain ⟨a, b, e⟩ := join_mem h.1
  obtain ⟨c, d, f⟩ := join_mem h.2
  exact ⟨⟨a, b ++ Translate.everywhere.1, by simp only [sizeAsk, Translate.capacityAsk, e, String.append_assoc]⟩,
    ⟨c, d ++ Translate.everywhere.2, by simp only [sizeAsk, Translate.capacityAsk, f, String.append_assoc]⟩⟩

private theorem fn_named {f : Fn} {k : SizeKind} (h : f.measures = some k) : NamedIn k (GoogleSql.Tree.fnText f) := by
  cases f with
  | length => cases h; exact named (by decide +kernel)
  | lib f =>
    cases f with
    | text f => cases f <;> first | (cases h; done) | (cases h; exact named (by decide +kernel))
    | number f => cases f <;> first | (cases h; done) | (cases h; exact named (by decide +kernel))
    | arr f => cases f <;> first | (cases h; done) | (cases h; exact named (by decide +kernel))
    | _ => cases h
  | _ => cases h

private theorem agg_named : ∀ {a : AggFn} {k : SizeKind}, k ∈ a.sizes → NamedIn k (aggName a)
  | .of m a, k, h => by
    have : k ∈ a.sizes := by
      cases a with
      | arrayAgg =>
        simp only [AggFn.sizes] at h
        split at h
        · cases h
        · exact h
      | _ => exact h
    exact agg_named (a := a) this
  | .countStar, _, h | .count, _, h | .countDistinct, _, h | .arrayAgg, _, h => by cases List.mem_singleton.1 h; exact named (by decide +kernel)
  | .arrayAggBy limit _, _, h => by
    simp only [AggFn.sizes] at h
    split at h
    · cases h
    · cases List.mem_singleton.1 h; exact named (n := "ARRAY_AGG") (by decide +kernel)
  | .lib f, _, h => by cases f <;> first | (cases h; done) | (cases List.mem_singleton.1 h; exact named (by decide +kernel))
  | .sum, _, h | .min, _, h | .max, _, h | .anyValue, _, h | .stringAgg .., _, h | .ext .., _, h => by cases h

/-- 題名: 大きさを測るどの関数も、その種類の前提の文に、SQL での名前で書かれている

**No operation measures a size that its sentence does not name**: the functions, the aggregates, the numberings, and the aggregates in a window. The sizes of a plan
are composed of these alone (`GoogleSql.Core.Rel.sizes`).

変数:
* `k` — 大きさの種類 -/
theorem size_named (k : SizeKind) :
    (∀ f : Fn, f.measures = some k → NamedIn k (GoogleSql.Tree.fnText f)) ∧ (∀ a : AggFn, k ∈ a.sizes → NamedIn k (aggName a)) ∧
      (∀ f : PosFn, k ∈ f.sizes → NamedIn k (GoogleSql.Tree.posText f)) ∧
      ∀ f : WinFn, k ∈ f.sizes → (∃ a, k ∈ a.sizes ∧ (f = .whole a ∨ ∃ b lo hi, f = .frame a b lo hi)) ∨ NamedIn k (GoogleSql.Tree.winText f) := by
  have pos : ∀ f : PosFn, k ∈ f.sizes → NamedIn k (GoogleSql.Tree.posText f) := fun f h => by
    cases f <;> first | (cases h; done) | (cases List.mem_singleton.1 h; exact named (by decide +kernel))
  refine ⟨fun _ => fn_named, fun _ => agg_named, pos, fun f h => ?_⟩
  cases f with
  | whole a => exact .inl ⟨a, h, .inl rfl⟩
  | frame a b lo hi => exact .inl ⟨a, h, .inr ⟨b, lo, hi, rfl⟩⟩
  | pos f => exact .inr (pos f h)
  | rowNumber => cases List.mem_singleton.1 h; exact .inr (named (by decide +kernel))
  | _ => cases h

/-- 題名: 検証の報告と変換の答えは、証明目標が大きさについて仮定することのすべてを、その種類の文で挙げる

**Every hypothesis on a size is printed with its sentence.** If the listed sentences hold of a run, the hypothesis of the goal holds of it; the report lists each with its text, and so
does the answer of the conversion (`Delivered.toJson` writes the same list).

変数:
* `i` — 検証の実行への入力
* `r` — 検証の報告の内容
* `all` — 契約の一覧
* `p` — 場合 -/
theorem sizes_printed (i : Input) (r : Report) {all : List GoogleSql.Core.Contract} (hw : i.model.WellTyped all) (p : Case) :
    ∃ l, itemsJson i r .outsidePremises = .arr l ∧
      (∀ x ∈ i.translation.premises, ∃ j ∈ l, j = (PrintedPremise.environment x.1 x.2).toJson ∧ j.getStr? "text" = some (Translate.sizeStatement x.1)) ∧
      ∀ E db st, (∀ x ∈ i.translation.premises, Closure.SizeFits E (i.model.at p).nodes (i.model.at p).target db st x.1) → (i.model.at p).Fits E db st := by
  obtain ⟨l, h1, -, h2, -⟩ := declared_listed i r
  exact ⟨l, h1, fun x hx => ⟨_, h2 x hx, rfl, rfl⟩, fun E db st h => (fits_iff_listed hw p E db st).2 h⟩

end Flowtract.Verify

import Flowtract.Translate.Delivered
import Flowtract.GoogleSql.Core.Dropped
import Flowtract.GoogleSql.Core.Nodes

/-!
# Flowtract.Translate.Dropped — the premise about aggregates and the rows a query drops

A proof of normal execution covers a failure of an aggregate over the rows it is written over. No document and no source that was read names a plan that computes it over others, on rows a condition or a join drops, and a plan without a ground is not modelled (`Core.uncountedErrors`).
No page excludes one either: every translation in which one is conceivable says so, with the nodes (`droppedNodes`, `Translate.step_dropped`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Rel ViewFolds)

/-- 意味: `droppedPremise` が、外部で確認するよう求めること。 -/
def droppedAsks : List Ask :=
  [
    { en := "BigQuery reports no error of an aggregate function, a window function or an external table function that comes only from rows, or pairs of rows, that a condition, a join, a DISTINCT, a LIMIT or an external function called for each row leaves out, from rows that DISTINCT, HAVING MAX, HAVING MIN, IGNORE NULLS or LIMIT inside the call or its frame leaves out, from a NULL that an outer join puts beside a row that has a partner, from a value that a subquery does not have for the row, from a value that an aggregate or window function below it does not have for all the rows it is given, or from the rows of several groups of GROUP BY, of several partitions of PARTITION BY, or of a subquery for several rows around it, taken together."
      ja := "BigQuery は、集約関数、窓関数、外部の表関数の失敗のうち、次のものを報告しない。条件、結合、DISTINCT、LIMIT、行ごとに呼び出す外部の関数が除く行（か行の組）だけから生じるもの。呼び出しの中の DISTINCT、HAVING MAX、HAVING MIN、IGNORE NULLS、LIMIT か、窓関数の範囲（ROWS など）が除く行だけから生じるもの。外部結合が、相手のある行に NULL を補ったときだけに生じるもの。副問い合わせの、その行についてのものでない値だけから生じるもの。下で計算した集約関数や窓関数の、渡された行のすべてから計算したものでない値だけから生じるもの。GROUP BY の複数のグループ、PARTITION BY の複数の区画、または、外側の複数の行についてのサブクエリの行を、まとめて計算したときだけに生じるもの。"
      more := "This matters only where a function that can fail is given a part of the rows, and would fail on more of them; the sentence stands for every SQL that calls such a function. An example is a sum that overflows only if rows are added that it is not written over. The formal model does not have such an error, because no document and no source that was read names a way of running a query that computes the sum so. No page excludes it either, so a proof of normal execution says nothing about it, and it is stated here. In addition, no such failure was seen in 16 statements with SUM over INT64 that try it, run five times or more each on 2026-12-28; this is no proof, and external functions, other aggregate functions than SUM and values of an aggregate below were not tried. A sum of numbers far from the limits of its type cannot fail in this way."
      moreJa := "これが関わるのは、失敗しうる関数に行の一部だけが渡り、もっと多くの行なら失敗するときだけである。この文は、そうした関数を呼ぶどの SQL にも付ける。例えば、足すと書かれていない行も足したときだけあふれる合計。そのように計算する実行のしかたを、読んだ文書とソースのどれも挙げていないので、形式モデルにはこの失敗が無い。起こらないと述べるページも無い。正常な実行の証明は、この失敗について何も述べないので、ここに挙げる。補助として、これを試した、INT64 の SUM を使う 16 の文を、2026-12-28 に 5 回以上ずつ実行し、この失敗は無かった。証明ではない。外部の関数、SUM のほかの集約関数、下で計算した集約関数の値は、試していない。型の限界からずっと離れた数の合計では、起こりえない。" } ]

/-- 意味: 形式モデルの数えない、集約関数か窓関数の失敗が考えられるときの、外部で確認する前提の文。 -/
def droppedPremise : String := Ask.full droppedAsks

/-- 意味: 失敗しうる集約関数か窓関数か外部の表関数が、行を落としうるか、サブクエリの値か一部の行だけからの値を足す計画の上に立つか、行を除く指定か範囲の付いた呼び出しであるノードの名前。`ms` は、前のビューについて分かっていること。ビューは、どれも 1 回だけ見る。 -/
def droppedNodes : ViewFolds → GoogleSql.Core.Stages → List String
  | _, [] => []
  | ms, (n, x) :: es => (if (Delivered.plansOf x).any fun q => (q.foldedBy ms).folds then [n] else []) ++ match x with
    | .view q _ | .cached q _ => droppedNodes ((n, q.foldedBy ms) :: ms) es
    | _ => droppedNodes ms es

/-- 題名: 形式モデルの数えない失敗が考えられる問い合わせを、どれかの場合に実行するノードは、どれも、報告が挙げる名前に入る

変数:
* `p` — 実行の場合（どのテーブルが先に在るか、どれを全件更新するか）
* `q` — その場合の、ノードの問い合わせの 1 つ
* `es` — パイプラインの処理の並び
* `vs`、`ms` — その前に開けるビューと、それについて分かっていること
* `c₁`、`c₂` — その場合に実行するもののうち、この問い合わせの前と後
* `m`、`y` — この問い合わせの結果のテーブルの名前と、そのノード -/
theorem droppedNodes_mem {p : String → GoogleSql.Core.Branch} {q : Rel} : ∀ {es : GoogleSql.Core.Stages} {vs : GoogleSql.Core.Views} {ms : ViewFolds} {c₁ c₂ : GoogleSql.Core.Closure} {m : String} {y : GoogleSql.Core.Node},
    vs.FoldAs ms → GoogleSql.Core.Stages.closure es p = c₁ ++ (m, y) :: c₂ → ((∃ ts, y = .result q ts) ∨ ∃ ts, y = .view q ts) → ((GoogleSql.Core.Closure.views vs c₁).plan q).Uncounted →
      ∃ x ∈ es, (m, y) ∈ x.2.closure x.1 (p x.1) ∧ x.1 ∈ droppedNodes ms es
  | [], _, _, c₁, _, _, _, _, e, _, _ => by cases c₁ <;> cases e
  | (n, x) :: es, vs, ms, c₁, c₂, m, y, h, e, hy, hq => by
    have app : ∀ (a b : GoogleSql.Core.Closure) (vs : GoogleSql.Core.Views), GoogleSql.Core.Closure.views vs (a ++ b) = GoogleSql.Core.Closure.views (GoogleSql.Core.Closure.views vs a) b := by
      intro a
      induction a with
      | nil => exact fun _ _ => rfl
      | cons z a ih => obtain ⟨k, _ | _⟩ := z <;> exact fun b vs => ih b _
    have later : ∀ c, GoogleSql.Core.Stages.closure es p = c ++ (m, y) :: c₂ → c₁ = x.closure n (p n) ++ c →
        ∃ z ∈ (n, x) :: es, (m, y) ∈ z.2.closure z.1 (p z.1) ∧ z.1 ∈ droppedNodes ms ((n, x) :: es) := by
      intro c he hc
      rw [hc, app, x.closure_views] at hq
      have : ∃ ms', (x.views n vs).FoldAs ms' ∧ ∀ k ∈ droppedNodes ms' es, k ∈ droppedNodes ms ((n, x) :: es) := by
        cases x with
        | view r _ | cached r _ => exact ⟨_, h.cons n r, fun _ hk => List.mem_append_right _ hk⟩
        | _ => exact ⟨_, h, fun _ hk => List.mem_append_right _ hk⟩
      obtain ⟨ms', h', up⟩ := this
      obtain ⟨z, hz, hm, hn⟩ := droppedNodes_mem h' he hy hq
      exact ⟨z, List.mem_cons_of_mem _ hz, hm, up _ hn⟩
    rw [GoogleSql.Core.Stages.closure_cons] at e
    rcases List.append_eq_append_iff.1 e with ⟨c, hc, he⟩ | ⟨c, hc, he⟩
    · exact later c he hc
    · match c, hc, he with
      | [], hc, he => exact later [] he.symm (by simpa using hc.symm)
      | z :: c, hc, he =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        have hm : (m, y) ∈ x.closure n (p n) := hc ▸ List.mem_append_right _ List.mem_cons_self
        refine ⟨(n, x), List.mem_cons_self, hm, List.mem_append_left _ ?_⟩
        have hv : q ∈ Delivered.plansOf x ∧ GoogleSql.Core.Closure.views vs c₁ = vs := by
          have seg : ∀ (l : GoogleSql.Core.Segment) (a b : GoogleSql.Core.Closure), l.closure = a ++ (m, y) :: b → q ∈ l.map (·.2.rel) ∧ GoogleSql.Core.Closure.views vs a = vs := by
            intro l
            induction l with
            | nil => intro a b h; cases a <;> cases h
            | cons w l ih =>
              intro a b h
              cases a with
              | nil =>
                obtain ⟨h1, -⟩ := List.cons.inj h
                obtain ⟨-, rfl⟩ := Prod.mk.inj h1
                rcases hy with ⟨ts, h⟩ | ⟨ts, h⟩ <;> cases h
                exact ⟨List.mem_cons_self, rfl⟩
              | cons u a =>
                obtain ⟨rfl, h2⟩ := List.cons.inj h
                exact ⟨List.mem_cons_of_mem _ (ih a b h2).1, (ih a b h2).2⟩
          have one : ∀ (k : String) (z : GoogleSql.Core.Node), [(k, z)] = c₁ ++ (m, y) :: c → c₁ = [] ∧ z = y := by
            intro k z h
            cases c₁ with
            | nil => exact ⟨rfl, congrArg Prod.snd (List.cons.inj h).1⟩
            | cons a l => exact absurd (List.cons.inj h).2 (by simp)
          cases x with
          | result r d | view r d =>
            obtain ⟨rfl, rfl⟩ := one _ _ hc
            rcases hy with ⟨ts, h⟩ | ⟨ts, h⟩ <;> cases h
            exact ⟨List.mem_singleton.2 rfl, rfl⟩
          | cached r d =>
            cases c₁ with
            | nil =>
              obtain ⟨-, rfl⟩ := Prod.mk.inj (List.cons.inj hc).1
              rcases hy with ⟨ts, h⟩ | ⟨ts, h⟩ <;> cases h
              exact ⟨List.mem_singleton.2 rfl, rfl⟩
            | cons a l =>
              obtain ⟨rfl, h2⟩ := List.cons.inj hc
              cases l with
              | cons => exact absurd (List.cons.inj h2).2 (by simp)
              | nil =>
                obtain ⟨-, rfl⟩ := Prod.mk.inj (List.cons.inj h2).1
                rcases hy with ⟨ts, h⟩ | ⟨ts, h⟩ <;> cases h
                exact ⟨List.mem_singleton.2 rfl, rfl⟩
          | script l _ => exact seg l _ _ hc
          | kept u =>
            obtain ⟨h1, h2⟩ := seg _ _ _ hc
            refine ⟨?_, h2⟩
            show q ∈ u.every.map (·.2.rel)
            simp only [GoogleSql.Core.Update.every, List.map_append, List.mem_append]
            rcases u.segment_cases (p n) with e | ⟨-, e⟩ | ⟨s, hs, e⟩ | ⟨-, s, hs, e⟩ <;> rw [e] at h1
            · exact .inl (.inl (.inl h1))
            · exact .inl (.inl (.inr h1))
            · exact .inl (.inr (by simpa [hs] using h1))
            · exact .inr (by simpa [hs] using h1)
        rw [hv.2] at hq
        rw [ite_eq_left (List.any_eq_true.2 ⟨q, hv.1, by rw [GoogleSql.Core.Rel.foldedBy_eq h]; exact hq.folds⟩)]
        exact List.mem_singleton.2 rfl

end Flowtract.Translate

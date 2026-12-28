import Flowtract.Translate.Noted

/-!
# Flowtract.Translate.EvaluationsSound — where the premise on evaluations is not stated, none is assumed
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Rel ViewMarks Views Stages Stage World Database Decls Choice Site Row Table)
open Flowtract.GoogleSql

private abbrev none' : String → Bool := fun _ => false

private theorem marks_plan {vs : Views} {us : ViewMarks} (h : vs.Marked (Rel.loose none') us) :
    ∀ n, markOf us n = (((fun n => vs.lookup n) n).map (·.loose none')).getD (none' n) := fun n => by
  unfold markOf; rw [h n]

/-- Where no node is listed, no side of a join in the plan of any query is loose, the views it reads in their places. -/
theorem crossedIn_nil {n : String} {x : Stage} {post : Stages} : ∀ {pre : Stages} {vs : Views} {us : ViewMarks}, vs.Marked (Rel.loose none') us →
    (∀ m r, vs.lookup m = some r → r.crossed none' = false) → crossedIn us (pre ++ (n, x) :: post) = [] →
      ∀ q ∈ (runsOf x).flatten, ((viewsAfter vs pre).plan q).crossed none' = false
  | [], vs, us, hu, hv, h, q, hq => by
    simp only [List.nil_append, crossedIn, List.append_eq_nil_iff, ite_eq_right_iff, List.cons_ne_nil, imp_false, Bool.not_eq_true, List.any_eq_false] at h
    exact Rel.crossed_inline q (marks_plan hu) hv rfl (h.1 q hq)
  | (m, y) :: pre, vs, us, hu, hv, h, q, hq => by
    simp only [List.cons_append, crossedIn, List.append_eq_nil_iff, ite_eq_right_iff, List.cons_ne_nil, imp_false, Bool.not_eq_true, List.any_eq_false] at h
    obtain ⟨own, h⟩ := h
    have opened : ∀ p : Rel, p ∈ (runsOf y).flatten → ((m, p.loose (markOf us)) :: us |> fun us' => Views.Marked (Rel.loose none') ((m, vs.plan p) :: vs) us') ∧
        ∀ k r, List.lookup k ((m, vs.plan p) :: vs) = some r → r.crossed none' = false := fun p hp =>
      ⟨hu.cons m (Rel.loose_inline (marks_plan hu) p), fun k r hk => by
        simp only [List.lookup_cons] at hk
        split at hk
        · cases hk; exact Rel.crossed_inline p (marks_plan hu) hv rfl (own p hp)
        · exact hv k r hk⟩
    cases y with
    | view p _ | cached p _ =>
      have ho := opened p (by simp [runsOf])
      exact crossedIn_nil (pre := pre) ho.1 ho.2 h q hq
    | result | script | update => exact crossedIn_nil (pre := pre) hu hv h q hq

/-- 題名: 結合の片側を何度も計算し直さないという前提が示されなければ、渡された変換のどの結合でも、片側を計算し直しても、順序のほかは同じ行になる

モデルは、結合の両側を 1 回ずつ計算する。BigQuery の文書は、外側の行に依らない副問い合わせが、クエリの計画によって行ごとに計算し直されうると述べる。前提が 1 つも示されない
変換では、どの文の、ビューを開き、条件を下の場所に置いた、実際に計算する計画でも、結合のどの側も、エンジンの選択が違っても同じ行になる。だから、計算し直すかどうかは結果に影響しない。その列を読まない配列の `UNNEST` の相手と、計算し直すと別の行に
なりうるサブクエリを行ごとに計算するもとの問い合わせも、片側と数える（`Rel.sides`）。

述べていないこと: 式の中のサブクエリ（モデルが、もともと、外側の行ごとに別の選択を許す）。片側の評価が失敗しうるとき。前提が示されたときに、行が実際に違いうること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `pre`、`post` — ノードの前と後の処理の並び
* `n`、`x` — ノードの名前と処理
* `q` — そのノードの文の問い合わせ
* `r` — 計画の中の、結合の片側
* `D`、`os`、`ts` — `r` の型を決める宣言と、外側の行の型と、`r` の行の型
* `w`、`db` — 文を実行する環境と、読むテーブルの内容
* `ch`、`ch'` — 2 回の評価での、エンジンの選択
* `s`、`s'` — 2 回の評価の場所
* `o` — 外側の行 -/
theorem step_evaluated_once {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}
    (h : step sha i = .done format toFile d) (hn : ∀ n, (n, evaluationsPremise) ∉ d.statementPremises) :
    ∀ pre n x post, d.stages = pre ++ (n, x) :: post → ∀ q ∈ (runsOf x).flatten, ∀ r ∈ (((viewsAfter [] pre).plan q).push []).sides,
      ∀ {D : GoogleSql.Core.Decls} {w : World} {db : Database} {os ts : List GoogleSql.Core.SqlType}, w.Conforms D.contracts → D.Given db → r.type? D os = some ts →
        ∀ (ch ch' : Choice) (s s' : Site) (o : Row), GoogleSql.Core.CellsTyped o.full os → (r.den w db ch s o.full).errs = [] → (r.den w db ch' s' o.full).errs = [] →
          (r.den w db ch s o.full).rows.Perm (r.den w db ch' s' o.full).rows := by
  obtain ⟨f, p, cs, -, ⟨_, _, rfl⟩, -, hnames, -, -, -⟩ := run_assembled (step_done h)
  intro pre n x post he q hq r hr D w db os ts hw hdb ht ch ch' s s' o ho e1 e2
  have hs : (assembled sha i f p cs).stages = cs.map fun x => (x.name, x.stage) := assembled_stages hnames
  have none_ : crossedIn [] (pre ++ (n, x) :: post) = [] := by
    rw [← he]
    refine (congrArg (crossedIn []) hs).trans ?_
    refine List.eq_nil_iff_forall_not_mem.2 fun m hm => hn m ?_
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.2 ⟨m, hm, rfl⟩))))))
  have hc := crossedIn_nil (vs := []) (us := []) .nil (fun _ _ h => nomatch h) none_ q hq
  exact Rel.steady_rows hw hdb r (Rel.crossed_sides ((Rel.push_crossed _ _).trans hc) r hr) ht ch ch' s s' o ho e1 e2

end Flowtract.Translate

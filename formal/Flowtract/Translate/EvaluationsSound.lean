import Flowtract.GoogleSql.Core.ReadSeveral
import Flowtract.Translate.Noted

/-!
# Flowtract.Translate.EvaluationsSound — where the premise on evaluations is not stated, none is assumed, and where it is, it names the places
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core (Rel ViewMarks Views Stages Stage World Database Decls Choice Site Row Table)
open Flowtract.GoogleSql

private abbrev none' : String → Bool := fun _ => false

private theorem marks_plan {vs : Views} {us : ViewMarks} (h : vs.Marked (Rel.loose none') us) :
    ∀ n, markOf us n = (((fun n => vs.lookup n) n).map (·.loose none')).getD (none' n) := fun n => by
  unfold markOf; rw [h n]

private theorem placesOf_nil {us : ViewMarks} {x : Stage} (h : placesOf us x = []) : ∀ q ∈ (runsOf x).flatten, q.crossed (markOf us) = false := fun q hq => by
  unfold Rel.crossed
  cases hm : q.met (markOf us) with
  | nil => rfl
  | cons y ys =>
    have : placeText (markOf us) y ∈ placesOf us x := List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨q, hq, by simp [hm]⟩)
    rw [h] at this; cases this

/-- Where no node is listed, no query of which several rows read one row is loose in the plan of any statement, the views it reads in their places. -/
theorem crossedIn_nil {n : String} {x : Stage} {post : Stages} : ∀ {pre : Stages} {vs : Views} {us : ViewMarks}, vs.Marked (Rel.loose none') us →
    (∀ m r, vs.lookup m = some r → r.crossed none' = false) → (∀ m r, vs.lookup m = some r → r.closed = true) →
      (∀ y ∈ pre, ∀ q cols, y.2 = .view q cols ∨ y.2 = .cached q cols → q.closed = true) → crossedIn us (pre ++ (n, x) :: post) = [] →
        ∀ q ∈ (runsOf x).flatten, ((viewsAfter vs pre).plan q).crossed none' = false
  | [], vs, us, hu, hv, hc, _, h, q, hq => by
    simp only [List.nil_append, crossedIn, List.append_eq_nil_iff, ite_eq_left_iff, List.cons_ne_nil, imp_false, Classical.not_not, List.isEmpty_iff] at h
    exact Rel.crossed_inline q (marks_plan hu) hv hc rfl (placesOf_nil h.1 q hq)
  | (m, y) :: pre, vs, us, hu, hv, hc, ha, h, q, hq => by
    simp only [List.cons_append, crossedIn, List.append_eq_nil_iff, ite_eq_left_iff, List.cons_ne_nil, imp_false, Classical.not_not, List.isEmpty_iff] at h
    obtain ⟨own, h⟩ := h
    have ha' := fun z hz => ha z (List.mem_cons_of_mem _ hz)
    have opened : ∀ p : Rel, p ∈ (runsOf y).flatten → p.closed = true → Views.Marked (Rel.loose none') ((m, vs.plan p) :: vs) ((m, p.loose (markOf us)) :: us) ∧
        ∀ k r, List.lookup k ((m, vs.plan p) :: vs) = some r → r.crossed none' = false ∧ r.closed = true := fun p hp hl =>
      ⟨hu.cons m (Rel.loose_inline (marks_plan hu) p), fun k r hk => by
        simp only [List.lookup_cons] at hk
        split at hk
        · cases hk; exact ⟨Rel.crossed_inline p (marks_plan hu) hv hc rfl (placesOf_nil own p hp), Rel.outers_inline p hc hl⟩
        · exact ⟨hv k r hk, hc k r hk⟩⟩
    cases y with
    | view p cols | cached p cols =>
      have ho := opened p (by simp [runsOf]) (ha _ List.mem_cons_self p cols (by simp))
      exact crossedIn_nil (pre := pre) ho.1 (fun k r hk => (ho.2 k r hk).1) (fun k r hk => (ho.2 k r hk).2) ha' h q hq
    | result | script | update => exact crossedIn_nil (pre := pre) hu hv hc ha' h q hq

/-- 意味: `pre` の処理の後の、ビューごとの、計算し直すと別の行になりうるかどうか。 -/
def marksAfter : ViewMarks → Stages → ViewMarks
  | us, [] => us
  | us, (n, x) :: es => marksAfter (marked us n x) es

theorem crossedIn_mem {n : String} {x : Stage} {post : Stages} : ∀ {pre : Stages} {us : ViewMarks}, placesOf (marksAfter us pre) x ≠ [] →
    (n, placesOf (marksAfter us pre) x) ∈ crossedIn us (pre ++ (n, x) :: post)
  | [], us, h => by
    simp only [marksAfter] at h
    simp [crossedIn, marksAfter, List.isEmpty_iff, h]
  | (m, y) :: pre, us, h => List.mem_append_right _ (crossedIn_mem (pre := pre) h)

private theorem premises_mem {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∀ x ∈ evaluationPremises d.stages, x ∈ d.statementPremises := by
  obtain ⟨f, p, cs, -, ⟨_, _, rfl⟩, -, hnames, -, -, -⟩ := run_assembled (step_done h)
  have hs : (assembled sha i f p cs).stages = cs.map fun x => (x.name, x.stage) := assembled_stages hnames
  intro x hx
  replace hx : x ∈ evaluationPremises (cs.map fun x => (x.name, x.stage)) := (congrArg (fun l => x ∈ evaluationPremises l) hs).mp hx
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ hx)))))

/-- 題名: 渡された変換が示す、1 回だけ計算するという前提は、いくつもの行に読まれ、計算し直すと別の行になりうる問い合わせのすべてを、ノードの名前とともに挙げる

挙げる文は、読まれ方（結合など）、行を変わりうるものにするもの、読むテーブルとビューからなる（`placeText`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `pre`、`post` — ノードの前と後の処理の並び
* `n`、`x` — ノードの名前と処理
* `q` — そのノードの文の問い合わせ
* `y` — その中の、いくつもの行に読まれる所と、読まれる問い合わせ -/
theorem step_evaluations_named {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∀ pre n x post, d.stages = pre ++ (n, x) :: post → ∀ q ∈ (runsOf x).flatten, ∀ y ∈ q.met (markOf (marksAfter [] pre)),
      ∃ ps, (n, evaluationsPremise ps) ∈ d.statementPremises ∧ placeText (markOf (marksAfter [] pre)) y ∈ ps := by
  intro pre n x post he q hq y hy
  have hp : placeText (markOf (marksAfter [] pre)) y ∈ placesOf (marksAfter [] pre) x :=
    List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨q, hq, List.mem_map.2 ⟨y, hy, rfl⟩⟩)
  refine ⟨_, premises_mem h _ (List.mem_map.2 ⟨(n, placesOf (marksAfter [] pre) x), ?_, rfl⟩), hp⟩
  rw [he]
  exact crossedIn_mem (List.ne_nil_of_mem hp)

private theorem views_alone {d : Delivered} (h : ∀ p, ∃ D vs, GoogleSql.Core.Closure.typed D vs (d.stages.closure p) = true) :
    ∀ y ∈ d.stages, ∀ q cols, y.2 = .view q cols ∨ y.2 = .cached q cols → q.closed = true := by
  intro y hy q cols e
  obtain ⟨D, vs, ht⟩ := h fun _ => ⟨false, false⟩
  refine GoogleSql.Core.Closure.typed_alone ht (y.1, .view q cols) (List.mem_flatMap.2 ⟨y, hy, ?_⟩) q (.inl ⟨cols, rfl⟩)
  rcases e with e | e <;> simp [e, GoogleSql.Core.Stage.closure]

/-- 題名: 1 回だけ計算するという前提が示されなければ、いくつもの行が同じ行を読むどの所でも、読まれる値は、何度計算しても同じか、読まれる行ごとに計算し直されている

モデルは、結合の両側を 1 回ずつ計算する。BigQuery の文書は、外側の行に依らない副問い合わせが、クエリの計画によって行ごとに計算し直されうると述べる。

渡された変換の、どの文の、実際に計算する計画（ビューを開き、条件を下の場所に置いたもの）の、どの演算 `p` についても、次のどちらかである。
* `p` の入力の行を、いくつもの行が、別のものと並べて読むことはない（`Rel.Once`）。
* 前提が 1 つも示されないなら、`p` の入力のどの行 `r` も、もとの問い合わせの行 `b` と、`r` だけのために計算したサブクエリの値からなり（`Rel.Made`）、`b` は、もとの問い合わせを、エンジンのほかの選択で計算し直しても、その結果の中にある。

演算の種類のすべてについて、既定の場合を置かずに述べる。

述べていないこと: 評価が失敗しうるとき。前提が示されたときに、行が実際に違いうること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `pre`、`post` — ノードの前と後の処理の並び
* `n`、`x` — ノードの名前と処理
* `q` — そのノードの文の問い合わせ
* `p` — その計画の中の演算。例: 結合
* `y` — `p` の入力と、その場所
* `D`、`os`、`ts` — 入力の型を決める宣言と、外側の行の型と、入力の行の型
* `w`、`db` — 文を実行する環境と、読むテーブルの内容
* `ch`、`s` — エンジンの選択と、計画の中の場所
* `o` — 外側の行
* `r` — 入力の行 -/
theorem step_read_again {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}
    (h : step sha i = .done format toFile d) (hn : ∀ n ps, (n, evaluationsPremise ps) ∉ d.statementPremises) :
    ∀ pre n x post, d.stages = pre ++ (n, x) :: post → ∀ q ∈ (runsOf x).flatten, ∀ p ∈ (((viewsAfter [] pre).plan q).push []).parts,
      ∀ {D : GoogleSql.Core.Decls} {w : World} {db : Database} {os : List GoogleSql.Core.SqlType}, w.Conforms D.contracts → D.Given db →
        ∀ (ch : Choice) (s : Site) (o : Row), GoogleSql.Core.CellsTyped o.full os → (p.den w db ch s o.full).ok = true → ¬ p.Once w db ch s o.full →
          ∀ y ∈ p.inputs s, ∀ ts, y.1.type? D os = some ts → (y.1.den w db (ch.kid y.2.1) y.2.2 o.full).errs = [] →
            ∀ r ∈ (y.1.den w db (ch.kid y.2.1) y.2.2 o.full).rows, ∃ b, y.1.Made w db o (ch.kid y.2.1) y.2.2 b r ∧
              ∀ ch' s', (y.1.base.den w db ch' s' o.full).errs = [] → b ∈ (y.1.base.den w db ch' s' o.full).rows := by
  intro pre n x post he q hq p hp D w db os hw hdb ch s o ho ok ha y hy ts ht e
  have none_ : crossedIn [] (pre ++ (n, x) :: post) = [] := by
    rw [← he]
    exact List.eq_nil_iff_forall_not_mem.2 fun m hm => hn m.1 m.2 (premises_mem h _ (List.mem_map.2 ⟨m, hm, rfl⟩))
  have hc := crossedIn_nil (vs := []) (us := []) .nil (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    (fun y hy => views_alone (fun p => ⟨_, _, ((step_checked h).typed.closure p).types⟩) y (he ▸ List.mem_append_left _ hy)) none_ q hq
  exact Rel.read_again (Rel.push_crossed _ _ hc) hp hw hdb ho ok ha hy ht e

end Flowtract.Translate

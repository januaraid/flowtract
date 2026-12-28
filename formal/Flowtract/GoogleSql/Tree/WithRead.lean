import Flowtract.GoogleSql.Tree.Plain
import Flowtract.GoogleSql.Tree.Progress
import Flowtract.GoogleSql.Tree.Script.Called

/-!
# Flowtract.GoogleSql.Tree.WithRead — a `WITH` expression that was converted

`withExpr_sound` has premises on the numbers of the columns, their types and their values. The conversion establishes them: it refuses a `WITH` written as a subquery whose types have
no values, or in which another column has the number of a variable (`withCheck`), and it hands to the subquery only columns that are there, each once (`handed`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err)

variable {M : Meaning} {x : Ctx} {o r : Asn}

/-- What the check of a `WITH` says. -/
theorem withCheck_ok {t : Ty} {vs : List (Col × Expr)} {e : Expr} {u : Unit} (h : withCheck t vs e = .ok u) :
    (∃ b, e.type = t ∧ Expr.direct vs e = some b) ∨ (withBody t vs e = withQuery t vs e ∧ AllValued (vs.map (·.1)) ∧ t.sql?.isSome = true ∧ ownNumbers vs e = true) := by
  unfold withCheck at h
  split at h
  · next b h1 =>
    split at h1
    · exact .inl ⟨b, by assumption, h1⟩
    · cases h1
  · next h1 =>
    simp only [bind_ok, bad_else] at h
    obtain ⟨s, h2, ts, h3, h4, -⟩ := h
    refine .inr ⟨by unfold withBody; rw [h1], fun c hc => ?_, by rw [sqlType_ok h2]; rfl, by simpa using h4⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hw
    obtain ⟨b, -, h5⟩ := Core.Each.get (mapM_ok h3) hi
    rw [sqlType_ok h5]; rfl

/-- What the check of a `WITH` at its place says. -/
theorem withPlaced_ok {cur : Slots} {t : Ty} {vs : List (Col × Expr)} {e : Expr} {u : Unit} (h : withPlaced cur t vs e = .ok u) :
    (vs.map (·.1.id)).Nodup ∧ (∀ c, some c ∈ cur → c.id ∉ vs.map (·.1.id)) ∧ withCheck t vs e = .ok u := by
  simp only [withPlaced, bad_else] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  exact ⟨h1.1, fun c hc => by simpa using h1.2 _ hc, h2⟩

/-- **A converted `WITH` loses no result.** `E` is what the rewriting of the queries in the expression is given (`Expr.plain`), which the conversion runs before.

題名: 変換が受け付けた式の `WITH` は、変数を順に計算する意味の結果を、すべて許す

変数の番号が、式の読むほかの列の番号と重なるものは、変換が断る。解析器がどう番号を付けるかは、仮定しない。

変数:
* `D`、`W`、`O`、`cur` — 変換が使う宣言、名前の付いた問い合わせ、外側の問い合わせの列、式の置かれた行の列
* `E` — 契約のある外部の処理
* `t` — 型
* `vs` — 変数と、その式
* `e` — 結果の式
* `o` — 外側の問い合わせの行
* `r` — 式の置かれた行
* `res` — 値かエラー -/
theorem withExpr_read {D : Decls} {W : Withs} {O : Outer} {cur : Slots} {E : List Extern} {t : Ty} {vs : List (Col × Expr)} {e : Expr} {y}
    (h : ((Expr.withExpr t vs e (withBody t vs e)).plain E).conv D W O cur = .ok y) (hr : Filled cur r) (hO : FilledOuter O o) {res : Except Err Value}
    (hv : With.Ev M x o r vs e res) : Expr.Ev M x o r (.withExpr t vs e (withBody t vs e)) res := by
  simp only [Expr.plain, Expr.conv, bind_ok] at h
  obtain ⟨_, h1, h⟩ := h
  rcases withCheck_ok (withPlaced_ok h1).2.2 with ⟨b, h2, h3⟩ | ⟨h2, hk, ht, hn⟩
  · exact withExpr_direct h2 h3 hv
  rw [h2] at h
  simp only [withQuery, Expr.plain] at h
  obtain ⟨e', hs'⟩ := y
  have key : ∃ r', handed O cur cur.length ((Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id))).eraseDups) = .ok r' := by
    rcases subquery_ok h with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨_, _, r', h3, -⟩
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact ⟨r', h3⟩
  obtain ⟨r', h3⟩ := key
  obtain ⟨p, h4, -⟩ := handed_run (k := 0) (types := []) hr hO h3
  have h5 : (((Expr.freeAll (vs.map (·.1.id)) (vs.map (·.2)) ++ e.free (vs.map (·.1.id))).eraseDups).map (·.1.id)).Nodup := by
    unfold handed at h3
    simp only [bad_else] at h3
    simpa [distinctIds, Function.comp_def] using h3.1
  have h6 := params_value h4 h5
  refine withExpr_sound hk ht hn (fun c hc => ?_) (fun c hc d hd he => ?_) hv
  · obtain ⟨v, -, h7⟩ := h6 c (List.mem_eraseDups.2 hc)
    rw [h7]; rfl
  · obtain ⟨v, h7, h8⟩ := h6 c (List.mem_eraseDups.2 hc)
    obtain ⟨u, h9, h10⟩ := h6 d (List.mem_eraseDups.2 hd)
    rw [h8, h10, ← h7, ← h9, he]

/-- **No failure of an argument is lost, and every argument has one value for all its uses.**

題名: 変換が受け付けた式の `WITH` では、変数の 1 つの計算が失敗しうるなら、結果の式がその変数を読まなくても、選ばれない分岐だけで読んでも、その失敗が許される結果に入る。変数がどれも計算できるなら、結果の式を、変数ごとに 1 つに決めた値の上で計算したものが、許される結果に入る

変数:
* `D`、`W`、`O`、`cur` — 変換が使う宣言、名前の付いた問い合わせ、外側の問い合わせの列、式の置かれた行の列
* `E` — 契約のある外部の処理
* `t` — 型
* `vs` — 変数と、その式
* `e` — 結果の式
* `o` — 外側の問い合わせの行
* `r` — 式の置かれた行 -/
theorem withExpr_arguments {D : Decls} {W : Withs} {O : Outer} {cur : Slots} {E : List Extern} {t : Ty} {vs : List (Col × Expr)} {e : Expr} {y}
    (h : ((Expr.withExpr t vs e (withBody t vs e)).plain E).conv D W O cur = .ok y) (hr : Filled cur r) (hO : FilledOuter O o) :
    (∀ pre a post r' er, vs = pre ++ a :: post → With.Bound M x o r pre r' → Expr.Ev M x o r' a.2 (.error er) →
      Expr.Ev M x o r (.withExpr t vs e (withBody t vs e)) (.error er)) ∧
    ∀ r' res, With.Bound M x o r vs r' → Expr.Ev M x o r' e res → Expr.Ev M x o r (.withExpr t vs e (withBody t vs e)) res := by
  refine ⟨fun pre a post r' er h' h1 h2 => withExpr_read h hr hO ?_, fun r' res h1 h2 => withExpr_read h hr hO (h1.gives h2)⟩
  rw [h']; exact h1.fails h2

end Flowtract.GoogleSql.Tree

import Flowtract.GoogleSql.Core.Closure

/-!
# Flowtract.GoogleSql.Core.Freedom — what an engine is free to do in a run

A premise about the capacity of the environment is about every permitted run (`Closure.SizeFits`, for all choices and answers). `Freedom` lists in which ways two
permitted runs can differ; the sentence of the premise says each of them (`Translate.freedomText`). That the list is complete is `Freedom.complete`: a new field of
the choices that belongs to no kind breaks the proof.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 許された 2 つの実行が違いうるところ。
* `order` — 文の部分を計算する順と所
* `dropped` — 条件や結合が落とす行のうち、まだ在るうちに計算に使う行と、その順
* `result` — 許された結果のうちのどれになるか（行を見る順と、値の定まらない関数の値）
* `external` — 外部の処理の答え -/
inductive Freedom where
  | order | dropped | result | external
  deriving DecidableEq, Repr

/-- 意味: 違いうるところのすべて。 -/
def Freedom.all : List Freedom := [.order, .dropped, .result, .external]

theorem Freedom.mem_all (k : Freedom) : k ∈ Freedom.all := by cases k <;> decide

/-- 意味: 1 つの演算でのエンジンの選択 `a` の、種類 `k` のところだけを、選択 `b` のものに替えたもの。 -/
def Local.take (k : Freedom) (b a : Local) : Local := match k with
  | .order => { a with place := b.place }
  | .dropped => { a with early := b.early, part := b.part, joined := b.joined }
  | .result => { a with order := b.order }
  | .external => a

/-- 意味: ノード 1 つの実行でのエンジンの選択のうち、保存した行の順を、種類 `result` のところとして替えたもの。 -/
def Step.take (k : Freedom) (b a : Step) : Step := match k with
  | .result => { a with stored := b.stored }
  | _ => a

/-- 意味: ノード 1 つの世界 `a` の、種類 `k` のところだけを、世界 `b` のものに替えたもの。 -/
def World.take (k : Freedom) (b a : World) : World := match k with
  | .external => { a with ext := b.ext }
  | _ => a

/-- 題名: エンジンが選べることと、外部の処理の答えは、どれも、挙げた種類のどれかに入る

**The list of freedoms is complete.** Any choice at an operator, any order of the stored rows and any world of the same moment is reached from any other by replacing, kind by
kind, what belongs to the kinds of the list.

変数:
* `a`、`b` — 1 つの演算での、2 つの選択
* `s`、`t` — ノード 1 つの実行での、演算ごとの選択が同じで、保存した行の順の違いうる、2 つの選択
* `v`、`w` — 同じ環境の、2 つの世界 -/
theorem Freedom.complete (a b : Local) (s t : Step) (hs : s.choice = t.choice) (v w : World) (hw : v.env = w.env) :
    Freedom.all.foldl (fun x k => Local.take k b x) a = b ∧ Freedom.all.foldl (fun x k => Step.take k t x) s = t ∧ Freedom.all.foldl (fun x k => World.take k w x) v = w := by
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨c, o⟩ := s; obtain ⟨c', o'⟩ := t; cases hs; rfl
  · obtain ⟨e, x⟩ := v; obtain ⟨e', x'⟩ := w; cases hw; rfl

end Flowtract.GoogleSql.Core

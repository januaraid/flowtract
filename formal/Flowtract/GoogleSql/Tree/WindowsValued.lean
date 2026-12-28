import Flowtract.GoogleSql.Tree.AgainOnce
import Flowtract.GoogleSql.Tree.KeyedWindows

/-!
# The columns by which the rows of a window are parted have a value

`Windows.Ev` states its meaning for rows that have a value in every column of PARTITION BY that is replaced by a text (`PartsValued`). A row without such a value is a row the scan below did not deliver a column for. Of a scan that is
converted this does not happen: each of its columns is a column of the plan (`Exact.converted`), and the reader refuses a window that reads a column its input does not have (`windowsApart`).
-/

namespace Flowtract.GoogleSql.Tree

open Core (Err Value World)

variable {M : Meaning} {x : Ctx} {o : Asn}

/-- 意味: 走査の結果のどの行も、渡す列のすべてに値を持つ。 -/
theorem Exact.there {s : Scan} (h : Exact M x o s) {l : List Asn} (hl : Scan.Ev M x o s (.ok l)) : ∀ r ∈ l, ∀ c ∈ s.head.ids, ∃ v, r c = some v := by
  obtain ⟨vs, rfl⟩ := h l hl
  intro r hr c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hr
  exact of_there v.2 hc

theorem inexact_reads {g : WinGroup} {c : Col} (h : c ∈ g.inexact) : c.id ∈ g.reads := by
  obtain ⟨p, is, fs⟩ := g
  obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 h
  split at e
  · rename_i hc
    cases e
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simp [hc.2]⟩, rfl⟩))
  · cases e

/-- 意味: 入力のどの行も渡す列のすべてに値を持ち、窓関数の読む列が入力の列なら、区画の列に、どの行も値を持つ。 -/
theorem partsValued {h : Head} {i : Scan} {gs : List WinGroup} (ha : windowsApart h i.head gs = true) (he : Exact M x o i) {l : List Asn} (hl : Scan.Ev M x o i (.ok l)) : PartsValued gs l := by
  intro r hr c hc
  obtain ⟨g, hg, hc⟩ := List.mem_flatMap.1 hc
  unfold windowsApart at ha
  rcases Bool.or_eq_true_iff.1 ha with ha | ha
  · have := List.all_eq_true.1 ha g hg
    rw [List.isEmpty_iff.1 this] at hc; cases hc
  · simp only [Bool.and_eq_true] at ha
    exact he.there hl r hr _ (List.contains_iff_mem.1 (List.all_eq_true.1 ha.1.1 _ (List.mem_flatMap.2 ⟨g, hg, inexact_reads hc⟩)))

/-- 題名: 変換できた入力の上の窓関数では、区画を決める列に、どの行も値を持つ

**So the condition under which `Windows.Ev` speaks holds for every input that is converted**, where the plan meets no error.

変数:
* `D` — 変換が使う宣言
* `w`、`db` — 外部の関数の答えと、テーブルの内容
* `node` — ノードの名前
* `W`、`x` — WITH の名前と、見えている名前とテーブル
* `O`、`o`、`ρo` — 外側の列と、外側の行
* `h` — 渡す列
* `i`、`P` — 入力と、その計画
* `gs` — 窓関数の組
* `l` — 入力の行 -/
theorem partsValued_converted {D : Decls} {w : World} {db : Core.Source} {node : String} {W : Withs} (hx : CtxOk D w db node W x) {O : Outer} {h : Head} {i : Scan} {P : Plan} {gs : List WinGroup}
    (hc : i.conv D W O = .ok P) {ρo : Core.Row} (hO : Sees O o ρo) (clean : P.rel.DocClean w db node ρo) (ha : windowsApart h i.head gs = true) {l : List Asn}
    (hl : Scan.Ev (meaning D w node) x o i (.ok l)) : PartsValued gs l :=
  partsValued ha (Exact.converted hx hc hO clean) hl

end Flowtract.GoogleSql.Tree

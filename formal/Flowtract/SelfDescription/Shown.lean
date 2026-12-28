import Flowtract.SelfDescription.Parts

/-!
# Flowtract.SelfDescription.Shown — the lists of `describe` as they are shown

`meantName_iff` and `read_listed` speak of the internal names. Here the same is said of the words that a reader of `flowtract describe` sees.
-/

namespace Flowtract.SelfDescription

open Flowtract.GoogleSql.Tree
open Flowtract.Proto (Msg)

/-- 題名: 対応している関数として見せる言葉は、変換が意味を引ける関数の、SQL での呼び方と、過不足なく同じである

SQL の文には現れず、読み取りだけが書き加える関数は、数えない。

変数:
* `w` — 見せる言葉。例: `SAFE_DIVIDE`
* `name` — 解析器が答える関数の名前。例: `GoogleSQL:safe_divide` -/
theorem supported_iff (w : String) :
    w ∈ supportedFunctions ↔ ∃ name, HasMeaning name ∧ name ∉ readerNames ∧ GoogleSql.functionWord name = w := by
  have hl : ∀ n ∈ lazyNames, n ∉ readerNames := by decide
  unfold supportedFunctions
  simp only [List.mem_eraseDups, List.mem_map, ← meantName_iff, List.mem_append, sqlNames, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨n, h | ⟨h, hr⟩, e⟩
    · exact ⟨n, .inl h, hl n h, e⟩
    · exact ⟨n, .inr h, hr, e⟩
  · rintro ⟨n, h | h, hr, e⟩
    · exact ⟨n, .inl h, e⟩
    · exact ⟨n, .inr ⟨h, hr⟩, e⟩

/-- 題名: 「読む」と示す問い合わせの部分には、それを読む規則があり、「どの書き方でも断る」と示す部分の種類のノードを、変換はどの深さでも読まない

変数:
* `w` — 部分の呼び方。例: `ORDER BY`
* `n` — ノードの種類の名前。例: `resolved_order_by_scan_node`
* `env` — 読み取りの環境
* `k` — 入れ子の深さの残り
* `m` — 解析器の答えの中のノード
* `b` — 読んだ式
* `c` — 読んだ走査 -/
theorem parts_shown (w : String) :
    (w ∈ queryParts true → ∃ n ∈ readNodes, (n, w) ∈ GoogleSql.plainWords) ∧
      (w ∈ queryParts false → ∀ n, (n, w) ∈ GoogleSql.plainWords → "resolved_".toList.isPrefixOf n.toList = true →
        ∀ env k m, (∀ b, (rules env k).1.parse m = .ok b → exprTag b ≠ n) ∧ ∀ c, (rules env k).2.parse m = .ok c → scanTag c ≠ n) := by
  constructor
  · intro h
    simp only [queryParts, ite_true, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨x, ⟨hx, -, hr⟩, rfl⟩ := h
    exact ⟨x.1, hr, hx⟩
  · intro h n hn hp env k m
    have hu : n ∉ readNodes := fun hr => by
      simp only [queryParts, Bool.false_eq_true, ite_false, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      refine h.2 ?_
      simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(n, w), ⟨hn, hp, hr⟩, rfl⟩
    exact ⟨fun b hb e => hu (e ▸ (read_listed env k m).1 b hb), fun c hc e => hu (e ▸ (read_listed env k m).2 c hc)⟩

end Flowtract.SelfDescription

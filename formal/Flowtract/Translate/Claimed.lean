import Flowtract.Translate.Names

/-!
# Flowtract.Translate.Claimed — what contracts and drawn values claim is told of every delivered node, whether it sends a query or a script

`contractAsks_told` is about one contract, `onceNotes_told`, `item_claims` and `unconverted_ok` are about one answer or one statement. Here they are said of a delivered
translation.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg Val)

variable {sha : ByteArray → String} {i : StepInput}

private theorem head_append {s t : String} {c : Char} (h : s.toList.head? = some c) : (s ++ t).toList.head? = some c := by
  rw [String.toList_append, List.head?_append, h]; rfl

theorem claims_toConfirm (D : GoogleSql.Tree.Decls) (m : Msg) : ∀ t ∈ D.env.claims m, GoogleSql.Tree.toConfirm t = true := by
  intro t ht
  rcases List.mem_append.1 (show t ∈ GoogleSql.Tree.unnamedNotes D.externs D.spellings m ++ GoogleSql.Tree.onceNotes m from ht) with h | h
  · unfold GoogleSql.Tree.unnamedNotes at h
    obtain ⟨c, -, h⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 h)
    obtain ⟨e, -, h⟩ := List.mem_filterMap.1 h
    dsimp only at h
    split at h
    · split at h
      · cases h
        exact GoogleSql.Tree.letter_toConfirm (c := 'T') (by unfold GoogleSql.Tree.unnamedNote; simp only [String.append_assoc]; exact head_append head_text) rfl
      · cases h
    · cases h
  · unfold GoogleSql.Tree.onceNotes at h
    split at h
    · cases h
    · cases List.mem_singleton.1 h
      exact GoogleSql.Tree.letter_toConfirm (c := 'T') (by unfold GoogleSql.Tree.onceNote; simp only [String.append_assoc]; exact head_append head_text) rfl

/-- 意味: 答え `m` のどの呼び出しも、契約によって型の違う位置の引数を、書かれたままの型で渡していること。

変数:
* `spelling` — 答えの中の名前と番号から、宣言した名前を得る対応と、契約によって型の違う位置
* `m` — 解析器の答え -/
def PassedAsWritten (spelling : GoogleSql.Tree.Spellings) (m : Msg) : Prop :=
  ∀ c ∈ GoogleSql.Tree.callsOf m, ∀ n k, GoogleSql.Tree.calledName c = some (n, k) → ∀ i v, spelling.several n i (GoogleSql.Tree.givesNull v) = true →
    ((c.get? "argument_list").getD [])[i]? = some v → ∃ a, v = .msg a ∧ GoogleSql.Tree.passedAsWritten a = true

/-- 題名: 渡された変換のどのノードでも、送るのがクエリだけでもスクリプトでも、契約に無い列を渡すことと、計算のたびに新しい値を作る関数の値についての前提が、ノードの名前とともに、外部で確認する前提にすべて載っている。どの呼び出しも、契約によって型の違う位置の引数を、書かれたままの型で渡している

スクリプトでは、Flowtract が加えた宣言の中の値についての前提を除く。引数について調べるのは、クエリでは、定数と時点を書き直した答え（`Tree.stated`）である。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード -/
theorem step_claims {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
        (queryOnly raw = true → ∃ sql tables r m, queryOf cs raw = .ok sql ∧ request ds tables cs raw.name (raw.wholeText sql) = .ok r ∧ Answered ds i.responses r m ∧
          (∀ t ∈ (d.treeDecls cs).env.claims (GoogleSql.Tree.createdQuery m), (n.name, t) ∈ d.statementPremises) ∧
          ∃ blind, PassedAsWritten (d.treeDecls cs).env.spelling (GoogleSql.Tree.stated blind (raw.wholeText sql) false (GoogleSql.Tree.createdQuery m))) ∧
        (queryOnly raw = false → ∃ tables, Sending (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw ∧
          ∀ path before texts, Sent (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) (aroundTables raw tables) raw path before texts →
            ∀ z, JobIn (deskOf ds i.responses cs (d.treeDecls cs).env tables raw path) 0 before texts z →
              (z.item.added = false → ∀ t ∈ (d.treeDecls cs).env.claims z.answer, (n.name, t) ∈ d.statementPremises) ∧
              (z.item.computes = true → PassedAsWritten (d.treeDecls cs).env.spelling z.answer)) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn => ?_⟩
  obtain ⟨e, hed, he⟩ := hd.named n hn
  obtain ⟨sql, hm, hq, h2, -⟩ := hd.read e hed
  refine ⟨e.raw, (hf.nodes (e.raw, sql) hm).1, he, fun h => ?_, fun h => ?_⟩
  · obtain ⟨tables, r, m, a1, a2, -, -, a3, blind, a4⟩ := hq.1 h
    exact ⟨sql, tables, r, m, (hf.nodes (e.raw, sql) hm).2.1, a1, a2, fun t ht => he ▸ h2 t (a3 ht) (claims_toConfirm _ _ t ht),
      blind, fun c hc n k hn i v hs hv => GoogleSql.Tree.unconverted_ok a4 hc hn hs hv⟩
  · obtain ⟨tables, h1, h3⟩ := hq.2 h
    refine ⟨tables, h1, fun path before texts hs z hz => ?_⟩
    obtain ⟨cs, s, hj, hk, -⟩ := h3 path before texts hs
    have hr : z.item.read (d.treeDecls f.contracts).env z.before z.answer = .ok z.does := hz.does
    exact ⟨fun ha t ht => he ▸ h2 t (hk.notes ((hj.noted hz).1 t (GoogleSql.Tree.item_claims hr ha ht))) (claims_toConfirm _ _ t ht),
      fun hc c hcc n k hn i v hs hv => GoogleSql.Tree.unconverted_ok (GoogleSql.Tree.item_names hr hc) hcc hn hs hv⟩

end Flowtract.Translate

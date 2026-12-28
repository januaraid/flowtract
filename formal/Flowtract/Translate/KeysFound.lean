import Flowtract.Translate.KeysAlong
import Flowtract.Translate.KeysTold

/-!
# Flowtract.Translate.KeysFound — every key that a statement of a delivered translation declares is found

Which keys the project declares is searched for in the texts of its entries (`Adapter.declaredKeys`), because a node has to know the keys that other entries give to its tables. For the entries whose statements
the analyzer resolved the search can be compared with the answers. Here the reference is `KeyStanding`: which key is there after the last statement, said from the resolved statements alone. No function by which Flowtract finds keys is in it.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (KeyFact keysOf)
open Flowtract.GoogleSql (TableKey)

/-- Knowing more keys before the first statement takes no key away. -/
theorem keysOf_known {known known' : List (String × TableKey)} (hs : known ⊆ known') {ends : Bool} : ∀ {l : List (String × KeyFact)} {t gone over}, keysOf known ends t gone over l ⊆ keysOf known' ends t gone over l
  | [], t, gone, over => fun k h => by
    obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
    exact List.mem_filterMap.2 ⟨x, hs hx, h⟩
  | (n, f) :: l, t, gone, over => fun k h => by
    unfold keysOf at h ⊢
    dsimp only at h ⊢
    split
    · rename_i hn
      rw [ite_eq_left hn] at h
      exact keysOf_known hs h
    · rename_i hn
      rw [ite_eq_right hn] at h
      cases f with
      | fresh => exact h
      | took s => exact keysOf_known hs h
      | unsure => exact keysOf_known hs h
      | touched => exact keysOf_known hs h
      | refers =>
        rcases List.mem_append.1 h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (keysOf_known hs h)
      | key k cs =>
        cases cs with
        | none => exact keysOf_known hs h
        | some cs =>
          cases k with
          | some _ => exact keysOf_known hs h
          | none =>
            rcases List.mem_append.1 h with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (keysOf_known hs h)

/-- **What a script leaves declared is among what the search in the texts found, wherever it can be there before a statement that counts on it.**

題名: 渡された変換では、読んだ文が宣言し、スクリプトの最後の文の後にも在るどのキーも、実行の前から在りうるテーブルか、LIKE、COPY、CLONE の元のものなら、成果物の文字列から見つけたキーの中に在るか、どの文も行を読まないテーブルのもので、どの実行も最後に確かめる

どのキーが在るかは、解析器の答えた文だけから言う（`KeyStanding`）。文 `zs` は、スクリプトの読んだ文のすべてを、順に並べたものである。文字列から見つける規則（`Adapter.declaredKeys`）が、依存閉包の中の文の宣言を 1 つでも落とし、変換がそれを断らなければ、この命題は偽になる。
スクリプトの中で作り直すテーブルのキーは、見つける規則によらず、答えから数える（`step_keys_hold`）。

述べていないこと: 依存閉包の外の要素の文が宣言するキー。それは解析器に渡さないので、照らす答えが無い。後の文が消したキーと、途中で失敗した実行が残したキー。契約の述べる処理が宣言するキー。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_found {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧ ∀ e ∈ done, queryOnly e.raw = false →
      ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
        ∃ zs s, Trail (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env before zs s ∧
          (∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z ↔ z ∈ zs) ∧
          ∀ t k, KeyStanding (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env (StartsWith e.raw) zs.reverse t k →
            ∀ e' ∈ done, t ∈ e'.there ++ (e'.keys.flatMap (GoogleSql.Tree.tookKeys true)).map (·.2) → (t, k) ∈ e'.raw.known ∨ (e'.asks t k = true ∧ e'.leavesUnread done t = true) := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  have hk := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2).1
  refine ⟨f, ds, done, hf.report, hd, fun e he hq path before texts ht => ?_⟩
  obtain ⟨h1, -, -⟩ := hd.free e he hq
  obtain ⟨cs, s, hj, hn, -⟩ := h1.2 path before texts ht
  obtain ⟨zs, a, -, b⟩ := hj.trail
  refine ⟨zs, s, a, b, fun t k hs e' he' ht' => left_known hk he' ht' (List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨s.keys, hn.keys, ?_⟩⟩)⟩
  have hbase : Tracks (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env (StartsWith e.raw) [] before := by
    refine ⟨fun t k h => ?_, fun u n cs hm => ?_⟩
    · cases h with
      | first h => rw [ht.known]; cases ht <;> exact starts_known h
    · cases ht <;> cases hm
  have := (a.follows hbase).found t k (by simpa using hs)
  rw [hj.known, ht.known] at this
  exact keysOf_known (fun _ hx => (List.mem_filter.1 hx).1) this

end Flowtract.Translate

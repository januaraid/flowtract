import Flowtract.Translate.Followed
import Flowtract.Translate.Moments

/-!
# Flowtract.Translate.MadeFirst — what a statement uses was made before that statement

`step_makers` compares whole entries of the project. A node that sends several statements can also make an object itself, and then the order of its statements decides: an object that is made behind its first use is, in a first
run, not there, and in a later run the one that the run before left. Here this is said of every statement of every kind of run, with what the statement uses taken from the answer of the analyzer
(`GoogleSql.Tree.Script.Item.uses`). So it does not matter how a call is written: `f(x)` and `(x).(f)()` have the same answer.
-/

namespace Flowtract.Translate

open Proto (Descriptors Msg)
open Adapter (RawNode)
open GoogleSql.Tree (Scope)

variable {sha : ByteArray → String} {i : StepInput}

/-- 意味: `zs` が、ジョブの文字列の並びを順に読むときに読む文のすべてを、実行する順に並べたものであること。引数は、最初のジョブの番号、最初の文の前に見えるもの、ジョブの文字列の並び。 -/
inductive PathOrder (t : Desk) : Nat → Scope → List String → List ReadItem → Prop
  | nil {j s} : PathOrder t j s [] []
  | cons {j s text texts r m its cs s' zs ws} : t.parse j text = .ok r → Answered t.ds t.responses r m → GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its →
      Items t j 0 s its cs s' → InOrder t j 0 s its zs → PathOrder t (j + 1) s'.nextJob texts ws → PathOrder t j s (text :: texts) (zs ++ ws)

/-- 意味: 読んだ文 `z` が、どの道でも、関数か手続き `f` を作ること。条件が付いておらず、その名前の、`IF NOT EXISTS` の無い CREATE FUNCTION か、CREATE PROCEDURE である。 -/
def SurelyMakes (z : ReadItem) (f : String) : Prop := z.item.gate = none ∧ f ∈ z.item.makes z.answer

theorem SurelyMakes.of {z : ReadItem} {f : String} (h : f ∈ z.item.makes z.answer) : SurelyMakes z f := by
  refine ⟨?_, h⟩
  unfold GoogleSql.Tree.Script.Item.makes at h
  split at h
  · cases h
  · rename_i hg; exact Option.not_isSome_iff_eq_none.1 hg

theorem Items.ordered {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') :
    ∃ zs, InOrder t j k s its zs ∧ (∀ f ∈ s'.sure, f ∈ s.sure ∨ ∃ y ∈ zs, SurelyMakes y f) ∧
      ∀ before z after, zs = before ++ z :: after → ∀ f ∈ z.before.sure, f ∈ s.sure ∨ ∃ y ∈ before, SurelyMakes y f := by
  induction h with
  | nil => exact ⟨[], .nil, fun _ h => .inl h, fun before z after h => by cases before <;> cases h⟩
  | @cons k s it its r m x1 x2 _ _ h1 h2 h3 _ ih =>
    obtain ⟨zs, a, b, c⟩ := ih
    have step : ∀ f ∈ x2.sure, f ∈ s.sure ∨ SurelyMakes ⟨s, it, t.view it m, (x1, x2)⟩ f := fun f hf => by
      rw [show x2.sure = _ from (GoogleSql.Tree.item_met (Desk.reads_ok h3)).2] at hf
      exact (List.mem_append.1 hf).imp id fun h => .of h
    refine ⟨_, .cons h1 h2 h3 a, fun f hf => ?_, fun before z after e f hf => ?_⟩
    · rcases b f hf with h | ⟨y, hy, hm⟩
      · exact (step f h).imp id fun hm => ⟨_, .head _, hm⟩
      · exact .inr ⟨y, .tail _ hy, hm⟩
    · cases before with
      | nil => cases e; exact .inl hf
      | cons y before =>
        cases e
        rcases c before z after rfl f hf with h | ⟨y, hy, hm⟩
        · exact (step f h).imp id fun hm => ⟨_, .head _, hm⟩
        · exact .inr ⟨y, .tail _ hy, hm⟩

theorem Jobs.ordered {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') :
    ∃ zs, PathOrder t j s texts zs ∧ (∀ z, z ∈ zs ↔ JobIn t j s texts z) ∧
      ∀ before z after, zs = before ++ z :: after → ∀ f ∈ z.before.sure, f ∈ s.sure ∨ ∃ y ∈ before, SurelyMakes y f := by
  induction h with
  | nil => exact ⟨[], .nil, fun z => ⟨nofun, nofun⟩, fun before z after h => by cases before <;> cases h⟩
  | @cons j s text texts r m its cs s1 _ _ h1 h2 h3 h4 _ ih =>
    obtain ⟨ws, a, b, c⟩ := ih
    obtain ⟨zs, d, e, g⟩ := h4.ordered
    refine ⟨zs ++ ws, .cons h1 h2 h3 h4 d a, fun z => ⟨fun hz => ?_, fun hz => ?_⟩, fun before z after eq f hf => ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact .here h1 h2 h3 ((d.mem z).1 hz)
      · exact .later h1 h2 h3 h4 ((b z).1 hz)
    · cases hz with
      | here a1 a2 a3 a4 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        exact List.mem_append_left _ ((d.mem z).2 a4)
      | later a1 a2 a3 a4 a5 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        cases h4.unique a4
        exact List.mem_append_right _ ((b z).2 a5)
    · rcases List.append_eq_append_iff.1 eq with ⟨l, rfl, e2⟩ | ⟨l, rfl, e2⟩
      · rcases c l z after e2 f hf with h | ⟨y, hy, hm⟩
        · exact (e f h).imp id fun ⟨y, hy, hm⟩ => ⟨y, List.mem_append_left _ hy, hm⟩
        · exact .inr ⟨y, List.mem_append_right _ hy, hm⟩
      · cases l with
        | nil =>
          obtain h | ⟨y, hy, hm⟩ := c [] z after (by simpa using e2.symm) f hf
          · exact (e f h).imp id fun ⟨y, hy, hm⟩ => ⟨y, by simpa using hy, hm⟩
          · cases hy
        | cons w l => cases e2; exact g before z l rfl f hf

theorem Sent.sure {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {n : RawNode} {path : String} {before : Scope} {texts : List String} (h : Sent desk there n path before texts) :
    before.sure = [] := by cases h <;> rfl

/-- What a node uses holds what each of its statements uses. -/
theorem met_uses {nodes : List RawNode} {done : List Done} {d : Done} {u : GoogleSql.Tree.Needed} {l : List String} (h : (u, l) ∈ d.met) {p : Adapter.Made}
    (hp : p ∈ madeOf (Adapter.viewNames nodes) u) : p ∈ d.usesNow nodes done :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨u, List.mem_eraseDups.2 (List.mem_map.2 ⟨_, h, rfl⟩), hp⟩)

/-- **What a statement uses and the project makes was surely made before that statement, in the same run.**

題名: 渡された変換のどのスクリプトの、どの種類の実行の、どの文についても、解析器の答えからその文が使うと分かる関数、表関数、モデル、ビューと、それらがまた使うものは、プロジェクトのほかの要素が作りうるなら、その要素が先に終わって、どの種類の実行でも作り、そのノード自身が作りうるなら、同じ実行の、その文より前の文が、条件なしに作る

使うものは、解析器の答えの中の呼び出しと、モデルと、テーブルから取る（`GoogleSql.Tree.Script.Item.uses`）。書き方（`f(x)`、`(x).(f)()`、別名、括弧）によらない。契約の効果で置き換えた呼び出しと、解析器が本体を展開した関数も入る。
解析器が本体を解析しない関数（SQL でない言語など）では、本体の文字列に書かれた、2 つ以上の部分から成る名前のどれもを、作る文が使うとする。

述べていないこと: 一時的な関数。それは、使う文と同じスクリプトが作る（`step_called`）。実行時に作られる文字列の EXECUTE IMMEDIATE の使うもの（`textPremises`）。
解析器の答えが挙げないものは、BigQuery も解決しないこと（使われない名前付きの窓の中の関数など）。答えが挙げるものを、一覧が漏らさないことは、`GoogleSql.Tree.needed_all` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — 文の並びを送るノード
* `path` — 実行の種類。例: 増分更新
* `start` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `zs` — 読んだ文のすべて。実行する順
* `before`、`z`、`after` — そのうちの 1 つの文と、その前の文、後の文
* `u` — 文の使うもの。例: 関数 `p.d.f`
* `p` — それが指しうる、プロジェクトの作るもの
* `o` — `p` を使うと使うことになりうるもの。`p` そのものを含む
* `x` — 作り手。例: `CREATE OR REPLACE FUNCTION p.d.f` を送る操作 -/
theorem step_made_first {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false → Scripted i d ds f.contracts e.raw e.tables ∧
        ∀ path start texts, Sent (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path start texts →
          ∃ zs, PathOrder (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 start texts zs ∧
            (∀ z, z ∈ zs ↔ JobIn (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 start texts z) ∧
            ∀ before z after, zs = before ++ z :: after →
              ∀ u ∈ z.item.uses (deskOf i.ages ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env z.before z.answer,
              ∀ p ∈ madeOf (Adapter.viewNames f.static.content.nodes) u, ∀ o, ∀ x ∈ makersOf f.static.report.reading.writers f.static.content.nodes done, x.Makes o →
                (x.entry.name ≠ e.raw.origin → Adapter.Uses (makersOf f.static.report.reading.writers f.static.content.nodes done) [p] o →
                  Adapter.Before f.static.content.nodes e.raw x ∧ Adapter.Provides f.static.content.nodes x o) ∧
                (x.entry.name = e.raw.origin → Adapter.Uses (Adapter.others (makersOf f.static.report.reading.writers f.static.content.nodes done) e.raw) [p] o →
                  ∃ made, o.among [made] = true ∧ ∃ y ∈ before, SurelyMakes y made) := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hds, hd, fun e he hq => ?_⟩
  obtain ⟨h1, -, h2⟩ := hd.scripted hf he hq
  refine ⟨h1, fun path start texts hp => ?_⟩
  obtain ⟨_, s, hj, hs, -⟩ := h2 path start texts hp
  obtain ⟨zs, a, b, c⟩ := hj.ordered
  refine ⟨zs, a, b, fun before z after hz u hu p hp' o x hx hm => ?_⟩
  have hin := (b z).1 (hz ▸ List.mem_append_right _ (.head _))
  have hmet : (u, z.before.sure) ∈ e.met := by
    refine hs.met (hin.carry (p := (·.met)) (fun h _ hv => (GoogleSql.Tree.item_met h).1 ▸ List.mem_append_left _ hv) (fun _ => rfl) hj ?_)
    rw [(GoogleSql.Tree.item_met hin.does).1]
    exact List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩)
  obtain ⟨k1, k2⟩ := makers_ordered hd.ordered he hx hm
  refine ⟨fun hn ho => k1 hn (ho.mono fun q hq' => ?_), fun hn ho => ?_⟩
  · obtain rfl := List.mem_singleton.1 hq'
    exact met_uses hmet hp'
  · have := k2 hn (p, z.before.sure) (by rw [Done.meets, hq]; exact List.mem_flatMap.2 ⟨_, hmet, List.mem_map.2 ⟨p, hp', rfl⟩⟩) ho
    obtain ⟨made, h3, h4⟩ : ∃ made ∈ z.before.sure, o.among [made] = true := by
      cases o <;> simp_all [Adapter.Made.among]
    exact ⟨made, h4, (c before z after hz made h3).resolve_left (by rw [hp.sure]; exact List.not_mem_nil)⟩

end Flowtract.Translate

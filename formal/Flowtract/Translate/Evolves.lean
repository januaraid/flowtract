import Flowtract.Translate.CalledContracts
import Flowtract.Translate.Files
import Flowtract.Translate.Noted
import Flowtract.GoogleSql.Tree.Script.Evolves

/-!
# Flowtract.Translate.Evolves — what is there after all the statements that a node sends

`Tree.Script.item_known` carries the record of external tables, views, models and datasets over one statement. Here it is carried over the statements of a job (`ItemsLeave`) and over the jobs of a
node (`JobsLeave`), and from there to the delivered translation: `step_objects` says that what the record holds for there is there, and `step_models_there` that a model another node uses is there
once the statements of the node that makes it have succeeded.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Command Scope ObjectKind)
open Flowtract.GoogleSql.Tree.Script (Things Knows)

/-- 意味: ジョブの文 `its` が、順に、どれも成功するとき、BigQuery に在るものが `w` から `w'` に替わること。文 1 つについては `Tree.Script.Item.Leaves` が言う。 -/
inductive ItemsLeave (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → Things → Things → Prop
  | nil {k s w} : ItemsLeave t j k s [] w w
  | cons {k s it its r m x w v w'} : t.statement j k s it = .ok r → Answered t.ds t.responses r m → t.reads s it m = .ok x →
      (widened s it).Leaves t.env s (t.view it m) w v → ItemsLeave t j (k + 1) x.2 its v w' → ItemsLeave t j k s (it :: its) w w'

/-- 意味: ジョブの文字列 `texts` のどの文も、順に、成功するとき、BigQuery に在るものが `w` から `w'` に替わること。 -/
inductive JobsLeave (t : Desk) : Nat → Scope → List String → Things → Things → Prop
  | nil {j s w} : JobsLeave t j s [] w w
  | cons {j s text texts r m its cs s' w v w'} : t.parse j text = .ok r → Answered t.ds t.responses r m → GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its →
      Items t j 0 s its cs s' → ItemsLeave t j 0 s its w v → JobsLeave t (j + 1) s'.nextJob texts v w' → JobsLeave t j s (text :: texts) w w'

theorem ItemsLeave.known {t : Desk} {j k : Nat} {s : Scope} {its : List GoogleSql.Tree.Script.Item} {w w' : Things} (hl : ItemsLeave t j k s its w w') :
    ∀ {cs s'}, Items t j k s its cs s' → Knows w s → Knows w' s' := by
  induction hl with
  | nil => intro _ _ h hk; cases h; exact hk
  | cons h1 h2 h3 h4 _ ih =>
    intro _ _ h hk
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact ih a4 (GoogleSql.Tree.Script.item_known (Desk.reads_ok h3) hk h4)

/-- 題名: スクリプトのどの文も成功すれば、記録は、スクリプトの後に在るもののとおりである

変数:
* `t` — スクリプトの読み取りに渡すもの
* `j` — 最初のジョブの番号
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `w` — 最初の文の前に、BigQuery に在るもの
* `w'` — 最後の文の後に、BigQuery に在るもの
* `cs` — 読んだ文
* `s'` — 最後の文の後に見えるもの -/
theorem JobsLeave.known {t : Desk} {j : Nat} {s : Scope} {texts : List String} {w w' : Things} (hl : JobsLeave t j s texts w w') :
    ∀ {cs s'}, Jobs t j s texts cs s' → Knows w s → Knows w' s' := by
  induction hl with
  | nil => intro _ _ h hk; cases h; exact hk
  | cons h1 h2 h3 h4 h5 _ ih =>
    intro _ _ h hk
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      cases h4.unique a4
      exact ih a5 ((h5.known h4 hk).same rfl)

/-- Nothing is recorded before the first statement, so the record holds of whatever is there. -/
theorem Sent.knows {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {n : RawNode} {path : String} {before : Scope} {texts : List String}
    (h : Sent desk there n path before texts) (w : Things) : Knows w before := by
  cases h <;> exact fun _ _ _ h => by cases h

/-- A recorded model that is not among those that are gone is there. -/
theorem model_there {w : Things} {s : Scope} (hk : Knows w s) {m : String} (hm : (true, m) ∈ s.told) (hg : m ∉ s.goneModels) : w false m = some .model := by
  rcases GoogleSql.Tree.mem_told.1 hm with ⟨-, o, ho, hs, hn⟩ | ⟨h, -⟩
  · have h1 : m ∈ s.modelNames := List.mem_eraseDups.2 (List.mem_map.2 ⟨o, List.mem_filter.2 ⟨ho, by simpa using hs⟩, hn⟩)
    have ha : o.kind.apart = false := by cases hk : o.kind <;> simp_all [ObjectKind.said, ObjectKind.apart]
    have h2 : (s.object? m).isSome = true := List.find?_isSome.2 ⟨o, ho, by simp [hn, ha]⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h2
    have h3 : (x.there && x.kind.said == "MODEL") = true := Classical.byContradiction fun h => hg (List.mem_filter.2 ⟨h1, by simp only [hx, Option.any_some, Bool.not_eq_true'] ; exact Bool.eq_false_iff.2 h⟩)
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    rw [hk _ _ _ hx, ite_eq_left h3.1]
    have := h3.2
    cases hk : x.kind <;> simp_all [ObjectKind.said]
  · cases h

variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered}

/-- **What the record holds for there, after all statements of a node, is there.**

題名: 渡された変換のどのスクリプトでも、どの文も成功すれば、後に在るとする外部テーブル、ビュー、モデルは、BigQuery にその名前で在り、外部テーブルなら、その列も同じである。消したとするものは、無い

意味: `JobsLeave` は、公式文書の言う、文ごとの効果（`Tree.Script.Leaves`）を、スクリプトのすべての文について、順につないだもの。`w` は何でもよい。最初の文の前には、何も記録していないからである。

述べていないこと: スクリプトの文が成功すること。スクリプトの間に、ほかのものが同じ名前のものを変えないこと。前の文が何も言っていない名前で、IF NOT EXISTS の文が残すものが、文の言うとおりのものであること（`Tree.Script.Leaves` の前提であり、文についての前提の文が、外で確かめることとして渡す）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ。例: `CREATE EXTERNAL TABLE …` を送る操作
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `w` — 最初の文の前に、BigQuery に在るもの
* `w'` — 最後の文の後に、BigQuery に在るもの
* `cs` — 読んだ文
* `s` — 最後の文の後に見えるもの
* `o` — 記録の 1 つ。例: 列が `id` と `amount` の外部テーブル `p.lake.files`
* `name` — 記録のある名前。`apart` は、データセットの名前であること -/
theorem step_objects (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false → Scripted i d ds f.contracts e.raw e.tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
          ∀ w w', JobsLeave (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts w w' →
            ∃ cs s, Jobs (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts cs s ∧
              (∀ o ∈ s.present, w' false o.name = some o.kind) ∧
              ∀ name apart o, s.object? name apart = some o → o.there = false → w' apart name = none := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hds, hd, fun e he hq => ?_⟩
  obtain ⟨h1, -, h2⟩ := hd.scripted hf he hq
  refine ⟨h1, fun path before texts hp w w' hl => ?_⟩
  obtain ⟨cs, s, hj, -, -⟩ := h2 path before texts hp
  have hk := hl.known hj (hp.knows w)
  exact ⟨cs, s, hj, GoogleSql.Tree.Script.present_known hk, fun name apart o ho ht => by rw [hk _ _ _ ho, ht]; rfl⟩

/-- **A model that a node uses is there when the statements of the node that makes it have succeeded.** `step_models` compares lists; this theorem says what the lists are worth.

題名: 渡された変換で、あるノードの文が作るか消すモデルを、ノードの問い合わせが使うか、ほかのノードが変えるか書き出すなら、作るノードのスクリプトのどの文も成功した後に、そのモデルは BigQuery に在る。使うノードは、作るノードを待つ

問い合わせが使うとは、形式モデルにある、そのノードのどの場合のどの問い合わせかが、そのモデルを使う処理を呼ぶことである（`plansOf`、`Rel.callees`）。

述べていないこと: スクリプトの文が成功すること。作るノードの後、使うノードの前に、プロジェクトの外のものがモデルを消さないこと。関数の本体や、宣言されていないノードが使うモデル。文の名前の書き方が違うのに、BigQuery では同じモデルであること。モデルが何を答えるか。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `e` — その 1 つ。例: `CREATE MODEL …` を送る操作
* `path` — 実行の種類
* `before` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `z` — 読んだ文の 1 つ。例: `CREATE MODEL …`
* `ddl` — テーブルを作るか消す文かどうか
* `st` — 文を読んだもの
* `joined` — ソースの行に値を足す変数のテーブル
* `m` — モデルの名前
* `b` — モデルを使うか、変えるか、書き出すノード
* `q` — その問い合わせの 1 つ
* `c` — 呼ばれる外部の処理。例: `ML.PREDICT` とモデルの名前
* `k` — 文に書かれた、モデルの名前
* `w` — 最初の文の前に、BigQuery に在るもの
* `w'` — 最後の文の後に、BigQuery に在るもの -/
theorem step_models_there (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      ∀ e ∈ done, queryOnly e.raw = false → Scripted i d ds f.contracts e.raw e.tables ∧
        ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
          ∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z → ∀ ddl st joined, z.item.kind = .statement ddl →
            z.item.raw (d.treeDecls f.contracts).env z.before z.answer = .ok (st, joined) → ∀ m, (true, m) ∈ st.models →
              ∀ b ∈ d.nodes, (∃ q ∈ Delivered.plansOf b.stage, ∃ c ∈ q.callees, ∃ k, c.model = some k ∧ GoogleSql.mayName k m = true) ∨
                  (b.name ≠ e.raw.name ∧ ∃ k ∈ b.altered, GoogleSql.mayName k m = true) →
                b.name ∈ waiters e.raw.name (d.nodes.map fun x => (x.name, x.dependencies)) ∧
                  ∀ w w', JobsLeave (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts w w' → w' false m = some .model := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  refine ⟨f, ds, done, hf.report, hds, hd, fun e he hq => ?_⟩
  obtain ⟨h1, -, h2⟩ := hd.scripted hf he hq
  refine ⟨h1, fun path before texts hp z hz ddl st joined hk hr m hx b hb hu => ?_⟩
  obtain ⟨cs, s, hj, hs, -⟩ := h2 path before texts hp
  have hm : (e.raw.name, e.models, e.altered, e.gone) ∈ d.nodes.map fun n => (n.name, n.models, n.altered, n.gone) := hd.models ▸ List.mem_map.2 ⟨e, he, rfl⟩
  obtain ⟨n, hn, e1⟩ := List.mem_map.1 hm
  obtain ⟨e1, e2, -, e3⟩ : n.name = e.raw.name ∧ n.models = e.models ∧ n.altered = e.altered ∧ n.gone = e.gone := by simpa using e1
  have ht := hz.carry (p := (·.told)) GoogleSql.Tree.item_told (fun _ => rfl) hj (GoogleSql.Tree.item_models hz.does hk hr hx)
  have hmn : m ∈ n.models := by
    rcases List.mem_append.1 (hs.told.1 ht) with h | h
    · obtain ⟨_, h, e⟩ := List.mem_map.1 h; cases e; exact e2 ▸ h
    · obtain ⟨_, h, e⟩ := List.mem_map.1 h; cases e
  obtain ⟨h3, h4, -⟩ := step_models h n hn b hb m hmn
  have key : m ∉ n.gone ∧ b.name ∈ waiters n.name (d.nodes.map fun x => (x.name, x.dependencies)) := by
    rcases hu with ⟨q, hq, c, hc, k, hk, hmay⟩ | ⟨hne, hu⟩
    · exact (h3 ⟨c, step_calls h b hb q hq c hc, k, hk, hmay⟩).2
    · exact h4 (e1 ▸ hne) hu
  exact ⟨e1 ▸ key.2, fun w w' hl => model_there (hl.known hj (hp.knows w)) ht fun hg => key.1 (e3 ▸ hs.told.2 hg)⟩

end Flowtract.Translate

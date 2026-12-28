import Flowtract.Translate.Checked
import Flowtract.Translate.Faithful
import Flowtract.Translate.Kept
import Flowtract.Translate.Losses
import Flowtract.GoogleSql.Tree.KeptRun

/-!
# Flowtract.Translate.KeptViews — what is established of a delivered translation holds whatever stored or computed rows its materialized views give

The delivered tree of a materialized view has the difference between stored and computed values added to its query. `step_kept_run` says the run without
that addition: every materialized view has the query the SQL gives it, and a reader gets, value by value, what was computed or what was stored.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Core (RunWorld Table)
open Flowtract.GoogleSql.Tree (Stmt)

/-- 意味: `s` が、成果物のマテリアライズドビュー `raw` の問い合わせ、つまり、コンパイル済み SQL への解析器の答えを読んだ文に、保存した値と計算した値の違いを書き加える前のものであること。`before` は、渡された変換でそれより前のノード。 -/
def KeptQuery (i : StepInput) (d : Delivered) (ds : Proto.Descriptors) (cs : List ContractDecl) (raw : RawNode) (s : Stmt) : Prop :=
  ∃ sql tables, queryOf cs raw = .ok sql ∧ (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before raw.name) tables ∧
    ViewQuery (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables (movedBefore (d.trees.before raw.name)) raw sql s

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- Where the tree of every node of the closure comes from; and every column of a materialized view can be written both as stored and as computed. -/
theorem step_view_nodes : ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ sql tables snap, queryOf cs raw = .ok sql ∧ (∀ t ∈ tables, t.table ∈ raw.declaredDeps) ∧
      ShownTables i (d.trees.before raw.name) tables ∧
      Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before raw.name)) raw sql n.source ∧ (raw.kind.computed = true → plainView raw = true) ∧
      (raw.kind = .materializedView → ∀ s : Stmt, (n.source = .cached s.answered ∨ n.source = .single false s.answered) → ∀ c ∈ s.output, ∀ t, c.2.type.sql? = some t → GoogleSql.Tree.answerable t = true) := by
  obtain ⟨rep, ds, cs, tr, sources, done, xs, h1, h2, h3, h4, -, -, -, h5, h6, h7, h8, h9⟩ := step_kept_checked h
  obtain ⟨-, rep', hrep, -, -, hpl⟩ := step_closure h
  cases hrep.symm.trans h1
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hn
  have e1 : ((done[k]?).map fun e => (e.raw.name, e.source)) = some (n.name, n.source) := by
    rw [← List.getElem?_map, ← h7, Delivered.trees, List.getElem?_map, hk]; rfl
  have e2 : ((xs[k]?).map fun x => (x.name, x.stage)) = some (n.name, n.stage) := by rw [← List.getElem?_map, ← h8, List.getElem?_map, hk]; rfl
  obtain ⟨e, he, e1⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 e2
  obtain ⟨e3, e4⟩ := Prod.mk.inj e1
  obtain ⟨r1, r2, r3, snap, r4⟩ := h4 k e he
  have hb : d.trees.before e.raw.name = treesOf (done.take k) := by
    have hl : k < d.trees.length := by simpa [Delivered.trees] using (List.getElem?_eq_some_iff.1 hk).1
    have hnd : (d.trees.map (·.1)).Nodup := by simpa [Delivered.trees, Function.comp_def] using (List.nodup_append.1 (step_names_apart h)).1
    have := before_take hnd hl
    have e5 : (d.trees[k]'hl).1 = e.raw.name := by
      have : d.trees[k]? = some (e.raw.name, e.source) := by rw [h7, List.getElem?_map, he]; rfl
      rw [(List.getElem?_eq_some_iff.1 this).2]
    rw [e5] at this
    rw [this, h7, treesOf, List.map_take]
  refine ⟨e.raw, r1 rep h1, e3, e.sql, e.tables, snap, r2, r3, hb ▸ r4.shown, hb ▸ e4 ▸ r4.origin, (hpl e.raw (r1 rep h1) (e3 ▸ List.mem_map_of_mem hn)).2, fun hm s hsrc => ?_⟩
  rw [← e4] at hsrc
  obtain ⟨_, cols, q, -, a1, a2, -⟩ := step_view_plans h h3 h7 h8 h4 k e x he hx s.answered (hsrc.elim .inr fun h => .inl ⟨_, h⟩)
  refine GoogleSql.Tree.Stmt.answered_types a1 ?_
  rcases a2 with a2 | a2 | ⟨y, a2, a3⟩
  · -- a materialized view is no logical view in the model
    obtain ⟨L, hconv, hL, -⟩ := step_stages h h3
    obtain ⟨-, -, -, hsc⟩ := GoogleSql.Tree.Stages.conv_ok hconv
    have h10 := congrArg (fun l => (l[k]?).map (·.2.2)) (GoogleSql.Tree.stagesConv_shape hsc)
    have h11 := congrArg (fun l => (l[k]?).map (·.2)) (hL.symm.trans h8)
    have h12 : d.trees[k]? = some (e.raw.name, e.source) := by rw [h7, List.getElem?_map, he]; rfl
    simp only [GoogleSql.Tree.stagesOf, List.getElem?_map, Option.map_map, h12, hx, Option.map_some, Option.map_eq_some_iff, Function.comp_apply] at h10 h11
    obtain ⟨c, h13, h14⟩ := h10
    obtain ⟨c', h15, h16⟩ := h11
    cases h13.symm.trans h15
    rw [h16, a2] at h14
    rcases hsrc with e' | e' <;> rw [e'] at h14 <;> cases h14
  · exact (cachedFault?_sound h9 he hx a2).1
  · exact a3 ▸ cachedFault?_reading h9 he hx a2 hm

/-- Every materialized view of the closure is delivered as its own query with the difference between stored and computed values added, and every column can be written both ways. -/
theorem step_kept_queries : ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (raw.kind = .materializedView → ∃ s, KeptQuery i d ds cs raw s ∧
      (n.source = .cached s.answered ∨ n.source = .single false s.answered) ∧ ∀ c ∈ s.output, ∀ t, c.2.type.sql? = some t → GoogleSql.Tree.answerable t = true) := by
  obtain ⟨rep, ds, cs, h1, h2, h3, h4⟩ := step_view_nodes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn => ?_⟩
  obtain ⟨raw, a1, a2, sql, tables, snap, a3, a4, a5, a6, a7, a8⟩ := h4 n hn
  refine ⟨raw, a1, a2, fun hm => ?_⟩
  have hkc : raw.kind.computed = true := by rw [hm]; rfl
  obtain ⟨s, hq, hs⟩ := a6.viewQuery hkc (a7 hkc)
  have hsrc : n.source = .cached s.answered ∨ n.source = .single false s.answered := by
    rw [hs, hm]; cases snap
    · exact .inl rfl
    · exact .inr rfl
  exact ⟨s, ⟨sql, tables, a3, a4, a5, hq⟩, hsrc, a8 hm s hsrc⟩

/-- What is known of the nodes can be asked by the names of their tables: no two nodes own the same name. -/
theorem step_by_names {α : Type} (f : { n // n ∈ d.nodes } → Option α) : ∃ k : String → Option α, ∀ n, ∀ m ∈ n.1.source.names n.1.name, k m = f n := by
  classical
  refine ⟨fun m => (d.nodes.attach.find? fun n => decide (m ∈ n.1.source.names n.1.name)).bind f, fun n m hm => ?_⟩
  obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨n, List.mem_attach _ n, by simpa using hm⟩ : (d.nodes.attach.find? fun n => decide (m ∈ n.1.source.names n.1.name)).isSome)
  have hnd := step_owns h
  rw [Delivered.trees, GoogleSql.Tree.Stages.names, List.flatMap_map] at hnd
  have : n' = n := Subtype.ext (owner_unique hnd n'.2 n.2 (by simpa using List.find?_some hn') hm)
  simp only [hn', Option.bind_some, this]

/-- **What is established holds whatever stored or computed rows the materialized views give.**

題名: 渡された形式モデルで成り立つことは、どのマテリアライズドビューも、成果物の SQL の問い合わせの結果を、保存した値か計算した値で与えるどの実行でも成り立つ

依存閉包のマテリアライズドビューのそれぞれについて、もとの問い合わせ `k` がある。それは、成果物の SQL への解析器の答えを読んだ文で、保存した値と計算した値の違いは、まだ書き加えていない（`KeptQuery`）。
契約がプロジェクトの定数にあるとおりで、外部の処理がその契約に従い、形式モデルのどの実行も失敗せず、対象の行が `post` を満たすとする。すると、どのノードもビューであるのでなければ、`k` で述べたどの実行（`GoogleSql.Tree.Nodes.KeptEv`）も失敗せず、対象の行は `post` を満たす。

この実行では、マテリアライズドビューを読むたびに、`k` に許される結果の行の、値のそれぞれが、計算したままか、保存した後の値である。作成と更新の計算も、対象のマテリアライズドビューの行も、`k` のものである。どの列の型も、その違いを式に書けるものであることは、変換の検査から分かり、仮定しない。

述べていないこと: BigQuery が、保存した行と計算した行を、値ごとに、このとおりに返すこと。`k` で述べた実行が、必ずあること。期限で行が消えることは、`k` の問い合わせに、書き加えたまま残る。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `k` — ノードの文の名前ごとの、もとの問い合わせ
* `raw` — 成果物から読み取ったノード
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `all` — プロジェクトの契約の定数
* `E` — 日付と、外部の処理の答え
* `F` — すべての列を持つ入力テーブル
* `post` — 対象の行について成り立つべきこと
* `res` — ノードを順に実行した後の、名前の内容か、エラー -/
theorem step_kept_run : ∃ rep ds cs, ∃ k : String → Option Stmt, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    (∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (raw.kind = .materializedView → ∃ s, k n.name = some s ∧ KeptQuery i d ds cs raw s ∧
      (n.source = .cached s.answered ∧ k (GoogleSql.Core.refreshOf n.name) = some s ∨ n.source = .single false s.answered))) ∧
    ∀ (p : String → GoogleSql.Core.Branch) {all : List GoogleSql.Core.Contract} (_ : d.ContractsOk all) {E : RunWorld} (_ : E.Conforms (d.declsAt all p).contracts)
      {U : Type} {F : FullTables U} (_ : F.Fits (d.inputs ++ d.present p)) (_ : (d.declsAt all p).Fits F.kept) {post : Table → Prop}
      (_ : ∀ E', E.Varies E' → GoogleSql.Core.Closure.Holds E' (d.stages.closure p) (d.trees.final d.target) F.kept post) {res}
      (_ : GoogleSql.Tree.Nodes.KeptEv (GoogleSql.Tree.keeping (fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) k) F.stored (fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) [] (d.trees.nodes p) res),
      (∀ x ∈ d.trees.nodes p, x.isView = true) ∨ ∃ its t, res = .ok its ∧ its.lookup (d.trees.final d.target) = some (.table t) ∧ post t := by
  classical
  obtain ⟨rep, ds, cs, h1, h2, h3, h4⟩ := step_kept_queries h
  have h5 : ∀ n : { n // n ∈ d.nodes }, ∃ y : RawNode × Option Stmt, y.1 ∈ rep.reading.extraction.content.nodes ∧ y.1.name = n.1.name ∧ (y.1.kind = .materializedView → y.2.isSome) ∧
      ∀ s, y.2 = some s → KeptQuery i d ds cs y.1 s ∧ (n.1.source = .cached s.answered ∨ n.1.source = .single false s.answered) ∧
        ∀ c ∈ s.output, ∀ t, c.2.type.sql? = some t → GoogleSql.Tree.answerable t = true := fun n => by
    obtain ⟨raw, a1, a2, a3⟩ := h4 n.1 n.2
    by_cases hm : raw.kind = .materializedView
    · obtain ⟨s, a4⟩ := a3 hm
      exact ⟨(raw, some s), a1, a2, fun _ => rfl, fun _ e => by cases e; exact a4⟩
    · exact ⟨(raw, none), a1, a2, fun e => absurd e hm, nofun⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h5
  obtain ⟨k, key⟩ := step_by_names h fun n => (f n).2
  refine ⟨rep, ds, cs, k, h1, h2, h3, fun n hn => ?_, fun p all ha E hE U F hF hf' post H res hv => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hf ⟨n, hn⟩
    refine ⟨_, a1, a2, fun hm => ?_⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (a3 hm)
    obtain ⟨b1, b2, -⟩ := a4 s hs
    rcases b2 with b2 | b2
    · exact ⟨s, (key ⟨n, hn⟩ _ (by dsimp only; rw [b2]; simp [GoogleSql.Tree.Stage.names, GoogleSql.Tree.Stage.made])).trans hs, b1, .inl ⟨b2, (key ⟨n, hn⟩ _ (by dsimp only; rw [b2]; simp [GoogleSql.Tree.Stage.names, GoogleSql.Tree.Stage.made])).trans hs⟩⟩
    · exact ⟨s, (key ⟨n, hn⟩ _ (by dsimp only; rw [b2]; simp [GoogleSql.Tree.Stage.names, GoogleSql.Tree.Stage.made])).trans hs, b1, .inr b2⟩
  · refine GoogleSql.Tree.Pipeline.kept_preserved ((step_sound h h3).converts p) (treeDecls_conforms ha hE cs) (treeDecls_fits hf' cs) (FullTables.ok hF cs) (answers_free (cs := cs) rfl) (fun x hx G e => ?_) H hv
    obtain ⟨s₀, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
    obtain ⟨-, b2, b3⟩ := (hf ⟨n, hn⟩).2.2.2 s₀ ((key ⟨n, hn⟩ _ (GoogleSql.Tree.Stage.nodes_names hxy)).symm.trans e')
    dsimp only at b2 hxy
    rcases b2 with b2 | b2 <;> rw [b2] at hxy <;> simp only [GoogleSql.Tree.Stage.nodes, List.mem_cons, List.not_mem_nil, or_false] at hxy
    · rcases hxy with rfl | rfl <;> exact ⟨rfl, .inr ⟨s₀, rfl, b3, fun _ _ _ h => h⟩⟩
    · subst hxy; exact ⟨rfl, .inr ⟨s₀, rfl, b3, fun _ _ _ h => h⟩⟩

end

end Flowtract.Translate

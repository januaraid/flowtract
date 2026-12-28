import Flowtract.Adapter.Usable
import Flowtract.Translate.Followed
import Flowtract.Translate.Graph

/-!
# Flowtract.Translate.Connected — what the checks between nodes mean for a delivered translation

`crossFault?` compares the nodes with one another after all of them are read. This file says what a delivered translation has because it passed: no view whose value
can depend on the default time zone is computed for a statement behind `SET @@time_zone` (`step_zone_views`).
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Descriptors Msg)
open Flowtract.GoogleSql.Tree (Scope)

variable {sha : ByteArray → String} {i : StepInput}

/-! ## Views that a statement computes -/

/-- 意味: 変換したノードが、論理ビューかマテリアライズドビューであること。 -/
def CoreNode.Shown (n : CoreNode) : Prop := n.kind = Adapter.kindName .view ∨ n.kind = Adapter.kindName .materializedView

/-- 意味: 渡された変換 `d` で、`t` という名前のものを読む文が計算するビューの 1 つが `v` であること。`t` がビューなら、それ自身と、それが読むビューと、そのまた先のビューである。 -/
inductive Computes (d : Delivered) (t : String) : CoreNode → Prop where
  | self {v : CoreNode} (hv : v ∈ d.nodes) (hs : v.Shown) (ht : v.name = t) : Computes d t v
  | through {u v : CoreNode} (h : Computes d t u) (hv : v ∈ d.nodes) (hs : v.Shown) (hr : v.name ∈ u.reads) : Computes d t v

/-- 意味: 文 `sql` とその答え `m` を、`SET @@time_zone` が無いものとして見ると、`@@time_zone` を読まず、関数の呼び出し、型の変換、定数のどれも、既定のタイムゾーンによりうるものに当たらないこと。
関数を作る文については、何も言わない。その本体は、呼び出す文で見る。`s` は、文の前に見えるもの。 -/
def Unzoned (s : Scope) (sql : String) (m : Msg) : Prop :=
  let s := { s with zone := none }
  GoogleSql.Tree.makesFunction (s.placed sql m) = false → GoogleSql.Tree.readsZone m = false ∧ GoogleSql.Tree.codeDepends (s.zoned (GoogleSql.Tree.unplaced (s.placed sql m))) = false ∧
    (∀ l ∈ GoogleSql.Tree.literals (s.placed sql m), GoogleSql.Tree.literalDepends sql l = false) ∧ GoogleSql.Tree.structDepends sql (s.placed sql m) = false

/-- 意味: ノード `raw` の SQL に、既定のタイムゾーンによりうるものが無いこと。クエリだけを送るノードでは、そのクエリについて言う。スクリプトを送るノードでは、関数を作る文と、DEFAULT の無い DECLARE（値は NULL）を除く、どの文についても言う。 -/
def ZoneFree (i : StepInput) (d : Delivered) (ds : Descriptors) (cs : List ContractDecl) (raw : RawNode) : Prop :=
  OfQuery i d (fun _ sql m => (∀ c ∈ GoogleSql.Tree.callsOf m, GoogleSql.Tree.callDepends c = false) ∧ (∀ c ∈ GoogleSql.Tree.castsOf m, GoogleSql.Tree.castDepends c = false) ∧
      GoogleSql.Tree.readsZone m = false ∧ (∀ l ∈ GoogleSql.Tree.literals m, GoogleSql.Tree.literalDepends sql l = false) ∧ GoogleSql.Tree.structDepends sql m = false) ds cs raw ∧
    OfScripts i d (OfStatements fun _ z => z.item.kind.blank = false → Unzoned z.before z.item.sql z.answer) ds cs raw

theorem unzoned_of {env : GoogleSql.Tree.Env} {s : Scope} {it : GoogleSql.Tree.Script.Item} {m : Msg} {r : List GoogleSql.Tree.Command × Scope}
    (h : it.read env s m = .ok r) (hb : it.kind.blank = false) (h1 : s.zone = none → GoogleSql.Tree.zonePremise ∉ r.2.notes) (h2 : GoogleSql.Tree.zoneAsked ∉ r.2.notes) :
    Unzoned s it.sql m := fun hf => GoogleSql.Tree.environment_unnoted rfl hf (GoogleSql.Tree.item_unzoned h hb h1 h2)

/-- 意味: `viewsNoting` の 1 歩。 -/
def noting (ps : List String) (vs : List String) (d : Done) : List String :=
  if (d.raw.kind == .view || d.raw.kind == .materializedView) && (ps.any d.notes.contains || d.reads.any vs.contains) then vs ++ [d.raw.name] else vs

theorem noting_mono (ps : List String) : ∀ (l : List Done) (vs : List String), vs ⊆ l.foldl (noting ps) vs
  | [], _ => fun _ h => h
  | d :: l, vs => fun v h => noting_mono ps l _ (by
    unfold noting; split
    · exact List.mem_append_left _ h
    · exact h)

theorem noting_later (ps : List String) : ∀ (l : List Done) (vs : List String) {v : String}, v ∈ l.foldl (noting ps) vs → v ∈ vs ∨ v ∈ l.map (·.raw.name)
  | [], _, _, h => .inl h
  | d :: l, vs, v, h => by
    rcases noting_later ps l _ h with h | h
    · unfold noting at h
      split at h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons.2 (.inl (List.mem_singleton.1 h)))
      · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

theorem noting_in {ps vs : List String} {d : Done} (hk : (d.raw.kind == .view || d.raw.kind == .materializedView) = true)
    (h : ps.any d.notes.contains = true ∨ d.reads.any vs.contains = true) : d.raw.name ∈ noting ps vs d := by
  unfold noting
  rw [hk, Bool.true_and, ite_eq_left (Bool.or_eq_true_iff.2 h)]
  exact List.mem_append_right _ (List.mem_singleton.2 rfl)

/-- A view that notes a premise, or that reads a view of the list, is in the list, if every name stands before the nodes that read it. -/
theorem viewsNoting_closed {ps : List String} {done : List Done} (hnd : (done.map (·.raw.name)).Nodup)
    (ho : ∀ e ∈ done, ∀ t ∈ e.reads, t ∈ done.map (·.raw.name) → (done.map (·.raw.name)).idxOf t < (done.map (·.raw.name)).idxOf e.raw.name)
    {e : Done} (he : e ∈ done) (hk : e.raw.kind.computed = true) (h : (∃ p ∈ ps, p ∈ e.notes) ∨ ∃ t ∈ e.reads, t ∈ viewsNoting ps done) :
    e.raw.name ∈ viewsNoting ps done := by
  have hk : (e.raw.kind == .view || e.raw.kind == .materializedView) = true := by
    cases h : e.raw.kind <;> rw [h] at hk <;> first | rfl | cases hk
  have key : viewsNoting ps = fun l => l.foldl (noting ps) [] := rfl
  rw [key] at h ⊢
  obtain ⟨l, l', rfl⟩ := List.append_of_mem he
  have hh : ps.any e.notes.contains = true ∨ e.reads.any (l.foldl (noting ps) []).contains = true := by
    rcases h with ⟨p, hp, hm⟩ | ⟨t, ht, hm⟩
    · exact .inl (List.any_eq_true.2 ⟨p, hp, List.contains_iff_mem.2 hm⟩)
    · refine .inr (List.any_eq_true.2 ⟨t, ht, List.contains_iff_mem.2 ?_⟩)
      dsimp only at hm
      rw [List.foldl_append] at hm
      refine (noting_later ps _ _ hm).resolve_right fun hl => ?_
      have hlt := ho e he t ht (by rw [List.map_append]; exact List.mem_append_right _ hl)
      rw [List.map_append] at hnd hlt
      obtain ⟨-, -, hdis⟩ := List.nodup_append.1 hnd
      have h1 : t ∉ l.map (·.raw.name) := fun h => hdis _ h _ hl rfl
      have h2 : e.raw.name ∉ l.map (·.raw.name) := fun h => hdis _ h _ List.mem_cons_self rfl
      rw [List.idxOf_append, List.idxOf_append, ite_eq_right h1, ite_eq_right h2, List.map_cons, List.idxOf_cons_self] at hlt
      omega
  dsimp only
  rw [List.foldl_append, List.foldl_cons]
  exact noting_mono ps _ _ (noting_in hk hh)

/-- **What the check for the time zone means.**

題名: 時刻帯の検査を通った並びでは、値が既定のタイムゾーンによりうるビューを、`SET @@time_zone` の後の文が読むことは無く、ビュー自身の `SET @@time_zone` の後に、値が既定のタイムゾーンによりうる文も無い

変数:
* `done` — 読み終えたノードの並び
* `e` — その 1 つ
* `v` — ビューの名前 -/
theorem zoneFault?_none {done : List Done} (h : zoneFault? done = none) {e : Done} (he : e ∈ done) :
    (e.raw.kind.computed = true → GoogleSql.Tree.zoneAsked ∉ e.notes) ∧
      ∀ v, GoogleSql.Tree.underZone v ∈ e.notes → v ∉ viewsNoting [GoogleSql.Tree.zonePremise] done := by
  unfold zoneFault? at h
  split at h
  · cases h
  · rename_i h1
    have h1 := List.find?_eq_none.1 h1 e he
    have h2 := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) e he
    refine ⟨fun hk hm => h1 (by rw [hk, List.contains_iff_mem.2 hm]; rfl), fun v hv hm => h2 ?_⟩
    exact List.find?_isSome.2 ⟨v, hm, List.contains_iff_mem.2 hv⟩

/-- **No view that depends on the default time zone is computed behind `SET @@time_zone`.**

題名: 渡された変換では、`SET @@time_zone` の後の文が計算するビューの SQL に、既定のタイムゾーンによりうるものは無い。ビューのノード自身の `SET @@time_zone` の後の文にも、DEFAULT の無い DECLARE（値は NULL）を除いて無い

ビューの問い合わせは、読む側の文の一部として動く。そのとき、読む側のスクリプトが決めたタイムゾーンが使われるかを、公式の文書は述べていない。だから、使われても使われなくても
値の変わらないビューだけを受け付ける。スクリプトの関数の本体は、テーブルもビューも読まない（読むものは、作る文で断る）。ビューを作るスクリプトの `SET` は、読む側の文には及ばない。

述べていないこと: 既定のタイムゾーンによりうる関数、型の変換、定数の見分け方（`GoogleSql.Tree.callDepends` など）が正しいこと。解析器の答えが、文の読むテーブルをすべて挙げること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `n` — 変換したノード
* `raw` — 成果物から読み取った、同じ名前のノード
* `z` — 読んだ文の 1 つ。例: `SET @@time_zone = 'Asia/Tokyo'` の後の `SELECT … FROM v`
* `c` — 文の、テーブルを挙げる所
* `t` — そのテーブルの名前
* `v` — `t` を読む文が計算するビュー -/
theorem step_zone_views {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
        OfScripts i d (OfStatements fun _ z => z.before.zone.isSome = true →
          (∀ c ∈ GoogleSql.Tree.tablesOf z.answer, ∀ t, GoogleSql.Tree.tableNamed c = some t → ∀ v, Computes d t v →
            ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = v.name ∧ ZoneFree i d ds cs raw) ∧
          (n.Shown → z.item.kind.blank = false → Unzoned z.before z.item.sql z.answer)) ds cs raw := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? viewFault? at hc
  have hz' := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).1).1).1).1).1).1).1
  have hnames : d.nodes.map (·.name) = done.map (·.raw.name) := by simpa [Function.comp_def] using congrArg (List.map (·.1)) hd.same
  have hnd : (done.map (·.raw.name)).Nodup := hnames ▸ (List.nodup_append.1 (step_names_apart h)).1
  -- the finished node of a delivered one
  have of : ∀ n ∈ d.nodes, ∃ e ∈ done, e.raw.name = n.name ∧ e.reads = n.reads ∧ (n.Shown → e.raw.kind.computed = true) := by
    intro n hn
    have := List.mem_map_of_mem (f := fun n : CoreNode => (n.name, n.kind, n.reads)) hn
    rw [hd.same] at this
    obtain ⟨e, he, e1⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq] at e1
    obtain ⟨sql, hm, -⟩ := hd.read e he
    obtain ⟨-, -, -, -, -, -, -, -, hcons, -, hcl, -, hu, -⟩ := Adapter.delivered_target _ _ _ hf.delivered hf.report hf.target
    refine ⟨e, he, e1.1, e1.2.2, fun hs => ?_⟩
    have hC : e.raw.name ∈ f.static.tr.closure := hf.names ▸ List.mem_map_of_mem (f := fun x : RawNode × String => x.1.name) hm
    have sup : Adapter.supportedNodeKind e.raw.kind = true := by
      cases hk : Adapter.supportedNodeKind e.raw.kind with
      | true => rfl
      | false =>
        have := Adapter.closureUnsupported_complete _ hcons.unique _ e.raw (hf.nodes _ hm).1 hC ("node kind", Adapter.kindName e.raw.kind) (by
          unfold RawNode.unsupported
          rw [hk]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton.2 rfl)))
        rw [hu] at this
        cases this
    unfold CoreNode.Shown at hs
    rw [← e1.2.1] at hs
    cases hk : e.raw.kind <;> rw [hk] at hs sup <;> first | rfl | (exfalso; revert hs; decide) | (cases sup)
  have ho : ∀ e ∈ done, ∀ t ∈ e.reads, t ∈ done.map (·.raw.name) → (done.map (·.raw.name)).idxOf t < (done.map (·.raw.name)).idxOf e.raw.name := by
    intro e he t ht hm
    have := List.mem_map_of_mem (f := fun e : Done => (e.raw.name, Adapter.kindName e.raw.kind, e.reads)) he
    rw [← hd.same] at this
    obtain ⟨n, hn, e1⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq] at e1
    rw [← hnames] at hm ⊢
    obtain ⟨_, _, -, -, hdecl⟩ := step_reads_declared h
    obtain ⟨raw, -, -, hd', hr, -⟩ := hdecl n hn
    rw [← e1.1]
    exact (step_needed h).2 n hn t (hd' ▸ (hr t (e1.2.2 ▸ ht)).1) hm
  -- a view that a listed one computes is listed, so a view that is not listed computes none that is
  have up : ∀ t v, Computes d t v → t ∉ viewsNoting [GoogleSql.Tree.zonePremise] done → v.name ∉ viewsNoting [GoogleSql.Tree.zonePremise] done := by
    intro t v hv hn
    have key : v ∈ d.nodes ∧ v.Shown ∧ v.name ∉ viewsNoting [GoogleSql.Tree.zonePremise] done := by
      induction hv with
      | self hv hs ht => exact ⟨hv, hs, ht ▸ hn⟩
      | through _ hv hs hr ih =>
        refine ⟨hv, hs, fun hm => ih.2.2 ?_⟩
        obtain ⟨e, he, e1, e2, e3⟩ := of _ ih.1
        exact e1 ▸ viewsNoting_closed hnd ho he (e3 ih.2.1) (.inr ⟨_, e2 ▸ hr, hm⟩)
    exact key.2.2
  have free : ∀ v ∈ d.nodes, v.Shown → v.name ∉ viewsNoting [GoogleSql.Tree.zonePremise] done →
      ∃ raw ∈ f.static.report.reading.extraction.content.nodes, raw.name = v.name ∧ ZoneFree i d ds f.contracts raw := by
    intro v hv hs hn
    obtain ⟨e, he, e1, -, e3⟩ := of v hv
    have h1 : GoogleSql.Tree.zonePremise ∉ e.notes := fun hm =>
      hn (e1 ▸ viewsNoting_closed hnd ho he (e3 hs) (.inl ⟨_, List.mem_singleton.2 rfl, hm⟩))
    have h2 := (zoneFault?_none hz' he).1 (e3 hs)
    obtain ⟨sql, hm, hq, -⟩ := hd.read e he
    refine ⟨e.raw, (hf.nodes _ hm).1, e1, fun hq' => ?_, fun hq' => ?_⟩
    · obtain ⟨⟨r, m, a1, a2, a3, -⟩, -⟩ := hq.1 hq'
      exact ⟨sql, e.tables, r, m, hd.readWith hf he, (hf.nodes _ hm).2.1, a1, a2, GoogleSql.Tree.unnoted fun h => h1 (a3 h)⟩
    · obtain ⟨hs, -, ha⟩ := hd.scripted hf he hq'
      refine ⟨e.tables, hs, fun path before texts hp z hz hb => ?_⟩
      obtain ⟨_, _, hj, hk, -⟩ := ha path before texts hp
      exact unzoned_of hz.does hb (fun _ h => h1 (hk.notes ((hj.noted hz).1 _ h))) (fun h => h2 (hk.notes ((hj.noted hz).1 _ h)))
  refine ⟨_, ds, _, hf.report, hds, hf.contracts, fun n hn => ?_⟩
  obtain ⟨e, he, e1, -, e3⟩ := of n hn
  obtain ⟨sql, hm, -⟩ := hd.read e he
  refine ⟨e.raw, (hf.nodes _ hm).1, e1, fun hq' => ?_⟩
  obtain ⟨hs, -, ha⟩ := hd.scripted hf he hq'
  refine ⟨e.tables, hs, fun path before texts hp z hz hzone => ⟨fun c hc t ht v hv => ?_, fun hs hb => ?_⟩⟩
  all_goals obtain ⟨_, _, hj, hk, -⟩ := ha path before texts hp
  · have h1 := (zoneFault?_none hz' he).2 t (hk.notes ((hj.noted hz).1 _ (GoogleSql.Tree.item_underZone hz.does hzone hc ht)))
    have hv' : v ∈ d.nodes ∧ v.Shown := by cases hv <;> exact ⟨‹_›, ‹_›⟩
    exact free v hv'.1 hv'.2 (up t v hv h1)
  · exact unzoned_of hz.does hb (fun e => by rw [e] at hzone; cases hzone) (fun h => (zoneFault?_none hz' he).1 (e3 hs) (hk.notes ((hj.noted hz).1 _ h)))

/-! ## The compile results -/

/-- **A delivered translation was made from usable compile results.**

題名: 渡された変換のもとになった読み取りは、渡された成果物の、使えるコンパイル結果から作ったものである

使えるとは、Dataform では、コンパイラが誤りを報告しておらず、アクションと依存先の名前がどれもプロジェクトから書いてあること（`Dataform.Usable`）、dbt では、どのコンパイル結果も、
役割に合った 1 回の `dbt compile` の結果で、同じプロジェクトの別々の実行のものであること（`Dbt.Usable`）である。

述べていないこと: 成果物が、公式の CLI の、手を加えていない出力であること。dbt の作成の状態のものと増分の状態のものを、取り違えて渡していないこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告 -/
theorem step_compile_results {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧
      Adapter.FromUsable i.readInput rep.reading := by
  obtain ⟨f, _, _, hf, -⟩ := run_noted (step_done h)
  exact ⟨_, hf.report, Adapter.delivered_usable hf.delivered hf.report⟩

/-- **A target that is read after the run reads nothing that earlier runs left.**

題名: 対象がビューなら、それを読む文が計算するどのビューも、前までの実行が残した内容を読まない

対象は、実行が終わってから読まれる。そのときテーブルにあるのは、この実行が書いたものである。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。対象の名前を含む
* `v` — 対象を読む文が計算するビュー
* `t` — `v` が読むもの -/
theorem step_shown_now {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f : Fixed, i.reading.report = some f.static.report ∧ ∀ v, Computes d f.static.tr.name v → ∀ t ∈ v.reads, Adapter.isPastName t = false := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨f, hf.report, fun v hv t ht => ?_⟩
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  have hc := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2).2).1).2).1).1
  unfold shownFault? at hc
  dsimp only at hc
  split at hc
  · rename_i hq
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hq
    generalize done.foldl _ [] = vs at h1 h2
    have closed : ∀ n ∈ d.nodes, n.Shown → (∃ r ∈ n.reads, Adapter.isPastName r = true ∨ r ∈ vs) → n.name ∈ vs := by
      intro n hn hs ⟨r, hr, hp⟩
      have := List.mem_map_of_mem (f := fun n : CoreNode => (n.name, n.kind, n.reads)) hn
      rw [hd.same] at this
      obtain ⟨e, he, e1⟩ := List.mem_map.1 this
      simp only [Prod.mk.injEq] at e1
      have hk : showsEarlier vs e = true := by
        unfold showsEarlier
        rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, List.any_eq_true]
        exact ⟨e1.2.1 ▸ hs, r, e1.2.2 ▸ hr, by simpa using hp⟩
      have := List.all_eq_true.1 h2 e he
      rw [hk] at this
      exact e1.1 ▸ List.contains_iff_mem.1 (by simpa using this)
    have key : v ∈ d.nodes ∧ v.Shown ∧ v.name ∉ vs := by
      clear ht
      induction hv with
      | self hv hs e => exact ⟨hv, hs, fun hm => by rw [e] at hm; simp [hm] at h1⟩
      | through _ hv hs hr ih => exact ⟨hv, hs, fun hm => ih.2.2 (closed _ ih.1 ih.2.1 ⟨_, hr, .inr hm⟩)⟩
    cases hp : Adapter.isPastName t with
    | false => rfl
    | true => exact absurd (closed v key.1 key.2.1 ⟨t, ht, .inl hp⟩) key.2.2
  · cases hc

end Flowtract.Translate

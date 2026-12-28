import Flowtract.Translate.Followed
import Flowtract.GoogleSql.Tree.Script.Begun

/-!
# Flowtract.Translate.Begun — a first run that finds a table without rows

A pipeline that reads what earlier runs left in a table fails in its first run, unless a statement makes the table first. `CREATE TABLE IF NOT EXISTS` before the read is that statement. The
delivered translation states the missing table as one without rows (`Adapter.emptyQuery`) only if `begunFault?` finds every reader behind such a statement; this file says what that gives.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Tree (Scope Opening)

/-- 意味: `x` のノードが始まって読むより前に、テーブル `t` を無ければ作る文が、必ず終わっていること。文を、`x` 自身が読む前に送るか、宣言された依存をたどって必ず先に終わるノードが送る。 -/
inductive BegunBefore (done : List Done) (t : String) : String → Prop
  | own {e : Done} : e ∈ done → t ∈ e.begun → BegunBefore done t e.raw.name
  | after {e : Done} {w : String} : e ∈ done → w ∈ Adapter.awaited e.raw.name e.raw.declaredDeps → BegunBefore done t w → BegunBefore done t e.raw.name

theorem begunBy_sound {t : String} {done : List Done} : ∀ x ∈ begunBy t done, BegunBefore done t x := by
  suffices key : ∀ (l : List Done) (vs : List String), (∀ e ∈ l, e ∈ done) → (∀ x ∈ vs, BegunBefore done t x) →
      ∀ x ∈ l.foldl (fun vs d => if d.begun.contains t || (Adapter.awaited d.raw.name d.raw.declaredDeps).any vs.contains then vs ++ [d.raw.name] else vs) vs, BegunBefore done t x from
    key done [] (fun _ h => h) (by simp)
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons e l ih =>
    intro vs hl hv
    refine ih _ (fun a ha => hl a (List.mem_cons_of_mem _ ha)) ?_
    dsimp only
    split
    · rename_i hc
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hv x hx
      · cases List.mem_singleton.1 hx
        rcases Bool.or_eq_true_iff.1 hc with hc | hc
        · exact .own (hl e List.mem_cons_self) (List.contains_iff_mem.1 hc)
        · obtain ⟨w, h1, h2⟩ := List.any_eq_true.1 hc
          exact .after (hl e List.mem_cons_self) h1 (hv w (List.contains_iff_mem.1 h2))
    · exact hv

/-! ## The statement -/

/-- 意味: 文 `z` が、どの実行でも行われる CREATE TABLE IF NOT EXISTS で、問い合わせも LIKE、COPY、CLONE も無しにテーブル `t` を作ること。そのテーブルを作る、スクリプトの最初の文なら、`Scope.Makes` の条件を満たし、分割とクラスタ化を、作り直すテーブルのものとして残す。 -/
def ReadItem.Begins (env : GoogleSql.Tree.Env) (z : ReadItem) (t : String) : Prop :=
  z.item.gate = none ∧ ∃ c joined, z.item.raw env z.before z.answer = .ok (.create c, joined) ∧ c.name = t ∧ c.mode = "CREATE_IF_NOT_EXISTS" ∧ c.fills = false ∧
    (t ∉ z.before.begun → ∃ o form, z.before.Makes c o form ∧ (t, form) ∈ z.does.2.replaced)

theorem item_begins {env : GoogleSql.Tree.Env} {z : ReadItem} (h : z.item.read env z.before z.answer = .ok z.does) {t : String}
    (ht : t ∈ z.item.begins env z.before z.answer) : z.Begins env t := by
  unfold GoogleSql.Tree.Script.Item.begins at ht
  split at ht
  · cases ht
  split at ht
  · rename_i ddl c joined hk hg hr
    split at ht
    · rename_i ho
      cases List.mem_singleton.1 ht
      obtain ⟨x, h1, h2, h3⟩ := GoogleSql.Tree.item_leaves h
      unfold GoogleSql.Tree.Script.Item.steps at h1
      rw [hk] at h1
      dsimp only at h1
      rw [hr] at h1
      obtain ⟨a, h0, h1⟩ := GoogleSql.Tree.bind_ok.1 h1
      cases h0
      obtain ⟨y, h4, h5⟩ := GoogleSql.Tree.bind_ok.1 h1
      obtain ⟨hi, ho⟩ := Bool.and_eq_true_iff.1 ho
      have h4 := ((ite_eq_right (by simpa using hi)).trans (ite_eq_left ho)).symm.trans h4
      obtain ⟨-, hf, more, e, hm⟩ := Scope.beginOf_ok h4
      obtain ⟨_, -, h5⟩ := GoogleSql.Tree.bind_ok.1 h5
      refine ⟨hg, c, joined, hr, rfl, Scope.opens_mode ho, hf, fun hn => ?_⟩
      rcases hm with ⟨-, hm⟩ | ⟨o, form, rfl, hm⟩
      · exact absurd (List.contains_iff_mem.1 hm) hn
      · refine ⟨o, form, hm, ?_⟩
        cases h5
        rw [h2, e]
        exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    · cases ht
  · cases ht

theorem ItemIn.begun {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') {x : String} (hx : x ∈ s'.begun) :
    x ∈ s.begun ∨ ∃ z, ItemIn t j k s its z ∧ x ∈ z.item.begins t.env z.before z.answer := by
  induction h with
  | nil => exact .inl hx
  | cons h1 h2 h3 _ ih =>
    rcases ih hx with hx | ⟨z, hz, hx⟩
    · rw [GoogleSql.Tree.item_begun (Desk.reads_ok h3)] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl hx
      · exact .inr ⟨_, .here h1 h2 h3, hx⟩
    · exact .inr ⟨z, .later h1 h2 h3 hz, hx⟩

theorem JobIn.begun {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') {x : String} (hx : x ∈ s'.begun) :
    x ∈ s.begun ∨ ∃ z, JobIn t j s texts z ∧ x ∈ z.item.begins t.env z.before z.answer := by
  induction h with
  | nil => exact .inl hx
  | cons h1 h2 h3 h4 _ ih =>
    rcases ih hx with hx | ⟨z, hz, hx⟩
    · rcases ItemIn.begun h4 hx with hx | ⟨z, hz, hx⟩
      · exact .inl hx
      · exact .inr ⟨z, .here h1 h2 h3 hz, hx⟩
    · exact .inr ⟨z, .later h1 h2 h3 h4 hz, hx⟩

/-! ## The delivered translation -/

theorem begunFault?_none {done : List Done} (h : begunFault? done = none) {d : Done} (hd : d ∈ done) (hp : Adapter.isPastName d.raw.name = true) (hb : d.raw.begun = true) :
    (∀ e ∈ done, (Adapter.isSeenName e.raw.name = false ∧ e.touches d.raw.name = true) ∨ drawnOf (Adapter.pastTable d.raw.name) done e = true → BegunBefore done (Adapter.pastTable d.raw.name) e.raw.name) ∧
      ∀ e ∈ done, e.raw.name = Adapter.pastTable d.raw.name → queryOnly e.raw = true → ∀ a ∈ done, ∀ r ∈ a.replaced, r.1 = Adapter.pastTable d.raw.name → r.2.isSome = true ∧ e.form = r.2 := by
  have := List.findSome?_eq_none_iff.1 h d hd
  simp only [hp, hb, Bool.not_true, Bool.false_eq_true, ite_false, Option.or_eq_none_iff, Option.map_eq_none_iff, List.find?_eq_none] at this
  refine ⟨fun e he hr => ?_, fun e he hn hq a ha r hr ht => ?_⟩
  · refine begunBy_sound _ (List.contains_iff_mem.1 ?_)
    rcases hr with ⟨h1, h2⟩ | hr
    · simpa [h1, h2] using this.2.1 e he
    · simpa [hr] using this.1 e he
  · have := this.2.2 e he
    simp only [hn, beq_self_eq_true, hq, Bool.true_and, List.any_eq_true, not_exists, not_and] at this
    have := this a ha r hr
    simp only [ht, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or, Classical.not_not, Option.isNone_iff_eq_none] at this
    exact ⟨Option.isSome_iff_ne_none.2 this.1, this.2⟩

variable {sha : ByteArray → String} {i : StepInput}

/-- **Where a missing table is said to have no rows, a statement of the project has made it so.**

題名: 渡された変換が、前までの実行が残した内容を、テーブルの無い実行では行の無いものとするなら、その内容を読むどのノードの読む文よりも、テーブルを順序なしで読むノードがあればそのノードとテーブルを作るノードよりも先に、テーブルを無ければ作る CREATE TABLE IF NOT EXISTS が必ず動く

そのノードは、`done` の `d` で、`d.raw.begun` が真のもの（`Adapter.emptyQuery`）。作る文を送るノードは、作成、更新、全件更新のどのスクリプトでも、それを送る。文は、IF の中になく、宣言された列だけを持つテーブルを作り、
そのテーブルを読む文より先にある（`Scope.Makes`）。この文を除いたスクリプトが同じ結果になることは、`begun_script` が述べる。
テーブルを作るノードが閉包にあり、問い合わせ 1 つで作るなら、分割とクラスタ化は、その文と同じである。文の並びで作るノードについては、`step_replaced` が述べる。

述べていないこと: テーブルが無いとツールが見たときの文を送るか、在ると見たときの文を送るか。証明目標は、どちらも含む。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `f` — どの回の答えにも同じに決まるもの。成果物のノードと契約を含む
* `ds` — 記述子
* `done` — 読み終えたノードの並び
* `p` — 前までの実行が残した内容を表すノード。例: `p.mart.final (before)`
* `e` — それを読むノードか、テーブルを作るノード
* `a` — 作る文を送るノード
* `t` — `a` が、無ければ作るテーブル。例: `p.mart.final`
* `path`、`before`、`texts` — 実行の種類、最初の文の前に見えるもの、ジョブの文字列
* `z` — 作る文
* `r` — テーブルと、作る文が求める分割とクラスタ化 -/
theorem step_begun {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ Finished ds i.responses f d done ∧
      (∀ p ∈ done, Adapter.isPastName p.raw.name = true → p.raw.begun = true →
        (∀ e ∈ done, (Adapter.isSeenName e.raw.name = false ∧ e.touches p.raw.name = true) ∨ drawnOf (Adapter.pastTable p.raw.name) done e = true → BegunBefore done (Adapter.pastTable p.raw.name) e.raw.name) ∧
        ∀ e ∈ done, e.raw.name = Adapter.pastTable p.raw.name → queryOnly e.raw = true → ∀ a ∈ done, ∀ r ∈ a.replaced, r.1 = Adapter.pastTable p.raw.name → r.2.isSome = true ∧ e.form = r.2) ∧
      ∀ a ∈ done, queryOnly a.raw = false → Scripted i d ds f.contracts a.raw a.tables ∧
        ∀ t ∈ a.begun, ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env a.tables a.raw) (aroundTables a.raw a.tables) a.raw path before texts →
          ∃ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env a.tables a.raw path) 0 before texts z ∧ z.Begins (d.treeDecls f.contracts).env t := by
  obtain ⟨f, ds, done, hf, hds, hd⟩ := run_noted (step_done h)
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  have hc := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2).2).1).2).2
  refine ⟨f, ds, done, hf.report, hds, hd, fun p hp h1 h2 => begunFault?_none hc hp h1 h2, fun a ha hq => ?_⟩
  obtain ⟨hs, -, hall⟩ := hd.scripted hf ha hq
  refine ⟨hs, fun t ht path before texts hsent => ?_⟩
  obtain ⟨cs, s, hj, hk, -⟩ := hall path before texts hsent
  have h0 : before.begun = [] := by
    cases hsent <;> rfl
  rcases JobIn.begun hj (hk.begun ht) with h1 | ⟨z, hz, h1⟩
  · rw [h0] at h1; cases h1
  · exact ⟨z, hz, item_begins hz.does h1⟩

end Flowtract.Translate

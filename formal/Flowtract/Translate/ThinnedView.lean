import Flowtract.Translate.KeptViews
import Flowtract.Translate.Meanwhile
import Flowtract.Translate.BranchesRun
import Flowtract.GoogleSql.Tree.Script.LoneLoss

/-!
# Flowtract.Translate.ThinnedView — the query of a view as it was read, with rows gone by age, and the tree that is delivered for it

What is said here of a view names nothing Flowtract added: the query is the one that was read from the artifact (`ReadView`), for a view that is sent
with other SQL the one statement of the script that is left. `Origin.readView`: whatever rows that can expire are gone where a reader, or the refresh of
the view, evaluates that query, the delivered tree permits the result.
-/

namespace Flowtract.Translate

open Adapter (RawNode)
open Flowtract.GoogleSql.Tree (Stmt Command Meaning Tables)
open Flowtract.GoogleSql.Core (RunWorld Err Value Each)

/-- **The query of a view, as it was read.** Nothing Flowtract added is in it.

意味: 論理ビューかマテリアライズドビューのノード `n` の、成果物の SQL への答えを読んだとおりの問い合わせが `q` で、その中の名前を、`σ` の名前の内容として読み、ビューの行自身は、期限 `e` で消えうること。
送るのがクエリだけなら、`sql` から作った要求への答えを読んだもの。ほかの文も送るなら、送る文を読んだ並びの中の 1 つの文の問い合わせで、その文がビューを作るなら、ビューの行が自分の期限で消えることは無い。 -/
def ReadView (desk : String → Desk) (tables : List Schema.Table) (moved : List String) (n : RawNode) (sql : String) (q : Stmt) (σ : String → String) (e : Schema.Expiry) : Prop :=
  (queryOnly n = true ∧ Answers (desk "").ds (desk "").responses (desk "").contracts (desk "").env tables n.name (n.wholeText sql) q ∧ σ = now moved ∧ e = n.expires) ∨
    queryOnly n = false ∧ σ = (startOf n moved tables).names.now ∧ e = .never ∧ ∃ texts cs st x, jobsOf { n with contract := [] } [] .create = .ok texts ∧
      Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs st ∧ x ∈ (tableScript n (startOf n moved tables) texts).all st cs ∧ x.asks = some q ∧
      (x.isBeside = false → (x.leaves n.name none).isSome = true → q.fades n.expires = none)

/-- **What one evaluation of the query of a view gives while rows go anywhere.**

意味: 文 `r` のために、ビューの、読んだとおりの問い合わせ `q` を 1 回計算した結果として許されるもの。走査のそれぞれは、宣言 `tables` の期限で消えうる行のいくつかを欠いてよく、結果の行も、期限 `e` で消えうるものは、
いくつ消えていてもよい（`GoogleSql.Tree.Stmt.Thinned`）。`S` は、文に見えるテーブルの内容で、`q` の名前は、`σ` の名前の内容を読む。期限つきのテーブルの内容は、宣言のとおりか（`Conforms`）、値を持つ列のすべてに値を持つ行であるとする。 -/
def ThinnedView (D : GoogleSql.Tree.Decls) (E : RunWorld) (tables : List Schema.Table) (σ : String → String) (e : Schema.Expiry) (q : Stmt) (r : String) (S : Tables) (res : Except Err (List (List Value))) : Prop :=
  (∀ t ∈ tables, ∀ f, fadingOf t = some f → Conforms t (S (σ t.table)) ∨ ∀ l, S (σ t.table) (.ok l) → f.Full l) ∧
    q.Thinned (GoogleSql.Tree.meaning D (E.at r) r) (E.at r).env.now (fadingIn tables) e (fun m => S (σ m)) res

/-- 意味: 文 `r` に、マテリアライズドビューの、読んだとおりの問い合わせ `q` から来る行として許されるもの。`ThinnedView` の許す結果の値のそれぞれが、計算したままか、保存した後の値である。エラーは、`q` のエラーである。 -/
def ThinnedCache (D : GoogleSql.Tree.Decls) (E : RunWorld) (tables : List Schema.Table) (σ : String → String) (e : Schema.Expiry) (q : Stmt) (r : String) (S : Tables) : Except Err (List (List Value)) → Prop
  | .ok t => ∃ t₀, ThinnedView D E tables σ e q r S (.ok t₀) ∧ Each (GoogleSql.Tree.EitherRow q.output) t₀ t
  | .error x => ThinnedView D E tables σ e q r S (.error x)

section
variable {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {n : RawNode} {source : GoogleSql.Tree.Stage} {D : GoogleSql.Tree.Decls}

theorem losing_output (s : Stmt) : (losing n tables s).output = s.output := by
  simp only [losing, Stmt.lossy_eq]
  unfold Stmt.loseRows
  split <;> rfl

theorem reading_output (q : GoogleSql.Core.Rel) (s : Stmt) : (reading moved q s).output = s.output := by unfold reading; split <;> rfl

/-- The names a script finds are never the working table of a recursion, and it reads that table by its own name. -/
theorem startOf_working (hw : ∀ t ∈ tables, t.table ≠ GoogleSql.Core.workName) :
    (startOf n moved tables).names.now GoogleSql.Core.workName = GoogleSql.Core.workName ∧ ∀ m, (startOf n moved tables).names.now m = GoogleSql.Core.workName → m = GoogleSql.Core.workName := by
  refine ⟨(start_now fun h => ?_).1, fun m h => ?_⟩
  · obtain ⟨t, ht, e⟩ := List.mem_map.1 h
    exact hw t ht e
  · unfold GoogleSql.Tree.Names.now at h
    cases hl : (startOf n moved tables).names.cur.lookup m with
    | none => rw [hl] at h; exact h
    | some v =>
      rw [hl] at h
      cases h
      rcases List.mem_append.1 (GoogleSql.Tree.pair_of_lookup hl) with h | h
      · obtain ⟨t, ht, e⟩ := List.mem_map.1 h
        obtain ⟨-, e⟩ := Prod.mk.inj e
        obtain ⟨u, hu, e2⟩ := List.mem_map.1 (beside_sub ht)
        exact absurd (e2.trans e) (hw u hu)
      · obtain ⟨d, -, e⟩ := List.mem_map.1 h
        exact absurd (Prod.mk.inj e).2 (after_working d)

/-- The query with its losses written in, read under other names, permits what the query as it was read may give. -/
theorem ThinnedView.permitted (hD : GoogleSql.Tree.Aging.Free D) {E : RunWorld} (hw : ∀ t ∈ tables, t.table ≠ GoogleSql.Core.workName) {σ : String → String} (h1 : σ GoogleSql.Core.workName = GoogleSql.Core.workName)
    (h2 : ∀ m, σ m = GoogleSql.Core.workName → m = GoogleSql.Core.workName) {e : Schema.Expiry} {q : Stmt} (out : q.fades e = none ∨ ∀ c ∈ q.output, c.2.id ∈ q.scan.head.ids) {r S res}
    (h : ThinnedView D E tables σ e q r S res) : Stmt.Ev (GoogleSql.Tree.meaning D (E.at r) r) S (((q.lossy (expiring tables)).loseRows e).rename (GoogleSql.Tree.Swap.names σ)) res := by
  obtain ⟨h3, h4⟩ := h
  have none_ : (expiring tables).find? (·.table = GoogleSql.Core.workName) = none := by
    cases hf : (expiring tables).find? (·.table = GoogleSql.Core.workName) with
    | none => rfl
    | some f =>
      obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
      exact absurd ((fading_named e "").1.symm.trans (by simpa using List.find?_some hf)) (hw t ht)
  have full : ∀ m f l, fadingIn tables m = some f → S (σ m) (.ok l) → f.Full l := fun m f l hf hl => by
    obtain ⟨e, hm⟩ := fadingIn_some hf
    obtain ⟨t, ht, e1⟩ := List.mem_filterMap.1 hm
    have e2 : t.table = m := (fading_named e1 "").1.symm.trans e
    subst e2
    rcases h3 t ht f e1 with h | h
    · obtain ⟨U, rows, rfl, a⟩ := h l hl
      exact expiring_full (t := t) (by simp [expiring, e1]) a
    · exact h l hl
  have h5 : Stmt.Ev (GoogleSql.Tree.meaning D (E.at r) r) (fun m => S (σ m)) ((q.lossy (expiring tables)).loseRows e) res := by
    rcases out with out | out
    · obtain ⟨r', a1, a2⟩ := h4
      have a1 := Stmt.free_ev hD (es := expiring tables) (fun _ => rfl) none_ full a1
      rw [out] at a2
      have : (q.lossy (expiring tables)).loseRows e = q.lossy (expiring tables) := by
        have ho : (q.lossy (expiring tables)).output = q.output := by rw [Stmt.lossy_eq]; rfl
        unfold Stmt.loseRows
        rw [ho, show GoogleSql.Tree.Fading.of "" _ e = none from out]
      rw [this]
      cases r' <;> (cases a2; exact a1)
    · exact Stmt.thinned_ev hD (fun _ => rfl) none_ full out h4
  exact h5.joined (T' := S) (σ := σ) (p := fun _ => true) ⟨fun _ _ _ => .rfl, rfl, h1⟩ (fun m _ e => h2 m e) (GoogleSql.Tree.Scan.only_true _)

/-- The one query that is left of a script is one that was read, with the losses of the tables it reads. -/
theorem onlyQuery_read {s : Stmt} (ht : (desk "create").tables = tables) (h : OnlyQuery desk tables moved n s) : ∃ texts cs st x q, jobsOf { n with contract := [] } [] .create = .ok texts ∧
    Jobs (desk "create") 0 (.start n.name none (aroundTables n tables)) texts cs st ∧ x ∈ (tableScript n (startOf n moved tables) texts).all st cs ∧ x.asks = some q ∧
    (x.isBeside = false → (x.leaves n.name none).isSome = true → q.fades n.expires = none) ∧ (∀ t ∈ tables, t.table ≠ GoogleSql.Core.workName) ∧
    s = (q.lossy (expiring tables)).rename (GoogleSql.Tree.Swap.names (startOf n moved tables).names.now) := by
  obtain ⟨texts, c, h0, ⟨st, cs, ms, h1, h2, -, -, -, -, -, -, -, -, hap, hpl, -⟩, rfl⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, s1, a6, a7⟩ := Script.lone (w := tableScript n (startOf n moved tables) texts) (t := desk "create") rfl rfl (startOf_types n moved tables) h2 hpl
  have hwork : ∀ t ∈ tables, t.table ≠ GoogleSql.Core.workName := fun t hm => ((copiesApart_iff.1 hap).1.1 _ (.tail _ (List.mem_map_of_mem (ht ▸ hm)))).1
  obtain ⟨x, hx, q, r1, r2, r3⟩ := GoogleSql.Tree.lone_lossy a6 a1 (Script.touched_aside a2) a3 (fun e => a5 _ (startOf_has n moved tables _ (GoogleSql.Tree.pair_of_lookup e)) rfl) a4 a7
  · refine ⟨texts, cs, st, x, q, h0, h1, hx, r1, fun hb hl => ?_, hwork, ?_⟩
    · have := r3 hb hl
      rwa [show (tableScript n (startOf n moved tables) texts).age (desk "create") (tableScript n (startOf n moved tables) texts).before.target = n.expires from ite_eq_left rfl] at this
    · have hq := (copiesApart_iff.1 hap).2.2.2 x hx
      simp only [Command.leavesCopies, Bool.and_eq_true] at hq
      rw [r2, show expiringCopies _ (desk "create").tables = expiringCopies _ tables by rw [ht]]
      have e : q.lossy (expiringCopies ((tableScript n (startOf n moved tables) texts).loose (desk "create") ((tableScript n (startOf n moved tables) texts).all st cs)) tables) = q.lossy (expiring tables) := by
        rcases asks_only r1 hq.1.1.1 with ho | ho
        · exact lossy_copies ho
        · rw [Stmt.lossy_eq, Stmt.lossy_eq, ho _ fun _ => rfl, ho _ fun _ => rfl]
      exact congrArg (fun s : Stmt => s.rename _) e

/-- **Whatever rows are gone by age where the query of a view is evaluated, the delivered tree of the view permits the result.**

題名: 論理ビューとマテリアライズドビューの渡された木は、読んだとおりの問い合わせの、どの走査で期限に達しうる行が欠けた結果も、許す

変数:
* `ho` — 渡された木の出どころ
* `hk`、`hv` — ノードは、更新の設定の無い、論理ビューかマテリアライズドビューである
* `s` — 渡された木の問い合わせ
* `q`、`σ`、`e` — 読んだとおりの問い合わせ、その名前の読み先、結果の行の期限
* `E` — 文の名前ごとの環境。`r`: ビューを読む文か、その計算をする文の名前。`S`: その文に見えるテーブル -/
theorem Origin.readView {snap : Bool} {sql : String} (ht : (desk "create").tables = tables) (ho : Origin snap desk ages tables moved n sql source) (hk : n.kind.computed = true) (hv : plainView n = true) :
    ∃ s q σ e, source = stageOf snap n.kind s ∧ ReadView desk tables moved n sql q σ e ∧ s.output = q.output ∧
      ∀ {D : GoogleSql.Tree.Decls}, GoogleSql.Tree.Aging.Free D → ∀ E r S res, ThinnedView D E tables σ e q r S res → Stmt.Ev (GoogleSql.Tree.meaning D (E.at r) r) S s res := by
  obtain ⟨_, ho⟩ := ho
  cases ho with
  | @query stmt q hq ha _ hc =>
    refine ⟨_, stmt, now moved, n.expires, rfl, .inl ⟨hq, ha, rfl, rfl⟩, (reading_output _ _).trans (losing_output _), fun hD E r S res h => ?_⟩
    have := h.permitted hD (answered_named ha) (now_working moved) (fun m e => by
      unfold now at e
      split at e
      · exact absurd e (after_working m)
      · exact e) (.inr hc)
    unfold reading
    split
    · exact this
    · rename_i hn
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hn
      have hs : (losing n tables stmt).rename (GoogleSql.Tree.Swap.names (now moved)) = losing n tables stmt := by
        have h1 : ((losing n tables stmt).scan.rename (id : String → String)).rename (GoogleSql.Tree.Swap.names (now moved)) = (losing n tables stmt).scan.rename (id : String → String) :=
          GoogleSql.Tree.Scan.rename_twice (p := fun n => now moved n == n) (τ := GoogleSql.Tree.Swap.names (now moved)) (ρ := GoogleSql.Tree.Swap.names id)
            (fun hd n a is hn => by simp only [GoogleSql.Tree.Swap.names_scan, GoogleSql.Tree.Scan.rename, id_eq, show now moved n = n by simpa using hn]) (fun _ => rfl) rfl rfl rfl _ hn.2
        rw [GoogleSql.Tree.Scan.rename_id] at h1
        rw [Stmt.rename, h1]
      rw [← hs]; exact this
  | view hq _ _ h =>
    obtain ⟨texts, cs, st, x, q, a1, a2, a3, a4, a5, a6, rfl⟩ := onlyQuery_read ht h
    refine ⟨_, q, (startOf n moved tables).names.now, .never, rfl, .inr ⟨hq, rfl, rfl, texts, cs, st, x, a1, a2, a3, a4, a5⟩, by rw [Stmt.lossy_eq]; rfl, fun hD E r S res h => ?_⟩
    obtain ⟨b1, b2⟩ := startOf_working (n := n) (moved := moved) a6
    exact h.permitted hD a6 b1 b2 (.inl rfl)
  | script _ hk' | only _ hk' => rw [hk] at hk'; cases hk'
  | operation _ hk' | keeps _ hk' => rw [hk'] at hk; cases hk
  | update hi => simp [plainView, hi] at hv

/-- 意味: 1 つのビューの、読んだとおりの問い合わせと、その読み方。`tables` は依存先の宣言、`names` は、問い合わせの中の名前が読む内容の名前、`age` は、結果の行の期限、`cached` は、マテリアライズドビューであること。 -/
structure ViewReading where
  query : Stmt
  tables : List Schema.Table
  names : String → String
  age : Schema.Expiry
  cached : Bool

/-- 意味: 文 `r` に、名前 `n` のビューから来る行として、`k` の読んだとおりの問い合わせで許されるもの。論理ビューでは `ThinnedView`、マテリアライズドビューでは `ThinnedCache`。`k` に無い名前には、何も述べない。 -/
def thinning (D : GoogleSql.Tree.Decls) (E : RunWorld) (k : String → Option ViewReading) : GoogleSql.Tree.Giving := fun n => (k n).map fun v r S res =>
  if v.cached then ThinnedCache D E v.tables v.names v.age v.query r S res else ThinnedView D E v.tables v.names v.age v.query r S res

end

section
variable {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d)
include h

/-- **What is established holds whatever expired rows are gone where the views are evaluated.** A reader of a view, and the refresh of a materialized view, evaluate the query as it was read; each scan may lack rows of its own.

題名: 渡された形式モデルで成り立つことは、どのビューの問い合わせの、どの走査で、期限に達しうる行が欠けた実行でも成り立つ

依存閉包の論理ビューとマテリアライズドビューのそれぞれについて、読んだとおりの問い合わせ `k` がある（`ReadView`）。それは、成果物の SQL への解析器の答えを読んだもので、Flowtract は何も書き加えていない。ほかの文も送るビューでは、送る文を読んだ並びの中の 1 つの文の問い合わせである。
契約がプロジェクトの定数にあるとおりで、外部の処理がその契約に従い、形式モデルのどの実行も失敗せず、対象の行が `post` を満たすとする。すると、どのノードもビューであるのでなければ、ビューを `k` で述べたどの実行（`GoogleSql.Tree.Nodes.KeptEv`、`thinning`）も失敗せず、対象の行は `post` を満たす。

この実行では、ビューを読むたびに、また、マテリアライズドビューを作成か更新するたびに、`k` の問い合わせを計算する。その走査のそれぞれは、期限に達しうる行の、別々のいくつかを欠いてよい。マテリアライズドビューの値は、計算したままか、保存した後の値である。ビューのほかのノードは、渡された木のとおりに実行する。
それらについては `step_meanwhile` が述べる。

述べていないこと: 期限つきのテーブルの行が、列の数だけ値を持つことは、実行の側に求める（宣言のとおりの内容のテーブルには求めない）。`k` で述べた実行が、必ずあること。どのエラーが起きるか。ビューの行自身が期限で消えることを、ほかの文も送るビューについて述べるのは、その文がビューを作るときだけである。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `ds` — 記述子
* `cs` — 渡された契約の全体
* `k` — ノードの文の名前ごとの、ビューの読んだとおりの問い合わせと、その読み方
* `raw` — 成果物から読み取ったノード
* `p` — 場合。例: どのテーブルも既に在り、全件更新は求められていない
* `all` — プロジェクトの契約の定数
* `E` — 日付と、外部の処理の答え
* `F` — すべての列を持つ入力テーブル
* `post` — 対象の行について成り立つべきこと
* `res` — ノードを順に実行した後の、名前の内容か、エラー -/
theorem step_thinned_run : ∃ rep ds cs, ∃ k : String → Option ViewReading, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
    (∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ (raw.kind.computed = true → ∃ v sql, k n.name = some v ∧ queryOf cs raw = .ok sql ∧
      (∀ t ∈ v.tables, t.table ∈ raw.declaredDeps) ∧ ShownTables i (d.trees.before raw.name) v.tables ∧
      ReadView (deskOf ds i.responses cs (d.treeDecls cs).env v.tables raw) v.tables (movedBefore (d.trees.before raw.name)) raw sql v.query v.names v.age ∧ (v.cached = true ↔ raw.kind = .materializedView) ∧
      ∀ s, n.source = .cached s → k (GoogleSql.Core.refreshOf n.name) = some v)) ∧
    ∀ (p : String → GoogleSql.Core.Branch) {all : List GoogleSql.Core.Contract} (_ : d.ContractsOk all) {E : RunWorld} (_ : E.Conforms (d.declsAt all p).contracts)
      {U : Type} {F : FullTables U} (_ : F.Fits (d.inputs ++ d.present p)) (_ : (d.declsAt all p).Fits F.kept) {post : GoogleSql.Core.Table → Prop}
      (_ : ∀ E', E.Varies E' → GoogleSql.Core.Closure.Holds E' (d.stages.closure p) (d.trees.final d.target) F.kept post) {res}
      (_ : GoogleSql.Tree.Nodes.KeptEv (thinning (d.caseDecls cs p) E k) F.stored (fun n => GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at n) n) [] (d.trees.nodes p) res),
      (∀ x ∈ d.trees.nodes p, x.isView = true) ∨ ∃ its t, res = .ok its ∧ its.lookup (d.trees.final d.target) = some (.table t) ∧ post t := by
  classical
  obtain ⟨rep, ds, cs, h1, h2, h3, h4⟩ := step_view_nodes h
  have h5 : ∀ n : { n // n ∈ d.nodes }, ∃ y : RawNode × Option ViewReading, y.1 ∈ rep.reading.extraction.content.nodes ∧ y.1.name = n.1.name ∧ (y.1.kind.computed = true → y.2.isSome) ∧
      ∀ v, y.2 = some v → (∃ sql, queryOf cs y.1 = .ok sql ∧ (∀ t ∈ v.tables, t.table ∈ y.1.declaredDeps) ∧ ShownTables i (d.trees.before y.1.name) v.tables ∧
        ReadView (deskOf ds i.responses cs (d.treeDecls cs).env v.tables y.1) v.tables (movedBefore (d.trees.before y.1.name)) y.1 sql v.query v.names v.age ∧ (v.cached = true ↔ y.1.kind = .materializedView)) ∧
        ∃ s : Stmt, (v.cached = false ∧ (n.1.source = .single true s ∨ n.1.source = .single false s.read) ∨
            v.cached = true ∧ (n.1.source = .cached s.answered ∨ n.1.source = .single false s.answered) ∧ ∀ c ∈ s.output, ∀ t, c.2.type.sql? = some t → GoogleSql.Tree.answerable t = true) ∧ s.output = v.query.output ∧
          ∀ {D : GoogleSql.Tree.Decls}, GoogleSql.Tree.Aging.Free D → ∀ E r S res, ThinnedView D E v.tables v.names v.age v.query r S res → Stmt.Ev (GoogleSql.Tree.meaning D (E.at r) r) S s res := fun n => by
    obtain ⟨raw, a1, a2, sql, tables, snap, a3, a4, a5, a6, a7, a8⟩ := h4 n.1 n.2
    cases hk : raw.kind.computed with
    | false => exact ⟨(raw, none), a1, a2, fun e => absurd (hk.symm.trans e) nofun, nofun⟩
    | true =>
      obtain ⟨s, q, σ, e, b1, b2, b3, b4⟩ := a6.readView rfl hk (a7 hk)
      refine ⟨(raw, some ⟨q, tables, σ, e, raw.kind == .materializedView⟩), a1, a2, fun _ => rfl, fun v hv => ?_⟩
      cases hv
      refine ⟨⟨sql, a3, a4, a5, b2, by simp⟩, s, ?_, b3, b4⟩
      cases hm : raw.kind <;> rw [hm] at hk <;> first | cases hk | skip
      · refine .inl ⟨rfl, ?_⟩
        rw [b1, hm]; cases snap
        · exact .inl rfl
        · exact .inr rfl
      · have hsrc : n.1.source = .cached s.answered ∨ n.1.source = .single false s.answered := by
          rw [b1, hm]; cases snap
          · exact .inl rfl
          · exact .inr rfl
        exact .inr ⟨rfl, hsrc, a8 hm s hsrc⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h5
  obtain ⟨k, key⟩ := step_by_names h fun n => (f n).2
  refine ⟨rep, ds, cs, k, h1, h2, h3, fun n hn => ?_, fun p all ha E hE U F hF hf' post H res hv => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hf ⟨n, hn⟩
    refine ⟨_, a1, a2, fun hm => ?_⟩
    obtain ⟨v, hs⟩ := Option.isSome_iff_exists.1 (a3 hm)
    obtain ⟨⟨sql, b1, b2, b3, b4, b5⟩, s, b6, -⟩ := a4 v hs
    have own : ∀ m ∈ n.source.names n.name, k m = some v := fun m hm => (key ⟨n, hn⟩ m hm).trans hs
    refine ⟨v, sql, own _ ?_, b1, b2, b3, b4, b5, fun s' e => own _ ?_⟩
    · rcases b6 with ⟨-, b6 | b6⟩ | ⟨-, b6 | b6, -⟩ <;> rw [b6] <;> simp [GoogleSql.Tree.Stage.names, GoogleSql.Tree.Stage.made]
    · rw [e]; simp [GoogleSql.Tree.Stage.names, GoogleSql.Tree.Stage.made]
  · have free : GoogleSql.Tree.Aging.Free (d.caseDecls cs p) := ages_free (cs := cs) rfl
    refine GoogleSql.Tree.Pipeline.kept_preserved ((step_sound h h3).converts p) (treeDecls_conforms ha hE cs) (treeDecls_fits hf' cs) (FullTables.ok hF cs) (answers_free (cs := cs) rfl) (fun x hx G e => ?_) H hv
    obtain ⟨v, e', rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
    obtain ⟨-, s, b2, b3, b4⟩ := (hf ⟨n, hn⟩).2.2.2 v ((key ⟨n, hn⟩ _ (GoogleSql.Tree.Stage.nodes_names hxy)).symm.trans e')
    dsimp only at b2 hxy
    rcases b2 with ⟨c1, b2⟩ | ⟨c1, b2, b5⟩
    · have hG : ∀ r S res, ThinnedView (d.caseDecls cs p) E v.tables v.names v.age v.query r S res → Stmt.Ev (GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at r) r) S s res := b4 free E
      simp only [c1, Bool.false_eq_true, ↓reduceIte]
      rcases b2 with b2 | b2 <;> rw [b2] at hxy <;> simp only [GoogleSql.Tree.Stage.nodes, List.mem_cons, List.not_mem_nil, or_false] at hxy <;> subst hxy
      · exact ⟨rfl, .inl hG⟩
      · exact ⟨rfl, .inl fun r S res hr => Stmt.ev_read.2 (hG r S res hr)⟩
    · have hG : ∀ r S res, ThinnedCache (d.caseDecls cs p) E v.tables v.names v.age v.query r S res → s.Kept (GoogleSql.Tree.meaning (d.caseDecls cs p) (E.at r) r) S res := fun r S res hr => by
        cases res with
        | error x => exact b4 free E r S _ hr
        | ok t => obtain ⟨t₀, c2, c3⟩ := hr; exact ⟨t₀, b4 free E r S _ c2, b3 ▸ c3⟩
      simp only [c1, ↓reduceIte]
      rcases b2 with b2 | b2 <;> rw [b2] at hxy <;> simp only [GoogleSql.Tree.Stage.nodes, List.mem_cons, List.not_mem_nil, or_false] at hxy
      · rcases hxy with rfl | rfl <;> exact ⟨rfl, .inr ⟨s, rfl, b5, hG⟩⟩
      · subst hxy; exact ⟨rfl, .inr ⟨s, rfl, b5, hG⟩⟩

end

end Flowtract.Translate

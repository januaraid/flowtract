import Flowtract.Translate

/-!
# Flowtract.Translate.Artifact — a delivered translation and the artifact it was made from

The verification is always made on a translation that `Translate.step` delivered, and the
dependency graph and the closure it checks (`Verify.graphOf`) are built from that
translation. That the translation itself is one of the compiled artifact handed over — the
named target, its whole closure in order, exactly the declared dependencies, the compiled
SQL, nothing outside the supported range — is what this module proves, about `step`.

| fact about a translation `step` delivers | theorem |
|---|---|
| the reading of the artifacts was delivered, and target and closure are its own | `step_reading_delivered` |
| without a delivered reading there is no translation | `refused_reading_never_translated` |
| the nodes are the closure in order, which is what the declared dependencies reach | `step_closure_exact` |
| a node reads exactly the dependencies the artifact declares for it | `step_reads_declared` |
| every statement is the answer to the request built from the compiled SQL of its node | `step_request_of_compiled_sql` |
| no node of the closure is outside the supported range for the reading | `step_closure_supported` |
| no node of the closure is an incremental one | `step_no_incremental` |

Not proved here: that the artifact describes the project that is run (trust boundary), and
that an answer of the analyzer is the analysis of the SQL of its request (trust boundary).
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode Content ReadReport TargetReport toGraph)
open Flowtract.Dependency (Graph Edge Reach Path checkClosure)
open Flowtract.Proto (Descriptors)
open Flowtract.GoogleSql (Query Registry)

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A `mapM` that keeps a value keeps the list of these values. -/
theorem mapM_map_eq {α β γ ε : Type} (f : α → Except ε β) (a : α → γ) (b : β → γ)
    (hf : ∀ x y, f x = .ok y → b y = a x) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → r.map b = l.map a
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure] at h
    cases h
    rfl
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨ys, hys, h⟩ := bind_ok h
    cases h
    simp [hf _ _ hy, mapM_map_eq f a b hf l ys hys]

/-! ## Steps 1 to 5 -/

/-- 意味: 判定の 1〜5 が終わったときに、成果物について成り立っていること。読み取りが答えを届けて
いて、対象と依存閉包はその答えのものであり、入力の宣言は閉包の外部の入力の並びのまま、SQL は閉包の
ノードの並びのまま、成果物の値である。 -/
structure StaticFacts (i : StepInput) (st : Static) : Prop where
  delivered : i.reading.outcome = .delivered
  report : i.reading.report = some st.report
  target : st.report.target = some st.tr
  sources : st.sources.map (·.table) = st.tr.sources
  names : st.sqls.map (·.1.name) = st.tr.closure
  nodes : ∀ x ∈ st.sqls, x.1 ∈ st.content.nodes ∧ x.1.compiledSql = some x.2 ∧
    x.1.incremental = none

theorem targetReading_ok {i : StepInput} {rep : ReadReport} {tr : TargetReport}
    (h : targetReading i = .ok (rep, tr)) :
    i.reading.outcome = .delivered ∧ i.reading.report = some rep ∧ rep.target = some tr := by
  unfold targetReading at h
  split at h
  · rename_i rep' ho hr
    split at h
    · rename_i tr' ht
      cases h
      exact ⟨ho, hr, ht⟩
    · cases h
  · cases h

theorem checkKinds_ok {target : String} {nodes : List RawNode}
    (h : checkKinds target nodes = .ok ()) : ∀ n ∈ nodes, n.incremental = none := by
  unfold checkKinds at h
  split at h
  · cases h
  · rename_i hf
    intro n hn
    simpa using List.find?_eq_none.1 hf n hn

theorem static_facts {sha : ByteArray → String} {i : StepInput} {st : Static}
    (h : static sha i = .ok st) : StaticFacts i st := by
  unfold static at h
  obtain ⟨inv, -, h⟩ := bind_ok h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨⟨rep, tr⟩, hread, h⟩ := bind_ok h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨⟨declared, digest⟩, -, h⟩ := bind_ok h
  obtain ⟨sources, hsrc, h⟩ := bind_ok h
  obtain ⟨nodes, hnodes, h⟩ := bind_ok h
  obtain ⟨⟨⟩, hkinds, h⟩ := bind_ok h
  obtain ⟨sqls, hsqls, h⟩ := bind_ok h
  cases h
  obtain ⟨h1, h2, h3⟩ := targetReading_ok hread
  have hfst : sqls.map (·.1) = nodes := by
    have := mapM_map_eq _ (fun n : RawNode => n) (fun x : RawNode × String => x.1)
      (fun x y hxy => by split at hxy <;> cases hxy; rfl) nodes sqls hsqls
    simpa using this
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · have := mapM_map_eq _ (fun s : String => s) (fun t : Schema.Table => t.table)
      (fun x y hxy => by
        split at hxy
        · rename_i t ht
          cases hxy
          simpa using List.find?_some ht
        · cases hxy) tr.sources sources hsrc
    simpa using this
  · have := mapM_map_eq _ (fun s : String => s) (fun n : RawNode => n.name)
      (fun x y hxy => by
        split at hxy
        · rename_i t ht
          cases hxy
          simpa using List.find?_some ht
        · cases hxy) tr.closure nodes hnodes
    have e : sqls.map (fun x => x.1.name) = (sqls.map (·.1)).map (·.name) := by simp
    show sqls.map (fun x => x.1.name) = tr.closure
    rw [e, hfst, this]
    simp
  · intro x hx
    obtain ⟨n, hn, hx'⟩ := mapM_ok_mem _ nodes sqls hsqls x hx
    obtain ⟨name, -, hname⟩ := mapM_ok_mem _ tr.closure nodes hnodes n hn
    split at hx' <;> cases hx'
    rename_i sql hsql
    split at hname <;> cases hname
    rename_i hfind
    exact ⟨List.mem_of_find?_eq_some hfind, hsql, checkKinds_ok hkinds n hn⟩

/-! ## Step 6 -/

theorem mapM_length {α β ε : Type} (f : α → Except ε β) (l : List α) (r : List β)
    (h : l.mapM f = .ok r) : r.length = l.length := by
  have := mapM_map_eq f (fun _ => ()) (fun _ => ()) (fun _ _ _ => rfl) l r h
  simpa using congrArg List.length this

theorem roundA_ok {ds : Descriptors} {responses : List Response}
    {sqls : List (RawNode × String)} {asked : List Request} {mentioned : List Mentioned}
    (hlen : asked.length = sqls.length) (h : roundA ds responses sqls asked = .ok mentioned) :
    mentioned.map (fun m => (m.node, m.sql)) = sqls := by
  unfold roundA at h
  obtain ⟨answers, ha, h⟩ := bind_ok h
  have hk := mapM_map_eq _ (fun x : (RawNode × String) × Request => x.1)
    (fun y : RawNode × String × Request × Option (List String × ByteArray) => (y.1, y.2.1))
    (fun x y hxy => by
      obtain ⟨⟨n, sql⟩, r⟩ := x
      obtain ⟨a, -, hxy⟩ := bind_ok hxy
      split at hxy
      · cases hxy; rfl
      · split at hxy <;> cases hxy
        rfl) (sqls.zip asked) answers ha
  have hz : (sqls.zip asked).map (·.1) = sqls := List.map_fst_zip (by omega)
  rw [hz] at hk
  dsimp only at h
  split at h
  · cases h
  · rename_i hm
    cases h
    have hall : ∀ y ∈ answers, y.2.2.2.isSome := by
      intro y hy
      cases hs : y.2.2.2 with
      | some _ => rfl
      | none =>
        exfalso
        simp only [Bool.not_eq_true, Bool.not_eq_false', List.isEmpty_iff] at hm
        have := List.filterMap_eq_nil_iff.1 hm y hy
        simp [hs] at this
    rw [← hk]
    clear hk hm ha h
    induction answers with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨n, sql, r, a⟩ := y
      have hy := hall _ List.mem_cons_self
      cases a with
      | none => cases hy
      | some a =>
        simp only [List.filterMap_cons, Option.map_some, List.map_cons]
        exact congrArg _ (ih fun z hz => hall z (List.mem_cons_of_mem _ hz))

theorem prepare_ok {sha : ByteArray → String} {ds : Descriptors} {responses : List Response}
    {st : Static} {mg : List Mentioned × Graph} (h : prepare sha ds responses st = .ok mg) :
    mg.1.map (fun m => (m.node, m.sql)) = st.sqls ∧ mg.2 = graphOf sha st.content mg.1 ∧
      checkClosure mg.2 st.tr.name st.tr.closure = true := by
  unfold prepare at h
  obtain ⟨-, -, h⟩ := bind_ok h
  obtain ⟨asked, hasked, h⟩ := bind_ok h
  obtain ⟨mentioned, hm, h⟩ := bind_ok h
  have hmap := roundA_ok (mapM_length _ _ _ hasked) hm
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    cases h
    exact ⟨hmap, rfl, by simpa using hc⟩

/-! ## Steps 7 and 8 -/

/-- 意味: 変換したノード `n` と、そのもとになった、SQL の挙げるテーブル名つきの閉包のノード `x` の
関係。名前が同じで、解析に渡したテーブルは成果物が宣言した依存先の並びのとおりであり、解析の要求は
コンパイル済み SQL から作られ、読むテーブルは SQL が挙げるテーブルと過不足なく一致する。 -/
structure NodeFacts (ds : Descriptors) (g : Graph) (x : Mentioned) (n : NodeOut) : Prop where
  name : n.name = x.node.name
  kind : n.kind = Adapter.kindName x.node.kind
  view : n.view = (x.node.kind == .view)
  tables : n.tables.map (·.table) = x.node.declaredDeps
  request : ∃ r, analyzeRequestOf ds n.tables n.name x.sql = .ok r
  source : n.query.source ∈ x.node.declaredDeps
  reads : ∀ t, t ∈ n.reads ↔ t ∈ x.names.filterMap g.resolve

theorem translateNode_reads {tables : List Schema.Table} {node : String}
    {mentioned : List String} {m : Proto.Msg} {r : GoogleSql.Resolved.QueryStmt} {q : GoogleSql.Query}
    {cols : List GoogleSql.Resolved.DerivedColumn} {reads : List String}
    (h : translateNode tables node mentioned m = .ok (r, q, cols, reads)) :
    ∀ t, t ∈ reads ↔ t ∈ mentioned := by
  unfold translateNode at h
  split at h
  · unfold stopRefusal at h
    split at h <;> cases h
  · split at h
    · unfold stopRefusal at h
      split at h <;> cases h
    · unfold stopRefusal at h
      split at h <;> cases h
    · simp only at h
      split at h
      · rename_i hboth
        split at h
        · cases h
          simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hboth
          exact fun t => ⟨hboth.1 t, hboth.2 t⟩
        · cases h
      · cases h

theorem nodeTables_names {sources : List Schema.Table} {done : List NodeOut} {node : String}
    {deps : List String} {tables : List Schema.Table}
    (h : nodeTables sources done node deps = .ok tables) : tables.map (·.table) = deps := by
  have := mapM_map_eq _ (fun s : String => s) (fun t : Schema.Table => t.table)
    (fun d t hdt => by
      split at hdt
      · rename_i hs
        cases hdt
        simpa using List.find?_some hs
      · rename_i dn _ hn
        cases hdt
        have : dn.name = d := by simpa using List.find?_some hn
        exact this
      · cases hdt) deps tables h
  simpa using this

theorem roundBStep_facts {sha : ByteArray → String} {ds : Descriptors}
    {responses : List Response} {names : List String} {sources : List Schema.Table} {g : Graph}
    {p : Progress} {x : Mentioned} {p' : Progress}
    (h : roundBStep sha ds responses names sources g p x = .ok p') :
    p'.done = p.done ∨ ∃ n, p'.done = p.done ++ [n] ∧ NodeFacts ds g x n := by
  unfold roundBStep at h
  split at h
  · cases h
    exact .inl rfl
  · split at h
    · cases h
    · rename_i tables htab
      split at h
      · cases h
      · rename_i request hreq
        split at h
        · cases h
        · cases h
          exact .inl rfl
        · rename_i m payload hans
          split at h
          · cases h
          · rename_i r q cols reads htr
            cases h
            have hnames := nodeTables_names htab
            refine .inr ⟨_, rfl, ⟨rfl, rfl, rfl, hnames, ⟨request, hreq⟩, ?_,
              translateNode_reads htr⟩⟩
            obtain ⟨-, t, ht⟩ := convert_source (translateNode_ok htr).2.1
            rw [← hnames]
            exact List.mem_map.2 ⟨t, List.mem_of_find?_eq_some ht, by
              simpa using List.find?_some ht⟩

theorem rounds_facts {sha : ByteArray → String} {ds : Descriptors} {responses : List Response}
    {names : List String} {sources : List Schema.Table} {g : Graph} :
    ∀ (l : List Mentioned) (p r : Progress),
      l.foldlM (roundBStep sha ds responses names sources g) p = .ok r →
      ∃ added, r.done = p.done ++ added ∧
        (added.map (·.name)).Sublist (l.map (·.node.name)) ∧
        ∀ n ∈ added, ∃ x ∈ l, NodeFacts ds g x n
  | [], p, r, h => by
    have : p = r := by simpa [pure, Except.pure] using h
    exact ⟨[], by simp [this], by simp, fun n hn => nomatch hn⟩
  | x :: l, p, r, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨p', hp, h⟩ := bind_ok h
    obtain ⟨added, hd, hs, hf⟩ := rounds_facts l p' r h
    rcases roundBStep_facts hp with he | ⟨n, he, hn⟩
    · refine ⟨added, by rw [hd, he], ?_, fun m hm => ?_⟩
      · exact hs.cons _
      · obtain ⟨y, hy, hy'⟩ := hf m hm
        exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
    · refine ⟨n :: added, by rw [hd, he]; simp, ?_, fun m hm => ?_⟩
      · simp only [List.map_cons, hn.name]
        exact hs.cons_cons _
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact ⟨x, List.mem_cons_self, hn⟩
        · obtain ⟨y, hy, hy'⟩ := hf m hm
          exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

/-! ## A delivered translation -/

/-- Everything the theorems of this module use of a run that delivered a translation. -/
theorem step_facts {sha : ByteArray → String} {i : StepInput} {format : Cli.Format}
    {toFile : Bool} {T : Translation} (h : step sha i = .done format toFile T) :
    ∃ st ds mentioned, StaticFacts i st ∧
      Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
      mentioned.map (fun m : Mentioned => (m.node, m.sql)) = st.sqls ∧
      checkClosure (graphOf sha st.content mentioned) st.tr.name st.tr.closure = true ∧
      T.target = st.tr.name ∧ T.order = st.tr.closure ∧ T.sources = st.sources ∧
      T.nodes.map (·.name) = st.tr.closure ∧
      T.readingPremises = Adapter.outsidePremises st.report.reading ∧
      ∀ n ∈ T.nodes, ∃ x ∈ mentioned, NodeFacts ds (graphOf sha st.content mentioned) x n := by
  unfold step at h
  split at h
  · rename_i f tf t hrun
    cases h
    unfold run at hrun
    split at hrun
    · cases hrun
    · rename_i st hst
      split at hrun
      · cases hrun
      · rename_i ds hds
        split at hrun
        · cases hrun
        · rename_i mg hprep
          split at hrun
          · cases hrun
          · rename_i progress hfold
            unfold finish at hrun
            split at hrun
            · cases hrun
            · split at hrun
              · cases hrun
              · rename_i hlen
                obtain ⟨rfl, -⟩ := deliver_ok hrun
                obtain ⟨hm, hg, hc⟩ := prepare_ok hprep
                have hs := static_facts hst
                rw [hg] at hc hfold
                obtain ⟨added, hd, hsub, hf⟩ := rounds_facts _ _ _ hfold
                have hd : progress.done = added := by simpa using hd
                have hnames : mg.1.map (·.node.name) = st.tr.closure := by
                  rw [← hs.names, ← hm]
                  simp
                refine ⟨st, ds, mg.1, hs, hds, hm, hc, rfl, rfl, rfl, ?_, rfl, ?_⟩
                · show progress.done.map (·.name) = _
                  rw [hd, ← hnames]
                  refine hsub.eq_of_length ?_
                  have : st.sqls.length = mg.1.length := by rw [← hm]; simp
                  simp only [List.length_map]
                  rw [← hd, ← this]
                  simpa using hlen
                · intro n hn
                  exact hf n (hd ▸ hn)
  · rename_i e _
    cases e <;> cases h

/-- 題名: 変換が渡されたなら、成果物の読み取りは答えを届けていて、変換の対象と依存閉包は、その読み取りが決めたものである

**`step` が変換を渡したなら、同じ成果物とコマンドラインについて操作 `read` は答えを届けており、変換の
対象と依存閉包の並びは、その読み取りの報告にあるものである。** 検証は、`step` が渡した変換の上で
だけ行うので、読み取りが受け付けなかった成果物についての検証は無い。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換 -/
theorem step_reading_delivered (sha : ByteArray → String) (i : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha i = .done format toFile T) :
    i.reading.outcome = .delivered ∧ ∃ rep tr, i.reading.report = some rep ∧
      rep.target = some tr ∧ T.target = tr.name ∧ T.order = tr.closure := by
  obtain ⟨st, ds, me, hs, -, -, -, h1, h2, -⟩ := step_facts h
  exact ⟨hs.delivered, st.report, st.tr, hs.report, hs.target, h1, h2⟩

/-- 題名: 操作 read が答えを届けない成果物からは、どの段でも変換が渡されない

**操作 `read` が受け付けない成果物（使えない入力、対応範囲外）からは、変換は渡されない。** したがって
検証も行われない。解析器の答えが何であっても同じである。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `--empty` を付けてコンパイルした成果物を渡した入力
* `format`、`toFile`、`T` — 出力の形式、ファイルに書くかどうか、変換（どれについても、渡されない） -/
theorem refused_reading_never_translated (sha : ByteArray → String) (i : StepInput)
    (hr : i.reading.outcome ≠ .delivered) (format : Cli.Format) (toFile : Bool)
    (T : Translation) : step sha i ≠ .done format toFile T :=
  fun h => hr (step_reading_delivered sha i format toFile T h).1

theorem graphOf_find {sha : ByteArray → String} {e : Content} {mentioned : List Mentioned}
    {refs : String → List String} {h : Adapter.Definition → Digest} (a : String) :
    ((graphOf sha e mentioned).find? a).map (·.declaredDeps) =
      ((toGraph refs h e).find? a).map (·.declaredDeps) := by
  simp only [Graph.find?, graphOf, toGraph, List.find?_map, Option.map_map]
  rfl

theorem path_mono {g g' : Graph} (he : ∀ a b, Edge g a b → Edge g' a b) {a b : String}
    (h : Path g a b) : Path g' a b := by
  induction h with
  | single e => exact .single (he _ _ e)
  | tail _ e ih => exact .tail ih (he _ _ e)

theorem reach_mono {g g' : Graph} (he : ∀ a b, Edge g a b → Edge g' a b) {a b : String}
    (h : Reach g a b) : Reach g' a b := by
  induction h with
  | refl => exact .refl
  | step _ e ih => exact .step ih (he _ _ e)

theorem edge_iff {sha : ByteArray → String} {e : Content} {mentioned : List Mentioned}
    {refs : String → List String} {h : Adapter.Definition → Digest} (a b : String) :
    Edge (graphOf sha e mentioned) a b ↔ Edge (toGraph refs h e) a b := by
  have key : ∀ g : Graph, Edge g a b ↔ ∃ d, (g.find? a).map (·.declaredDeps) = some d ∧ b ∈ d := by
    intro g
    constructor
    · rintro ⟨node, hf, hb⟩
      exact ⟨_, by rw [hf]; rfl, hb⟩
    · rintro ⟨d, hf, hb⟩
      obtain ⟨node, hn, rfl⟩ := Option.map_eq_some_iff.1 hf
      exact ⟨node, hn, hb⟩
  rw [key, key, graphOf_find]

/-- 題名: 渡された変換のノードは、成果物の宣言された依存をたどって対象から届くノードとちょうど一致し、循環は無い

**`step` が渡した変換のノードの並びは、その依存閉包の並びそのものであり、成果物が宣言する依存を
対象からたどって届くものは、その並びにあるか、成果物が宣言するソースである。逆に、並びのどのノードも、
対象から届く。届く範囲に循環は無い。** 比べる相手は、変換の結果ではなく、成果物から読み取った内容
（`rep.reading.extraction.content`）の依存グラフである。グラフのうち、SQL が挙げるテーブルとノードの
識別値（`refs`、`d`）は、どう与えても結論は変わらない。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `rep` — 成果物の読み取りの報告。例: ノード 31 個の読み取りの報告
* `refs`、`d` — SQL が挙げるテーブルの求め方と、ノードの識別値の求め方。例: 任意
* `n` — 名前。例: `stg.orders` -/
theorem step_closure_exact (sha : ByteArray → String) (i : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha i = .done format toFile T)
    (refs : String → List String) (d : Adapter.Definition → Digest) :
    ∃ rep, i.reading.report = some rep ∧ T.nodes.map (·.name) = T.order ∧
      (∀ n, Reach (toGraph refs d rep.reading.extraction.content) T.target n →
        n ∈ T.order ∨ n ∈ rep.reading.extraction.content.sources) ∧
      (∀ n ∈ T.order, Reach (toGraph refs d rep.reading.extraction.content) T.target n) ∧
      ∀ n, Reach (toGraph refs d rep.reading.extraction.content) T.target n →
        ¬ Path (toGraph refs d rep.reading.extraction.content) n n := by
  obtain ⟨st, ds, me, hs, -, -, hc, h1, h2, -, h4, -⟩ := step_facts h
  have he : ∀ a b, Edge (graphOf sha st.content me) a b → Edge (toGraph refs d st.content) a b :=
    fun a b => (edge_iff a b).1
  have he' : ∀ a b, Edge (toGraph refs d st.content) a b → Edge (graphOf sha st.content me) a b :=
    fun a b => (edge_iff a b).2
  have a1 : ∀ n, Reach (toGraph refs d st.content) st.tr.name n →
      n ∈ st.tr.closure ∨ n ∈ st.content.sources := fun n hn =>
    Dependency.checkClosure_closed _ _ _ hc n (reach_mono he' hn)
  have a2 : ∀ n ∈ st.tr.closure, Reach (toGraph refs d st.content) st.tr.name n := fun n hn =>
    reach_mono he (Dependency.checkClosure_reachable _ _ _ hc n hn)
  have a3 : ∀ n, Reach (toGraph refs d st.content) st.tr.name n →
      ¬ Path (toGraph refs d st.content) n n := fun n hn hp =>
    Dependency.checkClosure_acyclic _ _ _ hc n (reach_mono he' hn) (path_mono he' hp)
  rw [h1, h2]
  exact ⟨st.report, hs.report, h4, a1, a2, a3⟩

/-- What the check of the closure and the reading of the statements say together about the
node of the artifact a translated node comes from. -/
theorem step_node {sha : ByteArray → String} {i : StepInput} {format : Cli.Format}
    {toFile : Bool} {T : Translation} (h : step sha i = .done format toFile T) :
    ∃ rep ds, i.reading.report = some rep ∧
      Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
      ∀ n ∈ T.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
        raw.incremental = none ∧ n.kind = Adapter.kindName raw.kind ∧
        n.view = (raw.kind == .view) ∧
        n.query.source ∈ raw.declaredDeps ∧ (∀ t, t ∈ n.reads ↔ t ∈ raw.declaredDeps) ∧
        n.tables.map (·.table) = raw.declaredDeps ∧
        (∀ t ∈ raw.declaredDeps, t ≠ n.name ∧ (t ∈ T.sources.map (·.table) ∨
          (t ∈ T.order ∧ T.order.idxOf t < T.order.idxOf n.name))) ∧
        ∃ sql r, raw.compiledSql = some sql ∧ analyzeRequestOf ds n.tables n.name sql = .ok r := by
  obtain ⟨st, ds, me, hs, hds, hm, hc, h1, h2, h3, h4, -, hf⟩ := step_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsources⟩ :=
    Adapter.delivered_target _ _ _ hs.delivered hs.report hs.target
  have hsources : st.tr.sources = Adapter.closureSources st.content st.tr.closure := hsources
  refine ⟨st.report, ds, hs.report, hds, fun n hn => ?_⟩
  obtain ⟨x, hx, hN⟩ := hf n hn
  have hxs : (x.node, x.sql) ∈ st.sqls := hm ▸ List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨hmem, hsql, hinc⟩ := hs.nodes _ hxs
  have F := Dependency.checkClosure_facts _ _ _ hc
  have hnodup : (st.content.nodes.map (·.name)).Nodup := by
    have := F.namesNodup
    simpa [graphOf, Function.comp_def, Adapter.RawNode.toNode] using this
  have hnC : n.name ∈ st.tr.closure := h4 ▸ List.mem_map.2 ⟨n, hn, rfl⟩
  have hmeN : (me.map (·.node.name)).Nodup := by
    have e : me.map (·.node.name) = st.tr.closure := by
      rw [← hs.names, ← hm]; simp
    rw [e]; exact F.closureNodup
  -- the names the graph has for this node are the ones listed for its SQL
  have hfindm : me.find? (fun y => y.node.name == x.node.name) = some x := by
    clear hf hm hc F hN
    induction me with
    | nil => cases hx
    | cons y ys ih =>
      rw [List.map_cons, List.nodup_cons] at hmeN
      rcases List.mem_cons.1 hx with rfl | hx'
      · simp
      · have hne : (y.node.name == x.node.name) = false := by
          simpa using fun he : y.node.name = x.node.name =>
            hmeN.1 (he ▸ List.mem_map.2 ⟨x, hx', rfl⟩)
        rw [List.find?_cons, hne]
        exact ih hx' hmeN.2
  have hfind := Adapter.find_by_name st.content.nodes hnodup x.node hmem
  obtain ⟨node, hg, hrefs, -, -, hdeps⟩ := F.inS n.name hnC
  have hnode : node.declaredDeps = x.node.declaredDeps ∧ node.sqlRefs = x.names ∧
      node.incrementalRefs = none := by
    rw [hN.name] at hg
    simp only [Graph.find?, graphOf, List.find?_map, Option.map_eq_some_iff] at hg
    obtain ⟨raw, hraw, rfl⟩ := hg
    have : raw = x.node := by
      have e : st.content.nodes.find? (fun m => m.name == x.node.name) = some raw := hraw
      rw [hfind] at e
      exact (Option.some.inj e).symm
    have hsql' : x.node.compiledSql = some x.sql := hsql
    have hinc' : x.node.incremental = none := hinc
    subst this
    refine ⟨rfl, ?_, ?_⟩
    · simp only [Adapter.RawNode.toNode, hsql', hinc', hfindm, Option.map_some, Option.getD_some,
        Option.bind_none, Option.map_none, Option.getD_none, List.append_nil]
    · simp only [Adapter.RawNode.toNode, hinc', Option.bind_none, Option.map_none]
  obtain ⟨hd, hr, hi⟩ := hnode
  rw [hr, hd] at hrefs
  rw [hd] at hdeps
  have hiff : ∀ t, t ∈ n.reads ↔ t ∈ x.node.declaredDeps := by
    intro t
    rw [hN.reads t, List.mem_filterMap]
    constructor
    · rintro ⟨r, hrx, hrt⟩
      obtain ⟨y, hy, -, hyd⟩ := hrefs r hrx
      rw [hy] at hrt
      cases hrt
      exact hyd
    · intro ht
      obtain ⟨-, r, hra, hrt⟩ := hdeps t ht
      refine ⟨r, ?_, hrt⟩
      simpa [Dependency.Node.allRefs, hr, hi] using hra
  refine ⟨x.node, hmem, hN.name.symm, hinc, hN.kind, hN.view, hN.source, hiff, hN.tables,
    fun t ht => ?_, x.sql, ?_⟩
  · obtain ⟨hplace, -⟩ := hdeps t ht
    obtain ⟨r, hrx, hrt⟩ := List.mem_filterMap.1 ((hN.reads t).1 ((hiff t).2 ht))
    obtain ⟨y, hy, hyn, -⟩ := hrefs r hrx
    rw [hy] at hrt
    cases hrt
    refine ⟨hyn, ?_⟩
    rw [h2]
    rcases hplace with hsrc | hin
    · left
      rw [h3, hs.sources, hsources]
      refine List.mem_eraseDups.2 (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨n.name, hnC, ?_⟩, ?_⟩)
      · rw [hN.name, Adapter.Content.depsOf, hfind]
        exact ht
      · have hnot : t ∉ st.content.names := fun hm => by
          obtain ⟨raw, hraw, he⟩ := List.mem_map.1 hm
          exact F.disjoint t hsrc _ (List.mem_map.2 ⟨raw, hraw, rfl⟩) he
        have hsrc' : t ∈ st.content.sources := hsrc
        simp [Adapter.Content.external, hsrc', hnot]
    · exact .inr hin
  · obtain ⟨q, hq⟩ := hN.request
    exact ⟨q, hsql, hq⟩

/-- 題名: 渡された変換のどのノードも、成果物がそのノードの依存先と宣言したテーブルだけを、残らず読む

**`step` が渡した変換のどのノードにも、同じ名前のノードが成果物にあり、変換したクエリが読むテーブルは、
成果物がそのノードの依存先として宣言したものとちょうど一致する。** 宣言された依存先は、そのノード
自身ではなく、宣言された外部の入力か、依存閉包の並びでより前にあるノードである。成果物に現れない
テーブルや、宣言されていない上流を読む SQL から、変換が渡されることは無い。

述べていないこと: SQL の中の、解析器が答えに載せない参照。成果物の宣言が、実際のプロジェクトの依存を
正しく表していること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `rep` — 成果物の読み取りの報告。例: ノード 31 個の読み取りの報告
* `n` — 変換したノード。例: `mart.valid_orders`
* `raw` — 成果物から読み取った、同じ名前のノード。例: 依存先 `raw.orders` を宣言した `mart.valid_orders`
* `t` — テーブルの名前。例: `raw.orders` -/
theorem step_reads_declared (sha : ByteArray → String) (i : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha i = .done format toFile T) :
    ∃ rep, i.reading.report = some rep ∧ ∀ n ∈ T.nodes,
      ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
        n.query.source ∈ raw.declaredDeps ∧ (∀ t, t ∈ n.reads ↔ t ∈ raw.declaredDeps) ∧
        ∀ t ∈ raw.declaredDeps, t ≠ n.name ∧ (t ∈ T.sources.map (·.table) ∨
          (t ∈ T.order ∧ T.order.idxOf t < T.order.idxOf n.name)) := by
  obtain ⟨rep, ds, hr, -, hn⟩ := step_node h
  refine ⟨rep, hr, fun n hnT => ?_⟩
  obtain ⟨raw, hraw, hname, -, -, -, hsrc, hreads, -, hplace, -⟩ := hn n hnT
  exact ⟨raw, hraw, hname, hsrc, hreads, hplace⟩

/-- 題名: 渡された変換のどのノードの文も、成果物にあるそのノードのコンパイル済み SQL と、宣言された依存先のテーブルから作った要求への答えを読んだものである

**`step` が渡した変換のどのノードにも、成果物にコンパイル済み SQL があり、ノードの文は、その SQL を、
宣言された依存先のテーブルを並べたカタログのもとで解析する要求に対して、渡された答えを読んだもので
ある。** 答えは要求の識別名で対応づける。カタログのテーブルは、成果物が宣言した依存先の並びのまま
である。

述べていないこと: 渡された答えが、その要求への解析器の答えであること（信頼境界。シェルが運ぶ）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `rep` — 成果物の読み取りの報告。例: ノード 31 個の読み取りの報告
* `ds` — 渡された記述子集合。例: 解析器のビルドの記述子集合
* `n` — 変換したノード。例: `mart.valid_orders`
* `raw` — 成果物から読み取った、同じ名前のノード。例: `mart.valid_orders`
* `sql` — そのノードのコンパイル済み SQL。例: `SELECT … FROM raw.orders WHERE …`
* `r` — 解析の要求。例: 識別名 `analyze:mart.valid_orders` の要求 -/
theorem step_request_of_compiled_sql (sha : ByteArray → String) (i : StepInput)
    (format : Cli.Format) (toFile : Bool) (T : Translation)
    (h : step sha i = .done format toFile T) :
    ∃ rep ds, i.reading.report = some rep ∧
      Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ ∀ n ∈ T.nodes,
        ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧
          n.tables.map (·.table) = raw.declaredDeps ∧
          ∃ sql r, raw.compiledSql = some sql ∧
            analyzeRequestOf ds n.tables n.name sql = .ok r ∧ r.id = analyzeId n.name ∧
            Analysed ds i.responses n := by
  obtain ⟨rep, ds, hr, hds, hn⟩ := step_node h
  obtain ⟨ds', hds', han⟩ := (step_translated sha i format toFile T h).analysed
  rw [hds] at hds'
  cases hds'
  refine ⟨rep, ds, hr, hds, fun n hnT => ?_⟩
  obtain ⟨raw, hraw, hname, -, -, -, -, -, htab, -, sql, r, hsql, hreq⟩ := hn n hnT
  exact ⟨raw, hraw, hname, htab, sql, r, hsql, hreq, (analyzeRequestOf_ok hreq).1, han n hnT⟩

/-- 題名: 変換が渡されたなら、依存閉包のどのノードにも、必要なコンパイル結果の不足も、対応範囲の外にある理由も無い

**`step` が変換を渡したなら、成果物から読み取った内容のうち、依存閉包にあるどのノードにも、読み取りの
時点で分かる「対応範囲の外にある理由」（種別、意味を定めていない宣言された機能、意味を定めていない
更新）が無く、必要なコンパイル結果の不足も無い。**

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `rep` — 成果物の読み取りの報告。例: ノード 31 個の読み取りの報告
* `raw` — 読み取ったノードのうち、依存閉包にあるもの。例: `mart.valid_orders` -/
theorem step_closure_supported (sha : ByteArray → String) (i : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha i = .done format toFile T) :
    ∃ rep, i.reading.report = some rep ∧
      Adapter.closureMissing rep.reading.extraction.content T.order = [] ∧
      ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ T.order → raw.unsupported = [] := by
  obtain ⟨st, ds, me, hs, -, -, -, h1, h2, -⟩ := step_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -, -, hmiss, huns, -⟩ :=
    Adapter.delivered_target _ _ _ hs.delivered hs.report hs.target
  refine ⟨st.report, hs.report, h2 ▸ hmiss, fun raw hraw hC => ?_⟩
  rw [h2] at hC
  cases hu : raw.unsupported with
  | nil => rfl
  | cons f fs =>
    have := Adapter.closureUnsupported_complete _ hcons.unique _ raw hraw hC f (by simp [hu])
    rw [huns] at this
    cases this

/-- 題名: 変換が渡されたなら、依存閉包に増分更新のノードは無い

**増分更新のノードを依存閉包に含む成果物からは、変換は渡されない。** 更新方式、増分クエリの列の
名前・順序・型が何であっても同じである。したがって、いまの製品で、増分更新のテーブルの検証が成立する
ことは無い。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `rep` — 成果物の読み取りの報告。例: ノード 31 個の読み取りの報告
* `raw` — 読み取ったノードのうち、依存閉包にあるもの。例: `mart.valid_orders` -/
theorem step_no_incremental (sha : ByteArray → String) (i : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha i = .done format toFile T) :
    ∃ rep, i.reading.report = some rep ∧
      ∀ raw ∈ rep.reading.extraction.content.nodes, raw.name ∈ T.order →
        raw.incremental = none ∧ raw.kind ≠ .incremental := by
  obtain ⟨st, ds, me, hs, -, -, -, h1, h2, -⟩ := step_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hcons, -⟩ :=
    Adapter.delivered_target _ _ _ hs.delivered hs.report hs.target
  refine ⟨st.report, hs.report, fun raw hraw hC => ?_⟩
  rw [h2, ← hs.names] at hC
  obtain ⟨x, hx, hxn⟩ := List.mem_map.1 hC
  obtain ⟨hmem, -, hinc⟩ := hs.nodes x hx
  have a1 := Adapter.find_by_name _ hcons.unique raw hraw
  have a2 := Adapter.find_by_name _ hcons.unique x.1 hmem
  rw [hxn, a1] at a2
  cases a2
  exact ⟨hinc, fun hk => by
    have := ((Adapter.incrementalProblem_none_iff _).1 (hcons.incremental _ hraw)).1.1 hk
    rw [hinc] at this
    cases this⟩

/-- 題名: 変換が渡されたなら、コマンドラインの示す枠組み・方言・エンジンは対応している組合せで、成果物に書かれたものと一致する

**`step` が変換を渡したなら、明示された組合せは対応しているもので、その枠組みは成果物から見分けた
枠組みであり、方言とエンジンは成果物に書かれた実行先のものである。** `translate` と `verify` は、SQL を
解析する前にこれを確かめる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `rep` — 成果物の読み取りの報告。例: ノード 31 個の読み取りの報告
* `inv` — 同じコマンドラインから作った、成果物の読み取りの呼び出し。例: 枠組み `dbt`
* `k` — 明示された組合せ。例: dbt・googlesql・bigquery -/
theorem step_combination_checked (sha : ByteArray → String) (i : StepInput)
    (format : Cli.Format) (toFile : Bool) (T : Translation)
    (h : step sha i = .done format toFile T) :
    ∃ rep inv k, i.reading.report = some rep ∧
      Cli.parse ⟨Cli.Operation.read.name, readOptions i.read.options⟩ = .ok inv ∧
      inv.combination = some k ∧ k.supported = true ∧
      Cli.parseFramework k.framework = some rep.reading.extraction.framework ∧
      rep.reading.config.dialect = k.dialect ∧ rep.reading.config.engine = k.engine := by
  obtain ⟨st, ds, me, hs, -⟩ := step_facts h
  obtain ⟨inv, k, t, hp, hk, ⟨h1, h2, h3, h4⟩, -⟩ :=
    Adapter.delivered_target _ _ _ hs.delivered hs.report hs.target
  exact ⟨st.report, inv, k, hs.report, hp, hk, h1, h2, h3, h4⟩

/-- 題名: 渡された変換は、依存閉包の外からの干渉が無いことを、外部で確認する前提として持つ

**`step` が渡した変換の、外部で確認する前提の一覧には、依存閉包の外からの干渉が無いことが必ずある。**
検証の報告は、この一覧をそのまま挙げる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換 -/
theorem step_noInterference_listed (sha : ByteArray → String) (i : StepInput)
    (format : Cli.Format) (toFile : Bool) (T : Translation)
    (h : step sha i = .done format toFile T) :
    Adapter.noInterferencePremise ∈ T.readingPremises := by
  obtain ⟨st, ds, me, -, -, -, -, -, -, -, -, hp, -⟩ := step_facts h
  rw [hp]
  exact Adapter.noInterference_listed _

theorem isSome_of_ite {α : Type} {c : Prop} [Decidable c] {x : Option α}
    (h : (if c then x else none).isSome = true) : x.isSome = true := by
  by_cases hc : c
  · rwa [ite_eq_left hc] at h
  · rw [ite_eq_right hc] at h
    cases h

theorem typeDag_typed (g : Registry) : ∀ (nodes : List (String × Old.Pipeline.NodeProgram Query))
    (cat : Old.Pipeline.Catalog), (Old.Pipeline.typeDag g cat nodes).isSome = true →
      ∀ x ∈ nodes, ∃ cat', (Old.Pipeline.typeQ g cat' x.2.create).isSome = true
  | [], _, _, _, hx => nomatch hx
  | (n, P) :: rest, cat, h, x, hx => by
    simp only [Old.Pipeline.typeDag] at h
    cases hq : Old.Pipeline.typeQ g cat P.create with
    | none => simp [hq] at h
    | some os =>
      simp only [hq] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨cat, by rw [hq]; rfl⟩
      · exact typeDag_typed g rest _ (isSome_of_ite h) x hx

/-- 題名: 渡された変換のどのクエリも、順序に依存する句を持たず、どの関数呼び出しも、登録簿に定義がある

**`step` が渡した変換のどのノードのクエリも、ORDER BY・LIMIT を持たず、その中のどの関数呼び出しにも、
製品の関数の登録簿に、その引数の型の定義がある。** 定義の無い呼び出しを含む SQL から、変換が渡される
ことは無い。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体。例: `mart.valid_orders` を対象とする最後の段の入力
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか。例: JSON、書かない
* `T` — 渡された変換。例: `mart.valid_orders` 1 ノードの変換
* `n` — 変換したノード。例: `mart.valid_orders`
* `x` — クエリの中の関数呼び出し（関数とシグネチャの組）。例: INT64 どうしの `<` -/
theorem step_calls_defined (sha : ByteArray → String) (i : StepInput) (format : Cli.Format)
    (toFile : Bool) (T : Translation) (h : step sha i = .done format toFile T) :
    ∀ n ∈ T.nodes, n.query.OrderFree ∧
      ∀ x ∈ n.query.calls, (Registry.core.entry x.1 x.2).isSome = true := by
  intro n hn
  have E := step_translated sha i format toFile T h
  have hit : ∀ (S : List Schema.Table) (items : List Item), Translated S items →
      ∀ it ∈ items, GoogleSql.Resolved.convert it.tables it.stmt = .ok it.query := by
    intro S items
    induction items generalizing S with
    | nil => intro _ it hit; cases hit
    | cons a l ih =>
      intro ht it hit
      rcases List.mem_cons.1 hit with rfl | hit
      · exact ht.2.1
      · exact ih _ ht.2.2.2 it hit
  refine ⟨(convert_source (hit _ _ E.translated n.item (List.mem_map.2 ⟨n, hn, rfl⟩))).1, ?_⟩
  have ht := E.typed
  rw [E.model] at ht
  obtain ⟨cat, hq⟩ := typeDag_typed Registry.core _ _ ht (n.name, .table n.query) (by
    simp only [Translation.model, List.map_map, List.mem_map]
    refine ⟨n, hn, ?_⟩
    cases hv : n.view <;> simp [hv, Old.Pipeline.ClosureNode.program])
  obtain ⟨os, hq⟩ := Option.isSome_iff_exists.1 hq
  simp only [Old.Pipeline.typeQ] at hq
  split at hq
  · split at hq
    · rename_i s _ hf
      have h1 := (GoogleSql.Expr.supported_iff _ _).1 (GoogleSql.Expr.typeOf_supported _ _ _ _ hf)
      have h2 := (GoogleSql.Expr.supportedList_iff _ _).1 (GoogleSql.Expr.typesOf_supported _ _ _ _ hq)
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h1 x hx
      · exact h2 x hx
    · cases hq
  · cases hq

end Flowtract.Translate

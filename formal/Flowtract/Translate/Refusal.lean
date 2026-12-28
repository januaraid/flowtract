import Flowtract.Translate.Asked

/-!
# Flowtract.Translate.Refusal — the order in which `translate` refuses

`Translate.step` judges in a fixed order: the command line, the reading of the artifacts, the
analyzer, the declared schemas and contracts, the kinds of the nodes, the tables the SQL reads, the answers
of the analyzer. Each theorem here takes one of these judgements, supposes that the ones
before it passed and this one does not, and says how the run ends — whatever is wrong
further on. `step_stopped_exit` and `reading_refused_exit` say that no refusal looks like a
success or like a verification that was not established.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode Content ReadReport TargetReport)
open Flowtract.Proto (Descriptors)

/-! ## The points of the judgement -/

/-- 意味: 変換の答えが、変換を渡さず、理由の文を示して、終了コード `n` で終わるものであること。 -/
def StepOutput.EndsWith (o : StepOutput) (n : Nat) : Prop :=
  ∃ c m, o = .stopped c m ∧ Cli.exitCode c = n

/-- 意味: コマンドラインが正しく、渡された項目がそれと食い違わないこと。 -/
def CommandAccepted (i : StepInput) : Prop :=
  ∃ inv, invocation i.read.options = .ok inv ∧ checkHandOver i inv = .ok ()

/-- 意味: コマンドラインが受け付けられ、成果物の読み取りが答え `rep` を届け、その対象の報告が `tr` であること。 -/
def TargetRead (i : StepInput) (rep : ReadReport) (tr : TargetReport) : Prop :=
  CommandAccepted i ∧ i.reading.outcome = .delivered ∧ i.reading.report = some rep ∧
    rep.target = some tr

/-- 意味: 解析器、そのランタイム、型の表の識別が、固定したものと同じであること。 -/
def AnalyzerPinned (sha : ByteArray → String) (i : StepInput) : Prop :=
  bundleFault? i.bundle = none ∧ sha i.descriptor = GoogleSql.Analyzer.pinned.descriptorSha256

/-- 意味: 読み取りと解析器の照合を通り、プロジェクトのスキーマの宣言が `declared`、契約が `cs` と読めたこと。 -/
def SchemasRead (sha : ByteArray → String) (i : StepInput) (rep : ReadReport)
    (tr : TargetReport) (declared : List Schema.Table) (cs : List ContractDecl) : Prop :=
  TargetRead i rep tr ∧ checkBundle sha i = .ok () ∧
    (∃ d, declaredSchemas sha i rep.reading.extraction.content = .ok (declared, d)) ∧ contractsOf sha i = .ok cs

/-- 意味: ここまでの判定をすべて通り、SQL が読むテーブルの名前がそろって、宣言された依存との照合に
至ったこと。`g` は照合に使う依存グラフ、`target` は対象、`closure` はその依存閉包。 -/
def DependenciesReached (sha : ByteArray → String) (i : StepInput) (g : Dependency.Graph)
    (target : String) (closure : List String) : Prop :=
  ∃ f ds asked mentioned, fixed sha i = .ok f ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
    checkResponses (f.static.sqls.map (·.1)) i.responses = .ok () ∧
    namesRequests ds f.static.sqls = .ok asked ∧ roundA ds i.responses f.static.sqls asked = .ok mentioned ∧
    g = graphOf sha (checkedContent f) mentioned ∧ target = f.static.tr.name ∧ closure = f.static.tr.closure

/-- What round A makes of the answer to one request for table names. -/
def namesAnswer (ds : Descriptors) (responses : List Response)
    (x : (RawNode × String) × Request) :
    M (RawNode × String × Request × Option (List String × ByteArray)) := do
  match ← answerOf ds responses x.1.1.name x.2 (alonePlaces x.1.1 x.1.2) with
  | none => pure (x.1.1, x.1.2, x.2, none)
  | some (m, payload) =>
    match GoogleSql.Analyzer.tableNames? m with
    | some names => pure (x.1.1, x.1.2, x.2, some (names, payload))
    | none => stopFailed ("request " ++ x.2.id ++ ": the answer is not a list of table names")

/-- 意味: 判定が、ノード `node` の SQL が挙げるテーブル名を尋ねた要求 `r` への答えを見るところに至ったこと。
それより前の判定はすべて通り、依存の順でそれより前のノードへの答えにも誤りが無い。 -/
def NamesReached (sha : ByteArray → String) (i : StepInput) (node : String) (r : Request) : Prop :=
  ∃ f ds asked pre n sql post, fixed sha i = .ok f ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
    checkResponses (f.static.sqls.map (·.1)) i.responses = .ok () ∧
    namesRequests ds f.static.sqls = .ok asked ∧ f.static.sqls.zip asked = pre ++ ((n, sql), r) :: post ∧
    (∀ y ∈ pre, ∃ a, namesAnswer ds i.responses y = .ok a) ∧ n.name = node

/-- 意味: ノードを作る SQL が挙げるテーブル名についての答えがすべてそろって読め、ノード `n` についての答えが `names` であること。それより前の判定はすべて通っている。 -/
def NamesAnswered (sha : ByteArray → String) (i : StepInput) (n : RawNode) (names : List String) : Prop :=
  ∃ f ds asked answers sql r payload, fixed sha i = .ok f ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
    checkResponses (f.static.sqls.map (·.1)) i.responses = .ok () ∧
    namesRequests ds f.static.sqls = .ok asked ∧
    (f.static.sqls.zip asked).mapM (namesAnswer ds i.responses) = .ok answers ∧
    (∀ y ∈ answers, y.2.2.2.isSome) ∧ (n, sql, r, some (names, payload)) ∈ answers

/-- 意味: 判定が、1 つの問い合わせだけを実行するノード `node` の SQL の解析を求めた要求 `r` への答えを見るところに至ったこと。依存との照合
を含む、それより前の判定はすべて通り、依存の順でそれより前のノードの変換にも誤りが無い。 -/
def AnalysisReached (sha : ByteArray → String) (i : StepInput) (node : String) (r : Request) : Prop :=
  ∃ f ds mentioned g pre x post p, fixed sha i = .ok f ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
    prepared sha ds i.responses f = .ok (mentioned, g) ∧ mentioned = pre ++ x :: post ∧
    pre.foldlM (nodeStep sha ds i.responses f g)
      ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], [], []⟩ = .ok p ∧
    ((x.node.declaredDeps.filter (¬ f.external.contains ·)).all fun d => p.tables.any (·.table = d)) = true ∧
    request ds (((x.node.declaredDeps.filter (¬ f.external.contains ·)).filter (x.reads.filterMap g.resolve).contains).filterMap (foundTable p.tables))
      f.contracts x.node.name x.sent = .ok r ∧ x.node.name = node ∧ queryOnly x.node = true

/-! ## Supporting lemmas -/

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
theorem error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = .error e := rfl

theorem run_static_error {sha : ByteArray → String} {i : StepInput} {e : Stop}
    (h : fixed sha i = .error e) : step sha i = e.output := by
  simp only [step, run, h]

theorem mapM_first_error {α β ε : Type} (f : α → Except ε β) (x : α) (post : List α) (e : ε)
    (hx : f x = .error e) : ∀ pre : List α, (∀ y ∈ pre, ∃ b, f y = .ok b) →
      (pre ++ x :: post).mapM f = .error e
  | [], _ => by rw [List.nil_append, List.mapM_cons, hx]; rfl
  | y :: pre, h => by
    obtain ⟨b, hb⟩ := h y (by simp)
    rw [List.cons_append, List.mapM_cons, hb]
    show (do let ys ← (pre ++ x :: post).mapM f; pure (b :: ys)) = _
    rw [mapM_first_error f x post e hx pre fun z hz => h z (by simp [hz])]
    rfl

/-- If one element fails, the whole `mapM` fails with the error of one of its elements. -/
theorem mapM_some_error {α β ε : Type} (f : α → Except ε β) (x : α) (e : ε)
    (hx : f x = .error e) : ∀ l : List α, x ∈ l → ∃ y ∈ l, ∃ e', f y = .error e' ∧ l.mapM f = .error e'
  | [], h => by cases h
  | y :: l, h => by
    rw [List.mapM_cons]
    cases hy : f y with
    | error e' => exact ⟨y, by simp, e', hy, rfl⟩
    | ok b =>
      have hl : x ∈ l := by
        rcases List.mem_cons.1 h with rfl | h
        · rw [hx] at hy; cases hy
        · exact h
      obtain ⟨z, hz, e', h1, h2⟩ := mapM_some_error f x e hx l hl
      exact ⟨z, by simp [hz], e', h1, by rw [h2]; rfl⟩

theorem mapM_all_ok {α β ε : Type} (f : α → Except ε β) :
    ∀ l : List α, (∀ x ∈ l, ∃ b, f x = .ok b) → ∃ bs, l.mapM f = .ok bs
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨b, hb⟩ := h x (by simp)
    obtain ⟨bs, hbs⟩ := mapM_all_ok f l fun y hy => h y (by simp [hy])
    exact ⟨b :: bs, by rw [List.mapM_cons, hb]; show (do let ys ← l.mapM f; pure (b :: ys)) = _; rw [hbs]; rfl⟩

theorem targetReading_of {i : StepInput} {rep : ReadReport} {tr : TargetReport}
    (h : TargetRead i rep tr) : targetReading i = .ok (rep, tr) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  simp only [targetReading, h1, h2, h3]

/-! ## The order -/

/-- 題名: コマンドラインの誤りは、ほかの何が誤っていても、最初に報告される

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `o` — コマンドラインだけで決まる実行の終わり -/
theorem step_command_line_first (sha : ByteArray → String) (i : StepInput) (o : StepOutput)
    (h : invocationFault? i.read.options = some o) : step sha i = o := by
  unfold invocationFault? at h
  cases hi : invocation i.read.options with
  | ok inv => rw [hi] at h; cases h
  | error e =>
    rw [hi] at h; cases h
    exact run_static_error (by simp only [fixed, hi]; rfl)

/-- 題名: コマンドラインが正しく、読み取りが答えを届けないとき、変換は読み取りの答えをそのまま返して断る

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力 -/
theorem step_reading_refused (sha : ByteArray → String) (i : StepInput) (hc : CommandAccepted i)
    (h : i.reading.outcome ≠ .delivered) : step sha i = .refused i.reading := by
  obtain ⟨inv, h1, h2⟩ := hc
  have ht : targetReading i = .error (.refused i.reading) := by
    unfold targetReading
    split
    · exact absurd ‹_› h
    · rfl
  have hst : fixed sha i = .error (.refused i.reading) := by simp only [fixed, h1, h2, ht, ok_bind, error_bind]
  exact run_static_error hst

/-- 題名: 読み取りが答えを届け、解析器・ランタイム・型の表が固定したものと違うとき、終了コード 5 で断る

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `rep` — 読み取りの報告
* `tr` — 対象の報告 -/
theorem step_analyzer_refused (sha : ByteArray → String) (i : StepInput) (rep : ReadReport)
    (tr : TargetReport) (hr : TargetRead i rep tr) (h : ¬ AnalyzerPinned sha i) :
    (step sha i).EndsWith 5 := by
  have ht := targetReading_of hr
  obtain ⟨⟨inv, h1, h2⟩, -⟩ := hr
  have hb : ∃ d, checkBundle sha i = stopFailed d := by
    unfold checkBundle
    cases hf : bundleFault? i.bundle with
    | some f => exact ⟨f, rfl⟩
    | none =>
      have : sha i.descriptor ≠ GoogleSql.Analyzer.pinned.descriptorSha256 := fun he => h ⟨hf, he⟩
      simp only [this, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := hb
  have hst : fixed sha i = stopFailed d := by simp only [fixed, h1, h2, ht, hd, ok_bind, stopFailed, error_bind]
  exact ⟨_, _, run_static_error hst, rfl⟩

/-- 題名: スキーマと契約の宣言が読めて、依存閉包が読む外部テーブルの宣言が 1 つでも欠けているとき、終了コード 3 で断る

契約が関数かモデルとして名前を挙げるものは、テーブルではないので、ここでは数えない。

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `rep` — 読み取りの報告
* `tr` — 対象の報告
* `declared` — プロジェクトが宣言したテーブル
* `cs` — プロジェクトの契約
* `s` — 宣言の無い外部テーブルの名前
* `t` — 宣言されたテーブル -/
theorem step_schema_missing_refused (sha : ByteArray → String) (i : StepInput) (rep : ReadReport)
    (tr : TargetReport) (declared : List Schema.Table) (cs : List ContractDecl) (hr : SchemasRead sha i rep tr declared cs)
    (s : String) (hs : s ∈ tr.sources) (h : ∀ t ∈ declared, t.table ≠ s) (hx : isExternal cs s = false) :
    (step sha i).EndsWith 3 := by
  obtain ⟨hr, hb, ⟨dg, hd⟩, hcs⟩ := hr
  have ht := targetReading_of hr
  obtain ⟨⟨inv, h1, h2⟩, -⟩ := hr
  have hn : declared.find? (·.table == s) = none := by
    rw [List.find?_eq_none]; intro t ht; simpa using h t ht
  obtain ⟨y, -, e', hy, hm⟩ := mapM_some_error
    (fun s => match declared.find? (·.table == s) with
      | some t => (.ok t : M Schema.Table)
      | none => stopInput ("the external input table " ++ s ++
        " has no declared schema in the Lean project (the constant the project names with [catalog] schemas)"))
    s _ (by simp only [hn]; rfl) (tr.sources.filter fun n =>
      decide ¬(tr.sources.filter fun n => isExternal cs n && !declared.any (·.table = n)).contains n = true)
      (List.mem_filter.2 ⟨hs, by simp [hx]⟩)
  cases hf : declared.find? (·.table == y) with
  | some t => simp only [hf] at hy; cases hy
  | none =>
    simp only [hf, stopInput] at hy
    cases hy
    have hm' : sourcesOf declared (tr.sources.filter fun n =>
      decide ¬(tr.sources.filter fun n => isExternal cs n && !declared.any (·.table = n)).contains n = true) = _ := hm
    have key : ∀ e, sourcesOf declared (tr.sources.filter fun n =>
        decide ¬(tr.sources.filter fun n => isExternal cs n && !declared.any (·.table = n)).contains n = true) = .error e →
        fixed sha i = .error e := by
      intro e he
      simp only [fixed, h1, h2, ht, hb, hd, hcs, ok_bind]
      rw [he, error_bind]
    exact ⟨_, _, run_static_error (key _ hm'), rfl⟩

/-- 題名: 閉包が読む外部の名前のどれにも、スキーマの宣言か契約があり、依存閉包に、更新か NULL を許さない列を宣言した論理ビューかマテリアライズドビューがあるとき、終了コード 4 で断る

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `rep` — 読み取りの報告
* `tr` — 対象の報告
* `declared` — プロジェクトが宣言したテーブル
* `cs` — プロジェクトの契約
* `n` — 依存閉包の、更新か NULL を許さない列を宣言した論理ビューかマテリアライズドビュー
* `s` — 依存閉包が読む外部テーブルの名前
* `t` — 宣言されたテーブル
* `m` — 依存閉包のノード名
* `raw` — 成果物のノード -/
theorem step_view_statements_refused (sha : ByteArray → String) (i : StepInput) (rep : ReadReport)
    (tr : TargetReport) (declared : List Schema.Table) (cs : List ContractDecl) (hr : SchemasRead sha i rep tr declared cs)
    (hs : ∀ s ∈ tr.sources, (∃ t ∈ declared, t.table = s) ∨ isExternal cs s = true)
    (hc : ∀ m ∈ tr.closure, ∃ raw,
      rep.reading.extraction.content.nodes.find? (·.name == m) = some raw)
    (n : RawNode) (hn : n.name ∈ tr.closure)
    (hf : rep.reading.extraction.content.nodes.find? (·.name == n.name) = some n)
    (hv : n.kind.computed = true) (hi : plainView n = false) : (step sha i).EndsWith 4 := by
  obtain ⟨hr, hb, ⟨dg, hd⟩, hcs⟩ := hr
  have ht := targetReading_of hr
  obtain ⟨⟨inv, h1, h2⟩, -⟩ := hr
  obtain ⟨sources, hso⟩ : ∃ x, sourcesOf declared (tr.sources.filter fun n =>
      decide ¬(tr.sources.filter fun n => isExternal cs n && !declared.any (·.table = n)).contains n = true) = .ok x := by
    refine mapM_all_ok _ _ fun s hs' => ?_
    obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs'
    cases hx : declared.find? (·.table == s) with
    | some t => exact ⟨t, rfl⟩
    | none =>
      rcases hs s hs1 with ⟨t, ht, he⟩ | he
      · exact absurd he (by simpa using List.find?_eq_none.1 hx t ht)
      · refine absurd (List.contains_iff_mem.2 (List.mem_filter.2 ⟨hs1, ?_⟩)) (of_decide_eq_true hs2)
        have : declared.any (·.table = s) = false := by
          simpa using fun t ht => by simpa using List.find?_eq_none.1 hx t ht
        simp [he, this]
  obtain ⟨nodes, hno⟩ : ∃ x, closureNodes rep.reading.extraction.content tr.closure = .ok x := by
    refine mapM_all_ok _ _ fun m hm => ?_
    obtain ⟨raw, hx⟩ := hc m hm
    exact ⟨raw, by simp only [hx]⟩
  have hmem : n ∈ nodes := by
    obtain ⟨y, hy, he⟩ := mapM_ok_reach _ _ _ hno _ hn
    simp only [hf] at he
    cases he; exact hy
  have hk : ∃ m t, checkKinds nodes = stopUnsupported m "declaration on a view" t := by
    unfold checkKinds
    cases hx : nodes.find? fun n => n.kind.computed && !plainView n with
    | some m => exact ⟨m.name, _, rfl⟩
    | none => exact absurd (by simp [hv, hi]) (List.find?_eq_none.1 hx n hmem)
  obtain ⟨m, t, hk⟩ := hk
  cases hw : checkWildcards sources tr.closure with
  | error e =>
    obtain ⟨m, a, b, he⟩ : ∃ m a b, checkWildcards sources tr.closure = stopUnsupported m a b := by
      unfold checkWildcards at hw ⊢
      split at hw
      · exact ⟨_, _, _, rfl⟩
      · cases hw
    have hst : fixed sha i = stopUnsupported m a b := by
      simp only [fixed, h1, h2, ht, hb, hd, hcs, hso, he, ok_bind, stopUnsupported, error_bind]
    exact ⟨_, _, run_static_error hst, rfl⟩
  | ok =>
  have hst : fixed sha i = stopUnsupported m "declaration on a view" t := by
    simp only [fixed, h1, h2, ht, hb, hd, hcs, hso, hw, hno, hk, ok_bind, stopUnsupported, error_bind]
  exact ⟨_, _, run_static_error hst, rfl⟩
where
  mapM_ok_reach {α β ε : Type} (f : α → Except ε β) : ∀ (l : List α) (r : List β),
      l.mapM f = .ok r → ∀ x ∈ l, ∃ y ∈ r, f x = .ok y
    | [], _, _, x, hx => by cases hx
    | a :: l, r, h, x, hx => by
      rw [List.mapM_cons] at h
      obtain ⟨y, hy, h⟩ := bind_ok h
      obtain ⟨ys, hys, h⟩ := bind_ok h
      cases h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨y, by simp, hy⟩
      · obtain ⟨z, hz, he⟩ := mapM_ok_reach f l ys hys x hx
        exact ⟨z, by simp [hz], he⟩

/-- 題名: テーブル名の答えがそろい、SQL が読むテーブルと宣言された依存先が依存閉包の検査に通らないとき、終了コード 3 で断る

宣言されていないテーブルや自分自身を読むこと、循環、閉包に無い依存先がこれに当たる。SQL が読まない依存先は当たらない
（`Dependency.unread_dependency_accepted`）。

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `g` — 照合に使う依存グラフ
* `target` — 対象
* `closure` — 対象の依存閉包 -/
theorem step_dependencies_refused (sha : ByteArray → String) (i : StepInput)
    (g : Dependency.Graph) (target : String) (closure : List String)
    (hr : DependenciesReached sha i g target closure)
    (h : Dependency.checkClosure g target closure = false) : (step sha i).EndsWith 3 := by
  obtain ⟨f, ds, asked, mentioned, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩ := hr
  have hp : prepared sha ds i.responses f =
      stopInput (closureDiagnosis (seenIn f.static.content) (graphOf sha (checkedContent f) mentioned) f.static.tr.closure) := by
    simp only [prepared, h3, h4, h5, ok_bind]
    rw [show ({ f.static.content with nodes := f.static.content.nodes.map (tablesOnly f.external) } : Content) = checkedContent f from rfl, h]; rfl
  exact ⟨_, _, by simp only [step, run, h1, h2, hp]; rfl, rfl⟩

/-- 題名: テーブルを作る SQL が、ノードの依存先であるアサーションのビューを読むとき、終了コード 4 で断る

依存閉包のどのノードについてもそうである。ほかのノードが、宣言されていないテーブルを読んでいても、終了コードは 4 である。
アサーションのビューが宣言された依存先でないときは、`step_dependencies_refused` が当たる。

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `n` — アサーションのビューを読むノード
* `names` — その SQL が挙げるテーブルの名前
* `view` — アサーションのビューの名前 -/
theorem step_assertion_refused (sha : ByteArray → String) (i : StepInput) (n : RawNode) (names : List String)
    (hr : NamesAnswered sha i n names) (view : String) (hv : view ∈ names) (ho : view ∈ n.ordering) : (step sha i).EndsWith 4 := by
  obtain ⟨f, ds, asked, answers, sql, r, payload, h1, h2, h3, h4, h5, h6, h7⟩ := hr
  let check := fun y : RawNode × String × Request × Option (List String × ByteArray) => readsNoAssertion y.1 (y.2.2.2.map (·.1))
  have hx : ∃ e, check (n, sql, r, some (names, payload)) = .error e := by
    simp only [check, readsNoAssertion, Option.map_some, Option.getD_some]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (List.contains_iff_mem.2 ho) (List.find?_eq_none.1 hn view hv)
  obtain ⟨e, hx⟩ := hx
  obtain ⟨y, -, e', hy, hm⟩ := mapM_some_error check _ e hx answers h7
  obtain ⟨r', t, rfl⟩ : ∃ r t, e' = .stopped (.unsupported r) t := by
    simp only [check, readsNoAssertion] at hy
    split at hy
    · cases hy; exact ⟨_, _, rfl⟩
    · cases hy
  have hmiss : (answers.filterMap fun (_, _, r, a) => if a.isNone then some r else none) = [] := by
    refine List.filterMap_eq_nil_iff.2 fun y hy => ?_
    have := h6 y hy
    obtain ⟨_, _, _, a⟩ := y
    cases a with
    | none => cases this
    | some _ => rfl
  have hA : roundA ds i.responses f.static.sqls asked = .error (.stopped (.unsupported r') t) := by
    have : roundA ds i.responses f.static.sqls asked =
        ((f.static.sqls.zip asked).mapM (namesAnswer ds i.responses) >>= fun namesAnswers => do
          let missing := namesAnswers.filterMap fun (_, _, r, a) => if a.isNone then some r else none
          if !missing.isEmpty then stopNeed i.responses missing
          let _ ← namesAnswers.mapM fun (n, _, _, a) => readsNoAssertion n (a.map (·.1))
          pure (namesAnswers.filterMap fun (n, sql, r, a) =>
            a.map fun (names, payload) => ⟨n, sql, r, names, payload⟩)) := rfl
    rw [this, h5, ok_bind]
    dsimp only
    rw [hmiss]
    show (answers.mapM check >>= _) = _
    rw [hm]; rfl
  have hp : prepared sha ds i.responses f = .error (.stopped (.unsupported r') t) := by
    simp only [prepared, h3, h4, hA, ok_bind, error_bind]
  exact ⟨_, _, by simp only [step, run, h1, h2, hp]; rfl, rfl⟩

theorem answerOf_rejected {ds : Descriptors} {rs : List Response} {node : String} {r : Request}
    {a : Response} {payload : ByteArray} {say : String → String} (hf : rs.find? (·.id == r.id) = some a)
    (ha : a.reply = .answer 1 payload) :
    answerOf ds rs node r say = stopUnsupported node
      (rejectedFeature (payloadText payload))
      (say (payloadText payload)) := by
  simp only [answerOf, hf, ha]

/-- 題名: 解析器がノードの問い合わせを拒否した答えを見たとき、終了コード 4 で断る。拒否がテーブル名の取り出しで起きても、文の解析で起きても同じである

スクリプトの中の文が拒否された場合は `script_rejection_refused` が述べる。

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `node` — 文が拒否されたノードの名前
* `r` — そのノードについての、解析器への要求
* `a` — その要求への答え
* `payload` — 解析器が返した内容 -/
theorem step_rejection_refused (sha : ByteArray → String) (i : StepInput) (node : String)
    (r : Request) (hr : NamesReached sha i node r ∨ AnalysisReached sha i node r) (a : Response)
    (hf : i.responses.find? (·.id == r.id) = some a) (payload : ByteArray)
    (ha : a.reply = .answer 1 payload) : (step sha i).EndsWith 4 := by
  rcases hr with ⟨f, ds, asked, pre, n, sql, post, h1, h2, h3, h4, h5, h6, rfl⟩ |
    ⟨f, ds, mentioned, g, pre, x, post, p, h1, h2, h3, rfl, h4, h5, h6, rfl, hq⟩
  · have hx : namesAnswer ds i.responses ((n, sql), r) = stopUnsupported n.name
        (rejectedFeature (payloadText payload))
        (alonePlaces n sql (payloadText payload)) := by
      simp only [namesAnswer, answerOf_rejected hf ha]; rfl
    have hm := mapM_first_error (namesAnswer ds i.responses) ((n, sql), r) post _ hx pre h6
    have hA : roundA ds i.responses f.static.sqls asked = stopUnsupported n.name
        (rejectedFeature (payloadText payload))
        (alonePlaces n sql (payloadText payload)) := by
      have : roundA ds i.responses f.static.sqls asked =
          ((f.static.sqls.zip asked).mapM (namesAnswer ds i.responses) >>= fun namesAnswers => do
            let missing := namesAnswers.filterMap fun (_, _, r, a) => if a.isNone then some r else none
            if !missing.isEmpty then stopNeed i.responses missing
            let _ ← namesAnswers.mapM fun (n, _, _, a) => readsNoAssertion n (a.map (·.1))
            pure (namesAnswers.filterMap fun (n, sql, r, a) =>
              a.map fun (names, payload) => ⟨n, sql, r, names, payload⟩)) := rfl
      rw [this, h5, hm]; rfl
    have hp : prepared sha ds i.responses f = stopUnsupported n.name
        (rejectedFeature (payloadText payload))
        (alonePlaces n sql (payloadText payload)) := by
      simp only [prepared, h3, h4, hA, ok_bind, stopUnsupported, error_bind]
    exact ⟨_, _, by simp only [step, run, h1, h2, hp]; rfl, rfl⟩
  · have hB : nodeStep sha ds i.responses f g p x =
        stopUnsupported x.node.name
          (rejectedFeature (payloadText payload))
          (queryPlaces x.node x.sql (payloadText payload)) := by
      simp only [nodeStep, hq, ite_true, h5, queryStep, h6, answerOf_rejected hf ha]; rfl
    have hF : (pre ++ x :: post).foldlM
        (nodeStep sha ds i.responses f g) ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], [], []⟩ =
        stopUnsupported x.node.name
          (rejectedFeature (payloadText payload))
          (queryPlaces x.node x.sql (payloadText payload)) := by
      rw [List.foldlM_append, h4, ok_bind, List.foldlM_cons, hB]; rfl
    exact ⟨_, _, by simp only [step, run, h1, h2, h3, hF]; rfl, rfl⟩

/-- 題名: スクリプトの中の文を解析器が拒否した答えを見たとき、対応範囲の外として断る

それより前の文は、読み終えているとする。

変数:
* `t` — スクリプトの読み取りに渡すもの
* `j`、`k` — ジョブの番号と、最初の文の番号
* `pre`、`it`、`post` — 前の文、拒否された文、後の文
* `cs` — 前の文を読んだもの
* `s`、`s'` — 前の文の前と、拒否された文の前に見えるもの
* `r` — 拒否された文についての要求
* `a`、`payload` — その答えと、解析器が返した内容
* `needed` — 既に集めた要求 -/
theorem script_rejection_refused {t : Desk} {j k : Nat} {s s' : GoogleSql.Tree.Scope} {pre post : List GoogleSql.Tree.Script.Item} {cs}
    (h : Items t j k s pre cs s') {it : GoogleSql.Tree.Script.Item} {r : Request} (hr : t.statement j (k + pre.length) s' it = .ok r) {a : Response}
    {payload : ByteArray} (hf : t.responses.find? (·.id == r.id) = some a) (ha : a.reply = .answer 1 payload) (needed : List Request) :
    t.items j k s (pre ++ it :: post) needed = stopUnsupported t.node (rejectedItem t.node t.ordering it (payloadText payload)) (itemPlaces t.queries it (payloadText payload)) := by
  induction h with
  | nil =>
    simp only [List.nil_append, Desk.items]
    have hr : t.statement j _ _ it = .ok r := hr
    simp only [List.length_nil, Nat.add_zero] at hr
    rw [hr, ok_bind]; simp only [Desk.answer, hf, ha, Option.map_some]; rfl
  | cons h1 h2 h3 _ ih =>
    have ih := ih (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hr)
    obtain ⟨resp, payload', g1, g2, g3⟩ := h2
    simp only [List.cons_append, Desk.items, h1, ok_bind, Desk.answer, Option.map_some, answerOf, g1, g2, g3, h3, ih]; rfl

/-! ## No refusal looks like a success -/

/-- 意味: 答え `k` を渡された判定の、変換を渡さない終わり方。結果の無い終了と、読み取りの答えをそのまま返す終了では、終了コードが 2 以上。要求では、どれにもまだ答えが無く、続きの回数の上限が、
答えの数から決まる。 -/
def Stop.Fits (k : List Response) : Stop → Prop
  | .stopped c _ => 2 ≤ Cli.exitCode c
  | .need l left => Unanswered k l ∧ k.length < requestLimit ∧ left = requestLimit - k.length
  | .refused a => 2 ≤ Cli.exitCode a.outcome

/-- A judgement whose ends all fit. -/
def Refuses (k : List Response) {α : Type} (m : M α) : Prop := ∀ e, m = .error e → e.Fits k

/-- 題名: 読み取りが答えを届けないとき、変換がそのまま返すその結果の終了コードは 2 以上である

変数:
* `i` — 1 段の入力 -/
theorem reading_refused_exit (i : StepInput) (h : i.reading.outcome ≠ .delivered) :
    2 ≤ Cli.exitCode i.reading.outcome := by
  have hk : Adapter.readKind i.reading.outcome = true := Adapter.readAnswer_kind _
  revert h hk
  cases i.reading.outcome <;> intro h hk <;>
    first | exact absurd rfl h | exact Nat.le_of_ble_eq_true rfl | cases hk

section
variable {k : List Response}

theorem refuses_ok {α : Type} (a : α) : Refuses k (.ok a : M α) := fun _ h => by cases h
theorem refuses_need {α : Type} {rs : List Response} {r : List Request} (hr : Unanswered rs r) : Refuses rs (stopNeed rs r : M α) := by
  unfold stopNeed; split
  · rename_i hl; intro _ h; cases h; exact ⟨hr, hl, rfl⟩
  · intro _ h; cases h; show 2 ≤ 5; decide
theorem refuses_refused {α : Type} {a : Adapter.Answer} (h : 2 ≤ Cli.exitCode a.outcome) : Refuses k (.error (.refused a) : M α) :=
  fun _ h' => by cases h'; exact h
theorem refuses_input {α : Type} (d : String) : Refuses k (stopInput d : M α) :=
  fun _ h => by cases h; show 2 ≤ 3; decide
theorem refuses_unsupported {α : Type} (n f d : String) : Refuses k (stopUnsupported n f d : M α) :=
  fun _ h => by cases h; show 2 ≤ 4; decide
theorem refuses_failed {α : Type} (d : String) : Refuses k (stopFailed d : M α) :=
  fun _ h => by cases h; show 2 ≤ 5; decide
theorem refuses_reasons {α : Type} (n : String) (r : GoogleSql.Tree.Refusals) (l : List String) : Refuses k (stopReasons n r l : M α) := by
  unfold stopReasons; dsimp only
  split
  · exact refuses_failed _
  · intro _ h; cases h; show 2 ≤ 4; decide

theorem refuses_bind {α β : Type} {m : M α} {f : α → M β} (hm : Refuses k m)
    (hf : ∀ a, Refuses k (f a)) : Refuses k (m >>= f) := by
  cases m with
  | ok a => exact hf a
  | error e => intro e' h; cases h; exact hm e rfl

theorem refuses_bind_of {α β : Type} {m : M α} {f : α → M β} (hm : Refuses k m)
    (hf : ∀ a, m = .ok a → Refuses k (f a)) : Refuses k (m >>= f) := by
  cases m with
  | ok a => exact hf a rfl
  | error e => intro e' h; cases h; exact hm e rfl

theorem refuses_mapM {α β : Type} {f : α → M β} (hf : ∀ a, Refuses k (f a)) :
    ∀ l : List α, Refuses k (l.mapM f)
  | [] => refuses_ok _
  | x :: l => by
    rw [List.mapM_cons]
    exact refuses_bind (hf x) fun _ => refuses_bind (refuses_mapM hf l) fun _ => refuses_ok _

theorem refuses_foldlM {α β : Type} {f : β → α → M β} (hf : ∀ b a, Refuses k (f b a)) :
    ∀ (l : List α) (b : β), Refuses k (l.foldlM f b)
  | [], _ => refuses_ok _
  | x :: l, b => by
    rw [List.foldlM_cons]
    exact refuses_bind (hf b x) fun _ => refuses_foldlM hf l _

/-- Take a judgement apart down to its ends. -/
macro "refuses" : tactic => `(tactic|
  repeat first
    | exact refuses_ok _
    | exact refuses_input _ | exact refuses_unsupported _ _ _ | exact refuses_failed _
    | exact refuses_reasons _ _ _ | assumption | split)

theorem refuses_encode (ds : Descriptors) (id : String) (e : GoogleSql.Analyzer.Entry) (m : Proto.Msg) :
    Refuses k (encodeRequest ds id e m) := by unfold encodeRequest; refuses

theorem refuses_answerOf (ds : Descriptors) (rs : List Response) (n : String) (r : Request) (say : String → String) :
    Refuses k (answerOf ds rs n r say) := by unfold answerOf; refuses

theorem refuses_ask {α : Type} (n : String) (l : List AskRefusal) : Refuses k (stopAsk n l : M α) := by unfold stopAsk; dsimp only; refuses

theorem refuses_queryOf (cs : List ContractDecl) (n : Adapter.RawNode) : Refuses k (queryOf cs n) := by unfold queryOf; refuses

theorem refuses_fixed (sha : ByteArray → String) (i : StepInput) : Refuses k (fixed sha i) := by
  unfold fixed
  refine refuses_bind ?_ fun inv => refuses_bind ?_ fun _ => refuses_bind ?_ fun x =>
    refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ =>
    refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ =>
    by dsimp only; exact refuses_bind (by unfold checkSeeds; refuses) fun _ => refuses_ok _
  · unfold invocation
    split
    · intro _ h; cases h; show 2 ≤ 2; decide
    · refuses
  · unfold checkHandOver; dsimp only; refuses
  · unfold targetReading
    split
    · refuses
    · rename_i hn
      refine refuses_refused (reading_refused_exit i fun hd => ?_)
      obtain ⟨_, rep, -, -, hr, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hd)
      exact hn rep hd hr
  · unfold checkBundle; refuses
  · unfold declaredSchemas; dsimp only; refuses
  · unfold contractsOf; refuses
  · exact refuses_mapM (fun _ => by refuses) _
  · unfold checkWildcards; refuses
  · exact refuses_mapM (fun _ => by refuses) _
  · unfold checkKinds; refuses
  · refine refuses_mapM (fun n => ?_) _
    split
    · exact refuses_ok _
    · rename_i he
      intro e' h
      cases h
      exact refuses_queryOf _ n _ he

theorem refuses_prepared (sha : ByteArray → String) (ds : Descriptors) (rs : List Response)
    (f : Fixed) : Refuses rs (prepared sha ds rs f) := by
  unfold prepared
  refine refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => ?_
  · unfold checkResponses; dsimp only
    have hu : Refuses rs (if !(rs.map (·.id)).Nodup then stopFailed "two answers to one request" else (pure () : M Unit)) := by
      split
      · exact refuses_failed _
      · exact refuses_ok _
    split
    · exact refuses_bind (refuses_failed _) fun _ => hu
    · exact hu
  · exact refuses_mapM (fun _ => refuses_encode _ _ _ _) _
  · unfold roundA
    refine refuses_bind_of (refuses_mapM (fun _ => refuses_bind (refuses_answerOf _ _ _ _ _) fun _ => by refuses) _) fun answers ha => ?_
    have open' : ∀ r ∈ answers.filterMap (fun (_, _, r, a) => if a.isNone then some r else none), ∀ a ∈ rs, a.id ≠ r.id := by
      intro r hr
      obtain ⟨y, hy, he⟩ := List.mem_filterMap.1 hr
      obtain ⟨x, -, hx⟩ := mapM_ok_mem _ _ _ ha y hy
      obtain ⟨o, ho, hx⟩ := bind_ok hx
      cases o with
      | none => cases hx; cases he; exact answerOf_none ho
      | some q => dsimp only at hx; split at hx <;> cases hx; cases he
    have rest : ∀ (l : List (RawNode × String × Request × Option (List String × ByteArray))), Refuses rs (do
        let _ ← l.mapM fun (n, _, _, a) => readsNoAssertion n (a.map (·.1))
        pure (l.filterMap fun (n, sql, r, a) => a.map fun (names, payload) => (⟨n, sql, r, names, payload⟩ : Mentioned))) := fun l =>
      refuses_bind (refuses_mapM (fun x => by
        obtain ⟨n, _, _, a⟩ := x
        show Refuses _ (readsNoAssertion n (a.map (·.1)))
        unfold readsNoAssertion
        split
        · exact refuses_unsupported _ _ _
        · exact refuses_ok _) _) fun _ => refuses_ok _
    dsimp only
    split
    · rename_i hm
      exact refuses_bind (refuses_need ⟨by simpa using hm, open'⟩) fun _ => rest _
    · exact rest _
  · dsimp only
    split
    · exact refuses_bind (refuses_input _) fun _ => refuses_ok _
    · exact refuses_ok _

theorem refuses_understood (D : GoogleSql.Tree.Decls) (n sql : String) (m : Proto.Msg) : Refuses k (understood D n sql m) := by
  unfold understood
  dsimp only
  split
  · exact refuses_reasons _ _ _
  · split
    · exact refuses_reasons _ _ _
    · split
      · exact refuses_unsupported _ _ _
      · split
        · exact refuses_ok _
        · exact refuses_reasons _ _ _

theorem refuses_map {α β : Type} {m : M α} {f : α → β} (h : Refuses k m) : Refuses k (m.map f) := by
  cases m with
  | ok a => exact refuses_ok _
  | error e => intro _ h'; cases h'; exact h _ rfl

theorem refuses_queryStep (sha : ByteArray → String) (ds : Descriptors) (rs : List Response) (f : Fixed) (D : GoogleSql.Tree.Decls)
    (moved : List String) (ts : List Schema.Table) (x : Mentioned) : Refuses k (queryStep sha ds rs f D moved ts x) := by
  have pass : ∀ {α β : Type} {m : M α} {e : Stop}, Refuses k m → m = .error e →
      Refuses k (.error e : M β) := fun hm he _ h => by cases h; exact hm _ he
  unfold queryStep
  split
  · refine pass ?_ ‹_›
    unfold request
    split
    · exact refuses_encode _ _ _ _
    · exact refuses_ask _ _
  · split
    · exact pass (refuses_answerOf _ _ _ _ _) ‹_›
    · exact refuses_ok _
    · split
      · exact pass (refuses_understood _ _ _ _) ‹_›
      · dsimp only; refuses

theorem refuses_answer (t : Desk) (it : GoogleSql.Tree.Script.Item) (r : Request) : Refuses k (t.answer it r) := by
  unfold Desk.answer
  split
  · exact refuses_unsupported _ _ _
  · exact refuses_answerOf _ _ _ _ _

theorem refuses_items (t : Desk) (j : Nat) : ∀ (its : List GoogleSql.Tree.Script.Item) (n : Nat) (s : GoogleSql.Tree.Scope) (needed : List Request),
    Refuses k (t.items j n s its needed)
  | [], _, _, _ => refuses_ok _
  | it :: its, n, s, needed => by
    unfold Desk.items
    refine refuses_bind ?_ fun r => refuses_bind (refuses_answer _ _ _) fun a => ?_
    · unfold Desk.statement
      dsimp only
      split
      · exact refuses_unsupported _ _ _
      · exact refuses_unsupported _ _ _
      split
      · exact refuses_unsupported _ _ _
      · exact refuses_unsupported _ _ _
      · split
        · exact refuses_ask _ _
        · split
          · exact refuses_encode _ _ _ _
          · exact refuses_ask _ _
    · split
      · split
        · exact refuses_ok _
        · exact refuses_items t j its _ _ _
      · split
        · exact refuses_reasons _ _ _
        · refine refuses_bind (refuses_items t j its _ _ _) fun _ => ?_
          split <;> exact refuses_ok _

theorem refuses_jobs (t : Desk) : ∀ (texts : List String) (j : Nat) (s : GoogleSql.Tree.Scope), Refuses k (t.jobs j s texts)
  | [], _, _ => refuses_ok _
  | text :: texts, j, s => by
    unfold Desk.jobs
    refine refuses_bind (refuses_encode _ _ _ _) fun r => refuses_bind (refuses_answerOf _ _ _ _ _) fun a => ?_
    split
    · exact refuses_ok _
    · split
      · exact refuses_reasons _ _ _
      · refine refuses_bind (refuses_items _ _ _ _ _ _) fun _ => ?_
        split
        · exact refuses_ok _
        · refine refuses_bind (refuses_jobs t texts _ _) fun _ => ?_
          split <;> exact refuses_ok _

theorem refuses_read (w : Script) (desk : String → Desk) (sha : ByteArray → String) : Refuses k (w.read desk sha) := by
  unfold Script.read
  refine refuses_bind (refuses_jobs _ _ _ _) fun _ => ?_
  refuses

theorem refuses_jobsOf (n : RawNode) (cols : List String) (path : Adapter.RunPath) : Refuses k (jobsOf n cols path) := by
  unfold jobsOf; refuses

theorem refuses_convertedAll (n : String) : ∀ (l : List GoogleSql.Tree.Node) (D : GoogleSql.Tree.Decls), Refuses k (convertedAll n D l) := by
  intro l
  induction l with
  | nil => intro _; exact refuses_ok _
  | cons a l ih =>
    intro D
    unfold convertedAll
    split
    · exact refuses_reasons _ _ _
    · split
      · rename_i he; intro e h; cases h; exact ih _ _ he
      · exact refuses_ok _

theorem refuses_scripted (sha : ByteArray → String) (moved : List String) (ts : List Schema.Table) (x : Mentioned) (source parts notes ex plain fading scopes) :
    Refuses k (scripted sha moved ts x source parts notes ex plain fading scopes) := by
  unfold scripted
  refine refuses_bind (refuses_mapM (fun _ => refuses_convertedAll _ _ _) _) fun _ => ?_
  dsimp only
  generalize List.find? _ _ = found
  cases found with
  | none => exact refuses_failed _
  | some y => exact refuses_ok _

theorem refuses_checkScopes (n : RawNode) (ts : List Schema.Table) (own : Option GoogleSql.Tree.ScopeTable) (ss : List GoogleSql.Tree.Scope) :
    Refuses k (checkScopes n ts own ss) := by
  unfold checkScopes
  repeat' split
  all_goals first | exact refuses_unsupported _ _ _ | exact refuses_ok _

theorem refuses_lastingPlan (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (ts : List Schema.Table) (n : RawNode)
    (start : Start) (texts : List String) : Refuses k (lastingPlan sha desk D ts n start texts) := by
  unfold lastingPlan
  refine refuses_bind (refuses_read _ _ _) fun _ => ?_
  split
  · exact refuses_ok _
  · split
    · exact refuses_ok _
    · exact refuses_reasons _ _ _
  · exact refuses_failed _

theorem refuses_viewStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (ts : List Schema.Table)
    (x : Mentioned) (start : Start) : Refuses k (viewStep sha desk D moved ts x start) := by
  unfold viewStep
  refine refuses_bind (refuses_jobsOf _ _ _) fun _ => refuses_bind (refuses_read _ _ _) fun _ => ?_
  split
  · exact refuses_ok _
  · split
    · exact refuses_unsupported _ _ _
    · split
      · exact refuses_unsupported _ _ _
      · split
        · refine refuses_bind (refuses_checkScopes _ _ _ _) fun _ => ?_
          split
          · refine refuses_bind (refuses_lastingPlan _ _ _ _ _ _ _) fun _ => ?_
            split
            · exact refuses_ok _
            · exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _
          · exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _
        · exact refuses_unsupported _ _ _

theorem refuses_operated (sha : ByteArray → String) (D : GoogleSql.Tree.Decls) (moved : List String) (ts : List Schema.Table) (x : Mentioned) (ns outs notes ex fading scopes) :
    Refuses k (operated sha D moved ts x ns outs notes ex fading scopes) := by
  unfold operated
  refine refuses_bind (refuses_convertedAll _ _ _) fun _ => ?_
  dsimp only
  split
  · exact refuses_unsupported _ _ _
  · split
    · exact refuses_unsupported _ _ _
    · exact refuses_ok _

theorem refuses_keptStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (ts : List Schema.Table)
    (x : Mentioned) (start : Start) (texts fading : List String) : Refuses k (keptStep sha desk D moved ts x start texts fading) := by
  unfold keptStep; dsimp only
  refine refuses_bind (refuses_read _ _ _) fun _ => ?_
  split
  · exact refuses_ok _
  · split
    · exact refuses_failed _
    · split
      · refine refuses_bind (refuses_read _ _ _) fun _ => ?_
        split
        · exact refuses_ok _
        · refine refuses_bind (refuses_checkScopes _ _ _ _) fun _ => ?_
          split
          · exact refuses_failed _
          · split
            · exact refuses_unsupported _ _ _
            · exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _
      · exact refuses_failed _

theorem refuses_operationStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (a : Around) (ts : List Schema.Table)
    (x : Mentioned) (start : Start) (texts : List String) : Refuses k (operationStep sha desk D moved a ts x start texts) := by
  unfold operationStep; dsimp only
  split
  · exact refuses_unsupported _ _ _
  · refine refuses_bind (refuses_jobs _ _ _ _) fun _ => ?_
    split
    · exact refuses_ok _
    · split
      · exact refuses_unsupported _ _ _
      split
      · exact refuses_unsupported _ _ _
      · split
        · split
          · split
            · exact refuses_unsupported _ _ _
            · exact refuses_keptStep _ _ _ _ _ _ _ _ _
          · exact refuses_unsupported _ _ _
        · split
          · exact refuses_reasons _ _ _
          · split
            · exact refuses_unsupported _ _ _
            · exact refuses_bind (refuses_checkScopes _ _ _ _) fun _ => refuses_operated _ _ _ _ _ _ _ _ _ _ _

theorem refuses_scriptStep (sha : ByteArray → String) (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (a : Around) (D : GoogleSql.Tree.Decls)
    (moved : List String) (ts : List Schema.Table) (x : Mentioned) : Refuses k (scriptStep sha ds rs cs a D moved ts x) := by
  unfold scriptStep; dsimp only
  refine refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind (refuses_jobsOf _ _ _) fun _ => ?_
  · unfold namesFree; refuses
  · unfold besideFree; refuses
  · split
    · unfold updateStep; dsimp only
      refine refuses_bind (refuses_read _ _ _) fun _ => ?_
      split
      · exact refuses_ok _
      · split
        · exact refuses_failed _
        · split
          · exact fun e h => refuses_failed (α := Looked) _ e h
          · refine refuses_bind (refuses_jobsOf _ _ _) fun _ => refuses_bind ?_ fun _ => refuses_bind (refuses_mapM (fun _ => refuses_read _ _ _) _) fun _ =>
              refuses_bind (refuses_checkScopes _ _ _ _) fun _ => ?_
            · unfold refreshScripts
              split
              · exact refuses_map (refuses_jobsOf _ _ _)
              · exact refuses_ok _
            · repeat first
                | exact refuses_ok _ | exact refuses_failed _ | exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _ | split
    · split
      · exact refuses_operationStep _ _ _ _ _ _ _ _ _
      · split
        · exact refuses_viewStep _ _ _ _ _ _ _
        · refine refuses_bind (refuses_read _ _ _) fun _ => ?_
          split
          · exact refuses_ok _
          · exact refuses_bind (refuses_checkScopes _ _ _ _) fun _ => refuses_scripted _ _ _ _ _ _ _ _ _ _ _

theorem refuses_namingLate {α : Type} (n : RawNode) {m : M α} (h : Refuses k m) : Refuses k (namingLate n m) := by
  cases m with
  | ok a => exact refuses_ok _
  | error e =>
    intro e' h'
    cases h'
    have := h e rfl
    dsimp only
    split <;> exact this

theorem refuses_nodeStep (sha : ByteArray → String) (ds : Descriptors) (rs : List Response) (f : Fixed) (g : Dependency.Graph)
    (p : Progress) (x : Mentioned) : Refuses rs (nodeStep sha ds rs f g p x) := by
  unfold nodeStep; dsimp only
  repeat' split
  all_goals first
    | exact refuses_ok _
    | exact refuses_map (refuses_queryStep _ _ _ _ _ _ _ _)
    | exact refuses_map (refuses_namingLate _ (refuses_scriptStep _ _ _ _ _ _ _ _ _))

theorem refuses_separated (cs : List ContractDecl) (d : Delivered) : Refuses k (separated cs d) := by
  unfold separated; dsimp only; refuses

theorem refuses_finished (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Progress) (hp : ∀ r ∈ p.needed, ∀ a ∈ i.responses, a.id ≠ r.id) :
    Refuses i.responses (finished sha i f p) := by
  unfold finished; dsimp only
  split
  · rename_i hn; exact refuses_need ⟨by simpa using hn, hp⟩
  · refuses; exact refuses_separated _ _; refuses

end

theorem run_refuses (sha : ByteArray → String) (i : StepInput) : Refuses i.responses (run sha i) := by
  have pass : ∀ {α β : Type} {m : M α} {e : Stop}, Refuses i.responses m → m = .error e →
      Refuses i.responses (.error e : M β) := fun hm he _ h => by cases h; exact hm _ he
  unfold run
  split
  · exact pass (refuses_fixed _ _) ‹_›
  · split
    · exact refuses_failed _
    · split
      · exact pass (refuses_prepared _ _ _ _) ‹_›
      · split
        · exact pass (refuses_foldlM (fun _ _ => refuses_nodeStep _ _ _ _ _ _ _) _ _) ‹_›
        · split
          · rename_i p hp _ _ hf
            exact pass (refuses_finished _ _ _ (p.settled _) (show ∀ r ∈ p.needed, ∀ a ∈ i.responses, a.id ≠ r.id from nodeSteps_needed hp fun _ h => absurd h List.not_mem_nil)) hf
          · exact refuses_ok _

/-- 題名: 変換が理由を示して断るとき、その終了コードは 2 以上であり、成功（0）とも、検証の不成立（1）とも取り違えられない

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `c` — 断ったときの結果
* `t` — 理由の文 -/
theorem step_stopped_exit (sha : ByteArray → String) (i : StepInput) (c : Cli.Outcome) (t : String)
    (h : step sha i = .stopped c t) : 2 ≤ Cli.exitCode c := by
  unfold step at h
  split at h
  · cases h
  · rename_i e he
    have := run_refuses sha i e he
    cases e <;> cases h
    exact this

/-- 題名: 解析器への要求は、空でなく、どれにも、まだ答えが渡されていない。続きの回数の上限は、これまでに渡された答えの数だけで決まる

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `rs` — 要求の並び
* `left` — 続きの回数の上限 -/
theorem step_need (sha : ByteArray → String) (i : StepInput) (rs : List Request) (left : Nat)
    (h : step sha i = .need rs left) : Unanswered i.responses rs ∧ i.responses.length < requestLimit ∧ left = requestLimit - i.responses.length := by
  unfold step at h
  split at h
  · cases h
  · rename_i e he
    have := run_refuses sha i e he
    cases e <;> cases h
    exact this

/-- 題名: 答えを 1 つでも足せば、続きの回数の上限は小さくなるので、やり取りは終わる

変数:
* `sha` — SHA-256 の計算
* `i`、`j` — 前の段の入力と、答えを足した後の段の入力
* `rs`、`rs'` — それぞれの段の要求の並び
* `m`、`n` — それぞれの段の、続きの回数の上限 -/
theorem rounds_fall (sha : ByteArray → String) {i j : StepInput} {rs rs' : List Request} {m n : Nat} (h : step sha i = .need rs m)
    (h' : step sha j = .need rs' n) (hl : i.responses.length < j.responses.length) : n < m := by
  obtain ⟨-, -, rfl⟩ := step_need sha i rs m h
  obtain ⟨-, h2, rfl⟩ := step_need sha j rs' n h'
  omega

end Flowtract.Translate

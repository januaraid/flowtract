import Flowtract.Translate.Noted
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
  · -- a contract with another type than the column has is refused before the answer is looked at
    have hB : ∃ feature say, nodeStep sha ds i.responses f g p x = stopUnsupported x.node.name feature say := by
      simp only [nodeStep, hq, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, h5, queryStep, h6, answerOf_rejected hf ha]
      cases typeFault? f.contracts x.node (((x.node.declaredDeps.filter (¬ f.external.contains ·)).filter (x.reads.filterMap g.resolve).contains).filterMap (foundTable p.tables)) with
      | some t => exact ⟨_, _, rfl⟩
      | none => exact ⟨_, _, rfl⟩
    obtain ⟨feature, say, hB⟩ := hB
    have hF : (pre ++ x :: post).foldlM
        (nodeStep sha ds i.responses f g) ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], [], []⟩ =
        stopUnsupported x.node.name feature say := by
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
    t.items j k s (pre ++ it :: post) needed = stopUnsupported t.node (rejectedItem t.node t.ordering s'.objects it (payloadText payload)) (itemPlaces t.queries it (payloadText payload) ++ definitionHint s'.unread (payloadText payload)) := by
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

/-- 意味: 断る理由の名指しするもの。依存閉包のノードであるか、ノードの名前が空で、宣言されたスキーマか契約の文書についての見出しであること。

例: `p.mart.orders` と `SQL`。空の名前と `declared schema`。 -/
def StepInput.Placed (i : StepInput) (node feature : String) : Prop :=
  (∃ rep tr, i.reading.report = some rep ∧ rep.target = some tr ∧ node ∈ tr.closure) ∨ (node = "" ∧ (feature = "declared schema" ∨ feature = "contract"))

/-- 意味: 答え `k` を渡された判定の、変換を渡さない終わり方。結果の無い終了と、読み取りの答えをそのまま返す終了では、終了コードが 2 以上。要求では、どれにもまだ答えが無く、続きの回数の上限が、
答えの数から決まる。
対応範囲の外という終わり方には、理由が 1 つ以上あり、どの理由も、ノードと見出しについて `N` を満たす。 -/
def Stop.Fits (k : List Response) (N : String → String → Prop) : Stop → Prop
  | .stopped c _ => 2 ≤ Cli.exitCode c ∧ ∀ w, c = .unsupported w → ∃ ds, w = .artifact ds ∧ ds ≠ [] ∧ ∀ d ∈ ds, N d.1 d.2.1
  | .need l left => Unanswered k l ∧ k.length < requestLimit ∧ left = requestLimit - k.length
  | .refused a => 2 ≤ Cli.exitCode a.outcome

/-- A judgement whose ends all fit. -/
def Refuses (k : List Response) (N : String → String → Prop) {α : Type} (m : M α) : Prop := ∀ e, m = .error e → e.Fits k N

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
variable {k : List Response} {N : String → String → Prop}

theorem refuses_ok {α : Type} (a : α) : Refuses k N (.ok a : M α) := fun _ h => by cases h
theorem refuses_need {α : Type} {rs : List Response} {r : List Request} (hr : Unanswered rs r) : Refuses rs N (stopNeed rs r : M α) := by
  unfold stopNeed; split
  · rename_i hl; intro _ h; cases h; exact ⟨hr, hl, rfl⟩
  · intro _ h; cases h; exact ⟨by decide, nofun⟩
theorem refuses_refused {α : Type} {a : Adapter.Answer} (h : 2 ≤ Cli.exitCode a.outcome) : Refuses k N (.error (.refused a) : M α) :=
  fun _ h' => by cases h'; exact h
theorem refuses_input {α : Type} (d : String) : Refuses k N (stopInput d : M α) :=
  fun _ h => by cases h; exact ⟨(by show 2 ≤ 3; decide), nofun⟩
theorem refuses_unsupported {α : Type} (n f d : String) (hN : N n f) : Refuses k N (stopUnsupported n f d : M α) :=
  fun _ h => by cases h; exact ⟨(by show 2 ≤ 4; decide), fun _ h => by cases h; exact ⟨_, rfl, by simp, by simpa using hN⟩⟩
theorem refuses_failed {α : Type} (d : String) : Refuses k N (stopFailed d : M α) :=
  fun _ h => by cases h; exact ⟨(by show 2 ≤ 5; decide), nofun⟩
theorem refuses_reasons {α : Type} (n : String) (r : GoogleSql.Tree.Refusals) (l : List String) (hN : ∀ f, N n f) : Refuses k N (stopReasons n r l : M α) := by
  unfold stopReasons; dsimp only
  split
  · exact refuses_failed _
  · intro _ h; cases h
    refine ⟨(by show 2 ≤ 4; decide), fun _ h => ?_⟩
    cases h
    exact ⟨_, rfl, by simp, fun d hd => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hd; exact hN _⟩

theorem refuses_after {α β : Type} {m : M α} {f : α → M β} (hm : Refuses k N m)
    (hf : ∀ a, m = .ok a → Refuses k N (f a)) : Refuses k N (m >>= f) := by
  cases m with
  | ok a => exact hf a rfl
  | error e => intro e' h; cases h; exact hm e rfl

theorem refuses_bind {α β : Type} {m : M α} {f : α → M β} (hm : Refuses k N m)
    (hf : ∀ a, Refuses k N (f a)) : Refuses k N (m >>= f) := refuses_after hm fun a _ => hf a

theorem refuses_mapM {α β : Type} {f : α → M β} : ∀ l : List α, (∀ a ∈ l, Refuses k N (f a)) → Refuses k N (l.mapM f)
  | [], _ => refuses_ok _
  | x :: l, hf => by
    rw [List.mapM_cons]
    exact refuses_bind (hf x (.head _)) fun _ => refuses_bind (refuses_mapM l fun a ha => hf a (.tail _ ha)) fun _ => refuses_ok _

/-- A step that keeps `P`. -/
theorem refuses_foldlM {α β : Type} {f : β → α → M β} {P : β → Prop} : ∀ (l : List α) (b : β), P b →
    (∀ b, P b → ∀ a ∈ l, Refuses k N (f b a) ∧ ∀ c, f b a = .ok c → P c) → Refuses k N (l.foldlM f b) ∧ ∀ c, l.foldlM f b = .ok c → P c
  | [], _, hb, _ => ⟨refuses_ok _, fun _ h => by cases h; exact hb⟩
  | x :: l, b, hb, hf => by
    rw [List.foldlM_cons]
    have hx := hf b hb x (.head _)
    have rest := fun c hc => refuses_foldlM l c (hx.2 c hc) fun b hb a ha => hf b hb a (.tail _ ha)
    refine ⟨refuses_after hx.1 fun c hc => (rest c hc).1, fun c h => ?_⟩
    obtain ⟨d, hd, h⟩ := bind_ok h
    exact (rest d hd).2 c h

set_option hygiene false in
/-- Take a judgement apart down to its ends. -/
macro "refuses" : tactic => `(tactic|
  repeat first
    | exact refuses_ok _
    | exact refuses_input _ | exact refuses_unsupported _ _ _ (hN _) | exact refuses_failed _
    | exact refuses_reasons _ _ _ hN | assumption | split)

theorem refuses_encode (ds : Descriptors) (id : String) (e : GoogleSql.Analyzer.Entry) (m : Proto.Msg) :
    Refuses k N (encodeRequest ds id e m) := by unfold encodeRequest; refuses

theorem refuses_encodeAnalysis (ds : Descriptors) (id rest : String) (m : Proto.Msg) :
    Refuses k N (encodeAnalysis ds id rest m) := by unfold encodeAnalysis; refuses

theorem refuses_answerOf (ds : Descriptors) (rs : List Response) (n : String) (r : Request) (say : String → String) (hN : ∀ f, N n f) :
    Refuses k N (answerOf ds rs n r say) := by unfold answerOf; refuses

theorem refuses_ask {α : Type} (n : String) (l : List AskRefusal) (hN : ∀ f, N n f) : Refuses k N (stopAsk n l : M α) := by unfold stopAsk; dsimp only; refuses

theorem refuses_queryOf (cs : List ContractDecl) (n : Adapter.RawNode) (hN : ∀ f, N n.name f) : Refuses k N (queryOf cs n) := by unfold queryOf; refuses

/-- What a reading delivers, and the nodes found for its closure. -/
theorem closureNodes_names {content : Adapter.Content} {closure : List String} {nodes : List RawNode} (h : closureNodes content closure = .ok nodes) :
    nodes.map (·.name) = closure := by
  have := mapM_map_eq _ (fun n : String => n) (fun x : RawNode => x.name)
    (fun x y hxy => by
      split at hxy
      · rename_i node hf; cases hxy; simpa using List.find?_some hf
      · cases hxy) closure nodes h
  simpa using this

theorem functionClash_mem : ∀ {nodes : List RawNode} {f a b : String}, Adapter.functionClash? nodes = some (f, a, b) → b ∈ nodes.map (·.name)
  | n :: rest, f, a, b, h => by
    unfold Adapter.functionClash? at h
    rw [show ∀ a b : Option (String × String × String), (a.orElse fun _ => b) = a.or b from fun a _ => by cases a <;> rfl] at h
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · obtain ⟨m, hm, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨g, -, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      exact List.mem_map_of_mem (.tail _ hm)
    · exact .tail _ (functionClash_mem h)

theorem refuses_fixed (sha : ByteArray → String) (i : StepInput) : Refuses k i.Placed (fixed sha i) := by
  unfold fixed
  refine refuses_bind ?_ fun inv => refuses_bind ?_ fun _ => refuses_after ?_ fun x hx =>
    refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ =>
    refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_after ?_ fun nodes hnodes => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ =>
    by dsimp only; exact refuses_bind (by unfold checkSeeds; refuses) fun _ => refuses_ok _
  · unfold invocation
    split
    · intro _ h; cases h; exact ⟨(by show 2 ≤ 2; decide), nofun⟩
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
  · unfold declaredSchemas; dsimp only
    repeat first
      | exact refuses_ok _ | exact refuses_input _ | exact refuses_failed _ | exact refuses_unsupported _ _ _ (.inr ⟨rfl, .inl rfl⟩) | split
  · unfold contractsOf
    repeat first
      | exact refuses_ok _ | exact refuses_input _ | exact refuses_failed _ | exact refuses_unsupported _ _ _ (.inr ⟨rfl, .inr rfl⟩) | split
  · exact refuses_mapM _ (fun _ _ => by refuses)
  · unfold checkWildcards
    split
    · rename_i n hn
      exact refuses_unsupported _ _ _ (.inl ⟨x.1, x.2, (targetReading_ok hx).2.1, (targetReading_ok hx).2.2, List.mem_of_find?_eq_some hn⟩)
    · exact refuses_ok _
  · exact refuses_mapM _ (fun _ _ => by refuses)
  all_goals
    have placed : ∀ n ∈ nodes.map (·.name), ∀ f, i.Placed n f := fun n hn _ =>
      .inl ⟨x.1, x.2, (targetReading_ok hx).2.1, (targetReading_ok hx).2.2, closureNodes_names hnodes ▸ hn⟩
  · unfold checkKinds
    split
    · rename_i n hn
      exact refuses_unsupported _ _ _ (placed _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hn)) _)
    · split
      · rename_i hc
        exact refuses_unsupported _ _ _ (placed _ (functionClash_mem hc) _)
      · exact refuses_ok _
  · refine refuses_mapM _ (fun n hn => ?_)
    split
    · exact refuses_ok _
    · rename_i he
      intro e' h
      cases h
      exact refuses_queryOf _ n (placed _ (List.mem_map_of_mem hn)) _ he

theorem refuses_prepared (sha : ByteArray → String) (ds : Descriptors) (rs : List Response)
    (f : Fixed) (hN : ∀ x ∈ f.static.sqls, ∀ g, N x.1.name g) : Refuses rs N (prepared sha ds rs f) := by
  unfold prepared
  refine refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => ?_
  · unfold checkResponses; dsimp only
    have hu : Refuses rs N (if !(rs.map (·.id)).Nodup then stopFailed "two answers to one request" else (pure () : M Unit)) := by
      split
      · exact refuses_failed _
      · exact refuses_ok _
    split
    · exact refuses_bind (refuses_failed _) fun _ => hu
    · exact hu
  · exact refuses_mapM _ fun _ _ => refuses_encode _ _ _ _
  · unfold roundA
    refine refuses_after (refuses_mapM _ fun x hx => refuses_bind (refuses_answerOf _ _ _ _ _ (hN _ (List.of_mem_zip hx).1)) fun _ => by
      repeat first | exact refuses_ok _ | exact refuses_failed _ | split) fun answers ha => ?_
    have hkeep := mapM_map_eq _ (fun x : (RawNode × String) × Request => x.1) (fun y : RawNode × String × Request × Option (List String × ByteArray) => (y.1, y.2.1))
      (fun x y h => by
        obtain ⟨⟨n, sql⟩, r⟩ := x
        obtain ⟨a, -, h⟩ := bind_ok h
        split at h
        · cases h; rfl
        · split at h <;> cases h; rfl) _ answers ha
    have named : ∀ y ∈ answers, ∀ g, N y.1.name g := fun y hy => by
      have : (y.1, y.2.1) ∈ (f.static.sqls.zip _).map (·.1) := hkeep ▸ List.mem_map_of_mem hy
      obtain ⟨z, hz, e⟩ := List.mem_map.1 this
      have := hN _ (List.of_mem_zip hz).1
      rw [e] at this; exact this
    have rest : ∀ (l : List (RawNode × String × Request × Option (List String × ByteArray))), (∀ y ∈ l, ∀ g, N y.1.name g) → Refuses rs N (do
        let _ ← l.mapM fun (n, _, _, a) => readsNoAssertion n (a.map (·.1))
        pure (l.filterMap fun (n, sql, r, a) => a.map fun (names, payload) => (⟨n, sql, r, names, payload⟩ : Mentioned))) := fun l hl =>
      refuses_bind (refuses_mapM _ (fun x hx => by
        have hN := hl x hx
        obtain ⟨n, _, _, a⟩ := x
        show Refuses _ N (readsNoAssertion n (a.map (·.1)))
        unfold readsNoAssertion
        split
        · exact refuses_unsupported _ _ _ (hN _)
        · exact refuses_ok _)) fun _ => refuses_ok _
    have open' : ∀ r ∈ answers.filterMap (fun (_, _, r, a) => if a.isNone then some r else none), ∀ a ∈ rs, a.id ≠ r.id := by
      intro r hr
      obtain ⟨y, hy, he⟩ := List.mem_filterMap.1 hr
      obtain ⟨x, -, hx⟩ := mapM_ok_mem _ _ _ ha y hy
      obtain ⟨o, ho, hx⟩ := bind_ok hx
      cases o with
      | none => cases hx; cases he; exact answerOf_none ho
      | some q => dsimp only at hx; split at hx <;> cases hx; cases he
    dsimp only
    split
    · rename_i hm
      exact refuses_bind (refuses_need ⟨by simpa using hm, open'⟩) fun _ => rest _ named
    · exact rest _ named
  · dsimp only
    split
    · exact refuses_bind (refuses_input _) fun _ => refuses_ok _
    · exact refuses_ok _

theorem refuses_understood (D : GoogleSql.Tree.Decls) (n sql : String) (m : Proto.Msg) (hN : ∀ f, N n f) : Refuses k N (understood D n sql m) := by
  unfold understood
  dsimp only
  split
  · exact refuses_reasons _ _ _ hN
  · split
    · exact refuses_reasons _ _ _ hN
    · split
      · exact refuses_unsupported _ _ _ (hN _)
      · split
        · exact refuses_ok _
        · exact refuses_reasons _ _ _ hN

theorem refuses_map {α β : Type} {m : M α} {f : α → β} (h : Refuses k N m) : Refuses k N (m.map f) := by
  cases m with
  | ok a => exact refuses_ok _
  | error e => intro _ h'; cases h'; exact h _ rfl

theorem refuses_queryStep (sha : ByteArray → String) (ds : Descriptors) (rs : List Response) (f : Fixed) (D : GoogleSql.Tree.Decls)
    (moved : List String) (ts : List Schema.Table) (x : Mentioned) (hN : ∀ f, N x.node.name f) : Refuses k N (queryStep sha ds rs f D moved ts x) := by
  have pass : ∀ {α β : Type} {m : M α} {e : Stop}, Refuses k N m → m = .error e →
      Refuses k N (.error e : M β) := fun hm he _ h => by cases h; exact hm _ he
  unfold queryStep
  split
  · exact refuses_unsupported _ _ _ (hN _)
  split
  · refine pass ?_ ‹_›
    unfold request
    split
    · exact refuses_encodeAnalysis _ _ _ _
    · exact refuses_ask _ _ hN
  · split
    · exact pass (refuses_answerOf _ _ _ _ _ hN) ‹_›
    · exact refuses_ok _
    · split
      · exact pass (refuses_understood _ _ _ _ hN) ‹_›
      · dsimp only; refuses

theorem refuses_answer (t : Desk) (s : GoogleSql.Tree.Scope) (it : GoogleSql.Tree.Script.Item) (r : Request) (made : List (String × Option String)) (hN : ∀ f, N t.node f) : Refuses k N (t.answer s it r made) := by
  unfold Desk.answer
  split
  · exact refuses_unsupported _ _ _ (hN _)
  · exact refuses_answerOf _ _ _ _ _ hN

theorem refuses_items (t : Desk) (j : Nat) (hN : ∀ f, N t.node f) : ∀ (its : List GoogleSql.Tree.Script.Item) (n : Nat) (s : GoogleSql.Tree.Scope) (needed : List Request),
    Refuses k N (t.items j n s its needed)
  | [], _, _, _ => refuses_ok _
  | it :: its, n, s, needed => by
    unfold Desk.items
    refine refuses_bind ?_ fun r => refuses_bind (refuses_answer _ _ _ _ _ hN) fun a => ?_
    · unfold Desk.statement
      dsimp only
      split
      · exact refuses_unsupported _ _ _ (hN _)
      · exact refuses_unsupported _ _ _ (hN _)
      split
      · exact refuses_unsupported _ _ _ (hN _)
      · exact refuses_unsupported _ _ _ (hN _)
      split
      · exact refuses_unsupported _ _ _ (hN _)
      · split
        · exact refuses_ask _ _ hN
        · split
          · exact refuses_encodeAnalysis _ _ _ _
          · exact refuses_ask _ _ hN
    · split
      · split
        · exact refuses_ok _
        · exact refuses_items t j hN its _ _ _
      · split
        · exact refuses_reasons _ _ _ hN
        · refine refuses_bind (refuses_items t j hN its _ _ _) fun _ => ?_
          split <;> exact refuses_ok _

theorem refuses_jobs (t : Desk) (hN : ∀ f, N t.node f) : ∀ (texts : List String) (j : Nat) (s : GoogleSql.Tree.Scope), Refuses k N (t.jobs j s texts)
  | [], _, _ => refuses_ok _
  | text :: texts, j, s => by
    unfold Desk.jobs
    refine refuses_bind (refuses_encode _ _ _ _) fun r => refuses_bind (refuses_answerOf _ _ _ _ _ hN) fun a => ?_
    split
    · exact refuses_ok _
    · split
      · exact refuses_reasons _ _ _ hN
      · refine refuses_bind (refuses_items _ _ hN _ _ _ _) fun _ => ?_
        split
        · exact refuses_ok _
        · refine refuses_bind (refuses_jobs t hN texts _ _) fun _ => ?_
          split <;> exact refuses_ok _

theorem refuses_read (w : Script) (desk : String → Desk) (sha : ByteArray → String) (hd : ∀ p f, N (desk p).node f) : Refuses k N (w.read desk sha) := by
  unfold Script.read
  have hN := hd w.path
  refine refuses_bind (refuses_jobs _ hN _ _ _) fun _ => ?_
  refuses

theorem refuses_jobsOf (n : RawNode) (cols : List String) (path : Adapter.RunPath) (hN : ∀ f, N n.name f) : Refuses k N (jobsOf n cols path) := by
  unfold jobsOf; refuses

theorem refuses_convertedAll (n : String) (hN : ∀ f, N n f) : ∀ (l : List GoogleSql.Tree.Node) (D : GoogleSql.Tree.Decls), Refuses k N (convertedAll n D l) := by
  intro l
  induction l with
  | nil => intro _; exact refuses_ok _
  | cons a l ih =>
    intro D
    unfold convertedAll
    split
    · exact refuses_reasons _ _ _ hN
    · split
      · rename_i he; intro e h; cases h; exact ih _ _ he
      · exact refuses_ok _

theorem refuses_scripted (sha : ByteArray → String) (moved : List String) (ts : List Schema.Table) (x : Mentioned) (source parts notes ex plain fading scopes) (hN : ∀ f, N x.node.name f) :
    Refuses k N (scripted sha moved ts x source parts notes ex plain fading scopes) := by
  unfold scripted
  refine refuses_bind (refuses_mapM _ fun _ _ => refuses_convertedAll _ hN _ _) fun _ => ?_
  dsimp only
  generalize List.find? _ _ = found
  cases found with
  | none => exact refuses_failed _
  | some y => exact refuses_ok _

theorem refuses_checkScopes (n : RawNode) (ts : List Schema.Table) (own : Option GoogleSql.Tree.ScopeTable) (ss : List GoogleSql.Tree.Scope) (hN : ∀ f, N n.name f) :
    Refuses k N (checkScopes n ts own ss) := by
  unfold checkScopes
  repeat' split
  all_goals first | exact refuses_failed _ | exact refuses_unsupported _ _ _ (hN _) | exact refuses_ok _

theorem refuses_lastingPlan (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (ts : List Schema.Table) (n : RawNode)
    (start : Start) (texts : List String) (hd : ∀ p f, N (desk p).node f) (hN : ∀ f, N n.name f) : Refuses k N (lastingPlan sha desk D ts n start texts) := by
  unfold lastingPlan
  refine refuses_bind (refuses_read _ _ _ hd) fun _ => ?_
  split
  · exact refuses_ok _
  · split
    · exact refuses_ok _
    · exact refuses_reasons _ _ _ hN
  · exact refuses_failed _

theorem refuses_viewStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (ts : List Schema.Table)
    (x : Mentioned) (start : Start) (hd : ∀ p f, N (desk p).node f) (hN : ∀ f, N x.node.name f) : Refuses k N (viewStep sha desk D moved ts x start) := by
  unfold viewStep
  refine refuses_bind (refuses_jobsOf _ _ _ hN) fun _ => refuses_bind (refuses_read _ _ _ hd) fun _ => ?_
  split
  · exact refuses_ok _
  · split
    · exact refuses_unsupported _ _ _ (hN _)
    · split
      · exact refuses_unsupported _ _ _ (hN _)
      · split
        · refine refuses_bind (refuses_checkScopes _ _ _ _ hN) fun _ => ?_
          split
          · refine refuses_bind (refuses_lastingPlan _ _ _ _ _ _ _ hd hN) fun _ => ?_
            split
            · exact refuses_ok _
            · exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _ hN
          · exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _ hN
        · exact refuses_unsupported _ _ _ (hN _)

theorem refuses_operated (sha : ByteArray → String) (D : GoogleSql.Tree.Decls) (moved : List String) (ts : List Schema.Table) (x : Mentioned) (ns outs notes ex fading scopes) (hN : ∀ f, N x.node.name f) :
    Refuses k N (operated sha D moved ts x ns outs notes ex fading scopes) := by
  unfold operated
  refine refuses_bind (refuses_convertedAll _ hN _ _) fun _ => ?_
  dsimp only
  split
  · exact refuses_unsupported _ _ _ (hN _)
  · split
    · exact refuses_unsupported _ _ _ (hN _)
    · exact refuses_ok _

theorem refuses_keptStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (ts : List Schema.Table)
    (x : Mentioned) (start : Start) (texts fading : List String) (hd : ∀ p f, N (desk p).node f) (hN : ∀ f, N x.node.name f) : Refuses k N (keptStep sha desk D moved ts x start texts fading) := by
  unfold keptStep; dsimp only
  refine refuses_bind (refuses_read _ _ _ hd) fun _ => ?_
  split
  · exact refuses_ok _
  · split
    · exact refuses_failed _
    · split
      · refine refuses_bind (refuses_read _ _ _ hd) fun _ => ?_
        split
        · exact refuses_ok _
        · refine refuses_bind (refuses_checkScopes _ _ _ _ hN) fun _ => ?_
          split
          · exact refuses_failed _
          · split
            · exact refuses_unsupported _ _ _ (hN _)
            · exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _ hN
      · exact refuses_failed _

theorem refuses_filesColumns (ts : List Schema.Table) (n : String) (w : List GoogleSql.Tree.Col) (parts : Nat) (hN : ∀ f, N n f) : Refuses k N (filesColumns ts n w parts) := by
  unfold filesColumns; dsimp only
  repeat' split
  all_goals first | exact refuses_ok _ | exact refuses_unsupported _ _ _ (hN _) | exact refuses_input _

theorem refuses_filesStep (sha : ByteArray → String) (a : Around) (ts : List Schema.Table) (x : Mentioned) (cs : List GoogleSql.Tree.Command) (s : GoogleSql.Tree.Scope)
    (ex : List Exchange) (hN : ∀ f, N x.node.name f) : Refuses k N (filesStep sha a ts x cs s ex) := by
  unfold filesStep; dsimp only
  split
  · exact refuses_unsupported _ _ _ (hN _)
  · split
    · split
      · exact refuses_unsupported _ _ _ (hN _)
      · exact refuses_bind (refuses_checkScopes _ _ _ _ hN) fun _ => refuses_bind (refuses_filesColumns _ _ _ _ hN) fun _ => refuses_bind (refuses_convertedAll _ hN _ _) fun _ => refuses_ok _
    · exact refuses_unsupported _ _ _ (hN _)

theorem refuses_shownStep (sha : ByteArray → String) (ages : List Schema.Table) (D : GoogleSql.Tree.Decls) (moved : List String) (ts : List Schema.Table) (x : Mentioned) (start : Start)
    (cs : List GoogleSql.Tree.Command) (s : GoogleSql.Tree.Scope) (ex : List Exchange) (hN : ∀ f, N x.node.name f) : Refuses k N (shownStep sha ages D moved ts x start cs s ex) := by
  unfold shownStep; dsimp only
  split
  · exact refuses_unsupported _ _ _ (hN _)
  · split
    · exact refuses_unsupported _ _ _ (hN _)
    · split
      · exact refuses_reasons _ _ _ hN
      · split
        · split
          · exact refuses_unsupported _ _ _ (hN _)
          split
          · exact refuses_unsupported _ _ _ (hN _)
          · refine refuses_bind (refuses_checkScopes _ _ _ _ hN) fun _ => ?_
            split
            · split
              · exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _ hN
              · exact refuses_bind (refuses_reasons _ _ _ hN) fun _ => refuses_scripted _ _ _ _ _ _ _ _ _ _ _ hN
            · exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _ hN
        · exact refuses_unsupported _ _ _ (hN _)

theorem refuses_operationStep (sha : ByteArray → String) (desk : String → Desk) (D : GoogleSql.Tree.Decls) (moved : List String) (a : Around) (ts : List Schema.Table)
    (x : Mentioned) (start : Start) (texts : List String) (hd : ∀ p f, N (desk p).node f) (hN : ∀ f, N x.node.name f) : Refuses k N (operationStep sha desk D moved a ts x start texts) := by
  unfold operationStep; dsimp only
  split
  · exact refuses_unsupported _ _ _ (hN _)
  · refine refuses_bind (refuses_jobs _ (hd _) _ _ _) fun _ => ?_
    split
    · exact refuses_ok _
    · split
      · exact refuses_unsupported _ _ _ (hN _)
      split
      · exact refuses_filesStep _ _ _ _ _ _ _ hN
      split
      · exact refuses_shownStep _ _ _ _ _ _ _ _ _ _ hN
      split
      · exact refuses_unsupported _ _ _ (hN _)
      split
      · exact refuses_unsupported _ _ _ (hN _)
      · split
        · split
          · split
            · exact refuses_unsupported _ _ _ (hN _)
            · exact refuses_keptStep _ _ _ _ _ _ _ _ _ hd hN
          · exact refuses_unsupported _ _ _ (hN _)
        · split
          · exact refuses_reasons _ _ _ hN
          · split
            · exact refuses_unsupported _ _ _ (hN _)
            split
            · exact refuses_unsupported _ _ _ (hN _)
            · exact refuses_bind (refuses_checkScopes _ _ _ _ hN) fun _ => refuses_operated _ _ _ _ _ _ _ _ _ _ _ hN

theorem refuses_scriptStep (sha : ByteArray → String) (ds : Descriptors) (rs : List Response) (cs : List ContractDecl) (a : Around) (D : GoogleSql.Tree.Decls)
    (moved : List String) (ts : List Schema.Table) (x : Mentioned) (hN : ∀ f, N x.node.name f) : Refuses k N (scriptStep sha ds rs cs a D moved ts x) := by
  unfold scriptStep; dsimp only
  have hd : ∀ (_ : String) (f : String), N x.node.name f := fun _ => hN
  refine refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind (refuses_jobsOf _ _ _ hN) fun _ => ?_
  · unfold namesFree; refuses
  · unfold besideFree; refuses
  · split
    · unfold updateStep; dsimp only
      refine refuses_bind (refuses_read _ _ _ hd) fun _ => ?_
      split
      · exact refuses_ok _
      · split
        · exact refuses_failed _
        · split
          · exact fun e h => refuses_failed (α := Looked) _ e h
          · refine refuses_bind (refuses_jobsOf _ _ _ hN) fun _ => refuses_bind ?_ fun _ => refuses_bind (refuses_mapM _ fun _ _ => refuses_read _ _ _ hd) fun _ =>
              refuses_bind (refuses_checkScopes _ _ _ _ hN) fun _ => ?_
            · unfold refreshScripts
              split
              · exact refuses_map (refuses_jobsOf _ _ _ hN)
              · exact refuses_ok _
            · repeat first
                | exact refuses_ok _ | exact refuses_failed _ | exact refuses_scripted _ _ _ _ _ _ _ _ _ _ _ hN | split
    · split
      · exact refuses_operationStep _ _ _ _ _ _ _ _ _ hd hN
      · split
        · exact refuses_viewStep _ _ _ _ _ _ _ hd hN
        · refine refuses_bind (refuses_read _ _ _ hd) fun _ => ?_
          split
          · exact refuses_ok _
          · exact refuses_bind (refuses_checkScopes _ _ _ _ hN) fun _ => refuses_scripted _ _ _ _ _ _ _ _ _ _ _ hN

theorem refuses_namingLate {α : Type} (n : RawNode) {m : M α} (h : Refuses k N m) : Refuses k N (namingLate n m) := by
  cases m with
  | ok a => exact refuses_ok _
  | error e =>
    intro e' h'
    cases h'
    have := h e rfl
    dsimp only
    split
    · refine ⟨(by show 2 ≤ 4; decide), fun _ h => ?_⟩
      obtain ⟨ds, h1, h2, h3⟩ := this.2 _ rfl
      cases h1
      cases h
      exact ⟨_, rfl, by simpa using h2, fun d hd => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd; exact h3 y hy⟩
    · exact this

theorem refuses_nodeStep (sha : ByteArray → String) (ds : Descriptors) (rs : List Response) (f : Fixed) (g : Dependency.Graph)
    (p : Progress) (x : Mentioned) (hN : ∀ f, N x.node.name f) : Refuses rs N (nodeStep sha ds rs f g p x) := by
  unfold nodeStep; dsimp only
  repeat' split
  all_goals first
    | exact refuses_ok _
    | exact refuses_map (refuses_queryStep _ _ _ _ _ _ _ _ hN)
    | exact refuses_map (refuses_namingLate _ (refuses_scriptStep _ _ _ _ _ _ _ _ _ hN))

theorem refuses_separated (cs : List ContractDecl) (d : Delivered) (hN : ∀ f, N d.target f) : Refuses k N (separated cs d) := by
  unfold separated; dsimp only; refuses

/-- A property of what one of two searches finds. -/
theorem of_or {α : Type} {P : α → Prop} {a b : Option α} (ha : ∀ x, a = some x → P x) (hb : ∀ x, b = some x → P x) : ∀ x, a.or b = some x → P x := by
  intro x h
  cases a with
  | none => exact hb x h
  | some y => exact ha x h

theorem of_findSome {α β : Type} {P : β → Prop} {l : List α} {f : α → Option β} (h : ∀ a ∈ l, ∀ x, f a = some x → P x) : ∀ x, l.findSome? f = some x → P x := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.exists_of_findSome?_eq_some hx
  exact h a ha x hx

theorem of_find {α β : Type} {P : β → Prop} {l : List α} {p : α → Bool} {g : α → β} (h : ∀ a ∈ l, P (g a)) : ∀ x, (l.find? p).map g = some x → P x := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact h a (List.mem_of_find?_eq_some ha)

theorem of_map {α β : Type} {P : β → Prop} {o : Option α} {g : α → β} (h : ∀ a, P (g a)) : ∀ x, o.map g = some x → P x := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact h a

/-- Every reason that is found only when the whole pipeline is known names a node of it. -/
theorem crossFault_named {done : List Done} {names : List String} (hd : ∀ d ∈ done, d.raw.name ∈ names) {target : String} (ht : target ∈ names) {drops : Bool} {files : List String}
    {ws : List Adapter.Writer} {besides : List (String × String)} {nodes : List RawNode} {cs : List ContractDecl} {L : List GoogleSql.Tree.Converted} :
    ∀ y, crossFault? target drops files ws besides nodes cs done L = some y → y.1 ∈ names := by
  unfold crossFault?
  refine of_or (of_or (of_or (of_or (of_or (of_or ?_ ?_) ?_) ?_) ?_) ?_) (of_or ?_ ?_)
  · unfold viewFault?
    refine of_or ?_ ?_
    · unfold zoneFault?
      split
      · rename_i d h; intro y e; cases e; exact hd d (List.mem_of_find?_eq_some h)
      · exact of_find hd
    · exact of_find hd
  · unfold splitFault?
    exact of_or (of_findSome fun d hm => of_map fun _ => hd d hm) (of_findSome fun d hm => of_map fun _ => hd d hm)
  · unfold takenFault?
    exact of_findSome fun d hm => of_findSome fun _ _ => of_map fun _ => hd d hm
  · unfold kindFault?
    refine of_findSome fun d hm => of_findSome fun _ _ => of_or (of_map fun _ => hd d hm) ?_
    split
    · exact of_map fun _ => hd d hm
    · intro _ e; cases e
  · unfold twofoldFault?
    exact of_findSome fun _ _ => of_findSome fun d hm => of_map fun _ => hd d hm
  · unfold besideFault? looseFault?
    exact of_or (of_findSome fun d hm => of_findSome fun _ _ => of_map fun _ => hd d hm) (of_findSome fun d hm => of_map fun _ => hd d hm)
  · unfold openFault?
    refine of_findSome fun d _ y h => ?_
    split at h
    · cases h
    · exact of_find (P := fun y : String × String × String => y.1 ∈ names) hd y h
  · refine of_or ?_ (of_or ?_ (of_or ?_ (of_or ?_ (of_or ?_ ?_))))
    · unfold keyFault?
      refine of_or ?_ (of_or ?_ (of_or ?_ (of_or ?_ (of_or ?_ (of_or ?_ (of_or ?_ (of_or ?_ ?_)))))))
      · unfold referenceFault?
        exact of_findSome fun d hm => of_findSome fun _ _ => of_map fun _ => hd d hm
      · exact of_findSome fun d hm => of_map fun _ => hd d hm
      · unfold movedKey?
        refine of_findSome fun d hm => of_findSome fun _ _ y h => ?_
        dsimp only at h
        split at h
        · cases h; exact hd d hm
        · cases h
      · unfold strandedKey?
        refine of_findSome fun d hm => of_findSome fun _ _ y h => ?_
        split at h
        · cases h; exact hd d hm
        · cases h
      · intro y h
        obtain ⟨x, hx, h⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨d, h1, h2⟩ := List.any_eq_true.1 (Bool.and_eq_true_iff.1 (List.mem_filter.1 hx).2).2
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun d : Done => d.makes x.2.1 || d.tables.any (·.table == x.2.1)) |>.2 ⟨d, h1, h2⟩)
        dsimp only at h
        rw [he] at h
        split at h
        · cases h
        · split at h
          · cases h; exact hd e (List.mem_of_find?_eq_some he)
          · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
            split at h
            · cases h
            · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
              exact hd e (List.mem_of_find?_eq_some he)
      · unfold lateKey?
        exact of_findSome fun d hm => of_findSome fun _ _ => of_map fun _ => hd d hm
      · unfold hiddenKey?
        refine of_findSome fun d hm => of_findSome fun _ _ y h => ?_
        split at h
        · cases h
        · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
          split at h
          · cases h
          · cases h; exact hd d hm
      · unfold referredKey?
        refine of_findSome fun d hm => of_or (of_map fun _ => hd d hm) (of_findSome fun u _ y h => ?_)
        obtain ⟨_, to, cols⟩ := u
        dsimp only at h
        split at h
        · cases h
        · cases h; exact hd d hm
      · intro y h
        obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
        dsimp only at h
        split at h
        · cases h
        · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨d, hm, he⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hx))
          dsimp only
          rw [← he]
          exact hd d hm
    · unfold elsewhereFault?
      dsimp only
      split
      · intro y h; cases h
      · exact of_findSome fun d hm => of_map fun _ => hd d hm
    · unfold readingFault?
      exact of_findSome fun _ _ => of_findSome fun d hm => of_map fun _ => hd d hm
    · unfold otherDefinition?
      exact of_findSome fun _ _ => of_findSome fun d hm => of_map fun _ => hd d hm
    · unfold lostDefinition?
      refine of_findSome fun _ _ y h => ?_
      split at h
      · cases h
      · obtain ⟨d, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        exact hd d (List.mem_of_find?_eq_some h1)
    · refine of_or (of_or ?_ (of_or ?_ ?_)) ?_
      · unfold earlierFault?
        refine of_findSome fun d hm y h => ?_
        dsimp only at h
        repeat' split at h
        all_goals first | (cases h; done) | (cases h; exact hd d hm)
      · refine of_or ?_ ?_
        · unfold shownFault?
          intro y h
          dsimp only at h
          split at h
          · cases h
          · cases h; exact ht
        · unfold seenFault?
          refine of_findSome fun d hm y h => ?_
          dsimp only at h
          split at h
          · cases h
          · exact of_or (P := fun y : String × String × String => y.1 ∈ names) (of_find hd) (of_find hd) y h
      · refine of_or ?_ ?_
        · unfold begunFault?
          refine of_findSome fun d hm y h => ?_
          dsimp only at h
          split at h
          · cases h
          · split at h
            · exact of_find (P := fun y : String × String × String => y.1 ∈ names) hd y h
            · exact of_or (P := fun y : String × String × String => y.1 ∈ names) (of_find hd) (of_or (of_find hd) (of_find hd)) y h
        · unfold aheadFault?
          exact of_findSome fun d hm => of_map fun _ => hd d (List.mem_filter.1 hm).1
      · unfold viewsFault? calledFault?
        exact of_or (of_find hd) (of_findSome fun d hm => of_findSome fun _ _ => of_map fun _ => hd d hm)

theorem cachedFaultsBy_named : ∀ (vs us : GoogleSql.Core.ViewMarks) (done : List Done) (cs : List GoogleSql.Tree.Converted) (y : String × String × String),
    cachedFaultsBy vs us done cs = some y → y.1 ∈ cs.map (·.name)
  | _, _, [], _, _, h => by simp [cachedFaultsBy] at h
  | _, _, _ :: _, [], _, h => by simp [cachedFaultsBy] at h
  | vs, us, d :: ds, x :: xs, y, h => by
    unfold cachedFaultsBy at h
    dsimp only at h
    split at h
    · cases h; exact .head _
    · split at h
      all_goals exact .tail _ (cachedFaultsBy_named _ _ ds xs y h)

theorem cachedFault_named {inputs : List String} {done : List Done} {cs : List GoogleSql.Tree.Converted} {names : List String}
    (hd : ∀ d ∈ done, d.raw.name ∈ names) (hc : ∀ x ∈ cs, x.name ∈ names) : ∀ y, cachedFault? inputs done cs = some y → y.1 ∈ names := by
  intro y h
  unfold cachedFault? at h
  dsimp only at h
  split at h
  · rename_i n m hf
    cases h
    exact of_findSome (P := fun z : String × String => z.1 ∈ names) (fun d hm z hz => by
      split at hz
      · exact of_map (P := fun z : String × String => z.1 ∈ names) (fun _ => hd d hm) z hz
      · cases hz) _ hf
  · split at h
    · rename_i d hs
      cases h
      exact hd d (List.mem_of_find?_eq_some hs)
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 (cachedFaultsBy_named _ _ _ _ _ h)
      exact e ▸ hc x hx

theorem momentsInBy_named {moved : List String} : ∀ (ms : GoogleSql.Core.ViewBases) (es : GoogleSql.Core.Stages) (y : String × String),
    momentsInBy moved ms es = some y → y.1 ∈ es.map (·.1)
  | _, [], _, h => by simp [momentsInBy] at h
  | ms, (n, x) :: es, y, h => by
    unfold momentsInBy at h
    revert y
    refine of_or (of_map fun _ => .head _) fun y h => ?_
    split at h
    all_goals exact .tail _ (momentsInBy_named _ es y h)

theorem pastFault_named {inputs : List Schema.Table} {nodes : List (String × List (String × GoogleSql.Core.SqlType) × GoogleSql.Core.Stage)} :
    ∀ y, pastFault? inputs nodes = some y → y.1 ∈ nodes.map (·.1) := by
  unfold pastFault?
  refine of_or (fun y h => ?_) (of_findSome fun x hx => of_findSome fun n _ y h => ?_)
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa using momentsInBy_named _ _ z hz
  · have hm := List.mem_map_of_mem (f := (·.1)) hx
    repeat' split at h
    all_goals first | (cases h; exact hm) | cases h

/-- The reason that something a node uses can be made by an entry that is not before it, or that two names differ in letter case only, names a node of the pipeline. -/
theorem makerFault_named {done : List Done} {names : List String} (hd : ∀ d ∈ done, d.raw.name ∈ names) {writers : List Adapter.Writer} {nodes : List RawNode} :
    ∀ y, makerFault? writers nodes done = some y → y.1 ∈ names := by
  unfold makerFault?
  refine of_or (of_or ?_ (of_findSome fun d hm => of_map fun _ => hd d hm)) (of_or (of_findSome fun d hm => of_map fun _ => hd d hm)
    (of_or (of_findSome fun d hm => of_map fun _ => hd d hm) (of_findSome fun d hm => of_map fun _ => hd d hm)))
  unfold caseFault?
  split
  · intro _ e; cases e
  · exact of_findSome fun d hm => of_findSome fun _ _ => of_map fun _ => hd d hm

theorem refuses_besided {done : List Done} {m : M Delivered} (h : Refuses k N m) : Refuses k N (besided done m) := by
  unfold besided
  split
  · split
    · exact refuses_ok _
    · exact refuses_failed _
  · exact h

theorem refuses_spanned {done : List Done} {m : M Delivered} (h : Refuses k N m) : Refuses k N (spanned done m) := by
  unfold spanned
  split
  · split
    · exact refuses_ok _
    · exact refuses_failed _
  · exact h

theorem refuses_noticed {ages : List Schema.Table} {done : List Done} {m : M Delivered} (hN : ∀ d ∈ done, ∀ f, N d.raw.name f) (h : Refuses k N m) : Refuses k N (noticed ages done m) := by
  unfold noticed
  split
  · split
    · rename_i n c t hq
      exact refuses_unsupported _ _ _ (of_findSome (P := fun y : String × String × String => N y.1 y.2.1) (fun d hm => of_map fun _ => hN d hm _) _ hq)
    · exact refuses_ok _
  · exact h

theorem refuses_finished (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Progress) (hd : ∀ d ∈ p.done, d.raw.name ∈ f.static.tr.closure)
    (ht : f.static.tr.name ∈ f.static.tr.closure) (placed : ∀ n ∈ f.static.tr.closure, ∀ g, N n g) (hp : ∀ r ∈ p.needed, ∀ a ∈ i.responses, a.id ≠ r.id) : Refuses i.responses N (finished sha i f p) := by
  unfold finished
  split
  · rename_i hn; exact refuses_need ⟨by simpa using hn, hp⟩
  · split
    · exact refuses_failed _
    · split
      · exact refuses_input _
      · split
        · exact refuses_reasons _ _ _ (placed _ ht)
        · rename_i cs hconv
          have hshape := GoogleSql.Tree.stagesConv_shape (GoogleSql.Tree.Stages.conv_ok hconv).2.2.2
          have hnames : cs.map (·.name) = p.done.map (·.raw.name) := by
            simpa [treesOf, Function.comp_def] using congrArg (List.map (·.1)) hshape
          have hc : ∀ x ∈ cs, x.name ∈ f.static.tr.closure := fun x hx => by
            have : x.name ∈ p.done.map (·.raw.name) := hnames ▸ List.mem_map_of_mem hx
            obtain ⟨d, hm, e⟩ := List.mem_map.1 this
            exact e ▸ hd d hm
          split
          · rename_i n t hq
            refine refuses_unsupported _ _ _ (placed _ ?_ _)
            refine of_or (P := fun y : String × String => y.1 ∈ f.static.tr.closure) (of_findSome fun x hx => of_map fun _ => hc x hx) (fun y h => ?_) _ hq
            have := pastFault_named y h
            simp only [List.map_map] at this
            obtain ⟨x, hx, e⟩ := List.mem_map.1 this
            exact e ▸ hc x hx
          · split
            · rename_i n c t hq
              exact refuses_unsupported _ _ _ (placed _ (of_or (P := fun y : String × String × String => y.1 ∈ f.static.tr.closure)
                (cachedFault_named hd hc) (of_or (crossFault_named hd ht) (makerFault_named hd)) _ hq) _)
            · dsimp only
              split
              · exact refuses_noticed (fun d hm => placed _ (hd d hm)) (refuses_besided (refuses_spanned (refuses_separated _ _ (placed _ ht))))
              · exact refuses_failed _

end

theorem run_refuses (sha : ByteArray → String) (i : StepInput) : Refuses i.responses i.Placed (run sha i) := by
  have pass : ∀ {α β : Type} {m : M α} {e : Stop}, Refuses i.responses i.Placed m → m = .error e →
      Refuses i.responses i.Placed (.error e : M β) := fun hm he _ h => by cases h; exact hm _ he
  unfold run
  split
  · exact pass (refuses_fixed _ _) ‹_›
  · rename_i f hf
    have F := fixed_facts hf
    have placed : ∀ n ∈ f.static.tr.closure, ∀ g, i.Placed n g := fun n hn _ => .inl ⟨_, _, F.report, F.target, hn⟩
    split
    · exact refuses_failed _
    · split
      · exact pass (refuses_prepared _ _ _ _ fun x hx => placed _ (F.names ▸ List.mem_map_of_mem hx)) ‹_›
      · rename_i mg hprep
        obtain ⟨hm, -, hc⟩ := prepared_ok hprep
        have hin : ∀ x ∈ mg.1, x.node.name ∈ f.static.tr.closure := fun x hx => by
          have : (x.node, x.sql) ∈ f.static.sqls := hm ▸ List.mem_map_of_mem hx
          exact F.names ▸ List.mem_map_of_mem this
        have fold := refuses_foldlM (k := i.responses) (N := i.Placed) (P := fun p : Progress => ∀ d ∈ p.done, d.raw.name ∈ f.static.tr.closure)
          (f := nodeStep sha ‹_› i.responses f mg.2) mg.1 ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], [], []⟩ (fun _ h => by cases h)
          fun p hp x hx => ⟨refuses_nodeStep _ _ _ _ _ _ _ (placed _ (hin x hx)), fun p' h => by
            rcases (nodeStep_noted h).2 with e | ⟨d, e, hr, -⟩
            · rw [e]; exact hp
            · rw [e]
              intro d' hd'
              rcases List.mem_append.1 hd' with h | h
              · exact hp d' h
              · rw [List.mem_singleton.1 h, hr]; exact hin x hx⟩
        split
        · exact pass fold.1 ‹_›
        · rename_i p hp
          split
          · refine pass (refuses_finished _ _ _ (p.settled _) (fun d hd => ?_) (Dependency.checkClosure_facts _ _ _ hc).root placed
              (show ∀ r ∈ p.needed, ∀ a ∈ i.responses, a.id ≠ r.id from nodeSteps_needed hp fun _ h => absurd h List.not_mem_nil)) ‹_›
            obtain ⟨e, he, h1, -⟩ := settled_same hd
            exact h1 ▸ fold.2 p hp e he
          · exact refuses_ok _

/-- 題名: 変換が対応範囲の外として断るとき、その終了コードはちょうど 4 であり、理由が 1 つ以上あって、どの理由も、対象の依存閉包のノードか、宣言されたスキーマ・契約の文書を名指しする

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `w` — 断った理由
* `t` — 理由の文
* `ds` — 理由の一覧（ノード、見出し、詳しい文）
* `d` — その 1 つ。例: `p.mart.orders`、`SQL`、断った句 -/
theorem step_outside (sha : ByteArray → String) (i : StepInput) (w : Cli.UnsupportedError) (t : String) (h : step sha i = .stopped (.unsupported w) t) :
    Cli.exitCode (.unsupported w) = 4 ∧ ∃ ds, w = .artifact ds ∧ ds ≠ [] ∧ ∀ d ∈ ds, i.Placed d.1 d.2.1 := by
  refine ⟨rfl, ?_⟩
  unfold step at h
  split at h
  · cases h
  · rename_i e he
    have := run_refuses sha i e he
    cases e <;> cases h
    exact this.2 w rfl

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
    exact this.1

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

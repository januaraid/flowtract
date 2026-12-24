import Flowtract.Translate.StepSound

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
  match ← answerOf ds responses x.1.1.name x.2 with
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

/-- 意味: 判定が、ノード `node` の SQL の解析を求めた要求 `r` への答えを見るところに至ったこと。依存との照合
を含む、それより前の判定はすべて通り、依存の順でそれより前のノードの変換にも誤りが無い。 -/
def AnalysisReached (sha : ByteArray → String) (i : StepInput) (node : String) (r : Request) : Prop :=
  ∃ f ds mentioned g pre x post p, fixed sha i = .ok f ∧
    Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧
    prepared sha ds i.responses f = .ok (mentioned, g) ∧ mentioned = pre ++ x :: post ∧
    pre.foldlM (nodeStep sha ds i.responses f g)
      ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], []⟩ = .ok p ∧
    (((x.node.declaredDeps.filter (¬ f.external.contains ·)).filter (x.names.filterMap g.resolve).contains).all fun d => p.tables.any (·.table = d)) = true ∧
    request ds (((x.node.declaredDeps.filter (¬ f.external.contains ·)).filter (x.names.filterMap g.resolve).contains).filterMap fun d => p.tables.find? (·.table = d))
      f.contracts x.node.name x.sql = .ok r ∧ x.node.name = node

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

/-- 題名: 必要なスキーマの宣言がそろい、依存閉包に増分更新のノードがあるとき、終了コード 4 で断る

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `rep` — 読み取りの報告
* `tr` — 対象の報告
* `declared` — プロジェクトが宣言したテーブル
* `cs` — プロジェクトの契約
* `n` — 依存閉包の、増分更新のノード
* `s` — 依存閉包が読む外部テーブルの名前
* `t` — 宣言されたテーブル
* `m` — 依存閉包のノード名
* `raw` — 成果物のノード -/
theorem step_incremental_refused (sha : ByteArray → String) (i : StepInput) (rep : ReadReport)
    (tr : TargetReport) (declared : List Schema.Table) (cs : List ContractDecl) (hr : SchemasRead sha i rep tr declared cs)
    (hs : ∀ s ∈ tr.sources, ∃ t ∈ declared, t.table = s)
    (hc : ∀ m ∈ tr.closure, ∃ raw,
      rep.reading.extraction.content.nodes.find? (·.name == m) = some raw)
    (n : RawNode) (hn : n.name ∈ tr.closure)
    (hf : rep.reading.extraction.content.nodes.find? (·.name == n.name) = some n)
    (hi : n.incremental.isSome) : (step sha i).EndsWith 4 := by
  obtain ⟨hr, hb, ⟨dg, hd⟩, hcs⟩ := hr
  have ht := targetReading_of hr
  obtain ⟨⟨inv, h1, h2⟩, -⟩ := hr
  obtain ⟨sources, hso⟩ : ∃ x, sourcesOf declared (tr.sources.filter fun n =>
      decide ¬(tr.sources.filter fun n => isExternal cs n && !declared.any (·.table = n)).contains n = true) = .ok x := by
    refine mapM_all_ok _ _ fun s hs' => ?_
    obtain ⟨t, ht, he⟩ := hs s (List.mem_filter.1 hs').1
    cases hx : declared.find? (·.table == s) with
    | some t => exact ⟨t, rfl⟩
    | none => exact absurd he (by simpa using List.find?_eq_none.1 hx t ht)
  obtain ⟨nodes, hno⟩ : ∃ x, closureNodes rep.reading.extraction.content tr.closure = .ok x := by
    refine mapM_all_ok _ _ fun m hm => ?_
    obtain ⟨raw, hx⟩ := hc m hm
    exact ⟨raw, by simp only [hx]⟩
  have hmem : n ∈ nodes := by
    obtain ⟨y, hy, he⟩ := mapM_ok_reach _ _ _ hno _ hn
    simp only [hf] at he
    cases he; exact hy
  have hk : ∃ m, checkKinds tr.name nodes = stopUnsupported m "incremental update"
      "conversion of incremental updates not established" := by
    unfold checkKinds
    cases hx : nodes.find? (·.incremental.isSome) with
    | some m => exact ⟨m.name, rfl⟩
    | none => exact absurd hi (List.find?_eq_none.1 hx n hmem)
  obtain ⟨m, hk⟩ := hk
  have hst : fixed sha i = stopUnsupported m "incremental update"
      "conversion of incremental updates not established" := by
    simp only [fixed, h1, h2, ht, hb, hd, hcs, hso, hno, hk, ok_bind, stopUnsupported, error_bind]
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
      stopInput (closureDiagnosis (graphOf sha (checkedContent f) mentioned) f.static.tr.closure) := by
    simp only [prepared, h3, h4, h5, ok_bind]
    rw [show ({ f.static.content with nodes := f.static.content.nodes.map (tablesOnly f.external) } : Content) = checkedContent f from rfl, h]; rfl
  exact ⟨_, _, by simp only [step, run, h1, h2, hp]; rfl, rfl⟩

theorem answerOf_rejected {ds : Descriptors} {rs : List Response} {node : String} {r : Request}
    {a : Response} {payload : ByteArray} (hf : rs.find? (·.id == r.id) = some a)
    (ha : a.reply = .answer 1 payload) :
    answerOf ds rs node r = stopUnsupported node
      (rejectedFeature (payloadText payload))
      (payloadText payload) := by
  simp only [answerOf, hf, ha]

/-- 題名: 解析器が文を拒否した答えを見たとき、終了コード 4 で断る。拒否がテーブル名の取り出しで起きても、文の解析で起きても同じである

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
    ⟨f, ds, mentioned, g, pre, x, post, p, h1, h2, h3, rfl, h4, h5, h6, rfl⟩
  · have hx : namesAnswer ds i.responses ((n, sql), r) = stopUnsupported n.name
        (rejectedFeature (payloadText payload))
        (payloadText payload) := by
      simp only [namesAnswer, answerOf_rejected hf ha]; rfl
    have hm := mapM_first_error (namesAnswer ds i.responses) ((n, sql), r) post _ hx pre h6
    have hA : roundA ds i.responses f.static.sqls asked = stopUnsupported n.name
        (rejectedFeature (payloadText payload))
        (payloadText payload) := by
      have : roundA ds i.responses f.static.sqls asked =
          ((f.static.sqls.zip asked).mapM (namesAnswer ds i.responses) >>= fun namesAnswers => do
            let missing := namesAnswers.filterMap fun (_, _, r, a) => if a.isNone then some r else none
            if !missing.isEmpty then .error (.need missing f.static.sqls.length)
            pure (namesAnswers.filterMap fun (n, sql, r, a) =>
              a.map fun (names, payload) => ⟨n, sql, r, names, payload⟩)) := rfl
      rw [this, h5, hm]; rfl
    have hp : prepared sha ds i.responses f = stopUnsupported n.name
        (rejectedFeature (payloadText payload))
        (payloadText payload) := by
      simp only [prepared, h3, h4, hA, ok_bind, stopUnsupported, error_bind]
    exact ⟨_, _, by simp only [step, run, h1, h2, hp]; rfl, rfl⟩
  · have hB : nodeStep sha ds i.responses f g p x =
        stopUnsupported x.node.name
          (rejectedFeature (payloadText payload))
          (payloadText payload) := by
      simp only [nodeStep, h5, h6, answerOf_rejected hf ha]; rfl
    have hF : (pre ++ x :: post).foldlM
        (nodeStep sha ds i.responses f g) ⟨treeDecls f.static.sources f.contracts, f.static.sources, [], [], []⟩ =
        stopUnsupported x.node.name
          (rejectedFeature (payloadText payload))
          (payloadText payload) := by
      rw [List.foldlM_append, h4, ok_bind, List.foldlM_cons, hB]; rfl
    exact ⟨_, _, by simp only [step, run, h1, h2, h3, hF]; rfl, rfl⟩

/-! ## No refusal looks like a success -/

/-- A judgement whose ends without a result all have an exit code of at least 2. -/
def Refuses {α : Type} (m : M α) : Prop :=
  ∀ c t, m = .error (.stopped c t) → 2 ≤ Cli.exitCode c

theorem refuses_ok {α : Type} (a : α) : Refuses (.ok a : M α) := fun _ _ h => by cases h
theorem refuses_need {α : Type} (r : List Request) (n : Nat) : Refuses (.error (.need r n) : M α) :=
  fun _ _ h => by cases h
theorem refuses_refused {α : Type} (a : Adapter.Answer) : Refuses (.error (.refused a) : M α) :=
  fun _ _ h => by cases h
theorem refuses_input {α : Type} (d : String) : Refuses (stopInput d : M α) :=
  fun _ _ h => by cases h; show 2 ≤ 3; decide
theorem refuses_unsupported {α : Type} (n f d : String) : Refuses (stopUnsupported n f d : M α) :=
  fun _ _ h => by cases h; show 2 ≤ 4; decide
theorem refuses_failed {α : Type} (d : String) : Refuses (stopFailed d : M α) :=
  fun _ _ h => by cases h; show 2 ≤ 5; decide
theorem refuses_reasons {α : Type} (n : String) (r : GoogleSql.Tree.Refusals) (l : List String) : Refuses (stopReasons n r l : M α) := by
  unfold stopReasons; dsimp only
  split
  · exact refuses_failed _
  · intro _ _ h; cases h; show 2 ≤ 4; decide

theorem refuses_bind {α β : Type} {m : M α} {f : α → M β} (hm : Refuses m)
    (hf : ∀ a, Refuses (f a)) : Refuses (m >>= f) := by
  cases m with
  | ok a => exact hf a
  | error e => intro c t h; cases h; exact hm c t rfl

theorem refuses_mapM {α β : Type} {f : α → M β} (hf : ∀ a, Refuses (f a)) :
    ∀ l : List α, Refuses (l.mapM f)
  | [] => refuses_ok _
  | x :: l => by
    rw [List.mapM_cons]
    exact refuses_bind (hf x) fun _ => refuses_bind (refuses_mapM hf l) fun _ => refuses_ok _

theorem refuses_foldlM {α β : Type} {f : β → α → M β} (hf : ∀ b a, Refuses (f b a)) :
    ∀ (l : List α) (b : β), Refuses (l.foldlM f b)
  | [], _ => refuses_ok _
  | x :: l, b => by
    rw [List.foldlM_cons]
    exact refuses_bind (hf b x) fun _ => refuses_foldlM hf l _

/-- Take a judgement apart down to its ends. -/
macro "refuses" : tactic => `(tactic|
  repeat first
    | exact refuses_ok _ | exact refuses_need _ _ | exact refuses_refused _
    | exact refuses_input _ | exact refuses_unsupported _ _ _ | exact refuses_failed _
    | exact refuses_reasons _ _ _ | assumption | split)

theorem refuses_encode (ds : Descriptors) (id : String) (e : GoogleSql.Analyzer.Entry) (m : Proto.Msg) :
    Refuses (encodeRequest ds id e m) := by unfold encodeRequest; refuses

theorem refuses_answerOf (ds : Descriptors) (rs : List Response) (n : String) (r : Request) :
    Refuses (answerOf ds rs n r) := by unfold answerOf; refuses

theorem refuses_ask {α : Type} (n : String) (l : List AskRefusal) : Refuses (stopAsk n l : M α) := by unfold stopAsk; dsimp only; refuses

theorem refuses_fixed (sha : ByteArray → String) (i : StepInput) : Refuses (fixed sha i) := by
  unfold fixed
  refine refuses_bind ?_ fun inv => refuses_bind ?_ fun _ => refuses_bind ?_ fun x =>
    refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ =>
    refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_ok _
  · unfold invocation
    split
    · intro c t h; cases h; show 2 ≤ 2; decide
    · refuses
  · unfold checkHandOver; dsimp only; refuses
  · unfold targetReading; refuses
  · unfold checkBundle; refuses
  · unfold declaredSchemas; dsimp only; refuses
  · unfold contractsOf; refuses
  · exact refuses_mapM (fun _ => by refuses) _
  · exact refuses_mapM (fun _ => by refuses) _
  · unfold checkKinds; refuses
  · exact refuses_mapM (fun _ => by refuses) _

theorem refuses_prepared (sha : ByteArray → String) (ds : Descriptors) (rs : List Response)
    (f : Fixed) : Refuses (prepared sha ds rs f) := by
  unfold prepared
  refine refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => refuses_bind ?_ fun _ => ?_
  · unfold checkResponses; dsimp only
    have hu : Refuses (if !(rs.map (·.id)).Nodup then stopFailed "two answers to one request" else (pure () : M Unit)) := by
      split
      · exact refuses_failed _
      · exact refuses_ok _
    split
    · exact refuses_bind (refuses_failed _) fun _ => hu
    · exact hu
  · exact refuses_mapM (fun _ => refuses_encode _ _ _ _) _
  · unfold roundA
    refine refuses_bind (refuses_mapM (fun _ => refuses_bind (refuses_answerOf _ _ _ _) fun _ => by refuses) _) fun _ => ?_
    dsimp only
    split
    · exact refuses_bind (refuses_need _ _) fun _ => refuses_ok _
    · exact refuses_ok _
  · dsimp only
    split
    · exact refuses_bind (refuses_input _) fun _ => refuses_ok _
    · exact refuses_ok _

theorem refuses_understood (D : GoogleSql.Tree.Decls) (n sql : String) (m : Proto.Msg) : Refuses (understood D n sql m) := by
  unfold understood; refuses

theorem refuses_nodeStep (sha : ByteArray → String) (ds : Descriptors) (rs : List Response) (f : Fixed) (g : Dependency.Graph)
    (p : Progress) (x : Mentioned) : Refuses (nodeStep sha ds rs f g p x) := by
  have pass : ∀ {α β : Type} {m : M α} {e : Stop}, Refuses m → m = .error e →
      Refuses (.error e : M β) := fun hm he c t h => by cases h; exact hm c t he
  unfold nodeStep; dsimp only
  split
  · exact refuses_ok _
  · split
    · refine pass ?_ ‹_›
      unfold request
      split
      · exact refuses_encode _ _ _ _
      · exact refuses_ask _ _
    · split
      · exact pass (refuses_answerOf _ _ _ _) ‹_›
      · exact refuses_ok _
      · split
        · exact pass (refuses_understood _ _ _ _) ‹_›
        · refuses

theorem refuses_finished (sha : ByteArray → String) (i : StepInput) (f : Fixed) (p : Progress) : Refuses (finished sha i f p) := by
  unfold finished; dsimp only; refuses

/-- 題名: 読み取りが答えを届けないとき、変換がそのまま返すその結果の終了コードは 2 以上である

変数:
* `i` — 1 段の入力 -/
theorem reading_refused_exit (i : StepInput) (h : i.reading.outcome ≠ .delivered) :
    2 ≤ Cli.exitCode i.reading.outcome := by
  have hk : Adapter.readKind i.reading.outcome = true := Adapter.readAnswer_kind _
  revert h hk
  cases i.reading.outcome <;> intro h hk <;>
    first | exact absurd rfl h | exact Nat.le_of_ble_eq_true rfl | cases hk

/-- 題名: 変換が理由を示して断るとき、その終了コードは 2 以上であり、成功（0）とも、検証の不成立（1）とも取り違えられない

変数:
* `sha` — SHA-256 の計算
* `i` — 1 段の入力
* `c` — 断ったときの結果
* `t` — 理由の文 -/
theorem step_stopped_exit (sha : ByteArray → String) (i : StepInput) (c : Cli.Outcome) (t : String)
    (h : step sha i = .stopped c t) : 2 ≤ Cli.exitCode c := by
  have pass : ∀ {α β : Type} {m : M α} {e : Stop}, Refuses m → m = .error e →
      Refuses (.error e : M β) := fun hm he c t h => by cases h; exact hm c t he
  have hr : Refuses (run sha i) := by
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
            · exact pass (refuses_finished _ _ _ _) ‹_›
            · exact refuses_ok _
  unfold step at h
  split at h
  · cases h
  · rename_i e he
    cases e <;> cases h
    exact hr _ _ he

end Flowtract.Translate

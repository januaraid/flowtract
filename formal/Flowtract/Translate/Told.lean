import Flowtract.Translate.Followed

/-!
# Flowtract.Translate.Told — every entry of the project that can touch what a delivered pipeline uses is refused or named

`step_makers` says which entries are refused: those not put before the node. What is left are entries that run before the node and are not part of what is verified (a hook before all models, an entry reached
through an assertion), and entries whose doings their text does not show. `step_told` says that the delivered translation names them.

`RawStmt.changes` lists, per kind of statement that the product reads, what it does to a function or a model. It has no arm for the rest, so a new kind of statement does not build until somebody has said this.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 読める種類の文が、作るか、変えるか、消す、関数、手続き、モデルと、その名前の前に書く語。テーブル、ビューとその行だけに関わる文では、無い。`DROP` では、消すものの種類の名前から決める。

例: `DROP TABLE FUNCTION IF EXISTS d.f` なら、`function` と関数 `d.f`。 -/
def RawStmt.changes : RawStmt → List (String × Adapter.Made)
  | .function f => [("function", .routine (pathName f.1.2.1))]
  | .drop object _ path _ => match (object.toLower.splitToList (· == ' ')).getLast? with
    | some "model" => [("model", .model (pathName path))]
    | some "function" => [("function", .routine (pathName path))]
    | some "procedure" => [("procedure", .routine (pathName path))]
    | _ => []
  | .query _ | .insert .. | .update .. | .delete .. | .merge .. | .truncate _ | .create _ | .assert .. | .access .. | .alter .. | .options .. => []

/-- **A reminder at build time, not a proof about the search.** That a statement which `RawStmt.changes` lists is written with these words is a premise here, and no theorem shows it. The gain is that a new kind of
statement does not build before somebody has said what it changes.

題名: 読んだ文が関数、手続き、モデルを変え、その種類の語、`IF [NOT] EXISTS`、名前の順に書かれているなら、その語の並びは、変わるものを名指すものに数えられる

この順に書かれていることは、前提であり、示していない。

変数:
* `s` — 文。例: `DROP FUNCTION IF EXISTS d.f`
* `kw`、`o` — 名前の前に書く語と、変わるもの。例: `function` と `d.f`
* `a`、`w`、`b` — 前の語、その語、後の語
* `n`、`r` — 後の語から読める名前と、残り -/
theorem RawStmt.changes_named {s : RawStmt} {kw : String} {o : Adapter.Made} (h : (kw, o) ∈ s.changes) {a b r : List Adapter.Word} {w : Adapter.Word} {n : String} (hw : w.is kw = true)
    (ha : Adapter.onlyUsed a.reverse = false) (hb : Adapter.pathAt (Adapter.pastIf b) = some (n, r)) (hn : o.named n = true) : Adapter.NamedIn o (a ++ w :: b) := by
  refine ⟨a, w, b, rfl, ?_, ha, .inl ⟨n, r, hb, hn⟩⟩
  cases s <;> simp only [RawStmt.changes, List.not_mem_nil, List.mem_singleton, Prod.mk.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    simp [Adapter.Made.word, hw]
  · split at h <;> simp only [List.not_mem_nil, List.mem_singleton, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [Adapter.Made.word, hw]

end Flowtract.GoogleSql.Tree

namespace Flowtract.Translate

variable {sha : ByteArray → String} {i : StepInput}

/-- What the reading warns of about a node of the closure is delivered as it is, and the reading is the one of these writers and nodes. -/
theorem step_makers_named {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ss, i.reading.report = some rep ∧ ∀ c ∈ d.nodes, ∃ n ∈ rep.reading.extraction.content.nodes, n.name = c.name ∧
      ∀ w ∈ Adapter.makerWarnings rep.reading.writers ss rep.reading.extraction.content.nodes, w.node = n.name →
        (w.code = "object_made_elsewhere" ∨ w.code = "object_perhaps_made_elsewhere" ∨ w.code = "table_written_elsewhere") → w ∈ d.warnings := by
  obtain ⟨f', -, -, hf', -, -, -, -, -, hcl, -⟩ := run_facts (step_done h)
  obtain ⟨f, p, cl, hok, ⟨_, _, ws, rfl⟩, -⟩ := run_assembled (step_done h)
  have hf := fixed_facts hok
  have er := Option.some.inj (hf'.report.symm.trans hf.report)
  have et := Option.some.inj (hf'.target.symm.trans (er ▸ hf.target))
  obtain ⟨inv, rep, -, -, hrep, hrec, -⟩ := Adapter.read_delivered _ ((Adapter.read_exit_zero_iff _).2 hf.delivered)
  have hrep := Option.some.inj (hrep.symm.trans hf.report)
  rw [hrep] at hrec
  obtain ⟨r0, hr⟩ := Adapter.recognise_linked hrec
  refine ⟨_, r0.extraction.content.sources, hf.report, fun c hc => ?_⟩
  have hin : c.name ∈ f.static.tr.closure := by rw [← et, ← hcl]; exact List.mem_map_of_mem hc
  rw [← hf.names] at hin
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hin
  have hn := (hf.nodes y hy).1
  refine ⟨y.1, hn, e, fun w hw hwn hwc => ?_⟩
  -- Every warning of these codes about a node of the closure is delivered as it is.
  have keep : ∀ w ∈ f.static.report.reading.warnings, w.node = y.1.name → (w.code = "object_made_elsewhere" ∨ w.code = "object_perhaps_made_elsewhere" ∨ w.code = "table_written_elsewhere") → w ∈ (assembled sha i f p cl).warnings := by
    intro w hw hn hc
    have h1 : f.static.tr.closure.contains w.node = true := by
      rw [hn, List.contains_eq_mem, decide_eq_true_eq, ← hf.names]; exact List.mem_map_of_mem (f := fun x => x.1.name) hy
    have h2 : (w.code == "disabled_table_is_input") = false := by rcases hc with e | e | e <;> rw [e] <;> decide +kernel
    have h3 : Adapter.flagCodes.contains w.code = false := by rcases hc with e | e | e <;> rw [e] <;> decide +kernel
    have h4 : filterSettled p.done w = some w := by
      unfold filterSettled
      split
      · rfl
      · rename_i q hq
        have hp := List.find?_some hq
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
        have : w.code = "setting_premise" := hp.2.elim (fun e => by rw [e]; rfl) (·.1.2)
        rw [this] at hc
        exact absurd hc (by decide +kernel)
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨w, List.mem_filter.2 ⟨hw, by rw [h1, h2]; simp⟩, ?_⟩))
    split
    · rfl
    · rw [h4]
      simp only [Option.map_some, Adapter.Warning.placed, h3, Bool.false_eq_true, ite_false]
  have sub : ∀ w ∈ Adapter.makerWarnings r0.writers r0.extraction.content.sources (r0.linkedNodes i.readInput.declared), w ∈ f.static.report.reading.warnings := fun w hw => by
    rw [hr]; exact List.mem_append_left _ (List.mem_append_right _ hw)
  have e1 : f.static.report.reading.writers = r0.writers := by rw [hr]; rfl
  have e3 : f.static.report.reading.extraction.content.nodes = r0.linkedNodes i.readInput.declared := by rw [hr]; rfl
  rw [e1, e3] at hw
  exact List.mem_append_left _ (keep w (sub w hw) hwn hwc)

/-- **No entry of the project that can touch what the pipeline uses is passed over in silence.** This is the other half of `step_makers`: there an entry that is not before the node ends the translation.

題名: 渡された変換では、依存閉包のノードが依存先として読まない作り手は、ノードの使うことになりうるものを作りうるなら、変換の警告が両方を挙げ、することのすべては文字列に無いなら、変換の警告が作り手を挙げ、ノードの使うことになりうるもののすべてを持つ

作り手は、成果物のすべての要素とすべてのノードである。操作、`on-run-start` と `on-run-end` のフック、モデルのフック、dbt の関数の別はない。

述べていないこと: 2 つ目の警告の文に書く名前は、持つもののうち `Adapter.Made.told` を満たすものだけである。ビューと、データセットの書かれていない関数の名前と、GoogleSQL の名前空間（`NET`、`ML` など）と同じ名前のデータセットの、
2 つの部分だけの名前は、書かない。使うものは、SQL の文字列に書かれた名前（`Adapter.RawNode.usesShown`。呼び出しの書き方を問わず、定数だけから作る `EXECUTE IMMEDIATE` の文を含む）によって述べる。解析器の答えによるものは、断る側（`step_makers`、`step_made_first`）が扱う。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `c` — 渡された変換のノード
* `n` — それを読み取った、成果物のノード
* `x` — 作り手。例: `on-run-start` のフック
* `o` — 使うことになりうるもの。例: 関数 `p.ds.fn1` -/
theorem step_told {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ c ∈ d.nodes, ∃ n ∈ rep.reading.extraction.content.nodes, n.name = c.name ∧
      ∀ x ∈ Adapter.makers rep.reading.writers rep.reading.extraction.content.nodes, x.entry.name ≠ n.origin →
        ¬Adapter.Reads rep.reading.extraction.content.nodes n x.entry.name →
        (∀ o, Adapter.Uses (Adapter.makers rep.reading.writers rep.reading.extraction.content.nodes) (n.usesShown rep.reading.writers rep.reading.extraction.content.nodes) o → x.Makes o →
          ∃ t, Adapter.madeWarning n o x.entry.name t ∈ d.warnings) ∧
        (x.entry ∈ rep.reading.writers → x.entry.unclear = true → ∃ ts os es, Adapter.hiddenWarning n ts os es ∈ d.warnings ∧ x.entry.name ∈ es ∧
          ∀ o, Adapter.Uses (Adapter.makers rep.reading.writers rep.reading.extraction.content.nodes) (n.usesShown rep.reading.writers rep.reading.extraction.content.nodes) o → o ∈ os) := by
  obtain ⟨rep, ss, hrep, hk⟩ := step_makers_named h
  refine ⟨rep, hrep, fun c hc => ?_⟩
  obtain ⟨n, hn, e, keep⟩ := hk c hc
  refine ⟨n, hn, e, fun x hx ho hb => ?_⟩
  have hk := Adapter.makers_told rep.reading.writers ss hn hx ho hb
  refine ⟨fun o hu hm => ?_, fun hw hc => ?_⟩
  · obtain ⟨t, ht⟩ := hk.1 o hu hm
    exact ⟨t, keep _ ht rfl (.inl rfl)⟩
  · obtain ⟨ts, os, es, ht, he, -, ha⟩ := hk.2 hw hc
    exact ⟨ts, os, es, keep _ ht rfl (.inr (.inl rfl)), he, ha⟩

/-- **Whoever writes a table of the pipeline is named.** The tables that a node writes beside its own are left out here; of these the names of the readings say who writes them, and when (`step_written_later`).

題名: 渡された変換では、依存閉包のノードの読むか作るテーブルに書きうるか、それを行の無いものとして作りうる、プロジェクトの要素のうち、ノードが依存先として読まないものは、変換の警告がテーブルと要素を挙げる

述べていないこと: 文からは書くと分からない要素（`step_told` が挙げる）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `c` — 渡された変換のノード
* `n` — それを読み取った、成果物のノード
* `x` — 書く要素。例: `INSERT INTO p.raw.log` を送る操作
* `t` — テーブル。例: `p.raw.log` -/
theorem step_written_told {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ c ∈ d.nodes, ∃ n ∈ rep.reading.extraction.content.nodes, n.name = c.name ∧
      ∀ x ∈ Adapter.senders rep.reading.writers, x.name ≠ n.origin → ¬Adapter.Reads rep.reading.extraction.content.nodes n x.name → ∀ t ∈ n.name :: n.declaredDeps, n.beside.contains t = false → x.touches t = true →
        (∀ m ∈ rep.reading.extraction.content.nodes, m.name = t → m.origin ≠ x.name) →
        ∃ input turn live mid, Adapter.writtenWarning n t x.name input turn live mid ∈ d.warnings := by
  obtain ⟨rep, ss, hrep, hk⟩ := step_makers_named h
  refine ⟨rep, hrep, fun c hc => ?_⟩
  obtain ⟨n, hn, e, keep⟩ := hk c hc
  refine ⟨n, hn, e, fun x hx ho hb t ht hs hw hm => ?_⟩
  obtain ⟨turn, live, mid, h⟩ := Adapter.written_told hn hx ht hs hw hm ho hb
  exact ⟨_, turn, live, mid, keep _ h rfl (.inr (.inr rfl))⟩

/-- 意味: 名前 `n` が、入力 `t` の、名前と場所が `y` の読み取りを指しうること。`t` の名前そのものか、`y` の名前である。版の決まった過去の内容（`t@past:<n>`）は、入力に数えない。

例: `p.raw.log` を読む文が 2 つあれば、`p.raw.log` はそのどちらも、`p.raw.log@p.mart.a` はその 1 つだけを指す。 -/
structure Delivered.PointsTo (d : Delivered) (n t : String) (y : String × ReadPlace) : Prop where
  input : t ∈ d.inputs.map (·.table)
  moving : varies d.steady (d.inputs.map (·.table)) t = true ∨ d.steady.contains t = true
  reading : y ∈ namedReadings t (inputReaders d.around d.trees d.target t)
  name : n = t ∨ varies d.steady (d.inputs.map (·.table)) t = true ∧ y.1 = n

/-- 意味: 文を送りうるもの `x`（要素か、要素の作る手続きを呼ぶもの。`Adapter.senders`）が、`d` のどのノードのものでもないこと。`r` は、成果物の読み取り。 -/
def Delivered.Outside (d : Delivered) (r : Adapter.Reading) (x : Adapter.Writer) : Prop :=
  x ∈ Adapter.senders r.writers ∧ ∀ m ∈ r.extraction.content.nodes, m.name ∈ d.nodes.map (·.name) → m.origin ≠ x.name

/-- **A later run is no help where a view stands.** An entry that makes the name a view after the reading lets the next run read, through it, rows that this next run has already written elsewhere. A node of the closure
cannot do so: CREATE VIEW among its statements is refused.

意味: 入力 `t` に見える形で書きうるものが、どれも、場所 `p` の読み取りより後に、行を書くこと。書くことには、無いときに、行の無いものとして作ることも数える（`Adapter.Writer.touches`）。読むノードについて、4 つを言う。同じノードの前の文は書かない（書いたノードのほかに誰も書かないことが前提のテーブルでは書くが、名前はその前の内容を指す）。
`t` を変えるほかのノードは、読むノードを待つ。どのノードのものでもない要素で、`t` に書きうるものは、宣言された依存から、読むノードより後に動き、`t` をビューにも外部テーブルにもしない（`Adapter.Writer.shows`）。`t` がワイルドカードテーブルなら、それに覆われるテーブルを作る、閉包の外のノードなど（`Adapter.Reading.shards`）も、読むノードより後に動き、作るのはビューでない。対象のビューを実行の後に読む者の読み取りなら、`t` を変えるノードも要素も無い。 -/
def Delivered.WrittenLater (d : Delivered) (r : Adapter.Reading) (t : String) (p : ReadPlace) : Prop :=
  ∃ e ∈ d.trees.withReader d.target, p.node = wordOf (d.trees.withReader d.target) d.target e.1 ∧
    (varies d.steady (d.inputs.map (·.table)) t = true → p.statement.written.own = false) ∧
    (∀ c ∈ d.trees.withReader d.target, c.1 ≠ e.1 → changesTable c.1 c.2 t = true → e.1 ≠ GoogleSql.Tree.readerName ∧ e.1 ∈ d.waits c.1) ∧
    (∀ x, d.Outside r x → x.touches (GoogleSql.Tree.current t) = true → ∃ m ∈ r.extraction.content.nodes, m.name = e.1 ∧ Adapter.After r.extraction.content.nodes m x ∧ x.shows (GoogleSql.Tree.current t) = false) ∧
    ∀ x, (∀ m ∈ r.extraction.content.nodes, m.name ∈ d.nodes.map (·.name) → m.origin ≠ x.1.name) → x ∈ r.shards (d.nodes.map (·.name)) (GoogleSql.Tree.current t) →
      ∃ m ∈ r.extraction.content.nodes, m.name = e.1 ∧ Adapter.After r.extraction.content.nodes m x.1 ∧ x.2 = false

/-- Of the nodes of the closure this says nothing: a node that writes the table of another one is refused (`besideFault?`, `elsewhereFault?`).

意味: `n` が閉包のノード自身のテーブルなら、閉包の外の要素で、`n` に書きうるものは、どれも、そのノードより後に動き、`n` をビューにも外部テーブルにもしないこと。閉包のほかのノードについては、何も言わない。 -/
def Delivered.KeptLater (d : Delivered) (r : Adapter.Reading) (n : String) : Prop :=
  ∀ m ∈ r.extraction.content.nodes, m.name ∈ d.nodes.map (·.name) → m.name = n → ∀ x, d.Outside r x → x.touches n = true → Adapter.After r.extraction.content.nodes m x ∧ x.shows n = false

/-- More texts, more statements that are run. -/
theorem _root_.Flowtract.Adapter.withImmediate_mono : ∀ {d : Nat} {a b : List String}, a ⊆ b → Adapter.withImmediate d a ⊆ Adapter.withImmediate d b
  | 0, _, _, h => h
  | d + 1, a, b, h => by
    intro x hx
    have hs : (a.flatMap fun t => Adapter.immediateIn t.toList) ⊆ b.flatMap fun t => Adapter.immediateIn t.toList := fun y hy => by
      obtain ⟨t, ht, hy⟩ := List.mem_flatMap.1 hy; exact List.mem_flatMap.2 ⟨t, h ht, hy⟩
    simp only [Adapter.withImmediate] at hx ⊢
    generalize (a.flatMap fun t => Adapter.immediateIn t.toList) = u at hs hx
    generalize (b.flatMap fun t => Adapter.immediateIn t.toList) = v at hs ⊢
    refine (List.mem_append.1 hx).elim (fun hx => List.mem_append_left _ (h hx)) fun hx => List.mem_append_right _ ?_
    cases u with
    | nil => cases hx
    | cons c u =>
      cases v with
      | nil => exact absurd (hs List.mem_cons_self) List.not_mem_nil
      | cons e v => exact Adapter.withImmediate_mono hs hx

/-- What a contract says that an entry writes is added to its texts, so nothing its texts say is lost. -/
theorem withDeclaredWrites_texts (cs : List ContractDecl) (x : Adapter.Writer) : ∃ ts, withDeclaredWrites cs x = { x with texts := x.texts ++ ts } := by
  unfold withDeclaredWrites
  split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

/-- Whoever may send a statement is found again when the writes that contracts state are added. -/
theorem senders_declared {cs : List ContractDecl} {ws : List Adapter.Writer} {x : Adapter.Writer} (hx : x ∈ Adapter.senders ws) :
    ∃ y ∈ Adapter.senders (ws.map (withDeclaredWrites cs)), y.name = x.name ∧ y.last = x.last ∧ x.texts ⊆ y.texts := by
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨ts, e⟩ := withDeclaredWrites_texts cs x
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem h), by rw [e], by rw [e], by rw [e]; exact List.subset_append_left _ _⟩
  · obtain ⟨h, hne⟩ := List.mem_filter.1 h
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    obtain ⟨ts, e⟩ := withDeclaredWrites_texts cs z
    have hs : z.called.texts ⊆ (withDeclaredWrites cs z).called.texts := by
      rw [e]
      unfold Adapter.Writer.called Adapter.Writer.deferred
      dsimp only
      split
      · rename_i h1
        rw [ite_eq_left (by rw [List.any_append, h1]; rfl), List.flatMap_append, List.map_append]
        exact List.subset_append_left _ _
      · exact List.nil_subset _
    refine ⟨_, List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_map_of_mem hz), ?_⟩), by rw [e]; rfl, rfl, hs⟩
    cases h2 : z.called.texts with
    | nil => rw [h2] at hne; cases hne
    | cons a l =>
      cases h3 : (withDeclaredWrites cs z).called.texts with
      | nil => rw [h2, h3] at hs; exact absurd (hs List.mem_cons_self) List.not_mem_nil
      | cons => rfl

theorem _root_.Flowtract.Adapter.Writer.touches_mono {x y : Adapter.Writer} (h : x.texts ⊆ y.texts) {t : String} (hw : x.touches t = true) : y.touches t = true := by
  obtain ⟨a, ha, hw⟩ := List.any_eq_true.1 hw
  exact List.any_eq_true.2 ⟨a, Adapter.withImmediate_mono h ha, hw⟩

theorem _root_.Flowtract.Adapter.Writer.shows_mono {x y : Adapter.Writer} (h : x.texts ⊆ y.texts) {t : String} (hw : y.shows t = false) : x.shows t = false := by
  refine Bool.eq_false_iff.2 fun hx => ?_
  obtain ⟨a, ha, hx⟩ := List.any_eq_true.1 hx
  exact Bool.eq_false_iff.1 hw (List.any_eq_true.2 ⟨a, Adapter.withImmediate_mono h ha, hx⟩)

private theorem after_as {nodes : List Adapter.RawNode} {n : Adapter.RawNode} {x y : Adapter.Writer} (h1 : y.name = x.name) (h2 : y.last = x.last) (h : Adapter.After nodes n y) : Adapter.After nodes n x := by
  unfold Adapter.After at h ⊢
  rwa [h1, h2] at h

/-- **An assumption that is accepted is about rows from before the run.** The hypothesis on the name is what `verify`, `instruct` and `check` ask of every name an assumption declares
(`Verify.fault_none_given`; joined in `Verify.accepted_before`).

題名: 渡された変換で、名前 `n` の指しうるどの読み取りにも、この実行の文が先に書くとも書いたかもしれないとも挙げられていないなら、そのテーブルに見える形で書きうるか、それを行の無いものとして作りうるものは、どれも、その読み取りより後に、行を書く

「行を書く」とは、その名前をビューにも外部テーブルにもしないことである。後に動く要素がビューを作れば、次の実行は、それを通して、その実行の行を読みうるからである。
ノードが実行をまたいで持つ自身のテーブルについては、閉包の外の要素についてだけ述べる。閉包のほかのノードがそれを書く変換は、渡されない。

述べていないこと: 文からは書くと分からない要素（`step_told` が挙げる）。プロジェクトの外でそこに作られたビュー。閉包の外の要素か、アサーションを通る順序が、選んだ要素だけの実行で保たれること。版の決まった過去の内容。`t (before)` の形の名前は、`Adapter.past_sound` が述べる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `n` — 前提の宣言する名前。例: `p.raw.log`
* `t` — 入力のテーブル。例: `p.raw.log`
* `y` — 読み取りの名前と場所 -/
theorem step_written_later {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ n, (∀ w ∈ rowsBefore d.readings d.keptWritten n, w.untouched = true) →
      (∀ t y, d.PointsTo n t y → d.WrittenLater rep.reading t y.2) ∧ d.KeptLater rep.reading n := by
  obtain ⟨f', -, -, hf', -, -, -, -, -, hcl, -⟩ := run_facts (step_done h)
  obtain ⟨f, p, cl, hok, ⟨ns, ap, ws, hd⟩, -, -, -, -, -, -, hns⟩ := run_assembled (step_done h)
  have hf := fixed_facts hok
  have er := Option.some.inj (hf'.report.symm.trans hf.report)
  have et := Option.some.inj (hf'.target.symm.trans (er ▸ hf.target))
  have hcl : d.nodes.map (·.name) = f.static.tr.closure := by rw [← et]; exact hcl
  have hshared : d.sharedBy = Adapter.writersBeside (f.static.report.reading.writers.map (withDeclaredWrites f.contracts)) f.static.report.reading.extraction.content.nodes f.static.tr.closure
      ((f.static.sources.map fun t => GoogleSql.Tree.current t.table).eraseDups) GoogleSql.Tree.readerName (f.static.report.reading.shards f.static.tr.closure) := by rw [hd]; rfl
  have hin : ∀ t ∈ d.inputs.map (·.table), GoogleSql.Tree.current t ∈ (f.static.sources.map fun t => GoogleSql.Tree.current t.table).eraseDups := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨u, by rw [hd] at hu; exact (List.mem_filter.1 hu).1, rfl⟩)
  -- What the others write is among the entries of the node that reads.
  have out : ∀ {k t a} {b : Adapter.BesideWriters}, (k, b) ∈ d.sharedBy → b.table = t → a ∈ b.before ++ b.perhaps → a ∈ (d.around.outside k t).1 ∨ a ∈ (d.around.outside k t).2 := by
    intro k t a b hb e ha
    have hm : b ∈ (d.sharedBy.filter fun x => x.1 == k && x.2.table == t).map (·.2) := List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hb, by simp [e]⟩, rfl⟩
    exact (List.mem_append.1 ha).imp (fun h => List.mem_flatMap.2 ⟨b, hm, h⟩) fun h => List.mem_flatMap.2 ⟨b, hm, h⟩
  have gone : ∀ {a : String} {l : List String}, l = [] → a ∈ l → False := fun h m => by rw [h] at m; cases m
  have none : ∀ {w : WrittenInRun}, w.untouched = true → w.writers = [] := fun {w} h => by
    simp only [WrittenInRun.untouched, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
    exact h.2
  refine ⟨_, hf.report, fun n hu => ⟨fun t y ⟨ht, hv, hy, hn⟩ => ?_, fun m hm hmc hmn x ⟨hx, hc⟩ hw => ?_⟩⟩
  · rw [hns] at hu
    obtain ⟨h1, h2⟩ := namesOf_written ht hv hy hn hu
    obtain ⟨e, he, e1, e2, e3⟩ := nodeReads_written hy
    have h1 : (writtenByOthers d.around (d.trees.withReader d.target) e.1 t).1 = [] ∧ (writtenByOthers d.around (d.trees.withReader d.target) e.1 t).2 = [] := by
      rw [← e2, ← e3]; exact List.append_eq_nil_iff.1 h1
    -- Nothing from outside is left for this node.
    have hout : ∀ a, a ∉ (d.around.outside e.1 (GoogleSql.Tree.current t)).1 ∧ a ∉ (d.around.outside e.1 (GoogleSql.Tree.current t)).2 := by
      intro a
      unfold writtenByOthers at h1
      dsimp only at h1
      split at h1
      · exact ⟨fun h => gone h1.1 (List.mem_eraseDups.2 (List.mem_append_right _ h)), fun h => gone h1.2 (h)⟩
      · exact ⟨fun h => gone h1.1 (List.mem_eraseDups.2 (List.mem_append_right _ h)), fun h => gone h1.2 (List.mem_eraseDups.2 (List.mem_append_right _ h))⟩
    have later : ∀ {x : Adapter.Writer}, (x ∈ Adapter.senders (f.static.report.reading.writers.map (withDeclaredWrites f.contracts)) ∧ x.touches (GoogleSql.Tree.current t) = true ∨
          ∃ v, (x, v) ∈ f.static.report.reading.shards f.static.tr.closure (GoogleSql.Tree.current t)) →
        (∀ m ∈ f.static.report.reading.extraction.content.nodes, m.name ∈ d.nodes.map (·.name) → m.origin ≠ x.name) →
        ∃ m ∈ f.static.report.reading.extraction.content.nodes, m.name = e.1 ∧ Adapter.After f.static.report.reading.extraction.content.nodes m x ∧ x.shows (GoogleSql.Tree.current t) = false ∧
          (x, true) ∉ f.static.report.reading.shards f.static.tr.closure (GoogleSql.Tree.current t) := by
      intro x hx hc
      obtain ⟨k1, k2⟩ := Adapter.writersBeside_all (closure := f.static.tr.closure) (reader := GoogleSql.Tree.readerName) hx (fun m hm hmc => hc m hm (hcl ▸ hmc))
      have hread : e.1 = GoogleSql.Tree.readerName ∨ e.1 ∈ d.nodes.map (·.name) := by
        have hnm : ∀ {z}, z ∈ d.trees → z.1 ∈ d.nodes.map (·.name) := fun hz => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz; exact List.mem_map_of_mem hq
        unfold GoogleSql.Tree.Stages.withReader at he
        split at he
        · rcases List.mem_append.1 he with he | he
          · exact .inr (hnm he)
          · rw [List.mem_singleton.1 he]; exact .inl rfl
        · exact .inr (hnm he)
      rcases hread with hr | hr
      · obtain ⟨b, hb, e4, h5⟩ := k1 (hin t ht)
        rw [← hshared, ← hr] at hb
        exact ((out hb e4 (List.mem_append_left _ h5)).elim (hout _).1 (hout _).2).elim
      · obtain ⟨m, hm, hme⟩ : ∃ m ∈ f.static.report.reading.extraction.content.nodes, m.name = e.1 := by
          rw [hcl, ← hf.names] at hr
          obtain ⟨q, hq, e⟩ := List.mem_map.1 hr
          exact ⟨q.1, (hf.nodes q hq).1, e⟩
        refine ⟨m, hm, hme, (k2 m hm (by rw [hme, ← hcl]; exact hr) (.inl (hin t ht))).resolve_right ?_⟩
        rintro ⟨b, hb, e4, h5⟩
        rw [← hshared, hme] at hb
        exact (out hb e4 h5).elim (hout _).1 (hout _).2
    refine ⟨e, he, e1, h2, fun c hc hne hch => ?_, fun x ⟨hx, hc⟩ hw => ?_, fun x hc hx => ?_⟩
    · have hm : c.1 ∈ ((d.trees.withReader d.target).filter fun k => k.1 != e.1 && changesTable k.1 k.2 t).map (·.1) := List.mem_map_of_mem (List.mem_filter.2 ⟨hc, by simp [hne, hch]⟩)
      unfold writtenByOthers at h1
      dsimp only at h1
      split at h1
      · exact (gone h1.1 (List.mem_eraseDups.2 (List.mem_append_left _ hm))).elim
      · rename_i hr
        refine ⟨fun e => hr (beq_iff_eq.2 e), ?_⟩
        cases ha : (d.around.waits e.1).contains c.1 with
        | true => exact (gone h1.1 (List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_filter.2 ⟨hm, ha⟩)))).elim
        | false => cases hb : (d.around.waits c.1).contains e.1 with
          | true => exact List.contains_iff_mem.1 hb
          | false => exact (gone h1.2 (List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_filter.2 ⟨hm, by simp only [ha, hb]; rfl⟩)))).elim
    · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := senders_declared (cs := f.contracts) hx
      obtain ⟨m, h1, h2, h3, h4, -⟩ := later (.inl ⟨hy1, Adapter.Writer.touches_mono hy4 hw⟩) fun m hm hmc => hy2 ▸ hc m hm hmc
      exact ⟨m, h1, h2, after_as hy2 hy3 h3, Adapter.Writer.shows_mono hy4 h4⟩
    · obtain ⟨m, h1, h2, h3, -, h5⟩ := later (x := x.1) (.inr ⟨x.2, hcl ▸ hx⟩) hc
      refine ⟨m, h1, h2, h3, Bool.eq_false_iff.2 fun e => h5 ?_⟩
      rw [← e, ← hcl]; exact hx
  · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := senders_declared (cs := f.contracts) hx
    refine And.imp (after_as hy2 hy3) (fun h => Adapter.Writer.shows_mono hy4 h.1) <| ((Adapter.writersBeside_all (inputs := (f.static.sources.map fun t => GoogleSql.Tree.current t.table).eraseDups) (closure := f.static.tr.closure) (reader := GoogleSql.Tree.readerName) (shards := f.static.report.reading.shards f.static.tr.closure) (.inl ⟨hy1, Adapter.Writer.touches_mono hy4 hw⟩)
      (fun m hm hmc => hy2 ▸ hc m hm (hcl ▸ hmc))).2 m hm (hcl ▸ hmc) (.inr hmn.symm)).resolve_right ?_
    rintro ⟨b, hb, e4, h5⟩
    rw [← hshared, hmn] at hb
    have := none (hu _ (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_map_of_mem (f := fun x : String × Adapter.BesideWriters => (x.1, ({ earlier := x.2.before, perhaps := x.2.perhaps, unseen := x.2.unseen } : WrittenInRun)))
      (List.mem_filter.2 ⟨hb, by simp [e4]⟩), by simp⟩, rfl⟩)))
    rw [WrittenInRun.writers] at this
    exact List.not_mem_nil (this ▸ h5)

/-- **Nobody outside the closure makes a table that keeps its content before its node does.** So the case "the table is absent" of the goals is the case of a first run, as far as the project goes. What a node of the
closure does to the table is read from its statements (`step_begun`).

題名: 渡された変換で、実行をまたいで中身を持つノードのテーブルを、どのノードのものでもない要素が、無ければ作りうるなら、その要素は、宣言された依存から、そのノードより必ず後に動く

「無ければ作りうる」（`Adapter.Writer.mayMake`）は、`CREATE TABLE IF NOT EXISTS` も、行を入れて作る文も数える。毎回作り直すテーブルについては、述べない。

述べていないこと: 文からは作ると分からない要素（`step_told` が挙げる）。プロジェクトの外の誰かが作ること（予定する列を持つことは、外部で確認する前提である）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `c` — 渡された変換のノード
* `u` — その更新
* `n` — それを読み取った、成果物のノード
* `x` — 作る要素。例: `CREATE TABLE IF NOT EXISTS p.mart.final (id INT64)` を送る `on-run-end` のフック -/
theorem step_made_alone {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ c ∈ d.nodes, ∀ u, c.stage = .update u → ∃ n ∈ rep.reading.extraction.content.nodes, n.name = c.name ∧
      ∀ x, d.Outside rep.reading x → x.mayMake n.name = true → Adapter.After rep.reading.extraction.content.nodes n x := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨_, hf.report, fun c hc u hu => ?_⟩
  obtain ⟨e, he, hen⟩ := hd.named c hc
  obtain ⟨sql, hs, -⟩ := hd.read e he
  obtain ⟨cs, hx, hcs, -⟩ := hd.fits
  obtain ⟨k, hk, hkc⟩ := List.mem_map.1 (hcs ▸ List.mem_map_of_mem (f := fun n : CoreNode => (n.name, n.stage)) hc)
  obtain ⟨k1, k2⟩ := Prod.mk.inj hkc
  unfold crossFault? at hx
  simp only [Option.or_eq_none_iff] at hx
  obtain ⟨-, -, -, -, -, -, -, ⟨-, -, -, hx, -⟩, -⟩ := hx
  refine ⟨e.raw, (hf.nodes _ hs).1, hen, fun x ⟨hxm, ho⟩ hw => aheadFault?_none hx he hk (k1.trans hen.symm) (k2.trans hu) hxm (fun e' he' => ?_) hw⟩
  obtain ⟨n, hn, h1, -⟩ := hd.made e' he'
  obtain ⟨_, hs', -⟩ := hd.read e' he'
  exact ho e'.raw (hf.nodes _ hs').1 (h1 ▸ List.mem_map_of_mem hn)

/-- **No input of the project is assumed to be there in a first run.** That a table made outside the project is there stays a premise (`Adapter.noInterferenceAsks` and the declared inputs).

題名: 渡された変換で、ノードの読む入力を、プロジェクトの要素が、無ければ作りうるなら、作りうるもののどれかは、読むノード自身の要素か、必ず先に終わるものである

「作りうる」（`Adapter.Writer.mayMake`）は、`CREATE TABLE IF NOT EXISTS` も、行を入れて作る文も、名前を変えて作る文も数える。

述べていないこと: 先に終わるものが、どの実行でも必ず作ること（文が IF の中にあることもある）と、ノード自身が、読むより前に作ること。どちらも、入力が在るという前提として残る。文からは作ると分からない要素。
ワイルドカードテーブル。プロジェクトの外で作るテーブルが、最初の実行の前から在ること。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換
* `rep` — 成果物の読み取りの報告
* `c` — 渡された変換のノード
* `n` — それを読み取った、成果物のノード
* `t` — 入力のテーブル。例: `p.raw.log`
* `x` — 作りうる要素。例: `CREATE TABLE IF NOT EXISTS p.raw.log (id INT64)` を送る操作
* `y` — 作りうる要素のうち、読むより先に作れるもの -/
theorem step_input_made {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep, i.reading.report = some rep ∧ ∀ c ∈ d.nodes, ∃ n ∈ rep.reading.extraction.content.nodes, n.name = c.name ∧
      ∀ t ∈ n.declaredDeps, (∀ m ∈ rep.reading.extraction.content.nodes, m.name ≠ t) → Adapter.anyShard t.toList = false →
        ∀ x ∈ Adapter.senders rep.reading.writers, x.mayMake t = true →
          ∃ y ∈ Adapter.senders rep.reading.writers, y.mayMake t = true ∧ (y.name = n.origin ∨ Adapter.Leads rep.reading.extraction.content.nodes n y) := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  refine ⟨_, hf.report, fun c hc => ?_⟩
  obtain ⟨e, he, hen⟩ := hd.named c hc
  obtain ⟨sql, hs, -⟩ := hd.read e he
  obtain ⟨cs, hx, -, -⟩ := hd.fits
  unfold crossFault? at hx
  simp only [Option.or_eq_none_iff] at hx
  obtain ⟨-, -, -, -, -, -, -, ⟨-, -, -, -, hx⟩, -⟩ := hx
  exact ⟨e.raw, (hf.nodes _ hs).1, hen, fun t ht hn hw x hxm hm => absentFault?_none hx he ht hn hw hxm hm⟩

end Flowtract.Translate

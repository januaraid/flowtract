import Flowtract.Whole.SentDbtOptions
import Flowtract.Whole.SentDbtClosed

/-!
# Flowtract.Whole.SentDbtCreation — the runs that make the table of a model

The first creation and the full refresh of a model of the kind `incremental`, and every run of one that is always made anew: the jobs `RawNode.jobs` writes against those of the definition of dbt, hooks included. The statement that creates the table differs in the clause `OPTIONS`: in how it is written, and, under an enforced
contract, in the two settings by which Flowtract has the columns compared. Everything else is the same up to white space and empty statements (`SameJobs`).
-/

namespace Flowtract.Whole.Dbt

open GoogleSql.Lex (lex)
open Adapter (DbtUpdate Json RawNode Piece scriptText blankText endsStatement sentText)

/-! ## A script of dbt and one of Flowtract -/

/-- 意味: 部分を、スクリプトに置いた形。 -/
def Part.sent : Part → String
  | .raw s => s ++ "\n"
  | .statement s => s ++ ";\n"

/-- 意味: 書かれたまま置かれるものは、引用符と `/*` が閉じていて `;` で終わること。文は、引用符と注釈が閉じていること。 -/
def Part.Closed : Part → Prop
  | .raw s => endsStatement s = true
  | .statement s => Whole s

theorem script_sent (ps : List Part) : script ps = String.join (ps.map Part.sent) := by
  unfold script; congr 1

theorem part_finished {p : Part} (h : p.Closed) : Finished p.sent ∧ SameScript p.sent p.text := by
  cases p with
  | raw s => exact ⟨finished_line (unopened_ends h) h, by unfold SameScript Part.sent Part.text; rw [(core_line (unopened_ends h)).2.1]⟩
  | statement s => simpa [Part.sent, Part.text] using ended (g := "") h (by simp)

/-- 題名: Flowtract がつないだジョブのスクリプトは、dbt のつないだものと、文字列が 1 つずつ同じなら、同じである

変数:
* `as` — Flowtract の書いた文字列
* `ps` — dbt のジョブの部分 -/
theorem job_script {as : List String} {ps : List Part} (ha : ∀ a ∈ as, Unopened a ∧ blankText a = false) (hp : ∀ p ∈ ps, p.Closed)
    (h : as.map (statements true <| core ·) = ps.map (statements true <| core ·.text)) : SameScript (scriptText as) (script ps) := by
  rw [script_sent]
  refine script_joined ha ?_ ?_
  · intro b hb
    obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hb
    exact (part_finished (hp p hm)).1
  · rw [h, List.map_map]
    exact List.map_congr_left fun p hm => ((part_finished (hp p hm)).2).symm

/-- 題名: フックのジョブは、同じスクリプトである。`;` で終わらなくてもよい

変数:
* `x` — フックの SQL -/
theorem hook_script {x : String} (hw : Unopened x) (hb : blankText x = false) : SameScript (scriptText [x]) (script [.raw x]) := by
  have e : scriptText [x] = sentText x := by simp [scriptText, hb, String.join]
  have e2 : script [.raw x] = x ++ "\n" := by simp [script, String.join]
  rw [e, e2]
  refine (sent_same hw).2.trans ?_
  unfold SameScript; rw [(core_line hw).2.1]

/-! ## The pieces of the job -/

theorem split_main : ∀ (ps : List Piece), (∀ p ∈ ps, p ≠ .main) → Adapter.splitMain (ps ++ [.main]) = some (Adapter.textsOfPieces ps, [])
  | [], _ => rfl
  | .main :: _, h => absurd rfl (h _ (by simp))
  | .sql r x :: ps, h => by
    rw [List.cons_append, Adapter.splitMain, split_main ps fun p hp => h p (by simp [hp])]; rfl

theorem fill_before {ps : List Piece} (h : ∀ p ∈ ps, p ≠ .main) (w : String) : Piece.fill [[w]] (ps ++ [.main]) = [Adapter.textsOfPieces ps ++ [w]] := by
  unfold Piece.fill; rw [split_main ps h]; simp [Piece.fill.attach, Adapter.textsOfPieces]

theorem fill_hooks (js : List (List String)) (r : Adapter.Role) (l : List String) : (l.map ([Piece.sql r ·])).flatMap (Piece.fill js) = l.map ([·]) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.flatMap_cons, fill_hook, ih]; rfl

theorem maxPartition_read {e : Json} {s : Settings} (hp : Adapter.Dbt.partitionOf e = s.partition.map Partition.spec) (ht : Adapter.Dbt.relationOf e = s.this) (q : String) :
    (Adapter.maxPartition (Adapter.Dbt.partitionOf e) (Adapter.Dbt.relationOf e) q).toList = (maxPartition s q).map Part.text := by
  unfold Adapter.maxPartition maxPartition
  rw [hp, ht]
  split
  · rfl
  · cases s.partition <;> rfl

/-- 意味: テーブルを作るジョブの始めの、`_dbt_max_partition` の宣言。種類が `incremental` のモデルだけにある（MAT/incremental.sql）。 -/
def declared (s : Settings) (q : String) : List Part := if s.kind == .incremental then maxPartition s q else []

/-- 意味: テーブルを作るジョブで、作る文の前に置かれる文字列。 -/
def madeBefore (s : Settings) (header : Option String) (q : String) : List String := (declared s q).map (·.text ++ ";") ++ header.toList

theorem batch_pieces {e : Json} {s : Settings} (hi : ((Adapter.Dbt.configOf e).getStr? "materialized" == some "incremental") = (s.kind == .incremental))
    (hp : Adapter.Dbt.partitionOf e = s.partition.map Partition.spec) (ht : Adapter.Dbt.relationOf e = s.this) (header : Option String) (q w : String) :
    Piece.fill [[w]] (Adapter.Dbt.creationJob e header (some q)) = [(Adapter.Dbt.batchDeclarations e).map (· ++ ";") ++ (madeBefore s header q ++ [w])] := by
  unfold Adapter.Dbt.creationJob
  have hd : (if (s.kind == .incremental) = true then (Adapter.maxPartition (Adapter.Dbt.partitionOf e) (Adapter.Dbt.relationOf e) q).toList.map fun s => Piece.sql .declaration (s ++ ";") else []) =
      ((declared s q).map (·.text ++ ";")).map (Piece.sql .declaration) := by
    unfold declared
    cases s.kind == .incremental
    · rfl
    · simp [maxPartition_read hp ht, Function.comp_def]
  simp only [hi, Option.getD_some]
  rw [hd, fill_before]
  · unfold madeBefore Adapter.textsOfPieces
    simp [List.filterMap_append, List.filterMap_map, Function.comp_def]
  · intro p h
    simp only [List.mem_append, List.mem_map] at h
    rcases h with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp

theorem creation_pieces {e : Json} {s : Settings} (hm : Adapter.Dbt.microbatch e = false) (hi : ((Adapter.Dbt.configOf e).getStr? "materialized" == some "incremental") = (s.kind == .incremental))
    (hp : Adapter.Dbt.partitionOf e = s.partition.map Partition.spec) (ht : Adapter.Dbt.relationOf e = s.this) (header : Option String) (q w : String) :
    Piece.fill [[w]] (Adapter.Dbt.creationJob e header (some q)) = [madeBefore s header q ++ [w]] := by
  rw [batch_pieces hi hp ht header q w, Adapter.Dbt.batchDeclarations, hm]; rfl

/-! ## The statement -/

/-- 意味: Flowtract の書く、テーブルを作る文の `OPTIONS` の組。設定のものと、強制される契約の列を比べるためのもの。後のものは、dbt は送らない。 -/
def writtenOptions (e : Json) (q : String) : List (String × String) := Adapter.Dbt.optionsOf e ++ Adapter.contractOptions (Adapter.Dbt.plainContract e) q

/-- 意味: つなぐ文字列が、閉じていること。フックと `sql_header` については、断る理由の無いことから分かるので、ここには無い。`w` は Flowtract の、`c` は dbt の、テーブルを作る文。 -/
structure ClosedJob (s : Settings) (w c q : String) : Prop where
  declared : ∀ p ∈ declared s q, Whole p.text
  written : Unopened w ∧ blankText w = false
  made : Whole c

/-- 意味: ノード `n` の、テーブルを作る文を決める項目が、記録 `e` から読んだものであること。 -/
structure FieldsOf (n : RawNode) (e : Json) : Prop where
  contract : n.contract = Adapter.Dbt.contractOf e
  keys : n.keys = Adapter.Dbt.keysOf e
  compared : n.compared = Adapter.Dbt.plainContract e
  clauses : n.clauses = Adapter.Dbt.clausesOf e
  options : n.options = Adapter.Dbt.optionsOf e
  wrapped : n.wrapped = true
  relation : n.relation = Adapter.Dbt.relationOf e

/-- **The statement that makes a table**, for a node of any kind that is no view and whose fields are read from its entry.

題名: 受け付けた記録から読んだノードの、テーブルを作る文で、Flowtract の書くものは、`OPTIONS` の句のほかは、空白を除いて、dbt の送るものと同じである

述べていないこと: 契約の外部キー（`Settings.withoutReferences`）。`OPTIONS` の違い。

変数:
* `ctx`、`e` — 読み取りの文脈と、マニフェストの記録
* `n` — その記録から読んだノード
* `s` — dbt の規則で読んだ設定
* `q` — テーブルを作るクエリ -/
theorem table_text {ctx : Adapter.Dbt.Context} {n : RawNode} {e : Json} {render : String → String} {s : Settings} (h : Settings.ofEntry e render = .ok s)
    (hn : FieldsOf n e) (hkind : Adapter.Dbt.kindOf e ≠ .view) (ha : Adapter.Dbt.settingProblems ctx e = []) {q : String} (hq : Unopened q) :
    SameText (n.wholeText (Adapter.contractQuery (Adapter.Dbt.contractOf e) q)) (creation s.withoutReferences (Adapter.optionsText (writtenOptions e q)) s.this q) ∧
      ClosedJob s.withoutReferences (n.wholeText (Adapter.contractQuery (Adapter.Dbt.contractOf e) q)) (creation s.withoutReferences (Adapter.optionsText (writtenOptions e q)) s.this q) q := by
  have hv : (Adapter.Dbt.kindOf e == Dependency.NodeKind.view) = false := beq_eq_false_iff_ne.2 hkind
  have hw := joined_closed ha
  have P := Settings.parts h
  unfold Adapter.Dbt.settingProblems at ha
  simp only [List.append_eq_nil_iff] at ha
  have hpp : Adapter.Dbt.partitionProblems e = [] := by simp_all
  have hcp : Adapter.Dbt.clauseProblems e = [] := by simp_all
  have hcon : SameContract s.withoutReferences.contract _ _ := contract_both P.contract hkind (by simp_all)
  obtain ⟨ht, hne⟩ := this_read P.this
  have hpart : Adapter.Dbt.partitionOf e = s.withoutReferences.partition.map Partition.spec := (partition_read P.partition hkind).1
  have hcluster : Adapter.Dbt.clusterOf e = s.withoutReferences.cluster := cluster_read P.cluster
  have husual : ∀ p, s.withoutReferences.partition = some p → p.Usual := fun p hx => usual_read (e := e) (by rw [hpart, hx]; rfl) hpp
  change SameText _ (creation _ _ s.withoutReferences.this q) ∧ ClosedJob _ _ (creation _ _ s.withoutReferences.this q) q
  change Adapter.Dbt.relationOf e = s.withoutReferences.this at ht
  replace hne : (s.withoutReferences.this == "") = false := beq_eq_false_iff_ne.2 hne
  generalize s.withoutReferences = s at *
  have hQ : Adapter.contractQuery (Adapter.Dbt.contractOf e) q = wrapped s.contract q := by
    cases hx : s.contract with
    | none => rw [hx] at hcon; rw [show Adapter.Dbt.contractOf e = [] from hcon]; rfl
    | some c =>
      rw [hx] at hcon
      obtain ⟨a, b, _⟩ := hcon
      have hf : (Adapter.Dbt.contractOf e).isEmpty = false := by cases hd : Adapter.Dbt.contractOf e <;> simp_all
      simp only [Adapter.contractQuery, hf, wrapped, b, Adapter.contractBefore, Adapter.contractAfter]; rfl
  have hcols : Adapter.contractColumns (Adapter.Dbt.contractOf e) (Adapter.Dbt.keysOf e) = ((s.contract.map fun c => " (" ++ ", ".intercalate c.declared ++ ")").getD "") := by
    cases hx : s.contract with
    | none => rw [hx] at hcon; rw [show Adapter.Dbt.contractOf e = [] from hcon]; rfl
    | some c =>
      rw [hx] at hcon
      obtain ⟨a, _, c'⟩ := hcon
      have hf : (Adapter.Dbt.contractOf e).isEmpty = false := by cases hd : Adapter.Dbt.contractOf e <;> simp_all
      simp only [Adapter.contractColumns, hf, Option.map_some, Option.getD_some, c']; rfl
  have hcl : Adapter.Dbt.clausesOf e = Adapter.storedAs (s.partition.map (·.clause)) s.cluster := by
    unfold Adapter.Dbt.clausesOf
    unfold Adapter.Dbt.clauseProblems Adapter.clusterProblems at hcp
    simp only [hv, Bool.false_eq_true, ite_false, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hcp
    simp only [hv, Bool.false_eq_true, ite_false, hpp, List.isEmpty_nil, ite_true]
    refine congr (congrArg _ ?_) ?_
    · rw [hpart]
      cases hx : s.partition with
      | none => rfl
      | some p => simp [Partition.spec_clause (husual p hx)]
    · rw [List.filter_eq_self.2 fun x hx => by have := hcp.1.1.1.1.1 x hx; simpa [Option.isSome_iff_ne_none] using this]
      exact hcluster
  rw [hQ]
  obtain ⟨n1, n2, n3, n4, n5, n6, n0⟩ := hn
  replace n0 : n.relation = s.this := n0.trans ht
  have hnode : n.wholeText (wrapped s.contract q) = ({ n with options := writtenOptions e q } : RawNode).textWith [] (wrapped s.contract q) := by
    unfold RawNode.wholeText RawNode.comparison RawNode.textWith writtenOptions
    rw [n1, n3, n5, ← hQ, Adapter.contractInner_query]
    simp only [List.append_nil]
  have c1 : Whole ("create or replace table " ++ s.this ++ Adapter.contractColumns (Adapter.Dbt.contractOf e) (Adapter.Dbt.keysOf e)) := by
    rw [← ht]; exact hw _ (by simp [Adapter.Dbt.joinedTexts, hv])
  have c2 : ∀ p ∈ s.partition, Whole p.clause := fun p hp => by
    have hp : s.partition = some p := hp
    rw [← Partition.spec_clause (husual p hp)]
    exact hw _ (by simp [Adapter.Dbt.joinedTexts, hpart, hp, hv])
  have c3 : Whole ("cluster by " ++ ", ".intercalate s.cluster) := by rw [← hcluster]; exact hw _ (by simp [Adapter.Dbt.joinedTexts, hv])
  have c4 : Whole (optionsBody (writtenOptions e q)) := options_closed (hw _ (by simp [Adapter.Dbt.joinedTexts, hv])) hq
  have c5 : ∀ x, s.contract = some x → Whole ("select " ++ ", ".intercalate x.selected) := fun x hx => by
    rw [hx] at hcon
    rw [hcon.2.1]; exact hw _ (by simp [Adapter.Dbt.joinedTexts, hv])
  have made : Whole (creation s (Adapter.optionsText (writtenOptions e q)) s.this q) := creation_closed (by rw [← hcols]; exact c1) c2 c3 c4 c5 hq
  have same : SameText (n.wholeText (wrapped s.contract q)) (creation s (Adapter.optionsText (writtenOptions e q)) s.this q) := by
    rw [hnode]
    refine creation_written (n := { n with options := writtenOptions e q }) n0 hne n6 ?_ (n4.trans hcl) ?_ c2 c3 c4 _
    · show Adapter.contractColumns n.contract n.keys = _
      rw [n1, n2, hcols]
    · show Whole ("create or replace table " ++ s.this ++ Adapter.contractColumns n.contract n.keys)
      rw [n1, n2]; exact c1
  refine ⟨same, fun p hp => ?_, ⟨same_open same made, ?_⟩, made⟩
  · unfold declared at hp
    split at hp
    case isFalse => cases hp
    case isTrue =>
      have hm : p.text ∈ (Adapter.maxPartition (Adapter.Dbt.partitionOf e) (Adapter.Dbt.relationOf e) q).toList := by
        rw [maxPartition_read hpart ht]; exact List.mem_map_of_mem hp
      obtain ⟨y, hy, hx⟩ := maxPartition_mem hm
      rw [hx]
      exact hw _ (by simp only [Adapter.Dbt.joinedTexts, hv, Bool.false_eq_true, ite_false, List.mem_append, List.mem_cons, List.mem_flatMap]; exact .inr (.inr ⟨y, hy, by simp⟩))
  · rw [hnode]
    unfold RawNode.textWith
    rw [show ({ n with options := writtenOptions e q } : RawNode).relation = s.this from n0, hne]
    simp only [Bool.false_eq_true, ite_false, String.append_assoc]
    unfold Adapter.blankText
    rw [String.toList_append]; rfl

/-- 題名: テーブルを持つモデルから読んだノードは、契約、キー、句、設定、包み方を、モデルの記録から取る

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録 -/
theorem node_fields (ctx : Adapter.Dbt.Context) {inc fr : Option Json} {e : Json} (hk : Adapter.Dbt.nodeKind inc fr e = Adapter.Dbt.kindOf e) (hs : Stores e) :
    FieldsOf (Adapter.Dbt.modelNode ctx inc fr e) e := by
  unfold Adapter.Dbt.modelNode
  rw [hk]
  rcases hs with hs | hs <;> rw [hs] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The statement that makes the table of an accepted model.**

題名: 受け付けたモデルのテーブルを作る文で、Flowtract の書くものは、`OPTIONS` の句のほかは、空白を除いて、dbt の送るものと同じである

述べていないこと: 契約の外部キー（`Settings.withoutReferences`）。`OPTIONS` の違い。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `q` — コンパイルされたクエリ -/
theorem made_text {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : Settings.ofEntry e render = .ok s)
    (hk : Adapter.Dbt.nodeKind inc fr e = Adapter.Dbt.kindOf e) (hkind : Stores e) (ha : Adapter.Dbt.settingProblems ctx e = [])
    {q : String} (hq : Unopened q) :
    SameText ((Adapter.Dbt.modelNode ctx inc fr e).wholeText (Adapter.contractQuery (Adapter.Dbt.contractOf e) q)) (creation s.withoutReferences (Adapter.optionsText (writtenOptions e q)) s.this q) ∧
      ClosedJob s.withoutReferences ((Adapter.Dbt.modelNode ctx inc fr e).wholeText (Adapter.contractQuery (Adapter.Dbt.contractOf e) q))
        (creation s.withoutReferences (Adapter.optionsText (writtenOptions e q)) s.this q) q :=
  table_text h (node_fields ctx hk hkind) hkind.not_view ha hq

/-! ## The whole run -/

/-- 意味: 倉庫に何かをするかもしれないこと。尋ねるだけの問い合わせ（`ask`）のほかは、すべてそうである。 -/
def Step.acts : Step → Bool
  | .ask _ => false
  | _ => true

/-- 意味: 並びの中の、倉庫に何かをするかもしれないもの。ジョブだけでなく、API での削除や、記述を書くことも残る。 -/
def Plan.acts (p : Plan) : List Step := p.steps.filter Step.acts

/-- 意味: 並びの中のジョブの、スクリプトとしての文字列。 -/
def scriptsOf (l : List Step) : List String := l.filterMap fun
  | .job ps => some (script ps)
  | _ => none

theorem Plan.acts_append (a b : Plan) : (a ++ b).acts = a.acts ++ if a.stops.isSome then [] else b.acts := by
  unfold Plan.acts
  rw [Plan.steps_append, List.filter_append]
  split <;> rfl

/-- 意味: フックのジョブ。 -/
def hookJobs (hs : List Hook) : List Step := (hookTexts hs).map (.job [.raw ·])

/-- **What dbt does to make a table**, from the pre-hooks to the post-hooks. Between the deletion and the creation nothing stands under the name of the model.

意味: テーブルを作る実行で、dbt のすること。前のフック、`gone` のときに、その名前にあるものを API で消すこと、作る文のジョブ、後のフックの順。`options` は `OPTIONS` の句、`header` はその実行のコンパイル結果の `sql_header`。 -/
def making (s : Settings) (gone : Bool) (header : Option String) (options q : String) : List Step :=
  hookJobs s.pre ++ (if gone then [.drop s.this] else []) ++ [.job (declared s q ++ header.toList.map .raw ++ [.statement (creation s options s.this q)])] ++ hookJobs s.post

/-- 意味: 増分更新のモデルのテーブルを作る前に、dbt が、その名前にあるものを消すこと。ビューと、分割かクラスタ化が設定と違うもの（MAT/incremental.sql:109-126）。 -/
def World.goneIncremental (w : World) : Bool := w.stands == .view || (w.stands != .absent && !w.replaceable)

/-- 意味: 種類が `table` のモデルのテーブルを作る前に、dbt が、その名前にあるものを消すこと。テーブルでないものと、分割かクラスタ化が設定と違うテーブル（MAT/table.sql:12-42）。 -/
def World.goneTable (w : World) : Bool := (w.stands != .absent && w.stands != .table) || (w.stands == .table && !w.replaceable)

/-- 意味: テーブルを作る実行で、dbt の送るスクリプト。前のフック、作る文のジョブ、後のフックの順。`options` は `OPTIONS` の句、`header` はその実行のコンパイル結果の `sql_header`。 -/
def madeScripts (s : Settings) (header : Option String) (options q : String) : List String :=
  (hookTexts s.pre).map (script [.raw ·]) ++ [script (declared s q ++ header.toList.map .raw ++ [.statement (creation s options s.this q)])] ++ (hookTexts s.post).map (script [.raw ·])

/-- 題名: テーブルを作る実行で dbt の送るスクリプトは、API での削除があっても無くても、同じである -/
theorem making_scripts (s : Settings) (gone : Bool) (header : Option String) (options q : String) : scriptsOf (making s gone header options q) = madeScripts s header options q := by
  have hj : ∀ hs, scriptsOf (hookJobs hs) = (hookTexts hs).map (script [.raw ·]) := by intro hs; unfold scriptsOf hookJobs; simp [List.filterMap_map, Function.comp_def]
  have ha : ∀ a b, scriptsOf (a ++ b) = scriptsOf a ++ scriptsOf b := fun _ _ => List.filterMap_append ..
  unfold making madeScripts
  rw [ha, ha, ha, hj, hj]
  cases gone <;> simp [scriptsOf]

/-- 意味: `sql_header` が、空白だけか、`;` で終わること。ほかのものは断られる（`headerProblems`）。 -/
def EndedHeader (header : Option String) : Prop := ∀ t, header = some t → blankText t = true ∨ endsStatement t = true

/-- 意味: `sql_header` のうち、Flowtract の書くもの。空白だけのものは書かない。 -/
def written? (header : Option String) : Option String := header.filter (!blankText ·)

theorem blank_core {g b : String} (hg : ∀ c ∈ g.toList, GoogleSql.Lex.isBlank c = true) : core (g ++ b) = core b := by
  have e : lex (g ++ b).toList = g.toList.map (fun c => ⟨.blank, [c]⟩) ++ lex b.toList := by rw [String.toList_append]; exact lex_blank hg
  unfold core
  have hv : ∀ p ∈ g.toList.map (fun c => (⟨.blank, [c]⟩ : GoogleSql.Lex.Piece)), p.isGap = true := fun p hp => by obtain ⟨c, _, rfl⟩ := List.mem_map.1 hp; rfl
  rw [e, apart_append, (Flowtract.Whole.apart_gaps _ _ hv :)]
  have ha : ∀ (l : List GoogleSql.Lex.Piece) (gap : Bool), (∀ p ∈ l, p.isGap = true) → (after none gap l).1 = none := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons p l ih => intro gap h; simp only [after, h p (by simp), ite_true]; exact ih true fun q hq => h q (by simp [hq])
  rw [List.nil_append, ha _ _ hv]
  exact apart_start _ _ _

/-- 題名: 空白だけの文字列を前に置いても、比べる部分は同じで、文字列は終わったままである -/
theorem blank_before {g b : String} (hg : ∀ c ∈ g.toList, GoogleSql.Lex.isBlank c = true) (hb : Finished b) (hne : lex b.toList ≠ []) : Finished (g ++ b) ∧ core (g ++ b) = core b := by
  have e : lex (g ++ b).toList = g.toList.map (fun c => ⟨.blank, [c]⟩) ++ lex b.toList := by rw [String.toList_append]; exact lex_blank hg
  have hlast : (lex (g ++ b).toList).getLast? = (lex b.toList).getLast? := by
    rw [e, List.getLast?_append]
    cases h : (lex b.toList).getLast? with
    | none => simp at h; exact absurd h hne
    | some p => rfl
  have hc := blank_core (b := b) hg
  refine ⟨⟨?_, fun p hp => hb.gap p (by rw [← hlast]; exact hp), by rw [hc]; exact hb.ends⟩, hc⟩
  have hw := hb.whole
  unfold Whole GoogleSql.Lex.isSealed at hw ⊢
  rw [hlast]
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw ⊢
  refine ⟨?_, hw.2⟩
  rw [e]
  have h1 := hw.1
  unfold GoogleSql.Lex.isOpen at h1 ⊢
  rw [List.any_append, h1, Bool.or_false, List.any_eq_false]
  intro p hp; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hp; simp

theorem script_not_blank {as : List String} {a : String} (h : a ∈ as) (hb : blankText a = false) : blankText (scriptText as) = false := by
  unfold blankText at *
  rw [← Bool.not_eq_true, List.all_eq_true] at hb ⊢
  intro hall
  refine hb fun c hc => hall c ?_
  unfold scriptText
  rw [String.toList_join, List.mem_flatMap]
  refine ⟨sentText a, List.mem_map_of_mem (List.mem_filter.2 ⟨h, ?_⟩), ?_⟩
  · unfold blankText; rw [Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true]; exact hb
  · unfold sentText; rw [String.toList_append]; exact List.mem_append_left _ hc

theorem same_jobs_append {a b c d : List String} (h : SameJobs a b) (h' : SameJobs c d) : SameJobs (a ++ c) (b ++ d) := by
  unfold SameJobs at *; rw [List.map_append, List.map_append, h, h']

theorem hooks_scripts {l : List String} (hw : ∀ x ∈ l, Unopened x) (hb : ∀ x ∈ l, blankText x = false) : SameJobs (scripts (l.map ([·]))) (l.map (script [.raw ·])) := by
  have : scripts (l.map ([·])) = l.map (scriptText [·]) := by
    unfold scripts
    rw [List.map_map, List.filter_eq_self.2]
    · rfl
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      simp [script_not_blank (as := [a]) (by simp) (hb a ha)]
  rw [this]
  unfold SameJobs
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun x hx => hook_script (hw x hx) (hb x hx)

theorem semicolon_same {a : String} (ha : Whole a) : Unopened (a ++ ";") ∧ blankText (a ++ ";") = false ∧ SameScript (a ++ ";") a := by
  have hl : lex (a ++ ";").toList = lex a.toList ++ [⟨.sign, [';']⟩] := by
    rw [String.toList_append, GoogleSql.Lex.lex_append _ (Nat.le_refl _) ha]
    · rfl
    · intro p d _ hd
      have : d = ';' := by simpa using hd.symm
      subst this
      unfold GoogleSql.Lex.Piece.endsBefore
      split <;> simp [GoogleSql.Lex.isNameChar] <;> decide
  have hu : Unopened (a ++ ";") := by
    have := ha.unopened
    unfold Unopened at *; rw [hl]; unfold GoogleSql.Lex.isOpen at *; simp [List.any_append, this]
  refine ⟨hu, by unfold blankText; rw [String.toList_append, List.all_append]; simp [show ";".toList = [';'] from rfl, show Char.isWhitespace ';' = false from by decide], ?_⟩
  have h1 := (ended (g := "") ha (by simp)).2
  have h2 := (core_line hu).2.1
  have e : a ++ ("" ++ ";\n") = a ++ ";" ++ "\n" := by rw [String.append_assoc]; rfl
  unfold SameScript at *
  rw [← h2, ← e, h1]

theorem blank_lex {c : Char} (h : c.isWhitespace = true) : GoogleSql.Lex.isBlank c = true := by
  unfold Char.isWhitespace at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> decide

/-- 題名: 空白だけの `sql_header` を前に置いて送っても、スクリプトは、置かないものと同じである -/
theorem blank_header {ps : List Part} {t c : String} (hp : ∀ p ∈ ps, p.Closed) (hc : Whole c) (ht : blankText t = true) :
    SameScript (script (ps ++ [.raw t] ++ [.statement c])) (script (ps ++ [.statement c])) := by
  have hf : Finished (Part.statement c).sent := (part_finished (p := .statement c) hc).1
  have hb : ∀ x ∈ (t ++ "\n").toList, GoogleSql.Lex.isBlank x = true := fun x hx => by
    rw [String.toList_append] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact blank_lex (List.all_eq_true.1 ht x hx)
    · have : x = '\n' := by simpa using hx
      subst this; decide
  have hne : lex (Part.statement c).sent.toList ≠ [] := fun h => by
    have := GoogleSql.Lex.lex_eq_nil h
    simp [Part.sent, String.toList_append] at this
  obtain ⟨g1, g2⟩ := blank_before hb hf hne
  have e : script (ps ++ [.raw t] ++ [.statement c]) = String.join (ps.map Part.sent ++ [t ++ "\n" ++ (Part.statement c).sent]) := by
    rw [script_sent]; simp [Part.sent, String.join_append, String.join_cons, String.append_assoc]
  rw [e, script_sent, List.map_append]
  refine SameScript.join ?_ ?_ ?_
  · intro a ha
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨p, hm, rfl⟩ := List.mem_map.1 h; exact (part_finished (hp p hm)).1
    · cases List.mem_singleton.1 h; exact g1
  · intro a ha
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨p, hm, rfl⟩ := List.mem_map.1 h; exact (part_finished (hp p hm)).1
    · cases List.mem_singleton.1 h; exact hf
  · simp [g2]

/-- 題名: Flowtract の書く、テーブルを作る実行のスクリプトは、dbt のものと、作る文が同じなら、同じである

変数:
* `s` — 設定
* `header` — その実行の `sql_header`。空白だけのものは、dbt だけが置く
* `w`、`c` — Flowtract と dbt の、テーブルを作る文
* `q` — コンパイルされたクエリ -/
theorem made_scripts {s : Settings} {header : Option String} {w o q : String} (hw : SameText w (creation s o s.this q)) (hc : ClosedJob s w (creation s o s.this q) q) (hh : EndedHeader header)
    (hb : ∀ x ∈ hookTexts s.pre ++ hookTexts s.post, Unopened x ∧ blankText x = false) :
    SameJobs (scripts ((hookTexts s.pre).map ([·]) ++ [madeBefore s (written? header) q ++ [w]] ++ (hookTexts s.post).map ([·]))) (madeScripts s header o q) := by
  have split : ∀ a b : List (List String), scripts (a ++ b) = scripts a ++ scripts b := fun a b => by unfold scripts; rw [List.map_append, List.filter_append]
  have hdc : ∀ p ∈ declared s q, p.Closed := fun p hp => by
    have h1 := hc.declared p hp
    unfold declared at hp
    split at hp
    case isFalse => cases hp
    case isTrue =>
      unfold maxPartition at hp
      split at hp
      · cases hp
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; exact h1
  rw [split, split]
  unfold madeScripts
  refine same_jobs_append (same_jobs_append (hooks_scripts (fun x hx => (hb x (by simp [hx])).1) fun x hx => (hb x (by simp [hx])).2) ?_)
    (hooks_scripts (fun x hx => (hb x (by simp [hx])).1) fun x hx => (hb x (by simp [hx])).2)
  have e : scripts [madeBefore s (written? header) q ++ [w]] = [scriptText (madeBefore s (written? header) q ++ [w])] := by
    unfold scripts; simp [script_not_blank (as := madeBefore s (written? header) q ++ [w]) (a := w) (by simp) hc.written.2]
  rw [e]
  refine SameJobs.cons (SameScript.trans (b := script (declared s q ++ (written? header).toList.map .raw ++ [.statement (creation s o s.this q)])) (job_script ?_ ?_ ?_) ?_) (SameJobs.refl [])
  · intro a ha
    rcases List.mem_append.1 ha with h | h
    · unfold madeBefore at h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        have := semicolon_same (hc.declared p hp); exact ⟨this.1, this.2.1⟩
      · have h := Option.mem_toList.1 h
        obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
        have h2 : blankText a = false := by simpa using h2
        exact ⟨unopened_ends ((hh a h1).resolve_left (by simp [h2])), h2⟩
    · cases List.mem_singleton.1 h; exact hc.written
  · intro p hp
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with (hp | ⟨t, ht, rfl⟩) | rfl
    · exact hdc p hp
    · obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 (Option.mem_toList.1 ht)
      exact (hh t h1).resolve_left (by simpa using h2)
    · exact hc.made
  · unfold madeBefore
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    refine congr (congrArg _ (congr (congrArg _ ?_) ?_)) ?_
    · exact List.map_congr_left fun p hp => (semicolon_same (hc.declared p hp)).2.2
    · cases written? header <;> rfl
    · exact congrArg (· :: []) hw.script
  · cases header with
    | none => exact SameScript.refl _
    | some t =>
      cases ht : blankText t with
      | false => rw [show written? (some t) = some t by simp [written?, Option.filter, ht]]; exact SameScript.refl _
      | true =>
        rw [show written? (some t) = none by simp [written?, Option.filter, ht]]
        have := (blank_header (ps := declared s q) hdc hc.made ht).symm
        simpa using this

theorem jobs_filled {n : RawNode} {t : Adapter.Destination} {path : Adapter.RunPath} {pre post texts : List String} {job : List Piece} {w : String}
    (hr : n.runs.on path = pre.map ([Piece.sql .before ·]) ++ [job] ++ post.map ([Piece.sql .after ·])) (hm : n.mainJobs t path = some [[w]]) (hj : Piece.fill [[w]] job = [texts]) :
    n.jobs t path = some (scripts (pre.map ([·]) ++ [texts] ++ post.map ([·]))) := by
  unfold RawNode.jobs
  rw [hm, hr]
  simp only [Option.bind_eq_bind, Option.bind_some, List.flatMap_append, fill_hooks, List.flatMap_cons, List.flatMap_nil, hj, List.append_nil]
  rfl

theorem grants_goes_on (s : Settings) (w : World) (o : String) (b : Bool) : (grants s w o b).stops = none := by unfold grants; split <;> rfl

/-- 題名: 増分更新のモデルの、テーブルを作る実行で、dbt のすることは、前のフック、その名前にあるものの削除、作るジョブ、後のフック、権限、記述を、この順に並べたものである

変数:
* `s` — 増分更新のモデルの設定
* `w` — 倉庫。テーブルが無いか、ビューがあるか、全件更新を求めるもの
* `q` — その実行のクエリ -/
theorem incremental_made {s : Settings} {w : World} (q : String) (hk : s.kind = .incremental) (hw : w.stands = .absent ∨ w.stands = .view ∨ refreshes s w = true) (hc : (s.partition.any (·.copies) && s.strategy == .merge) = false) :
    (incremental s w q).acts = making s w.goneIncremental s.header (optionsClause s.options) q ++ (grants s w "table" (w.stands != .absent)).acts ++ (docs s).acts := by
  have hu : (w.stands != .absent && w.stands != .view && !refreshes s w) = false := by
    rcases hw with h | h | h <;> simp [h]
  have hi : ∀ hs, (hooksInside hs).stops = none := fun _ => rfl
  have hj : ∀ hs, (hooksInside hs).acts = hookJobs hs := by
    intro hs; unfold hooksInside hookJobs hookTexts Plan.acts only; simp [List.filter_map, Function.comp_def, Step.acts]
  have hdrop : ∀ b x, (when_ b [.drop x]).acts = if b then [.drop x] else [] := by intro b x; unfold when_ only Plan.acts; cases b <;> rfl
  have hds : (docs s).stops = none := rfl
  have hstop : ∀ b x, (when_ b x).stops = none := fun _ _ => rfl
  have hcr : (create s true q).acts = [.job (maxPartition s q ++ headed s ++ [.statement (creation s (optionsClause s.options) s.this q)])] := by
    unfold create compared Plan.acts only
    cases s.contract <;> simp [Step.acts]
  have hcs : (create s true q).stops = none := rfl
  have ho : (only []).acts = [] := rfl
  have ho' : (only []).stops = none := rfl
  unfold incremental
  simp only [hu, hc, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, Bool.false_and]
  simp [Plan.acts_append, Plan.stops_append, hi, hj, hds, hdrop, hstop, hcr, hcs, ho, ho', grants_goes_on, making, World.goneIncremental, declared, hk, headed]

/-- 題名: テーブルを持つモデルの種類は、dbt の規則で読むと、`table` か `incremental` で、設定に書かれたとおりである -/
theorem stores_kind {e : Json} {k : Kind} (hs : Stores e) (hc : kindOf e = .ok k) :
    (k = .table ∧ (Adapter.Dbt.configOf e).getStr? "materialized" = some "table") ∨ (k = .incremental ∧ (Adapter.Dbt.configOf e).getStr? "materialized" = some "incremental") := by
  have text : ∀ x, setting e "materialized" = some (.str x) → (Adapter.Dbt.configOf e).getStr? "materialized" = some x := by
    intro x hm
    rw [setting_config] at hm
    unfold Json.getStr?
    rw [(Option.filter_eq_some_iff.1 hm).1]; rfl
  unfold kindOf at hc
  unfold Stores Adapter.Dbt.kindOf at hs
  split at hc
  · rename_i hr; rw [hr] at hs; simp at hs
  · rename_i hr; rw [hr] at hs; simp at hs
  · rename_i hr hm; exact .inl ⟨(Except.ok.inj hc).symm, text _ hm⟩
  · rename_i hr hm; rw [hr, text _ hm] at hs; exfalso; revert hs; simp <;> (repeat' split) <;> simp
  · rename_i hr hm; exact .inr ⟨(Except.ok.inj hc).symm, text _ hm⟩
  · rename_i hr hm; rw [hr, text _ hm] at hs; exfalso; revert hs; simp <;> (repeat' split) <;> simp
  · rename_i hr hm; rw [hr, text _ hm] at hs; exfalso; revert hs; simp <;> (repeat' split) <;> simp
  · cases hc

/-! ## The hooks -/

theorem blank_python {c : Char} : Adapter.pythonBlank c = isSpace c := by
  have e : ∀ d : Char, c = d ↔ c.toNat = d.toNat := fun d => ⟨fun h => h ▸ rfl, fun h => Char.toNat_inj.1 h⟩
  unfold Adapter.pythonBlank isSpace Char.isWhitespace
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, e]
  simp only [show ' '.toNat = 32 from rfl, show '\t'.toNat = 9 from rfl, show '\r'.toNat = 13 from rfl, show '\n'.toNat = 10 from rfl]
  omega

theorem trimmed_strip (s : String) : Adapter.trimmed s = strip s := by
  unfold Adapter.trimmed strip
  rw [show Adapter.pythonBlank = isSpace from funext fun _ => blank_python]

theorem head_not_space : ∀ (l : List Char), (∀ c ∈ l.dropWhile isSpace, isSpace c = true) → l.dropWhile isSpace = []
  | [], _ => rfl
  | c :: l, h => by
    rw [List.dropWhile_cons] at h ⊢
    split
    · rename_i hc; rw [ite_eq_left hc] at h; exact head_not_space l h
    · rename_i hc; rw [ite_eq_right hc] at h; exact absurd (h c (by simp)) hc

theorem strip_blank {s : String} (h : blankText (strip s) = true) : strip s = "" := by
  have hw : ∀ c ∈ (strip s).toList, isSpace c = true := fun c hc => by
    have := List.all_eq_true.1 h c hc
    unfold isSpace; simp [this]
  unfold strip at hw ⊢
  rw [String.toList_ofList] at hw
  have h1 := head_not_space (s.toList.dropWhile isSpace).reverse fun c hc => hw c (List.mem_reverse.2 hc)
  rw [h1]; rfl

/-- 意味: フックの Jinja を評価する `render` が、Flowtract の決める文字列と同じ値を与えること。Flowtract が値を決めないものについては、何も言わない。 -/
def Renders (ctx : Adapter.Dbt.Context) (e : Json) (render : String → String) : Prop := ∀ raw x, Adapter.hookText (Adapter.Dbt.hookNames ctx e) raw = some x → render raw = x

theorem hooks_listed (e : Json) (key : String) : ((setting e key).bind Json.items?).getD [] = Adapter.Dbt.hooksOf key e := by
  rw [setting_config]; unfold Adapter.Dbt.hooksOf
  cases (Adapter.Dbt.configOf e).get? key with
  | none => rfl
  | some v => cases v <;> rfl

/-- **The hooks are the same texts.**

題名: 受け付けたモデルで、Flowtract が実行すると読むフックの文字列は、dbt が送るものと、順も含めて等しい

前提は、フックの Jinja の値が、Flowtract の決めるものと同じであることだけである（`hr`）。

変数:
* `ctx`、`e` — 読み取りの文脈と、モデルの記録
* `key` — `pre-hook` か `post-hook`
* `render` — dbt が Jinja を評価すること -/
theorem hooks_read {ctx : Adapter.Dbt.Context} {key : String} {e : Json} {render : String → String} (h : Adapter.Dbt.hookProblems ctx key e = []) (hr : Renders ctx e render) :
    Adapter.Dbt.hookSql ctx key e = hookTexts (hooksOf e key render) := by
  have hl := hooks_listed e key
  unfold Adapter.Dbt.hookProblems at h
  unfold Adapter.Dbt.hookSql hookTexts hooksOf
  rw [hl]
  revert h
  induction Adapter.Dbt.hooksOf key e with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    have hin : ((x.get? "transaction").bind Json.bool? != some false) = Adapter.Dbt.hookRuns x := rfl
    cases hx : Adapter.Dbt.hookRuns x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx])] at h ⊢
      rw [List.map_cons, List.filter_cons_of_neg (by simp [hin, hx])]
      exact ih h
    | true =>
      rw [List.filter_cons_of_pos hx] at h ⊢
      rw [List.map_cons, List.filter_cons_of_pos (by simp [hin, hx])]
      rw [List.filterMap_cons] at h ⊢
      split at h
      · rename_i hn
        have ih := ih h
        cases hs : x.getStr? "sql" with
        | none => rw [hs] at hn; cases hn
        | some raw =>
          rw [hs] at hn
          simp only at hn
          cases ht : Adapter.Dbt.hookSent ctx e raw with
          | none => rw [ht] at hn; cases hn
          | some y =>
            have hy : strip (render raw) = y := by
              unfold Adapter.Dbt.hookSent at ht
              obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ht
              rw [hr raw z hz, trimmed_strip]
            simp only [Option.bind_some, ht, Option.getD_some, hy]
            by_cases hb : blankText y = true
            · have : y = "" := by rw [← hy] at hb ⊢; exact strip_blank hb
              subst this
              rw [List.filter_cons_of_neg (by simp [hb]), List.filter_cons_of_neg (by simp)]
              exact ih
            · have : y.isEmpty = false := by
                rw [← Bool.not_eq_true, String.isEmpty_iff]; rintro rfl; exact hb rfl
              rw [List.filter_cons_of_pos (by simp [hb]), List.filter_cons_of_pos (by simp [this]), List.map_cons, ih]
      · cases h

/-- 意味: 受け付けたモデルで、比べる 2 つの読み取りについて仮定すること。`supported` は、読んだノードに対応範囲外の理由が無いこと、`renders` は、フックの Jinja の値が同じであること、`once` は、ラベルのキーが重ならないこと。 -/
structure AcceptedModel (ctx : Adapter.Dbt.Context) (inc fr : Option Json) (e : Json) (render : String → String) (s : Settings) : Prop where
  read : Settings.ofEntry e render = .ok s
  stores : Stores e
  supported : (Adapter.Dbt.modelNode ctx inc fr e).unsupported = []
  renders : Renders ctx e render
  once : KeysOnce e

/-- 意味: 受け付けたモデルのうち、バッチに分けて実行しないもの。`microbatch` のモデルは `SentDbtBatch` で扱う。 -/
structure Accepted (ctx : Adapter.Dbt.Context) (inc fr : Option Json) (e : Json) (render : String → String) (s : Settings) : Prop extends AcceptedModel ctx inc fr e render s where
  batches : s.strategy ≠ .microbatch

/-- 題名: 対応範囲外の理由の無いモデルでは、要るコンパイル結果がそろい、どの設定にも断る理由が無く、ほかのコンパイル結果の `sql_header` にも、設定の違いにも、断る理由が無い

変数:
* `o` — 増分の状態か、全件更新のコンパイル結果の、同じモデルの要素 -/
theorem supported_means {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} (h : (Adapter.Dbt.modelNode ctx inc fr e).unsupported = []) :
    Adapter.Dbt.nodeKind inc fr e = Adapter.Dbt.kindOf e ∧ Adapter.Dbt.settingProblems ctx e = [] ∧
      ∀ o, Adapter.Dbt.otherEntry inc (Adapter.Dbt.idOf e) = some o ∨ Adapter.Dbt.otherEntry fr (Adapter.Dbt.idOf e) = some o → ∃ what, Adapter.Dbt.headerProblems what o = [] ∧ Adapter.Dbt.changedProblems what e o = [] := by
  have h0 := h
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at h
  obtain ⟨⟨hkind, hdecl⟩, -⟩ := h
  have hn : Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) = true := by
    cases hsk : Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) with
    | true => rfl
    | false => simp [Adapter.Dbt.modelNode, hsk] at hkind
  refine ⟨?_, Classical.byContradiction fun hn => Adapter.Dbt.unwritable_setting_unsupported ctx inc fr e (.inl hn) h0, fun o ho => ?_⟩
  · unfold Adapter.Dbt.nodeKind at hn ⊢
    split
    · rename_i hc; rw [ite_eq_left hc] at hn; cases hn
    · rename_i hc; rw [ite_eq_right hc] at hn
      split
      · rename_i hc; rw [ite_eq_left hc] at hn; cases hn
      · rfl
  · simp only [Adapter.Dbt.modelNode, hn, ↓reduceIte, List.append_eq_nil_iff] at hdecl
    rcases ho with ho | ho
    · exact ⟨_, List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 hdecl.1.1.2 o (by simp [ho]))⟩
    · exact ⟨_, List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 hdecl.1.2 o (by simp [ho]))⟩

theorem AcceptedModel.full {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) : Adapter.Dbt.nodeKind inc fr e = Adapter.Dbt.kindOf e :=
  (supported_means h.supported).1

theorem AcceptedModel.problems {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) : Adapter.Dbt.settingProblems ctx e = [] :=
  (supported_means h.supported).2.1

/-- 題名: 対応範囲外の理由の無い増分更新のモデルには、更新の文を書くもとになる宣言がある

書けないモデルは、その理由が、対応範囲外の理由になる（`DeclaredUpdate.settled`）。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録 -/
theorem statement_some {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} (hk : Adapter.Dbt.kindOf e = .incremental) (h : (Adapter.Dbt.modelNode ctx inc fr e).unsupported = []) :
    ∃ d, Adapter.Dbt.statementOf inc e = .dbt d := by
  have hf := (supported_means h).1
  simp only [RawNode.unsupported, List.append_eq_nil_iff] at h
  have h := h.2
  cases hd : Adapter.Dbt.statementOf inc e with
  | dbt d => exact ⟨d, rfl⟩
  | unknown reason =>
    exfalso
    simp only [Adapter.Dbt.modelNode, hf, hk, ite_true, Adapter.Dbt.incrementalOf, hd] at h
    obtain ⟨x, hx⟩ := Adapter.DeclaredUpdate.settled_unknown (Adapter.dbtUpdate (Adapter.Dbt.strategyOf e) (Adapter.DeclaredKey.ofJson ((Adapter.Dbt.configOf e).get? "unique_key"))) reason
    rw [hx] at h
    simp [RawNode.updateUnsupported, Adapter.DeclaredUpdate.unsupported] at h
  | _ => exfalso; unfold Adapter.Dbt.statementOf Adapter.dbtStatement at hd; simp only at hd; (repeat' split at hd) <;> cases hd

/-- 題名: 受け付けたモデルでは、Flowtract の読む `OPTIONS` は、dbt の書くものと、並ぶ順と、`true` と `True` の綴りのほかは、同じである -/
theorem AcceptedModel.options {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) :
    SameOptions (Adapter.Dbt.optionsOf e) s.options := by
  have hp := h.problems
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  have ho := (Settings.parts h.read).options
  have hk : (s.kind == .view) = false := by rcases stores_kind h.stores (Settings.parts h.read).kind with h | h <;> rw [h.1] <;> rfl
  rw [hk] at ho
  exact options_read h.stores.not_view (by rcases h.stores with hk | hk <;> rw [hk] <;> decide) ho (by simp_all) (by simp_all) (by simp_all) (by simp_all) h.once

theorem AcceptedModel.pre {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) :
    Adapter.Dbt.hookSql ctx "pre-hook" e = hookTexts s.pre := by
  have hp := h.problems
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  rw [(Settings.parts h.read).pre]
  exact hooks_read (by simp_all) h.renders

theorem AcceptedModel.post {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) :
    Adapter.Dbt.hookSql ctx "post-hook" e = hookTexts s.post := by
  have hp := h.problems
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  rw [(Settings.parts h.read).post]
  exact hooks_read (by simp_all) h.renders

theorem AcceptedModel.updated {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) (hk : Adapter.Dbt.kindOf e = .incremental) :
    s.kind = .incremental := by
  have := (Settings.parts h.read).kind; rw [kind_read hk] at this; exact (Except.ok.inj this).symm

theorem Accepted.single {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : Accepted ctx inc fr e render s) : Adapter.Dbt.microbatch e = false := by
  unfold Adapter.Dbt.microbatch
  rcases h.stores with hk | hk
  · rcases strategy_read (h.updated hk ▸ (Settings.parts h.read).strategy) h.batches with ⟨_, h | h⟩ | ⟨_, h⟩ <;> simp [h]
  · rw [hk]; simp

theorem hooks_closed {ctx : Adapter.Dbt.Context} {key : String} {e : Json} (h : Adapter.Dbt.hookProblems ctx key e = []) : ∀ x ∈ Adapter.Dbt.hookSql ctx key e, Unopened x ∧ blankText x = false := by
  intro x hx
  unfold Adapter.Dbt.hookSql at hx
  obtain ⟨hx, hb⟩ := List.mem_filter.1 hx
  refine ⟨?_, by simpa using hb⟩
  exact unopened_whole (Adapter.Dbt.hook_states h x (by unfold Adapter.Dbt.hookSql; exact List.mem_filter.2 ⟨hx, hb⟩)).1

theorem AcceptedModel.hooks {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) :
    ∀ x ∈ hookTexts s.pre ++ hookTexts s.post, Unopened x ∧ blankText x = false := by
  have hp := h.problems
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  intro x hx
  rw [← h.pre, ← h.post] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hooks_closed (by simp_all) x hx
  · exact hooks_closed (by simp_all) x hx

/-- 題名: 断る理由の無い `sql_header` は、空白だけか `;` で終わり、Flowtract は、空白だけのもののほかは、dbt と同じに読む

変数:
* `e` — モデルの記録。3 つのコンパイル結果のどれでもよい
* `what` — どのコンパイル結果のものか -/
theorem header_ended {e : Json} {what : String} {x : Option String} (h : textSetting e "sql_header" = .ok x) (hp : Adapter.Dbt.headerProblems what e = []) : EndedHeader x ∧ Adapter.Dbt.headerOf e = written? x := by
  unfold textSetting at h
  rw [setting_config] at h
  unfold Adapter.Dbt.headerProblems at hp
  have hp := (List.append_eq_nil_iff.1 hp).2
  unfold Adapter.Dbt.headerOf Json.getStr? written? EndedHeader
  cases hv : (Adapter.Dbt.configOf e).get? "sql_header" with
  | none => rw [hv] at h; cases h; exact ⟨fun _ h => (by cases h), rfl⟩
  | some v =>
    rw [hv] at h hp
    cases v with
    | null => cases h; exact ⟨fun _ h => (by cases h), rfl⟩
    | str t =>
      simp only [Option.filter, Json.isNull, Bool.not_false, ite_true] at h
      cases h
      refine ⟨fun u hu => ?_, by
        by_cases ht : t.isEmpty = true
        · rw [String.isEmpty_iff.1 ht]; rfl
        · simp [Json.str?, ht]⟩
      have hu : t = u := by
        by_cases ht : t.isEmpty = true
        · simp [ht] at hu
        · simpa [ht] using hu
      subst hu
      simp only at hp
      split at hp
      · rename_i hc; simpa using hc
      · cases hp
    | _ => simp at hp

theorem AcceptedModel.header {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) :
    EndedHeader s.header ∧ Adapter.Dbt.sentHeader e = written? s.header := by
  have hp := h.problems
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  obtain ⟨h1, h2⟩ := header_ended (Settings.parts h.read).header (what := "") (by simp_all)
  refine ⟨h1, ?_⟩
  unfold Adapter.Dbt.sentHeader
  rw [ite_eq_right (by rcases h.stores with hk | hk <;> rw [hk] <;> decide)]; exact h2

/-- 題名: 受け付けたモデルの、作成の状態のクエリは、`/*` と引用符が閉じている -/
theorem AcceptedModel.query {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) {q : String}
    (hq : e.getStr? "compiled_code" = some q) : Unopened q := by
  have hp := h.problems
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  exact query_closed (what := "") (by simp_all) hq

/-- 題名: 受け付けたモデルのテーブルを作る文は、`OPTIONS` の句と外部キーのほかは、dbt の送るものと同じで、作るジョブにつなぐ文字列は、どれも閉じている -/
theorem AcceptedModel.made {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) {q : String} (hq : Unopened q) :
    SameText ((Adapter.Dbt.modelNode ctx inc fr e).wholeText (Adapter.contractQuery (Adapter.Dbt.contractOf e) q)) (creation s.withoutReferences (Adapter.optionsText (writtenOptions e q)) s.this q) ∧
      ClosedJob s.withoutReferences ((Adapter.Dbt.modelNode ctx inc fr e).wholeText (Adapter.contractQuery (Adapter.Dbt.contractOf e) q))
        (creation s.withoutReferences (Adapter.optionsText (writtenOptions e q)) s.this q) q :=
  made_text h.read h.full h.stores h.problems hq

theorem Accepted.filled {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : Accepted ctx inc fr e render s) (header : Option String) (q w : String) :
    Piece.fill [[w]] (Adapter.Dbt.creationJob e header (some q)) = [madeBefore s header q ++ [w]] := by
  have P := Settings.parts h.read
  refine creation_pieces h.single ?_ (partition_read P.partition h.stores.not_view).1 (this_read P.this).1 header q w
  rcases stores_kind h.stores P.kind with h | h <;> rw [h.1, h.2] <;> rfl

/-- 題名: 受け付けた増分更新のモデルでは、dbt は、`copy_partitions` に合わない方式のために止まることがない -/
theorem AcceptedModel.apart {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : AcceptedModel ctx inc fr e render s) (hk : Adapter.Dbt.kindOf e = .incremental) :
    (s.partition.any (·.copies) && s.strategy == .merge) = false := by
  obtain ⟨d, hd⟩ := statement_some hk h.supported
  have P := Settings.parts h.read
  have hc := (partition_read P.partition h.stores.not_view).2
  have hs := strategy_any (h.updated hk ▸ P.strategy)
  cases hp : s.partition with
  | none => rfl
  | some p =>
    cases hq : p.copies with
    | false => simp [hq]
    | true =>
      rw [hp] at hc
      have := (Adapter.dbtStatement_copied hd (show Adapter.Dbt.copiesPartitions e = true by simp [hc, hq])).1
      rcases hs with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · rcases h1 with h1 | h1 <;> simp [h1] at this
      · simp [h1]
      · simp [h1]

/-- 題名: Flowtract がテーブルと読む増分更新のモデルでは、dbt は、どの実行でも作り直し、`copy_partitions` に合わない方式のために止まることがない -/
theorem Accepted.rebuilds {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : Accepted ctx inc fr e render s) (hk : Adapter.Dbt.kindOf e = .table)
    (hi : s.kind = .incremental) : (∀ w, refreshes s w = true) ∧ (s.partition.any (·.copies) && s.strategy == .merge) = false := by
  have P := Settings.parts h.read
  have hm : (Adapter.Dbt.configOf e).getStr? "materialized" = some "incremental" := by
    rcases stores_kind h.stores P.kind with h1 | h1
    · rw [hi] at h1; cases h1.1
    · exact h1.2
  have ha : Adapter.Dbt.alwaysRebuilt e = true := by
    unfold Adapter.Dbt.kindOf at hk
    rw [hm] at hk
    revert hk
    cases Adapter.Dbt.alwaysRebuilt e
    · intro hk; exfalso; revert hk; simp <;> (repeat' split) <;> simp
    · intro _; rfl
  have ha' := ha
  unfold Adapter.Dbt.alwaysRebuilt at ha'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at ha'
  obtain ⟨⟨hf, _⟩, _⟩ := ha'
  constructor
  · intro w
    have : s.fullRefresh = some true := by
      rw [P.fullRefresh, setting_config]
      cases hv : (Adapter.Dbt.configOf e).get? "full_refresh" with
      | none => rw [hv] at hf; cases hf
      | some v => rw [hv] at hf; cases v <;> simp_all [Json.bool?, Json.isNull, Option.filter]
    simp [refreshes, this]
  · have hc := (partition_read P.partition h.stores.not_view).2
    have hs := strategy_read (hi ▸ P.strategy) h.batches
    have hp := h.problems
    unfold Adapter.Dbt.settingProblems at hp
    simp only [List.append_eq_nil_iff] at hp
    have hq : Adapter.Dbt.partitionProblems e = [] := by simp_all
    cases hpt : s.partition with
    | none => rfl
    | some p =>
      cases hcp : p.copies with
      | false => simp [hcp]
      | true =>
        rw [hpt] at hc
        have hcc : Adapter.Dbt.copiesPartitions e = true := by simp [hc, hcp]
        have hdc : Adapter.Dbt.partitionDeclared e = true := by unfold Adapter.Dbt.copiesPartitions at hcc; exact (Bool.and_eq_true_iff.1 hcc).1
        unfold Adapter.Dbt.partitionProblems at hq
        rw [hdc] at hq
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hq
        split at hq
        · cases hq
        · simp only [List.append_eq_nil_iff] at hq
          have h1 := hq.1.2
          rw [hm, ha, hcc] at h1
          rcases hs with ⟨_, h2⟩ | ⟨h2, _⟩
          · exfalso; rcases h2 with h2 | h2 <;> rw [h2] at h1 <;> simp at h1
          · simp [h2]

/-- **The update run of an accepted model.** `node_update` with what `Accepted` gives put in: the declaration, the texts of the hooks and the absence of refusals are no hypotheses any more.

題名: 受け付けた増分更新のモデルの、更新の実行で、Flowtract が書くジョブは、フックも含めて、dbt の送るジョブと、途中のテーブルの `OPTIONS` と権限のほかは同じ文字列からなる

述べていないこと: `entry_written` の述べていないこと。`copy_partitions`（`hp`）。空白だけの `sql_header`（`hh`）。文を 1 つのジョブにつなぐときの、空白と `;`。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `w` — 倉庫。テーブルがあり、全件更新を求めていないもの
* `q` — 更新のクエリ -/
theorem node_updated {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : Accepted ctx inc fr e render s) (hk : Adapter.Dbt.kindOf e = .incremental)
    (hi : (Adapter.Dbt.otherEntry inc (Adapter.Dbt.idOf e)).bind Adapter.Dbt.headerOf = Adapter.Dbt.headerOf e) (hh : ∀ t, s.header = some t → Adapter.blankText t = false) :
    ∃ d, Adapter.Dbt.statementOf inc e = .dbt d ∧ (d.copied = false →
      ∀ {t : Adapter.Destination} {w : World}, t.table = s.this → t.temp = s.temp → t.nullsMatch = some w.nulls → t.columns = (if (s.onChange != .ignore) && !w.made.isEmpty then w.made else w.columns) →
        w.stands = .table → refreshes s w = false → (reconciled s w).stops = none → ∀ {q : String}, Adapter.Dbt.incrementalCode inc (Adapter.Dbt.idOf e) = some q →
          (Adapter.Dbt.modelNode ctx inc fr e).jobs t .incremental =
              some (scripts ((hookTexts s.pre).map ([·]) ++ (update s.withoutReferences w (Adapter.optionsText (Adapter.contractOptions d.contract q)) q).jobs ++ (hookTexts s.post).map ([·]))) ∧
            (incremental s w q).jobs =
              (hookTexts s.pre).map ([·]) ++ (update s w (optionsClause s.tempOptions) q).jobs ++ (hookTexts s.post).map ([·]) ++ (grants s w "table" true).jobs) := by
  obtain ⟨d, hd⟩ := statement_some hk h.supported
  exact ⟨d, hd, fun hp _ _ h1 h2 hn hl hw hf hs _ hq => node_update h.read (h.full.trans hk) hd h.problems h.batches hp hi hh h.pre h.post h1 h2 hn hl hw hf hs hq⟩

/-- **The first creation of the table of an incremental model.** The two right-hand sides differ in the clause `OPTIONS` of the statement that makes the table, and in the grants, which are not written (I7).

題名: 受け付けた増分更新のモデルの、最初の作成で、Flowtract が書くスクリプトは、フックも含めて、dbt の送るものと、`OPTIONS` の書き方、権限、API での削除のほかは、空白と空の文を除いて同じである

`OPTIONS` は、設定の名前と値が同じで、並ぶ順と真偽値の綴りだけが違ってよい（`SameOptions`）。Flowtract は、ほかに、契約の列を比べるための組を書く（`writtenOptions`）。

dbt は、前のフックと作る文の間に、その名前のもの（ビュー、分割かクラスタ化の違うテーブル）を API で消す（`making` の `gone`）。Flowtract は、これを書かない。消した後、作る文が終わるまで、その名前には何も無い。

述べていないこと: 作る文のジョブが、消された名前を読まないこと（API での削除は I7）。これは、渡された変換について `Translate.step_own_unread` が述べる。`microbatch`、契約の外部キー（左の比べる相手は、dbt の送るものから外部キーを除いたもの。`Settings.withoutReferences`）、フックの Jinja の値（`Accepted`）。ラベルのキーか値に `printedAlone` でない文字があるモデル（`h.read` が成り立たない）。文字列が閉じていること（`hc`、`hj`）。dbt だけが答えを読む問い合わせ（契約の列）と、途中で止まること。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `w` — 倉庫。テーブルが無いか、同じ名前のビューがあるもの
* `q` — 作成の状態でコンパイルされたクエリ -/
theorem node_created {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : Accepted ctx inc fr e render s) (hk : Adapter.Dbt.kindOf e = .incremental)
    {q : String} (hq : e.getStr? "compiled_code" = some q)
    {t : Adapter.Destination} {w : World} (hw : w.stands = .absent ∨ w.stands = .view) :
    (∃ jobs, (Adapter.Dbt.modelNode ctx inc fr e).jobs t .create = some jobs ∧ SameJobs jobs (madeScripts s.withoutReferences s.header (Adapter.optionsText (writtenOptions e q)) q)) ∧
      (incremental s w q).acts = making s w.goneIncremental s.header (optionsClause s.options) q ++ (grants s w "table" (w.stands != .absent)).acts ++ (docs s).acts ∧ SameOptions (Adapter.Dbt.optionsOf e) s.options := by
  have hu := h.query hq
  refine ⟨⟨_, ?_, made_scripts (s := s.withoutReferences) (h.made hu).1 (h.made hu).2 h.header.1 h.hooks⟩, incremental_made q (h.updated hk) (by rcases hw with h | h <;> simp [h]) (h.apart hk), h.options⟩
  rw [show hookTexts s.withoutReferences.pre = _ from h.pre.symm, show hookTexts s.withoutReferences.post = _ from h.post.symm]
  refine jobs_filled ?_ ?_ (h.filled (written? s.header) q _)
  · show (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _ = _
    rw [h.full, hk]
    simp only [show Adapter.supportedNodeKind .incremental = true from rfl, ite_true]
    have hs := h.header.2
    unfold Adapter.Dbt.runsOf
    simp only [hk, beq_self_eq_true, ite_true, hs, hq, Option.map_some, Adapter.Dbt.batchedQuery_other _ _ _ h.single]; rfl
  · show (((e.getStr? "compiled_code").map (Adapter.Dbt.batchedQuery ctx e)).map (Adapter.Dbt.sentQuery (Adapter.Dbt.nodeKind inc fr e) e)).map _ = _
    rw [hq, h.full, hk]
    simp only [Option.map_some, Adapter.Dbt.batchedQuery, h.single, Bool.false_eq_true, ite_false]; rfl

/-- **The full refresh.** `sql_header` is the one of the result compiled with the flag; it need not be that of the first creation.

題名: 受け付けた増分更新のモデルの、全件更新で、Flowtract が書くスクリプトは、フックも含めて、dbt の送るものと、`OPTIONS` の書き方、権限、API での削除のほかは、空白と空の文を除いて同じである

述べていないこと: `node_created` の述べていないこと。全件更新のコンパイル結果の、`sql_header` のほかの設定（同じであることは `Adapter.Dbt.changedProblems` が調べる）。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — 作成の状態の記録から、dbt の規則で読んだ設定
* `header` — 全件更新のコンパイル結果の `sql_header`
* `w` — 倉庫。全件更新を求めるもの
* `q` — 全件更新の状態でコンパイルされたクエリ -/
theorem node_refreshed {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : Accepted ctx inc fr e render s) (hk : Adapter.Dbt.kindOf e = .incremental)
    {q : String} (hq : Adapter.Dbt.incrementalCode fr (Adapter.Dbt.idOf e) = some q) (hr : Adapter.Dbt.neverRebuilt e = false)
    {o : Json} (ho : Adapter.Dbt.otherEntry fr (Adapter.Dbt.idOf e) = some o) {header : Option String} (hh : textSetting o "sql_header" = .ok header)
    {t : Adapter.Destination} {w : World} (hw : refreshes s w = true) :
    (∃ jobs, (Adapter.Dbt.modelNode ctx inc fr e).jobs t .refresh = some jobs ∧ SameJobs jobs (madeScripts s.withoutReferences header (Adapter.optionsText (writtenOptions e q)) q)) ∧
      (incremental { s with header } w q).acts = making s w.goneIncremental header (optionsClause s.options) q ++ (grants s w "table" (w.stands != .absent)).acts ++ (docs s).acts ∧ SameOptions (Adapter.Dbt.optionsOf e) s.options := by
  obtain ⟨_, hx, -⟩ := (supported_means h.supported).2.2 o (.inr ho)
  have hu : Unopened q := query_closed hx (by
    unfold Adapter.Dbt.otherEntry at ho
    unfold Adapter.Dbt.incrementalCode at hq
    cases fr with
    | none => cases ho
    | some m => simp only [Option.bind_some] at ho hq; rw [ho] at hq; exact hq)
  refine ⟨⟨_, ?_, made_scripts (s := s.withoutReferences) (h.made hu).1 (h.made hu).2 (header_ended hh hx).1 h.hooks⟩, incremental_made (s := { s with header }) q (h.updated hk) (.inr (.inr hw)) (h.apart hk), h.options⟩
  rw [show hookTexts s.withoutReferences.pre = _ from h.pre.symm, show hookTexts s.withoutReferences.post = _ from h.post.symm]
  refine jobs_filled ?_ ?_ (h.filled (written? header) q _)
  · show (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _ = _
    rw [h.full, hk]
    simp only [show Adapter.supportedNodeKind .incremental = true from rfl, ite_true]
    unfold Adapter.Dbt.runsOf
    simp only [hk, beq_self_eq_true, ite_true, ho, Option.bind_some, (header_ended hh hx).2, hq, Option.map_some, Adapter.Dbt.batchedQuery_other _ _ _ h.single]; rfl
  · unfold RawNode.mainJobs
    show (((if Adapter.Dbt.nodeKind inc fr e = Dependency.NodeKind.incremental then some (Adapter.Dbt.incrementalOf ctx inc fr e) else none).bind (·.refresh)).orElse _).map _ = _
    rw [h.full, hk]
    simp only [ite_true, Option.bind_some, Adapter.Dbt.incrementalOf, hr, Bool.false_eq_true, ite_false, hq, Option.map_some, Adapter.Dbt.batchedQuery, h.single]; rfl

/-- 題名: 種類が `table` のモデルで、dbt のすることは、前のフック、その名前にあるものの削除、作るジョブ、後のフック、権限、記述を、この順に並べたものである。倉庫に何があるかで変わるのは、削除と権限だけである

変数:
* `s` — 種類が `table` のモデルの設定
* `w` — 倉庫
* `q` — その実行のクエリ -/
theorem table_made {s : Settings} (w : World) (q : String) (hk : s.kind = .table) :
    (table s w q).acts = making s w.goneTable s.header (optionsClause s.options) q ++ (grants s w "table" (w.stands != .absent)).acts ++ (docs s).acts := by
  have hi : ∀ hs, (hooksInside hs).stops = none := fun _ => rfl
  have hj : ∀ hs, (hooksInside hs).acts = hookJobs hs := by
    intro hs; unfold hooksInside hookJobs hookTexts Plan.acts only; simp [List.filter_map, Function.comp_def, Step.acts]
  have hdrop : ∀ b x, (when_ b [.drop x]).acts = if b then [.drop x] else [] := by intro b x; unfold when_ only Plan.acts; cases b <;> rfl
  have hstop : ∀ b x, (when_ b x).stops = none := fun _ _ => rfl
  have hcr : (create s false q).acts = [.job (headed s ++ [.statement (creation s (optionsClause s.options) s.this q)])] := by
    unfold create compared Plan.acts only
    cases s.contract <;> simp [Step.acts]
  have hcs : (create s false q).stops = none := rfl
  unfold table
  cases hs : w.stands <;> cases hr : w.replaceable <;> simp [Plan.acts_append, Plan.stops_append, hi, hj, hdrop, hstop, hcr, hcs, grants_goes_on, making, World.goneTable, declared, hk, headed, hs, hr]

/-- **A table that every run makes anew**: a model of the kind `table`, or one of the kind `incremental` with `full_refresh: true`, which Flowtract reads as a table.

題名: 実行のたびに作り直す、受け付けたモデルで、Flowtract が書くスクリプトは、作成でも全件更新でも、フックも含めて、dbt の送るものと、`OPTIONS` の書き方、権限、API での削除のほかは、空白と空の文を除いて同じである

述べていないこと: `node_created` の述べていないこと。全件更新を求める実行で、別の SQL がコンパイルされること（作成の状態の SQL と同じであることは、外で確認する前提）。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、モデルの記録
* `s` — dbt の規則で読んだ設定
* `path` — 作成か全件更新。更新の実行は、このモデルには無い
* `w` — 倉庫。何があってもよい
* `q` — コンパイルされたクエリ -/
theorem node_rebuilt {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings} (h : Accepted ctx inc fr e render s) (hk : Adapter.Dbt.kindOf e = .table)
    {q : String} (hq : e.getStr? "compiled_code" = some q)
    {t : Adapter.Destination} {path : Adapter.RunPath} (hpath : path ≠ .incremental) {w : World} :
    (∃ jobs, (Adapter.Dbt.modelNode ctx inc fr e).jobs t path = some jobs ∧ SameJobs jobs (madeScripts s.withoutReferences s.header (Adapter.optionsText (writtenOptions e q)) q)) ∧
      (s.kind = .table → (table s w q).acts = making s w.goneTable s.header (optionsClause s.options) q ++ (grants s w "table" (w.stands != .absent)).acts ++ (docs s).acts) ∧
      (s.kind = .incremental → (incremental s w q).acts = making s w.goneIncremental s.header (optionsClause s.options) q ++ (grants s w "table" (w.stands != .absent)).acts ++ (docs s).acts) ∧ SameOptions (Adapter.Dbt.optionsOf e) s.options := by
  have hu := h.query hq
  refine ⟨⟨_, ?_, made_scripts (s := s.withoutReferences) (h.made hu).1 (h.made hu).2 h.header.1 h.hooks⟩, table_made w q, fun k => incremental_made q k (.inr (.inr ((h.rebuilds hk k).1 w))) (h.rebuilds hk k).2, h.options⟩
  rw [show hookTexts s.withoutReferences.pre = _ from h.pre.symm, show hookTexts s.withoutReferences.post = _ from h.post.symm]
  refine jobs_filled ?_ ?_ (h.filled (written? s.header) q _)
  · show (if Adapter.supportedNodeKind (Adapter.Dbt.nodeKind inc fr e) then Adapter.Dbt.runsOf ctx fr e else _).on _ = _
    rw [h.full, hk]
    simp only [show Adapter.supportedNodeKind .table = true from rfl, ite_true]
    have hs := h.header.2
    unfold Adapter.Dbt.runsOf
    rw [hk, hs, hq, Option.map_some, Adapter.Dbt.batchedQuery_other _ _ _ h.single]
    cases path <;> rfl
  · have hmain : (((e.getStr? "compiled_code").map (Adapter.Dbt.batchedQuery ctx e)).map (Adapter.Dbt.sentQuery (Adapter.Dbt.nodeKind inc fr e) e)) = some (Adapter.contractQuery (Adapter.Dbt.contractOf e) q) := by
      rw [hq, h.full, hk]
      simp only [Option.map_some, Adapter.Dbt.batchedQuery, h.single, Bool.false_eq_true, ite_false]; rfl
    have hn : (Adapter.Dbt.modelNode ctx inc fr e).incremental = none := by
      show (if Adapter.Dbt.nodeKind inc fr e = Dependency.NodeKind.incremental then _ else none) = none
      rw [h.full, hk]; rfl
    have hm : (Adapter.Dbt.modelNode ctx inc fr e).compiledSql = some (Adapter.contractQuery (Adapter.Dbt.contractOf e) q) := hmain
    unfold RawNode.mainJobs
    cases path <;> simp_all

end Flowtract.Whole.Dbt

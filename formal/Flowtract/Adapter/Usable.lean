import Flowtract.Adapter.Read

/-!
# Flowtract.Adapter.Usable — what a reading without defects says of the compile results

`malformed` lists what makes a compile result unusable. This file turns the empty list round: what holds of the compile results themselves. For dbt, `Usable` says it of the
one to three compile results, for Dataform of the one document. `Translate.Connected` carries it to the translation that is delivered.
-/

namespace Flowtract.Adapter

/-! ## dbt -/

namespace Dbt

/-- 意味: マニフェスト `m` と実行記録 `rr` が、`dbt compile` の 1 回の実行のもので、その SQL が、プロジェクト全体の実行が送る SQL であると、記録から言えること。

* `format` — 実行記録の形式の版が、読み取りの規則の知っているものである
* `invocation` — 2 つのファイルに、同じ実行の識別子が書いてある
* `command` — コマンドは `compile` である
* `whole` — `--empty` を付けていない
* `flag` — 全件更新のものなら、全件更新の指定がある。そうでなければ、無い
* `succeeded` — どのノードの処理も成功している
* `args` — `argTable` の引数は、書かれていれば、受け付ける値である。SQL の参照先を変える引数、一部だけを選ぶ引数などである -/
structure OneCompile (refresh : Bool) (m rr : Json) : Prop where
  format : (rr.get? "metadata").bind (·.getStr? "dbt_schema_version") = some runResultsSchema
  invocation : ∃ id, (metadata m).getStr? "invocation_id" = some id ∧ (rr.get? "metadata").bind (·.getStr? "invocation_id") = some id
  command : (runArgs rr).getStr? "which" = some "compile"
  whole : (runArgs rr).get? "empty" = some (.bool false)
  flag : if refresh then (runArgs rr).get? "full_refresh" = some (.bool true) else ∀ v, (runArgs rr).get? "full_refresh" = some v → v = .bool false ∨ v = .null
  succeeded : ∃ rs, (rr.get? "results").bind Json.items? = some rs ∧ ∀ r ∈ rs, r.getStr? "status" = some "success"
  args : ∀ kv ∈ argTable, ∀ v, (runArgs rr).get? kv.1 = some v → v ∈ kv.2

/-- 意味: 組み込みのマクロが見分けられること。`macros` のどの要素も、自分の `package_name` と `name` のとおりのキーを持ち、読み取りの頼るマクロ（`requiredBuiltins`）は、どれも、組み込みの
パッケージのものとして載っている。 -/
def BuiltinsKnown (m : Json) : Prop :=
  (∀ kv ∈ entries m "macros", macroKeyOk kv = true) ∧ ∀ id ∈ requiredBuiltins, ∃ e, (id, e) ∈ entries m "macros" ∧ isBuiltinMacro e = true

/-- 意味: 節 `sec` の要素 `e` のうち、2 つのコンパイル結果の間で比べる部分。`nodes` と `functions` では、コンパイルのたびに決まる部分を除く。ほかの節では、作成時刻だけを除く。 -/
def compared (sec : String) (e : Json) : Json := if sec == "nodes" || sec == "functions" then withoutRendering e else e.without ["created_at"]

/-- 意味: マニフェスト `a` の要素のどれにも、`b` に、同じ識別名の、同じ内容の要素があること。内容を比べない節（`derivedSections`）を除く、どの節についても言う。`nodes` の要素では、宣言された列の並びも同じである。 -/
def Within (a b : Json) : Prop :=
  ∀ sec, sec ≠ "metadata" → sec ∉ derivedSections → ∀ id e, (id, e) ∈ entries a sec → ∃ e', (id, e') ∈ entries b sec ∧ (compared sec e).same (compared sec e') = true ∧
    (sec = "nodes" → ((e.get? "columns").getD .null).keys = ((e'.get? "columns").getD .null).keys)

/-- 意味: 2 つのコンパイル結果（マニフェスト `m` と `m'`、実行記録 `rr` と `rr'`）が、同じプロジェクトの、同じ状態と同じ設定からの、別々の実行のものであること。

* `apart` — 別々の実行である
* `sections` — 比べる節は、あるかどうかも、内容も同じである（`comparable`）
* `within` — 一方の要素は、どれも、もう一方にもある。2 つの要素の数は `sections` により等しい
* `made` — 版、アダプタ、プロジェクト、引用の設定、環境が同じである
* `args` — 変数、ターゲット、プロファイルが同じである -/
structure SameProject (m rr m' rr' : Json) : Prop where
  apart : (metadata m).getStr? "invocation_id" ≠ (metadata m').getStr? "invocation_id"
  sections : ∀ sec ∈ m.keys ++ m'.keys, sec ≠ "metadata" → sameOpt ((m.get? sec).map (comparable sec)) ((m'.get? sec).map (comparable sec)) = true
  within : Within m m'
  made : ∀ k ∈ sharedMetadata, sameOpt ((metadata m).get? k) ((metadata m').get? k) = true
  args : ∀ k ∈ ["vars", "target", "profile"], sameOpt ((runArgs rr).get? k) ((runArgs rr').get? k) = true

/-- 意味: コンパイル結果 `x` に、マニフェスト `m` と実行記録 `rr` があり、1 回の `dbt compile` のもので、組み込みのマクロが見分けられること。 -/
structure Compiled.Sound (x : Compiled) (refresh : Bool) (m rr : Json) : Prop where
  manifest : x.manifest = some m
  results : x.runResults = some rr
  run : OneCompile refresh m rr
  builtins : BuiltinsKnown m

/-- 意味: 読み取りに使った dbt のコンパイル結果が、役割に合っていること。`c` は作成の状態のもの、`i` は増分の状態のもの、`f` は全件更新のものである。

どれも 1 回の `dbt compile` のもので、全件更新のものにだけ、全件更新の指定がある。後の 2 つは、作成の状態のものと同じプロジェクトの、別の実行のものである。後の 2 つどうしも、別の実行のものである。 -/
structure Usable (c : Compiled) (i f : Option Compiled) : Prop where
  creation : ∃ m rr, c.Sound false m rr
  incremental : ∀ x, i = some x → ∃ m rr m' rr', c.Sound false m rr ∧ x.Sound false m' rr' ∧ SameProject m rr m' rr'
  refresh : ∀ x, f = some x → ∃ m rr m' rr', c.Sound false m rr ∧ x.Sound true m' rr' ∧ SameProject m rr m' rr'
  apart : ∀ x y, i = some x → f = some y → ∃ m m', x.manifest = some m ∧ y.manifest = some m' ∧ (metadata m).getStr? "invocation_id" ≠ (metadata m').getStr? "invocation_id"

theorem argTable_same {kv : String × List Json} (hk : kv ∈ argTable) {v : Json} (h : kv.2.any v.same = true) : v ∈ kv.2 := by
  simp only [argTable, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases v <;> simp_all [Json.same]
  all_goals (rename_i l; cases l <;> simp_all [Json.sameItems])

theorem oneCompile {label : String} {refresh : Bool} {m rr : Json} (h : runProblems label refresh m rr = []) : OneCompile refresh m rr := by
  simp only [runProblems, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun kv hk v hv => ?_⟩
  · split at h1
    · assumption
    · cases h1
  · split at h2
    · rename_i h
      rw [Bool.and_eq_true] at h
      obtain ⟨id, hid⟩ := Option.isSome_iff_exists.1 h.1
      exact ⟨id, (beq_iff_eq.1 h.2).symm.trans hid, hid⟩
    · cases h2
  · split at h3
    · assumption
    · cases h3
  · split at h4
    · assumption
    · cases h4
  · split at h5
    · split at h5
      · rename_i h _ _; simpa [h] using ‹_ = some (Json.bool true)›
      · cases h5
    · rename_i h
      rw [ite_eq_right (by simpa using h)]
      intro v hv
      rw [hv] at h5
      split at h5 <;> simp_all
  · split at h6
    · cases h6
    · rename_i rs hrs
      refine ⟨rs, hrs, fun r hr => Classical.byContradiction fun hn => ?_⟩
      have := List.map_eq_nil_iff.1 h6
      exact List.not_mem_nil (this ▸ List.mem_filter.2 ⟨hr, by simpa using hn⟩)
  · have := List.filterMap_eq_nil_iff.1 h7 kv hk
    have hv' : ((rr.get? "args").getD (.obj [])).get? kv.1 = some v := hv
    simp only [hv'] at this
    split at this
    · exact argTable_same hk ‹_›
    · cases this

theorem builtinsKnown {label : String} {m : Json} (h : macroProblems label m = []) : BuiltinsKnown m := by
  simp only [macroProblems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false] at h
  refine ⟨h.1, fun id hid => ?_⟩
  obtain ⟨kv, hk, h2⟩ := List.any_eq_true.1 (h.2 id hid)
  rw [Bool.and_eq_true] at h2
  exact ⟨kv.2, beq_iff_eq.1 h2.1 ▸ hk, h2.2⟩

theorem mem_lookup {α : Type} {k : String} {v : α} : ∀ {l : List (String × α)}, l.lookup k = some v → (k, v) ∈ l
  | (k', v') :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk; cases h; rw [beq_iff_eq.1 hk]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_lookup h)

theorem sameFields_mem {b : List (String × Json)} : ∀ {a : List (String × Json)}, Json.sameFields a b = true → ∀ {k v}, (k, v) ∈ a →
    ∃ w, b.lookup k = some w ∧ v.same w = true
  | (k', v') :: a, h, k, v, hm => by
    rw [Json.sameFields, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm
      have := h.1
      split at this
      · exact ⟨_, ‹_›, this⟩
      · cases this
    · exact sameFields_mem h.2 hm

theorem lookup_map {f : Json → Json} (k : String) : ∀ l : List (String × Json), (l.map fun kv => (kv.1, f kv.2)).lookup k = (l.lookup k).map f
  | [] => rfl
  | (k', v) :: l => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_map k l

theorem same_entry {a b : Json} {sec : String} (hs : sec ∉ derivedSections) (h : sameOpt ((a.get? sec).map (comparable sec)) ((b.get? sec).map (comparable sec)) = true)
    {id : String} {e : Json} (he : (id, e) ∈ entries a sec) : ∃ e', (entries b sec).lookup id = some e' ∧ (compared sec e).same (compared sec e') = true := by
  have hs : derivedSections.contains sec = false := by simpa using hs
  unfold entries at he ⊢
  cases ha : a.get? sec with
  | none => rw [ha] at he; cases he
  | some x =>
    rw [ha] at he h
    cases x with
    | obj es =>
      cases hb : b.get? sec with
      | none => rw [hb] at h; cases h
      | some y =>
        rw [hb] at h
        simp only [Option.map_some, sameOpt, comparable, hs, Bool.false_eq_true, ↓reduceIte] at h
        cases y with
        | obj fs =>
          simp only [Json.same, Bool.and_eq_true] at h
          obtain ⟨w, h1, h2⟩ := sameFields_mem h.2 (List.mem_map.2 ⟨(id, e), he, rfl⟩)
          have := lookup_map (f := compared sec) id fs
          unfold compared at this
          rw [this] at h1
          obtain ⟨e', h3, rfl⟩ := Option.map_eq_some_iff.1 h1
          exact ⟨e', h3, h2⟩
        | _ => cases h
    | _ => cases he

theorem sameProject {what la lb : String} {c i crr irr : Json} {r : Bool} (hc : OneCompile r c crr)
    (h : pairProblems what c i crr irr = []) (hv : invocationProblems la lb c i = []) : SameProject c crr i irr := by
  simp only [pairProblems, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have sections : ∀ sec ∈ c.keys ++ i.keys, sec ≠ "metadata" → sameOpt ((c.get? sec).map (comparable sec)) ((i.get? sec).map (comparable sec)) = true :=
    fun sec hs hn => h2 sec (List.mem_filter.2 ⟨List.mem_eraseDups.2 hs, by simpa using hn⟩)
  refine ⟨fun he => ?_, sections, fun sec hn hd id e he => ?_, h3, h4⟩
  · obtain ⟨x, hx, -⟩ := hc.invocation
    unfold invocationProblems at hv
    rw [← he, hx] at hv
    dsimp only at hv
    rw [ite_eq_left rfl] at hv
    cases hv
  · have hin : sec ∈ c.keys := by
      unfold entries at he
      cases hg : c.get? sec with
      | none => rw [hg] at he; cases he
      | some y => exact List.mem_map.2 ⟨_, mem_lookup hg, rfl⟩
    obtain ⟨e', h5, h6⟩ := same_entry hd (sections sec (List.mem_append_left _ hin) hn) he
    refine ⟨e', mem_lookup h5, h6, fun hsec => ?_⟩
    subst hsec
    simp only [orderProblems, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h1
    have h7 := h1 _ he
    dsimp only at h7
    rw [h5, Option.map_some, Option.isSome_some, Bool.and_true, bne_iff_ne, Decidable.not_not] at h7
    exact (Option.some.inj h7).symm

theorem compiled_sound {x : Compiled} {refresh : Bool} {m rr : Json} (hm : x.manifest = some m) (hr : x.runResults = some rr) (h : compiledProblems refresh x = []) :
    x.Sound refresh m rr := by
  simp only [compiledProblems, hm, hr, List.append_eq_nil_iff] at h
  refine ⟨hm, hr, oneCompile h.2.1.2, ?_⟩
  have := h.2.1.1
  unfold manifestProblems at this
  split at this
  · cases this
  · simp only [List.append_eq_nil_iff] at this
    exact builtinsKnown this.1.1.1.1.2

/-- **What a dbt reading without defects says of the compile results.**

題名: 使えない理由の無い dbt の読み取りでは、渡されたどのコンパイル結果も、役割に合った 1 回の `dbt compile` の結果で、同じプロジェクトの別々の実行のものである

述べていないこと: 作成の状態のものと増分の状態のものを、取り違えて渡していないこと。どちらにも指定が無いので、記録からは分からない。`argTable` に無い引数のこと。

変数:
* `c` — 作成の状態のコンパイル結果
* `i` — 増分の状態のコンパイル結果
* `f` — 全件更新のコンパイル結果 -/
theorem read_usable {c : Compiled} {i f : Option Compiled} (whole : ∀ x, x = c ∨ i = some x ∨ f = some x → x.problems = [] → ∃ m rr, x.manifest = some m ∧ x.runResults = some rr)
    (h : (read c i f).malformed = []) : Usable c i f := by
  have h : malformed c i f = [] := h
  simp only [malformed, List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have own : ∀ x r, (x = c ∨ i = some x ∨ f = some x) → compiledProblems r x = [] → ∃ m rr, x.Sound r m rr := fun x r hx hp => by
    obtain ⟨m, rr, hm, hr⟩ := whole x hx (List.append_eq_nil_iff.1 hp).1
    exact ⟨m, rr, compiled_sound hm hr hp⟩
  have pair : ∀ x r, (i = some x ∨ f = some x) → secondProblems r c x = [] → ∃ m rr m' rr', c.Sound false m rr ∧ x.Sound r m' rr' ∧ SameProject m rr m' rr' := fun x r hx hp => by
    obtain ⟨m, rr, hc⟩ := own c false (.inl rfl) h1
    simp only [secondProblems, List.append_eq_nil_iff] at hp
    obtain ⟨m', rr', hx⟩ := own x r (.inr hx) hp.1.2
    have h4 := hp.1.1
    have h5 := hp.2
    simp only [hc.manifest, hx.manifest] at h4
    simp only [hc.manifest, hx.manifest, hc.results, hx.results] at h5
    exact ⟨m, rr, m', rr', hc, hx, sameProject hc.run h5 h4⟩
  refine ⟨own c false (.inl rfl) h1, fun x hx => ?_, fun x hx => ?_, fun x y hx hy => ?_⟩
  · subst hx; exact pair x false (.inl rfl) h2
  · subst hx
    simp only [List.append_eq_nil_iff] at h3
    exact pair x true (.inr rfl) h3.1.1
  · subst hx hy
    simp only [List.append_eq_nil_iff] at h3
    obtain ⟨_, _, m, rr, -, h4, -⟩ := pair x false (.inl rfl) h2
    obtain ⟨_, _, m', rr', -, h5, -⟩ := pair y true (.inr rfl) h3.1.1
    refine ⟨m, m', h4.manifest, h5.manifest, fun he => ?_⟩
    obtain ⟨id, hid, -⟩ := h4.run.invocation
    have := h3.1.2
    simp only [Option.bind_some, h4.manifest, h5.manifest] at this
    unfold invocationProblems at this
    rw [← he, hid] at this
    dsimp only at this
    rw [ite_eq_left rfl] at this
    cases this

/-! ### What is the same in every compile result

The reading takes most facts from the compile result of the creation state. That they hold of the others is what `pairProblems` checks; here it is said as a fact about the entries. -/

/-- 意味: `e` のキー `k` に値があれば、`e'` の同じキーに、同じ値があること。 -/
def Held (k : String) (e e' : Json) : Prop := ∀ v, e.get? k = some v → ∃ w, e'.get? k = some w ∧ v.same w = true

/-- 意味: 節 `sec` の要素 `e` のキーのうち、コンパイル結果の間で、違っても、または並びが違っても、成果物を使えないとはしないもの。`nodes` と `functions` のほかの節では、作成時刻だけである。 -/
def renderedKeys (sec : String) (e : Json) : List String :=
  if sec == "nodes" || sec == "functions" then
    ["created_at", "compiled_code", "compiled_path", "root_path", "extra_ctes", "config", "depends_on", "sources", "refs"] ++ if supportedNodeKind (kindOf e) then ["unrendered_config", "tags", "meta"] else []
  else ["created_at"]

theorem lookup_keep {k : String} {g : String × Json → String × Json} (h1 : ∀ kv, (g kv).1 = kv.1) (h2 : ∀ kv, kv.1 = k → g kv = kv) : ∀ l : List (String × Json), (l.map g).lookup k = l.lookup k
  | [] => rfl
  | kv :: l => by
    obtain ⟨a, v⟩ := kv
    by_cases h : a = k
    · rw [List.map_cons, h2 (a, v) h, List.lookup_cons, List.lookup_cons, beq_iff_eq.2 h.symm]
    · have h3 := h1 (a, v)
      have hb : (k == a) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
      rw [List.map_cons, show g (a, v) = (a, (g (a, v)).2) from Prod.ext h3 rfl, List.lookup_cons, List.lookup_cons, hb]
      exact lookup_keep h1 h2 l

theorem lookup_filter {k : String} {p : String → Bool} (h : p k = true) : ∀ l : List (String × Json), (l.filter fun kv => p kv.1).lookup k = l.lookup k
  | [] => rfl
  | (a, v) :: l => by
    by_cases e : a = k
    · subst e; rw [List.filter_cons_of_pos (by exact h), List.lookup_cons, List.lookup_cons, beq_self_eq_true]
    · have hb : (k == a) = false := beq_eq_false_iff_ne.2 fun e' => e e'.symm
      rw [List.lookup_cons, hb, List.filter_cons]
      split
      · rw [List.lookup_cons, hb]; exact lookup_filter h l
      · exact lookup_filter h l

theorem without_get {drop : List String} {k : String} (h : k ∉ drop) : ∀ e : Json, (e.without drop).get? k = e.get? k
  | .obj fs => lookup_filter (p := fun a => !drop.contains a) (by simpa using h) fs
  | .null | .bool _ | .num _ | .str _ | .arr _ => rfl

theorem compared_get {sec k : String} {e : Json} (h : k ∉ renderedKeys sec e) : (compared sec e).get? k = e.get? k := by
  unfold renderedKeys at h
  unfold compared
  split at h
  · rename_i hs
    rw [ite_eq_left hs]
    simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    have hd : k ∉ ["created_at", "compiled_code", "compiled_path", "root_path", "extra_ctes"] ++ (if supportedNodeKind (kindOf e) then ["config", "unrendered_config", "tags", "meta"] else []) := by
      split <;> rename_i hk <;> simp_all
    rw [← without_get hd e]
    unfold withoutRendering
    generalize e.without _ = a
    cases a with
    | obj fs =>
      show ((fs.map _).map _).lookup k = fs.lookup k
      rw [lookup_keep, lookup_keep]
      · intro kv; split <;> (try split) <;> rfl
      · rintro ⟨a, v⟩ rfl; simp [h6, h7]
      · intro kv; split <;> (try split) <;> rfl
      · rintro ⟨a, v⟩ rfl; simp [h7, h8, h9]
    | _ => rfl
  · rename_i hs
    rw [ite_eq_right hs]
    exact without_get h e

theorem held_of_same {a b : Json} (h : a.same b = true) (k : String) : Held k a b := by
  intro v hv
  cases a <;> cases b <;> simp only [Json.same, Bool.false_eq_true] at h
  case obj.obj fs gs =>
    rw [Bool.and_eq_true] at h
    exact sameFields_mem h.2 (mem_lookup hv)
  all_goals cases hv

theorem Usable.second {c : Compiled} {i f : Option Compiled} (h : Usable c i f) {x : Compiled} (hx : i = some x ∨ f = some x) :
    ∃ m rr m' rr', c.manifest = some m ∧ x.manifest = some m' ∧ SameProject m rr m' rr' := by
  rcases hx with hx | hx
  · obtain ⟨m, rr, m', rr', h1, h2, h3⟩ := h.incremental x hx; exact ⟨m, rr, m', rr', h1.manifest, h2.manifest, h3⟩
  · obtain ⟨m, rr, m', rr', h1, h2, h3⟩ := h.refresh x hx; exact ⟨m, rr, m', rr', h1.manifest, h2.manifest, h3⟩

/-- **What the reading takes from the compile result of the creation state holds of the others.** For a hook of the project these are its kind (`tags`), its place in the order (`index`) and its text before rendering;
for a macro its body; for a source everything but the time.

題名: 受け付けたどのコンパイル結果にも、作成の状態のものと同じ要素が、同じ依存先で在り、コンパイルのたびに決まるキーのほかは、同じ値を持つ

依存先と、対応していない種別の要素の設定は、並びと、展開で決まる部分を除いて比べたものが同じである（`compared`）。

述べていないこと: 作成の状態の要素に無いキーが、ほかのコンパイル結果の要素にも無いこと。無効にされた要素など、dbt が計算し、読み取りが使わない節（`derivedSections`）のこと。フックのコード、モデルの設定とコードのこと。それぞれの判定（`operationRuns`、`changedSettings`、`flagDependence`）による。

変数:
* `c` — 作成の状態のコンパイル結果
* `i`、`f` — 増分の状態のものと、全件更新のもの
* `x` — そのどちらか
* `m`、`m'` — `c` と `x` のマニフェスト
* `sec` — 節。例: `nodes`
* `id`、`e` — 作成の状態の要素の識別名と内容。例: `on-run-start` のフック
* `e'` — `x` の同じ要素
* `k` — キー。例: `index` -/
theorem same_facts {c : Compiled} {i f : Option Compiled} (h : Usable c i f) {x : Compiled} (hx : i = some x ∨ f = some x) :
    ∃ m m', c.manifest = some m ∧ x.manifest = some m' ∧ ∀ sec, sec ≠ "metadata" → sec ∉ derivedSections → ∀ id e, (id, e) ∈ entries m sec →
      ∃ e', (id, e') ∈ entries m' sec ∧ (∀ k, k ∉ renderedKeys sec e → k ∉ renderedKeys sec e' → Held k e e') ∧
        (∀ k ∈ ["depends_on", "config"], Held k (compared sec e) (compared sec e')) := by
  obtain ⟨m, rr, m', rr', h1, h2, h3⟩ := h.second hx
  refine ⟨m, m', h1, h2, fun sec hn hd id e he => ?_⟩
  obtain ⟨e', h4, h5, -⟩ := h3.within sec hn hd id e he
  refine ⟨e', h4, fun k hk hk' => ?_, fun k _ => held_of_same h5 k⟩
  have := held_of_same h5 k
  unfold Held at this ⊢
  rwa [compared_get hk, compared_get hk'] at this

end Dbt

/-! ## Dataform -/

namespace Dataform

/-- 意味: アクション `a` に `target` があり、その名前が、プロジェクトから書いてあること。 -/
def Named (a : Json) : Prop := ∃ t, a.get? "target" = some t ∧ (targetName t).isSome = true

/-- 意味: Dataform のコンパイル結果 `j` が使えること。

* `clean` — コンパイラは誤りを報告していない
* `named` — テーブル、操作、アサーション、宣言のどれにも、プロジェクトから書いた名前がある。実行する人の認証の情報から補う所は無い
* `waits` — テーブル、操作、アサーションの、書かれた依存先のどれにも、プロジェクトから書いた名前がある。名前が読めないために落ちる依存は無い -/
structure Usable (j : Json) : Prop where
  clean : ∀ g, j.get? "graphErrors" = some g → g.fields = []
  named : ∀ a ∈ entries j "tables" ++ entries j "operations" ++ entries j "assertions" ++ entries j "declarations", Named a
  waits : ∀ a ∈ entries j "tables" ++ entries j "operations" ++ entries j "assertions", ∀ ds, a.get? "dependencyTargets" = some ds →
    ∃ ts, ds.items? = some ts ∧ ∀ t ∈ ts, (targetName t).isSome = true

theorem shape_of {fs : List Field} {loc : String} {a : Json} (h : shapeProblems fs loc a = []) {f : Field} (hf : f ∈ fs) :
    (f.required = true → ∃ v, a.get? f.key = some v) ∧ ∀ v, a.get? f.key = some v → f.shape v = true := by
  have := List.flatMap_eq_nil_iff.1 h f hf
  cases hg : a.get? f.key with
  | none =>
    rw [hg] at this
    exact ⟨fun hr => by simp [hr] at this, fun _ h => nomatch h⟩
  | some v =>
    rw [hg] at this
    refine ⟨fun _ => ⟨v, rfl⟩, fun w hw => ?_⟩
    cases hw
    dsimp only at this
    split at this
    · assumption
    · cases this

/-- **What a Dataform reading without defects says of the compile result.**

題名: 使えない理由の無い Dataform の読み取りでは、コンパイラは誤りを報告しておらず、どのアクションの名前も、書かれたどの依存先の名前も、プロジェクトから書いてある

変数:
* `j` — コンパイル結果 -/
theorem read_usable {j : Json} (h : (read j).malformed = []) : Usable j := by
  have h : malformed j = [] := h
  unfold malformed at h
  split at h
  · cases h
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h1⟩, -⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have project : ∀ a ∈ entries j "tables" ++ entries j "operations" ++ entries j "assertions" ++ entries j "declarations",
      ∀ t ∈ (a.get? "target").toList ++ ((a.get? "dependencyTargets").bind Json.items?).getD [], nameWithoutProject t = none := by
    have : withoutProject j = [] := by
      unfold projectProblems at h6
      split at h6
      · assumption
      · cases h6
    exact fun a ha => List.filterMap_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 this a ha)
  have full : ∀ {t}, isTarget t = true → nameWithoutProject t = none → (targetName t).isSome = true := fun h1 h2 => by simpa [isTarget, h2] using h1
  have act : ∀ a ∈ entries j "tables" ++ entries j "operations" ++ entries j "assertions", ∃ l, actionProblems l a = [] := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact ⟨_, (h2 a ha).1.1⟩
      · exact ⟨_, (h3 a ha).1⟩
    · exact ⟨_, h4 a ha⟩
  have target : ∀ a ∈ entries j "tables" ++ entries j "operations" ++ entries j "assertions" ++ entries j "declarations", ∃ t, a.get? "target" = some t ∧ isTarget t = true := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨l, hl⟩ := act a ha
      obtain ⟨h7, h8⟩ := shape_of hl List.mem_cons_self
      obtain ⟨t, ht⟩ := h7 rfl
      exact ⟨t, ht, h8 t ht⟩
    · obtain ⟨h7, h8⟩ := shape_of (h5 a ha) List.mem_cons_self
      obtain ⟨t, ht⟩ := h7 rfl
      exact ⟨t, ht, h8 t ht⟩
  refine ⟨fun g hg => ?_, fun a ha => ?_, fun a ha ds hds => ?_⟩
  · rw [hg] at h1
    dsimp only at h1
    split at h1
    · exact List.isEmpty_iff.1 ‹_›
    · cases h1
  · obtain ⟨t, ht, hs⟩ := target a ha
    exact ⟨t, ht, full hs (project a ha t (by simp [ht]))⟩
  · obtain ⟨l, hl⟩ := act a ha
    have hs := (shape_of hl (List.mem_cons_of_mem _ List.mem_cons_self)).2 ds hds
    have hs : isTargets ds = true := hs
    unfold isTargets at hs
    split at hs
    · rename_i ts hts
      exact ⟨ts, hts, fun t ht => full (List.all_eq_true.1 hs t ht) (project a (List.mem_append_left _ ha) t (by simp [hds, hts, ht]))⟩
    · cases hs

end Dataform

/-! ## The artifacts that were handed over -/

/-- 意味: 読み取り `r` が、渡された成果物 `i` のうちの、使えるコンパイル結果から作ったものであること。Dataform の 1 つの文書か、dbt の 1 つから 3 つのコンパイル結果である。
dbt の 2 つ目と 3 つ目は、それぞれ `--compiled-incremental` と `--compiled-full-refresh` で渡したものである。 -/
inductive FromUsable (i : ReadInput) : Reading → Prop where
  | dataform {a : ArtifactIn} {f : FileIn} {j : Json} (ha : a ∈ i.artifacts) (ho : a.option = "compiled") (hf : a.files = [f]) (hj : f.json = some j)
      (h : Dataform.Usable j) : FromUsable i ((Dataform.read j).linked i.declared)
  | dbt {a : ArtifactIn} {inc fr : Option Dbt.Compiled} (ha : a ∈ i.artifacts) (ho : a.option = "compiled")
      (hi : ∀ x, inc = some x → ∃ b ∈ i.artifacts, b.option = "compiled-incremental" ∧ x = compiledOf b)
      (hf : ∀ x, fr = some x → ∃ b ∈ i.artifacts, b.option = "compiled-full-refresh" ∧ x = compiledOf b)
      (h : Dbt.Usable (compiledOf a) inc fr) : FromUsable i ((Dbt.read (compiledOf a) inc fr).linked i.declared)

/-- A compile result that was taken from a directory without a defect has both of its files. -/
theorem compiledOf_whole {a : ArtifactIn} (h : (compiledOf a).problems = []) : ∃ m rr, (compiledOf a).manifest = some m ∧ (compiledOf a).runResults = some rr := by
  have key : ∀ n (l : FileIn → String), (match a.files.find? (·.name == n) with
      | none => ["--" ++ a.option ++ ": " ++ n ++ " is missing"]
      | some f => if f.json.isSome then [] else [l f]) = [] → ∃ j, (a.files.find? (·.name == n)).bind (·.json) = some j := by
    intro n l h
    split at h
    · cases h
    · rename_i f hf
      split at h
      · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ‹_›
        exact ⟨j, by rw [hf]; exact hj⟩
      · cases h
  obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨m, hm⟩ := key _ _ h1
  obtain ⟨rr, hr⟩ := key _ _ h2
  exact ⟨m, rr, hm, hr⟩

/-- 題名: 成果物から見分けた読み取りに、使えない理由が無ければ、それは、渡された成果物の、使えるコンパイル結果から作ったものである

変数:
* `i` — 操作に渡されたもの
* `inc`、`fr` — 増分の状態のもの、全件更新のものを渡したと述べているかどうか
* `r` — 読み取り -/
theorem recognise_usable {i : ReadInput} {inc fr : Bool} {r : Reading} (h : recognise i inc fr = .ok r) (hm : r.malformed = []) : FromUsable i r := by
  unfold recognise at h
  have second : ∀ {want : Bool} {opt : String} {x : Option Dbt.Compiled}, (if want then
      match i.artifacts.find? (·.option == opt) with
      | none => Except.error ("--" ++ opt ++ ": no artifact was handed over")
      | some b =>
        if b.kind == "directory" then .ok (some (compiledOf b))
        else .error ("--" ++ opt ++ ": not a directory that can be read (" ++ b.kind ++
          (if b.detail == "" then "" else ": " ++ b.detail) ++ ")")
    else .ok none) = .ok x → ∀ y, x = some y → ∃ b ∈ i.artifacts, b.option = opt ∧ y = compiledOf b := by
    intro want opt x h y hy
    subst hy
    split at h
    · split at h
      · cases h
      · rename_i b hb
        split at h
        · cases h
          exact ⟨b, List.mem_of_find?_eq_some hb, beq_iff_eq.1 (List.find?_some (p := fun x : ArtifactIn => x.option == opt) hb), rfl⟩
        · cases h
    · cases h
  dsimp only at h
  split at h
  · cases h
  · rename_i a ha
    have hin := List.mem_of_find?_eq_some ha
    have ho : a.option = "compiled" := beq_iff_eq.1 (List.find?_some (p := fun a : ArtifactIn => a.option == "compiled") ha)
    split at h
    · split at h
      · rename_i f hf
        split at h
        · cases h
        · rename_i j hj
          split at h
          · cases h
            exact .dataform hin ho hf hj (Dataform.read_usable hm)
          · cases h
      · cases h
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
          · rename_i x y hx hy
            cases h
            have hi := second hx
            have hf := second hy
            refine .dbt hin ho hi hf (Dbt.read_usable (fun z hz hp => ?_) hm)
            rcases hz with rfl | hz | hz
            · exact compiledOf_whole hp
            · obtain ⟨b, -, -, rfl⟩ := hi z hz; exact compiledOf_whole hp
            · obtain ⟨b, -, -, rfl⟩ := hf z hz; exact compiledOf_whole hp
      · cases h

/-- **A delivered reading was made from usable compile results.**

題名: 操作 read が届けた読み取りは、渡された成果物の、使えるコンパイル結果から作ったものである

変数:
* `i` — 操作に渡されたもの
* `rep` — 読み取りの報告 -/
theorem delivered_usable {i : ReadInput} {rep : ReadReport} (h : (readAnswer i).outcome = .delivered) (hr : (readAnswer i).report = some rep) :
    FromUsable i rep.reading := by
  obtain ⟨inv, rep', -, -, hr', hrec, hj, -⟩ := read_delivered i ((read_exit_zero_iff i).2 h)
  rw [hr] at hr'
  cases hr'
  exact recognise_usable hrec (judge_delivered inv rep.reading hj).1

end Flowtract.Adapter

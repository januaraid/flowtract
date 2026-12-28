import Flowtract.Adapter.Read

/-!
# Flowtract.Adapter.DbtMacros — a macro that may replace a built-in one never refuses the artifacts

Owner decision (seventh directive): a macro of the project or of an installed package is
allowed, and one that by its name can take the place of a built-in macro is a warning, not
a refusal. `Dbt.macro_replacement_warned` states the warning. This module states the other
half: **adding such a macro to the compile results changes nothing of the reading but the
warnings** (`added_macro_only_warns`), so the judgement about every invocation is the same
with it and without it (`added_macro_same_judgement`).

The macro is added to every compile result of the run, as dbt lists the macros of the
project in each of them. What the statement assumes about the macro is what an entry of a
manifest of dbt is: its key is the identifier made of its package and its name, it belongs
to no built-in package, neither it nor its package is named `this`, `ref` or `source` (such a macro
changes what a hook sends, so the hooks that use the word are refused), its identifier is not in use, and its value is a JSON value without
a repeated key, so that it equals itself (`Json.same` compares the members by key; the
shell refuses a file with a repeated key).
-/

namespace Flowtract.Adapter.Dbt

open Flowtract Flowtract.Adapter Flowtract.Dependency

/-- The manifest with one more entry in its section `macros`.

意味: マニフェストの `macros` に、要素 `kv` を 1 つ足したもの。ほかは変えない。 -/
def addMacro (kv : String × Json) : Json → Json
  | .obj fs => .obj (fs.map fun f =>
      if f.1 = "macros" then
        (f.1, match f.2 with
          | .obj es => .obj (kv :: es)
          | j => j)
      else f)
  | j => j

/-- 意味: コンパイル結果の `manifest.json` の `macros` に、要素 `kv` を 1 つ足したもの。 -/
def Compiled.addMacro (kv : String × Json) (c : Compiled) : Compiled :=
  { c with manifest := c.manifest.map (Dbt.addMacro kv) }

/-- The manifest has a section `macros`, an object, in which the key `k` is not in use.

意味: マニフェストに `macros` の節（オブジェクト）があり、その中に、キー `k` の要素がまだ無いこと。 -/
def MacroFree (k : String) (m : Json) : Prop :=
  ∃ es, m.get? "macros" = some (.obj es) ∧ k ∉ es.map (·.1)

/-- What the added entry is assumed to be.

意味: 足すマクロ `kv` についての条件。キーが、その `package_name` と `name` から作った識別名であり、
組み込みのパッケージのマクロでなく、フックと本文の中の語 `this`、`ref`、`source`、`config` に取って代わらず、値（作成時刻を除く）がそれ自身と
等しいこと（同じキーが 2 度現れない値なら等しい）。 -/
structure ForeignMacro (kv : String × Json) : Prop where
  key : macroKeyOk kv = true
  foreign : isBuiltinMacro kv.2 = false
  apart : shadowedBy kv.2 = []
  plain : (kv.2.without ["created_at"]).same (kv.2.without ["created_at"]) = true

/-- A macro of the project that replaces a built-in one is such an entry. -/
example : ForeignMacro ("macro.shop.bigquery__get_merge_sql",
    .obj [("package_name", .str "shop"), ("name", .str "bigquery__get_merge_sql"),
      ("macro_sql", .str "select 1")]) where
  key := by decide +kernel
  foreign := by decide +kernel
  apart := by decide +kernel
  plain := by decide +kernel

theorem addMacro_get?_other (kv : String × Json) (m : Json) (k : String) (hk : k ≠ "macros") :
    (addMacro kv m).get? k = m.get? k := by
  cases m with
  | obj fs =>
    simp only [addMacro, Json.get?, Json.fields]
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      obtain ⟨a, v⟩ := f
      by_cases ha : a = "macros"
      · subst ha
        have : (k == "macros") = false := by simpa using hk
        simp [List.lookup_cons, this, ih]
      · simp only [List.map_cons, ha, ↓reduceIte, List.lookup_cons, ih]
  | null | bool | num | str | arr => rfl

theorem addMacro_get?_macros (kv : String × Json) (m : Json) (es : List (String × Json))
    (h : m.get? "macros" = some (.obj es)) :
    (addMacro kv m).get? "macros" = some (.obj (kv :: es)) := by
  cases m with
  | obj fs =>
    simp only [addMacro, Json.get?, Json.fields] at h ⊢
    induction fs with
    | nil => cases h
    | cons f fs ih =>
      obtain ⟨a, v⟩ := f
      by_cases ha : a = "macros"
      · subst ha
        simp at h
        subst h
        simp
      · have hb : ("macros" == a) = false := by simpa using fun e => ha e.symm
        simp only [List.lookup_cons, hb] at h
        simp only [List.map_cons, ha, ↓reduceIte, List.lookup_cons, hb]
        exact ih h
  | null | bool | num | str | arr => cases h

theorem addMacro_keys (kv : String × Json) (m : Json) : (addMacro kv m).keys = m.keys := by
  cases m with
  | obj fs =>
    simp only [addMacro, Json.keys, Json.fields, List.map_map]
    apply List.map_congr_left
    intro f _
    simp only [Function.comp]
    split <;> rfl
  | null | bool | num | str | arr => rfl

theorem addMacro_isObj (kv : String × Json) (m : Json) : (addMacro kv m).isObj = m.isObj := by
  cases m <;> rfl

theorem addMacro_entries (kv : String × Json) (m : Json) (sec : String) (h : sec ≠ "macros") :
    entries (addMacro kv m) sec = entries m sec := by
  simp [entries, addMacro_get?_other kv m sec h]

theorem addMacro_entries_macros (kv : String × Json) (m : Json) (h : MacroFree kv.1 m) :
    entries (addMacro kv m) "macros" = kv :: entries m "macros" := by
  obtain ⟨es, he, -⟩ := h
  simp [entries, addMacro_get?_macros kv m es he, he, Json.fields]

theorem addMacro_metadata (kv : String × Json) (m : Json) :
    metadata (addMacro kv m) = metadata m := by
  simp [metadata, addMacro_get?_other kv m "metadata" (by decide)]

theorem aux_ne_macros {sec : String} (h : sec ∈ auxSections) : sec ≠ "macros" := by
  revert h
  simp only [auxSections, List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

theorem addMacro_aux {β : Type} (kv : String × Json) (m : Json)
    (g : String → List (String × Json) → List β) :
    (auxSections.flatMap fun sec => g sec (entries (addMacro kv m) sec)) =
      auxSections.flatMap fun sec => g sec (entries m sec) := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro sec hs
  rw [addMacro_entries kv m sec (aux_ne_macros hs)]

theorem addMacro_macroProblems (kv : String × Json) (hkv : ForeignMacro kv) (m : Json)
    (hm : MacroFree kv.1 m) (label : String) :
    macroProblems label (addMacro kv m) = macroProblems label m := by
  simp only [macroProblems, addMacro_entries_macros kv m hm, List.filter_cons, hkv.key,
    List.any_cons, hkv.foreign]
  simp

theorem addMacro_topShape (kv : String × Json) (m : Json) (hm : MacroFree kv.1 m) (loc : String) :
    shapeProblems topFields loc (addMacro kv m) = shapeProblems topFields loc m := by
  obtain ⟨es, he, -⟩ := hm
  unfold shapeProblems
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro f hf
  by_cases hk : f.key = "macros"
  · have hs : f.shape = Json.isObj := by
      revert hk hf
      simp only [topFields, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl) hk <;> first | rfl | exact absurd hk (by decide)
    rw [hk, addMacro_get?_macros kv m es he, he, hs]
    rfl
  · rw [addMacro_get?_other kv m _ hk]

theorem addMacro_manifestProblems (kv : String × Json) (hkv : ForeignMacro kv) (m : Json)
    (hm : MacroFree kv.1 m) (label : String) :
    manifestProblems label (addMacro kv m) = manifestProblems label m := by
  unfold manifestProblems
  rw [addMacro_isObj, addMacro_metadata, addMacro_topShape kv m hm,
    addMacro_macroProblems kv hkv m hm, addMacro_entries kv m "nodes" (by decide),
    addMacro_entries kv m "sources" (by decide)]
  rw [addMacro_aux kv m fun sec es => es.flatMap fun kv =>
    (if idOf kv.2 = kv.1 then [] else
      [label ++ ": entry " ++ kv.1 ++ " of " ++ sec ++ " has another unique_id"]) ++
    shapeProblems [ { key := "depends_on", cls := .read, shape := isDependsOnOpt } ]
      (label ++ " " ++ sec ++ " " ++ kv.1) kv.2]

theorem addMacro_topClassify (kv : String × Json) (m : Json) :
    classify topFields "" (addMacro kv m) = classify topFields "" m := by
  cases m with
  | obj fs =>
    simp only [classify, addMacro, Json.fields, List.flatMap_map]
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro f _
    by_cases hf : f.1 = "macros"
    · obtain ⟨a, v⟩ := f
      cases hf
      have : ∀ v, classifyKey topFields "" "macros" v = [] := fun v => rfl
      simp [this]
    · simp [hf]
  | null | bool | num | str | arr => rfl

theorem addMacro_incrementalCode (kv : String × Json) (o : Option Json) (id : String) :
    incrementalCode (o.map (addMacro kv)) id = incrementalCode o id := by
  cases o with
  | none => rfl
  | some m => simp [incrementalCode, addMacro_get?_other kv m "nodes" (by decide)]

theorem addMacro_nodeNames (kv : String × Json) (m : Json) : nodeNames (addMacro kv m) = nodeNames m := by
  unfold nodeNames
  rw [addMacro_entries kv m "nodes" (by decide)]

theorem addMacro_idMap (kv : String × Json) (m : Json) : idMap (addMacro kv m) = idMap m := by
  unfold idMap
  rw [addMacro_nodeNames, addMacro_entries kv m "nodes" (by decide), addMacro_entries kv m "sources" (by decide),
    addMacro_aux kv m fun _ es => es.map fun kv => (idOf kv.2, idOf kv.2)]

theorem addMacro_otherEntry (kv : String × Json) (o : Option Json) (id : String) :
    otherEntry (o.map (addMacro kv)) id = otherEntry o id := by
  cases o with
  | none => rfl
  | some m => simp [otherEntry, addMacro_get?_other kv m "nodes" (by decide)]

theorem addMacro_modelNode (kv : String × Json) (ctx : Context)
    (inc fr : Option Json) (e : Json) :
    modelNode ctx (inc.map (addMacro kv)) (fr.map (addMacro kv)) e = modelNode ctx inc fr e := by
  have hk : nodeKind (inc.map (addMacro kv)) (fr.map (addMacro kv)) e = nodeKind inc fr e := by
    unfold nodeKind
    rw [Option.isNone_map, Option.isNone_map]
  have hs : statementOf (inc.map (addMacro kv)) e = statementOf inc e := by
    unfold statementOf
    rw [addMacro_otherEntry]
  have hi : incrementalOf ctx (inc.map (addMacro kv)) (fr.map (addMacro kv)) e =
      incrementalOf ctx inc fr e := by
    unfold incrementalOf
    rw [addMacro_incrementalCode, addMacro_incrementalCode, hs]
  have hf : flagDependence (inc.map (addMacro kv)) (fr.map (addMacro kv)) e =
      flagDependence inc fr e := by
    unfold flagDependence
    rw [Option.isNone_map, addMacro_incrementalCode, addMacro_incrementalCode, addMacro_otherEntry,
      addMacro_otherEntry]
  have ho : operationRuns (inc.map (addMacro kv)) (fr.map (addMacro kv)) e = operationRuns inc fr e := by
    unfold operationRuns renderingFor
    simp only [Option.isNone_map, addMacro_otherEntry]
  have hr : runsOf ctx (fr.map (addMacro kv)) e = runsOf ctx fr e := by
    unfold runsOf
    rw [addMacro_incrementalCode, addMacro_otherEntry]
  have hd : modelDeps ctx (inc.map (addMacro kv)) (fr.map (addMacro kv)) e = modelDeps ctx inc fr e := by
    unfold modelDeps namedSources
    rw [addMacro_incrementalCode, addMacro_incrementalCode]
  have hp : keptProblems ctx (inc.map (addMacro kv)) e = keptProblems ctx inc e := by
    unfold keptProblems replacedAlways
    simp only [addMacro_otherEntry]
  unfold modelNode sourceProblems
  rw [hp, hd, hk, hi, hf, hr, ho, addMacro_otherEntry, addMacro_otherEntry]

theorem addMacro_programAt (kv : String × Json) (ctx : Context) (inc fr : Option Json) (e : Json) (n : RawNode) :
    programAt ctx (inc.map (addMacro kv)) (fr.map (addMacro kv)) e n = programAt ctx inc fr e n := by
  unfold programAt programReasons
  rw [addMacro_otherEntry, addMacro_otherEntry]

theorem addMacro_snapshotNode (kv : String × Json) (ctx : Context) (inc fr : Option Json) (e : Json) :
    snapshotNode ctx (inc.map (addMacro kv)) (fr.map (addMacro kv)) e = snapshotNode ctx inc fr e := by
  have hf : flagDependence (inc.map (addMacro kv)) (fr.map (addMacro kv)) e = flagDependence inc fr e := by
    unfold flagDependence
    rw [Option.isNone_map, addMacro_incrementalCode, addMacro_incrementalCode, addMacro_otherEntry,
      addMacro_otherEntry]
  unfold snapshotNode snapshotUnsupported
  rw [hf]

theorem addMacro_entryNode (kv : String × Json) (ctx : Context) (inc fr : Option Json) (e : Json) :
    entryNode ctx (inc.map (addMacro kv)) (fr.map (addMacro kv)) e = entryNode ctx inc fr e := by
  unfold entryNode
  rw [addMacro_snapshotNode, addMacro_modelNode]

theorem addMacro_customAllowed (kv : String × Json) (m : Json) :
    customAllowed (addMacro kv m) = customAllowed m := by
  unfold customAllowed version
  rw [addMacro_metadata]

theorem addMacro_hookShadowsOf (kv : String × Json) (hkv : ForeignMacro kv) (m : Json) (hm : MacroFree kv.1 m) :
    hookShadowsOf (addMacro kv m) = hookShadowsOf m := by
  unfold hookShadowsOf
  rw [addMacro_entries_macros kv m hm]
  simp [hkv.foreign, hkv.apart]

theorem addMacro_targetValues (kv : String × Json) (m : Json) (r : Option Json) : targetValues (addMacro kv m) r = targetValues m r := by
  unfold targetValues targetProject targetSchema
  rw [addMacro_entries kv m "nodes" (by decide), addMacro_metadata]

theorem addMacro_contextOf (kv : String × Json) (hkv : ForeignMacro kv) (m : Json) (hm : MacroFree kv.1 m) (r : Option Json := none) :
    contextOf (addMacro kv m) r = contextOf m r := by
  unfold contextOf
  rw [addMacro_idMap, addMacro_nodeNames, addMacro_entries kv m "nodes" (by decide),
    addMacro_entries kv m "sources" (by decide), addMacro_customAllowed, addMacro_hookShadowsOf kv hkv m hm, addMacro_targetValues]

theorem addMacro_auxNode (kv : String × Json) (ctx : Context) (inc fr : Option Json) (sec : String) (e : Json) :
    auxNode ctx (inc.map (addMacro kv)) (fr.map (addMacro kv)) sec e = auxNode ctx inc fr sec e := by
  have h (o : Option Json) : functionVaries (o.map (addMacro kv)) e = functionVaries o e := by
    cases o with
    | none => rfl
    | some m => simp only [functionVaries, Option.map_some, Option.any_some, addMacro_entries kv m "functions" (by decide)]
  unfold auxNode
  rw [h, h]

theorem addMacro_nodes (kv : String × Json) (hkv : ForeignMacro kv) (m : Json) (hm : MacroFree kv.1 m)
    (inc fr : Option Json) (r : Option Json := none) :
    nodes (addMacro kv m) (inc.map (addMacro kv)) (fr.map (addMacro kv)) r = nodes m inc fr r := by
  unfold nodes
  simp only [addMacro_contextOf kv hkv m hm r, addMacro_entryNode, addMacro_programAt, addMacro_auxNode, addMacro_entries kv m "nodes" (by decide)]
  rw [addMacro_aux kv m fun sec es => es.map fun kv => auxNode (contextOf m r) inc fr sec kv.2]

theorem addMacro_writers (kv : String × Json) (hkv : ForeignMacro kv) (ms : List Json) (h : ∀ m ∈ ms, MacroFree kv.1 m) (r : Option Json := none) :
    writers (ms.map (addMacro kv)) r = writers ms r := by
  unfold writers
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.flatMap_cons, addMacro_contextOf kv hkv m (h m (by simp)) r, addMacro_entries kv m "nodes" (by decide), addMacro_entries kv m "functions" (by decide)]
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem sameFields_cons_right (x : String × Json) (a b : List (String × Json))
    (h : x.1 ∉ a.map (·.1)) : Json.sameFields a (x :: b) = Json.sameFields a b := by
  induction a with
  | nil => simp [Json.sameFields]
  | cons y ys ih =>
    obtain ⟨k, v⟩ := y
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hk : (k == x.1) = false := by simpa using fun e => h.1 e.symm
    have hl : List.lookup k (x :: b) = List.lookup k b := by
      obtain ⟨xk, xv⟩ := x
      simp only [List.lookup_cons, hk]
    rw [Json.sameFields, Json.sameFields, hl, ih h.2]

theorem addMacro_comparable (kv : String × Json) (hkv : ForeignMacro kv)
    (a b : List (String × Json)) (h : kv.1 ∉ a.map (·.1)) :
    (comparable "macros" (.obj (kv :: a))).same (comparable "macros" (.obj (kv :: b))) =
      (comparable "macros" (.obj a)).same (comparable "macros" (.obj b)) := by
  have h0 : derivedSections.contains "macros" = false := by decide
  have h1 : ("macros" == "nodes") = false := by decide
  have h2 : ("macros" == "functions") = false := by decide
  have hc : ∀ es : List (String × Json), comparable "macros" (.obj es) =
      .obj (es.map fun kv => (kv.1, kv.2.without ["created_at"])) := by
    intro es
    simp only [comparable, h0, h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  simp only [hc, List.map_cons,
    Json.same, Json.sameFields, List.lookup_cons, beq_self_eq_true, hkv.plain, Bool.true_and,
    List.length_cons]
  rw [sameFields_cons_right _ _ _ (by simpa [List.map_map, Function.comp_def] using h)]
  have hlen : ∀ n k : Nat, (n + 1 == k + 1) = (n == k) := by
    intro n k
    rw [Bool.eq_iff_iff]
    simp
  rw [hlen]

theorem addMacro_orderProblems (kv : String × Json) (what : String) (c i : Json) :
    orderProblems what (addMacro kv c) (addMacro kv i) = orderProblems what c i := by
  unfold orderProblems
  rw [addMacro_entries kv c "nodes" (by decide), addMacro_entries kv i "nodes" (by decide)]

theorem addMacro_pairProblems (kv : String × Json) (hkv : ForeignMacro kv)
    (what : String) (c i crr irr : Json) (hc : MacroFree kv.1 c) (hi : MacroFree kv.1 i) :
    pairProblems what (addMacro kv c) (addMacro kv i) crr irr =
      pairProblems what c i crr irr := by
  unfold pairProblems
  rw [addMacro_orderProblems kv what c i, addMacro_keys, addMacro_keys, addMacro_metadata,
    addMacro_metadata]
  obtain ⟨ec, hec, hfree⟩ := hc
  obtain ⟨ei, hei, -⟩ := hi
  congr 3
  congr 1
  apply List.filter_congr
  intro k _
  by_cases hk : k = "macros"
  · subst hk
    rw [addMacro_get?_macros kv c ec hec, addMacro_get?_macros kv i ei hei, hec, hei]
    simp only [Option.map_some, sameOpt, addMacro_comparable kv hkv ec ei hfree]
  · rw [addMacro_get?_other kv c k hk, addMacro_get?_other kv i k hk]

/-- Every manifest that was given is free for the key.

意味: 与えられたコンパイル結果 `c` に `manifest.json` があれば、その `macros` に、キー `k` の要素がまだ
無いこと。 -/
def Compiled.MacroFree (k : String) (c : Compiled) : Prop :=
  ∀ m, c.manifest = some m → Dbt.MacroFree k m

theorem addMacro_compiledProblems (kv : String × Json) (hkv : ForeignMacro kv) (flag : Bool)
    (c : Compiled) (hc : c.MacroFree kv.1) :
    compiledProblems flag (c.addMacro kv) = compiledProblems flag c := by
  unfold compiledProblems Compiled.addMacro
  cases h : c.manifest with
  | none => rfl
  | some m =>
    simp only [Option.map_some, addMacro_manifestProblems kv hkv m (hc m h), runProblems,
      textProblems, addMacro_metadata, addMacro_entries kv m "nodes" (by decide), addMacro_entries kv m "functions" (by decide)]

theorem addMacro_secondProblems (kv : String × Json) (hkv : ForeignMacro kv) (flag : Bool)
    (c x : Compiled) (hc : c.MacroFree kv.1) (hx : x.MacroFree kv.1) :
    secondProblems flag (c.addMacro kv) (x.addMacro kv) = secondProblems flag c x := by
  unfold secondProblems
  rw [addMacro_compiledProblems kv hkv flag x hx]
  unfold Compiled.addMacro
  cases h : c.manifest with
  | none => rfl
  | some m =>
    cases h' : x.manifest with
    | none => rfl
    | some m' =>
      simp only [Option.map_some, invocationProblems, addMacro_metadata]
      cases c.runResults <;> cases x.runResults <;>
        simp only [addMacro_pairProblems kv hkv x.label m m' _ _ (hc m h) (hx m' h')]

theorem addMacro_malformed (kv : String × Json) (hkv : ForeignMacro kv) (c : Compiled)
    (i f : Option Compiled) (hc : c.MacroFree kv.1) (hi : ∀ x, i = some x → x.MacroFree kv.1)
    (hf : ∀ x, f = some x → x.MacroFree kv.1) :
    malformed (c.addMacro kv) (i.map (·.addMacro kv)) (f.map (·.addMacro kv)) =
      malformed c i f := by
  have hinv : ∀ la lb a b, invocationProblems la lb (addMacro kv a) (addMacro kv b) =
      invocationProblems la lb a b := by
    intro la lb a b
    simp only [invocationProblems, addMacro_metadata]
  have hmiss : ∀ a b, refreshMissing (addMacro kv a) (addMacro kv b) = refreshMissing a b := by
    intro a b
    have : incrementalCode (some (addMacro kv b)) = incrementalCode (some b) :=
      funext fun id => addMacro_incrementalCode kv (some b) id
    simp only [refreshMissing, addMacro_entries kv a "nodes" (by decide), this]
  unfold malformed
  rw [addMacro_compiledProblems kv hkv false c hc]
  cases i with
  | none =>
    cases f with
    | none => rfl
    | some fc =>
      simp only [Option.map_some, Option.map_none, addMacro_secondProblems kv hkv true c fc hc (hf fc rfl)]
      unfold Compiled.addMacro
      cases c.manifest <;> cases fc.manifest <;> simp [hmiss]
  | some ic =>
    cases f with
    | none =>
      simp only [Option.map_some, Option.map_none, addMacro_secondProblems kv hkv false c ic hc (hi ic rfl)]
    | some fc =>
      simp only [Option.map_some, addMacro_secondProblems kv hkv false c ic hc (hi ic rfl),
        addMacro_secondProblems kv hkv true c fc hc (hf fc rfl)]
      obtain ⟨_, cm, _, _, _⟩ := c
      obtain ⟨_, im, _, _, _⟩ := ic
      obtain ⟨_, fm, _, _, _⟩ := fc
      unfold Compiled.addMacro
      cases cm <;> cases im <;> cases fm <;> simp [hmiss, hinv]

/-- 題名: 組み込み以外のパッケージのマクロを足しても、dbt の成果物の読み取り結果で変わるのは警告だけである

**Adding a macro of another package to the compile results changes nothing of the
reading but the warnings** — also with a name that can take the place of a
built-in macro (only `this`, `ref` and `source`, the words of a hook, are excepted): no reason to call the artifacts unusable, no reason to put them outside
the supported range, and no difference in a node, a source or their queries.

**組み込み以外のパッケージのマクロを、与えられたどのコンパイル結果のマニフェストに足しても、読み取り結果で
変わるのは警告だけである。** 組み込みのマクロに取って代わりうる名前でも同じで、成果物が「使えない」理由も、
対応範囲の外にある理由も増えず、ノード、ソース、クエリも変わらない。

変数:
* `kv` — 足すマクロ（識別名と値）。例: `macro.shop.bigquery__get_merge_sql`
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）
* `f` — 全件更新のコンパイル結果（あれば） -/
theorem added_macro_only_warns (kv : String × Json) (hkv : ForeignMacro kv) (c : Compiled)
    (i f : Option Compiled) (m : Json) (hm : c.manifest = some m) (hc : c.MacroFree kv.1)
    (hi : ∀ x, i = some x → x.MacroFree kv.1) (hf : ∀ x, f = some x → x.MacroFree kv.1) :
    { read (c.addMacro kv) (i.map (·.addMacro kv)) (f.map (·.addMacro kv)) with warnings := [] } =
      { read c i f with warnings := [] } := by
  have hbind : ∀ o : Option Compiled, (o.map (·.addMacro kv)).bind (·.manifest) =
      (o.bind (·.manifest)).map (addMacro kv) := by
    intro o
    cases o <;> rfl
  have hcode : ∀ o, incrementalCode (Option.map (addMacro kv) o) = incrementalCode o :=
    fun o => funext fun id => addMacro_incrementalCode kv o id
  have hn : entries (addMacro kv m) "nodes" = entries m "nodes" :=
    addMacro_entries kv m "nodes" (by decide)
  have hs : entries (addMacro kv m) "sources" = entries m "sources" :=
    addMacro_entries kv m "sources" (by decide)
  have hmal := addMacro_malformed kv hkv c i f hc hi hf
  have hmc : (c.addMacro kv).manifest = some (addMacro kv m) := by simp [Compiled.addMacro, hm]
  have hsrc : sources (addMacro kv m) = sources m := by
    unfold sources
    rw [addMacro_nodeNames, hs, hn]
  have hseeds : seedTables (addMacro kv m) = seedTables m := by
    unfold seedTables
    rw [hn]
  have hptr : pointers (addMacro kv m) (c.addMacro kv).runResults = pointers m c.runResults := by
    unfold pointers
    rw [hn]
    rfl
  have hver : version (addMacro kv m) = version m := by
    unfold version
    rw [addMacro_metadata]
  have huns : unsupported (addMacro kv m) = unsupported m := by
    unfold unsupported
    rw [addMacro_topClassify, addMacro_metadata]
  have hsb : ∀ o, sameBranches (addMacro kv m) (Option.map (addMacro kv) o) = sameBranches m o := by
    intro o
    unfold sameBranches
    rw [hn, hcode, Option.isSome_map]
  have hsr : ∀ o, sameRefresh (addMacro kv m) (Option.map (addMacro kv) o) = sameRefresh m o := by
    intro o
    unfold sameRefresh
    rw [hn, hcode, Option.isSome_map]
  have hnotes : ∀ a b, notes (addMacro kv m) (Option.map (addMacro kv) a)
      (Option.map (addMacro kv) b) = notes m a b := by
    intro a b
    unfold notes
    rw [hn, hsb, hsr, hver, Option.isNone_map, Option.isNone_map]
  have hw : writers (addMacro kv m :: ((Option.map (addMacro kv) (i.bind (·.manifest))).toList ++ (Option.map (addMacro kv) (f.bind (·.manifest))).toList)) c.runResults =
      writers (m :: ((i.bind (·.manifest)).toList ++ (f.bind (·.manifest)).toList)) c.runResults := by
    rw [← addMacro_writers kv hkv (m :: ((i.bind (·.manifest)).toList ++ (f.bind (·.manifest)).toList)) (r := c.runResults)]
    · simp only [List.map_cons, List.map_append]
      cases i.bind (·.manifest) <;> cases f.bind (·.manifest) <;> rfl
    · intro x hx
      simp only [List.mem_cons, List.mem_append, Option.mem_toList, Option.bind_eq_some_iff] at hx
      rcases hx with rfl | ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
      · exact hc _ hm
      · exact hi y hy x hxy
      · exact hf y hy x hxy
  have hoi : ∀ x, orderIn (addMacro kv x) = orderIn x := fun x => by unfold orderIn; rw [addMacro_entries kv x "nodes" (by decide)]
  have ho : order (addMacro kv m) ((Option.map (addMacro kv) (i.bind (·.manifest))).toList ++ (Option.map (addMacro kv) (f.bind (·.manifest))).toList) =
      order m ((i.bind (·.manifest)).toList ++ (f.bind (·.manifest)).toList) := by
    unfold order
    rw [hoi]
    cases i.bind (·.manifest) <;> cases f.bind (·.manifest) <;> simp [hoi]
  unfold read
  -- The name of the general statement, for this macro and this manifest.
  have addMacro_nodes := fun a b => addMacro_nodes kv hkv m (hc m hm) a b c.runResults
  have hrr : (c.addMacro kv).runResults = c.runResults := rfl
  rw [hmal, hbind, hbind, hmc, hm]
  simp only [Option.getD_some]
  rw [hrr] at hptr ⊢
  rw [addMacro_nodes, hw, ho, hsrc, hptr, hseeds, hver, addMacro_metadata, huns, hn, hsb, hnotes, addMacro_customAllowed,
    addMacro_aux kv m fun _ es => es.map fun kv => ({ name := idOf kv.2, id := kv.1, columns := none } : NodeInfo)]

/-- 題名: 組み込み以外のパッケージのマクロを足しても、成果物の読み取りの判定は、どの呼び出しでも変わらない

**The judgement about a reading is the same with the macro and without it**, for every
invocation: an artifact that is accepted is not refused because a macro that can take the
place of a built-in one is there (and one that is refused is not accepted for it).

**そのマクロがあってもなくても、読み取りの判定は、どの呼び出しについても同じである。** 受け付けられる
成果物が、組み込みのマクロに取って代わりうるマクロがあることだけを理由に断られることは無い。

変数:
* `inv` — コマンドの呼び出し。例: `read --framework dbt … --target shop.mart.valid_orders`
* `kv` — 足すマクロ（識別名と値）。例: `macro.shop.bigquery__get_merge_sql`
* `c` — 作成の状態のコンパイル結果。例: `--compiled` で指定したディレクトリの内容
* `i` — 増分の状態のコンパイル結果（あれば）
* `f` — 全件更新のコンパイル結果（あれば） -/
theorem added_macro_same_judgement (inv : Cli.Invocation) (kv : String × Json)
    (hkv : ForeignMacro kv) (c : Compiled)
    (i f : Option Compiled) (m : Json) (hm : c.manifest = some m) (hc : c.MacroFree kv.1)
    (hi : ∀ x, i = some x → x.MacroFree kv.1) (hf : ∀ x, f = some x → x.MacroFree kv.1) :
    judge inv (read (c.addMacro kv) (i.map (·.addMacro kv)) (f.map (·.addMacro kv))) =
      judge inv (read c i f) := by
  have h := added_macro_only_warns kv hkv c i f m hm hc hi hf
  have hj : ∀ r : Reading, judge inv { r with warnings := [] } = judge inv r := fun _ => rfl
  rw [← hj, h, hj]

end Flowtract.Adapter.Dbt

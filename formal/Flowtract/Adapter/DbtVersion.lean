import Flowtract.Adapter.Dbt

/-!
# Flowtract.Adapter.DbtVersion — the dbt version number alone refuses nothing

The compile results of dbt record the version of dbt in `metadata.dbt_version` of the manifest.
The theorem of this file is the one `Dataform.version_alone_accepted` is for Dataform: if the
compile results that were given (one, two or three) are usable, they stay usable, and what is
read from them stays the same, when every manifest names another version — the same one in all of
them, with a digit in it.
-/

namespace Flowtract.Adapter.Dbt

/-- 意味: オブジェクト `j` の、キー `k` の値を文字列 `v` にしたもの。ほかのキー、キーの並びは変えない。
キーが無ければ何も変わらない。 -/
def setText (j : Json) (k v : String) : Json :=
  match j with
  | .obj fs => .obj (fs.map fun kv => if kv.1 = k then (kv.1, .str v) else kv)
  | j => j

/-- 意味: マニフェストの `metadata.dbt_version` の値だけを `v` にしたもの。 -/
def withVersion (m : Json) (v : String) : Json :=
  match m with
  | .obj fs => .obj (fs.map fun kv =>
      if kv.1 = "metadata" then (kv.1, setText kv.2 "dbt_version" v) else kv)
  | j => j

/-- 意味: コンパイル結果の、マニフェストの dbt の版の値だけを `v` にしたもの。 -/
def Compiled.withVersion (c : Compiled) (v : String) : Compiled :=
  { c with manifest := c.manifest.map (Dbt.withVersion · v) }

private theorem lookup_map (fs : List (String × Json)) (g : Json → Json) (k0 k : String) :
    (fs.map fun kv => if kv.1 = k0 then (kv.1, g kv.2) else kv).lookup k =
      if k = k0 then (fs.lookup k).map g else fs.lookup k := by
  induction fs with
  | nil => simp
  | cons kv fs ih =>
    obtain ⟨a, x⟩ := kv
    simp only [List.map_cons, List.lookup_cons]
    by_cases ha : a = k0
    · subst ha
      by_cases hk : k = a
      · simp [hk]
      · have hb : (k == a) = false := by simpa using hk
        simp only [↓reduceIte, List.lookup_cons, hb, hk] at ih ⊢
        exact ih
    · simp only [ha, ↓reduceIte, List.lookup_cons]
      cases hb : k == a with
      | false => exact ih
      | true =>
        have hka : k = a := by simpa using hb
        have hk : k ≠ k0 := fun h => ha (hka ▸ h)
        simp [hk]

theorem setText_get (j : Json) (k0 v k : String) : (setText j k0 v).get? k =
    if k = k0 then (j.get? k).map fun _ => .str v else j.get? k := by
  cases j with
  | obj fs => exact lookup_map fs (fun _ => .str v) k0 k
  | _ => simp [setText, Json.get?, Json.fields]

theorem withVersion_get (m : Json) (v k : String) : (withVersion m v).get? k =
    if k = "metadata" then (m.get? k).map (setText · "dbt_version" v) else m.get? k := by
  cases m with
  | obj fs => exact lookup_map fs (setText · "dbt_version" v) "metadata" k
  | _ => simp [withVersion, Json.get?, Json.fields]

private theorem keys_set (fs : List (String × Json)) (g : Json → Json) (k0 : String) :
    (fs.map fun kv => if kv.1 = k0 then (kv.1, g kv.2) else kv).map (·.1) = fs.map (·.1) := by
  rw [List.map_map]
  refine List.map_congr_left fun kv _ => ?_
  simp only [Function.comp]; split <;> rfl

theorem withVersion_keys (m : Json) (v : String) : (withVersion m v).keys = m.keys := by
  cases m with
  | obj fs => exact keys_set fs (setText · "dbt_version" v) "metadata"
  | _ => rfl

theorem withVersion_entries (m : Json) (v k : String) (hk : k ≠ "metadata") :
    entries (withVersion m v) k = entries m k := by
  simp [entries, withVersion_get, hk]

theorem withVersion_metadata (m : Json) (v : String) :
    metadata (withVersion m v) = setText (metadata m) "dbt_version" v := by
  unfold metadata
  rw [withVersion_get]
  cases m.get? "metadata" <;> rfl

private theorem classify_set (t : List Field) (pre : String) (j : Json) (g : Json → Json)
    (k0 : String) (f : Field) (hf : findField t k0 = some f)
    (hc : ∀ ds, f.cls ≠ .feature ds) (j' : Json)
    (hj : j' = match j with
      | .obj fs => .obj (fs.map fun kv => if kv.1 = k0 then (kv.1, g kv.2) else kv)
      | x => x) : classify t pre j' = classify t pre j := by
  subst hj
  cases j with
  | obj fs =>
    simp only [classify, Json.fields, List.flatMap_map]
    refine congrArg (fs.flatMap ·) (funext fun kv => ?_)
    by_cases hk : kv.1 = k0
    · have hg : ∀ x, classifyKey t pre k0 x = [] := by
        intro x
        unfold classifyKey
        rw [hf]
        show (match f.cls with
          | .feature ds => if ds.any x.same then [] else [(pre ++ k0, x.render)]
          | _ => []) = []
        split
        · rename_i h; exact absurd h (hc _)
        · rfl
      simp [hk, hg]
    · simp [hk]
  | _ => rfl

theorem withVersion_classify (m : Json) (v : String) :
    classify topFields "" (withVersion m v) = classify topFields "" m :=
  classify_set topFields "" m (setText · "dbt_version" v) "metadata"
    { key := "metadata", cls := .read, shape := Json.isObj, required := true, record := true } rfl (by simp) _
    (by cases m <;> rfl)

private theorem metadata_classify (j : Json) (v : String) :
    classify metadataFields "metadata." (setText j "dbt_version" v) =
      classify metadataFields "metadata." j :=
  classify_set metadataFields "metadata." j (fun _ => .str v) "dbt_version"
    { key := "dbt_version", cls := .read, shape := isStr, required := true, record := true } rfl (by simp) _
    (by cases j <;> rfl)

private theorem set_getStr (j : Json) (v k : String) (hk : k ≠ "dbt_version") :
    (setText j "dbt_version" v).getStr? k = j.getStr? k := by
  simp [Json.getStr?, setText_get, hk]

private theorem shapes_set (t : List Field) (loc : String) (j j' : Json)
    (h : ∀ f ∈ t, (j'.get? f.key = j.get? f.key) ∨
      ((j'.get? f.key).isSome = (j.get? f.key).isSome ∧ ∀ x, j'.get? f.key = some x →
        ∀ y, j.get? f.key = some y → f.shape y = true → f.shape x = true))
    (hp : shapeProblems t loc j = []) : shapeProblems t loc j' = [] := by
  simp only [shapeProblems, List.flatMap_eq_nil_iff] at hp ⊢
  intro f hf
  have := hp f hf
  rcases h f hf with he | ⟨he, hx⟩
  · rw [he]; exact this
  · cases h1 : j.get? f.key with
    | none =>
      rw [h1] at he this
      cases h2 : j'.get? f.key with
      | none => exact this
      | some x => rw [h2] at he; cases he
    | some y =>
      rw [h1] at he this
      cases h2 : j'.get? f.key with
      | none => rw [h2] at he; cases he
      | some x =>
        have hy : f.shape y = true := by
          cases hs : f.shape y with
          | true => rfl
          | false => simp [hs] at this
        simp [hx x h2 y h1 hy]

private theorem setText_isObj (j : Json) (k v : String) : (setText j k v).isObj = j.isObj := by
  cases j <;> rfl

private theorem manifest_ok (label : String) (m : Json) (v : String) (hv : namesVersion v = true)
    (h : manifestProblems label m = []) : manifestProblems label (withVersion m v) = [] := by
  unfold manifestProblems at h ⊢
  have ha : ∀ sec ∈ auxSections, entries (withVersion m v) sec = entries m sec := by
    intro sec hs
    refine withVersion_entries m v sec ?_
    rintro rfl
    exact absurd hs (by decide)
  have hmac : macroProblems label (withVersion m v) = macroProblems label m := by
    unfold macroProblems
    rw [withVersion_entries m v "macros" (by decide)]
  have hob : m.isObj = true := by
    cases ho : m.isObj with
    | true => rfl
    | false => simp [ho] at h
  have hob' : (withVersion m v).isObj = true := by
    cases m <;> first | rfl | exact hob
  simp only [hob, hob', Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.append_eq_nil_iff] at h ⊢
  rw [withVersion_entries m v "nodes" (by decide), withVersion_entries m v "sources" (by decide),
    withVersion_metadata, hmac, set_getStr _ _ "dbt_schema_version" (by decide)]
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, h4⟩, h5⟩, h6⟩, h7⟩, ?_⟩
  · have hn : namesVersion (((metadata m).getStr? "dbt_version").getD "") = true := by
      cases hn : namesVersion (((metadata m).getStr? "dbt_version").getD "") with
      | true => rfl
      | false => simp [hn] at h1
    cases hg : (metadata m).get? "dbt_version" with
    | none => simp [Json.getStr?, hg, namesVersion] at hn
    | some x => simp [Json.getStr?, setText_get, hg, Json.str?, hv]
  · refine shapes_set _ _ m _ (fun f hf => ?_) h2
    rw [withVersion_get]
    by_cases hk : f.key = "metadata"
    · refine .inr ⟨by simp [hk], fun x hx y hy hs => ?_⟩
      rw [ite_eq_left hk, hy] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      subst hx
      have : f.shape = Json.isObj := by
        simp only [topFields, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hk (by decide)
      rw [this] at hs ⊢
      rw [setText_isObj]; exact hs
    · exact .inl (by rw [ite_eq_right hk])
  · refine shapes_set _ _ (metadata m) _ (fun f hf => ?_) h3
    rw [setText_get]
    by_cases hk : f.key = "dbt_version"
    · refine .inr ⟨by simp [hk], fun x hx y hy hs => ?_⟩
      rw [ite_eq_left hk, hy] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      subst hx
      have : f.shape = isStr := by
        simp only [metadataFields, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> first | rfl | exact absurd hk (by decide)
      rw [this]; rfl
    · exact .inl (by rw [ite_eq_right hk])
  · simp only [List.flatMap_eq_nil_iff] at h8 ⊢
    intro sec hs
    rw [ha sec hs]
    exact h8 sec hs

private theorem run_eq (label : String) (b : Bool) (m rr : Json) (v : String) :
    runProblems label b (withVersion m v) rr = runProblems label b m rr := by
  unfold runProblems
  rw [withVersion_metadata, set_getStr _ _ _ (by decide)]

private theorem text_eq (label : String) (m : Json) (v : String) (ts) :
    textProblems label (withVersion m v) ts = textProblems label m ts := by
  unfold textProblems
  rw [withVersion_entries m v "nodes" (by decide)]

private theorem order_eq (what : String) (c i : Json) (v : String) :
    orderProblems what (withVersion c v) (withVersion i v) = orderProblems what c i := by
  unfold orderProblems
  rw [withVersion_entries c v "nodes" (by decide), withVersion_entries i v "nodes" (by decide),
    withVersion_keys]
  congr 2
  refine List.filter_congr fun k hk => ?_
  have hk' : k ≠ "metadata" := by simpa using (List.mem_filter.1 hk).2
  rw [withVersion_get, withVersion_get, ite_eq_right hk', ite_eq_right hk']

private theorem pair_ok (b : Bool) (what : String) (c i crr irr : Json) (v : String)
    (h : pairProblems b what c i crr irr = []) :
    pairProblems b what (withVersion c v) (withVersion i v) crr irr = [] := by
  unfold pairProblems at h ⊢
  simp only [List.append_eq_nil_iff] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, h4⟩
  · rw [order_eq]; exact h1
  · rw [withVersion_keys, withVersion_keys]
    rw [← h2]
    congr 1
    refine List.filter_congr fun k hk => ?_
    have hk' : k ≠ "metadata" := by simpa using (List.mem_filter.1 hk).2
    rw [withVersion_get, withVersion_get, ite_eq_right hk', ite_eq_right hk']
  · simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.not_eq_false] at h3 ⊢
    intro k hk
    have := h3 k hk
    rw [withVersion_metadata, withVersion_metadata, setText_get, setText_get]
    by_cases hv : k = "dbt_version"
    · rw [ite_eq_left hv, ite_eq_left hv]
      revert this
      cases (metadata c).get? k <;> cases (metadata i).get? k <;> simp [sameOpt, Json.same]
    · rw [ite_eq_right hv, ite_eq_right hv]; exact this

private theorem compiled_ok (b : Bool) (c : Compiled) (v : String) (hv : namesVersion v = true)
    (h : compiledProblems b c = []) : compiledProblems b (c.withVersion v) = [] := by
  unfold compiledProblems at h ⊢
  unfold Compiled.withVersion
  cases hm : c.manifest with
  | none => simpa [hm] using h
  | some m =>
    simp only [hm, Option.map_some, List.append_eq_nil_iff, text_eq] at h ⊢
    refine ⟨h.1, ⟨manifest_ok _ _ _ hv h.2.1.1, ?_⟩, h.2.2⟩
    have := h.2.1.2
    cases hr : c.runResults with
    | none => rfl
    | some rr => simp only [hr, run_eq] at this ⊢; exact this

private theorem invocation_eq (la lb : String) (a b : Json) (v : String) :
    invocationProblems la lb (withVersion a v) (withVersion b v) = invocationProblems la lb a b := by
  unfold invocationProblems
  rw [withVersion_metadata, withVersion_metadata, set_getStr _ _ _ (by decide),
    set_getStr _ _ _ (by decide)]

private theorem second_ok (b : Bool) (c x : Compiled) (v : String) (hv : namesVersion v = true)
    (h : secondProblems b c x = []) : secondProblems b (c.withVersion v) (x.withVersion v) = [] := by
  unfold secondProblems at h ⊢
  simp only [List.append_eq_nil_iff] at h ⊢
  refine ⟨⟨?_, compiled_ok b x v hv h.1.2⟩, ?_⟩
  · have h1 := h.1.1
    simp only [Compiled.withVersion]
    cases h3 : c.manifest <;> cases h4 : x.manifest <;> simp only [h3, h4] at h1 <;>
      simp only [Option.map_none, Option.map_some, invocation_eq]
    exact h1
  · have h1 := h.2
    simp only [Compiled.withVersion]
    cases h3 : c.manifest <;> cases h4 : x.manifest <;> cases h5 : c.runResults <;>
      cases h6 : x.runResults <;> simp only [h3, h4, h5, h6] at h1 <;>
      simp only [Option.map_none, Option.map_some]
    exact pair_ok _ _ _ _ _ _ _ h1

private theorem incremental_eq (x : Option Json) (v id : String) :
    incrementalCode (x.map (withVersion · v)) id = incrementalCode x id := by
  cases x with
  | none => rfl
  | some m =>
    simp only [incrementalCode, Option.map_some, Option.bind_some]
    rw [withVersion_get, ite_eq_right (by decide)]

private theorem other_eq (x : Option Json) (v id : String) :
    otherEntry (x.map (withVersion · v)) id = otherEntry x id := by
  cases x with
  | none => rfl
  | some m =>
    simp only [otherEntry, Option.map_some, Option.bind_some]
    rw [withVersion_get, ite_eq_right (by decide)]

private theorem node_eq (ctx : Context) (inc fr : Option Json) (v : String) (e : Json) :
    modelNode ctx (inc.map (withVersion · v)) (fr.map (withVersion · v)) e =
      modelNode ctx inc fr e := by
  have h1 : (inc.map (withVersion · v)).isNone = inc.isNone := by cases inc <;> rfl
  have h2 : (fr.map (withVersion · v)).isNone = fr.isNone := by cases fr <;> rfl
  have hk : nodeKind (inc.map (withVersion · v)) (fr.map (withVersion · v)) e = nodeKind inc fr e := by
    unfold nodeKind; rw [h1, h2]
  have hs : statementOf (inc.map (withVersion · v)) e = statementOf inc e := by
    unfold statementOf; rw [other_eq]
  have hi : incrementalOf (inc.map (withVersion · v)) (fr.map (withVersion · v)) e =
      incrementalOf inc fr e := by
    unfold incrementalOf; rw [incremental_eq, incremental_eq, hs]
  have hf : flagDependence (inc.map (withVersion · v)) (fr.map (withVersion · v)) e =
      flagDependence inc fr e := by
    unfold flagDependence; rw [h2, incremental_eq, incremental_eq, other_eq, other_eq]
  have hr : runsOf (fr.map (withVersion · v)) e = runsOf fr e := by
    unfold runsOf; rw [incremental_eq, other_eq]
  have hd : modelDeps ctx (inc.map (withVersion · v)) (fr.map (withVersion · v)) e = modelDeps ctx inc fr e := by
    unfold modelDeps namedSources
    rw [incremental_eq, incremental_eq]
  unfold modelNode sourceProblems
  rw [hd, hk, hi, hf, hr, other_eq, other_eq]

/-- 意味: モデルの設定と列の記述に、規則の知らないキーが無いこと。

例: 設定 `my_key` を持つモデルでは成り立たない。 -/
def KeysKnown (e : Json) : Prop :=
  (∀ k ∈ (configOf e).keys, (findField (configFields (kindOf e)) k).isSome) ∧
    ∀ kv ∈ columnEntries e, ∀ k ∈ kv.2.keys, (findField columnFields k).isSome

private theorem withCustom_known (custom : Bool) (table : List Field) (obj : Json)
    (h : ∀ k ∈ obj.keys, (findField table k).isSome) : withCustom custom table obj = table := by
  have : (obj.keys.filter fun k => (findField table k).isNone) = [] := by
    refine List.filter_eq_nil_iff.2 fun k hk => ?_
    have := h k hk
    cases hf : findField table k with
    | none => rw [hf] at this; cases this
    | some f => simp
  unfold withCustom
  rw [this]
  split <;> simp

private theorem custom_eq (ctx : Context) (b : Bool) (inc fr : Option Json) (e : Json) (h : KeysKnown e) :
    modelNode { ctx with custom := b } inc fr e = modelNode ctx inc fr e := by
  have h1 : configTable b e = configTable ctx.custom e := by
    unfold configTable; rw [withCustom_known _ _ _ h.1, withCustom_known _ _ _ h.1]
  have h2 : nestedUnsupported b e = nestedUnsupported ctx.custom e := by
    unfold nestedUnsupported nestedObjects
    rw [List.map_congr_left (g := fun kv : String × Json =>
      (withCustom ctx.custom columnFields kv.2, "columns." ++ kv.1, kv.2)) fun kv hkv => by
        rw [withCustom_known _ _ _ (h.2 kv hkv), withCustom_known _ _ _ (h.2 kv hkv)]]
  unfold modelNode
  simp only [h1, h2]
  rfl

private theorem flatMap_congr {α β : Type} {l : List α} {p q : α → List β}
    (h : ∀ a ∈ l, p a = q a) : l.flatMap p = l.flatMap q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem refresh_eq (c f : Json) (v : String) :
    refreshMissing (withVersion c v) (withVersion f v) = refreshMissing c f := by
  unfold refreshMissing
  rw [withVersion_entries c v "nodes" (by decide)]
  have : ∀ id, incrementalCode (some (withVersion f v)) id = incrementalCode (some f) id :=
    incremental_eq (some f) v
  simp only [this]

private theorem malformed_ok (c : Compiled) (i f : Option Compiled) (v : String)
    (hv : namesVersion v = true) (h : malformed c i f = []) :
    malformed (c.withVersion v) (i.map (·.withVersion v)) (f.map (·.withVersion v)) = [] := by
  unfold malformed at h ⊢
  simp only [List.append_eq_nil_iff] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨compiled_ok false c v hv h1, ?_⟩, ?_⟩
  · cases i with
    | none => rfl
    | some ic => exact second_ok false c ic v hv h2
  · cases f with
    | none => rfl
    | some fc =>
      simp only [Option.map_some, List.append_eq_nil_iff] at h3 ⊢
      refine ⟨⟨second_ok true c fc v hv h3.1.1, ?_⟩, ?_⟩
      · have h4 := h3.1.2
        cases i with
        | none => rfl
        | some ic =>
          simp only [Compiled.withVersion, Option.map_some] at h4 ⊢
          cases h5 : ic.manifest <;> cases h6 : fc.manifest <;>
            simp only [Option.bind_some, h5, h6] at h4 <;>
            simp only [Option.bind_some, Option.map_none, Option.map_some, invocation_eq]
          exact h4
      · have h4 := h3.2
        simp only [Compiled.withVersion]
        cases h5 : c.manifest <;> cases h6 : fc.manifest <;> simp only [h5, h6] at h4 <;>
          simp only [Option.map_none, Option.map_some, refresh_eq]
        exact h4

/-- 題名: 受け付けられる dbt のコンパイル結果は、dbt の版の値だけを、数字を含むほかの同じ値に変えても、同じ内容として受け付けられる

**使えない理由の無いコンパイル結果（1 つから 3 つ）の、マニフェストに書かれた dbt の版の値を、どれも、
数字を含むほかの同じ値に変えても、使えない理由は無いままで、成果物の全体について対応範囲外のものも、
読み取ったノードとソースも変わらない。** モデルの設定と列の記述に、規則の知らないキーが無いことを条件とする
（知らないキーを受け入れるのは、確かめた版だけである。`customAllowed`）。版の番号の値だけを理由に拒否することは無い。版が確かめた
ものでなければ、警告が付く（`unconfirmed_version_warned`）。

変数:
* `c` — 作成の状態のコンパイル結果。例: 版が `1.12.8` のもの
* `i` — 増分の状態のコンパイル結果（無ければ「なし」）
* `f` — 明示の全件更新のコンパイル結果（無ければ「なし」）
* `v` — 別の版の値。例: `1.13.0`
* `kv` — 作成の状態のマニフェストの、ノードの識別名と値。例: モデル `orders_current` -/
theorem version_alone_accepted (c : Compiled) (i f : Option Compiled) (v : String)
    (hv : namesVersion v = true)
    (hk : ∀ kv ∈ entries (c.manifest.getD (.obj [])) "nodes", KeysKnown kv.2)
    (h : (read c i f).malformed = []) :
    (read (c.withVersion v) (i.map (·.withVersion v)) (f.map (·.withVersion v))).malformed = [] ∧
      (read (c.withVersion v) (i.map (·.withVersion v)) (f.map (·.withVersion v))).unsupported =
        (read c i f).unsupported ∧
      (read (c.withVersion v) (i.map (·.withVersion v)) (f.map (·.withVersion v))).extraction.content =
        (read c i f).extraction.content := by
  have hm : (c.withVersion v).manifest.getD (.obj []) = withVersion (c.manifest.getD (.obj [])) v := by
    simp only [Compiled.withVersion]; cases c.manifest <;> rfl
  have hman : ∀ x : Option Compiled, (x.map (·.withVersion v)).bind (·.manifest) =
      (x.bind (·.manifest)).map (withVersion · v) := by
    intro x; cases x <;> rfl
  refine ⟨malformed_ok c i f v hv h, ?_, ?_⟩
  · simp only [read, hm, unsupported, withVersion_classify, withVersion_metadata, metadata_classify]
  · simp only [read, hm, hman]
    revert hk
    generalize c.manifest.getD (.obj []) = m
    intro hk
    have ha : ∀ sec ∈ auxSections, entries (withVersion m v) sec = entries m sec := by
      intro sec hs
      refine withVersion_entries m v sec ?_
      rintro rfl
      exact absurd hs (by decide)
    have hn : (nodes (withVersion m v) ((i.bind (·.manifest)).map (withVersion · v))
        ((f.bind (·.manifest)).map (withVersion · v))) =
        nodes m (i.bind (·.manifest)) (f.bind (·.manifest)) := by
      have hid : idMap (withVersion m v) = idMap m := by
        unfold idMap
        rw [withVersion_entries m v "nodes" (by decide), withVersion_entries m v "sources" (by decide),
          flatMap_congr fun sec hs => by rw [ha sec hs]]
      have hctx : contextOf (withVersion m v) = { contextOf m with custom := customAllowed (withVersion m v) } := by
        unfold contextOf
        rw [hid, withVersion_entries m v "nodes" (by decide), withVersion_entries m v "sources" (by decide)]
      unfold nodes
      rw [hctx, withVersion_entries m v "nodes" (by decide)]
      dsimp only
      congr 1
      · refine List.map_congr_left fun kv hkv => ?_
        rw [node_eq]
        exact custom_eq (contextOf m) _ _ _ kv.2 (hk kv hkv)
      · exact flatMap_congr fun sec hs => by rw [ha sec hs]; rfl
    rw [hn]
    simp only [sources, withVersion_entries m v "sources" (by decide)]

end Flowtract.Adapter.Dbt

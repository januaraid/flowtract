import Flowtract.Whole.SentDbtCreation

/-!
# Flowtract.Whole.SentDbtSnapshot — the entry of a snapshot, read twice, and its runs

`Settings.ofEntry` reads the entry with the rules of dbt, `Adapter.Dbt.snapshotRead` with those of Flowtract. This module proves that both say the same of a snapshot, and puts it together with the texts (`SameSnapshot.jobs_written`): the run that updates the table sends the jobs of the definition.
-/

namespace Flowtract.Whole.Dbt

open Adapter (Json RawNode Piece SnapshotUpdate SnapshotStrategy SnapshotKey HardDeletes)

theorem bind_right {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem setting_value (e : Json) (k : String) : setting e k = (Adapter.Dbt.configValue k e |> fun v => if v.isNull then none else some v) := by
  rw [setting_config]
  unfold Adapter.Dbt.configValue
  cases (Adapter.Dbt.configOf e).get? k with
  | none => rfl
  | some v => cases h : v.isNull <;> simp [Option.filter, h]

/-- 意味: Flowtract の読んだ設定の式 `s` と、値が `v` の設定が、同じ文字列を述べること。空の文字列は、書かれていないのと同じ。 -/
theorem text_read {place : String} {v : Json} {x : Option String} (h : Adapter.Dbt.snapshotText place v = .ok x) :
    (v = .null ∧ x = none) ∨ (v = .str "" ∧ x = none) ∨ ∃ s, v = .str s ∧ s ≠ "" ∧ x = some s := by
  unfold Adapter.Dbt.snapshotText at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · rename_i s
    split at h
    · rename_i hs; cases h; exact .inr (.inl ⟨by simpa using hs, rfl⟩)
    · rename_i hs
      split at h
      · cases h
      · cases h; exact .inr (.inr ⟨s, rfl, by simpa using hs, rfl⟩)
  · cases h

theorem textSetting_read {e : Json} {k place : String} {x y : Option String} (h : Adapter.Dbt.snapshotText place (Adapter.Dbt.configValue k e) = .ok x) (h' : textSetting e k = .ok y) : x = y := by
  unfold textSetting at h'
  rw [setting_value] at h'
  rcases text_read h with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ | ⟨s, hv, hs, rfl⟩ <;> rw [hv] at h' <;> simp [Json.isNull] at h'
  · exact h'
  · exact h'
  · simpa [hs] using h'

theorem hard_read {e : Json} {x : HardDeletes} (h : Adapter.Dbt.hardDeletesOf e = .ok x) :
    removing e = .ok (match x with | .ignore => "ignore" | .invalidate => "invalidate" | .newRecord => "new_record") := by
  unfold removing
  rw [setting_value, setting_value]
  unfold Adapter.Dbt.hardDeletesOf at h
  split at h <;> first | (cases h; done) | skip
  all_goals (rename_i h1 h2; cases h; rw [h1, h2]; rfl)

theorem plain_same (s : String) : plainColumn s = Adapter.Dbt.plainName s := by unfold plainColumn Adapter.Dbt.plainName; rfl

theorem checked_plain {s n : String} (hp : Adapter.Dbt.plainName s = true) (h : Adapter.Dbt.checkedName? s = some n) : n = s := by
  have hb : ∀ c, (c.isAlphanum || c == '_') = true → c.isWhitespace = false ∧ c ≠ '`' := by
    intro c hc
    constructor
    · cases hw : c.isWhitespace with
      | false => rfl
      | true =>
        simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with ((rfl | rfl) | rfl) | rfl <;> revert hc <;> decide
    · rintro rfl; revert hc; decide
  have hall : ∀ c ∈ s.toList, (c.isAlphanum || c == '_') = true := by
    unfold Adapter.Dbt.plainName at hp
    cases hs : s.toList with
    | nil => simp
    | cons c r =>
      rw [hs] at hp
      simp only [Bool.and_eq_true, List.all_eq_true] at hp
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · have := hp.1; simp only [Bool.or_eq_true] at this ⊢
        rcases this with h | h
        · exact .inl (by simp [Char.isAlphanum, h])
        · exact .inr h
      · exact hp.2 x hx
  have keep : ∀ l : List Char, (∀ c ∈ l, (c.isAlphanum || c == '_') = true) → l.dropWhile Char.isWhitespace = l := by
    intro l hl
    cases l with
    | nil => rfl
    | cons c r => simp [List.dropWhile, (hb c (hl c (by simp))).1]
  unfold Adapter.Dbt.checkedName? at h
  rw [keep _ hall, keep s.toList.reverse (fun c hc => hall c (List.mem_reverse.1 hc))] at h
  split at h
  · rename_i r hr
    have : '`' ∈ s.toList := List.mem_reverse.1 (hr ▸ by simp)
    exact absurd rfl (hb _ (hall _ this)).2
  · simp only [List.reverse_reverse, String.ofList_toList] at h
    split at h
    · cases h; rfl
    · cases h

theorem mapM_same {f : String → Option String} : ∀ {l r : List String}, l.mapM f = some r → (∀ s ∈ l, ∀ n, f s = some n → n = s) → r = l
  | [], r, h, _ => by simp at h; exact h.symm ▸ rfl
  | a :: l, r, h, hf => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, xs, hxs, rfl⟩ := h
    rw [hf a (by simp) x hx, mapM_same hxs fun s hs => hf s (by simp [hs])]

theorem names_plain {l names : List String} (h : Adapter.Dbt.checkedNames? l = some names) (hp : l.all plainColumn = true) : names = l := by
  unfold Adapter.Dbt.checkedNames? at h
  have h := (Option.filter_eq_some_iff.1 h).1
  refine mapM_same h fun s hs n hn => checked_plain ?_ hn
  rw [← plain_same]; exact List.all_eq_true.1 hp s hs

theorem key_same {e : Json} {k : SnapshotKey} {keys : List String} (h : Adapter.Dbt.snapshotKeyOf e = .ok k) (h' : oneOrMore e "unique_key" = .ok keys) :
    (k = .listed keys ∧ ((setting e "unique_key").bind Json.items?).isSome = true ∧ keys ≠ []) ∨ (∃ x, k = .one x ∧ keys = [x] ∧ ((setting e "unique_key").bind Json.items?).isSome = false) := by
  have texts : ∀ (vs : List Json) (es : List (Option String)), vs.mapM (fun v => Adapter.Dbt.snapshotText "an element of config.unique_key" v) = .ok es → es.contains none = false →
      vs.mapM Json.str? = some (es.filterMap id) := by
    intro vs
    induction vs with
    | nil => intro es h _; cases h; rfl
    | cons v vs ih =>
      intro es h hn
      rw [List.mapM_cons] at h
      obtain ⟨a, ha, h⟩ := bind_right h
      obtain ⟨as, has, h⟩ := bind_right h
      cases h
      simp only [List.contains_cons, Bool.or_eq_false_iff] at hn
      rcases text_read ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨s, rfl, _, rfl⟩
      · simp at hn
      · simp at hn
      · simp [List.mapM_cons, Json.str?, ih as has hn.2]
  unfold Adapter.Dbt.snapshotKeyOf at h
  unfold oneOrMore listSetting at h'
  rw [setting_value] at h' ⊢
  split at h
  · rename_i vs hv
    obtain ⟨es, he, h⟩ := bind_right h
    split at h
    · cases h
    · rename_i hc
      cases h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      have ht := texts vs es he hc.2
      rw [hv] at h' ⊢
      simp only [Json.isNull, Bool.false_eq_true, ite_false, Json.strs?, Json.items?, Option.bind_some, ht] at h'
      cases h'
      refine .inl ⟨rfl, rfl, ?_⟩
      cases es with
      | nil => simp at hc
      | cons a l => cases a with
        | none => simp at hc
        | some x => simp
  · obtain ⟨x, hx, h⟩ := bind_right h
    cases x with
    | none => cases h
    | some x =>
      cases h
      rcases text_read hx with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨s, hv, _, h0⟩
      · cases h0
      · cases h0
      · cases h0
        rw [hv] at h' ⊢
        cases h'
        exact .inr ⟨x, rfl, rfl, rfl⟩

theorem name_same {e : Json} {n : Adapter.SnapshotNames} (h : Adapter.Dbt.snapshotNamesOf e = .ok n) :
    let named (k : String) : String := ((((setting e "snapshot_meta_column_names").getD .null).getStr? k).filter (!·.isEmpty)).getD k
    n = ⟨named "dbt_valid_from", named "dbt_valid_to", named "dbt_scd_id", named "dbt_updated_at", named "dbt_is_deleted"⟩ := by
  have hv : (setting e "snapshot_meta_column_names").getD .null = Adapter.Dbt.configValue "snapshot_meta_column_names" e := by
    rw [setting_value]
    cases h : (Adapter.Dbt.configValue "snapshot_meta_column_names" e).isNull with
    | false => simp [h]
    | true => cases hx : Adapter.Dbt.configValue "snapshot_meta_column_names" e <;> simp_all [Json.isNull]
  simp only [hv]
  have one : ∀ {k x : String}, (match ((Adapter.Dbt.configValue "snapshot_meta_column_names" e).get? k).getD .null with
      | .null => some k
      | .str s => if Adapter.Dbt.plainName s then some s else none
      | _ => none) = some x → x = (((Adapter.Dbt.configValue "snapshot_meta_column_names" e).getStr? k).filter (!·.isEmpty)).getD k := by
    intro k x hx
    unfold Json.getStr?
    cases hg : (Adapter.Dbt.configValue "snapshot_meta_column_names" e).get? k with
    | none => rw [hg] at hx; cases hx; rfl
    | some y =>
      rw [hg] at hx
      cases y <;> simp only [Option.getD_some] at hx <;> first | (cases hx; done) | skip
      · cases hx; rfl
      · rename_i t
        split at hx
        · rename_i ht
          cases hx
          have : x.isEmpty = false := by
            cases he : x.isEmpty with
            | false => rfl
            | true => have : x = "" := by simpa using he
                      subst this; revert ht; decide
          simp [Json.str?, Option.filter, this]
        · cases hx
  unfold Adapter.Dbt.snapshotNamesOf at h
  simp only at h
  split at h
  · cases h
  · split at h
    · rename_i hm
      split at h
      · cases h
        simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
        obtain ⟨a1, h1, _, ⟨a2, h2, _, ⟨a3, h3, _, ⟨a4, h4, _, ⟨a5, h5, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, he⟩ := hm
        cases he
        rw [← one h1, ← one h2, ← one h3, ← one h4, ← one h5]
      · cases h
    · cases h

theorem strategy_same {e : Json} {st : SnapshotStrategy} {at_ : Option String} {y : String × Option (Option (List String))} (h : Adapter.Dbt.snapshotStrategyOf e = .ok st)
    (hat : textSetting e "updated_at" = .ok at_) (h' : comparing e at_ = .ok y) : st.updated = y.1 ∧ (match st with | .timestamp _ => y.2 = none | .check cs _ => y.2 = some cs) := by
  unfold Adapter.Dbt.snapshotStrategyOf at h
  obtain ⟨a, ha, h⟩ := bind_right h
  have ea := textSetting_read ha hat
  subst ea
  have hs : setting e "strategy" = some (.str "timestamp") ∨ setting e "strategy" = some (.str "check") := by
    unfold comparing at h'
    split at h'
    · exact .inl ‹_›
    · exact .inr ‹_›
    · cases h'
  have hg : ∀ t, setting e "strategy" = some (.str t) → (Adapter.Dbt.configOf e).getStr? "strategy" = some t := by
    intro t ht
    rw [setting_config] at ht
    have := (Option.filter_eq_some_iff.1 ht).1
    unfold Json.getStr?; rw [this]; rfl
  unfold comparing at h'
  rcases hs with hs | hs
  · rw [hg _ hs] at h
    rw [hs] at h'
    simp only at h h'
    split at h
    · cases h; cases h'; exact ⟨rfl, rfl⟩
    · cases h
    · cases h
  · rw [hg _ hs] at h
    rw [hs] at h'
    simp only at h h'
    split at h
    · rename_i hc
      cases h
      rw [setting_value, hc] at h'
      cases h'; exact ⟨by cases a <;> rfl, rfl⟩
    · rename_i v hv
      split at h
      · rename_i c cs hstr
        split at h
        · rename_i names hn
          cases h
          have hval : setting e "check_cols" = some (Adapter.Dbt.configValue "check_cols" e) := by
            rw [setting_value]
            cases hx : Adapter.Dbt.configValue "check_cols" e <;> rw [hx] at hstr <;> first | (cases hstr; done) | rfl
          have hl : listSetting e "check_cols" = .ok (c :: cs) := by unfold listSetting; rw [hval]; simp only [hstr]
          rw [hval, hl] at h'
          simp only at h'
          split at h'
          · rename_i hall; exact absurd (Option.some.inj hall) (by simpa using hv)
          · split at h'
            · rename_i hp
              cases h'
              have := names_plain hn hp
              subst this
              exact ⟨by cases a <;> rfl, rfl⟩
            · cases h'
        · cases h
      · cases h

/-- **One entry of a snapshot, read twice, says the same.** A list in `check_cols` is covered with plain names only: dbt takes the names from the result of a query that selects them.

題名: 受け付けた `snapshot` の宣言は、dbt の規則で読んでも、Flowtract の規則で読んでも、同じである

述べていないこと: プロジェクトの定めた方法。`check_cols` に、逆引用符か、名前でない文字のあるもの。強制される契約（どちらも断るか、範囲の外とする）。

変数:
* `e` — マニフェストの、`snapshot` の記録
* `v` — dbt の規則で読んだ設定
* `u` — Flowtract の規則で読んだ宣言 -/
theorem snapshot_read {e : Json} {v : SnapshotSettings} {u : SnapshotUpdate} (h : snapshotOf e = .ok v) (h' : Adapter.Dbt.snapshotRead e = .ok u) : SameSnapshot u v := by
  unfold Adapter.Dbt.snapshotRead at h'
  obtain ⟨st, hst, h'⟩ := bind_right h'
  obtain ⟨key, hkey, h'⟩ := bind_right h'
  obtain ⟨hd, hhd, h'⟩ := bind_right h'
  obtain ⟨cur, hcur, h'⟩ := bind_right h'
  obtain ⟨names, hnames, h'⟩ := bind_right h'
  split at h'
  · cases h'
  cases h'
  unfold snapshotOf at h
  obtain ⟨keys, hk, h⟩ := bind_ok h
  have hkeys := key_same hkey hk
  have hne : keys.isEmpty = false := by rcases hkeys with ⟨_, _, h⟩ | ⟨x, _, h, _⟩ <;> simp_all
  simp only [hne, Bool.false_eq_true, ite_false] at h
  obtain ⟨at_, hat, h⟩ := bind_ok h
  obtain ⟨⟨upd, chk⟩, huc, h⟩ := bind_ok h
  obtain ⟨del, hdel, h⟩ := bind_ok h
  obtain ⟨cur', hcur', h⟩ := bind_ok h
  cases h
  rw [hard_read hhd] at hdel
  cases hdel
  have hstrat := strategy_same (y := (upd, chk)) hst hat huc
  refine ⟨hkeys, hstrat.1, ?_, ?_, ?_, textSetting_read hcur hcur', name_same hnames⟩
  · cases st <;> exact hstrat.2
  all_goals cases hd <;> rfl

/-! ## The runs of a snapshot -/

/-- 意味: 受け付けた `snapshot` で、比べる 2 つの読み取りについて仮定すること。`supported` は、読んだノードに対応範囲外の理由が無いこと、`renders` は、フックの Jinja の値が同じであること、`once` は、ラベルと追加の情報に同じキーが 2 度無いこと。 -/
structure AcceptedSnapshot (ctx : Adapter.Dbt.Context) (inc fr : Option Json) (e : Json) (render : String → String) (s : Settings) : Prop where
  read : Settings.ofEntry e render = .ok s
  snapshot : Adapter.Dbt.isSnapshot e = true
  supported : (Adapter.Dbt.snapshotNode ctx inc fr e).unsupported = []
  renders : Renders ctx e render
  once : KeysOnce e

/-- 意味: 受け付けた `snapshot` について分かること。`u` は Flowtract の、`v` は dbt の読んだ宣言、`q` は、書かれたクエリ。 -/
structure SnapshotFacts (ctx : Adapter.Dbt.Context) (inc fr : Option Json) (e : Json) (s : Settings) (u : SnapshotUpdate) (v : SnapshotSettings) (q : String) : Prop where
  code : e.getStr? "compiled_code" = some q
  kind : Adapter.Dbt.kindOf e = .other "snapshot"
  isSnapshot : s.kind = .snapshot
  declared : Adapter.Dbt.snapshotOf e = some u
  settings : s.snapshot = some v
  same : SameSnapshot u v
  selected : Whole u.selected
  problems : Adapter.Dbt.settingProblems ctx e = []
  bare : Adapter.Dbt.enforced e = false
  noContract : s.contract = none
  header : s.header = none
  inside : ∀ k ∈ ["pre-hook", "post-hook"], ∀ h ∈ Adapter.Dbt.hooksOf k e, Adapter.Dbt.hookRuns h = true
  runs : (Adapter.Dbt.snapshotNode ctx inc fr e).runs = Adapter.Dbt.snapshotRuns ctx e

variable {ctx : Adapter.Dbt.Context} {inc fr : Option Json} {e : Json} {render : String → String} {s : Settings}

theorem lookup_mem {k : String} {v : Json} : ∀ {l : List (String × Json)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by cases h
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hk; cases h; rw [show k = a by simpa using hk]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem get_mem {o : Json} {k : String} {v : Json} (h : o.get? k = some v) : (k, v) ∈ o.fields := lookup_mem h

theorem header_feature : ∃ f, Adapter.findField Adapter.Dbt.snapshotFields "sql_header" = some f ∧ f.cls = .feature [.null, .str ""] := by
  have h : ((Adapter.findField Adapter.Dbt.snapshotFields "sql_header").any fun f => match f.cls with | .feature [.null, .str ""] => true | _ => false) = true := by decide +kernel
  cases h1 : Adapter.findField Adapter.Dbt.snapshotFields "sql_header" with
  | none => rw [h1] at h; cases h
  | some f =>
    rw [h1] at h
    refine ⟨f, rfl, ?_⟩
    simp only [Option.any_some] at h
    split at h
    · assumption
    · cases h

theorem header_none {e : Json} (h : Adapter.classify Adapter.Dbt.snapshotFields "config." (Adapter.Dbt.configOf e) = []) : textSetting e "sql_header" = .ok none := by
  unfold textSetting
  rw [setting_config]
  cases hv : (Adapter.Dbt.configOf e).get? "sql_header" with
  | none => rfl
  | some v =>
    have hm : ("sql_header", v) ∈ (Adapter.Dbt.configOf e).fields := get_mem hv
    have := List.flatMap_eq_nil_iff.1 h _ hm
    obtain ⟨f, h1, h2⟩ := header_feature
    unfold Adapter.classifyKey at this
    rw [h1] at this
    simp only [h2] at this
    split at this
    · rename_i hs
      cases v <;> simp_all [Json.same, Json.isNull, Option.filter]
    · cases this

theorem unsupported_none (h : Adapter.Dbt.snapshotUnsupported ctx inc fr e = []) :
    Adapter.Dbt.snapshotRefusal e = [] ∧ Adapter.classify Adapter.Dbt.snapshotFields "config." (Adapter.Dbt.configOf e) = [] ∧ Adapter.Dbt.snapshotHooks e = [] ∧ Adapter.Dbt.enforced e = false ∧
      Adapter.Dbt.settingProblems ctx e = [] := by
  unfold Adapter.Dbt.snapshotUnsupported at h
  obtain ⟨h1, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h2, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨_, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h4, h⟩ := List.append_eq_nil_iff.1 h
  have h := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).1
  obtain ⟨h, h5⟩ := List.append_eq_nil_iff.1 h
  have h := (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).2
  refine ⟨h1, h2, h4, ?_, h5⟩
  split at h
  · cases h
  · rename_i hx; simpa using hx

theorem supported_read (h : (Adapter.Dbt.snapshotNode ctx inc fr e).unsupported = []) :
    ∃ q u, e.getStr? "compiled_code" = some q ∧ Adapter.Dbt.snapshotOf e = some u ∧ Adapter.Dbt.snapshotUnsupported ctx inc fr e = [] := by
  unfold Adapter.Dbt.snapshotNode at h
  split at h
  · rename_i q u hq hu
    simp only [RawNode.unsupported, List.append_eq_nil_iff] at h
    exact ⟨q, u, hq, hu, h.1.2⟩
  · simp [RawNode.unsupported, Adapter.supportedNodeKind] at h

/-- 題名: 受け付けた `snapshot` は、宣言が 2 つの規則で同じに読まれ、契約も `sql_header` も `transaction: false` のフックも持たない -/
theorem AcceptedSnapshot.facts (h : AcceptedSnapshot ctx inc fr e render s) : ∃ u v q, SnapshotFacts ctx inc fr e s u v q := by
  have P := Settings.parts h.read
  have hr : e.getStr? "resource_type" = some "snapshot" := by have := h.snapshot; unfold Adapter.Dbt.isSnapshot at this; exact eq_of_beq this
  have hk : Adapter.Dbt.kindOf e = .other "snapshot" := by unfold Adapter.Dbt.kindOf; rw [hr]; rfl
  have hsk : s.kind = .snapshot := by have := P.kind; unfold kindOf at this; rw [hr] at this; exact (Except.ok.inj this).symm
  obtain ⟨q, u, hq, hu, hx⟩ := supported_read h.supported
  obtain ⟨hd1, hd2, hd4, hen, hd11⟩ := unsupported_none hx
  have hread : Adapter.Dbt.snapshotRead e = .ok u := by
    unfold Adapter.Dbt.snapshotOf at hu
    split at hu
    · rename_i hx; cases hu; exact hx
    · cases hu
  have hsel : Whole u.selected := by
    unfold Adapter.Dbt.snapshotRefusal at hd1
    rw [hread] at hd1
    simp only at hd1
    split at hd1
    · rename_i hy; exact hy
    · cases hd1
  have hv := P.snapshot
  rw [hsk] at hv
  simp only [beq_self_eq_true, ite_true] at hv
  cases hx : snapshotOf e with
  | error w => rw [hx] at hv; cases hv
  | ok v =>
    rw [hx] at hv
    have hsv : s.snapshot = some v := (Except.ok.inj hv).symm
    have hc : s.contract = none := by
      have := P.contract
      unfold contractOf at this
      have hb : (((setting e "contract").bind (·.get? "enforced")).bind Json.bool? != some true) = true := by
        have := flag_contract (e := e); rw [hen] at this; unfold bne; rw [this]; rfl
      simp only [hb, ite_true] at this
      exact (Except.ok.inj this).symm
    refine ⟨u, v, q, hq, hk, hsk, hu, hsv, snapshot_read hx hread, hsel, hd11, hen, hc, ?_, ?_, ?_⟩
    · have := header_none hd2
      rw [P.header] at this; exact Except.ok.inj this
    · intro k hk' x hx'
      have := List.flatMap_eq_nil_iff.1 hd4 k hk'
      have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 this) x hx'
      simpa using this
    · unfold Adapter.Dbt.snapshotNode; rw [hq, hu]

theorem SnapshotFacts.unopened {u : SnapshotUpdate} {v : SnapshotSettings} {q : String} (F : SnapshotFacts ctx inc fr e s u v q) : Unopened q ∧ Unopened (u.creation q) := by
  have hp := F.problems
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  have hq : Unopened q := query_closed (what := "") (by simp_all) F.code
  refine ⟨hq, ?_⟩
  have h1 : Whole ((q ++ "\n") ++ ") sbq") := (core_line hq).1.onto (by unfold Whole; decide) (by intro d h; cases h; decide)
  have h2 := (Whole.next F.selected blank_line (Whole.next (a := "from (") (by unfold Whole; decide) blank_line h1)).unopened
  have e : u.creation q = u.selected ++ ("\n" ++ ("from (" ++ ("\n" ++ (q ++ "\n" ++ ") sbq")))) := by unfold SnapshotUpdate.creation; apply String.ext; simp
  rw [e]; exact h2

theorem SnapshotFacts.fields {u : SnapshotUpdate} {v : SnapshotSettings} {q : String} (F : SnapshotFacts ctx inc fr e s u v q) :
    FieldsOf (Adapter.Dbt.snapshotNode ctx inc fr e) e ∧ Adapter.Dbt.contractOf e = [] ∧ Adapter.Dbt.plainContract e = [] := by
  have hc : Adapter.Dbt.contractOf e = [] := by unfold Adapter.Dbt.contractOf; rw [F.bare]; rfl
  have hk : Adapter.Dbt.keysOf e = [] := by unfold Adapter.Dbt.keysOf; rw [F.bare]; rfl
  have hp : Adapter.Dbt.plainContract e = [] := by unfold Adapter.Dbt.plainContract; simp [hc]
  refine ⟨?_, hc, hp⟩
  unfold Adapter.Dbt.snapshotNode
  rw [F.code, F.declared]
  exact ⟨hc.symm, hk.symm, hp.symm, rfl, rfl, rfl, rfl⟩

theorem SnapshotFacts.hooks {u : SnapshotUpdate} {v : SnapshotSettings} {q : String} (h : AcceptedSnapshot ctx inc fr e render s) (F : SnapshotFacts ctx inc fr e s u v q) :
    Adapter.Dbt.hookSql ctx "pre-hook" e = hookTexts s.pre ∧ Adapter.Dbt.hookSql ctx "post-hook" e = hookTexts s.post ∧
      (∀ x ∈ hookTexts s.pre ++ hookTexts s.post, Unopened x ∧ Adapter.blankText x = false) ∧ hooksOutside s.pre = only [] ∧ hooksOutside s.post = only [] := by
  have P := Settings.parts h.read
  have hp := F.problems
  unfold Adapter.Dbt.settingProblems at hp
  simp only [List.append_eq_nil_iff] at hp
  have p1 : Adapter.Dbt.hookProblems ctx "pre-hook" e = [] := by simp only [hp]
  have p2 : Adapter.Dbt.hookProblems ctx "post-hook" e = [] := by simp only [hp]
  have h1 := hooks_read p1 h.renders
  have h2 := hooks_read p2 h.renders
  rw [← P.pre] at h1
  rw [← P.post] at h2
  have out : ∀ k ∈ ["pre-hook", "post-hook"], hooksOutside (hooksOf e k render) = only [] := by
    intro k hk
    have hf : (hooksOf e k render).filter (!·.inside) = [] := by
      unfold hooksOf
      rw [hooks_listed, List.filter_map, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro x hx
      have := F.inside k hk x hx
      unfold Adapter.Dbt.hookRuns at this
      simpa using this
    unfold hooksOutside; rw [hf]
  refine ⟨h1, h2, fun x hx => ?_, ?_, ?_⟩
  · rw [← h1, ← h2] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hooks_closed p1 x hx
    · exact hooks_closed p2 x hx
  · rw [P.pre]; exact out _ (by simp)
  · rw [P.post]; exact out _ (by simp)

theorem inside_acts (hs : List Hook) : (hooksInside hs).acts = hookJobs hs ∧ (hooksInside hs).stops = none :=
  ⟨by unfold hooksInside hookJobs hookTexts Plan.acts only; simp [List.filter_map, Function.comp_def, Step.acts], rfl⟩

/-- **The first run of a snapshot.**

題名: 受け付けた `snapshot` の、最初の作成で、Flowtract が書くスクリプトは、フックも含めて、dbt の送るものと、`OPTIONS` の書き方、権限のほかは同じである

dbt は、作る文の後に、権限、記述、後のフックの順にする。`OPTIONS` は、設定の名前と値が同じで、並ぶ順と真偽値の綴りだけが違ってよい（`SameOptions`）。

述べていないこと: 権限の文。スナップショットの名前にテーブルでないものがあるとき（dbt は、何も送らずに止まる）。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、`snapshot` の記録
* `s` — dbt の規則で読んだ設定
* `w` — 倉庫。テーブルが無いもの
* `source` — クエリの列 -/
theorem snapshot_created (h : AcceptedSnapshot ctx inc fr e render s) {t : Adapter.Destination} {w : World} (hw : w.stands = .absent) (source : List String) :
    ∃ v q, s.snapshot = some v ∧ e.getStr? "compiled_code" = some q ∧
      (∃ jobs, (Adapter.Dbt.snapshotNode ctx inc fr e).jobs t .create = some jobs ∧ SameJobs jobs (madeScripts s none (Adapter.optionsText (Adapter.Dbt.optionsOf e)) (v.built q))) ∧
      (snapshot s v w source q).acts =
        hookJobs s.pre ++ [.job [.statement (creation s (optionsClause s.options) s.this (v.built q))]] ++ (grants s w "table" false).acts ++ (docs s).acts ++ hookJobs s.post ∧
      SameOptions (Adapter.Dbt.optionsOf e) s.options := by
  obtain ⟨u, v, q, F⟩ := h.facts
  obtain ⟨g1, g2, g3, g4, g5⟩ := F.hooks h
  have hkv : Adapter.Dbt.kindOf e ≠ .view := by rw [F.kind]; simp
  refine ⟨v, q, F.settings, F.code, ?_, ?_, ?_⟩
  · obtain ⟨hf, hc, hp⟩ := F.fields
    have T := table_text h.read hf hkv F.problems F.unopened.2
    have hw : s.withoutReferences = s := by unfold Settings.withoutReferences; rw [F.noContract]; have := F.noContract; cases s; simp_all
    rw [hw, hc] at T
    have hq : Adapter.contractQuery [] (u.creation q) = v.built q := F.same.creation_written q
    have ho : writtenOptions e (u.creation q) = Adapter.Dbt.optionsOf e := by unfold writtenOptions; rw [hp]; simp [Adapter.contractOptions]
    rw [ho, hq, show u.creation q = v.built q from hq] at T
    refine ⟨_, ?_, made_scripts (header := none) T.1 T.2 (fun _ h => by cases h) g3⟩
    rw [← g1, ← g2]
    have hd : declared s (v.built q) = [] := by unfold declared; rw [F.isSnapshot]; rfl
    refine jobs_filled (job := [.main]) ?_ ?_ (by unfold madeBefore; rw [hd]; rfl)
    · rw [F.runs]; rfl
    · unfold RawNode.mainJobs
      have : (Adapter.Dbt.snapshotNode ctx inc fr e).compiledSql = some (v.built q) := by
        unfold Adapter.Dbt.snapshotNode; rw [F.code, F.declared]; exact congrArg some hq
      simp only [this]; rfl
  · have hs : { s with contract := none } = s := by have := F.noContract; cases s; simp_all
    unfold snapshot
    rw [g4, g5, hs]
    have a0 : ∀ l, (only l).acts = l.filter Step.acts := fun _ => rfl
    have b0 : ∀ l, (only l).stops = none := fun _ => rfl
    have hds : (docs s).stops = none := rfl
    simp [Plan.acts_append, Plan.stops_append, (inside_acts _).1, (inside_acts _).2, a0, b0, hds, grants_goes_on, hw, headed, F.header, when_]
    rfl
  · have hp := F.problems
    unfold Adapter.Dbt.settingProblems at hp
    simp only [List.append_eq_nil_iff] at hp
    have ho := (Settings.parts h.read).options
    rw [F.isSnapshot] at ho
    exact options_read hkv (by rw [F.kind]; simp) ho (by simp only [hp]) (by simp only [hp]) (by simp only [hp]) (by simp only [hp]) h.once

/-- **A later run of a snapshot.** The two right-hand sides differ in the clause `OPTIONS` of the intermediate table and in the grants.

題名: 受け付けた `snapshot` の、テーブルのある実行で、Flowtract が書くジョブは、フックも含めて、dbt の送るジョブと、途中のテーブルの `OPTIONS` と権限のほかは同じ文字列からなる

述べていないこと: テーブルに無い列がクエリにある実行（`w.differs`。外で確認する前提が除く）。途中のテーブルを API で消すこと。

変数:
* `ctx`、`inc`、`fr`、`e` — 読み取りの文脈、ほかのコンパイル結果、`snapshot` の記録
* `s` — dbt の規則で読んだ設定
* `t` — 対象と途中のテーブルの名前と、列
* `w` — 倉庫。テーブルがあり、列がそろっているもの -/
theorem snapshot_updated (h : AcceptedSnapshot ctx inc fr e render s) : ∃ u v q, Adapter.Dbt.snapshotOf e = some u ∧ s.snapshot = some v ∧ e.getStr? "compiled_code" = some q ∧
    ∀ {t : Adapter.Destination} {w : World}, t.table = s.this → t.temp = s.temp → t.nullsMatch = some w.nulls → t.columns = w.columns → w.made = w.columns → w.stands = .table → w.differs = false →
      (∀ c ∈ u.sourceColumns t.columns, c ∈ t.columns) → (∀ cs, v.check = some cs → ∀ c ∈ cs.getD (u.sourceColumns t.columns), c ∈ t.columns) →
      (Adapter.Dbt.snapshotNode ctx inc fr e).jobs t .incremental =
          some (scripts ((hookTexts s.pre).map ([·]) ++ [[creation s "" s.temp (v.staged s.this w.nulls (u.sourceColumns t.columns) w.columns q)], [v.merged s.this s.temp w.nulls w.made]] ++ (hookTexts s.post).map ([·]))) ∧
        (snapshot s v w (u.sourceColumns t.columns) q).jobs =
          (hookTexts s.pre).map ([·]) ++ [[creation s (optionsClause s.tempOptions) s.temp (v.staged s.this w.nulls (u.sourceColumns t.columns) w.columns q)], [v.merged s.this s.temp w.nulls w.made]] ++
            (grants s w "table" true).jobs ++ (hookTexts s.post).map ([·]) := by
  obtain ⟨u, v, q, F⟩ := h.facts
  obtain ⟨g1, g2, g3, g4, g5⟩ := F.hooks h
  have hkv : Adapter.Dbt.kindOf e ≠ .view := by rw [F.kind]; simp
  have hs : { s with contract := none } = s := by have := F.noContract; cases s; simp_all
  have P := Settings.parts h.read
  refine ⟨u, v, q, F.declared, F.settings, F.code, fun {t w} h1 h2 hn hl hm hw hdiff hsrc hchk => ⟨?_, ?_⟩⟩
  · have hu : u.partition = Adapter.Dbt.partitionOf e ∧ u.clusterBy = Adapter.Dbt.clusterOf e := by
      have hd := F.declared
      unfold Adapter.Dbt.snapshotOf at hd
      split at hd
      · rename_i x hx
        cases hd
        unfold Adapter.Dbt.snapshotRead at hx
        obtain ⟨_, _, hx⟩ := bind_right hx
        obtain ⟨_, _, hx⟩ := bind_right hx
        obtain ⟨_, _, hx⟩ := bind_right hx
        obtain ⟨_, _, hx⟩ := bind_right hx
        obtain ⟨_, _, hx⟩ := bind_right hx
        split at hx
        · cases hx
        · cases hx; exact ⟨rfl, rfl⟩
      · cases hd
    have hpart := (partition_read P.partition hkv).1
    have hp := F.problems
    unfold Adapter.Dbt.settingProblems at hp
    simp only [List.append_eq_nil_iff] at hp
    have hpp : Adapter.Dbt.partitionProblems e = [] := by simp only [hp]
    have J := F.same.jobs_written (s := s) h2 (hu.1.trans hpart) (fun p hx => usual_read (e := e) (by rw [hpart, show s.partition = some p from hx]; rfl) hpp) (hu.2.trans (cluster_read P.cluster)) hn hsrc hchk q
    rw [hs, h1, hl] at J
    rw [← g1, ← g2, hm, hl, ← J]
    refine jobs_around ?_ ?_ (by rw [J]; simp)
    · rw [F.runs]; rfl
    · unfold RawNode.mainJobs
      have : (Adapter.Dbt.snapshotNode ctx inc fr e).incremental = some
          { query := some q, strategy := (Adapter.Dbt.configOf e).getStr? "strategy", uniqueKey := Adapter.DeclaredKey.ofJson ((Adapter.Dbt.configOf e).get? "unique_key"),
            update := .byStatement, fullRefresh := .never, refresh := none, statement := .snapshot u } := by
        unfold Adapter.Dbt.snapshotNode; rw [F.code, F.declared]
      simp only [this, Option.bind_eq_bind, Option.bind_some]
      exact ite_eq_right (by have := congrArg List.isEmpty J; exact fun h => by cases h.symm.trans this)
  · unfold snapshot
    rw [g4, g5, hs]
    have b0 : ∀ l, (only l).stops = none := fun _ => rfl
    have hd : ∀ b x, (when_ b x).stops = none := fun _ _ => rfl
    have hds : (docs s).stops = none := rfl
    have e0 : (only []).jobs = [] := rfl
    have hi : ∀ hs, (hooksInside hs).stops = none := fun _ => rfl
    have hmid : (only ((if (v.check.isSome || v.recordsDeletes) = true then [Step.ask ("select * from (" ++ q ++ "\n) as __dbt_sbq where false limit 0")] else []) ++
        [.job (headed s ++ [.statement (creation s (optionsClause s.tempOptions) s.temp (v.staged s.this w.nulls (u.sourceColumns t.columns) w.columns q))])] ++ (if w.differs = true then [Step.columns s.this] else []) ++
        [.ask ("select * from (" ++ v.staged s.this w.nulls (u.sourceColumns t.columns) w.columns q ++ "\n) as __dbt_sbq where false limit 0"), .job [.statement (v.merged s.this s.temp w.nulls w.made)]])).jobs =
        [[creation s (optionsClause s.tempOptions) s.temp (v.staged s.this w.nulls (u.sourceColumns t.columns) w.columns q)], [v.merged s.this s.temp w.nulls w.made]] := by
      unfold Plan.jobs only headed
      rw [F.header, hdiff]
      cases (v.check.isSome || v.recordsDeletes) <;> rfl
    simp only [hw]
    simp only [show ((Stands.table != Stands.absent) && (Stands.table != Stands.table)) = false from rfl, show (Stands.table == Stands.absent) = false from rfl, Bool.false_eq_true, ite_false]
    simp only [Plan.jobs_append, Plan.stops_append, b0, hi, hd, hds, e0, hooksInside_jobs, docs_jobs, dropped_jobs, grants_goes_on, hmid, Option.isSome_none, Bool.false_eq_true, ite_false, Option.none_or]
    simp [show (Stands.table != Stands.absent) = true from rfl]

end Flowtract.Whole.Dbt

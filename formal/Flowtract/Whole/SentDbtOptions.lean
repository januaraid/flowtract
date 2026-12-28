import Flowtract.Whole.SentDbtRead

/-!
# Flowtract.Whole.SentDbtOptions — the content of OPTIONS

Which options a table gets, with which values: read once with the rules of dbt (`optionsOf` of this area) and once with those of Flowtract (`Adapter.Dbt.optionsOf`). They are the same up to the order and the spelling of `true` and `false`.
-/

namespace Flowtract.Whole.Dbt

open Adapter (Json)

/-- 意味: 名前と値の組 1 つを、`OPTIONS` の中に書いた文字列。例: `('team', 'sales')`。 -/
def pairText (x : String × String) : String := "('" ++ x.1 ++ "', '" ++ x.2 ++ "')"

/-- 意味: `OPTIONS` の 1 つの設定を、Flowtract の書いたもの（左）と dbt の書くもの（右）が、同じことを言うこと。同じ文字列か、`true` と `True` の違いか、組の一覧の順の違いだけである。 -/
inductive SameOption : String × String → String × String → Prop
  | same (x : String × String) : SameOption x x
  | truth (k : String) (b : Bool) : SameOption (k, if b then "true" else "false") (k, if b then "True" else "False")
  | pairs (k : String) {l r : List (String × String)} : l.Perm r →
      SameOption (k, "[" ++ ", ".intercalate (l.map pairText) ++ "]") (k, "[" ++ ", ".intercalate (r.map pairText) ++ "]")

/-- 意味: 2 つの `OPTIONS` が、順のほかは、設定の 1 つずつで同じことを言うこと（`SameOption`）。設定の数も同じである。 -/
def SameOptions (u v : List (String × String)) : Prop :=
  ∃ ps : List ((String × String) × (String × String)), (∀ p ∈ ps, SameOption p.1 p.2) ∧ u.Perm (ps.map (·.1)) ∧ v = ps.map (·.2)

/-- 意味: `labels` にも `meta` にも、同じキーが 2 度は無いこと。成果物の読み取りは、キーの重なるオブジェクトを断る。 -/
def KeysOnce (e : Json) : Prop := ((fieldsOf e "labels").map (·.1)).Nodup ∧ ((fieldsOf e "meta").map (·.1)).Nodup

theorem truthy_switched (e : Json) (k : String) : truthy (setting e k) = Adapter.Dbt.switchedOn k (Adapter.Dbt.configOf e) := by
  rw [setting_config]
  unfold Adapter.Dbt.switchedOn
  cases (Adapter.Dbt.configOf e).get? k with
  | none => rfl
  | some v => cases v <;> rfl

theorem persists_switched (e : Json) (k : String) : persists e k = ((Adapter.Dbt.configOf e).get? "persist_docs").any (Adapter.Dbt.switchedOn k) := by
  unfold persists
  rw [setting_config]
  cases (Adapter.Dbt.configOf e).get? "persist_docs" with
  | none => rfl
  | some v =>
    cases hv : v.isNull with
    | true => cases v <;> first | rfl | cases hv
    | false => simp only [Option.filter, hv, Bool.not_false, ite_true, Option.bind_some, Option.any_some]; rfl

theorem fields_config (e : Json) (k : String) : fieldsOf e k = (((Adapter.Dbt.configOf e).get? k).getD .null).fields := by
  unfold fieldsOf
  rw [setting_config]
  cases (Adapter.Dbt.configOf e).get? k with
  | none => rfl
  | some v => cases v <;> rfl

theorem hex_digits {a b c d : Nat} (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    [a, b, c, d].map (fun k => "0123456789abcdef".toList.getD k '?') = [a, b, c, d].map Nat.digitChar := by
  have h : ∀ k : Fin 16, "0123456789abcdef".toList.getD k.val '?' = Nat.digitChar k.val := by decide
  simp only [List.map_cons, List.map_nil, h ⟨a, ha⟩, h ⟨b, hb⟩, h ⟨c, hc⟩, h ⟨d, hd⟩]

theorem hex4_digits {n : Nat} (h : n < 65536) : (hex4 n).toList = [n / 4096 % 16, n / 256 % 16, n / 16 % 16, n % 16].map Nat.digitChar := by
  unfold hex4
  rw [String.toList_ofList, hex_digits (by omega) (by omega) (by omega) (by omega), Nat.mod_eq_of_lt (show n / 4096 < 16 by omega)]

theorem unit : "\\u".toList = ['\\', 'u'] := by decide

theorem escaped_char (c : Char) : (Adapter.Dbt.jsonEscaped (String.singleton c)).toList = (escapedChar c).toList := by
  have hv : c.toNat < 0x110000 := by have := c.valid; unfold UInt32.isValidChar Nat.isValidChar at this; change c.val.toNat < _; omega
  unfold escapedChar
  simp only [Adapter.Dbt.jsonEscaped, String.toList_ofList, String.toList_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil, beq_iff_eq]
  by_cases h2 : c = '\\'
  · subst h2; decide
  by_cases h1 : c = '"'
  · subst h1; decide
  by_cases h3 : c = '\n'
  · subst h3; decide
  by_cases h4 : c = '\r'
  · subst h4; decide
  by_cases h5 : c = '\t'
  · subst h5; decide
  by_cases h6 : c.toNat = 8
  · simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false]; rfl
  by_cases h7 : c.toNat = 12
  · simp only [h1, h2, h3, h4, h5, h7, ite_true, ite_false]; rfl
  have hr : (' ' ≤ c ∧ c ≤ '~') ↔ (32 ≤ c.toNat ∧ c.toNat < 127) := by
    have a : ' ' ≤ c ↔ 32 ≤ c.toNat := Iff.rfl
    have b : c ≤ '~' ↔ c.toNat ≤ 126 := Iff.rfl
    rw [a, b]; omega
  simp only [h1, h2, h3, h4, h5, h6, h7, ite_false, hr, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h8 : 32 ≤ c.toNat ∧ c.toNat < 127
  · simp only [h8, and_self, ite_true, String.toList_singleton]
  by_cases h : c.toNat < 65536
  · simp only [h8, h, ite_true, ite_false, String.toList_append, hex4_digits h, unit, List.cons_append, List.nil_append]
  · simp only [h8, show ¬ c.toNat < 0x10000 from h, ite_false, String.toList_append]
    rw [hex4_digits (show 0xd800 + (c.toNat - 0x10000) / 1024 % 1024 < 65536 by omega), hex4_digits (show 0xdc00 + (c.toNat - 0x10000) % 1024 < 65536 by omega),
      Nat.mod_eq_of_lt (show (c.toNat - 0x10000) / 1024 < 1024 by omega)]
    simp only [unit, List.cons_append, List.nil_append, List.append_assoc]

/-- 題名: Flowtract の書く説明の文字列は、どの言語の文字についても、dbt の `sql_escape` の書くものと 1 文字も違わない

変数:
* `s` — 説明。例: `受注の一覧` -/
theorem escaped_json (s : String) : Adapter.Dbt.jsonEscaped s = escaped s := by
  have all : ∀ l : List Char, (String.join (l.map escapedChar)).toList = l.flatMap fun c => (Adapter.Dbt.jsonEscaped (String.singleton c)).toList := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.map_cons, String.join_cons, String.toList_append, List.flatMap_cons, ih, escaped_char]
  apply String.toList_inj.1
  unfold escaped
  rw [all]
  simp only [Adapter.Dbt.jsonEscaped, String.toList_ofList, String.toList_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem pairs_text {l : List (String × Json)} {t : String} (h : pythonPairs l = some t) :
    ∃ r : List (String × String), l = r.map (fun x => (x.1, Json.str x.2)) ∧ t = "[" ++ ", ".intercalate (r.map pairText) ++ "]" := by
  have all : ∀ (l : List (String × Json)) (ps : List String), (l.mapM fun kv => do
      let one (s : String) : Option String := if s.toList.all printedAlone then some ("'" ++ s ++ "'") else none
      some ("(" ++ (← one kv.1) ++ ", " ++ (← kv.2.str?.bind one) ++ ")")) = some ps →
      ∃ r : List (String × String), l = r.map (fun x => (x.1, Json.str x.2)) ∧ ps = r.map pairText := by
    intro l
    induction l with
    | nil => intro ps h; cases h; exact ⟨[], rfl, rfl⟩
    | cons kv l ih =>
      intro ps h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨x, ⟨a, ha, b, ⟨v, hv, hb⟩, rfl⟩, xs, hxs, rfl⟩ := h
      obtain ⟨r, rfl, rfl⟩ := ih xs hxs
      split at ha <;> cases ha
      split at hb <;> cases hb
      obtain ⟨k, j⟩ := kv
      cases j <;> cases hv
      exact ⟨(k, v) :: r, rfl, by
        simp only [List.map_cons, pairText]
        congr 1
        apply String.toList_inj.1
        simp⟩
  unfold pythonPairs at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨ps, hps, rfl⟩ := h
  obtain ⟨r, hr, rfl⟩ := all l ps (by simpa only [Option.bind_eq_bind] using hps)
  exact ⟨r, hr, rfl⟩

/-- The labels of dbt, `{**meta, **labels}`, are those of Flowtract in another order. -/
theorem merged_perm {labels first : List (String × Json)} (hl : (labels.map (·.1)).Nodup) (hf : (first.map (·.1)).Nodup) :
    (labels ++ first.filter fun kv => !(labels.any (·.1 == kv.1))).Perm
      ((first.map fun kv => (labels.find? (·.1 == kv.1)).getD kv) ++ labels.filter fun kv => !(first.any (·.1 == kv.1))) := by
  induction first generalizing labels with
  | nil => simp [List.filter_eq_self.2]
  | cons kv first ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hf
    obtain ⟨hkv, hf⟩ := hf
    cases ha : labels.any (·.1 == kv.1) with
    | false =>
      have hnot : ∀ x ∈ labels, (x.1 == kv.1) = false := fun x hx => by simpa using List.any_eq_false.1 ha x hx
      have hfind : labels.find? (·.1 == kv.1) = none := List.find?_eq_none.2 fun x hx => by simp [hnot x hx]
      have hfil : (labels.filter fun x => !((kv :: first).any (·.1 == x.1))) = labels.filter fun x => !(first.any (·.1 == x.1)) :=
        List.filter_congr fun x hx => by
          have : (kv.1 == x.1) = false := by have := hnot x hx; simp only [beq_eq_false_iff_ne, ne_eq] at this ⊢; exact fun e => this e.symm
          simp [this]
      rw [hfil, List.filter_cons_of_pos (by simp [ha]), List.map_cons, hfind]
      exact List.perm_middle.trans ((ih hl hf).cons kv)
    | true =>
      obtain ⟨x, hx, hxk⟩ := List.any_eq_true.1 ha
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
      have hxk : x.1 = kv.1 := by simpa using hxk
      have hm : (a ++ x :: b).Perm (x :: (a ++ b)) := List.perm_middle
      have hl' := (hm.map (·.1)).nodup_iff.1 hl
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hl'
      have hap : ∀ y ∈ a ++ b, y.1 ≠ kv.1 := fun y hy e => hl'.1 y hy (e.trans hxk.symm)
      have hfind : (a ++ x :: b).find? (·.1 == kv.1) = some x := by
        rw [List.find?_append, List.find?_eq_none.2 fun y hy => by simpa using hap y (by simp [hy])]
        simp [hxk]
      have hother : ∀ y ∈ first, (a ++ x :: b).find? (·.1 == y.1) = (a ++ b).find? (·.1 == y.1) := by
        intro y hy
        have : (x.1 == y.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq, hxk]; exact fun e => hkv y hy e.symm
        simp [List.find?_append, this]
      have hany : ∀ y ∈ first, (a ++ x :: b).any (·.1 == y.1) = (a ++ b).any (·.1 == y.1) := by
        intro y hy
        have : (x.1 == y.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq, hxk]; exact fun e => hkv y hy e.symm
        simp [this]
      rw [List.filter_cons_of_neg (by simp [ha]), List.map_cons, hfind, List.filter_congr fun y hy => by rw [hany y hy], List.map_congr_left fun y hy => by rw [hother y hy]]
      have hfil : ((a ++ x :: b).filter fun y => !((kv :: first).any (·.1 == y.1))) = (a ++ b).filter fun y => !(first.any (·.1 == y.1)) := by
        have h1 : ∀ y ∈ a ++ b, (!((kv :: first).any (·.1 == y.1))) = !(first.any (·.1 == y.1)) := by
          intro y hy
          have : (kv.1 == y.1) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hap y hy e.symm
          simp [this]
        rw [List.filter_append, List.filter_cons_of_neg (by simp [hxk]), ← List.filter_append]
        exact List.filter_congr h1
      rw [hfil]
      exact (hm.append_right _).trans ((ih hl'.2 hf).cons x)

theorem SameOptions.none : SameOptions [] [] := ⟨[], nofun, .rfl, rfl⟩

theorem SameOptions.one {x y : String × String} (h : SameOption x y) : SameOptions [x] [y] := ⟨[(x, y)], by simpa using h, .rfl, rfl⟩

theorem SameOptions.append {a b c d : List (String × String)} (h : SameOptions a b) (h' : SameOptions c d) : SameOptions (a ++ c) (b ++ d) := by
  obtain ⟨p, hp, h1, rfl⟩ := h
  obtain ⟨q, hq, h2, rfl⟩ := h'
  exact ⟨p ++ q, fun x hx => (List.mem_append.1 hx).elim (hp x) (hq x), by simpa using h1.append h2, by simp⟩

theorem SameOptions.of_perm {a b c : List (String × String)} (h : a.Perm b) (h' : SameOptions b c) : SameOptions a c := by
  obtain ⟨p, hp, h1, h2⟩ := h'; exact ⟨p, hp, h.trans h1, h2⟩

/-- 意味: 値を `OPTIONS` に書く Flowtract の書き方。文字列はそのまま、ほかは JSON の書き方。 -/
def plainText : Json → String
  | .str s => s
  | v => v.render

/-- 題名: 値が文字列、数、真偽値のどれかなら、Flowtract の書いた設定は、dbt の書いたものと、真偽値の綴りのほかは同じである

変数:
* `name` — 設定の名前
* `v` — 値
* `t` — dbt の書く文字列 -/
theorem jinja_same (name : String) {v : Json} {t : String} (h : jinja v = some t) : SameOption (name, plainText v) (name, t) := by
  cases v <;> cases h
  · exact .truth name _
  · exact .same _
  · exact .same _

/-- One option whose value is written as it is, with `f` around it. -/
theorem value_same {name k : String} {f : String → String} {e : Json} (hf : ∀ v t, setting e k = some v → jinja v = some t → SameOption (name, f (plainText v)) (name, f t)) {v : Option String}
    (h : valueOf e k = .ok v) : SameOptions ((((setting e k).map plainText).map f).toList.map (name, ·)) (v.map fun t => (name, f t)).toList := by
  unfold valueOf at h
  cases hc : setting e k with
  | none => rw [hc] at h; cases h; exact .none
  | some x =>
    rw [hc] at h
    cases hx : jinja x with
    | none => simp [hx, need, Except.map] at h
    | some t =>
      simp only [hx, need, Except.map, Except.ok.injEq] at h
      subst h
      exact .one (hf x t hc hx)

/-- Between marks, what is written has to be a text or a number; for a text or a number both write the same. -/
theorem between_same {name : String} (f : String → String) {v : Json} {t : String} (hb : ∀ b, v ≠ .bool b) (h : jinja v = some t) : SameOption (name, f (plainText v)) (name, f t) := by
  cases v <;> cases h
  · exact absurd rfl (hb _)
  · exact .same _
  · exact .same _

/-- 意味: 設定 `k` の値で、形の表が受け付けるもの。断る理由が無ければ、書かれた値のままである。 -/
theorem shaped_read {e : Json} (ho : Adapter.Dbt.optionProblems e = []) {k : String} {f : Json → Bool} {why : String} (hm : (k, f, why) ∈ Adapter.Dbt.optionShapes e) :
    (((Adapter.Dbt.configOf e).get? k).filter fun v => !v.isNull && (Adapter.Dbt.optionShapes e).any fun x => x.1 == k && x.2.1 v) = setting e k := by
  rw [setting_config]
  unfold Adapter.Dbt.optionProblems at ho
  have := List.filterMap_eq_nil_iff.1 ho _ hm
  cases hv : (Adapter.Dbt.configOf e).get? k with
  | none => rfl
  | some v =>
    rw [hv] at this
    cases hn : v.isNull with
    | true => simp [Option.filter, hn]
    | false =>
      have hf : f v = true := by
        cases hf : f v with
        | true => rfl
        | false => cases v <;> first | (cases hn; done) | simp [hf] at this
      have : ((Adapter.Dbt.optionShapes e).any fun x => x.1 == k && x.2.1 v) = true := List.any_eq_true.2 ⟨_, hm, by simp [hf]⟩
      simp [Option.filter, hn, this]

theorem shaped_holds {e : Json} (ho : Adapter.Dbt.optionProblems e = []) {k : String} {f : Json → Bool} {why : String} (hm : (k, f, why) ∈ Adapter.Dbt.optionShapes e) {v : Json} (h : setting e k = some v) :
    f v = true := by
  rw [setting_config] at h
  obtain ⟨hv, hn⟩ := Option.filter_eq_some_iff.1 h
  unfold Adapter.Dbt.optionProblems at ho
  have := List.filterMap_eq_nil_iff.1 ho _ hm
  rw [hv] at this
  cases hf : f v with
  | true => rfl
  | false => cases v <;> first | (cases hn; done) | simp [hf] at this

theorem unshaped_read {e : Json} {k : String} (hm : ∀ x ∈ Adapter.Dbt.optionShapes e, (x.1 == k) = false) :
    (((Adapter.Dbt.configOf e).get? k).filter fun v => !v.isNull && (Adapter.Dbt.optionShapes e).any fun x => x.1 == k && x.2.1 v) = none := by
  cases (Adapter.Dbt.configOf e).get? k with
  | none => rfl
  | some v =>
    have : ((Adapter.Dbt.optionShapes e).any fun x => x.1 == k && x.2.1 v) = false := List.any_eq_false.2 fun x hx => by simp [hm x hx]
    simp [Option.filter, this]

/-- 意味: `labels` と `tags` の値の、Flowtract の書く文字列。 -/
def listedText (l : List (String × Json)) : String := "[" ++ ", ".intercalate (l.map fun kv => "('" ++ kv.1 ++ "', '" ++ plainText kv.2 ++ "')") ++ "]"

theorem listed_same {k : String} {l l' : List (String × Json)} {o : List (String × String)} (hp : l.Perm l') (h : listedAs k l' = .ok o) : SameOptions (if l.isEmpty then [] else [(k, listedText l)]) o := by
  unfold listedAs at h
  have he : l.isEmpty = l'.isEmpty := by rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]; exact ⟨fun h => (h ▸ hp).nil_eq.symm, fun h => (h ▸ hp).eq_nil⟩
  rw [he]
  split at h
  · cases h; simp only [‹l'.isEmpty = true›, ite_true]; exact .none
  · rename_i hn
    rw [ite_eq_right hn]
    cases ht : pythonPairs l' with
    | none => simp [ht, need, Except.map] at h
    | some t =>
      simp only [ht, need, Except.map, Except.ok.injEq] at h
      subst h
      obtain ⟨r, rfl, rfl⟩ := pairs_text ht
      obtain ⟨r', hr, rfl⟩ : ∃ r' : List (String × String), r'.Perm r ∧ l = r'.map fun x => (x.1, Json.str x.2) := by
        refine ⟨l.map fun x => (x.1, (x.2.str?).getD ""), ?_, ?_⟩
        · simpa [Function.comp_def, Json.str?] using hp.map fun x : String × Json => (x.1, (x.2.str?).getD "")
        · rw [List.map_map]
          refine (List.map_id' _).symm.trans (List.map_congr_left fun x hx => ?_)
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 hx)
          rfl
      have : listedText (r'.map fun x => (x.1, Json.str x.2)) = "[" ++ ", ".intercalate (r'.map pairText) ++ "]" := by
        simp only [listedText, List.map_map]; rfl
      rw [this]
      exact .one (.pairs k hr)

theorem labels_same {e : Json} (hm : (Adapter.Dbt.kindOf e == .materializedView) = false) (hk : KeysOnce e) : ((Adapter.Dbt.labelsOf e).map (·.2)).Perm (labelled e) := by
  unfold Adapter.Dbt.labelsOf labelled
  simp only [← fields_config, ← truthy_switched, bne, hm, Bool.not_false, Bool.true_or, Bool.and_true, List.map_append, List.map_map]
  cases truthy (setting e "labels_from_meta") with
  | false => simp [Function.comp_def]
  | true => simpa [Function.comp_def] using merged_perm hk.1 hk.2

theorem description_same {e : Json} (hm : (Adapter.Dbt.kindOf e == .materializedView) = false) : SameOptions ((Adapter.Dbt.writtenDescription e).map ("\"\"\"" ++ Adapter.Dbt.jsonEscaped · ++ "\"\"\"") |>.toList.map ("description", ·)) ((describedOf e).map ("description", ·)).toList := by
  unfold Adapter.Dbt.writtenDescription
  rw [hm, ← persists_switched]
  unfold describedOf
  simp only [Bool.false_eq_true, ite_false]
  cases (if persists e "relation" then e.getStr? "description" else none) with
  | none => exact .none
  | some d => simp only [Option.map_some, escaped_json]; exact .one (.same _)

/-- **The content of OPTIONS.** Flowtract writes for a table exactly the options dbt writes: none is lost, none is added, and each has the same value.

題名: 受け付けた、テーブルを持つモデルでは、Flowtract の読む `OPTIONS` は、dbt の書くものと、設定の名前と値が 1 つずつ同じである。違ってよいのは、並ぶ順と、`true` と `True` の綴りだけである

行と成功を変える設定も、ここに入る。テーブルの期限（`expiration_timestamp`）、分割の期限（`partition_expiration_days`）、絞り込みの必須化（`require_partition_filter`）、変更履歴（`enable_change_history`）、暗号化の鍵（`kms_key_name`）である。dbt-bigquery 1.12.5 は、丸めの既定（`default_rounding_mode`）を送らない。

述べていないこと: 設定の効果。契約の列を比べるために Flowtract が足す 2 つの組（`writtenOptions`）。途中のテーブルの `OPTIONS`。ビュー、マテリアライズドビュー、シード、`snapshot`。

変数:
* `e` — モデルの記録
* `o` — dbt の書く設定の、名前と値 -/
theorem options_read {e : Json} {o : List (String × String)} (hs : Adapter.Dbt.kindOf e ≠ .view) (hs' : Adapter.Dbt.kindOf e ≠ .materializedView) (h : optionsOf e false false = .ok o) (hd : Adapter.Dbt.docProblems e = []) (hl : Adapter.Dbt.labelProblems e = [])
    (ho : Adapter.Dbt.optionProblems e = []) (hx : Adapter.Dbt.expiryProblems e = []) (hk : KeysOnce e) : SameOptions (Adapter.Dbt.optionsOf e) o := by
  have hv : (Adapter.Dbt.kindOf e == .view) = false := beq_eq_false_iff_ne.2 hs
  have hm : (Adapter.Dbt.kindOf e == .materializedView) = false := beq_eq_false_iff_ne.2 hs'
  unfold optionsOf at h
  obtain ⟨hours, h1, h⟩ := bind_ok h
  obtain ⟨labels, h3, h⟩ := bind_ok h
  obtain ⟨tags, h4, h⟩ := bind_ok h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨key, h5, h⟩ := bind_ok h
  obtain ⟨filter, h6, h⟩ := bind_ok h
  obtain ⟨days, h7, h⟩ := bind_ok h
  obtain ⟨change, h8, h⟩ := bind_ok h
  cases h
  -- which settings have a shape
  have written : (!(((Adapter.Dbt.configOf e).get? "partition_by").getD .null).isNull) = (setting e "partition_by").isSome := by
    rw [setting_config]
    cases (Adapter.Dbt.configOf e).get? "partition_by" with
    | none => rfl
    | some v => cases v <;> rfl
  have shapes : ∃ f1 w1 f2 w2 f3 w3 f4 w4, (∀ b, f1 (.bool b) = false) ∧ (∀ b, f2 (.bool b) = false) ∧ Adapter.Dbt.optionShapes e = [("hours_to_expiration", f1, w1), ("kms_key_name", f2, w2), ("enable_change_history", f3, w3)] ++
      if (setting e "partition_by").isSome then [("require_partition_filter", f4, w4)] else [] := by
    unfold Adapter.Dbt.optionShapes
    simp only [hv, hm, Bool.false_eq_true, ite_false, written]
    exact ⟨_, _, _, _, _, _, _, _, fun _ => rfl, fun _ => rfl, rfl⟩
  obtain ⟨f1, w1, f2, w2, f3, w3, f4, w4, b1, b2, shapes⟩ := shapes
  have r1 := shaped_read ho (k := "hours_to_expiration") (f := f1) (why := w1) (by rw [shapes]; simp)
  have r2 := shaped_read ho (k := "kms_key_name") (f := f2) (why := w2) (by rw [shapes]; simp)
  have r3 := shaped_read ho (k := "enable_change_history") (f := f3) (why := w3) (by rw [shapes]; simp)
  have r4 : (((Adapter.Dbt.configOf e).get? "require_partition_filter").filter fun v => !v.isNull && (Adapter.Dbt.optionShapes e).any fun x => x.1 == "require_partition_filter" && x.2.1 v) =
      if (setting e "partition_by").isSome then setting e "require_partition_filter" else none := by
    split
    · rename_i hp; exact shaped_read ho (f := f4) (why := w4) (by rw [shapes, ite_eq_left hp]; simp)
    · rename_i hp; exact unshaped_read (by rw [shapes, ite_eq_right hp]; simp)
  have r5 : ∀ k ∈ ["enable_refresh", "refresh_interval_minutes", "max_staleness", "expiration_timestamp"],
      (((Adapter.Dbt.configOf e).get? k).filter fun v => !v.isNull && (Adapter.Dbt.optionShapes e).any fun x => x.1 == k && x.2.1 v) = none := by
    intro k hk
    refine unshaped_read ?_
    rw [shapes]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    split <;> rcases hk with rfl | rfl | rfl | rfl <;> simp
  have r6 : ((Adapter.Dbt.configOf e).get? "partition_expiration_days").filter (!·.isNull) = setting e "partition_expiration_days" := (setting_config _ _).symm
  have n1 : ∀ v, setting e "hours_to_expiration" = some v → ∀ b, v ≠ .bool b := by
    rintro v hs b rfl
    have := shaped_holds ho (f := f1) (why := w1) (by rw [shapes]; simp) hs
    rw [b1] at this; cases this
  have n2 : ∀ v, setting e "kms_key_name" = some v → ∀ b, v ≠ .bool b := by
    rintro v hs b rfl
    have := shaped_holds ho (f := f2) (why := w2) (by rw [shapes]; simp) hs
    rw [b2] at this; cases this
  have hlab := labels_same hm hk
  have hdesc := description_same hm
  have hfil : SameOptions (((if (setting e "partition_by").isSome then setting e "require_partition_filter" else none).map plainText).toList.map ("require_partition_filter", ·)) (filter.map ("require_partition_filter", ·)).toList := by
    unfold filterOf at h6
    split at h6
    · rename_i hp; rw [ite_eq_left hp]; simpa using value_same (name := "require_partition_filter") (f := id) (fun v t _ h => jinja_same _ h) h6
    · rename_i hp; cases h6; rw [ite_eq_right hp]; exact .none
  have hhours := value_same (name := "expiration_timestamp") (f := ("TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL " ++ · ++ " hour)")) (fun v t hs h => between_same ("TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL " ++ · ++ " hour)") (n1 v hs) h) h1
  have hkey := value_same (name := "kms_key_name") (f := ("'" ++ · ++ "'")) (fun v t hs h => between_same ("'" ++ · ++ "'") (n2 v hs) h) h5
  have hdays := value_same (name := "partition_expiration_days") (f := id) (fun v t _ h => jinja_same _ h) h7
  have hchange := value_same (name := "enable_change_history") (f := id) (fun v t _ h => jinja_same _ h) h8
  have flow : Adapter.Dbt.optionsOf e =
      (((setting e "hours_to_expiration").map plainText).map ("TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL " ++ · ++ " hour)")).toList.map ("expiration_timestamp", ·) ++
      ((Adapter.Dbt.writtenDescription e).map ("\"\"\"" ++ Adapter.Dbt.jsonEscaped · ++ "\"\"\"")).toList.map ("description", ·) ++
      ((if ((Adapter.Dbt.labelsOf e).map (·.2)).isEmpty then [] else [("labels", listedText ((Adapter.Dbt.labelsOf e).map (·.2)))]) ++ if (fieldsOf e "resource_tags").isEmpty then [] else [("tags", listedText (fieldsOf e "resource_tags"))]) ++
      (((setting e "kms_key_name").map plainText).map ("'" ++ · ++ "'")).toList.map ("kms_key_name", ·) ++
      ((setting e "partition_expiration_days").map plainText).toList.map ("partition_expiration_days", ·) ++
      (((if (setting e "partition_by").isSome then setting e "require_partition_filter" else none).map plainText).toList.map ("require_partition_filter", ·) ++
        ((setting e "enable_change_history").map plainText).toList.map ("enable_change_history", ·)) := by
    unfold Adapter.Dbt.optionsOf
    simp only [r1, r2, r3, r4, r5 "enable_refresh" (by simp), r5 "refresh_interval_minutes" (by simp), r5 "max_staleness" (by simp), r5 "expiration_timestamp" (by simp), r6, hd, hl, hx, hm, bne, hv, List.flatMap_cons, List.flatMap_nil, fields_config]
    simp [listedText, Function.comp_def]
    rfl
  rw [flow]
  have all := ((((hhours.append hdesc).append ((listed_same hlab h3).append (listed_same (.refl _) h4))).append hkey).append (hfil.append (by simpa only [Option.map_id, id] using hdays))).append (by simpa only [Option.map_id, id] using hchange)
  simp only [List.append_assoc] at all ⊢
  exact .of_perm (((((List.perm_append_comm_assoc _ _ _).append_left _).append_left _).append_left _).append_left _ |>.append_left _) all

/-- **The options of a view.** A view has an expiration, a description, labels and tags, and nothing else.

題名: 受け付けたビューのモデルでは、Flowtract の読む `OPTIONS` は、dbt の書くものと、設定の名前と値が 1 つずつ同じである

変数:
* `e` — モデルの記録
* `o` — dbt の書く設定の、名前と値 -/
theorem view_options_read {e : Json} {o : List (String × String)} (hs : Adapter.Dbt.kindOf e = .view) (h : optionsOf e true false = .ok o) (hd : Adapter.Dbt.docProblems e = []) (hl : Adapter.Dbt.labelProblems e = [])
    (ho : Adapter.Dbt.optionProblems e = []) (hk : KeysOnce e) : SameOptions (Adapter.Dbt.optionsOf e) o := by
  have hv : (Adapter.Dbt.kindOf e == .view) = true := by rw [hs]; rfl
  have hm : (Adapter.Dbt.kindOf e == .materializedView) = false := by rw [hs]; rfl
  unfold optionsOf at h
  obtain ⟨hours, h1, h⟩ := bind_ok h
  obtain ⟨labels, h3, h⟩ := bind_ok h
  obtain ⟨tags, h4, h⟩ := bind_ok h
  simp only [Bool.false_eq_true, ite_false, ite_true] at h
  cases h
  have shapes : ∃ f w, (∀ b, f (.bool b) = false) ∧ Adapter.Dbt.optionShapes e = [("hours_to_expiration", f, w)] := by
    unfold Adapter.Dbt.optionShapes
    simp only [hv, ite_true]
    exact ⟨_, _, fun _ => rfl, rfl⟩
  obtain ⟨f, w, b1, shapes⟩ := shapes
  have r1 := shaped_read ho (k := "hours_to_expiration") (f := f) (why := w) (by rw [shapes]; simp)
  have r2 : ∀ k, (k == "hours_to_expiration") = false →
      (((Adapter.Dbt.configOf e).get? k).filter fun v => !v.isNull && (Adapter.Dbt.optionShapes e).any fun x => x.1 == k && x.2.1 v) = none := by
    intro k hk
    refine unshaped_read ?_
    rw [shapes]
    intro x hx
    rw [List.mem_singleton.1 hx]
    exact beq_eq_false_iff_ne.2 fun h => (beq_eq_false_iff_ne.1 hk) h.symm
  have n1 : ∀ v, setting e "hours_to_expiration" = some v → ∀ b, v ≠ .bool b := by
    rintro v hs b rfl
    have := shaped_holds ho (f := f) (why := w) (by rw [shapes]; simp) hs
    rw [b1] at this; cases this
  have hhours := value_same (name := "expiration_timestamp") (f := ("TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL " ++ · ++ " hour)")) (fun v t hs h => between_same ("TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL " ++ · ++ " hour)") (n1 v hs) h) h1
  have k1 := r2 "kms_key_name" (by decide)
  have k2 := r2 "require_partition_filter" (by decide)
  have k3 := r2 "enable_change_history" (by decide)
  have k4 := r2 "enable_refresh" (by decide)
  have k5 := r2 "refresh_interval_minutes" (by decide)
  have k6 := r2 "max_staleness" (by decide)
  have k7 := r2 "expiration_timestamp" (by decide)
  have flow : Adapter.Dbt.optionsOf e =
      (((setting e "hours_to_expiration").map plainText).map ("TIMESTAMP_ADD(CURRENT_TIMESTAMP(), INTERVAL " ++ · ++ " hour)")).toList.map ("expiration_timestamp", ·) ++
      ((Adapter.Dbt.writtenDescription e).map ("\"\"\"" ++ Adapter.Dbt.jsonEscaped · ++ "\"\"\"")).toList.map ("description", ·) ++
      ((if ((Adapter.Dbt.labelsOf e).map (·.2)).isEmpty then [] else [("labels", listedText ((Adapter.Dbt.labelsOf e).map (·.2)))]) ++ if (fieldsOf e "resource_tags").isEmpty then [] else [("tags", listedText (fieldsOf e "resource_tags"))]) := by
    unfold Adapter.Dbt.optionsOf
    simp only [r1, k1, k2, k3, k4, k5, k6, k7, hd, hl, hm, bne, hv, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true, List.flatMap_cons, List.flatMap_nil, fields_config, Option.map_none, Option.toList_none, List.map_nil, List.append_nil, List.isEmpty_map]
    rfl
  rw [flow]
  have all := (hhours.append (description_same hm)).append ((listed_same (labels_same hm hk) h3).append (listed_same (.refl _) h4))
  simpa only [List.append_assoc] using all

end Flowtract.Whole.Dbt

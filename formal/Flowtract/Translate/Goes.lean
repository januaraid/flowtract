import Flowtract.Translate.Meanwhile

/-!
# Flowtract.Translate.Goes — which rows can go, said by the declarations

`Meanwhile` runs the statements while rows go. Which rows: those that `Fading.May` lets go, for the rule that Flowtract looked up (`fadingOf`, `fadingIn`, `Target.fading`) under the expiration
that it looked up (`Script.age`, `operationAge`). Here the same is said by the declarations alone (`Goes`): a list of column names, an expiration as it is declared, a row. The theorems say that every row that
can go by the declarations is one that the runs of `Meanwhile` let go: nothing is lost in the looking up.

Shared with the functions, and therefore not checked by these theorems: the calendar (`Core.truncMicros`), the moment a value names (`Aging.moment`), the days between which a partition has a date of its own, and the 24 hours
within which a statement reads (`Aging.slack`).
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.GoogleSql.Core (Value)
open Flowtract.GoogleSql.Tree (Fading unitPart)
open Flowtract.GoogleSql.Tree.Aging (moment firstDay lastDay slack stays)

/-- 意味: 分割の列の値 `v` の行が、時点 `now` に始まった文の間は、期限に達しないこと。`v` は時点を表し、1960-01-01 から 2159-12-31 までの日にあり、`unit` で区切った分割の始まり（UTC）から `ms` ミリ秒が過ぎるのは、文が始まってから 24 時間より後である。

例: 日ごとの分割で 30 日なら、文が始まった日の 28 日前の行は達しない。29 日前の行は、達しうる。 -/
def Safe (unit : Schema.PartitionUnit) (ms : Nat) (now : Int) (v : Value) : Prop :=
  ∃ t, moment v = some t ∧ firstDay * GoogleSql.Core.dayMicros ≤ t ∧ t < (lastDay + 1) * GoogleSql.Core.dayMicros ∧ now + slack < GoogleSql.Core.truncMicros (unitPart unit) t + ms * 1000

/-- **The rows that an expiration can take away, by the declaration alone.**

意味: 列の名前が `names` のテーブルの行 `r` が、宣言された期限 `e` で、時点 `now` に始まった文の間に消えうること。期限が無ければ、消えない。分割が分からなければ、どの行も消えうる。分割が分かれば、その列（大文字と小文字は区別しない）に、期限に達しない値（`Safe`）を持つ行のほかは、消えうる。`r` は、列の位置から値を引く。 -/
def Goes (names : List String) (now : Int) (r : Nat → Option Value) : Schema.Expiry → Prop
  | .never => False
  | .anyRow => True
  | .partitions c unit ms => ¬ ∃ (i : Nat) (n : String) (v : Value), names[i]? = some n ∧ Schema.nameKey n = Schema.nameKey c ∧ r i = some v ∧ Safe unit ms now v

theorem safe_of_stays {a : GoogleSql.Tree.Aging} {unit ms now v} (hu : a.unit = unitPart unit) (hk : a.kept = ms * 1000) (h : a.stays now v = true) : Safe unit ms now v := by
  unfold stays at h
  split at h
  · cases h
  · rename_i t ht
    simp only [decide_eq_true_eq] at h
    obtain ⟨h1, h2, -, h4⟩ := h
    rw [hu, hk] at h4
    exact ⟨t, ht, h1, h2, by omega⟩

/-- **Every row that can go by the declaration is found.**

題名: 宣言によれば期限で消えうる行は、どれも、変換が消えうるとする行である

変数:
* `n` — テーブルの名前
* `cols` — その列の名前と型
* `e` — 宣言された期限
* `now` — 文が始まった時点
* `r` — テーブルの行 -/
theorem goes_found {n : String} {cols : List (String × GoogleSql.Tree.Ty)} {e : Schema.Expiry} {now : Int} {r : Nat → Option Value} (h : Goes (cols.map (·.1)) now r e) :
    ∃ f, Fading.of n cols e = some f ∧ f.May now r := by
  cases e with
  | never => exact h.elim
  | anyRow => exact ⟨_, rfl, fun a ha => by cases ha⟩
  | partitions c unit ms =>
    refine ⟨_, rfl, fun a ha v hv => ?_⟩
    have hag := (Option.filter_eq_some_iff.1 ha).1
    obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 hag
    have h2 := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some h1)
    have h3 := List.find?_some h1
    have h3 := (Bool.and_eq_true_iff.1 h3).1
    cases hs : stays _ now v with
    | false => rfl
    | true => exact absurd ⟨x.2, x.1.1, v, by rw [List.getElem?_map, h2]; rfl, by simpa using h3, hv, safe_of_stays rfl rfl hs⟩ h

/-- **No other row is taken for one that can go**, where the declaration is one that BigQuery knows.

題名: 分割の列が 1 つに決まり、型も合うなら、変換が消えうるとする行は、宣言によれば期限で消えうる行だけである

変数:
* `n` — テーブルの名前
* `cols` — その列の名前と型
* `c` — 宣言された分割の列の名前。`hc`、`hn`: 位置 `i` の列 `x` だけが、その名前を持つ。`ht`、`hh`: 型は DATE、DATETIME、TIMESTAMP のどれかで、DATE を時で分割しない
* `unit` — 分割の単位
* `ms` — 期限のミリ秒。`hm`: 時刻の計算の範囲に収まる
* `now` — 文が始まった時点。`hr`: その 24 時間後から期限の長さを引いた時点も、時刻の範囲に収まる
* `f` — 変換が見つけた、消えうる行の規則
* `v` — 行 `r` の、分割の列の値 -/
theorem goes_only {n : String} {cols : List (String × GoogleSql.Tree.Ty)} {c : String} {unit : Schema.PartitionUnit} {ms : Nat} {now : Int} {r : Nat → Option Value} {f : Fading} {i : Nat} {x v}
    (hc : cols[i]? = some x) (hn : ∀ (j : Nat) y, cols[j]? = some y → (Schema.nameKey y.1 = Schema.nameKey c ↔ j = i ∧ y = x))
    (ht : x.2 = .simple "DATE" ∨ x.2 = .simple "DATETIME" ∨ x.2 = .simple "TIMESTAMP") (hh : ¬(unit = .hour ∧ x.2 = .simple "DATE")) (hm : ms * 1000 ≤ 400000000000000000)
    (hr : GoogleSql.Core.timestampMin ≤ now + (slack - ms * 1000) ∧ now + (slack - ms * 1000) ≤ GoogleSql.Core.timestampMax)
    (hv : r i = some v) (hf : Fading.of n cols (.partitions c unit ms) = some f) (h : f.May now r) : Goes (cols.map (·.1)) now r (.partitions c unit ms) := by
  rintro ⟨j, m, u, h1, h2, h3, t, t1, t2, t3, t4⟩
  rw [List.getElem?_map] at h1
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨rfl, rfl⟩ := (hn j y hy).1 h2
  rw [hv] at h3; cases h3
  cases hf
  have hp : (Schema.nameKey y.1 == Schema.nameKey c && !(unit == .hour && y.2 == .simple "DATE")) = true := by simpa [h2] using Decidable.not_or_of_imp fun a b => hh ⟨a, b⟩
  have hx : cols.zipIdx.find? (fun x => Schema.nameKey x.1.1 == Schema.nameKey c && !(unit == .hour && x.1.2 == .simple "DATE")) = some (y, j) := by
    cases hq : cols.zipIdx.find? (fun x => Schema.nameKey x.1.1 == Schema.nameKey c && !(unit == .hour && x.1.2 == .simple "DATE")) with
    | none => exact absurd hp (List.find?_eq_none.1 hq (y, j) (List.mem_zipIdx_iff_getElem?.2 hy))
    | some z =>
      have h5 := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hq)
      have h6 := List.find?_some hq
      simp only [Bool.and_eq_true, beq_iff_eq] at h6
      obtain ⟨e1, e2⟩ := (hn _ _ h5).1 h6.1
      rw [show z = (y, j) from Prod.ext e2 e1]
  have hplace : j ∈ (cols.zipIdx.filter fun c => c.1.2.sql?.isSome).map (·.2) :=
    List.mem_map.2 ⟨(y, j), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hy, by rcases ht with e | e | e <;> simp only [e] <;> rfl⟩, rfl⟩
  have hs := h ⟨y.1, j, y.2, unitPart unit, ms * 1000⟩ (by
    simp only [Fading.rule, hx, Option.map_some, Option.filter_some]
    refine ite_eq_left ?_
    simp only [GoogleSql.Tree.Aging.fits, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq]
    exact ⟨⟨⟨by cases unit <;> decide, by rcases ht with e | e | e <;> simp [e]⟩, hm⟩, hplace⟩) v hv
  have : stays ⟨y.1, j, y.2, unitPart unit, ms * 1000⟩ now v = true := by
    unfold stays
    rw [t1]
    simp only [decide_eq_true_eq]
    exact ⟨t2, t3, by simpa using hr, by simp only [Int.natCast_mul]; omega⟩
  rw [this] at hs; cases hs

/-! ## Which expiration a table has -/

/-- 意味: 期限 `e` が、変換の使う期限 `e'` で足りていること。同じか、`e'` では、どの行も消えうる。 -/
def Within (e e' : Schema.Expiry) : Prop := e' = e ∨ e' = .anyRow

theorem Within.goes {e e' : Schema.Expiry} (h : Within e e') {names now r} (hg : Goes names now r e) : Goes names now r e' := by
  rcases h with rfl | rfl
  · exact hg
  · trivial

/-- 題名: 期限 `e'` が期限 `e` を含むと調べたなら、`e` で消えうる行は、どれも `e'` でも消えうる -/
theorem goes_covers {e e' : Schema.Expiry} (h : e'.covers e = true) {names now r} (hg : Goes names now r e) : Goes names now r e' := by
  unfold Schema.Expiry.covers at h
  split at h
  · exact hg.elim
  · trivial
  · rename_i c u ms d v n
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, rfl⟩, h3⟩ := h
    rintro ⟨i, m, x, a1, a2, a3, t, b1, b2, b3, b4⟩
    exact hg ⟨i, m, x, a1, a2.trans h1, a3, t, b1, b2, b3, by omega⟩
  · cases h

theorem fadingIn_found {tables : List Schema.Table} (hs : Sole tables) {t : Schema.Table} (ht : t ∈ tables) {f : Fading} (hf : fadingOf t = some f) : fadingIn tables t.table = some f := by
  have hn := (fading_named hf "").1
  cases h : fadingIn tables t.table with
  | none =>
    exact absurd (List.find?_eq_none.1 h f (List.mem_filterMap.2 ⟨t, ht, hf⟩)) (by simp [hn])
  | some g =>
    obtain ⟨e, h1⟩ := fadingIn_some h
    obtain ⟨u, hu, hg⟩ := List.mem_filterMap.1 h1
    have : u = t := hs u hu t ht ((fading_named hg "").1.symm.trans e)
    subst this; exact hg.symm.trans hf

section
variable {i : StepInput} {d : Delivered} {raw : RawNode} {n : CoreNode} {tables : List Schema.Table}

/-- **What a statement can miss of a declared table is what the declarations say.**

題名: 渡された変換のどのノードでも、宣言された依存先の、宣言された期限で消えうる行は、どの文の走査でも、消えうる行とされる

宣言された期限は、テーブルそのものの宣言のものか、名前が重なるワイルドカードテーブルの宣言のものである。

変数:
* `i`、`d` — 変換の段の引数と、渡された変換
* `n`、`raw` — ノードと、成果物から読み取った同じ名前のもの
* `tables` — ノードに渡した依存先のテーブル（`h`）。`t`: その 1 つ
* `e` — 宣言された期限
* `now` — 文が始まった時点
* `r` — テーブルの行 -/
theorem Given.goes (h : Given i d raw n tables) {t : Schema.Table} (ht : t ∈ tables) {e : Schema.Expiry}
    (he : e = t.expires ∨ ∃ a ∈ i.ages, (a.table = t.table ∨ a.covers t.table = true ∨ t.covers a.table = true) ∧ e = a.expires) {now : Int} {r : Nat → Option Value}
    (hg : Goes (t.columns.map (·.name)) now r e) : ∃ f, fadingIn tables t.table = some f ∧ f.May now r := by
  have hw : Within e t.expires := by
    rcases he with rfl | ⟨a, ha, h1, rfl⟩
    · exact .inl rfl
    · exact h.aging a ha t ht h1
  obtain ⟨f, h1, h2⟩ := goes_found (n := t.table) (cols := t.columns.map fun c => (c.name, ((columnType? c).map GoogleSql.Tree.plainTy).getD (.simple ""))) (by rw [List.map_map]; exact hw.goes hg)
  exact ⟨f, fadingIn_found h.sole ht h1, h2⟩
end

/-- 題名: スクリプトのテーブルの、期限で消えうる行は、どれも、変換が消えうるとする行である

変数:
* `t` — スクリプトのテーブルとその列
* `e` — その期限
* `now` — 文が始まった時点
* `r` — テーブルの行 -/
theorem goes_target {t : GoogleSql.Tree.Target} {e : Schema.Expiry} {now : Int} {r : Nat → Option Value} (h : Goes (t.cols.map (·.name)) now r e) : ∃ f, t.fading e = some f ∧ f.May now r :=
  goes_found (by rw [List.map_map]; exact h)

theorem fadingExpiry_within {fading : List String} {n : String} {e : Schema.Expiry} : Within e (fadingExpiry fading n e) := by
  unfold fadingExpiry; split
  · exact .inr rfl
  · exact .inl rfl

/-- **The expiration a script works with is the one of the settings and declarations.**

題名: スクリプトの間、対象のテーブルにはノードの設定の期限が、ほかのテーブルには宣言された期限が当たる

変数:
* `w` — ノード `n` のスクリプト
* `t` — 依存先のテーブル（`hs`: 1 つのテーブルの宣言は 1 通り） -/
theorem Script.age_found {desk : String → Desk} {tables : List Schema.Table} {moved : List String} {n : RawNode} {b : GoogleSql.Core.Branch} {w : Script} {t : Desk} (h : Chosen desk tables moved n b w) (hs : Sole t.tables) :
    Within n.expires (w.age t w.before.target) ∧ ∀ u ∈ t.tables, u.table ≠ w.before.target → w.age t u.table = u.expires := by
  refine ⟨?_, fun u hu hn => ?_⟩
  · rw [Script.age, ite_eq_left rfl]
    cases h with
    | first | again => exact fadingExpiry_within
    | _ => exact .inl rfl
  · rw [Script.age, ite_eq_right hn]
    unfold ageIn
    cases hf : t.tables.find? fun x => x.table == u.table && x.expires.loses with
    | none =>
      have := List.find?_eq_none.1 hf u hu
      have : u.expires = .never := by simpa [Schema.Expiry.loses] using this
      rw [this]; rfl
    | some v =>
      have h1 := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rw [hs v (List.mem_of_find?_eq_some hf) u hu h1.1]; rfl

/-- **The expiration a table of an operation is taken to have covers what the statements, the declarations and the setting of the node say.**

題名: 操作の書くテーブルには、文が設定した期限、宣言された期限、ノードの設定の期限のどれが当たる場合も、それで消えうる行がすべて消えうる期限が使われる

変数:
* `i` — 変換の段の引数。`i.ages` は、行が期限で消えると宣言されたテーブル
* `n` — 操作
* `fading` — 文が分割の期限を設定するテーブル
* `x` — テーブルの名前 -/
theorem operationAge_found {i : StepInput} {n : RawNode} {fading : List String} {x : String} :
    (x ∈ fading → operationAge i.ages n fading x = .anyRow) ∧ (∀ a ∈ i.ages, a.table = x ∨ a.covers x = true → Within a.expires (operationAge i.ages n fading x)) ∧
      (x = n.name → (∀ a ∈ i.ages, a.table ≠ x ∧ a.covers x = false) → Within n.expires (operationAge i.ages n fading x)) := by
  have ha : ∀ a ∈ i.ages, a.expires.loses = true := fun a h => by
    unfold StepInput.ages at h
    split at h
    · exact (List.mem_filter.1 h).2
    · cases h
  generalize i.ages = ages at ha ⊢
  refine ⟨fun h => ite_eq_left (List.contains_iff_mem.2 h), fun a h1 h2 => ?_, fun h1 h2 => ?_⟩
  · unfold operationAge
    split
    · exact .inr rfl
    · have hm : a ∈ ages.filter fun a => a.table == x || a.covers x := List.mem_filter.2 ⟨h1, by simpa using h2⟩
      have hw : Within a.expires (declaredExpiry ages x) ∧ (declaredExpiry ages x).loses = true := by
        unfold declaredExpiry
        split
        · rename_i e; rw [e] at hm; cases hm
        · rename_i b e
          rw [e] at hm; cases List.mem_singleton.1 hm
          split
          · exact ⟨.inl rfl, ha a h1⟩
          · exact ⟨.inr rfl, rfl⟩
        · exact ⟨.inr rfl, rfl⟩
      rw [ite_eq_left hw.2]; exact hw.1
  · unfold operationAge
    split
    · exact .inr rfl
    · have : declaredExpiry ages x = .never := by
        unfold declaredExpiry
        rw [List.filter_eq_nil_iff.2 fun a h => by simp [h2 a h]]
      rw [this, ite_eq_right (by decide)]; subst h1; exact .inl rfl

end Flowtract.Translate

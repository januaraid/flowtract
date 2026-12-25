import Flowtract.GoogleSql.Tree.Script.Read
import Flowtract.GoogleSql.Tree.Script.Limits

/-!
# Flowtract.GoogleSql.Tree.Script.Alter — default values, and ALTER TABLE on columns

* A row that is written without a value for a column gets the default that is known for it; no row is written on an unknown one
  (`defaultValue_ok`, `rowOf_default`).
* The query that replaces a table after an ALTER gives one row for every row (`remake_rows`), a kept column its value (`kept_value`), a new
  column NULL (`fresh_value`), and has the columns that the next statement sees (`remake_columns`).
* RENAME COLUMN changes names and nothing else (`rename_only`).

That BigQuery does what the documents say of these statements, and that a statement succeeds, is not a theorem.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-! ## Lists that are read element by element -/

section Lists
variable {α β γ : Type}

theorem mapV_to {f : α → V β} : ∀ {l : List α} {m : List β}, mapV f l = .ok m → ∀ a ∈ l, ∃ b ∈ m, f a = .ok b
  | [], _, _, _, ha => by cases ha
  | x :: xs, m, h, a, ha => by
    obtain ⟨p, h1, rfl⟩ := map_ok.1 h
    obtain ⟨h2, h3⟩ := both_ok.1 h1
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨p.1, by simp, h2⟩
    · obtain ⟨b, hb, h4⟩ := mapV_to h3 a ha
      exact ⟨b, by simp [hb], h4⟩

theorem mapV_back {f : α → V β} : ∀ {l : List α} {m : List β}, mapV f l = .ok m → ∀ b ∈ m, ∃ a ∈ l, f a = .ok b
  | [], m, h, b, hb => by cases h; cases hb
  | x :: xs, m, h, b, hb => by
    obtain ⟨p, h1, rfl⟩ := map_ok.1 h
    obtain ⟨h2, h3⟩ := both_ok.1 h1
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨x, by simp, h2⟩
    · obtain ⟨a, ha, h4⟩ := mapV_back h3 b hb
      exact ⟨a, by simp [ha], h4⟩

theorem mapV_same {f : α → V β} {g : β → γ} {k : α → γ} (hf : ∀ a b, f a = .ok b → g b = k a) :
    ∀ {l : List α} {m : List β}, mapV f l = .ok m → m.map g = l.map k
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    obtain ⟨p, h1, rfl⟩ := map_ok.1 h
    obtain ⟨h2, h3⟩ := both_ok.1 h1
    simp only [List.map_cons, hf _ _ h2, mapV_same hf h3]

theorem mem_zip_map (f : α → β) : ∀ {l : List α} {a : α}, a ∈ l → (a, f a) ∈ l.zip (l.map f)
  | x :: xs, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · simp only [List.map_cons, List.zip_cons_cons]
      exact List.mem_cons_of_mem _ (mem_zip_map f h)

theorem map_zipIdx_left (f : α → β) : ∀ (l : List α) (n : Nat), (l.zipIdx n).map (fun p => f p.1) = l.map f
  | [], _ => rfl
  | x :: xs, n => by simp only [List.zipIdx_cons, List.map_cons, map_zipIdx_left f xs (n + 1)]

end Lists

/-! ## Default values -/

/-- 題名: 値を与えられない列に書く式は、既定の値が無いと分かっている列では NULL、式が分かっている列ではその式であり、分からない列では無い

変数:
* `t` — 文が変えるテーブル
* `ds` — テーブルの列の順の、既定の値
* `c` — 列
* `v` — 書く式 -/
theorem defaultValue_ok {t : Target} {ds : List Default} {c : Col} {v : Expr} :
    defaultValue t ds c = .ok v ↔
      (defaultAt t ds c = .none ∧ v = nullOf c.type) ∨ (∃ k, defaultAt t ds c = .expr k v ∧ v.type = c.type) := by
  unfold defaultValue
  cases hd : defaultAt t ds c with
  | none => simp [eq_comm]
  | unknown w => simp [notCovered, refuse]
  | expr k w =>
    by_cases hw : w.type = c.type
    · simp only [hw, beq_self_eq_true, ite_true]
      constructor
      · intro h; cases h; exact .inr ⟨k, rfl, hw⟩
      · rintro (⟨h, -⟩ | ⟨k', h, -⟩)
        · cases h
        · cases h; rfl
    · have hb : (w.type == c.type) = false := by simpa using hw
      simp only [hb, Bool.false_eq_true, ite_false, notCovered, refuse]
      constructor
      · intro h; cases h
      · rintro (⟨h, -⟩ | ⟨k', h, h'⟩)
        · cases h
        · cases h; exact absurd h' hw

/-- **A column that an INSERT leaves out gets the default that is known for it.**

題名: INSERT の行が受け付けられるなら、書かれていない列のそれぞれに、その列の分かっている既定の値が書かれる

変数:
* `t` — 文が変えるテーブル
* `ds` — テーブルの列の順の、既定の値
* `cols`、`values` — INSERT に書かれた列と、その値
* `row` — テーブルのすべての列に書く式
* `c` — 書かれていない列 -/
theorem rowOf_default {t : Target} {ds : List Default} {cols : List Col} {values : List RawValue} {row : List Expr} {c : Col}
    (h : Scope.rowOf t ds cols values = .ok row) (hc : c ∈ t.cols) (hn : c ∉ cols) :
    ∃ v, defaultValue t ds c = .ok v ∧ (c, v) ∈ t.cols.zip row := by
  unfold Scope.rowOf at h
  split at h
  · cases h
  · obtain ⟨given, h1, h⟩ := bind_ok.1 h
    obtain ⟨rest, h2, h⟩ := bind_ok.1 h
    cases h
    have k1 : ∀ x ∈ given, x.1 ≠ c := by
      intro x hx e
      obtain ⟨p, hp, h3⟩ := mapV_back h1 x hx
      obtain ⟨v, -, rfl⟩ := map_ok.1 h3
      have e : p.1 = c := e
      exact hn (e ▸ (List.of_mem_zip hp).1)
    obtain ⟨y, hy, h3⟩ := mapV_to h2 c (by simp [hc, hn])
    obtain ⟨v, hv, rfl⟩ := map_ok.1 h3
    have k2 : ∀ x ∈ rest, x.1 = c → x.2 = v := by
      intro x hx e
      obtain ⟨d, -, h4⟩ := mapV_back h2 x hx
      obtain ⟨w, hw, rfl⟩ := map_ok.1 h4
      have e : d = c := e
      rw [e, hv] at hw
      cases hw
      rfl
    have k3 : (given ++ rest).find? (·.1 == c) = some (c, v) := by
      cases hf : (given ++ rest).find? (·.1 == c) with
      | none => exact absurd (List.find?_eq_none.1 hf (c, v) (List.mem_append_right _ hy)) (by simp)
      | some p =>
        have e : p.1 = c := by simpa using List.find?_some hf
        have m := (List.mem_append.1 (List.mem_of_find?_eq_some hf)).resolve_left fun m => k1 p m e
        exact congrArg some (Prod.ext e (k2 p m e))
    refine ⟨v, hv, ?_⟩
    have := mem_zip_map (fun d : Col => (((given ++ rest).find? (·.1 == d)).map (·.2)).getD (nullOf d.type)) hc
    rw [k3] at this
    exact this

/-! ## ALTER TABLE -/

theorem onColumn_same {γ : Type} {q : Option Bool} {n : String} {cs ds : List AlteredColumn} {f : AlteredColumn → V AlteredColumn} (g : AlteredColumn → γ)
    (hf : ∀ c d, f c = .ok d → g d = g c) (h : onColumn q n cs f = .ok ds) : ds.map g = cs.map g := by
  unfold onColumn at h
  split at h
  · refine mapV_same (fun c d hd => ?_) h
    split at hd
    · exact hf _ _ hd
    · cases hd; rfl
  · split at h
    · cases h; rfl
    · cases h

/-- 題名: RENAME COLUMN は、列の数と順序、型、制限、既定の値、値の由来を変えない

変数:
* `x`、`y` — 操作の前と後の、列と、文がここまでに消した列の名前
* `q` — IF EXISTS
* `n`、`m` — 前の名前と、新しい名前 -/
theorem rename_only {x y : List AlteredColumn × List String} {q : Option Bool} {n m : String} {even : Option Bool} (h : alterStep even x (.rename q n m) = .ok y) :
    y.1.map (fun c => (c.type, c.limit, c.initial, c.source)) = x.1.map fun c => (c.type, c.limit, c.initial, c.source) := by
  simp only [alterStep] at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨cs, h1, rfl⟩ := map_ok.1 h
      exact onColumn_same _ (fun c d hd => by cases hd; rfl) h1

/-- 題名: ALTER の後の内容を作る問い合わせの出力の列は、ALTER の後の列と、同じ名前と型と順序を持つ

変数:
* `t` — ALTER の前のテーブル
* `cs` — ALTER の後の列 -/
theorem remake_columns (t : ScopeTable) (cs : List AlteredColumn) :
    (t.remake cs).output.map (fun x => (x.1, x.2.type)) = cs.map fun c => (c.name, c.type) := by
  simp only [ScopeTable.remake, ScopeTable.parts, List.map_map]
  exact map_zipIdx_left (fun c : AlteredColumn => (c.name, c.type)) cs 0

section Values
variable {M : Meaning} {x : Ctx} {o r : Asn} {t : ScopeTable} {c : AlteredColumn}

/-- 題名: 残した列の値は、前の行の、もとの列の値である

変数:
* `M`、`x`、`o` — 関数の意味、文から見えるもの、外側の行
* `r` — 前の行
* `t` — ALTER の前のテーブル
* `c` — ALTER の後の列
* `i` — もとの列の位置（先頭が 0）
* `v` — もとの列の値 -/
theorem kept_value {i : Nat} {v : Value} (hc : c.source = .kept i) (hv : r (i + 1) = some v) : Is M x o r (c.value t) v := by
  unfold AlteredColumn.value
  rw [hc]
  exact is_at (c := t.col i) hv

/-- 題名: 加えた列の値は、どの行でも NULL である

変数:
* `M`、`x`、`o` — 関数の意味、文から見えるもの、外側の行
* `r` — 前の行
* `t` — ALTER の前のテーブル
* `c` — ALTER の後の列 -/
theorem fresh_value (hc : c.source = .fresh) : Is M x o r (c.value t) none := by
  unfold AlteredColumn.value
  rw [hc]
  exact is_lit rfl

/-- 題名: ALTER の後の内容を作る問い合わせが行を渡すなら、その数は、前の内容の行の数と同じである

変数:
* `M`、`x`、`o` — 関数の意味、文から見えるもの、外側の行
* `t` — ALTER の前のテーブル
* `cs` — ALTER の後の列
* `l'` — 渡された行 -/
theorem remake_rows {cs : List AlteredColumn} {l' : List Asn} (h : Scan.Ev M x o (t.remake cs).scan (.ok l')) :
    ∃ l, Scan.Ev M x o t.scan (.ok l) ∧ l'.length = l.length := by
  obtain ⟨l, h1, qs, h2, -, h3⟩ := project_map.1 h
  exact ⟨l, h1, by rw [h3, ← h2, List.length_map, List.length_map]⟩

end Values

end Flowtract.GoogleSql.Tree

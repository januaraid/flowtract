import Flowtract.GoogleSql.Core.Merge.UniqueKey
import Flowtract.GoogleSql.Core.Merge.StepsStored

/-!
# Flowtract.GoogleSql.Core.Merge.UniqueStored — MERGE on a key, and INSERT, for tables whose rows storing changes

`Merge.unique_key` and `Merge.append_step` are about tables that hold the rows of their queries as they are. Storing a FLOAT64 changes -0.0 to 0.0, and storing a
NULL array makes it empty, so a table with such a column holds `Row.kept` of them. `Merge.unique_key_arrays` and `Merge.append_arrays` say the same in these terms;
`Merge.unique_key_stored` and `Merge.append_stored` are the shorter form without arrays, where every row can be stored. `Merge.unique_key_columns_arrays` and
`Merge.unique_key_columns_stored` are the two for an UPDATE that sets only some of the columns.
-/

namespace Flowtract.GoogleSql.Core

namespace Merge

variable {ι κ : Type} [KeyCols ι κ]

/-- The key keeps its value when the row is stored. -/
theorem key_kept {i : ι} {ts : List SqlType} {r : Row} (plain : plainKey ts i = true) (h : r.write ts ≠ none) : KeyCols.key i (r.kept ts) = KeyCols.key i r := by
  refine KeyCols.key_eq.2 (List.map_congr_left fun c hc => ?_)
  have := List.all_eq_true.1 plain c hc
  cases hk : ts[c]? with
  | none => simp [hk] at this
  | some k => exact Row.write_get hk (by rw [hk] at this; cases k <;> first | rfl | cases this) (Row.write_kept_of h)

/-- **The rows of a MERGE on a key, where every row it writes can be stored**, whatever the clauses write: the common part of the lemmas below; `pairs` as in
`steps_of`. -/
theorem key_steps {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (i j : ι) (S : Table → Prop) (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    {P : Rel} (pairs : ∀ t ch, (∃ ch s, ((oldPlan T).den (E.at O) db ch s (Row.full [])).errs = [] ∧ t.Perm ((oldPlan T).den (E.at O) db ch s (Row.full [])).rows) →
      P.Risks (D.set O c₁) (E.at A) (db.set O t) ch (.top A) (Row.full []) ∧
      ((P.den (E.at A) (db.set O t) ch (.top A) (Row.full [])).errs = [] → ∃ ch' s', ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).errs = [] ∧
        (P.den (E.at A) (db.set O t) ch (.top A) (Row.full [])).rows = ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).rows))
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s,
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src)
    (fits : ∀ src, S src → ∀ b ∈ src, b.length = x.m → ((x.rules (E.at A).env).source b).2.write ts ≠ none ∧
      ∀ a ∈ old, a.length = x.n → KeyCols.key i a = KeyCols.key j b → ((x.rules (E.at A).env).both a b).2.write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).2.write ts ≠ none)
    (next : ∀ src t t₁ t₂, S src → (∀ b ∈ src, b.length = x.m) → (∀ a ∈ old, a.length = x.n) →
      (∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b) → (x.rules (E.at A).env).writes 0 = false →
      t.Perm (((x.rules (E.at A).env).storing ts).result old src) →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.onUnique i j && x.vars.isEmpty && ts.length == x.n && plainKey ts i) = true)
    (hAO : O ≠ A)
    (e₁ : c₁ = ts ++ [.int64]) (e₂ : c₂ = .int64 :: .int64 :: ts) (e₃ : c₃ = ts)
    (h₁ : (views.plan q₁).push [] = oldPlan T)
    (h₂ : (views.plan q₂).push [] = P)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨formed, uniq⟩, novars⟩, len⟩, key⟩ := ok
  have wid : ∀ a ∈ old, a.length = x.n := fun a ha => (typed a ha).typed.length.trans len
  have on : ∀ src, S src → ∀ a ∈ old, ∀ b ∈ src, (x.rules (E.at A).env).on a b = true ↔ KeyCols.key i a = KeyCols.key j b := fun src hS a ha b hb =>
    on_unique uniq key (wid a ha) (typed a ha).typed ((KeyCols.unique_iff.1 (ks src hS)).1 b hb)
  have w0 : x.ws.contains 0 = false := by
    simp only [Shape.formed, Bool.and_eq_true] at formed
    simpa using formed.1.1.1.1.2
  exact stored_of x SRC [] S ts hT typed (fun _ _ => by simp [List.isEmpty_iff.1 novars]) pairs hsrc
    (fun src hS a ha => .inl (Rules.one_of_key (k := (KeyCols.key i)) (k' := (KeyCols.key j)) (KeyCols.unique_iff.1 (ks src hS)).2 (fun a ha b hb h => (on src hS a ha b hb).1 h) a ha))
    (fun src hS b hb hl => ⟨(fits src hS b hb hl).1, fun a ha wa h => (fits src hS b hb hl).2 a ha wa ((on src hS a ha b hb).1 h)⟩) rest₀
    (fun src t t₁ t₂ hS widS wid ht => next src t t₁ t₂ hS widS wid (on src hS) w0 ht) formed len hAO e₁ e₂ e₃ h₁ h₂ h₃

variable [DecidableEq κ]

/-- `unique_key_arrays` for any plan `P` of the pairs (`pairs` as in `steps_of`); `unique_key_checked_arrays` rests on it too. -/
theorem key_arrays {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (i j : ι) (sel : Row → Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    {P : Rel} (pairs : ∀ t ch, (∃ ch s, ((oldPlan T).den (E.at O) db ch s (Row.full [])).errs = [] ∧ t.Perm ((oldPlan T).den (E.at O) db ch s (Row.full [])).rows) →
      P.Risks (D.set O c₁) (E.at A) (db.set O t) ch (.top A) (Row.full []) ∧
      ((P.den (E.at A) (db.set O t) ch (.top A) (Row.full [])).errs = [] → ∃ ch' s', ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).errs = [] ∧
        (P.den (E.at A) (db.set O t) ch (.top A) (Row.full [])).rows = ((x.actsPlan O SRC).den (E.at A) (db.set O t) ch' s' (Row.full [])).rows))
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s,
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src) (fits : ∀ src, S src → ∀ b ∈ src, (sel b).write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).2.write ts ≠ none)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ KeyCols.key i (sel b) = KeyCols.key j b ∧
      ∀ a : Row, a.length = x.n → KeyCols.key i a = KeyCols.key j b → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Upserted i j (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      plainKey ts i) = true)
    (hAO : O ≠ A)
    (e₁ : c₁ = ts ++ [.int64]) (e₂ : c₂ = .int64 :: .int64 :: ts) (e₃ : c₃ = ts)
    (h₁ : (views.plan q₁).push [] = oldPlan T)
    (h₂ : (views.plan q₂).push [] = P)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨formed, uniq⟩, novars⟩, w1⟩, w2⟩, len⟩, key⟩ := ok
  refine key_steps i j S ts hT typed pairs hsrc ks (fun src hS b hb hl => ⟨?_, fun a _ wa h => ?_⟩) rest₀ (fun src t t₁ t₂ hS widS wid on w0 ht => ?_)
    (by simp only [formed, uniq, novars, len, key, beq_self_eq_true, Bool.and_self]) hAO e₁ e₂ e₃ h₁ h₂ h₃
  · rw [(cells b hl).1]; exact fits src hS b hb
  · rw [(cells b hl).2.2 a wa h]; exact fits src hS b hb
  · refine next src t t₁ t₂ hS (Rules.upserted (M := (x.rules (E.at A).env).storing ts) on (KeyCols.unique_iff.1 (ks src hS)).2 (fun a ha b hb h => ?_) (fun a ha => free a (wid a ha))
      (fun b hb => ?_) (fun b hb => (key_kept key (fits src hS b hb)).trans (cells b (widS b hb)).2.1) w0 w1 w2 ht)
    · show (((x.rules (E.at A).env).both a b).1, ((x.rules (E.at A).env).both a b).2.kept ts) = _
      rw [(cells b (widS b hb)).2.2 a (wid a ha) h]
    · show (((x.rules (E.at A).env).source b).1, ((x.rules (E.at A).env).source b).2.kept ts) = _
      rw [(cells b (widS b hb)).1]

/-- 題名: 配列の列を持つテーブルでも、書く行が保存できれば、キーで対応づける、更新と追加の MERGE は、ソースのキーのどの列も NULL でなく、キーが重複しなければ失敗しない

**`Merge.unique_key` for a table with columns of any type**, whose goal is a `Closure.StoredSteps`: arrays, FLOAT64, and STRUCTs that contain them. The rows the MERGE
writes are `(sel b).kept ts`, the row of the source as it is stored: a NULL array has become an empty one, and -0.0 is 0.0. An array with a NULL element cannot be stored, so that
the written rows have none is to be shown (`fits`). `Row.write_get` says that the columns of the other types keep their values.

変数: `Merge.unique_key` と同じ。違うのは次の 4 つである。
* `typed` — テーブルの前からの行が、列の型を持ち、書き込まれた行であること。`Closure.Goal.storedTables` の `D.Fits db` から分かる
* `ts` — テーブルの列の型
* `fits` — ソースの行から書く行が保存できること。`Row.write_cons_asIs`、`Datum.write_array` で、列ごとに示す
* `rest₀` — 相手の無いテーブルの行に、MERGE の計算が当てる値（どの句も当てはまらないので、書かれない）が保存できること。ふつうは NULL だけなので、`Merge.each (n := 5) fun _ _ _ _ _ => Option.some_ne_none _`（5 列のとき）で済む -/
theorem unique_key_arrays {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : ι) (sel : Row → Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src) (fits : ∀ src, S src → ∀ b ∈ src, (sel b).write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).2.write ts ≠ none)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ KeyCols.key i (sel b) = KeyCols.key j b ∧
      ∀ a : Row, a.length = x.n → KeyCols.key i a = KeyCols.key j b → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Upserted i j (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      plainKey ts i) = true := by decide)
    (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  have novars : x.vars.isEmpty = true := by simp only [Bool.and_eq_true] at ok; exact ok.1.1.1.1.2
  exact key_arrays i j sel S ts hT typed (fun t ch _ => ⟨acts_risks (vs := []) (by simp only [Bool.and_eq_true] at ok; exact ok.1.1.1.1.1.1.2) (by simp [List.isEmpty_iff.1 novars])
      fun ch s => (hsrc _ (fun m hm => by simp [Database.set, hm]) ch s).1, fun he => ⟨ch, _, he, rfl⟩⟩) (fun db' h ch s => (hsrc db' h ch s).2) ks fits rest₀ cells free next
    (by simp only [Bool.and_eq_true] at ok ⊢; exact ⟨⟨⟨⟨⟨⟨ok.1.1.1.1.1.1.1, ok.1.1.1.1.1.2⟩, ok.1.1.1.1.2⟩, ok.1.1.1.2⟩, ok.1.1.2⟩, ok.1.2⟩, ok.2⟩) hAO e₁ e₂ e₃ h₁ h₂ h₃

/-- 題名: FLOAT64 の列を持つテーブルでも、キーで対応づける、更新と追加の MERGE は、ソースのキーのどの列も NULL でなく、キーが重複しなければ失敗しない

**`Merge.unique_key` for a table with a FLOAT64 column**, whose goal is a `Closure.StoredSteps`. What it says is the same; the rows the MERGE writes are
`(sel b).kept ts`, the row of the source as it is stored. `Row.kept_get` reads the columns that storing does not change, `Row.kept_typed` gives the types.

述べていないこと: 配列の列を持つテーブル。書き込みに失敗しうるので、`Merge.unique_key_arrays` を使う。

変数: `Merge.unique_key` と同じ。違うのは次の 2 つである。
* `typed` — テーブルの前からの行が、列の型を持ち、書き込まれた行であること。`Closure.Goal.storedTables` の `D.Fits db` から分かる
* `ts` — テーブルの列の型。配列を含まない -/
theorem unique_key_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : ι) (sel : Row → Row) (S : Table → Prop)
    (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧ KeyCols.key i (sel b) = KeyCols.key j b ∧
      ∀ a : Row, a.length = x.n → KeyCols.key i a = KeyCols.key j b → (x.rules (E.at A).env).both a b = (1, sel b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Upserted i j (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      plainKey ts i && ts.all SqlType.alwaysStored) = true := by decide)
    (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  have can := fun r => Row.write_always (r := r) ok.2
  exact unique_key_arrays _hx i j sel S ts hT typed hsrc ks (fun _ _ _ _ => can _) (fun _ _ => can _) cells free next (by simpa only [Bool.and_eq_true] using ok.1) hAO e₁ e₂ e₃ h₁ h₂ h₃

/-- 題名: 配列の列を持つテーブルでも、書く行が保存できれば、一部の列だけを更新する、キーで対応づける MERGE は、ソースのキーのどの列も NULL でなく、キーが重複しなければ失敗しない

**`Merge.unique_key_columns` for a table with columns of any type**, whose goal is a `Closure.StoredSteps`. The rows the MERGE writes are `(upd a b).kept ts` and
`(sel b).kept ts`, the rows as they are stored. For `Patched.keyed`, `Row.write_get` with `Row.write_kept_of` says that storing leaves the key as it is.

変数: `Merge.unique_key_columns` と同じ。違うのは次のとおり。
* `typed`、`ts`、`rest₀` — `Merge.unique_key_arrays` と同じ
* `fits` — 追加する行 `sel b` と、キーの等しい前からの行 `a` を更新した行 `upd a b` が、保存できること。`a` から残る列の値は、`typed` から、保存できると分かる -/
theorem unique_key_columns_arrays {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : ι) (upd : Row → Row → Row) (sel : Row → Row)
    (S : Table → Prop) (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src)
    (fits : ∀ src, S src → ∀ b ∈ src, (sel b).write ts ≠ none ∧ ∀ a ∈ old, KeyCols.key i a = KeyCols.key j b → (upd a b).write ts ≠ none)
    (rest₀ : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).2.write ts ≠ none)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧
      ∀ a : Row, a.length = x.n → (x.rules (E.at A).env).both a b = (1, upd a b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Patched i j (fun a b => (upd a b).kept ts) (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      plainKey ts i) = true := by decide)
    (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨formed, calm⟩, uniq⟩, novars⟩, w1⟩, w2⟩, len⟩, key⟩ := ok
  refine key_steps i j S ts hT typed (fun t ch _ => ⟨acts_risks (vs := []) calm (by simp [List.isEmpty_iff.1 novars])
      fun ch s => (hsrc _ (fun m hm => by simp [Database.set, hm]) ch s).1, fun he => ⟨ch, _, he, rfl⟩⟩) (fun db' h ch s => (hsrc db' h ch s).2) ks (fun src hS b hb hl => ⟨?_, fun a ha wa h => ?_⟩) rest₀ (fun src t t₁ t₂ hS widS wid on w0 ht => ?_)
    (by simp only [formed, uniq, novars, len, key, beq_self_eq_true, Bool.and_self]) hAO e₁ e₂ e₃ h₁ h₂ h₃
  · rw [(cells b hl).1]; exact (fits src hS b hb).1
  · rw [(cells b hl).2 a wa]; exact (fits src hS b hb).2 a ha h
  · refine next src t t₁ t₂ hS (Rules.patched (M := (x.rules (E.at A).env).storing ts) on (KeyCols.unique_iff.1 (ks src hS)).2 (fun a ha b hb => ?_) (fun a ha => free a (wid a ha))
      (fun b hb => ?_) w0 w1 w2 ht)
    · show (((x.rules (E.at A).env).both a b).1, ((x.rules (E.at A).env).both a b).2.kept ts) = _
      rw [(cells b (widS b hb)).2 a (wid a ha)]
    · show (((x.rules (E.at A).env).source b).1, ((x.rules (E.at A).env).source b).2.kept ts) = _
      rw [(cells b (widS b hb)).1]

/-- 題名: FLOAT64 の列を持つテーブルでも、一部の列だけを更新する、キーで対応づける MERGE は、ソースのキーのどの列も NULL でなく、キーが重複しなければ失敗しない

**`Merge.unique_key_columns` for a table with a FLOAT64 column**, whose goal is a `Closure.StoredSteps`. What it says is the same; the rows the MERGE writes are
`(upd a b).kept ts` and `(sel b).kept ts`, the rows as they are stored. `Row.kept_get` reads the columns that storing does not change, the key among them.

述べていないこと: 配列の列を持つテーブル。`Merge.unique_key_columns_arrays` を使う。

変数: `Merge.unique_key_columns` と同じ。違うのは `typed` と `ts` で、`Merge.unique_key_stored` と同じ。 -/
theorem unique_key_columns_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q₁ q₂ q₃ : Rel} {c₁ c₂ c₃ : List SqlType}
    {rest : Closure} {db : Database} {T O A N : String} {old : Table} {x : Shape} {SRC : Rel}
    (_hx : Shape.read ((views.plan q₂).push []) ((views.plan q₃).push []) = (x, SRC)) (i j : ι) (upd : Row → Row → Row) (sel : Row → Row)
    (S : Table → Prop) (ts : List SqlType) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored ts)
    (hsrc : ∀ db' : Database, (∀ m, m ≠ O → db' m = db m) → ∀ ch s, SRC.Risks (D.set O c₁) (E.at A) db' ch s (Row.full []) ∧
      ((SRC.den (E.at A) db' ch s (Row.full [])).errs = [] →
        (∀ b ∈ (SRC.den (E.at A) db' ch s (Row.full [])).rows, b.length = x.m) ∧ S (SRC.den (E.at A) db' ch s (Row.full [])).rows))
    (ks : ∀ src, S src → KeyCols.Unique j src)
    (cells : ∀ b : Row, b.length = x.m → (x.rules (E.at A).env).source b = (2, sel b) ∧
      ∀ a : Row, a.length = x.n → (x.rules (E.at A).env).both a b = (1, upd a b))
    (free : ∀ a : Row, a.length = x.n → ((x.rules (E.at A).env).target a).1 = 0)
    (next : ∀ src t t₁ t₂, S src → Patched i j (fun a b => (upd a b).kept ts) (fun b => (sel b).kept ts) old src t →
      Closure.StoredSteps E inv (((D.set O c₁).set A c₂).set N c₃) views rest (((db.set O t₁).set A t₂).set N t))
    (ok : (x.formed && x.calm && x.onUnique i j && x.vars.isEmpty && x.ws.contains 1 && x.ws.contains 2 && ts.length == x.n &&
      plainKey ts i && ts.all SqlType.alwaysStored) = true := by decide)
    (hAO : O ≠ A := by decide)
    (e₁ : c₁ = ts ++ [.int64] := by rfl) (e₂ : c₂ = .int64 :: .int64 :: ts := by rfl) (e₃ : c₃ = ts := by rfl)
    (h₁ : (views.plan q₁).push [] = oldPlan T := by rfl)
    (h₂ : (views.plan q₂).push [] = x.actsPlan O SRC := by rfl)
    (h₃ : (views.plan q₃).push [] = x.afterPlan O A := by rfl) :
    Closure.StoredSteps E inv D views ((O, .table q₁ c₁) :: (A, .table q₂ c₂) :: (N, .table q₃ c₃) :: rest) db := by
  simp only [Bool.and_eq_true] at ok
  have can := fun r => Row.write_always (r := r) ok.2
  exact unique_key_columns_arrays _hx i j upd sel S ts hT typed hsrc ks (fun _ _ _ _ => ⟨can _, fun _ _ _ => can _⟩) (fun _ _ => can _) cells free next (by simpa only [Bool.and_eq_true] using ok.1) hAO e₁ e₂ e₃ h₁ h₂ h₃

/-- 題名: 配列の列を持つテーブルへの INSERT の後の行は、保存できる行を足すとき、前の行に、足した行を書き込んだものを加えたものである

`Merge.append_step` for a table with columns of any type. `S` says that every inserted row can be stored (`fits`); the table gets `Row.kept` of them. -/
theorem append_arrays {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q : Rel} {c : List SqlType} {rest : Closure}
    {db : Database} {T N : String} {old : Table} (B : Rel) (S : Table → Prop) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored c)
    (hB : ∀ ch s, B.Risks D (E.at N) db ch s (Row.full []) ∧ ((B.den (E.at N) db ch s (Row.full [])).errs = [] →
      S (B.den (E.at N) db ch s (Row.full [])).rows))
    (fits : ∀ new, S new → ∀ r ∈ new, r.write c ≠ none)
    (next : ∀ new t, S new → t.Perm (old ++ new.map (Row.kept c)) → Closure.StoredSteps E inv (D.set N c) views rest (db.set N t))
    (hp : (views.plan q).push [] = .union (.scan T) B := by rfl) :
    Closure.StoredSteps E inv D views ((N, .table q c) :: rest) db := by
  refine Closure.StoredSteps.table (.union (.scan T) B) (fun ch => ⟨⟨trivial, (hB _ _).1⟩, fun he => ?_⟩) hp
  obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) he
  have hS := (hB _ _).2 h2
  have mine := Rel.scan_rows (w := E.at N) (ch := ch.kid 0) (s := (Site.top N).at 0) (out := Row.full []) hT
  rw [h3]
  refine ⟨fun r hr => ?_, fun t ht => next _ t hS ?_⟩
  · rcases List.mem_append.1 hr with h | h
    · rw [(typed r (mine.subset h)).asIs]; exact Option.some_ne_none _
    · exact fits _ hS r h
  · rw [List.filterMap_append, filterMap_of (g := Row.kept c) fun r h => Row.write_kept_of (fits _ hS r h)] at ht
    exact ht.symm.trans (((mine.filterMap _).trans (.of_eq (filterMap_same fun a ha => (typed a ha).asIs))).append_right _)

/-- 題名: FLOAT64 の列を持つテーブルへの INSERT の後の行は、前の行に、追加した問い合わせの行を書き込んだものを足したものである

`Merge.append_step` for a table with a FLOAT64 column. `B` is the query whose rows are inserted; the table gets `Row.kept` of them. -/
theorem append_stored {E : RunWorld} {inv : Database → Prop} {D : Decls} {views : Views} {q : Rel} {c : List SqlType} {rest : Closure}
    {db : Database} {T N : String} {old : Table} (B : Rel) (S : Table → Prop) (hT : db T = some old) (typed : ∀ a ∈ old, a.Stored c)
    (hB : ∀ ch s, B.Risks D (E.at N) db ch s (Row.full []) ∧ ((B.den (E.at N) db ch s (Row.full [])).errs = [] →
      S (B.den (E.at N) db ch s (Row.full [])).rows))
    (next : ∀ new t, S new → t.Perm (old ++ new.map (Row.kept c)) → Closure.StoredSteps E inv (D.set N c) views rest (db.set N t))
    (hc : c.all SqlType.alwaysStored = true := by decide)
    (hp : (views.plan q).push [] = .union (.scan T) B := by rfl) :
    Closure.StoredSteps E inv D views ((N, .table q c) :: rest) db := by
  refine Closure.StoredSteps.floats (.union (.scan T) B) (fun ch => ⟨⟨trivial, (hB _ _).1⟩, fun he t ht => ?_⟩) hc hp
  obtain ⟨-, h2, h3⟩ := Rel.union_rows (o := []) he
  rw [h3, List.map_append] at ht
  have same : old.map (Row.kept c) = old := (List.map_congr_left fun a ha => Row.kept_asIs (typed a ha).asIs).trans (List.map_id _)
  exact next _ t ((hB _ _).2 h2) (ht.symm.trans (((Rel.scan_rows hT).map _ |>.trans (.of_eq same)).append_right _))

end Merge

end Flowtract.GoogleSql.Core

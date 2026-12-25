import Flowtract.GoogleSql.Core.Agg.Basic
import Flowtract.GoogleSql.Core.Builtin

/-!
# Flowtract.GoogleSql.Core.Agg.Entry — what an aggregate function has to show

An aggregate function is a function of a list of argument rows. The list is what is left of the group after the
modifiers of the call (`Core.Agg.Mods`), in the order the function reads it; where nothing fixes the order, the engine
chooses it. A function added to `Core.Agg.Lib` is one `AggEntry` and the proof that it is `Ok`.

Two kinds:

* the value is defined for every list (`SUM` of NUMERIC, `BIT_AND`);
* **open**: only documented facts are known (`SUM` of FLOAT64, whose value depends on the order and the grouping of the
  additions; `STDDEV`; `APPROX_QUANTILES`). The engine then gives **any** value that has the facts, and a new one at every
  evaluation (`OpenAgg`). A proof can use the facts and nothing else.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: 集約関数 1 つの定義。
* `sig` — 引数の型の並びから決まる結果の型。
* `run` — 引数の行の並びから決まる値と、起こりうるエラー。1 つ目の引数は、値を定めきっていない関数のために、エンジンが選ぶ値。
* `sizes` — 測る大きさの種類。
* `safe` — 失敗しないために示すこと。 -/
structure AggEntry where
  text : String
  sig : List SqlType → Option SqlType
  run : Value → List Row → EDen
  sizes : List SizeKind := []
  safe : List Row → Prop := fun _ => True

/-- 意味: 集約関数の定義が、残りのモデルの前提を満たすこと。値は結果の型を持つ。起こりうるエラーが無ければ成功する。エラーは SQL の
エラーで、大きさのエラーは `sizes` の種類だけである。空の並びでは大きさのエラーは起こらない。`safe` なら、どの順に読んでも、
大きさのほかのエラーは起こらない。 -/
structure AggEntry.Ok (e : AggEntry) : Prop where
  typed : ∀ {ts t v rows}, e.sig ts = some t → (∀ r ∈ rows, Row.Typed r ts) →
    (e.run v rows).val.HasType t ∧ ((e.run v rows).ok = false → (e.run v rows).val = none)
  good : ∀ v rows, (e.run v rows).errs = [] → (e.run v rows).ok = true
  proper : ∀ {ts t v rows}, e.sig ts = some t → (∀ r ∈ rows, Row.Typed r ts) → ∀ x ∈ (e.run v rows).errs, x.ofPlan = false
  sized : ∀ v rows k, Err.size k ∈ (e.run v rows).errs → k ∈ e.sizes
  empty : ∀ v k, Err.size k ∉ (e.run v []).errs
  safe : ∀ {ts t v rows rows'}, e.sig ts = some t → (∀ r ∈ rows, Row.Typed r ts) → e.safe rows → rows'.Perm rows →
    ∀ x ∈ (e.run v rows').errs, ∃ k, x = .size k

/-- What a function gives, and the errors that are possible although it gives a value. -/
def settled (o : Except Err Value) (more : List Err) : EDen :=
  match o with
  | .ok v => ⟨v, true, more⟩
  | .error e => ⟨none, false, e :: more⟩

/-- Every function of this kind is `Ok` if its value is. -/
theorem AggEntry.Ok.settled {text : String} {sig : List SqlType → Option SqlType} {f : Value → List Row → Except Err Value}
    {more : List Row → List Err} {sizes : List SizeKind} {safe : List Row → Prop}
    (value : ∀ {ts t v rows}, sig ts = some t → (∀ r ∈ rows, Row.Typed r ts) → Judged (f v rows) t)
    (extra : ∀ rows, ∀ x ∈ more rows, x.ofPlan = false ∧ ∀ k, x ≠ .size k)
    (size : ∀ v rows k, f v rows = .error (.size k) → k ∈ sizes)
    (nil : ∀ v k, f v [] ≠ .error (.size k))
    (safely : ∀ {ts t v rows rows'}, sig ts = some t → (∀ r ∈ rows, Row.Typed r ts) → safe rows → rows'.Perm rows →
      more rows' = [] ∧ ∀ e, f v rows' = .error e → ∃ k, e = .size k) :
    (⟨text, sig, fun v rows => Core.settled (f v rows) (more rows), sizes, safe⟩ : AggEntry).Ok where
  typed {ts t v rows} hs ht := by
    have := value (v := v) hs ht
    simp only [Core.settled]
    split
    · rename_i h; rw [h] at this; exact ⟨this, nofun⟩
    · exact ⟨Value.null_hasType _, fun _ => rfl⟩
  good v rows := by
    simp only [Core.settled]
    split
    · exact fun _ => rfl
    · exact nofun
  proper {ts t v rows} hs ht x hx := by
    have := value (v := v) hs ht
    simp only [Core.settled] at hx
    split at hx
    · exact (extra _ x hx).1
    · rename_i h; rw [h] at this
      rcases List.mem_cons.1 hx with rfl | hx
      · exact this
      · exact (extra _ x hx).1
  sized v rows k hx := by
    simp only [Core.settled] at hx
    split at hx
    · exact absurd rfl ((extra _ _ hx).2 k)
    · rename_i h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact size _ _ _ h
      · exact absurd rfl ((extra _ _ hx).2 k)
  empty v k hx := by
    simp only [Core.settled] at hx
    split at hx
    · exact (extra _ _ hx).2 k rfl
    · rename_i h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact nil _ _ h
      · exact (extra _ _ hx).2 k rfl
  safe {ts t v rows rows'} hs ht hsafe hp x hx := by
    obtain ⟨h1, h2⟩ := safely (v := v) hs ht hsafe hp
    simp only [Core.settled, h1] at hx
    split at hx
    · cases hx
    · rename_i h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h2 _ h
      · cases hx

/-! ## Open functions -/

/-- 意味: 値を定めきっていない集約関数について、文書から分かっていること。
* `null` — 結果が NULL になる並び。
* `mayNull` — 結果が NULL のことも、NULL でないこともありうる並び。どちらでもない並びでは NULL でない。
* `fails` — 起こりうるエラー。空なら失敗しない。
* `fact` — 並びと、NULL でない結果との間に、いつも成り立つこと。
* `sample` — `fact` に合う結果の 1 つ。述べたことに無理が無いことを示す。 -/
structure OpenAgg where
  text : String
  sig : List SqlType → Option SqlType
  ret : SqlType
  null : List Row → Bool
  mayNull : List Row → Bool := fun _ => false
  fails : List Row → List Err := fun _ => []
  fact : List Row → Datum → Bool := fun _ _ => true
  sample : List Row → Datum := fun _ => ret.someValue

/-- 意味: 値 `d` が、結果の型を持ち、分かっていることに合うこと。 -/
def OpenAgg.Fits (o : OpenAgg) (rows : List Row) (d : Datum) : Prop := d.HasType o.ret ∧ o.fact rows d = true

instance {o : OpenAgg} {rows : List Row} {d : Datum} : Decidable (o.Fits rows d) := by unfold OpenAgg.Fits; infer_instance

/-- 意味: エンジンの選んだ値。分かっていることに合わなければ、合う値の 1 つ。合う値が見つからなければ「なし」。 -/
def OpenAgg.pick (o : OpenAgg) (v : Value) (rows : List Row) : Option Datum :=
  match v.filter fun d => decide (o.Fits rows d) with
  | some d => some d
  | none => if o.Fits rows (o.sample rows) then some (o.sample rows) else none

/-- 意味: 分かっていることだけから作る集約関数。NULL になる並びでは NULL、ほかでは、エンジンの選んだ、分かっていることに合う値。NULL もありうる並びでは、
エンジンは NULL も選べる。 -/
def OpenAgg.value (o : OpenAgg) (v : Value) (rows : List Row) : Except Err Value :=
  if o.null rows || (o.mayNull rows && v.isNone) then .ok none else
    match o.pick v rows with
    | some d => .ok (some d)
    | none => .error .argument

def OpenAgg.entry (o : OpenAgg) : AggEntry where
  text := o.text
  sig := o.sig
  run v rows := settled (o.value v rows) (o.fails rows)
  safe rows := o.fails rows = []

/-- 意味: 分かっていることに無理が無いこと。`fails` は行の順序によらず、SQL のエラーだけである。失敗しえない並びには、`fact` に合う結果がある。 -/
structure OpenAgg.Ok (o : OpenAgg) : Prop where
  ret : ∀ {ts t}, o.sig ts = some t → t = o.ret
  fails : ∀ rows, ∀ x ∈ o.fails rows, x.ofPlan = false ∧ ∀ k, x ≠ .size k
  perm : ∀ {rows rows' : List Row}, rows'.Perm rows → o.fails rows = [] → o.fails rows' = []
  sample : ∀ {ts t} {rows : List Row}, o.sig ts = some t → (∀ r ∈ rows, Row.Typed r ts) → o.null rows = false → o.fails rows = [] →
    o.Fits rows (o.sample rows)

theorem OpenAgg.pick_fits {o : OpenAgg} {v : Value} {rows : List Row} {d : Datum} (h : o.pick v rows = some d) : o.Fits rows d := by
  unfold OpenAgg.pick at h
  split at h
  · cases h
    rename_i h
    cases v with
    | none => cases h
    | some x =>
      simp only [Option.filter] at h
      split at h <;> cases h
      exact of_decide_eq_true ‹_›
  · split at h <;> cases h
    assumption

/-- **Every value with the facts is one the engine may choose.** -/
theorem OpenAgg.pick_any {o : OpenAgg} {rows : List Row} {d : Datum} (h : o.Fits rows d) : o.pick (some d) rows = some d := by
  simp [OpenAgg.pick, Option.filter, h]

theorem OpenAgg.Ok.entry {o : OpenAgg} (ok : o.Ok) : o.entry.Ok := by
  refine AggEntry.Ok.settled (fun {ts t v rows} hs _ => ?_) ok.fails (fun v rows k h => ?_) (fun v k h => ?_)
    (fun {ts t v rows rows'} hs ht hsafe hp => ⟨ok.perm hp hsafe, fun e he => ?_⟩)
  · cases ok.ret hs
    unfold OpenAgg.value
    split
    · exact Value.null_hasType _
    · split
      · exact hasType_some.2 (OpenAgg.pick_fits ‹_›).1
      · rfl
  · unfold OpenAgg.value at h; (repeat' split at h) <;> cases h
  · unfold OpenAgg.value at h; (repeat' split at h) <;> cases h
  · unfold OpenAgg.value at he
    split at he
    · cases he
    · rename_i hn
      split at he
      · cases he
      · rename_i hpick
        have := ok.sample hs (fun r hr => ht r (hp.mem_iff.1 hr)) (Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 hn)).1 (ok.perm hp hsafe)
        simp only [OpenAgg.pick] at hpick
        split at hpick
        · cases hpick
        · simp [this] at hpick

/-- 題名: 失敗しえない並びでは、値を定めきっていない集約関数も、分かっていることに合う値を返す

What a proof learns from an open function: NULL where it is NULL, and a value with the facts elsewhere. -/
theorem OpenAgg.Ok.known {o : OpenAgg} (ok : o.Ok) {ts : List SqlType} {t : SqlType} {rows : List Row} (hs : o.sig ts = some t)
    (ht : ∀ r ∈ rows, Row.Typed r ts) (hf : o.fails rows = []) (hn : o.null rows = false) (hm : o.mayNull rows = false) (v : Value) :
    ∃ d, o.entry.run v rows = .pure (some d) ∧ o.Fits rows d := by
  have hs' := ok.sample hs ht hn hf
  have : ∃ d, o.pick v rows = some d := by
    unfold OpenAgg.pick; split
    · exact ⟨_, rfl⟩
    · exact ⟨_, ite_eq_left hs'⟩
  obtain ⟨d, hd⟩ := this
  exact ⟨d, by simp [OpenAgg.entry, OpenAgg.value, settled, hn, hm, hd, hf, EDen.pure], OpenAgg.pick_fits hd⟩

end Flowtract.GoogleSql.Core

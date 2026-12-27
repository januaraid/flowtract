import Flowtract.GoogleSql.Core.Lib.Time.Interval

/-!
# Flowtract.GoogleSql.Core.Lib.Time.Range — RANGE functions

Source: the page "Range functions" of the documentation; `range.h` and `range.cc` of GoogleSQL for the steps `GENERATE_RANGE_ARRAY` accepts and for the last
part. A RANGE begins at its start and ends before its end; an end that is missing (`UNBOUNDED`) is no limit. A RANGE value does
not tell the type of its ends, so the functions that give an end, or cut a range into parts, carry the type.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: RANGE の関数。`make` は RANGE(a, b)、`contains` は RANGE_CONTAINS、`overlaps` は RANGE_OVERLAPS、`intersect` は RANGE_INTERSECT、
`startOpen` と `stopOpen` は RANGE_IS_START_UNBOUNDED と RANGE_IS_END_UNBOUNDED、`start` と `stop` は RANGE_START と RANGE_END、`split` は GENERATE_RANGE_ARRAY。 -/
inductive RangeFn where
  | make | contains | overlaps | intersect | startOpen | stopOpen
  | start (r : RangeOf) | stop (r : RangeOf) | split (r : RangeOf)
  deriving DecidableEq, Repr

/-- 意味: RANGE の両端の、値の型。 -/
def RangeOf.type : RangeOf → SqlType
  | .date => .date | .datetime => .datetime | .timestamp => .timestamp

def RangeOf.datum : RangeOf → Int → Datum
  | .date => .date | .datetime => .datetime | .timestamp => .timestamp

def RangeOf.of? : SqlType → Option RangeOf
  | .date => some .date | .datetime => some .datetime | .timestamp => some .timestamp | _ => none

/-- 意味: DATE、DATETIME、TIMESTAMP の値の、数としての値。 -/
def Datum.point : Datum → Option Int
  | .date d => some d | .datetime t => some t | .timestamp t => some t | _ => none

/-- The later of two starts, where a missing one is no limit; and the earlier of two ends. -/
def laterStart : Option Int → Option Int → Option Int
  | some a, some b => some (max a b)
  | none, b => b
  | a, none => a
def earlierStop : Option Int → Option Int → Option Int
  | some a, some b => some (min a b)
  | none, b => b
  | a, none => a

/-- 意味: 始まりが終わりより前であること。端が無ければ、その向きに限りが無い。 -/
def before : Option Int → Option Int → Bool
  | some a, some b => decide (a < b)
  | _, _ => true

/-- 意味: 始まり `c` が、始まり `a` より前でないこと。 -/
def startWithin (a c : Option Int) : Bool := match a, c with
  | some a, some c => decide (a ≤ c) | none, _ => true | some _, none => false
/-- 意味: 終わり `d` が、終わり `b` より後でないこと。 -/
def stopWithin (b d : Option Int) : Bool := match b, d with
  | some b, some d => decide (d ≤ b) | none, _ => true | some _, none => false

/-- The `k`-th end of a part: the start and `k` steps, always counted from the start. -/
def stepped (r : RangeOf) (a m d u : Int) (k : Nat) : Int :=
  match r with
  | .date => shiftDate .month a (m * k) + d * k
  | _ => shiftMicros .month a (m * k) + (d * dayMicros + u / 1000) * k

/-- 意味: 区切る幅として受け付ける INTERVAL。負でなく、0 でなく、月とほかの部分を混ぜず、DATE では日より細かくなく、TIMESTAMP では月を含まないもの。マイクロ秒より細かい
部分は使えない（BigQuery も失敗する。公開ソースの `range.cc` も同じ）。 -/
def stepOk (r : RangeOf) (m d u : Int) : Bool :=
  decide (0 ≤ m) && decide (0 ≤ d) && decide (0 ≤ u) && u % 1000 == 0 && !(m == 0 && d == 0 && u == 0) && match r with
    | .date => u == 0 && (m == 0 || d == 0)
    | .datetime => m == 0 || (d == 0 && u == 0)
    | .timestamp => m == 0

/-- The page names no largest array. BigQuery makes 1,048,576 parts and refuses 1,048,577 (observed), the limit the documentation gives for the other
functions that generate arrays. Only the parts of the result count: the generators of `range.h` hand out no last part that is left out. For steps of months the
count here is too high, but never near the limit.

意味: 範囲（`a` から `b` の前まで）を、`a` から一定の幅ずつに区切った並び。最後の半端な部分は、`last` のときだけ含む。1,048,576 個を超えるときはエラー。 -/
def parts (r : RangeOf) (a b m d u : Int) (last : Bool) : Except Fault (List (Int × Int)) :=
  if !stepOk r m d u then .error .argument
  else
    let width := match r with | .date => if m = 0 then d else 28 * m | _ => if m = 0 then d * dayMicros + u / 1000 else 28 * dayMicros * m
    if arrayMax < (if last then b - a + width - 1 else b - a) / width then .error .argument
    else .ok ((List.range ((b - a) / width).toNat.succ).filterMap fun k =>
      let x := stepped r a m d u k
      let y := stepped r a m d u (k + 1)
      if x < b then if y ≤ b then some (x, y) else if last then some (x, b) else none else none)

namespace RangeFn

def sig : RangeFn → List SqlType → Option SqlType
  | .make, [a, b] => if a = b then (RangeOf.of? a).map .range else none
  | .contains, [.range r, b] => if b = .range r ∨ b = r.type then some .bool else none
  | .overlaps, [.range r, .range r'] => if r = r' then some .bool else none
  | .intersect, [.range r, .range r'] => if r = r' then some (.range r) else none
  | .startOpen, [.range _] | .stopOpen, [.range _] => some .bool
  | .start r, [.range r'] | .stop r, [.range r'] => if r = r' then some r.type else none
  | .split r, [.range r', .interval] | .split r, [.range r', .interval, .bool] => if r = r' then some (.array (.range r)) else none
  | _, _ => none

def ofs : List RangeOf := [.date, .datetime, .timestamp]

def forms : RangeFn → List (List SqlType)
  | .make => ofs.map fun r => [r.type, r.type]
  | .contains => ofs.map (fun r => [.range r, .range r]) ++ ofs.map fun r => [.range r, r.type]
  | .overlaps | .intersect => ofs.map fun r => [.range r, .range r]
  | .startOpen | .stopOpen => ofs.map fun r => [.range r]
  | .start r | .stop r => [[.range r]]
  | .split r => [[.range r, .interval], [.range r, .interval, .bool]]

/-- 意味: 始まりが終わりより前なら、その RANGE。そうでなければエラー。 -/
def ordered (a b : Option Int) : Except Err Value :=
  if before a b then .ok (some (.range a b)) else .error .argument

/-- 意味: 区切った並びを、RANGE の配列にしたもの。 -/
def splitOf (r : RangeOf) (a b m d u : Int) (last : Bool) : Except Err Value :=
  match parts r a b m d u last with
  | .ok l =>
    let v : Datum := .arr (l.map fun x => some (.range (some x.1) (some x.2)))
    if v.HasType (.array (.range r)) then .ok (some v) else .error .argument
  | .error _ => .error .argument

/-- 意味: NULL でない引数での値。 -/
def on : RangeFn → List Datum → Except Err Value
  | .contains, [.range a b, .range c d] => .ok (some (.bool (startWithin a c && stopWithin b d)))
  | .contains, [.range a b, x] => match x.point with
    | some x => .ok (some (.bool ((a.all (· ≤ x)) && b.all (x < ·))))
    | none => .error .typeMismatch
  | .overlaps, [.range a b, .range c d] => .ok (some (.bool (before (laterStart a c) (earlierStop b d))))
  | .intersect, [.range a b, .range c d] => ordered (laterStart a c) (earlierStop b d)
  | .startOpen, [.range a _] => .ok (some (.bool a.isNone))
  | .stopOpen, [.range _ b] => .ok (some (.bool b.isNone))
  | .start r, [.range a _] => .ok (a.map r.datum)
  | .stop r, [.range _ b] => .ok (b.map r.datum)
  | .split r, [.range (some a) (some b), .interval m d u] => splitOf r a b m d u true
  | .split r, [.range (some a) (some b), .interval m d u, .bool last] => splitOf r a b m d u last
  | .split _, [.range _ _, .interval ..] | .split _, [.range _ _, .interval .., .bool _] => .error .argument
  | _, _ => .error .typeMismatch

/-- 意味: 関数の値。RANGE(a, b) では、NULL は端が無いことを表す。ほかの関数では、引数の 1 つでも NULL なら NULL。 -/
def app : RangeFn → List Value → Except Err Value
  | .make, [a, b] => ordered (a.bind Datum.point) (b.bind Datum.point)
  | .make, _ => .error .typeMismatch
  | f, vs => strictN (on f) vs

/-- 意味: 引数の型が合えば失敗しない関数。 -/
def total : RangeFn → Bool
  | .make | .intersect | .split _ => false
  | _ => true

theorem point_typed {r : RangeOf} {d : Datum} (h : d.HasType r.type) : ∃ x, d.point = some x ∧ r.min ≤ x ∧ x ≤ r.max := by
  cases r <;> cases d <;> simp only [Datum.HasType, RangeOf.type] at h <;> exact ⟨_, rfl, h⟩

theorem ordered_judged {r : RangeOf} {a b : Option Int} (ha : ∀ x, a = some x → r.min ≤ x ∧ x ≤ r.max)
    (hb : ∀ x, b = some x → r.min ≤ x ∧ x ≤ r.max) : Judged (ordered a b) (.range r) := by
  unfold ordered
  split
  · rename_i h
    refine hasType_some.2 ⟨ha, hb, ?_⟩
    rintro x rfl y rfl
    simpa [before] using h
  · rfl

theorem split_judged {r : RangeOf} {a b m d u : Int} {last : Bool} : Judged (splitOf r a b m d u last) (.array (.range r)) := by
  unfold splitOf
  split
  · dsimp only; split
    · exact hasType_some.2 ‹_›
    · rfl
  · rfl

theorem datum_typed {r : RangeOf} {x : Int} (h : r.min ≤ x ∧ x ≤ r.max) : (r.datum x).HasType r.type := by
  cases r <;> exact h

/-- The value of a function that is strict, on values of its types. -/
theorem on_judged {f : RangeFn} (hf : f ≠ .make) {ts : List SqlType} {u : SqlType} {ds : List Datum} (hs : f.sig ts = some u)
    (ht : Row.Typed (ds.map some) ts) : Judged (on f ds) u ∧ (f.total = true → ∃ v, on f ds = .ok v) := by
  unfold sig at hs
  split at hs
  · exact absurd rfl hf
  · split at hs <;> cases hs
    rename_i r b h
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_some_two ht
    cases x <;> simp only [Datum.HasType] at hx
    rcases h with rfl | rfl
    · cases y <;> simp only [Datum.HasType] at hy
      exact ⟨hasType_some.2 trivial, fun _ => ⟨_, rfl⟩⟩
    · obtain ⟨z, hz, -⟩ := point_typed hy
      cases r <;> cases y <;> simp only [Datum.HasType, RangeOf.type] at hy <;> exact ⟨hasType_some.2 trivial, fun _ => ⟨_, rfl⟩⟩
  · split at hs <;> cases hs
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_some_two ht
    cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy
    exact ⟨hasType_some.2 trivial, fun _ => ⟨_, rfl⟩⟩
  · split at hs <;> cases hs
    rename_i h
    subst h
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_some_two ht
    cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy
    refine ⟨ordered_judged ?_ ?_, nofun⟩
    · rename_i a _ c _
      intro x h
      cases a <;> cases c <;> simp only [laterStart, reduceCtorEq, Option.some.injEq] at h
      · exact hy.1 _ (h ▸ rfl)
      · exact hx.1 _ (h ▸ rfl)
      · have := hx.1 _ rfl; have := hy.1 _ rfl; omega
    · rename_i _ b _ d
      intro x h
      cases b <;> cases d <;> simp only [earlierStop, reduceCtorEq, Option.some.injEq] at h
      · exact hy.2.1 _ (h ▸ rfl)
      · exact hx.2.1 _ (h ▸ rfl)
      · have := hx.2.1 _ rfl; have := hy.2.1 _ rfl; omega
  iterate 2
    · cases hs
      obtain ⟨x, rfl, hx⟩ := typed_some_one ht
      cases x <;> simp only [Datum.HasType] at hx
      exact ⟨hasType_some.2 trivial, fun _ => ⟨_, rfl⟩⟩
  iterate 2
    · split at hs <;> cases hs
      rename_i h
      subst h
      obtain ⟨x, rfl, hx⟩ := typed_some_one ht
      cases x <;> simp only [Datum.HasType] at hx
      rename_i a b
      refine ⟨?_, fun _ => ⟨_, rfl⟩⟩
      first
        | (cases a with
           | none => exact Value.null_hasType _
           | some a => exact hasType_some.2 (datum_typed (hx.1 _ rfl)))
        | (cases b with
           | none => exact Value.null_hasType _
           | some b => exact hasType_some.2 (datum_typed (hx.2.1 _ rfl)))
  · split at hs <;> cases hs
    obtain ⟨x, y, rfl, hx, hy⟩ := typed_some_two ht
    cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy
    rename_i a b _ _ _
    refine ⟨?_, nofun⟩
    cases a <;> cases b <;> first | rfl | exact split_judged
  · split at hs <;> cases hs
    obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := typed_some_three ht
    cases x <;> simp only [Datum.HasType] at hx <;> cases y <;> simp only [Datum.HasType] at hy <;> cases z <;>
      simp only [Datum.HasType] at hz
    rename_i a b _ _ _ _
    refine ⟨?_, nofun⟩
    cases a <;> cases b <;> first | rfl | exact split_judged
  · cases hs

theorem app_judged {f : RangeFn} {ts : List SqlType} {u : SqlType} {vs : List Value} (hs : f.sig ts = some u) (ht : Row.Typed vs ts) :
    Judged (f.app vs) u ∧ (f.total = true → ∃ v, f.app vs = .ok v) := by
  by_cases hf : f = .make
  · subst hf
    unfold sig at hs
    split at hs <;> first | contradiction | skip
    · split at hs
      · rename_i a b _ h
        subst h
        obtain ⟨v, w, rfl, hv, hw⟩ := typed_two ht
        cases hr : RangeOf.of? a with
        | none => rw [hr] at hs; cases hs
        | some r =>
          rw [hr] at hs; cases hs
          have ha : a = r.type := by cases a <;> cases hr <;> rfl
          subst ha
          have key : ∀ {v : Value}, v.HasType r.type → ∀ x, v.bind Datum.point = some x → r.min ≤ x ∧ x ≤ r.max := by
            intro v hv x hx
            rcases hv.cases with rfl | ⟨d, rfl, hd⟩
            · cases hx
            · obtain ⟨y, h1, h2⟩ := point_typed hd
              cases h1.symm.trans hx; exact h2
          exact ⟨ordered_judged (key hv) (key hw), nofun⟩
      · cases hs
  · have e : f.app vs = strictN (on f) vs := by cases f <;> first | exact absurd rfl hf | rfl
    rw [e]
    rcases strictN_cases (f := on f) ht with h | ⟨ds, rfl, h⟩
    · rw [h]; exact ⟨Value.null_hasType _, fun _ => ⟨_, rfl⟩⟩
    · rw [h]; exact on_judged hf hs ht

theorem ordered_size {a b : Option Int} {k : SizeKind} : ordered a b ≠ .error (.size k) := by
  unfold ordered; split <;> (intro h; cases h)
theorem split_size {r : RangeOf} {a b m d u : Int} {last : Bool} {k : SizeKind} : splitOf r a b m d u last ≠ .error (.size k) := by
  unfold splitOf; dsimp only; (repeat' split) <;> (intro h; cases h)

theorem app_size {f : RangeFn} {vs : List Value} {k : SizeKind} : f.app vs ≠ .error (.size k) := by
  have hon : ∀ ds, on f ds ≠ .error (.size k) := by
    intro ds
    unfold on
    (repeat' split) <;> first | exact ordered_size | exact split_size | (intro h; cases h)
  unfold app
  split
  · exact ordered_size
  · intro h; cases h
  · intro h
    obtain ⟨ds, h⟩ := strictN_size h
    exact hon ds h

def name : RangeFn → String
  | .make => "RANGE" | .contains => "RANGE_CONTAINS" | .overlaps => "RANGE_OVERLAPS" | .intersect => "RANGE_INTERSECT"
  | .startOpen => "RANGE_IS_START_UNBOUNDED" | .stopOpen => "RANGE_IS_END_UNBOUNDED" | .start _ => "RANGE_START" | .stop _ => "RANGE_END"
  | .split _ => "GENERATE_RANGE_ARRAY"

def of? : RangeFn → Option RangeOf
  | .start r | .stop r | .split r => some r
  | _ => none

def ofCtor (r : RangeOf) : Ctor := .mk (match r with | .date => "date" | .datetime => "datetime" | .timestamp => "timestamp") []

def ctor (f : RangeFn) : Ctor :=
  .mk (match f with
    | .make => "make" | .contains => "contains" | .overlaps => "overlaps" | .intersect => "intersect" | .startOpen => "startOpen"
    | .stopOpen => "stopOpen" | .start _ => "start" | .stop _ => "stop" | .split _ => "split") (f.of?.toList.map ofCtor)

def code (f : RangeFn) : List Nat := f.ctorIdx :: f.of?.toList.map RangeOf.ctorIdx

theorem code_inj {f g : RangeFn} (h : code f = code g) : f = g := by
  cases f <;> cases g <;> first
    | rfl
    | (cases h; done)
    | (rename_i a b; cases a <;> cases b <;> first | rfl | (cases h; done))

theorem forms_all {f : RangeFn} {ts : List SqlType} {u : SqlType} (hs : f.sig ts = some u) : ts ∈ f.forms := by
  unfold sig at hs
  split at hs
  · split at hs
    · rename_i a b h
      subst h
      cases a <;> first | (cases hs; done) | decide
    · cases hs
  · split at hs
    · rename_i r b h
      rcases h with rfl | rfl <;> cases r <;> decide
    · cases hs
  all_goals first
    | (cases hs; done)
    | (split at hs
       · rename_i r r' h; subst h; cases r <;> decide
       · cases hs)
    | (rename_i r; cases r <;> decide)

end RangeFn

instance : Family RangeFn where
  sig := RangeFn.sig
  forms := RangeFn.forms
  app := RangeFn.app
  total := RangeFn.total
  text := RangeFn.name
  code := RangeFn.code
  ctor := RangeFn.ctor
  forms_all hs _ := RangeFn.forms_all hs
  code_inj := RangeFn.code_inj
  typed hs ht h := by have := (RangeFn.app_judged hs ht).1; rwa [h] at this
  totals hs ht hf := (RangeFn.app_judged hs ht).2 hf
  proper hs ht h := by have := (RangeFn.app_judged hs ht).1; rwa [h] at this
  size h := absurd h RangeFn.app_size
  statics hs ht hf h := by obtain ⟨v, h1⟩ := (RangeFn.app_judged hs ht).2 hf; rw [h1] at h; cases h

namespace RangeFn

/-! ### Values of the documentation

2020-01-01 is the day 18262, 2022-12-01 the day 19327. -/

example : app .make [some (.date 19327), some (.date 19357)] = .ok (some (.range (some 19327) (some 19357))) := rfl
example : app .make [some (.date 19327), none] = .ok (some (.range (some 19327) none)) := rfl
example : app .make [some (.date 5), some (.date 5)] = .error .argument := rfl
example : app .contains [some (.range (some 5) (some 9)), some (.date 9)] = .ok (some (.bool false)) := rfl
example : app .contains [some (.range (some 5) none), some (.range (some 6) (some 9))] = .ok (some (.bool true)) := rfl
example : app .overlaps [some (.range (some 5) (some 9)), some (.range (some 9) (some 12))] = .ok (some (.bool false)) := rfl
example : app .intersect [some (.range (some 5) (some 9)), some (.range none (some 7))] = .ok (some (.range (some 5) (some 7))) := rfl
example : app (.start .date) [some (.range none (some 7))] = .ok none := rfl
example : app (.split .date) [some (.range (some 18262) (some 18267)), some (.interval 0 2 0)] =
    .ok (some (.arr [some (.range (some 18262) (some 18264)), some (.range (some 18264) (some 18266)), some (.range (some 18266) (some 18267))])) := rfl
example : app (.split .date) [some (.range (some 18262) (some 18267)), some (.interval 0 2 0), some (.bool false)] =
    .ok (some (.arr [some (.range (some 18262) (some 18264)), some (.range (some 18264) (some 18266))])) := rfl
-- from 2020-01-31, one month at a time: 2020-02-29, 2020-03-31
example : app (.split .date) [some (.range (some 18292) (some 18352)), some (.interval 1 0 0)] =
    .ok (some (.arr [some (.range (some 18292) (some 18321)), some (.range (some 18321) (some 18352))])) := rfl

end RangeFn
end Flowtract.GoogleSql.Core

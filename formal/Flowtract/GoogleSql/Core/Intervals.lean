import Flowtract.GoogleSql.Core.Check

/-!
# Flowtract.GoogleSql.Core.Intervals — where an INTERVAL can come from in an expression

BigQuery keeps nanoseconds in an INTERVAL, the model whole microseconds. What matters is therefore which functions make an INTERVAL out of something
else. The answer is a theorem about the types of all functions (`Fn.interval_from`): a function that is added and gives an INTERVAL is either one of
the kinds below, or the proof fails.
-/

namespace Flowtract.GoogleSql.Core

mutual
/-- 意味: 型が INTERVAL か、要素か項目に INTERVAL を持つこと。 -/
def SqlType.hasInterval : SqlType → Bool
  | .interval => true
  | .array a => a.hasInterval
  | .struct fs => SqlType.anyInterval fs
  | _ => false
/-- 意味: STRUCT の項目 `fs` のどれかの型が、INTERVAL を持つこと。 -/
def SqlType.anyInterval : List (String × SqlType) → Bool
  | [] => false
  | f :: fs => f.2.hasInterval || SqlType.anyInterval fs
end

/-- A conversion whose target has an INTERVAL counts also where the source has one: another field of the same STRUCT can be a text.

意味: 関数が、文字列から INTERVAL を作りうる型の変換であること。STRUCT と配列の中の変換（`castNested`、`castInner`）も含む。 -/
def Fn.readsInterval : Fn → Bool
  | .builtin (.cast .stringToInterval) => true
  | .builtin (.typed f) => match f.kind with
    | .castTo t | .castNested t | .castInner t => t.hasInterval
    | _ => false
  | _ => false

/-- 意味: 関数が作る INTERVAL が、引数の INTERVAL の細かさのほかには、マイクロ秒より細かくなりえないこと。INTERVAL の関数と演算（個数、日付や時刻の差から作るもの。
割り算の、マイクロ秒より細かい端数は、BigQuery が切り捨てる）と、値を返さない `ERROR`。 -/
def Fn.makesMicros : Fn → Bool
  | .lib (.interval _) | .lib (.other (.raised _)) => true
  | .builtin (.typed f) => match f.kind with
    | .raiseAs _ => true
    | _ => false
  | _ => false

/-! ## No other function makes one -/

/-- 意味: 引数の型のどれかに INTERVAL があること。 -/
private def Some (ts : List SqlType) : Prop := ∃ t ∈ ts, t.hasInterval = true

private theorem of_mem {ts : List SqlType} {u : SqlType} (h : u ∈ ts) (hu : u.hasInterval = true) : Some ts := ⟨u, h, hu⟩

mutual
private theorem conv_to : ∀ (c : Conv) (t u : SqlType), c.to t = some u → u.hasInterval = true → t.hasInterval = true
  | .keep, t, u, h, hu => by cases h; exact hu
  | .toFloat, t, u, h, hu => by cases t <;> cases h <;> cases hu
  | .by f, t, u, h, hu => by
    simp only [Conv.to, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    cases f <;> cases hu
  | .elems c, t, u, h, hu | .full c, t, u, h, hu => by
    cases t <;> try cases h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    have := conv_to c _ v hv hu
    exact this
  | .struct c, t, u, h, hu => by
    cases t <;> try cases h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    exact conv_fields c _ v hv hu
  | .limited l _ _ _, t, u, h, hu => by
    simp only [Conv.to, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hu
  | .empty, t, u, h, _ | .field _ _ _, t, u, h, _ | .needed _ _ _, t, u, h, _ => by cases t <;> cases h
private theorem conv_fields : ∀ (c : Conv) (fs gs : List (String × SqlType)), c.fieldsTo fs = some gs → SqlType.anyInterval gs = true →
    SqlType.anyInterval fs = true
  | .empty, fs, gs, h, hu => by cases fs <;> cases h; cases hu
  | .field n c rest, fs, gs, h, hu | .needed n c rest, fs, gs, h, hu => by
    cases fs with
    | nil => cases h
    | cons f fs =>
      obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨us, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [SqlType.anyInterval, Bool.or_eq_true] at hu ⊢
      exact hu.imp (conv_to c _ u h1) (conv_fields rest _ us h2)
  | .keep, fs, gs, h, _ | .toFloat, fs, gs, h, _ | .by _, fs, gs, h, _ | .elems _, fs, gs, h, _ | .struct _, fs, gs, h, _
  | .limited .., fs, gs, h, _ | .full _, fs, gs, h, _ => by cases fs <;> cases h
end

private theorem any_iff {fs : List (String × SqlType)} : SqlType.anyInterval fs = true ↔ ∃ f ∈ fs, f.2.hasInterval = true := by
  induction fs with
  | nil => simp [SqlType.anyInterval]
  | cons f fs ih => simp [SqlType.anyInterval, ih]

private theorem listed {l : List (List SqlType × SqlType)} {ts : List SqlType} {u : SqlType} (h : l.lookup ts = some u)
    (hl : ∀ p ∈ l, p.2.hasInterval = true → p.1.any SqlType.hasInterval = true) (hu : u.hasInterval = true) : Some ts := by
  obtain ⟨t, ht, h2⟩ := List.any_eq_true.1 (hl _ (Checked.lookup_find h).1 hu)
  exact ⟨t, ht, h2⟩

private theorem number_from {f : NumberFn} {ts : List SqlType} {u : SqlType} (h : NumberFn.sig f ts = some u) (hu : u.hasInterval = true) : Some ts := by
  cases f <;> simp only [NumberFn.sig, NumberFn.same] at h <;> repeat' split at h
  all_goals first
    | cases h; done
    | (simp only [Option.some.injEq] at h; subst h; first | (cases hu; done) | exact of_mem (by simp_all) hu)

private theorem arr_from {f : ArrFn} {ts : List SqlType} {u : SqlType} (h : ArrFn.sig f ts = some u) (hu : u.hasInterval = true) : Some ts := by
  unfold ArrFn.sig at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (simp only [Option.some.injEq] at h; subst h; first
        | (cases hu; done)
        | exact ⟨_, .head _, hu⟩)

private theorem time_from {f : TimeFn} {ts : List SqlType} {u : SqlType} (h : Checked.sig f ts = some u) (hu : u.hasInterval = true) : Some ts := by
  refine listed h (fun p hp hi => absurd hi ?_) hu
  cases f <;> simp only [Checked.table, TimeFn.table] at hp <;> (repeat' split at hp) <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  all_goals (repeat' (rcases hp with hp | hp)) <;> first | exact nofun | (cases hp; done) | (subst hp; exact nofun)

private theorem text_from {f : TextFn} {ts : List SqlType} {u : SqlType} (h : f.rule.sig ts = some u) (hu : u.hasInterval = true) : Some ts := by
  cases f <;> exact listed h (by decide) hu

private theorem hash_from {f : HashFn} {ts : List SqlType} {u : SqlType} (h : f.rule.sig ts = some u) (hu : u.hasInterval = true) : Some ts := by
  cases f <;> exact listed h (by decide) hu

private theorem range_from {f : RangeFn} {ts : List SqlType} {u : SqlType} (h : RangeFn.sig f ts = some u) (hu : u.hasInterval = true) : Some ts := by
  have of : ∀ r : RangeOf, r.type.hasInterval = false := by intro r; cases r <;> rfl
  unfold RangeFn.sig at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (simp only [Option.some.injEq] at h; subst h; first | (cases hu; done) | (simp [of] at hu; done))
    | (obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; cases hu)

private theorem other_from {f : OtherFn} {ts : List SqlType} {u : SqlType} (h : OtherFn.sig f ts = some u) (hu : u.hasInterval = true) :
    Some ts ∨ (Fn.lib (.other f)).makesMicros = true := by
  unfold OtherFn.sig at h
  repeat' split at h
  all_goals first
    | cases h; done
    | exact .inr rfl
    | (simp only [Option.some.injEq] at h; subst h; first
        | (cases hu; done)
        | exact .inl ⟨_, .head _, hu⟩)

private theorem nested_from {f : NestedFn} {ts : List SqlType} {u : SqlType} (h : NestedFn.sig f ts = some u) (hu : u.hasInterval = true) : Some ts := by
  unfold NestedFn.sig at h
  split at h
  · exact ⟨_, .head _, conv_to _ _ _ h hu⟩
  · rename_i l
    have of : ∀ l : TypeLimit, l.type.hasInterval = false := by
      intro l
      cases l with
      | digits b => cases b <;> rfl
      | _ => rfl
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rw [of] at hu; cases hu
  · cases h

/-- 意味: 引数の型 `ts` の値の並びの 1 つ。 -/
private def values (ts : List SqlType) : List Value := ts.map fun t => some t.someValue

/-- For a function whose values are not fixed, the type of the result is `ret` of any arguments. -/
private theorem ret_of {e : Entry} (ok : e.Ok) {ts : List SqlType} {u : SqlType} (h : e.sig ts = some u) : e.ret (values ts) = u :=
  ok.ret h (by
    unfold values
    clear h
    induction ts with
    | nil => trivial
    | cons t ts ih => exact ⟨SqlType.someValue_hasType t, ih⟩) (by simp [values])

private theorem byFirst_none {a b : SqlType} (ha : a.hasInterval = false) (hb : b.hasInterval = false) (vs : List Value) :
    (byFirst a b vs).hasInterval = false := by
  unfold byFirst; split <;> assumption

private theorem byFirst_same (a : SqlType) (vs : List Value) : byFirst a a vs = a := by unfold byFirst; split <;> rfl

private theorem same_none : (∀ b, (TextFact.same b).hasInterval = false) ∧ ∀ b, (SqlType.array (TextFact.same b)).hasInterval = false := by decide

private theorem groups_from {t : SqlType} {l ts : List SqlType} {u : SqlType} (h : (BuiltinFn.typed ⟨.groups t, l⟩).sig ts = some u)
    (hu : t.hasInterval = true) : False := by
  have key : ∀ a : SqlType, a.hasInterval = false → TypedFact.groupsOf a t = false := by
    intro a ha
    cases t with
    | «struct» fs =>
      obtain ⟨p, hp, hi⟩ := any_iff.1 (show SqlType.anyInterval fs = true from hu)
      simp only [TypedFact.groupsOf, Bool.and_eq_false_iff, List.all_eq_false]
      refine .inr ⟨p, hp, fun e => ?_⟩
      rw [eq_of_beq e, ha] at hi; cases hi
    | _ => rfl
  have wf : TypedFact.wellFormed (.groups t) l = false := by
    unfold TypedFact.wellFormed
    split <;> first | rfl | contradiction | (rename_i e; cases e; exact key _ rfl)
  change (if ts ∈ (if TypedFact.wellFormed (.groups t) l then [l] else []) ∨ (4 < ts.length ∧ false = true) then _ else none) = some u at h
  simp [wf] at h

private theorem builtin_from {f : BuiltinFn} {ts : List SqlType} {u : SqlType} (h : f.sig ts = some u) (hu : u.hasInterval = true) :
    Some ts ∨ (Fn.builtin f).readsInterval = true ∨ (Fn.builtin f).makesMicros = true := by
  have hr := ret_of f.ok h
  have no (h0 : (f.entry.ret (values ts)).hasInterval = false) : False := by rw [hr, hu] at h0; cases h0
  cases f with
  | text f => exact (no (by cases f <;> first | rfl | exact same_none.1 _ | exact same_none.2 _)).elim
  | number f =>
    obtain ⟨-, us, rfl⟩ := NumberFact.sig_head h
    exact .inl ⟨u, .head _, hu⟩
  | arr f =>
    refine .inl ?_
    change ArrFact.sig f ts = some u at h
    unfold ArrFact.sig at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (simp only [Option.some.injEq] at h; subst h; first | (cases hu; done) | exact ⟨_, .head _, hu⟩)
  | time f => exact (no (by cases f <;> rfl)).elim
  | cast f =>
    cases f
    case stringToInterval => exact .inr (.inl rfl)
    all_goals exact (no rfl).elim
  | json f => exact (no (by cases f <;> exact byFirst_none rfl rfl _)).elim
  | other f => exact (no (by cases f <;> exact byFirst_none rfl rfl _)).elim
  | geo f => exact (no (by cases f <;> exact byFirst_none rfl rfl _)).elim
  | crypt f => exact (no (by cases f <;> exact byFirst_none rfl rfl _)).elim
  | sketch f => exact (no (by cases f <;> exact byFirst_none rfl rfl _)).elim
  | typed f =>
    obtain ⟨k, l⟩ := f
    cases k <;> first
      | exact (no (byFirst_none rfl rfl _)).elim
      | (refine .inr (.inr rfl); done)
      | (have e := (byFirst_same _ _).symm.trans hr; subst e; exact .inr (.inl hu))
      | (have e := (byFirst_same _ _).symm.trans hr; subst e; exact (groups_from h hu).elim)
  | twofold f =>
    obtain ⟨rfl, h, -⟩ := TwofoldFact.sig_iff h
    refine .inl ?_
    cases f with
    | slice t => exact arr_from (f := .slice) h hu
    | dates p => exact time_from (f := .dates p) h hu
    | dateOfParts => exact time_from (f := .dateOfParts) h hu
    | datetimeOfParts => exact time_from (f := .datetimeOfParts) h hu
    | timeOfParts => exact time_from (f := .timeOfParts) h hu
    | rangeBucket t => exact number_from (f := .rangeBucket) h hu

/-- 題名: INTERVAL を持つ値を、INTERVAL を持たない引数から作るのは、文字列からの変換と、マイクロ秒より細かい値を作らない関数だけである -/
theorem Fn.interval_from {f : Fn} {ts : List SqlType} {u : SqlType} (h : f.sig ts = some u) (hu : u.hasInterval = true) :
    (∃ t ∈ ts, t.hasInterval = true) ∨ f.readsInterval = true ∨ f.makesMicros = true := by
  cases f with
  | lib f => cases f with
    | text f => exact .inl (text_from h hu)
    | time f => exact .inl (time_from h hu)
    | number f => exact .inl (number_from h hu)
    | arr f => exact .inl (arr_from h hu)
    | cast f =>
      simp only [Fn.sig, Family.sig, CastFn.sig, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨-, rfl⟩ := h
      cases f <;> cases hu
    | other f => exact (other_from h hu).imp_right .inr
    | interval f => exact .inr (.inr rfl)
    | range f => exact .inl (range_from h hu)
    | nested f => exact .inl (nested_from h hu)
    | hash f => exact .inl (hash_from h hu)
  | builtin f => exact builtin_from h hu
  | field i =>
    unfold Fn.sig at h
    split at h <;> first | contradiction | skip
    rename_i hf
    cases hf
    refine .inl ⟨_, .head _, ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
    exact any_iff.2 ⟨p, hp, hu⟩
  | «struct» names =>
    refine .inl ?_
    simp only [Fn.sig, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    obtain ⟨p, hp, hi⟩ := any_iff.1 (show SqlType.anyInterval (names.zip ts) = true from hu)
    exact ⟨p.2, (List.of_mem_zip hp).2, hi⟩
  | offset =>
    unfold Fn.sig at h
    split at h <;> first | contradiction | skip
    cases h
    exact .inl ⟨_, .head _, hu⟩
  | _ =>
    unfold Fn.sig at h
    repeat' split at h
    all_goals first
      | cases h; done
      | contradiction
      | (simp only [Option.some.injEq] at h; subst h; cases hu)

private theorem agg_lib_from {f : AggLib} {ts : List SqlType} {u : SqlType} (h : f.entry.sig ts = some u) (hu : u.hasInterval = true) : Some ts := by
  cases f with
  | sketch k =>
    have h : (if k.takes ts = true then some k.ret else none) = some u := h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    cases k <;> cases hu
  | join b =>
    have h : (if ts = [if b then .bytes else .string] ∨ ts = [if b then .bytes else .string, if b then .bytes else .string] then
      some (if b then SqlType.bytes else .string) else none) = some u := h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    cases b <;> cases hu
  | approxTopCount t =>
    have h : (if ts = [t, .int64] ∧ t.isArray = false then some (SqlType.array (.struct [("value", t), ("count", .int64)])) else none) = some u := h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    simp only [SqlType.hasInterval, SqlType.anyInterval, Bool.or_false] at hu
    exact ⟨t, .head _, hu⟩
  | approxTopSum t w =>
    have h : (if ts = [t, w, .int64] ∧ t.isArray = false ∧ (w = .int64 ∨ w = .numeric ∨ w = .bignumeric ∨ w = .float64) then
      some (SqlType.array (.struct [("value", t), ("sum", w)])) else none) = some u := h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    simp only [SqlType.hasInterval, SqlType.anyInterval, Bool.or_false, Bool.or_eq_true] at hu
    exact hu.elim (fun h => ⟨t, .head _, h⟩) fun h => ⟨w, .tail _ (.head _), h⟩
  | concat =>
    match ts, h with
    | [.array t], h =>
      have h : some (SqlType.array t) = some u := h
      cases h
      exact ⟨_, .head _, hu⟩
  | _ =>
    simp only [AggLib.entry, countIfEntry, sumEntry, avgEntry, bitEntry, extremeEntry, OpenAgg.entry, sumFloat, avgFloat,
      avgInterval, statAgg, pairAgg, Core.approxCount, Core.approxQuantiles] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (simp only [Option.some.injEq] at h; subst h; first
          | (cases hu; done)
          | (rename_i e; obtain ⟨rfl, -⟩ := e; exact ⟨_, .head _, hu⟩)
          | exact ⟨_, .head _, hu⟩
          | (subst_vars; exact ⟨_, .head _, hu⟩))

/-- 題名: 集計関数の結果が INTERVAL を持つのは、引数が INTERVAL を持つときと、契約を宣言した外部の関数だけである -/
theorem AggFn.interval_from {D : Decls} {a : AggFn} {ts : List SqlType} {u : SqlType} (h : a.type? D ts = some u) (hu : u.hasInterval = true) :
    (∃ t ∈ ts, t.hasInterval = true) ∨ a.external = true := by
  induction a generalizing ts with
  | of m a ih =>
    simp only [AggFn.type?, Option.ite_none_right_eq_some] at h
    refine (ih h.2).imp_left fun ⟨t, ht, hi⟩ => ⟨t, List.mem_of_mem_take ht, hi⟩
  | ext => exact .inr rfl
  | lib f => exact .inl (agg_lib_from h hu)
  | _ =>
    refine .inl ?_
    simp only [AggFn.type?] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (simp only [Option.some.injEq] at h; subst h; first
          | (cases hu; done)
          | exact ⟨_, .head _, hu⟩
          | (rename_i e; obtain ⟨rfl, -⟩ := e; exact ⟨_, .head _, hu⟩)
          | (rename_i e; obtain ⟨rfl, _⟩ | ⟨rfl, _⟩ := e <;> exact ⟨_, .head _, hu⟩))

private theorem pos_from {f : PosFn} {ts : List SqlType} {u : SqlType} (h : f.type? ts = some u) (hu : u.hasInterval = true) : Some ts := by
  have fresh : ∀ f : FreshFn, f.type.hasInterval = false := by intro f; cases f <;> rfl
  unfold PosFn.type? at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (simp only [Option.some.injEq] at h; subst h; first
          | (cases hu; done)
          | (rw [fresh] at hu; cases hu; done)
          | exact ⟨_, .head _, hu⟩
          | (rename_i e; obtain ⟨rfl, -⟩ := e; exact ⟨_, .head _, hu⟩)
          | (rename_i e; obtain ⟨rfl, _⟩ | ⟨rfl, _⟩ := e <;> exact ⟨_, .head _, hu⟩))

/-- 題名: ウィンドウ関数の結果が INTERVAL を持つのは、引数が INTERVAL を持つときと、契約を宣言した外部の関数だけである -/
theorem WinFn.interval_from {D : Decls} {w : WinFn} {ts : List SqlType} {u : SqlType} (h : w.type? D ts = some u) (hu : u.hasInterval = true) :
    (∃ t ∈ ts, t.hasInterval = true) ∨
    (∃ f c, w = .ext f c) ∨ ∃ a, w = .whole a ∧ a.external = true := by
  have cut {n : Nat} : (∃ t ∈ ts.take n, t.hasInterval = true) → ∃ t ∈ ts, t.hasInterval = true := fun ⟨t, ht, hi⟩ => ⟨t, List.mem_of_mem_take ht, hi⟩
  cases w with
  | whole a => exact (AggFn.interval_from h hu).imp_right fun he => .inr ⟨a, rfl, he⟩
  | ext f c => exact .inr (.inl ⟨f, c, rfl⟩)
  | frame a args fr dirs =>
    obtain ⟨-, he, ht⟩ := WinFn.frame_type h
    rcases AggFn.interval_from ht hu with h | h
    · exact .inl (cut h)
    · rw [he] at h; cases h
  | pos f args fr dirs => exact .inl (cut (pos_from (WinFn.pos_type h).2 hu))
  | _ =>
    refine .inl ?_
    simp only [WinFn.type?] at h
    repeat' split at h
    all_goals first
      | cases h; done
      | (simp only [Option.some.injEq] at h; subst h; first | (cases hu; done) | exact ⟨_, .head _, hu⟩)

end Flowtract.GoogleSql.Core

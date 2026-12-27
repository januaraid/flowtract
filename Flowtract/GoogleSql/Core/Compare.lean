import Flowtract.GoogleSql.Core.AggRows
import Flowtract.GoogleSql.Core.Merge.Newest

/-!
# Flowtract.GoogleSql.Core.Compare — what a condition that is TRUE says about the values

A proof usually has a row that passed a condition and needs the values: `Expr.each_true` and `Expr.any_true` take AND and OR apart, `Expr.eq_true`
says which value an operand of `=` has, `Expr.int_true` turns a comparison of INT64 into one of numbers, `Expr.notNull_true` says that a value is there.
`Row.Typed.each` and `Row.Typed.uncons` go from the types of a row to its values, column by column.
The rest is about functions whose value the documents fix only in part (`UPPER`, `LOWER`) and about the value of MAX and MIN.
-/

namespace Flowtract.GoogleSql.Core

/-! ## Conditions -/

/-- 題名: 条件が TRUE になる行では、OR で並べた条件のどれかが TRUE である

変数:
* `ps` — 計画の `.conn true […]` に並ぶ条件
* `o` — 外側の問い合わせの行
* `c` — 条件を計算する行

AND については `Expr.each_true`。 -/
theorem Expr.any_true {ps : List Expr} {env : Env} {o c : Cells} (h : ((Expr.conn true ps).eval env o c).val.isTrue = true) :
    ∃ p ∈ ps, (p.eval env o c).val = some (.bool true) := by
  rw [Expr.eval, Expr.evalList_eq] at h
  unfold EDen.conn at h
  simp only at h
  split at h
  · rename_i hh
    obtain ⟨d, hd, hv⟩ := List.any_eq_true.1 hh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    simp only [EDen.is, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨p, hp, hv.2⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h

/-- 題名: 関数の呼び出しに値があるなら、引数のどれにも値があり、呼び出しの値は、引数の値についての関数の値である

**A call, one level down.** Applied again to an argument it goes through nested calls such as `UPPER(TRIM(x))`.

変数:
* `f`、`as` — 関数と、引数の式
* `h` — 呼び出しに値（NULL でもよい）があること。`Expr.eq_true` が渡す

結論の `List.map` は `simp only [List.map]` で消え、`UPPER` などの呼び出しは `w.env.fns.value (.text .upper) [値]` と同じものになる（`Fns.case_ascii` がそのまま当たる）。 -/
theorem Expr.call_ok {env : Env} {o c : Cells} {f : Fn} {as : List Expr} (h : ((Expr.call f as).eval env o c).ok = true) :
    f.app env (as.map fun a => (a.eval env o c).val) = .ok ((Expr.call f as).eval env o c).val ∧ ∀ a ∈ as, (a.eval env o c).ok = true := by
  rw [Expr.eval, Expr.evalList_eq] at h ⊢
  unfold EDen.call EDen.ofRes at h ⊢
  rw [List.map_map] at h ⊢
  split at h
  · rename_i hok
    refine ⟨?_, fun a ha => List.all_eq_true.1 hok _ (List.mem_map_of_mem ha)⟩
    rw [ite_eq_left hok]
    cases e : f.app env (as.map ((·.val) ∘ (·.eval env o c))) with
    | ok v => exact e
    | error x => rw [e] at h; cases h
  · cases h

private theorem call_true {env : Env} {o c : Cells} {f : Fn} {as : List Expr} (h : ((Expr.call f as).eval env o c).val = some (.bool true)) :
    ((Expr.call f as).eval env o c).ok = true := by
  rw [Expr.eval] at h ⊢
  unfold EDen.call EDen.ofRes at h ⊢
  split at h
  · split at h
    · simp [*]
    · cases h
  · cases h

private theorem two_true {env : Env} {o c : Cells} {f : Fn} {a b : Expr} (h : ((Expr.call f [a, b]).eval env o c).val = some (.bool true)) :
    f.app env [(a.eval env o c).val, (b.eval env o c).val] = .ok (some (.bool true)) ∧ (a.eval env o c).ok = true := by
  have := Expr.call_ok (call_true h)
  rw [h] at this
  exact ⟨this.1, this.2 a List.mem_cons_self⟩

/-- 題名: `NOT e` が TRUE なら、`e` は FALSE である -/
theorem Expr.not_true {env : Env} {o c : Cells} {e : Expr} (h : ((Expr.call .not [e]).eval env o c).val = some (.bool true)) : (e.eval env o c).val = some (.bool false) := by
  have := (Expr.call_ok (call_true h)).1
  rw [h, List.map_cons, List.map_nil] at this
  revert this
  generalize (e.eval env o c).val = v
  intro this
  rcases v with _ | ⟨b⟩ | _ <;> first | (cases this; done) | (cases b <;> first | rfl | cases this)

/-- 題名: `e = 定数` が TRUE なら、`e` の値はその定数である

変数:
* `e` — 式。列でも、`UPPER(TRIM(…))` のような計算でもよい
* `d` — 定数の値。例: 文字列 `'DELIVERED'`
* `hd` — `=` が、同じ値であることと一致する型の値であること。具体的な値では `rfl` -/
theorem Expr.eq_true {env : Env} {o c : Cells} {e : Expr} {t : SqlType} {d : Datum}
    (h : ((Expr.call .eq [e, .lit t (some d)]).eval env o c).val = some (.bool true)) (hd : Value.plain (some d) = true := by rfl) :
    (e.eval env o c).val = some d ∧ (e.eval env o c).ok = true := by
  obtain ⟨h, hok⟩ := two_true h
  refine ⟨?_, hok⟩
  generalize (e.eval env o c).val = v at h ⊢
  have h : equal? v (some d) = some true := by
    unfold equal?; rw [show equal [v, some d] = .ok (some (.bool true)) from h]
  rcases v with _ | x
  · simp [equal?, equal, cmp, strict2] at h
  · have hx : Value.plain (some x) = true := by
      cases d <;> simp only [Value.plain, Bool.false_eq_true] at hd <;> cases x <;> first | rfl | simp [equal?, equal, cmp, strict2, eqD] at h
    exact (equal?_plain hx hd).1 h

/-- 題名: `列 = 定数` が TRUE になる行では、その列の値はその定数である

変数:
* `i` — 列の位置
* `d` — 定数の値。例: 文字列 `'DELIVERED'`
* `hd` — `Expr.eq_true` と同じ -/
theorem Expr.col_true {env : Env} {o : Cells} {r : Row} {i : Nat} {t : SqlType} {d : Datum}
    (h : ((Expr.call .eq [.col i, .lit t (some d)]).eval env o r.full).val = some (.bool true)) (hd : Value.plain (some d) = true := by rfl) :
    r[i]? = some (some d) := by
  have h := (Expr.eq_true h hd).1
  cases e : r[i]? with
  | none => simp [Expr.eval, cellAt, Row.full, e] at h
  | some v => rw [Expr.eval, cellAt_full e] at h; exact congrArg some h

/-- 題名: `x IS NOT NULL` が TRUE なら、`x` には値がある

変数:
* `e` — 式 -/
theorem Expr.notNull_true {env : Env} {o c : Cells} {e : Expr}
    (h : ((Expr.call .not [.call .isNull [e]]).eval env o c).val = some (.bool true)) : ∃ d, (e.eval env o c).val = some d := by
  simp only [Expr.eval, Expr.evalList, EDen.call, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Fn.app] at h
  generalize e.eval env o c = x at h ⊢
  obtain ⟨v, ok, errs⟩ := x
  rcases v with _ | d
  · cases ok <;> simp [EDen.ofRes, strict1] at h
  · exact ⟨d, rfl⟩

/-- 意味: INT64 どうしを比べる関数が、2 つの整数について述べること。`=`、`<`、`<=`。`a > b` は計画で `b < a` に、`a >= b` は `b <= a` になる。 -/
def Fn.onInts : Fn → Int → Int → Prop
  | .eq => (· = ·)
  | .lt => (· < ·)
  | .le => (· ≤ ·)
  | _ => fun _ _ => False

/-- 題名: INT64 の比較が TRUE になるのは、両方の値があり、整数としてその順にあるとき、またそのときだけである

**A comparison of INT64 as one of numbers.** 計画では `a > b` は `.call .lt [b, a]`、`a >= b` は `.call .le [b, a]` と書かれる。NULL との比較は TRUE に
ならない。

変数:
* `f` — `.eq`、`.lt`、`.le` のどれか
* `a`、`b` — 比べる 2 つの式。列でも定数でも計算でもよい
* `ha`、`hb` — それぞれの値が INT64 の値か NULL であること。`(typed r hr).get` から、列の型として分かる -/
theorem Expr.int_true {env : Env} {o c : Cells} {f : Fn} {a b : Expr}
    (h : ((Expr.call f [a, b]).eval env o c).val = some (.bool true))
    (ha : (a.eval env o c).val.HasType .int64) (hb : (b.eval env o c).val.HasType .int64) (hf : (f = .eq ∨ f = .lt ∨ f = .le) := by simp) :
    ∃ x y : Int, (a.eval env o c).val = some (.int x) ∧ (b.eval env o c).val = some (.int y) ∧ f.onInts x y := by
  obtain ⟨h, -⟩ := two_true h
  rcases Value.int_cases ha with e | ⟨x, e, -⟩ <;> rcases Value.int_cases hb with e' | ⟨y, e', -⟩ <;> rw [e, e'] at h
  · rcases hf with rfl | rfl | rfl <;> simp [Fn.app, cmp, strict2] at h
  · rcases hf with rfl | rfl | rfl <;> simp [Fn.app, cmp, strict2] at h
  · rcases hf with rfl | rfl | rfl <;> simp [Fn.app, cmp, strict2] at h
  · refine ⟨x, y, e, e', ?_⟩
    rcases hf with rfl | rfl | rfl <;> simpa [Fn.app, cmp, strict2, eqD, ltD, leD, Fn.onInts] using h

/-- 題名: 列の値がどちらも整数なら、INT64 の比較の値は、整数の比較の真偽である

`Expr.int_true` と逆の向きに、TRUE になることや FALSE になることを示すのに使う。

変数:
* `i`、`j` — 列の位置
* `x`、`y` — 行 `r` での列の値 -/
theorem Expr.int_cols {env : Env} {o : Cells} {i j : Nat} {r : Row} {x y : Int} (hi : r[i]? = some (some (.int x))) (hj : r[j]? = some (some (.int y))) :
    (Expr.call .eq [.col i, .col j]).eval env o r.full = .pure (some (.bool (decide (x = y)))) ∧
      (Expr.call .lt [.col i, .col j]).eval env o r.full = .pure (some (.bool (decide (x < y)))) ∧
      (Expr.call .le [.col i, .col j]).eval env o r.full = .pure (some (.bool (decide (x ≤ y)))) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Expr.eval, Expr.evalList, cellAt_full hi, cellAt_full hj, EDen.pure, EDen.call, EDen.ofRes, Fn.app, cmp, strict2, eqD, ltD, leD]

/-! ## The values of a typed row -/

/-- 意味: 列の型が `ts` のすべての行について `P` が成り立つことを、列ごとの値についての形で言ったもの。 -/
def Row.EachTyped : List SqlType → (Row → Prop) → Prop
  | [], P => P []
  | t :: ts, P => ∀ v : Value, v.HasType t → Row.EachTyped ts fun r => P (v :: r)

/-- 題名: 型の付いた行についての性質は、列ごとの値について示せばよい

**A row as the list of its values**: `refine h.each fun v0 h0 v1 h1 => ?_` puts `[v0, v1]` in the place of the row in the goal, with the type of every value.
Columns behind the last one a proof looks at can stay together: `Row.Typed.uncons` takes off one column at a time. -/
@[elab_as_elim] theorem Row.Typed.each {P : Row → Prop} : ∀ {ts : List SqlType} {r : Row}, r.Typed ts → Row.EachTyped ts P → P r
  | [], [], _, h => h
  | [], _ :: _, ht, _ | _ :: _, [], ht, _ => by simp [Row.Typed, Datum.FieldsHaveType] at ht
  | _ :: ts, v :: r, ht, h => by
    simp only [Row.Typed, Datum.FieldsHaveType] at ht
    exact Row.Typed.each (P := fun r => P (v :: r)) (ts := ts) ht.2 (h v (Datum.optHasType_iff.1 ht.1))

/-- 題名: 列の型が `t` で始まる行には先頭の値があり、残りの行は残りの型を持つ

`obtain ⟨v, r, rfl, hv, hr⟩ := h.uncons` -/
theorem Row.Typed.uncons {r : Row} {t : SqlType} {ts : List SqlType} (h : r.Typed (t :: ts)) :
    ∃ (v : Value) (r' : Row), r = v :: r' ∧ v.HasType t ∧ r'.Typed ts := by
  match r, h with
  | v :: r, h => exact ⟨v, r, rfl, Datum.optHasType_iff.1 h.1, h.2⟩

theorem Value.str_cases {v : Value} (h : v.HasType .string) : v = none ∨ ∃ s, v = some (.str s) := by
  rcases v with _ | d
  · exact .inl rfl
  · have := h d rfl
    cases d <;> simp_all [Datum.HasType]

theorem Value.date_cases {v : Value} (h : v.HasType .date) : v = none ∨ ∃ d, v = some (.date d) := by
  rcases v with _ | d
  · exact .inl rfl
  · have := h d rfl
    cases d <;> simp_all [Datum.HasType]

theorem Value.timestamp_cases {v : Value} (h : v.HasType .timestamp) : v = none ∨ ∃ t, v = some (.timestamp t) := by
  rcases v with _ | d
  · exact .inl rfl
  · have := h d rfl
    cases d <;> simp_all [Datum.HasType]

/-! ## UPPER and LOWER -/

/-- 題名: ASCII の文字だけの文字列では、`UPPER` は英小文字だけを大文字に、`LOWER` は英大文字だけを小文字にする

ほかの文字を含む文字列での値は、文書から決まらないので述べない。

変数:
* `F` — 値を定めきっていない関数の値（`w.env.fns`）
* `s` — 文字列。例: `delivered` の `UPPER` は `DELIVERED` -/
theorem Fns.case_ascii (F : Fns) {s : String} (h : TextFact.isAscii s.toList = true) :
    F.value (.text .upper) [some (.str s)] = .ok (some (.str (String.ofList (s.toList.map Char.toUpper)))) ∧
      F.value (.text .lower) [some (.str s)] = .ok (some (.str (String.ofList (s.toList.map Char.toLower)))) := by
  have up : (BuiltinFn.text .upper).entry.known [some (.str s)] = TextFact.caseValue Char.toUpper TextFact.upperByte [some (.str s)] := by
    simp [BuiltinFn.entry, Partly.entry, TextFact.entry, Entry.valued, TextFact.base, TextFact.value, Entry.keeps, Entry.ofForms,
      TextFact.caseValue, h, TextFact.ok, TextFact.same, Option.filter, Entry.Allows, isBytes, Datum.HasType]
  have low : (BuiltinFn.text .lower).entry.known [some (.str s)] = TextFact.caseValue Char.toLower TextFact.lowerByte [some (.str s)] := by
    simp [BuiltinFn.entry, Partly.entry, TextFact.entry, Entry.valued, TextFact.base, TextFact.value, Entry.keeps, Entry.ofForms,
      TextFact.caseValue, h, TextFact.ok, TextFact.same, Option.filter, Entry.Allows, isBytes, Datum.HasType]
  exact ⟨by simp [Fns.value, up, TextFact.caseValue, h, TextFact.ok], by simp [Fns.value, low, TextFact.caseValue, h, TextFact.ok]⟩

/-- 題名: NULL の引数でだけ NULL を返す関数の値は、引数のどれかが NULL のとき、またそのときだけ NULL である

値を定めきっていない関数（`BuiltinFn`）のうち、文書が「NULL の引数には NULL、ほかでは NULL でない値」と言うもの、つまり `strict` と `nonNull` が真のものに使う。

変数:
* `f` — 関数。例: `.text .upper`
* `ts`、`vs` — 引数の型と値
* `u` — 関数の値 -/
theorem Fns.value_null (F : Fns) {f : BuiltinFn} {ts : List SqlType} {t : SqlType} {vs : List Value} {u : Value} (hs : f.sig ts = some t)
    (ht : Row.Typed vs ts) (hf : f.entry.strict = true ∧ f.entry.nonNull = true) (h : F.value f vs = .ok u) : u = none ↔ none ∈ vs := by
  have := F.value_allowed hs ht
  rw [h] at this
  cases u with
  | none => exact ⟨fun _ => this.resolve_left (by simp [hf.2]), fun _ => rfl⟩
  | some d => exact ⟨nofun, fun hn => absurd hn (this.1 hf.1)⟩

/-- 題名: `UPPER(x)` と `LOWER(x)` の値は、`x` が NULL のとき、またそのときだけ NULL である

変数:
* `f` — `.upper` か `.lower`
* `v` — 引数の値。文字列か NULL
* `u` — 関数の値

例: 計画の計算の式 `up` から使うときは、`f` と `v` を書く: `Fns.case_null _ (f := .upper) (v := none) (by simp [Value.HasType]) up`。 -/
theorem Fns.case_null (F : Fns) {f : TextFact} {v u : Value} (hv : v.HasType .string)
    (h : F.value (.text f) [v] = .ok u) (hf : (f = .upper ∨ f = .lower) := by simp) : u = none ↔ v = none := by
  have hs : (BuiltinFn.text f).sig [.string] = some .string := by
    rcases hf with rfl | rfl <;>
      simp [BuiltinFn.sig, BuiltinFn.entry, Partly.entry, TextFact.entry, Entry.valued, TextFact.base, Entry.ofForms, TextFact.same]
  rw [F.value_null hs (vs := [v]) ⟨Datum.optHasType_iff.2 hv, trivial⟩ (by rcases hf with rfl | rfl <;> exact ⟨rfl, rfl⟩) h, List.mem_singleton]
  exact eq_comm

/-! ## MAX and MIN -/

/-- 題名: MAX と MIN の値は、NULL でなければ、集めた値の 1 つである

変数:
* `le` — 値の順序。MIN なら `Value.le`、MAX ならその逆向き
* `vs` — 集めた値。NULL があってもよい -/
theorem extreme_mem {le : Value → Value → Bool} {vs : List Value} (h : extreme le vs ≠ none) : extreme le vs ∈ vs := by
  unfold extreme at h ⊢
  cases e : sortBy le (nonNull vs) with
  | nil => simp [e] at h
  | cons x l =>
    have : x ∈ nonNull vs := (sortBy_perm _ _).mem_iff.1 (e ▸ List.mem_cons_self)
    exact (List.mem_filter.1 this).1

/-- The value of MIN is as small as every value there is; for MAX see `le_extreme`. -/
theorem extreme_le {vs : List Value} {v : Value} (hv : v ∈ vs) (hn : v.isSome = true) : (extreme (fun a b => a.le b) vs).le v = true := by
  have hm : v ∈ sortBy (fun a b : Value => a.le b) (nonNull vs) := (sortBy_perm _ _).mem_iff.2 (List.mem_filter.2 ⟨hv, hn⟩)
  have hs := sortBy_sorted (le := fun a b : Value => a.le b) (fun _ => True) (fun a b => Value.le_total a b)
    (fun a b c _ _ _ h h' => Value.le_trans h h') (l := nonNull vs) fun _ _ => trivial
  unfold extreme
  generalize sortBy (fun a b : Value => a.le b) (nonNull vs) = l at hm hs
  cases l with
  | nil => cases hm
  | cons x l =>
    rcases List.mem_cons.1 hm with rfl | hm
    · exact (Value.le_total v v).elim id id
    · exact (List.pairwise_cons.1 hs).1 v hm

/-- 題名: 整数の値の大小は、整数の大小である

MAX と MIN について述べる `Value.le` を、INT64 の列で整数の言葉に直す。 -/
theorem Value.le_int {a b : Int} : Value.le (some (.int a)) (some (.int b)) = true ↔ a ≤ b := by
  have h : ("" : String) ≤ "" := Std.le_refl _
  simp only [Value.le, Value.key, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  grind

/-- The value a GROUP BY with one aggregate of one argument puts into its rows, for the aggregates whose value is `extreme`. -/
private theorem agg_extreme {w : World} {db : Database} {ch : Choice} {s : Site} {keys : List Expr} {aggs : List AggCall} {q : Rel} {o : Row} {f : AggFn}
    {le : Value → Value → Bool} (hf : ∀ s ord rows, (f.run w s ord rows).val = extreme le (firstCol (ord.run rows)))
    (h : ((Rel.agg keys aggs q).den w db ch s o.full).errs = []) {m : Nat} {e : Expr} (ha : aggs[m]? = some ⟨f, [e]⟩) {row : Row}
    (hr : row ∈ ((Rel.agg keys aggs q).den w db ch s o.full).rows) :
    ∃ vs : List Value, row[keys.length + m]? = some (extreme le vs) ∧ ∀ v, v ∈ vs ↔
      ∃ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows,
        rowOf (exprsOf w.env o.full keys) x = row.take keys.length ∧ (e.eval w.env o.full x.full).val = v := by
  obtain ⟨-, -, h2⟩ := Rel.agg_rows (o := o) h
  rw [h2] at hr
  obtain ⟨⟨⟨k, g⟩, i⟩, hx, rfl⟩ := List.mem_map.1 hr
  have hg := List.fst_mem_of_mem_zipIdx hx
  have hk : k.length = keys.length ∧ ∀ x, x ∈ g ↔ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows ∧ rowOf (exprsOf w.env o.full keys) x = k := by
    unfold Den.keptGroups at hg
    split at hg
    · rename_i he
      have : keys = [] := by simpa [exprsOf] using he
      subst this
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hg)
      exact ⟨rfl, fun x => ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩⟩
    · obtain ⟨⟨r, -, e⟩, e'⟩ := Den.mem_groups hg
      dsimp only at e e'
      exact ⟨by rw [← e]; simp [rowOf, exprsOf], fun x => by rw [e']; exact Den.mem_groupOf⟩
  obtain ⟨hl, hm⟩ := hk
  refine ⟨firstCol (((ch.here.order (i * aggs.length + m))).run (g.map (rowOf (exprsOf w.env o.full [e])))), ?_, ?_⟩
  · dsimp only
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
    simp only [aggSpec, Den.AggSpec.kept, List.getElem?_map, List.getElem?_zipIdx, ha, Option.map_some, hf, Nat.zero_add]
  · intro v
    dsimp only
    rw [List.take_left' hl]
    simp only [firstCol, List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((Shuffle.perm _ _).mem_iff.1 hr)
      exact ⟨x, ((hm x).1 hx).1, ((hm x).1 hx).2, rfl⟩
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨_, (Shuffle.perm _ _).mem_iff.2 (List.mem_map_of_mem ((hm x).2 ⟨hx, hk⟩)), rfl⟩

/-- 題名: `MAX(e)` の値は、NULL でなければグループの行の `e` の値の 1 つで、グループのどの値以上でもある

**The value of MAX in a row of a GROUP BY.** キーが無い集計では、グループはすべての行である。

変数:
* `m`、`e` — MAX は何番目の集計か（0 から）と、その引数
* `row` — 集計の結果の行。先頭の `keys.length` 個がキー、その後に集計の値が並ぶ
* `o` — サブクエリの中の集計なら、外側の行
* `x` — 集計が読む行。グループの行とは、キーの値が `row` と同じ行である -/
theorem Rel.agg_max {w : World} {db : Database} {ch : Choice} {s : Site} {keys : List Expr} {aggs : List AggCall} {q : Rel} {o : Row}
    (h : ((Rel.agg keys aggs q).den w db ch s o.full).errs = []) {m : Nat} {e : Expr} (ha : aggs[m]? = some ⟨.max, [e]⟩) {row : Row}
    (hr : row ∈ ((Rel.agg keys aggs q).den w db ch s o.full).rows) :
    ∃ v : Value, row[keys.length + m]? = some v ∧
      (v = none ∨ ∃ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows,
        rowOf (exprsOf w.env o.full keys) x = row.take keys.length ∧ (e.eval w.env o.full x.full).val = v) ∧
      ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, rowOf (exprsOf w.env o.full keys) x = row.take keys.length →
        (e.eval w.env o.full x.full).val ≠ none → (e.eval w.env o.full x.full).val.le v = true := by
  obtain ⟨vs, hv, hm⟩ := agg_extreme (f := .max) (le := fun a b => b.le a) (fun _ _ _ => rfl) h ha hr
  exact ⟨_, hv, Decidable.or_iff_not_imp_left.2 fun hn => (hm _).1 (extreme_mem hn),
    fun x hx hk hn => le_extreme ((hm _).2 ⟨x, hx, hk, rfl⟩) (Option.isSome_iff_ne_none.2 hn)⟩

/-- 題名: `MIN(e)` の値は、NULL でなければグループの行の `e` の値の 1 つで、グループのどの値以下でもある

変数は `Rel.agg_max` と同じ。 -/
theorem Rel.agg_min {w : World} {db : Database} {ch : Choice} {s : Site} {keys : List Expr} {aggs : List AggCall} {q : Rel} {o : Row}
    (h : ((Rel.agg keys aggs q).den w db ch s o.full).errs = []) {m : Nat} {e : Expr} (ha : aggs[m]? = some ⟨.min, [e]⟩) {row : Row}
    (hr : row ∈ ((Rel.agg keys aggs q).den w db ch s o.full).rows) :
    ∃ v : Value, row[keys.length + m]? = some v ∧
      (v = none ∨ ∃ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows,
        rowOf (exprsOf w.env o.full keys) x = row.take keys.length ∧ (e.eval w.env o.full x.full).val = v) ∧
      ∀ x ∈ (q.den w db (ch.kid 0) (s.at 0) o.full).rows, rowOf (exprsOf w.env o.full keys) x = row.take keys.length →
        (e.eval w.env o.full x.full).val ≠ none → v.le (e.eval w.env o.full x.full).val = true := by
  obtain ⟨vs, hv, hm⟩ := agg_extreme (f := .min) (le := fun a b => a.le b) (fun _ _ _ => rfl) h ha hr
  exact ⟨_, hv, Decidable.or_iff_not_imp_left.2 fun hn => (hm _).1 (extreme_mem hn),
    fun x hx hk hn => extreme_le ((hm _).2 ⟨x, hx, hk, rfl⟩) (Option.isSome_iff_ne_none.2 hn)⟩

/-- 題名: INT64 の 2 つの値の `GREATEST` は、大きい方である

変数: `F` は、値を定めきっていない関数の値（`w.env.fns`）。 -/
theorem Fns.greatest_int (F : Fns) (a b : Int) : F.value (.number .greatest) [Value.int a, Value.int b] = .ok (Value.int (max a b)) := by
  rcases Int.lt_trichotomy a b with h | rfl | h
  · simp [Fns.value, BuiltinFn.entry, Partly.entry, NumberFact.spec, Spec.entry, NumberFact.val, NumberFact.extreme, NumberFact.bestOf,
      NumberFact.best, NumberFact.isGreater, Datum.isNaN, Value.int, ltD, eqD, h, Decidable.em, Int.max_eq_right (Int.le_of_lt h)]
  · simp [Fns.value, BuiltinFn.entry, Partly.entry, NumberFact.spec, Spec.entry, NumberFact.val, NumberFact.extreme, NumberFact.bestOf,
      NumberFact.best, NumberFact.isGreater, Datum.isNaN, Value.int, ltD, eqD]
  · simp [Fns.value, BuiltinFn.entry, Partly.entry, NumberFact.spec, Spec.entry, NumberFact.val, NumberFact.extreme, NumberFact.bestOf,
      NumberFact.best, NumberFact.isGreater, Datum.isNaN, Value.int, ltD, eqD, Int.not_lt.2 (Int.le_of_lt h), Decidable.em, Int.max_eq_left (Int.le_of_lt h)]

/-- 題名: INT64 の 2 つの値の `LEAST` は、小さい方である

変数: `F` は、値を定めきっていない関数の値（`w.env.fns`）。 -/
theorem Fns.least_int (F : Fns) (a b : Int) : F.value (.number .least) [Value.int a, Value.int b] = .ok (Value.int (min a b)) := by
  rcases Int.lt_trichotomy a b with h | rfl | h
  · simp [Fns.value, BuiltinFn.entry, Partly.entry, NumberFact.spec, Spec.entry, NumberFact.val, NumberFact.extreme, NumberFact.bestOf,
      NumberFact.best, NumberFact.isLess, Datum.isNaN, Value.int, ltD, eqD, Int.not_lt.2 (Int.le_of_lt h), Decidable.em, Int.min_eq_left (Int.le_of_lt h)]
  · simp [Fns.value, BuiltinFn.entry, Partly.entry, NumberFact.spec, Spec.entry, NumberFact.val, NumberFact.extreme, NumberFact.bestOf,
      NumberFact.best, NumberFact.isLess, Datum.isNaN, Value.int, ltD, eqD]
  · simp [Fns.value, BuiltinFn.entry, Partly.entry, NumberFact.spec, Spec.entry, NumberFact.val, NumberFact.extreme, NumberFact.bestOf,
      NumberFact.best, NumberFact.isLess, Datum.isNaN, Value.int, ltD, eqD, h, Decidable.em, Int.min_eq_right (Int.le_of_lt h)]

/-- 題名: 2 つの引数の関数の呼び出しは、引数の値と関数の値が分かれば、その値になる

変数:
* `he`、`hd` — 引数の値（起こりうるエラーは無い）。列なら `rfl`、内側の呼び出しなら、その補題
* `h` — 関数の値。例: `Fns.greatest_int _ _ _` -/
theorem Expr.call_builtin₂ {env : Env} {o c : Cells} {f : BuiltinFn} {e d : Expr} {u v x : Value} (he : e.eval env o c = .pure u)
    (hd : d.eval env o c = .pure v) (h : env.fns.value f [u, v] = .ok x) : (Expr.call (.builtin f) [e, d]).eval env o c = .pure x := by
  simp only [Expr.eval, Expr.evalList, he, hd, EDen.call, EDen.ofRes, EDen.pure, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      Bool.and_self, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, Fn.app, h]

/-- 題名: 1 つの引数の関数に `SAFE.` を付けた呼び出し（`SAFE_CAST` も）は、失敗せず、NULL か、関数の結果の型の値になる

述べていないこと: いつ NULL になるか。

変数:
* `he`、`hv` — 引数の値と、その型
* `hs` — 関数の結果の型。`rfl` で決まる。例: `SAFE_CAST(x AS INT64)` は `f := .cast .stringToInt` で、`u` は INT64 -/
theorem Expr.safe_builtin {env : Env} {o c : Cells} {f : BuiltinFn} {e : Expr} {v : Value} {t u : SqlType}
    (he : e.eval env o c = .pure v) (hv : v.HasType t) (hs : (Fn.builtin f).sig [t] = some u) :
    ∃ x : Value, x.HasType u ∧ (Expr.safe (.builtin f) [e]).eval env o c = .pure x := by
  simp only [Expr.eval, Expr.evalList, he, EDen.safeCall, EDen.call, EDen.ofRes, EDen.pure, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      Bool.and_self, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, Fn.app]
  cases h : env.fns.value f [v] with
  | error x => cases env.fns.value_error h; exact ⟨none, nofun, rfl⟩
  | ok x => exact ⟨x, Fn.app_typed env (.builtin f) (vs := [v]) hs ⟨Datum.optHasType_iff.2 hv, trivial⟩ h, rfl⟩

/-- 題名: INT64 の `IFNULL(e, d)`（2 つの引数の `COALESCE` も）は、`d` が NULL でなければ、NULL でない整数になる

変数:
* `he`、`hv` — `e` の値と、その型。`SAFE_CAST` なら、`Expr.safe_builtin` から分かる
* `hd` — `d` の値。定数なら `rfl` -/
theorem Expr.ifNull_int {env : Env} {o c : Cells} {e d : Expr} {v : Value} {k : Int} (he : e.eval env o c = .pure v) (hv : v.HasType .int64)
    (hd : d.eval env o c = .pure (Value.int k)) : ∃ x : Int, (Expr.ifNull e d).eval env o c = .pure (Value.int x) ∧ (v = none → x = k) := by
  simp only [Expr.eval, he, hd]
  rcases v with _ | d
  · exact ⟨k, rfl, fun _ => rfl⟩
  · have := hv d rfl
    cases d <;> simp only [Datum.HasType] at this
    exact ⟨_, rfl, nofun⟩

end Flowtract.GoogleSql.Core

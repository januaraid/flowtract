import Flowtract.GoogleSql.Core.Merge.Window
import Flowtract.Translate.BatchWindow

/-!
# Flowtract.Translate.BatchReached — no time span of a batch is left out

`Batch.runNodes_window` says what the three statements that draw the time span of a batch leave: a beginning of an hour, a day, a month or a year, and the end that
belongs to it. Here the converse: every such span is drawn by some run (`Batch.window_reached`), so that a goal speaks about every one of them.
-/

namespace Flowtract.GoogleSql.Core.Batch

open Flowtract.Translate

private theorem fold_none : ∀ l : List Char, l.foldl (fun (n : Option Nat) c => do return (← n) * 16 + (← hexDigit? c)) none = none
  | [] => rfl
  | _ :: l => fold_none l

private theorem blank_digit {c : Char} (h : isBlank c = true) : hexDigit? c = none := by
  have h : c = ' ' ∨ (9 ≤ c.toNat ∧ c.toNat ≤ 13) := by simpa [isBlank] using h
  have n : c.toNat ≤ 32 := by rcases h with rfl | h; decide; omega
  have key : ∀ a : Char, 32 < a.toNat → ¬ a ≤ c := fun a ha hl => by
    have : a.toNat ≤ c.toNat := hl
    omega
  unfold hexDigit?
  rw [show c.isDigit = false by
    rw [Char.isDigit]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inl (key '0' (by decide))]
  simp [key 'a' (by decide), key 'A' (by decide)]

private theorem fold_digits : ∀ {l : List Char} {a : Option Nat} {n : Nat}, l.foldl (fun (n : Option Nat) c => do return (← n) * 16 + (← hexDigit? c)) a = some n → l.any isBlank = false
  | [], _, _, _ => rfl
  | c :: l, a, n, h => by
    rw [List.foldl_cons] at h
    rw [List.any_cons, fold_digits h, Bool.or_false]
    cases hb : isBlank c with
    | false => rfl
    | true =>
      rw [blank_digit hb] at h
      cases a <;> exact absurd ((fold_none l).symm.trans h) nofun

/-- A hexadecimal number that is written as `0x` and its digits is read as this number. -/
theorem hex_read {F : Fns} {l : List Char} {n : Nat} (h : hexOf? l = some n) (hn : InInt64 n) :
    F.value (.cast .stringToInt) [some (.str ("0x" ++ String.ofList l))] = .ok (some (.int n)) := by
  have hb : l.any isBlank = false := by
    unfold hexOf? at h
    split at h
    · cases h
    · exact fold_digits h
  have hr : readTrimmed readInt ("0x".toList ++ l) = .value (.int n) := by
    have e : "0x".toList ++ l = '0' :: 'x' :: l := rfl
    have e2 : readInt ('0' :: 'x' :: l) = .value (.int n) := by
      have hx : natOf? ('0' :: 'x' :: l) = none := by simp [natOf?, show Char.isDigit 'x' = false from by decide]
      have hs : signOf ('0' :: 'x' :: l) = (false, '0' :: 'x' :: l) := rfl
      simp [readInt, hs, hx, h, applySign, intDatum?, hn]
    rw [e, readTrimmed, List.any_cons, List.any_cons, hb, show isBlank '0' = false by decide, show isBlank 'x' = false by decide]
    exact e2
  have hk : (BuiltinFn.cast .stringToInt).entry.known [some (.str ("0x" ++ String.ofList l))] = some (.ok (some (.int n))) := by
    rw [cast_known]
    simp only [CastFact.known, CastFact.read, CastFact.readText, String.toList_append, String.toList_ofList, hr]
    exact ite_eq_left hn
  simp only [Fns.value, hk]

/-- 意味: `v` を引かせる選択。 -/
def drawn (v : Value) (k : Choice) : Choice :=
  .node { order := fun _ => { run := id, perm := fun _ => .refl _, free := fun _ => v, each := fun _ => (⟨id, fun _ => .refl _⟩, fun _ => v) } } fun _ => k

theorem draw_rows {w : World} {db : Database} {s : Site} {f : FreshFn} {v : Value} (hv : f.Allows v = true) {q : Rel} {k : Choice} {o : Cells} {r : Row} {l : List Cells} (hq : q.den w db k (s.at 0) o = ⟨[r], true, [], [], l⟩) :
    ((Rel.window [] [] (.pos (.fresh f) 0 none []) [] q).den w db (drawn v k) s o).rows = [r ++ [v]] := by
  rw [Rel.den, show (drawn v k).kid 0 = k from rfl, hq]
  refine Eq.trans (b := [r ++ [f.value v]]) ?_ (by rw [FreshFn.value_self hv])
  rfl

theorem substr_seven {env : Env} {u : String} : (Fn.lib (.text .substr)).app env [some (.str u), some (.int 1), some (.int 7)] = .ok (some (.str (String.ofList (u.toList.take 7)))) := by
  show Except.ok (strV ((Txt.substr u.toList 1).take 7)) = _
  simp [Txt.substr, strV, Txt.skipped]

theorem plan_good (D : Decls) {w : World} {db : Database} {ch : Choice} {s : Site} {q : Rel} {ts : List SqlType} (hw : w.Conforms D.contracts) (hdb : D.Fits db) (ht : q.type? D [] = some ts)
    (hz : q.sizes = []) (hr : q.Risks D w db ch s (Row.full [])) : (q.den w db ch s (Row.full [])).errs = [] :=
  q.no_errors hw hdb ht ch s (o := []) trivial hr fun k hk => by have := q.size_errs w db ch s _ k hk; rw [hz] at this; cases this

/-- 意味: 型 `ty` の列を 1 つ持つテーブル `m` だけの宣言。 -/
def one (m : String) (ty : SqlType) : Decls := ⟨fun n => if n = m then some [ty] else none, []⟩

theorem fits_one {db : Database} {m : String} {ty : SqlType} {v : Value} (hm : db m = some [[v]]) (hv : v.HasType ty) (ha : SqlType.storedAsIs ty = true) : (one m ty).Fits db := fun n ts h => by
  simp only [one, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨_, hm, fun r hr => ?_⟩
  obtain rfl := List.mem_singleton.1 hr
  exact ((Row.stored_asIs (ts := [ty]) (by simpa using ha)).2 (by unfold Row.Typed Datum.FieldsHaveType Datum.FieldsHaveType; exact ⟨Datum.optHasType_iff.2 hv, trivial⟩)).held

/-- **Every hour can be drawn.**

題名: 任意の時間を選ぶ文は、16 の 7 乗より小さいどの数にもなりうる -/
theorem hour_reached {w : World} {db : Database} {s : Site} {h : Nat} (hh : h < 16 ^ 7) :
    ∃ ch, (hourPlan.den w db ch s (Row.full [])).rows = [[some (.int h)]] := by
  obtain ⟨u, h1, h2⟩ := every_hour_reached h hh
  have hs := draw_rows (w := w) (db := db) (s := (s.at 0).at 0) (f := .uuid) h1 (q := .values [] [[]]) (k := .plain) (o := Row.full []) (r := []) (l := []) rfl
  refine ⟨.node {} fun _ => .node {} fun _ => drawn (some (.str u)) .plain, ?_⟩
  have hn : InInt64 (h : Int) := by simp only [InInt64, int64Min, int64Max]; omega
  have e : ((Expr.ifNull (.safe (.builtin (.cast .stringToInt)) [.call .concat [.lit .string (some (.str "0x")),
      .call (.lib (.text .substr)) [.col 0, lit 1, lit 7]]]) (lit 0)).eval w.env (Row.full []) (Row.full [some (.str u)])).val = some (.int h) := by
    have r : Expr.eval w.env (Row.full []) (Row.full [some (.str u)]) (.call .concat [.lit .string (some (.str "0x")), .call (.lib (.text .substr)) [.col 0, lit 1, lit 7]]) =
        .pure (some (.str ("0x" ++ String.ofList (u.toList.take 7)))) := by
      simp only [Expr.eval, Expr.evalList, lit, Row.full, List.map_cons, List.map_nil, cellAt, List.getElem?_cons_zero, EDen.call, EDen.pure, EDen.ofRes, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, substr_seven]
      rfl
    have r2 : Expr.eval w.env (Row.full []) (Row.full [some (.str u)]) (.safe (.builtin (.cast .stringToInt)) [.call .concat [.lit .string (some (.str "0x")), .call (.lib (.text .substr)) [.col 0, lit 1, lit 7]]]) = .pure (some (.int h)) := by
      rw [Expr.eval, Expr.evalList, Expr.evalList, r]
      have := hex_read (F := w.env.fns) h2 hn
      simp only [EDen.safeCall, EDen.call, EDen.pure, EDen.ofRes, Fn.app, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte, this]
      rfl
    rw [Expr.eval, r2]
    rfl
  have h0 := plan_good ⟨fun _ => none, []⟩ (w := w) (db := db) (ch := .node {} fun _ => .node {} fun _ => drawn (some (.str u)) .plain) (s := s) (q := hourPlan) (ts := [.int64]) (by intro c hc; cases hc) nofun rfl (by decide) hour_risks
  obtain ⟨h3, h4⟩ := Rel.project_rows h0
  obtain ⟨-, h5⟩ := Rel.project_rows h3
  have h5 := h5.trans (congrArg (List.map _) hs)
  refine h4.trans ((congrArg (List.map _) h5).trans ?_)
  have c : ∀ {x : Expr} {v : Value}, (x.eval w.env (Row.full []) (Row.full [some (.str u)])).val = v →
      List.map (rowOf (exprsOf w.env (Row.full []) [.col 0])) (List.map (rowOf (exprsOf w.env (Row.full []) [x])) [[some (.str u)]]) = [[v]] := by
    rintro x _ rfl; rfl
  exact c e

/-- The start that belongs to an hour. -/
theorem startE_at {p : TimePart} (hp : p.truncTotal = true) {env : Env} {out : Cells} {h : Int} (hh : 0 ≤ h ∧ h < 87640656) :
    (startE p).eval env out [some (some (.int h))] = .pure (some (.timestamp (truncMicros p (h * 3600000000 - 62135596800000000)))) := by
  have e : (Expr.ite (.conn false [.call .le [lit 0, .col 0], .call .lt [.col 0, lit 87640656]]) (.col 0) (lit 0)).eval env out [some (some (.int h))] = .pure (some (.int h)) := by
    simp [Expr.eval, Expr.evalList, lit, cellAt, EDen.call, EDen.pure, EDen.ofRes, EDen.conn, EDen.ite, EDen.is, Fn.app, cmp, strict2, leD, ltD, hh.1, hh.2, Value.isBoolish, Value.isTrue]
  have r : TimeFn.InMicros ((h * 3600 - 62135596800) * 1000000) := by simp only [TimeFn.InMicros, timestampMin, timestampMax, dateMin, dateMax]; omega
  unfold startE
  simp only [Expr.eval, Expr.evalList] at e ⊢
  rw [e]
  simp only [lit, utc, Expr.eval, EDen.call, EDen.pure, EDen.ofRes, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_self, ↓reduceIte,
    app_mul (env := env) (a := h) (b := 3600) (by simp only [InInt64, int64Min, int64Max]; omega), List.flatMap_cons, List.flatMap_nil, List.append_nil,
    app_sub (env := env) (a := h * 3600) (b := 62135596800) (by simp only [InInt64, int64Min, int64Max]; omega), app_ofSeconds (env := env) r]
  have k := known_trunc_utc hp r env.fns
  simp only [Fn.app, k]
  rw [show (h * 3600 - 62135596800) * 1000000 = h * 3600000000 - 62135596800000000 from by omega]


/-- `Rel.alone_rows`, with the choices the subquery is computed with. -/
theorem alone_at {w : World} {db : Database} {ch : Choice} {s : Site} {sub : Rel} {o : Row} (h : ((Rel.alone sub).den w db ch s o.full).errs = []) :
    ∃ s', (sub.den w db ((ch.kid 0).kid 2) s' []).errs = [] ∧
      ((Rel.alone sub).den w db ch s o.full).rows = [[((sub.den w db ((ch.kid 0).kid 2) s' []).rows.headD []).headD none]] := by
  obtain ⟨h1, h2⟩ := Rel.project_rows h
  obtain ⟨-, h3, h4⟩ := Rel.apply_rows h1
  have e : ((Rel.values [] [[]]).den w db ((ch.kid 0).kid 0) ((s.at 0).at 0) o.full).rows = [[]] := rfl
  rw [e] at h3 h4
  have h3 := h3 ([], 0) (by simp)
  have good := sub.den_good w db ((ch.kid 0).kid (0 + 1 + 1)) (((s.at 0).at 1).at (0 + 1)) []
  refine ⟨(((s.at 0).at 1).at (0 + 1)), ?_⟩
  rw [show Rel.alone sub = .project [.col 0] (.apply .scalar 0 sub (.values [] [[]])) from rfl, h2, h4]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, show Row.full [] = [] from rfl] at h3 good ⊢
  generalize sub.den w db _ _ [] = d at h3 good ⊢
  unfold Den.subVal at h3 ⊢
  match hr : d.rows, hk : d.ok with
  | _, false => simp only [hk, Bool.not_false, ↓reduceIte] at h3; simp [good h3] at hk
  | [], true => simp only [hr, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3; exact ⟨h3, rfl⟩
  | [r], true => simp only [hr, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3; exact ⟨h3, rfl⟩
  | _ :: _ :: _, true => simp [hr, hk] at h3

/-- 題名: 変数に入れる文の選択は、どれでも、副問い合わせの選択として選べる -/
theorem assigned_choice (k : Choice) : ∃ ch : Choice, ∀ {w : World} {db : Database} {s : Site} {sub : Rel}, ((Rel.assigned sub).den w db ch s (Row.full [])).errs = [] →
    ∃ s', (sub.den w db k s' []).errs = [] ∧ ((Rel.assigned sub).den w db ch s (Row.full [])).rows = [[((sub.den w db k s' []).rows.headD []).headD none]] := by
  refine ⟨.node {} fun _ => .node {} fun _ => .node {} fun _ => k, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := Rel.project_rows h
  obtain ⟨s', h3, h4⟩ := alone_at h1
  exact ⟨s', h3, h2.trans ((congrArg (List.map _) h4).trans rfl)⟩

/-- 題名: 時間が h のとき、始まりは、h の時刻を区切りに切り捨てた時刻である -/
theorem start_at {w : World} {db : Database} {ch : Choice} {s : Site} {p : TimePart} (hp : p ∈ sizes) {H : String} {h : Int} (hh : 0 ≤ h ∧ h < 87640656) (hH : db H = some [[some (.int h)]])
    (he : ((startPlan p H).den w db ch s (Row.full [])).errs = []) :
    ((startPlan p H).den w db ch s (Row.full [])).rows = [[some (.timestamp (truncMicros p (h * 3600000000 - 62135596800000000)))]] := by
  have hp' : p.truncTotal = true := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨ch', s', h1, -, h2⟩ := Rel.assigned_rows (o := []) he
  obtain ⟨l, el, -⟩ := Rel.withVar_den (w := w) (ch := ch'.kid 0) (s := s'.at 0) (out := Row.full []) hH
  refine h2.trans ?_
  rw [(Rel.project_rows h1).2, el]
  simp [rowOf, exprsOf, Row.full, startE_at hp' hh, EDen.pure]

/-- 題名: 終わりは、始まりと同じ時刻にも、次の区切りにもなりうる -/
theorem end_reached {p : TimePart} (hp : p ∈ sizes) {t : Int} (ht : IsStart p t) {e : Int} (he : e = t ∨ e = next p t) : ∃ ch : Choice, ∀ {w : World} {db : Database} {s : Site} {B : String}, db B = some [[some (.timestamp t)]] →
      ((endPlan p B).den w db ch s (Row.full [])).errs = [] → ((endPlan p B).den w db ch s (Row.full [])).rows = [[some (.timestamp e)]] := by
  let v : Value := if e = t then some (.float (.ofBits 0)) else some (.float (.ofBits 4602678819172646912))
  have hv : FreshFn.rand.Allows v = true := by simp only [v]; split <;> decide
  obtain ⟨ch, h⟩ := assigned_choice (.node {} fun _ => drawn v .plain)
  refine ⟨ch, fun {w db s B} hB h0 => ?_⟩
  obtain ⟨s', h1, h2⟩ := h (sub := .project [endE p] (draw (Rel.withVar B))) h0
  obtain ⟨l, el, -⟩ := Rel.withVar_den (w := w) (ch := .plain) (s := (s'.at 0).at 0) (out := Row.full []) hB
  have h3 := draw_rows hv el
  have h4 := (Rel.project_rows (o := []) h1).2.trans (congrArg (List.map _) h3)
  refine h2.trans ?_
  rw [show ([] : Cells) = Row.full [] from rfl, h4]
  have en := nextE_eval hp (env := w.env) (out := Row.full []) (x := some v) ht
  show [[((endE p).eval w.env (Row.full []) [some (some (.timestamp t)), some v]).val]] = _
  congr 2
  rw [endE, Expr.eval, en]
  by_cases c : e = t
  · subst c; simp only [v, ↓reduceIte]; rfl
  · obtain rfl := he.resolve_left c
    simp only [v, c, ↓reduceIte]; rfl


/-- A table that a query makes, with the choices of one run. -/
theorem runNodes_made {E : RunWorld} {vs : Views} {n : String} {q plan : Rel} {cols : List SqlType} {rest : Closure} {ch : Choice} {st : Nat → Step} {db : Database} {r : Row}
    (hc : cols.all SqlType.storedAsIs = true) (hp : (vs.plan q).push [] = plan) (he : (plan.den (E.at n) db ch (.top n) (Row.full [])).errs = [])
    (hr : (plan.den (E.at n) db ch (.top n) (Row.full [])).rows = [r]) :
    ∃ st', Closure.runNodes E vs ((n, .table q cols) :: rest) st' db = Closure.runNodes E vs rest st (db.set n [r]) := by
  refine ⟨fun i => match i with | 0 => { choice := ch } | i + 1 => st i, ?_⟩
  have e : (Delivery.pick ⟨cols, false, none⟩ db (vs.plan q)) = vs.plan q := rfl
  have a : (vs.plan q).answer ⟨cols, false, none⟩ (E.at n) db ch n = ⟨[r], true, []⟩ := by
    rw [Rel.answer_asIs hc]
    subst hp
    have ok := (vs.plan q).push [] |>.den_good _ _ _ _ _ he
    exact congr (congr (congrArg Run.mk hr) ok) he
  rw [Closure.runNodes_ok (by rw [e, a]), e, a]
  simp only [List.nil_append]
  rw [show ∀ sh : Shuffle Row, sh.run [r] = [r] from fun sh => List.perm_singleton.1 (sh.perm _)]

/-- **No span is left out.**

題名: 0001 年から 9998 年の終わりまでのどの区切りも、バッチの始まりになりうる。そのどれにも、終わりが次の区切りである実行と、始まりと同じ時刻である実行がある

変数:
* `E` — 実行の世界
* `p` — バッチの大きさ
* `b`、`e` — 始まりと終わり
* `H`、`B`、`N` — 任意の時間、始まり、終わりを持つテーブル -/
theorem window_reached {E : RunWorld} {vs : Views} {p : TimePart} (hp : p ∈ sizes) {b e : Int} (hb : IsStart p b) (he : e = b ∨ e = next p b) {H B N : String}
    (vH : vs.lookup H = none) (vB : vs.lookup B = none) (db : Database) :
    ∃ st, (Closure.runNodes E vs [(H, .table hourPlan [.int64]), (B, .table (startPlan p H) [.timestamp]), (N, .table (endPlan p B) [.timestamp])] st db).errs = [] ∧
      ∃ h : Int, (Closure.runNodes E vs [(H, .table hourPlan [.int64]), (B, .table (startPlan p H) [.timestamp]), (N, .table (endPlan p B) [.timestamp])] st db).db =
        ((db.set H [[some (.int h)]]).set B [[some (.timestamp b)]]).set N [[some (.timestamp e)]] := by
  have hp' : p.truncTotal = true := by
    simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  have hs := hb
  obtain ⟨h, hh, rfl⟩ := hb
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hh.1
  obtain ⟨c1, r1⟩ := hour_reached (w := E.at H) (db := db) (s := .top H) (h := n) (by omega)
  have g1 := plan_good ⟨fun _ => none, []⟩ (w := E.at H) (db := db) (ch := c1) (s := .top H) (q := hourPlan) (ts := [.int64]) (by intro c hc; cases hc) nofun rfl (by decide) hour_risks
  have hH : (db.set H [[some (.int n)]]) H = some [[some (.int n)]] := by simp [Database.set]
  generalize hd1 : db.set H [[some (.int n)]] = d1 at hH
  have hi : InInt64 (n : Int) := by simp only [InInt64, int64Min, int64Max]; omega
  have g2 : ((startPlan p H).den (E.at B) d1 .plain (.top B) (Row.full [])).errs = [] := by
    refine plan_good (ts := [.timestamp]) (one H .int64) (by intro c hc; cases hc) (fits_one hH (by simpa [Value.HasType, Datum.HasType] using hi) rfl) ?_ ?_ (start_step hp' (v := some (.int n)) (hasType_some.2 hi) hH).1
    · simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [startPlan, startE, Rel.assigned, Rel.alone, Rel.withVar, Rel.type?, one] <;> decide
    · simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl
  have r2 := start_at hp (H := H) hh hH g2
  have hB : (d1.set B [[some (.timestamp (truncMicros p (↑n * 3600000000 - 62135596800000000)))]]) B = some [[some (.timestamp (truncMicros p (↑n * 3600000000 - 62135596800000000)))]] := by
    simp [Database.set]
  generalize hd2 : d1.set B [[some (.timestamp (truncMicros p (↑n * 3600000000 - 62135596800000000)))]] = d2 at hB
  obtain ⟨c3, r3⟩ := end_reached hp hs he
  have g3 : ((endPlan p B).den (E.at N) d2 c3 (.top N) (Row.full [])).errs = [] := by
    refine plan_good (ts := [.timestamp]) (one B .timestamp) (by intro c hc; cases hc) (fits_one hB (hasType_some.2 (next_range hp hs).2.1) rfl) ?_ ?_ (end_step hp hs hB).1
    · simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [endPlan, endE, nextE, draw, Rel.assigned, Rel.alone, Rel.withVar, Rel.type?, one, Row.Typed, Datum.FieldsHaveType, Expr.types?, WinFn.type?] <;> rfl
    · simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨s3, e3⟩ := runNodes_made (E := E) (vs := vs) (n := N) (q := endPlan p B) (rest := []) (st := fun _ => {}) (cols := [.timestamp]) (by decide) (end_plan vB) g3 (r3 hB g3)
  obtain ⟨s2, e2⟩ := runNodes_made (E := E) (vs := vs) (n := B) (q := startPlan p H) (rest := [(N, .table (endPlan p B) [.timestamp])]) (st := s3) (cols := [.timestamp]) (by decide) (start_plan vH) g2 r2
  obtain ⟨s1, e1⟩ := runNodes_made (E := E) (vs := vs) (n := H) (q := hourPlan) (rest := [(B, .table (startPlan p H) [.timestamp]), (N, .table (endPlan p B) [.timestamp])]) (st := s2) (cols := [.int64]) (by decide) (by rfl) g1 r1
  refine ⟨s1, ?_, n, ?_⟩ <;> rw [e1, hd1, e2, hd2, e3]
  · rfl
  · rfl

end Flowtract.GoogleSql.Core.Batch

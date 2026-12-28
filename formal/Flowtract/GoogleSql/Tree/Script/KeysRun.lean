import Flowtract.GoogleSql.Tree.Script.KeysAsked
import Flowtract.GoogleSql.Tree.ProgressParts

/-!
# Flowtract.GoogleSql.Tree.Script.KeysRun — the check of a declared key has an outcome

`check_asked` says what a passed check means. Here: a check on tables whose rows have a value in every column has an outcome, a pass or an error (`check_runs`). So where no permitted run of a script fails, the check passes on
the rows as they are, also if the run at hand found fewer of them.

意味: キーの確認には、いつも結果かエラーがあること。
-/

namespace Flowtract.GoogleSql.Tree

open Core Build

/-- 意味: 確認の文が使う `=`、NOT、IS NULL に、どの値についても、結果かエラーがあること。 -/
structure CheckGiven (M : Meaning) : Prop where
  equal : ∀ sg t a b, ∃ res, M.scalar ⟨"GoogleSQL:$equal", sg, false⟩ [] t [a, b] res
  not : ∀ sg t a, ∃ res, M.scalar ⟨"GoogleSQL:$not", sg, false⟩ [] t [a] res
  isNull : ∀ sg t a, ∃ res, M.scalar ⟨"GoogleSQL:$is_null", sg, false⟩ [] t [a] res

/-- 題名: 契約の相手に同じ名前が無ければ、変換が使う関数の意味で、確認の文の `=`、NOT、IS NULL には、いつも結果かエラーがある

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前 -/
theorem check_given {D : Decls} {w : Core.World} {n : String}
    (hD : ∀ e ∈ D.externs, e.name ∉ ["GoogleSQL:$equal", "GoogleSQL:$not", "GoogleSQL:$is_null"]) : CheckGiven (meaning D w n) := by
  have callee : ∀ m ∈ ["GoogleSQL:$equal", "GoogleSQL:$not", "GoogleSQL:$is_null"], ∀ sg, scalarCallee D ⟨m, sg, false⟩ = none := fun m hm sg => by
    have : D.extern? m sg = none := by
      rw [Decls.extern?, Option.map_eq_none_iff, List.find?_eq_none]
      intro e he h
      exact hD e he ((of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1 ▸ hm)
    rw [scalarCallee]
    show (D.extern? m sg).bind _ = none
    rw [this]; rfl
  have typed : ∀ m ∈ ["GoogleSQL:$equal", "GoogleSQL:$not", "GoogleSQL:$is_null"], ∀ sg, typedOf ⟨m, sg, false⟩ = none := fun m hm sg => by
    unfold typedOf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals
      cases sg.ret.type.bind (·.sql?) with
      | none => rfl
      | some t => cases (expand sg.args []).mapM (·.bind (·.sql?)) <;> rfl
  have value : ∀ m ∈ ["GoogleSQL:$equal", "GoogleSQL:$not", "GoogleSQL:$is_null"], ∀ sg t vs op, freshOf m = none → calledFor ⟨m, sg, false⟩ [] t.sql? vs.length = some op →
      ∃ res, (meaning D w n).scalar ⟨m, sg, false⟩ [] t vs res := by
    intro m hm sg t vs op hf ho
    refine ⟨op.value w.env vs, ?_⟩
    simp only [meaning, callee m hm]
    rw [hf]
    exact ⟨op, ho, rfl⟩
  exact ⟨fun sg t a b => value _ (by simp) _ _ _ (.fn .eq) rfl (by rw [calledFor, typed _ (by simp)]; rfl),
    fun sg t a => value _ (by simp) _ _ _ (.fn .not) rfl (by rw [calledFor, typed _ (by simp)]; rfl),
    fun sg t a => value _ (by simp) _ _ _ (.fn .isNull) rfl (by rw [calledFor, typed _ (by simp)]; rfl)⟩

/-- 意味: テーブル `n` を読むと必ず内容かエラーがあり、内容のどの行にも、`cols` のうち値の意味を持つ列の値があること。 -/
def Valued (T : Tables) (n : String) (cols : List (String × Option Ty)) : Prop :=
  (∃ r, T n r) ∧ ∀ rows, T n (.ok rows) → ∀ s ∈ rows, ∀ (i : Nat) (c : String) (t : Ty), cols[i]? = some (c, some t) → t.sql?.isSome = true → (s i).isSome = true

namespace Asked

variable {M : Meaning} {x : Ctx} {o r : Asn}

/-- 意味: 式 `e` に、結果かエラーがあること。 -/
def Any (M : Meaning) (x : Ctx) (o r : Asn) (e : Expr) : Prop := ∃ res, Expr.Ev M x o r e res

theorem any_call {m : String} (hm : m ∉ lazyNames) {t : Ty} {as : List Expr} (hp : ∀ a ∈ as, partOf a = none) (ha : ∀ a ∈ as, Any M x o r a)
    (hs : ∀ vs : List Value, vs.length = as.length → ∃ res, M.scalar (fn m) [] t vs res) : Any M x o r (.call (fn m) t as) := by
  have hv : valueArgs as = as := List.filter_eq_self.2 fun a ha => by rw [hp a ha]; rfl
  have hq : as.filterMap partOf = [] := List.filterMap_eq_nil_iff.2 hp
  obtain ⟨res, h1, h2⟩ := exprs_run ha
  cases res with
  | error e => exact ⟨_, .callErr hm (by rw [hv]; exact h1)⟩
  | ok vs => obtain ⟨res, h3⟩ := hs vs (h2 vs rfl); exact ⟨_, .call hm (by rw [hv]; exact h1) (by rw [hq]; exact h3)⟩

theorem any_not (hM : CheckGiven M) {t : Ty} {a : Expr} (hp : partOf a = none) (ha : Any M x o r a) : Any M x o r (.call (fn "GoogleSQL:$not") t [a]) :=
  any_call (by decide) (by simp [hp]) (by simpa using ha) fun vs hl => by
    match vs, hl with
    | [v], _ => exact hM.not _ _ _

theorem any_isNull (hM : CheckGiven M) {t : Ty} {a : Expr} (hp : partOf a = none) (ha : Any M x o r a) : Any M x o r (.call (fn "GoogleSQL:$is_null") t [a]) :=
  any_call (by decide) (by simp [hp]) (by simpa using ha) fun vs hl => by
    match vs, hl with
    | [v], _ => exact hM.isNull _ _ _

theorem any_equal (hM : CheckGiven M) {t : Ty} {a b : Expr} (hp : partOf a = none) (hq : partOf b = none) (ha : Any M x o r a) (hb : Any M x o r b) :
    Any M x o r (.call (fn "GoogleSQL:$equal") t [a, b]) :=
  any_call (by decide) (by simp [hp, hq]) (by simpa using ⟨ha, hb⟩) fun vs hl => by
    match vs, hl with
    | [v, u], _ => exact hM.equal _ _ _ _

theorem any_exists {t : Ty} {ps : List Col} {s : Scan} (hp : ∀ c ∈ ps, ∃ v, r c.id = some v) (hs : ∀ p, (∀ c ∈ ps, ∃ v, p c.id = some v) → SRun M x p s) :
    Any M x o r (.subquery t "EXISTS" (ps.map (·, false)) none s) := by
  have some_ : ∀ l : List Col, (∀ c ∈ l, ∃ v, r c.id = some v) → ∃ vs, (l.map (·, false)).mapM (fun c : Col × Bool => if c.2 then o c.1.id else r c.1.id) = some vs := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons c l ih =>
      intro h
      obtain ⟨v, hv⟩ := h c List.mem_cons_self
      obtain ⟨vs, hvs⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
      exact ⟨v :: vs, by rw [List.map_cons, List.mapM_cons, hvs]; simp [hv]⟩
  obtain ⟨vs, hvs⟩ := some_ ps hp
  have hP : Params o r (ps.map (·, false)) (.of ((ps.map (·, false)).map (·.1.id)) vs) := ⟨vs, hvs, rfl⟩
  have hf := params_shown hP
  obtain ⟨res, h1, -⟩ := hs _ fun c hc => by
    obtain ⟨v, hv⟩ := hp c hc
    exact ⟨v, (hf c hc).1.trans hv⟩
  cases res with
  | error e => exact ⟨_, .subErr hP h1⟩
  | ok l => exact ⟨_, .exists hP h1⟩

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome = true) → ∃ bs, l.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
    obtain ⟨bs, hbs⟩ := mapM_some fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: bs, by rw [List.mapM_cons, hb, hbs]; rfl⟩

theorem readable_at {T : Tables} {n : String} {b : Nat} {cols : List (String × Option Ty)} (h : Valued T n cols) {rows : List Stored} (hr : T n (.ok rows)) {s : Stored} (hs : s ∈ rows) :
    ∀ y ∈ columnsFrom b cols, (s y.1).isSome = true := by
  intro y hy
  obtain ⟨⟨⟨c, t⟩, i⟩, hz, h1⟩ := List.mem_filterMap.1 hy
  obtain ⟨u, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨h3, h4⟩ := Option.filter_eq_some_iff.1 h2
  obtain rfl : t = some u := h3
  exact h.2 rows hr s hs i c u (List.mem_zipIdx_iff_getElem?.1 hz) h4

/-- The scan of a table of the check. -/
theorem table_runs {T : Tables} {n : String} {b : Nat} {cols : List (String × Option Ty)} (h : Valued T n cols) :
    SRun M (.mk T []) o (.table ⟨(columnsFrom b cols).map (·.2), false, []⟩ n "" ((columnsFrom b cols).map (·.1))) := by
  have hk : kept ((columnsFrom b cols).map (·.2)) = (columnsFrom b cols).map (·.2) := List.filter_eq_self.2 fun c hc => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc; exact (columnsFrom_mem hy).2
  have hat : Head.at ⟨(columnsFrom b cols).map (·.2), false, []⟩ ((columnsFrom b cols).map (·.1)) = (columnsFrom b cols).map (·.1) := by
    show ((((columnsFrom b cols).map (·.2)).zip ((columnsFrom b cols).map (·.1))).filter _).map _ = _
    rw [List.zip_map', List.filter_eq_self.2, List.map_map]
    · rfl
    · intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact (columnsFrom_mem hy).2
  obtain ⟨r, hr⟩ := h.1
  cases r with
  | error e => exact .err (.tableErr hr)
  | ok rows =>
    obtain ⟨vs, hvs⟩ := mapM_some (l := rows) (f := fun s => ((columnsFrom b cols).map (·.1)).mapM s) fun s hs => by
      obtain ⟨v, hv⟩ := mapM_some (l := (columnsFrom b cols).map (·.1)) (f := s) fun i hi => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hi; exact readable_at h hr hs y hy
      rw [hv]; rfl
    refine ⟨_, .table hr (by rw [hat]; exact hvs) (.refl _), ?_⟩
    rintro _ ⟨⟩ a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
    obtain ⟨s, _, hsv⟩ := each_left (each_mapM.1 hvs) v hv
    have hl := (each_mapM.1 hsv).length
    refine filled_slots.2 fun c hc => of_filled ?_ ?_
    · exact List.mem_map_of_mem hc
    · show (kept _ |>.map _).length ≤ _
      rw [hk, ← hl]; simp

theorem filter_runs {h : Head} {i : Scan} {p : Expr} (hh : ∀ c ∈ h.cols, c ∈ i.head.cols) (hi : SRun M x o i) (hp : ∀ r, (∀ c ∈ i.head.cols, ∃ v, r c.id = some v) → Any M x o r p) :
    SRun M x o (.filter h i p) := by
  refine hi.over (by simp [Scan.inputs]) fun l h1 h2 => ?_
  obtain ⟨res, h3, h4⟩ := keep_run (l := l) fun r hr => hp r (filled_slots.1 (h2 r hr))
  cases res with
  | error e => exact .err (.filterErr h1 h3)
  | ok k => exact .of (k := k) (fun l' hl => .filter h1 h3 hl) fun r hr c hc => filled_slots.1 (h2 r (h4 k rfl r hr)) c (hh c hc)

theorem sameKeys_runs (hM : CheckGiven M) {ds cs : List Col} (hd : ∀ d ∈ ds, ∃ v, r d.id = some v) (hc : ∀ c ∈ cs, ∃ v, o c.id = some v) : Any M x o r (keyBreaks.sameKeys ds cs) := by
  have one : ∀ e ∈ (ds.zip cs).map (fun x => Expr.call (fn "GoogleSQL:$equal") boolT [Build.at_ x.1, out x.2]), Any M x o r e := fun e he => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    obtain ⟨v, hv⟩ := hd _ (List.of_mem_zip hy).1
    obtain ⟨u, hu⟩ := hc _ (List.of_mem_zip hy).2
    exact any_equal hM rfl rfl ⟨_, (is_at hv _).2 rfl⟩ ⟨_, (is_out hu _).2 rfl⟩
  unfold keyBreaks.sameKeys
  split
  · rename_i e he; exact one e (by rw [he]; exact List.mem_cons_self)
  · exact conn_run (.inl rfl) one

theorem lookups_cols {b : Nat} {cols : List (String × Option Ty)} {ks : List Nat} {kc : List Col} (h : ks.mapM ((columnsFrom b cols).lookup ·) = some kc) :
    ∀ c ∈ kc, c ∈ (⟨(columnsFrom b cols).map (·.2), false, []⟩ : Head).cols := fun c hc => by
  obtain ⟨k, _, h1⟩ := each_left (lookups h) c hc
  exact List.mem_filter.2 ⟨List.mem_map.2 ⟨_, h1, rfl⟩, (columnsFrom_mem h1).2⟩

theorem key_runs (hM : CheckGiven M) {T : Tables} {n : String} {cols : List (String × Option Ty)} {ks : List Nat} {q : Scan} (hq : keyBreaks n cols ks = some q) (hT : Valued T n cols) :
    SRun M (.mk T []) o q := by
  obtain ⟨kc, hc, h1⟩ := Option.bind_eq_some_iff.1 hq
  obtain ⟨kd, hd, h1⟩ := Option.bind_eq_some_iff.1 h1
  cases h1
  refine filter_runs (fun _ h => h) (table_runs hT) fun r hr => conn_run (.inr rfl) fun e he => ?_
  have hc := fun c h => hr c (lookups_cols hc c h)
  rcases List.mem_append.1 he with he | he
  · obtain ⟨c, h1, rfl⟩ := List.mem_map.1 he
    obtain ⟨v, hv⟩ := hc c h1
    exact any_isNull hM rfl ⟨_, (is_at hv _).2 rfl⟩
  · rw [List.mem_singleton.1 he]
    refine any_exists hc fun p hp => ?_
    refine (filter_runs (fun _ h => h) (table_runs hT) fun r hr => sameKeys_runs hM (fun d h => hr d (lookups_cols hd d h)) hp).over (List.mem_singleton.2 rfl) fun l h1 h2 => ?_
    refine .of (k := (l.drop 1).take 1) (fun l' hl => .limit (n := some 1) (m := some 1) h1 ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ hl) fun r hr => filled_slots.1 (h2 r (List.mem_of_mem_drop (List.mem_of_mem_take hr)))

theorem reference_runs (hM : CheckGiven M) {T : Tables} {n p : String} {cols pcols : List (String × Option Ty)} {ks ps : List Nat} {q : Scan} (hq : refBreaks n cols ks p pcols ps = some q)
    (hT : Valued T n cols) (hP : Valued T p pcols) : SRun M (.mk T []) o q := by
  obtain ⟨_, _, hq⟩ := Option.bind_eq_some_iff.1 hq
  obtain ⟨kc, hc, h1⟩ := Option.bind_eq_some_iff.1 hq
  obtain ⟨kd, hd, h1⟩ := Option.bind_eq_some_iff.1 h1
  cases h1
  refine filter_runs (fun _ h => h) (table_runs hT) fun r hr => conn_run (.inl rfl) fun e he => ?_
  have hc := fun c h => hr c (lookups_cols hc c h)
  rcases List.mem_append.1 he with he | he
  · obtain ⟨c, h1, rfl⟩ := List.mem_map.1 he
    obtain ⟨v, hv⟩ := hc c h1
    exact any_not hM rfl (any_isNull hM rfl ⟨_, (is_at hv _).2 rfl⟩)
  · rw [List.mem_singleton.1 he]
    exact any_not hM rfl (any_exists hc fun p hp => filter_runs (fun _ h => h) (table_runs hP) fun r hr => sameKeys_runs hM (fun d h => hr d (lookups_cols hd d h)) hp)

theorem breaks_run (hM : CheckGiven M) {T : Tables} {q : Scan} (h : ∀ o, SRun M (.mk T []) o q) : ∃ res, Command.Ev M T (noneBreaks q) res := by
  obtain ⟨res, h1⟩ : Any M (.mk T []) .empty .empty (.call (fn "GoogleSQL:$not") boolT [.subquery boolT "EXISTS" [] none q]) :=
    any_not hM rfl (any_exists (ps := []) nofun fun p _ => h p)
  let c := new 0 keyColumn boolT
  cases res with
  | error e =>
    exact ⟨_, .assertErr (.err (.projectErr .singleRow (.err List.mem_cons_self (.err List.mem_cons_self h1))))⟩
  | ok v =>
    have h2 : Stmt.Ev M T ⟨[(keyColumn, c)], .project ⟨[c], false, []⟩ [(c, .call (fn "GoogleSQL:$not") boolT [.subquery boolT "EXISTS" [] none q])] (.singleRow ⟨[], false, []⟩), false⟩ (.ok [[v]]) := by
      refine .rows (l := [Asn.only [c.id] (Asn.empty.with (.of [c.id] [v]))]) (vs := [[v]]) (.project .singleRow (.cons (.cons h1 .nil) .nil) ?_) ?_ (.refl _)
      · exact .refl _
      · simp [Asn.vals, Asn.only, Asn.with, Asn.of]
    by_cases e : v = some (.bool true)
    · subst e; exact ⟨_, .assert h2⟩
    · exact ⟨_, .assertFails h2 e⟩

end Asked

open Asked

/-- 題名: 宣言されたキーについて置く確認には、読むテーブルのどの行にも列の値があれば、いつも結果かエラーがある

変数:
* `M` — 関数の意味
* `T` — 確認が読むテーブルの内容
* `s` — 確認を置く所で見えるもの
* `n` — キーのあるテーブルの名前
* `cols` — その列
* `k` — キー
* `c` — 置く確認 -/
theorem check_runs {M : Meaning} (hM : CheckGiven M) {T : Tables} {s : Scope} {n : String} {cols : List (String × Option Ty)} {k : TableKey} {c : Command} (hc : s.checkOf n cols k = some c)
    (hT : Valued T n cols) (hP : ∀ r, k.refers = some r → ∀ pcols, s.columns? r.1 = some pcols → Valued T r.1 pcols) : ∃ res, Command.Ev M T c res := by
  unfold Scope.checkOf at hc
  split at hc
  · cases hc
    refine breaks_run hM fun o => ?_
    generalize hq : Option.bind _ _ = q
    cases q with
    | none => exact table_runs hT
    | some q => obtain ⟨ks, _, h2⟩ := Option.bind_eq_some_iff.1 hq; exact key_runs hM h2 hT
  · rename_i p cs hr
    obtain ⟨pcols, hp, rfl⟩ := Option.map_eq_some_iff.1 hc
    refine breaks_run hM fun o => ?_
    generalize hq : Option.bind _ _ = q
    cases q with
    | none => exact table_runs hT
    | some q =>
      obtain ⟨ks, _, h2⟩ := Option.bind_eq_some_iff.1 hq
      obtain ⟨ps, _, h3⟩ := Option.bind_eq_some_iff.1 h2
      exact reference_runs hM h3 hT (hP _ hr _ hp)

end Flowtract.GoogleSql.Tree

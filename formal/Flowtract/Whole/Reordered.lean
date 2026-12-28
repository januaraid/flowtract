import Flowtract.GoogleSql.Tree.Script.Read
import Flowtract.GoogleSql.Tree.Script.Sem

/-!
# Flowtract.Whole.Reordered — the order in which a statement lists its columns does not matter

Where Dataform compares the columns before an update, it lists them in the order in which BigQuery gives them, and no order is asked for; Flowtract lists them in the order of the table. Here: the reader makes the same statement of both. `insert_order` for INSERT,
`clause_order` for a clause of a MERGE that changes or adds rows. `project_order`: a projection that lists its columns in another order gives the same rows.

The two texts are two requests to the analyzer. That its answers differ in nothing but the order of these lists is trusted.
-/

namespace Flowtract.GoogleSql.Tree

variable {t : Target} {ds : List Default}

theorem mapV_step {α β : Type} {f : α → V β} {a : α} {as : List α} {bs : List β} : mapV f (a :: as) = .ok bs ↔ ∃ b bs', f a = .ok b ∧ mapV f as = .ok bs' ∧ bs = b :: bs' := by
  simp only [mapV, both]
  cases f a <;> cases mapV f as <;> simp [Except.map, eq_comm]

/-- 意味: 並べ替えた並びの、値の並びも、同じ並べ替えになること。 -/
theorem mapV_perm {α β : Type} {f : α → V β} {as as' : List α} (h : as.Perm as') : ∀ {bs}, mapV f as = .ok bs → ∃ bs', mapV f as' = .ok bs' ∧ bs.Perm bs' := by
  induction h with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons a _ ih =>
    intro bs h
    obtain ⟨b, bs1, h1, h2, rfl⟩ := mapV_step.1 h
    obtain ⟨bs', h3, h4⟩ := ih h2
    exact ⟨_, mapV_step.2 ⟨_, _, h1, h3, rfl⟩, h4.cons _⟩
  | swap a b l =>
    intro bs h
    obtain ⟨b1, _, h1, h', rfl⟩ := mapV_step.1 h
    obtain ⟨b2, bs2, h2, h3, rfl⟩ := mapV_step.1 h'
    exact ⟨_, mapV_step.2 ⟨_, _, h2, mapV_step.2 ⟨_, _, h1, h3, rfl⟩, rfl⟩, .swap ..⟩
  | trans _ _ ih1 ih2 =>
    intro bs h
    obtain ⟨b1, h1, h2⟩ := ih1 h
    obtain ⟨b2, h3, h4⟩ := ih2 h1
    exact ⟨b2, h3, h2.trans h4⟩

theorem find_perm {β : Type} {l l' : List (Col × β)} (h : l.Perm l') : (l.map (·.1)).Nodup → ∀ c : Col, l.find? (·.1 == c) = l'.find? (·.1 == c) := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons a _ ih =>
    intro hn c
    have := ih (List.nodup_cons.1 hn).2 c
    cases e : a.1 == c <;> simp [e, this]
  | swap a b l =>
    intro hn c
    have hab : b.1 ≠ a.1 := by simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn; exact hn.1.1
    by_cases h1 : a.1 = c <;> by_cases h2 : b.1 = c
    · exact absurd (h2.trans h1.symm) hab
    all_goals simp [h1, h2]
  | trans h1 _ ih1 ih2 => exact fun hn c => (ih1 hn c).trans (ih2 ((h1.map _).nodup_iff.1 hn) c)

theorem newRow_perm {l l' : List (Col × Expr)} (h : l.Perm l') (hn : (l.map (·.1)).Nodup) (other : Col → Expr) : newRow t l other = newRow t l' other := by
  unfold newRow
  exact List.map_congr_left fun c _ => by rw [find_perm h hn c]

theorem given_keys {f : Col × RawValue → V Expr} : ∀ {zs : List (Col × RawValue)} {bs : List (Col × Expr)}, mapV (fun x => (f x).map fun v => (x.1, v)) zs = .ok bs → bs.map (·.1) = zs.map (·.1)
  | [], _, h => by cases h; rfl
  | z :: zs, _, h => by
    obtain ⟨b, bs, h1, h2, rfl⟩ := mapV_step.1 h
    cases h3 : f z <;> rw [h3] at h1 <;> cases h1
    simp [given_keys h2]

theorem rest_keys {f : Col → V Expr} : ∀ {zs : List Col} {bs : List (Col × Expr)}, mapV (fun c => (f c).map fun v => (c, v)) zs = .ok bs → bs.map (·.1) = zs
  | [], _, h => by cases h; rfl
  | z :: zs, _, h => by
    obtain ⟨b, bs, h1, h2, rfl⟩ := mapV_step.1 h
    cases h3 : f z <;> rw [h3] at h1 <;> cases h1
    simp [rest_keys h2]

/-- The row a statement writes, when the same columns with the same values are listed in another order. -/
theorem row_order (ht : t.cols.Nodup) {cols cols' : List Col} {vs vs' : List RawValue} (hl : cols'.length = vs'.length) (h : (cols.zip vs).Perm (cols'.zip vs')) {row} (hr : Scope.rowOf t ds cols vs = .ok row) :
    Scope.rowOf t ds cols' vs' = .ok row ∧ cols.Perm cols' := by
  unfold Scope.rowOf at hr ⊢
  split at hr
  · cases hr
  rename_i hc
  simp only [not_or, Decidable.not_not, Bool.not_eq_true', Bool.not_eq_false] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have hcols : cols.Perm cols' := by
    have := h.map (·.1)
    rwa [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at this
  have hc' : ¬ (cols'.length ≠ vs'.length ∨ ¬ cols'.Nodup ∨ (!cols'.all t.cols.contains) = true ∨ (!(cols'.zip vs').all (fun x => x.1.type == valueType x.2)) = true) := by
    simp only [not_or, Decidable.not_not, Bool.not_eq_true', Bool.not_eq_false]
    refine ⟨hl, hcols.nodup_iff.1 h2, ?_, ?_⟩
    · rw [List.all_eq_true] at h3 ⊢; exact fun c hc => h3 c (hcols.mem_iff.2 hc)
    · rw [List.all_eq_true] at h4 ⊢; exact fun c hc => h4 c (h.mem_iff.2 hc)
  rw [ite_eq_right hc']
  have hrest : (t.cols.filter fun c => !cols'.contains c) = t.cols.filter fun c => !cols.contains c := List.filter_congr fun c _ => by
    have := hcols.mem_iff (a := c)
    by_cases e : c ∈ cols <;> simp_all
  rw [hrest]
  obtain ⟨given, g1, hr⟩ := bind_ok.1 hr
  obtain ⟨rest, g2, hr⟩ := bind_ok.1 hr
  obtain ⟨given', g3, g4⟩ := mapV_perm h g1
  refine ⟨bind_ok.2 ⟨given', g3, bind_ok.2 ⟨rest, g2, ?_⟩⟩, hcols⟩
  cases hr
  refine congrArg Except.ok (newRow_perm (g4.append_right _) ?_ _).symm
  rw [List.map_append, given_keys g1, rest_keys g2, List.map_fst_zip (by omega)]
  refine List.nodup_append.2 ⟨h2, ht.filter _, fun a ha b hb e => ?_⟩
  subst e
  simp [ha] at hb

theorem lookup_perm {l l' : List (Col × Expr)} (h : l.Perm l') (hn : (l.map (·.1)).Nodup) : newRow t l = newRow t l' := funext fun _ => newRow_perm h hn _

/-- What an UPDATE, or the clause of a MERGE that changes rows, sets, when the same items are listed in another order. -/
theorem sets_order {items items' : List (Expr × RawValue)} (h : items.Perm items') {sets} (hs : setsOf t ds items = .ok sets) : ∃ sets', setsOf t ds items' = .ok sets' ∧ newRow t sets = newRow t sets' := by
  unfold setsOf at hs ⊢
  obtain ⟨xs, h1, h2⟩ := bind_ok.1 hs
  split at h2
  · rename_i hn
    cases h2
    obtain ⟨ys, h3, h4⟩ := mapV_perm h h1
    exact ⟨ys, bind_ok.2 ⟨ys, h3, ite_eq_left ((h4.map _).nodup_iff.1 hn)⟩, lookup_perm h4 hn⟩
  · cases h2

/-- 意味: 値の書かれた並びに、DEFAULT が無いこと。 -/
def NoDefault (vs : List RawValue) : Prop := ∀ v ∈ vs, v.isLeft = false

/-- 意味: MERGE の 2 つの句が、列の挙げ方の順だけで違うこと。同じ相手と条件と動作で、挿入する列は、同じ値と組のまま並べ替えたもの、変える項目も、並べ替えたものである。DEFAULT は、どこにも書かれていない。 -/
def ClauseMoved (c c' : RawClause) : Prop :=
  c.1 = c'.1 ∧ c.2.1 = c'.2.1 ∧ c.2.2.1 = c'.2.2.1 ∧
  (match c.2.2.2.2.1, c'.2.2.2.2.1 with
    | none, none => c.2.2.2.1 = c'.2.2.2.1
    | some r, some r' => (c.2.2.2.1.length = r.length ∧ c'.2.2.2.1.length = r'.length) ∧ (c.2.2.2.1.zip r).Perm (c'.2.2.2.1.zip r') ∧ NoDefault r ∧ NoDefault r'
    | _, _ => False) ∧
  c.2.2.2.2.2.Perm c'.2.2.2.2.2 ∧ NoDefault (c.2.2.2.2.2.map (·.2))

theorem left_same {cols cols' : List Col} {r r' : List (List RawValue)} (h : cols.Perm cols') (hr : ∀ v ∈ r, NoDefault v) (hr' : ∀ v ∈ r', NoDefault v) : leftToDefault t cols r = leftToDefault t cols' r' := by
  have none {cols : List Col} {r : List (List RawValue)} (hr : ∀ v ∈ r, NoDefault v) : ((r.flatMap fun r => cols.zip r).filter fun x => x.2.isLeft) = [] := by
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    obtain ⟨v, hv, hx⟩ := List.mem_flatMap.1 hx
    simp [hr v hv x.2 (List.of_mem_zip hx).2]
  unfold leftToDefault
  rw [none hr, none hr', List.filter_congr fun c _ => by rw [show cols.contains c = cols'.contains c from by have := h.mem_iff (a := c); by_cases e : c ∈ cols <;> simp_all]]

theorem assigned_none {items : List (Expr × RawValue)} (h : NoDefault (items.map (·.2))) : assignedDefault items = [] := by
  refine List.filterMap_eq_nil_iff.2 fun x hx => ?_
  have := h x.2 (List.mem_map_of_mem hx)
  split
  · simp at this
  · rfl

/-- 意味: 相手の側 `side` と条件 `cond` の決まった句を、動作から作る（`Scope.clauseOf` の後半）。 -/
def actOf (t : Target) (ds : List Default) (side : Side) (cond : Expr) (action : String) (cols : List Col) (row : Option (List RawValue)) (items : List (Expr × RawValue)) : V Clause :=
  match action, cols, row, items, side with
  | "DELETE", [], none, [], .both | "DELETE", [], none, [], .target => .ok ⟨side, cond, none⟩
  | "UPDATE", [], none, items, .both | "UPDATE", [], none, items, .target => do
    let sets ← setsOf t ds items
    .ok ⟨side, cond, some (newRow t sets fun c => .col c false)⟩
  | "INSERT", cols, some row, [], .source => do .ok ⟨side, cond, some (← Scope.rowOf t ds cols row)⟩
  | a, _, _, _, _ => refuse (.inconsistent "ResolvedMergeWhenProto" ("the action " ++ a ++ " does not fit the clause"))

/-- 意味: 答えに書かれた、句の相手の側。 -/
def sideOf (side : String) : V Side :=
  match side with
  | "MATCHED" => .ok .both
  | "NOT_MATCHED_BY_SOURCE" => .ok .target
  | "NOT_MATCHED_BY_TARGET" => .ok .source
  | x => refuse (.value "ResolvedMergeWhenProto" "match_type" x "MATCHED, NOT_MATCHED_BY_SOURCE and NOT_MATCHED_BY_TARGET")

theorem clauseOf_act (side : String) (cond : Option Expr) (action : String) (cols : List Col) (row : Option (List RawValue)) (items : List (Expr × RawValue)) :
    Scope.clauseOf t ds (side, cond, action, cols, row, items) = sideOf side >>= fun sd => actOf t ds sd (cond.getD trueExpr) action cols row items := by
  unfold Scope.clauseOf sideOf
  dsimp only
  split
  · rfl
  · rfl
  · rfl
  · rename_i h1 h2 h3
    split
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · rfl

/-- 題名: MERGE の句は、挿入する列と、変える列を、どの順に挙げても、同じ句として読まれる

変数:
* `t` — 文が変えるテーブル。同じ列は 2 度無い
* `ds` — 列の既定の値
* `c`、`c'` — 句。列の順だけが違う
* `r` — 読み取った句 -/
theorem clause_order (ht : t.cols.Nodup) {c c' : RawClause} (h : ClauseMoved c c') {r} (hr : Scope.clauseOf t ds c = .ok r) : Scope.clauseOf t ds c' = .ok r := by
  obtain ⟨side, cond, action, cols, row, items⟩ := c
  obtain ⟨side', cond', action', cols', row', items'⟩ := c'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3
  rw [clauseOf_act] at hr ⊢
  obtain ⟨sd, e1, hr'⟩ := bind_ok.1 hr
  clear hr
  rename _ => hr
  refine bind_ok.2 ⟨sd, e1, ?_⟩
  unfold actOf at hr ⊢
  cases row with
  | none =>
    cases row' with
    | some => exact h4.elim
    | none =>
      dsimp only at h4
      subst h4
      split at hr
      · cases h5.nil_eq; exact hr
      · cases h5.nil_eq; exact hr
      · obtain ⟨sets, e2, hr⟩ := bind_ok.1 hr
        obtain ⟨sets', e3, e4⟩ := sets_order h5 e2
        exact bind_ok.2 ⟨sets', e3, by rw [← e4]; exact hr⟩
      · obtain ⟨sets, e2, hr⟩ := bind_ok.1 hr
        obtain ⟨sets', e3, e4⟩ := sets_order h5 e2
        exact bind_ok.2 ⟨sets', e3, by rw [← e4]; exact hr⟩
      · contradiction
      · cases hr
  | some row =>
    cases row' with
    | none => exact h4.elim
    | some row' =>
      split at hr
      · contradiction
      · contradiction
      · contradiction
      · contradiction
      · rename_i e; cases e
        cases h5.nil_eq
        obtain ⟨v, e2, hr⟩ := bind_ok.1 hr
        exact bind_ok.2 ⟨v, (row_order ht h4.1.2 h4.2.1 e2).1, hr⟩
      · cases hr

/-- 題名: 走査の渡す列を、どの順に挙げても、射影の結果の行は同じである

変数:
* `M` — 関数の意味
* `x`、`o` — 問い合わせを評価する場所と、外側の行
* `h`、`h'` — 渡す列の並び。順だけが違う
* `cs`、`i` — 計算する列と、元の走査
* `res` — 結果 -/
theorem project_order {M : Meaning} {x : Ctx} {o : Asn} {h h' : Head} (ha : h.all.Perm h'.all) (ho : h.ordered = h'.ordered) {cs : List (Col × Expr)} {i : Scan} {res} (hr : Scan.Ev M x o (.project h cs i) res) :
    Scan.Ev M x o (.project h' cs i) res := by
  have hid : ∀ c, c ∈ h.ids ↔ c ∈ h'.ids := fun c => ((ha.filter _).map _).mem_iff
  have honly : Asn.only h.ids = Asn.only h'.ids := funext fun a => funext fun c => by simp only [Asn.only, hid c]
  cases hr with
  | project h1 h2 h3 => exact .project h1 h2 (by unfold Delivered at h3 ⊢; rw [← honly, ← ho]; exact h3)
  | projectErr h1 h2 => exact .projectErr h1 h2
  | input h1 h2 => exact .input h1 h2

theorem target_cols {s : Scope} {t : RawTarget} {t1 : Target} {x : ScopeTable} (h : s.targetOf t = .ok (t1, x)) : t1.cols = t.1.all := by
  unfold Scope.targetOf at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem flatMap_same {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by rw [List.flatMap_cons, List.flatMap_cons, h a (.head _), flatMap_same fun x hx => h x (.tail _ hx)]

/-- 題名: 問い合わせの行を加える INSERT は、列と、そこに書く問い合わせの列を、組のまま並べ替えても、問い合わせのほかは同じ文として読まれる

変数:
* `s` — 文の前に見えるもの
* `place`、`joined` — 文の場所と、変数のテーブル
* `t` — 文が変えるテーブル。同じ列は 2 度無い
* `mode`、`a` — 書き方と、列の使い方の記録
* `cols`、`out`、`q` — 列の並び、問い合わせの列の並び、問い合わせ。`'` の付くものは、並べ替えた文のもの
* `r` — 読み取った文と、その後に見えるもの -/
theorem insert_order {s : Scope} {place : Option String} {joined : List (Col × String)} {t : RawTarget} (ht : t.1.all.Nodup) {mode : String} {cols cols' out out' : List Col} {q q' : Scan} {a a' : List String} (hl : cols'.length = out'.length)
    (h : (cols.zip out).Perm (cols'.zip out')) {r} (hr : RawStmt.commands s place joined (.insert t mode cols (some q) out [] a) = .ok r) :
    ∃ t1 row, r.1 = [.dml t1 (.insert [(q, row)])] ∧ RawStmt.commands s place joined (.insert t mode cols' (some q') out' [] a') = .ok ([.dml t1 (.insert [(q', row)])], r.2) := by
  simp only [RawStmt.commands] at hr ⊢
  obtain ⟨⟨t1, x⟩, e1, hr⟩ := bind_ok.1 hr
  have htt := target_cols e1
  dsimp only at hr
  split at hr
  · cases hr
  rename_i e2
  obtain ⟨row, e3, hr⟩ := bind_ok.1 hr
  cases hr
  let f : Col × Col → Col × RawValue := fun p => (p.1, .inr (.col p.2 false))
  have hz : ∀ cs os : List Col, cs.zip (os.map fun c => (.inr (.col c false) : RawValue)) = (cs.zip os).map f := fun cs os => by rw [List.zip_map_right]; rfl
  obtain ⟨e4, e5⟩ := row_order (htt ▸ ht) (cols' := cols') (vs' := out'.map fun c => (.inr (.col c false) : RawValue)) (by simpa using hl) (by rw [hz, hz]; exact h.map f) e3
  refine ⟨t1, row, rfl, bind_ok.2 ⟨(t1, x), e1, ?_⟩⟩
  dsimp only
  rw [ite_eq_right e2]
  refine bind_ok.2 ⟨row, e4, ?_⟩
  rw [left_same (t := t1) e5 (r := []) (r' := []) (by simp) (by simp)]

/-- 題名: MERGE は、どの句の列をどの順に挙げても、同じ文として読まれ、その後に見えるものも同じである

変数:
* `s` — 文の前に見えるもの
* `place`、`joined` — 文の場所と、変数のテーブル
* `t` — 文が変えるテーブル。同じ列は 2 度無い
* `source`、`on` — 相手の行と、照らし合わせる条件
* `ps` — 句の組の並び。どの組も、列の順だけが違う
* `a`、`a'` — 列の使い方の記録
* `r` — 読み取った文と、その後に見えるもの -/
theorem merge_order {s : Scope} {place : Option String} {joined : List (Col × String)} {t : RawTarget} (ht : t.1.all.Nodup) {source : Scan} {on : Expr} {ps : List (RawClause × RawClause)} (h : ∀ p ∈ ps, ClauseMoved p.1 p.2) {a a' : List String} {r}
    (hr : RawStmt.commands s place joined (.merge t a source on (ps.map (·.1))) = .ok r) : RawStmt.commands s place joined (.merge t a' source on (ps.map (·.2))) = .ok r := by
  simp only [RawStmt.commands] at hr ⊢
  obtain ⟨⟨t1, x⟩, e1, hr⟩ := bind_ok.1 hr
  refine bind_ok.2 ⟨(t1, x), e1, ?_⟩
  dsimp only at hr ⊢
  obtain ⟨cs, e2, hr⟩ := bind_ok.1 hr
  have hcs : ∀ {ps : List (RawClause × RawClause)} {cs}, (∀ p ∈ ps, ClauseMoved p.1 p.2) → mapV (Scope.clauseOf t1 x.defaults) (ps.map (·.1)) = .ok cs → mapV (Scope.clauseOf t1 x.defaults) (ps.map (·.2)) = .ok cs := by
    intro ps
    induction ps with
    | nil => exact fun _ h => h
    | cons p ps ih =>
      intro cs h h1
      obtain ⟨b, bs, h2, h3, rfl⟩ := mapV_step.1 h1
      exact mapV_step.2 ⟨b, bs, clause_order (target_cols e1 ▸ ht) (h p (.head _)) h2, ih (fun q hq => h q (.tail _ hq)) h3, rfl⟩
  refine bind_ok.2 ⟨cs, hcs h e2, ?_⟩
  rw [← hr]
  refine congrArg (fun u : List String => (Except.ok (t1.changed (.merge (sourceWith joined.length source joined) on cs), s.relies x u.eraseDups) : V (List Command × Scope))) ?_
  rw [List.flatMap_map, List.flatMap_map]
  refine flatMap_same fun p hp => ?_
  obtain ⟨⟨side, cond, action, cols, row, items⟩, side', cond', action', cols', row', items'⟩ := p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h _ hp
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢
  subst h1 h2 h3
  split
  · cases row with
    | none => cases row' with
      | none => dsimp only at h4; rw [h4]
      | some => exact h4.elim
    | some v => cases row' with
      | none => exact h4.elim
      | some v' =>
        obtain ⟨⟨l1, l2⟩, h7, h8, h9⟩ := h4
        have hc : cols.Perm cols' := by
          have := h7.map (·.1)
          rwa [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at this
        exact (left_same hc (by simpa using h8) (by simpa using h9)).symm
  · rw [assigned_none h6, assigned_none fun v hv => h6 v (((h5.map _).mem_iff).2 hv)]

end Flowtract.GoogleSql.Tree

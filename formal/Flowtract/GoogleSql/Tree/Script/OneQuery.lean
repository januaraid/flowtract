import Flowtract.GoogleSql.Tree.Script.Free
import Flowtract.GoogleSql.Tree.Script.Fades

/-!
# Flowtract.GoogleSql.Tree.Script.OneQuery — one query whose tables, and whose own table, lose rows by age

What `Script.Free` is for a script, `Stmt.Asked` is for a node that is one query: the query **as it was read**, each of its scans without some of the rows that can have expired, and
its own table without some of those it wrote. `Stmt.asked_ev`: the statement that is delivered permits every such run.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)

/-- 意味: 走査のそれぞれが、`L` によって消えうる行のいくつかを欠いた、自分だけの内容を読むとき、問い合わせ文 `s` に許される結果が `res` であること。`now` は、文が始まった時点。 -/
def Stmt.Free (M : Meaning) (now : Int) (L : String → Option Fading) (T : Tables) (s : Stmt) (res : Except Err (List (List Value))) : Prop :=
  ∃ (p : String → Bool) (base : String → String) (s' : Stmt) (T' : Tables), s = s'.rename base ∧ s'.scan.only p = true ∧ Finds p base L now T T' ∧ Stmt.Ev M T' s' res

/-- 意味: 問い合わせ文 `s` の結果のテーブルから、期限 `e` で消えうる行。 -/
def Stmt.fades (s : Stmt) (e : Schema.Expiry) : Option Fading := Fading.of "" (s.output.map fun c => (c.1, c.2.type)) e

/-- **What a query leaves in its table while rows go anywhere.** Nothing Flowtract added is in it.

意味: 問い合わせ文 `s` を、読んだとおりに 1 回実行して、結果を書き込んだテーブルの行が `r` でありうること。走査のそれぞれは、消えうる行のいくつかを欠いてよく（`Stmt.Free`）、書き込んだ行も、
テーブルの期限 `e` で消えうるものは、いくつ消えていてもよい。失敗したなら、そのエラー。 -/
def Stmt.Asked (M : Meaning) (now : Int) (L : String → Option Fading) (e : Schema.Expiry) (T : Tables) (s : Stmt) (r : Except Err (List (List Value))) : Prop :=
  ∃ res, s.Free M now L T res ∧
    match res >>= s.written with
    | .error x => r = .error x
    | .ok all => match s.fades e with
      | none => r = .ok all
      | some f => ∃ kept, r = .ok kept ∧ Lost (fun v => f.May now (store v)) all kept

/-! ## The scans -/

section
variable {D : Decls} {w : Core.World} {node : String} {T : Tables} {es : List Fading} {L : String → Option Fading} {s : Stmt}

/-- 題名: どの走査も、消えうる行を欠いてよい問い合わせの結果は、書き加えた問い合わせに許される

変数:
* `es` — 書き加えた、消えうる行
* `L` — テーブルごとの、消えうる行。`hL`: 書き加えたものと同じである
* `hw` — 再帰の作業テーブルの行は消えない
* `full` — 行は、値を持つ列のすべてに値を持つ -/
theorem Stmt.free_ev (hD : Aging.Free D) (hL : ∀ n, L n = es.find? (·.table = n)) (hw : es.find? (·.table = Core.workName) = none)
    (full : ∀ n f t, L n = some f → T n (.ok t) → f.Full t) {res} (h : s.Free (meaning D w node) w.env.now L T res) :
    Stmt.Ev (meaning D w node) T (s.lossy es) res := by
  obtain ⟨p, base, s', T', rfl, h1, h2, h3⟩ := h
  rw [Stmt.lossy_eq]
  refine Stmt.losses_ev hD ⟨fun n hn r hr => ?_, h2.work, h2.apart, hw⟩ h1 h3
  rcases h2.tables n hn r hr with h4 | ⟨f, t, t', h4, rfl, h5, h6⟩
  · cases hf : es.find? (·.table = base n) with
    | none => exact h4
    | some f =>
      cases r with
      | error => exact h4
      | ok t => exact ⟨t, h4, full _ f t ((hL _).trans hf) h4, .none t⟩
  · rw [← hL, h4]
    exact ⟨t, h5, full _ f t h4 h5, h6⟩

/-! ## The rows of the table itself -/

theorem each_lost {α β : Type} {R : α → β → Prop} {as : List α} {bs k g : List β} (h : Each R as bs) (hp : bs.Perm (k ++ g)) :
    ∃ ka ga, as.Perm (ka ++ ga) ∧ Each R ka k ∧ Each R ga g := by
  have zip : ∀ {as : List α} {bs : List β}, Each R as bs → ∃ z : List (α × β), as = z.map (·.1) ∧ bs = z.map (·.2) ∧ ∀ p ∈ z, R p.1 p.2 := by
    intro as
    induction as with
    | nil => intro bs h; cases bs with | nil => exact ⟨[], rfl, rfl, nofun⟩ | cons => exact h.elim
    | cons a as ih =>
      intro bs h
      cases bs with
      | nil => exact h.elim
      | cons b bs =>
        obtain ⟨z, rfl, rfl, h3⟩ := ih h.2
        exact ⟨(a, b) :: z, rfl, rfl, List.forall_mem_cons.2 ⟨h.1, h3⟩⟩
  obtain ⟨z, rfl, rfl, h3⟩ := zip h
  obtain ⟨z', h4, h5⟩ := perm_image hp.symm z rfl
  obtain ⟨z1, z2, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 h5.symm
  have back : ∀ l : List (α × β), (∀ p ∈ l, R p.1 p.2) → Each R (l.map (·.1)) (l.map (·.2)) := fun l h => by
    induction l with
    | nil => trivial
    | cons p l ih => exact ⟨h p (.head _), ih fun q hq => h q (.tail _ hq)⟩
  exact ⟨z1.map (·.1), z2.map (·.1), by rw [← List.map_append]; exact (h4.map _).symm,
    back z1 fun p hp => h3 p (h4.mem_iff.1 (List.mem_append_left _ hp)), back z2 fun p hp => h3 p (h4.mem_iff.1 (List.mem_append_right _ hp))⟩

/-- 題名: 期限の付いた結果の行の、消えていてよいもののどれを除いた結果も、`Scan.loseRows` に許される

`Scan.loseRows_ok` の片方の向きを、結果の行の並び 1 つについて述べる。 -/
theorem Scan.loseRows_some (hD : Aging.Free D) {x : Ctx} {o : Asn} {f : Fading} {cols : List Col} {s : Scan} {all kept rows : List Asn} (h1 : Scan.Ev (meaning D w node) x o s (.ok all))
    (hs : ∀ r ∈ all, f.Shown cols r) (h2 : Lost (f.Gone cols w.env.now) all kept) (h3 : Delivered ⟨s.head.all, false, []⟩ kept rows) :
    Scan.Ev (meaning D w node) x o (s.loseRows f cols) (.ok rows) := by
  obtain ⟨u, rfl, a2, a3⟩ := h2.tagged
  refine .filter h1 (k := (u.filter (·.2)).map (·.1)) ?_ (by unfold Delivered at h3 ⊢; exact h3.trans (a2.symm.map _))
  clear h1 h3 a2 h2
  induction u with
  | nil => exact .nil
  | cons p u ih =>
    have ih := ih (fun r hr => hs r (.tail _ hr)) fun p hp => a3 p (.tail _ hp)
    obtain ⟨r, d⟩ := p
    have hr := hs r (.head _)
    cases d with
    | true => exact .yes ((Fading.test_ev hD hr).2 ⟨true, rfl, fun h => absurd rfl h⟩) ih
    | false => exact .no ((Fading.test_ev hD hr).2 ⟨false, rfl, fun _ => a3 _ (.head _) rfl⟩) (by simp) ih

/-- Writing a row changes no date and no time: a value that changes when it is written stands for no moment. -/
theorem written_moment : ∀ {xs ys : List Value} {ts : List Core.SqlType} {i : Nat} {x : Value}, Core.Datum.writeFields xs ts = some ys → xs[i]? = some x →
    Aging.moment x = none ∨ ys[i]? = some x
  | [], _, _, _, _, _, h1 => by cases h1
  | x :: xs, _, [], _, _, h, h1 => by cases x <;> (unfold Core.Datum.writeFields at h; cases h; exact .inr h1)
  | none :: xs, _, t :: ts, i, y, h, h1 => by
    unfold Core.Datum.writeFields at h
    obtain ⟨zs, h3, rfl⟩ := Option.map_eq_some_iff.1 h
    cases i with
    | zero => cases h1; exact .inl rfl
    | succ i => exact written_moment (xs := xs) (i := i) h3 h1
  | some d :: xs, _, t :: ts, i, y, h, h1 => by
    unfold Core.Datum.writeFields at h
    split at h
    · rename_i d' zs h3 h4
      cases h
      cases i with
      | zero =>
        cases h1
        unfold Core.Datum.write at h3
        split at h3
        · exact .inl rfl
        · exact .inl rfl
        · exact .inl rfl
        · cases h3; exact .inr rfl
      | succ i => exact written_moment (xs := xs) (i := i) h4 h1
    · cases h

theorem mapM_alike {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, List.mapM_cons, h a (.head _), mapM_alike fun b hb => h b (.tail _ hb)]

/-- The value of a row at the place of an output column is the value of the column. -/
theorem at_place {r : Asn} {v : List Value} : ∀ {cs : List (String × Col)} {i : Nat} {c : Col}, r.vals (cs.map (·.2.id)) = some v → (cs.map (·.2))[i]? = some c → v[i]? = r c.id := by
  intro cs
  induction cs generalizing v with
  | nil => intro i c _ h; cases h
  | cons d cs ih =>
    intro i c h h1
    cases v with
    | nil => exact (each_mapM.1 h).elim
    | cons x xs =>
      have h := each_mapM.1 h
      cases i with
      | zero => cases h1; exact h.1.symm
      | succ i => exact ih (v := xs) (i := i) (each_mapM.2 h.2) h1

/-- 意味: 問い合わせ文 `s` を、読んだとおりに 1 回評価した結果の行が、書き込む前に、`r` でありうること。走査のそれぞれは、消えうる行のいくつかを欠いてよく（`Stmt.Free`）、結果の行も、
期限 `e` で消えうるものは、いくつ消えていてもよい。書き込んだものについて述べる `Stmt.Asked` と違い、値は計算したままである。 -/
def Stmt.Thinned (M : Meaning) (now : Int) (L : String → Option Fading) (e : Schema.Expiry) (T : Tables) (s : Stmt) (r : Except Err (List (List Value))) : Prop :=
  ∃ res, s.Free M now L T res ∧
    match res with
    | .error x => r = .error x
    | .ok all => match s.fades e with
      | none => r = .ok all
      | some f => ∃ kept, r = .ok kept ∧ Lost (fun v => f.May now (store v)) all kept

/-- The rows that stay, whatever they are, are found by the filter. -/
theorem Stmt.loseRows_some (hD : Aging.Free D) {s : Stmt} {T : Tables} (out : ∀ c ∈ s.output, c.2.id ∈ s.scan.head.ids) {e : Schema.Expiry} {f : Fading} (hf : s.fades e = some f) {rows kv : List (List Value)}
    (h : Stmt.Ev (meaning D w node) T s (.ok rows)) (hk : Lost (fun v => f.May w.env.now (store v)) rows kv) : Stmt.Ev (meaning D w node) T (s.loseRows e) (.ok kv) := by
  have he : s.loseRows e = { s with scan := s.scan.loseRows f (s.output.map (·.2)) } := by unfold Stmt.loseRows; rw [show Fading.of "" _ e = some f from hf]
  rw [he]
  obtain ⟨gv, hp, hg⟩ := hk
  cases h with
  | @rows l vs _ k1 h3 h4 =>
    have hsh : ∀ r ∈ l, f.Shown (s.output.map (·.2)) r := fun r hr a c h5 h6 => by
      obtain ⟨v, h7, -, h8⟩ := each_mem (each_mapM.1 h3) r hr
      have h9 := at_place h8 h6
      have h10 : (v[a.at]?).isSome = true := by
        have e : v.length = s.output.length := by rw [← (each_mapM.1 h8).length, List.length_map]
        obtain ⟨h11, -⟩ := List.getElem?_eq_some_iff.1 h6
        rw [List.length_map, ← e] at h11
        simp [h11]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h10
      exact Option.isSome_iff_exists.2 ⟨x, h9.symm.trans hx⟩
    obtain ⟨ka, ga, b1, b2, b3⟩ := each_lost (each_mapM.1 h3) (h4.symm.trans hp)
    refine .rows (Scan.loseRows_some hD k1 hsh ⟨ga, b1, ?_⟩ (kept := ka) (.refl _)) (vs := kv) (each_mapM.2 ?_) (.refl _)
    · intro r hr a c h5 h6 v h7
      obtain ⟨v', h8, -, h9⟩ := each_mem b3 r hr
      refine hg v' h8 a h5 v ?_
      exact (at_place h9 h6).trans h7
    · clear hp b1 b3
      induction ka generalizing kv with
      | nil => cases kv with | nil => trivial | cons => exact b2.elim
      | cons a ka ih =>
        cases kv with
        | nil => exact b2.elim
        | cons v kv =>
          refine ⟨?_, ih b2.2⟩
          have h5 : a.vals (s.output.map (·.2.id)) = some v := b2.1
          refine Eq.trans ?_ h5
          refine mapM_alike fun i hi => ?_
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hi
          exact ite_eq_left (out c hc)

/-- Every result of the query as it was read, with rows gone in its scans and in its result, the delivered query permits. -/
theorem Stmt.thinned_ev (hD : Aging.Free D) (hL : ∀ n, L n = es.find? (·.table = n)) (hw : es.find? (·.table = Core.workName) = none)
    (full : ∀ n f t, L n = some f → T n (.ok t) → f.Full t) (out : ∀ c ∈ s.output, c.2.id ∈ s.scan.head.ids) {e : Schema.Expiry} {r}
    (h : s.Thinned (meaning D w node) w.env.now L e T r) : Stmt.Ev (meaning D w node) T ((s.lossy es).loseRows e) r := by
  obtain ⟨res, h1, h2⟩ := h
  have h1 := Stmt.free_ev hD hL hw full h1
  have o1 : (s.lossy es).output = s.output := by rw [Stmt.lossy_eq]; rfl
  have o2 : (s.lossy es).scan.head = s.scan.head := by rw [Stmt.lossy_eq]; exact head_rename _
  rw [← o1, ← o2] at out
  have hfa : (s.lossy es).fades e = s.fades e := by unfold Stmt.fades; rw [o1]
  rw [← hfa] at h2
  generalize s.lossy es = s at h1 h2 out
  cases hf : s.fades e with
  | none =>
    rw [show s.loseRows e = s by unfold Stmt.loseRows; rw [show Fading.of "" _ e = none from hf]]
    rw [hf] at h2
    cases res <;> (dsimp only at h2; subst h2; exact h1)
  | some f =>
    rw [hf] at h2
    cases res with
    | error x =>
      dsimp only at h2; subst h2
      rw [show s.loseRows e = { s with scan := s.scan.loseRows f (s.output.map (·.2)) } by unfold Stmt.loseRows; rw [show Fading.of "" _ e = some f from hf]]
      cases h1 with | err k1 => exact .err (.input (.head _) k1)
    | ok all =>
      obtain ⟨kept, rfl, hk⟩ := h2
      exact Stmt.loseRows_some hD out hf h1 hk

/-- 題名: 読んだとおりの問い合わせを実行して、行が期限で消えたテーブルに残るものは、書き加えた問い合わせに許される

消えるのは、走査が読む行のそれぞれと、書き込んだ行である。

変数:
* `s` — 読んだ問い合わせ文。`out`: 出力の列は、どれも走査の結果の列である
* `e` — 結果のテーブルの期限
* `es` — 書き加えた、読むテーブルの消えうる行
* `r` — テーブルに残る行か、エラー -/
theorem Stmt.asked_ev (hD : Aging.Free D) (hL : ∀ n, L n = es.find? (·.table = n)) (hw : es.find? (·.table = Core.workName) = none)
    (full : ∀ n f t, L n = some f → T n (.ok t) → f.Full t) (out : ∀ c ∈ s.output, c.2.id ∈ s.scan.head.ids) {e : Schema.Expiry} {r}
    (h : s.Asked (meaning D w node) w.env.now L e T r) : ∃ res, Stmt.Ev (meaning D w node) T ((s.lossy es).loseRows e) res ∧ r = res >>= ((s.lossy es).loseRows e).written := by
  obtain ⟨res, h1, h2⟩ := h
  have h1 := Stmt.free_ev hD hL hw full h1
  have o1 : (s.lossy es).output = s.output := by rw [Stmt.lossy_eq]; rfl
  have o2 : (s.lossy es).scan.head = s.scan.head := by rw [Stmt.lossy_eq]; exact head_rename _
  have o3 : (s.lossy es).written = s.written := by rw [Stmt.lossy_eq]; rfl
  rw [← o1, ← o2] at out
  have hfa : (s.lossy es).fades e = s.fades e := by unfold Stmt.fades; rw [o1]
  rw [← o3, ← hfa] at h2
  generalize s.lossy es = s at h1 h2 out
  have hs : (s.loseRows e).written = s.written := by unfold Stmt.loseRows; split <;> rfl
  rw [hs]
  have keep : s.fades e = none → s.loseRows e = s := fun h => by unfold Stmt.loseRows; rw [show Fading.of "" _ e = none from h]
  cases hf : s.fades e with
  | none =>
    rw [keep hf]
    rw [hf] at h2
    refine ⟨res, h1, ?_⟩
    split at h2 <;> (rename_i h3; rw [h3]; exact h2)
  | some f =>
    rw [hf] at h2
    cases res with
    | error x =>
      refine ⟨.error x, ?_, h2⟩
      rw [show s.loseRows e = { s with scan := s.scan.loseRows f (s.output.map (·.2)) } by unfold Stmt.loseRows; rw [show Fading.of "" _ e = some f from hf]]
      cases h1 with | err k1 => exact .err (.input (.head _) k1)
    | ok rows =>
      split at h2
      · rename_i h5; exact ⟨_, Stmt.loseRows_some hD out hf h1 ⟨[], by rw [List.append_nil], nofun⟩, by rw [h5]; exact h2⟩
      · rename_i full h5
        obtain ⟨kept, rfl, gone, h6, h7⟩ := h2
        -- the rows as they were before they were written
        have h8 : Each (fun r r' => Core.Row.give r s.delivery = some r') rows full := by
          change s.written rows = .ok full at h5
          unfold Stmt.written at h5
          split at h5
          · rename_i h8; cases h5; exact each_mapM.1 h8
          · cases h5
        obtain ⟨kv, gv, b1, b2, b3⟩ := each_lost h8 h6
        refine ⟨.ok kv, Stmt.loseRows_some hD out hf h1 ⟨gv, b1, fun r hr a h9 v h10 => ?_⟩, ?_⟩
        · obtain ⟨r', c1, -, c2⟩ := each_mem b3 r hr
          have c3 : Aging.moment v = none ∨ r'[a.at]? = some v := by
            unfold Stmt.delivery at c2
            cases ha : s.asRead with
            | false => rw [ha] at c2; exact written_moment c2 h10
            | true =>
              rw [ha] at c2
              obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (show (Core.Row.write r s.types).map (fun _ => r) = some r' from c2)
              exact .inr h10
          rcases c3 with c3 | c3
          · unfold Aging.stays; rw [c3]
          · exact h7 r' c1 a h9 v c3
        · show _ = s.written kv
          unfold Stmt.written
          rw [each_mapM.2 b2]
end

end Flowtract.GoogleSql.Tree

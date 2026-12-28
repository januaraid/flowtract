import Flowtract.GoogleSql.Tree.Aging
import Flowtract.GoogleSql.Tree.Script.Nodes

/-!
# Flowtract.GoogleSql.Tree.Script.Fading — tables that lose the rows of old partitions

What a scan can find of a table whose partitions expire: every row whose partition cannot have expired for a statement that starts now (`Aging.stays`),
and any part of the others; any part of all rows where partition and expiration are not known (`Fading`).

* `Fading.scan` is the scan of the resolved tree that says so; `Fading.scan_ok` that it says exactly this.
* `losses` puts it in the place of every scan of such a table. `Stmt.losses_ev` and `Dml.losses_ev`: every outcome of a statement each of whose scans finds
  another part of the rows is an outcome of the statement with these scans.

`Script.Lossy` derives the `Fading` of a table from its declaration and writes all this into the statements of a node.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each World)
open Build

/-- 意味: 走査の行のうち、どの行が欠けていてもよいもの。1 行も欠けないことも、すべて欠けることもある。方法と大きさは、意味に関わらない。 -/
def anyRows (h : Head) (s : Scan) : Scan := .sample h s "BERNOULLI" (.lit intT (.int 50) false 0) "PERCENT"

/-- **A table that loses rows by age.**

意味: 行が期限で消えるテーブル。

* `table` — テーブルの名前
* `places` — 値を持つ列の位置（先頭が 0）
* `aging` — 分割と期限。分からなければ「なし」で、そのときは、どの行も消えうる -/
structure Fading where
  table : String
  places : List Nat
  aging : Option Aging
  deriving DecidableEq

namespace Fading

/-- 意味: 消えうる行を決めるのに使える、分割と期限。使えなければ「なし」で、どの行も消えうる。 -/
def rule (f : Fading) : Option Aging := f.aging.filter fun a => a.fits && f.places.contains a.at

/-- 意味: 時点 `now` に始まった文から見て、行 `r` が期限で消えていてよいこと。`r` は、列の位置から値を引くもの。 -/
def May (f : Fading) (now : Int) (r : Nat → Option Value) : Prop := ∀ a, f.rule = some a → ∀ v, r a.at = some v → a.stays now v = false

/-- 意味: テーブルの行が、どれも、値を持つ列のすべてに値を持ち、分割の列の値が、日付か時刻であること。 -/
def Full (f : Fading) (t : List (Nat → Option Value)) : Prop :=
  ∀ r ∈ t, (∀ i, (r i).isSome = f.places.contains i) ∧ ∀ a, f.rule = some a → ∀ v, r a.at = some v → Aging.Timed v

/-- 意味: `h` の列のどれとも番号の違う、分割の列。 -/
def key (a : Aging) (h : Head) : Col := ⟨maxId h.all + 1, "", a.name, a.type⟩

/-- **What a scan of the table can deliver.** A scan of a column the table does not have, which no conversion accepts, says nothing about its rows.

意味: テーブルを読む走査の代わりに置く、消えうる行が欠けていてもよい走査。分割と期限が分かれば、分割の列も読み、期限に達していない分割の行をすべて残す。
テーブルに無い列を読む走査（変換はどれも断る）については、行を何も言わない。 -/
def scan (f : Fading) (h : Head) (n a : String) (is : List Nat) : Scan :=
  if (h.at is).all f.places.contains then
    match f.rule with
    | some g => .filter h (.table ⟨key g h :: h.all, false, []⟩ n a (g.at :: is)) (g.cond (key g h) true)
    | none => anyRows h (.table h n a is)
  else anyRows h (.table ⟨[], false, []⟩ n a [])

end Fading

/-- 意味: 行の並び `t` から、`may` を満たす行のいくつかが消えて、`t'` が残ったこと。順は問わない。 -/
def Lost {α : Type} (may : α → Prop) (t t' : List α) : Prop := ∃ gone, t.Perm (t' ++ gone) ∧ ∀ r ∈ gone, may r

namespace Lost
variable {α β : Type} {may may' : α → Prop} {t t' : List α}

/-- 題名: 消えてよい行が増えても、消え方は許されたままである

変数:
* `may` — 消えてよい行の条件
* `may'` — それより緩い条件
* `t` — もとの行
* `t'` — 残った行 -/
theorem mono (h : Lost may t t') (hm : ∀ r ∈ t, may r → may' r) : Lost may' t t' := by
  obtain ⟨gone, h1, h2⟩ := h
  exact ⟨gone, h1, fun r hr => hm r (h1.mem_iff.2 (List.mem_append_right _ hr)) (h2 r hr)⟩

/-- 題名: 消えてはならない行は、残っている

変数:
* `may` — 消えてよい行の条件
* `t` — もとの行
* `t'` — 残った行
* `r` — 行 -/
theorem stays (h : Lost may t t') {r : α} (hr : r ∈ t) (hm : ¬ may r) : r ∈ t' := by
  obtain ⟨gone, h1, h2⟩ := h
  exact (List.mem_append.1 (h1.mem_iff.1 hr)).resolve_right fun h => hm (h2 r h)

theorem mem (h : Lost may t t') {r : α} (hr : r ∈ t') : r ∈ t := by
  obtain ⟨gone, h1, -⟩ := h; exact h1.mem_iff.2 (List.mem_append_left _ hr)

theorem of_sublist (h : t'.Sublist t) (hm : ∀ r, may r) : Lost may t t' := by
  induction h with
  | slnil => exact ⟨[], .refl _, nofun⟩
  | cons a _ ih => obtain ⟨g, h1, -⟩ := ih; exact ⟨a :: g, (h1.cons a).trans List.perm_middle.symm, fun r _ => hm r⟩
  | cons_cons a _ ih => obtain ⟨g, h1, -⟩ := ih; exact ⟨g, h1.cons a, fun r _ => hm r⟩

theorem perm (h : Lost may t t') {u u' : List α} (h1 : u.Perm t) (h2 : u'.Perm t') : Lost may u u' := by
  obtain ⟨g, h3, h4⟩ := h; exact ⟨g, h1.trans (h3.trans (h2.symm.append_right g)), h4⟩
end Lost

theorem perm_image {α β : Type} {f : α → β} {l m : List β} (h : l.Perm m) : ∀ t : List α, m = t.map f → ∃ t' : List α, t'.Perm t ∧ l = t'.map f := by
  induction h with
  | nil => intro t ht; cases t with | nil => exact ⟨[], .refl _, rfl⟩ | cons => cases ht
  | cons x _ ih =>
    intro t ht
    cases t with
    | nil => cases ht
    | cons a t =>
      simp only [List.map_cons, List.cons.injEq] at ht
      obtain ⟨t', h1, h2⟩ := ih t ht.2
      exact ⟨a :: t', h1.cons a, by rw [List.map_cons, ← ht.1, ← h2]⟩
  | swap x y l =>
    intro t ht
    match t with
    | [] => cases ht
    | [_] => cases ht
    | a :: b :: t =>
      simp only [List.map_cons, List.cons.injEq] at ht
      exact ⟨b :: a :: t, .swap a b t, by rw [List.map_cons, List.map_cons, ← ht.1, ← ht.2.1, ← ht.2.2]⟩
  | trans _ _ ih1 ih2 =>
    intro t ht
    obtain ⟨t2, h1, h2⟩ := ih2 t ht
    obtain ⟨t1, h3, h4⟩ := ih1 t2 h2
    exact ⟨t1, h3.trans h1, h4⟩

/-! ## What the scan can deliver -/

/-- 意味: テーブルの行 `r` から、走査が渡す行。`is` は、テーブルでの列の位置。 -/
def Head.pick (h : Head) (is : List Nat) (r : Nat → Option Value) : Asn := .of h.ids (((h.at is).mapM r).getD [])

section
variable {M : Meaning} {x : Ctx} {o : Asn} {h : Head} {n a : String} {is : List Nat} {t : List (Nat → Option Value)}

private theorem mapM_total {α β : Type} {g : α → Option β} : ∀ {l : List α}, (∀ i ∈ l, (g i).isSome = true) → ∃ vs, l.mapM g = some vs
  | [], _ => ⟨[], rfl⟩
  | i :: l, hl => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hl i (.head _))
    obtain ⟨vs, hs⟩ := mapM_total (l := l) fun j hj => hl j (.tail _ hj)
    exact ⟨v :: vs, by rw [List.mapM_cons, hv, hs]; rfl⟩

theorem mapM_isSome {α β : Type} {g : α → Option β} : ∀ {l : List α} {vs}, l.mapM g = some vs → ∀ i ∈ l, (g i).isSome = true
  | j :: l, vs, h, i, hi => by
    rw [List.mapM_cons] at h
    cases h1 : g j with
    | none => rw [h1] at h; cases h
    | some v =>
      cases h2 : l.mapM g with
      | none => rw [h1, h2] at h; cases h
      | some ws =>
        rcases List.mem_cons.1 hi with rfl | hi
        · rw [h1]; rfl
        · exact mapM_isSome h2 i hi

theorem rows_eq {is : List Nat} : ∀ {t : List (Nat → Option Value)}, (∀ r ∈ t, ∃ vs, is.mapM r = some vs) →
    t.mapM (fun r => is.mapM r) = some (t.map fun r => (is.mapM r).getD [])
  | [], _ => rfl
  | r :: t, h => by
    obtain ⟨vs, hv⟩ := h r (.head _)
    rw [List.mapM_cons, rows_eq fun r hr => h r (.tail _ hr), hv, List.map_cons, hv]; rfl

theorem table_ok (hr : ∀ r ∈ t, ∃ vs, (h.at is).mapM r = some vs) (hT : x.tables n (.ok t)) {l : List Asn} (hl : l.Perm (t.map (h.pick is))) :
    Scan.Ev M x o (.table h n a is) (.ok l) := .table hT (rows_eq hr) (by rw [List.map_map]; exact hl)

theorem table_inv {l : List Asn} (hE : Scan.Ev M x o (.table h n a is) (.ok l)) :
    ∃ t, x.tables n (.ok t) ∧ (∀ r ∈ t, ∃ vs, (h.at is).mapM r = some vs) ∧ l.Perm (t.map (h.pick is)) := by
  cases hE with
  | table h1 h2 h3 =>
    rename_i t rows
    have hr : ∀ r ∈ t, ∃ vs, (h.at is).mapM r = some vs := by
      clear h1 h3
      induction t generalizing rows with
      | nil => nofun
      | cons r t ih =>
        rw [List.mapM_cons] at h2
        cases h3 : (h.at is).mapM r with
        | none => rw [h3] at h2; cases h2
        | some vs =>
          cases h4 : t.mapM (fun r => (h.at is).mapM r) with
          | none => rw [h3, h4] at h2; cases h2
          | some l => intro q hq; rcases List.mem_cons.1 hq with rfl | hq; exact ⟨_, h3⟩; exact ih h4 q hq
    rw [rows_eq hr] at h2; cases h2
    exact ⟨t, h1, hr, by rw [List.map_map] at h3; exact h3⟩
end

theorem le_maxId {cs : List Col} {c : Col} (h : c ∈ cs) : c.id ≤ maxId cs := by
  have key : ∀ (l : List Nat) (b i : Nat), i = b ∨ i ∈ l → i ≤ l.foldl max b := by
    intro l
    induction l with
    | nil => intro b i h; rcases h with rfl | h; exact Nat.le_refl _; cases h
    | cons a l ih =>
      intro b i h
      rcases h with rfl | h
      · exact Nat.le_trans (Nat.le_max_left _ a) (ih _ _ (.inl rfl))
      · rcases List.mem_cons.1 h with rfl | h
        · exact Nat.le_trans (Nat.le_max_right b _) (ih _ _ (.inl rfl))
        · exact ih _ _ (.inr h)
  exact key _ _ _ (.inr (List.mem_map_of_mem h))

namespace Fading

theorem rule_some {f : Fading} {g : Aging} (h : f.rule = some g) : g.fits = true ∧ g.at ∈ f.places := by
  have := (Option.filter_eq_some_iff.1 h).2
  simpa using this

theorem key_kept {f : Fading} {g : Aging} (h : f.rule = some g) (hd : Head) : (key g hd).type.sql?.isSome = true := by
  have h1 := (rule_some h).1
  simp only [Aging.fits, Bool.and_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1.1.2 with e | e | e <;> simp only [key, e] <;> rfl

theorem key_ids {f : Fading} {g : Aging} (h : f.rule = some g) (hd : Head) : Head.ids ⟨key g hd :: hd.all, false, []⟩ = (maxId hd.all + 1) :: hd.ids := by
  simp only [Head.ids, Head.cols, kept, List.filter_cons, key_kept h, ↓reduceIte, List.map_cons]; rfl

theorem key_at {f : Fading} {g : Aging} (h : f.rule = some g) (hd : Head) (is : List Nat) :
    Head.at ⟨key g hd :: hd.all, false, []⟩ (g.at :: is) = g.at :: hd.at is := by
  simp only [Head.at, List.zip_cons_cons, List.filter_cons, key_kept h, ↓reduceIte, List.map_cons]

theorem key_new {hd : Head} : maxId hd.all + 1 ∉ hd.ids := by
  intro h
  obtain ⟨c, h1, h2⟩ := List.mem_map.1 h
  have h3 := le_maxId (List.mem_filter.1 h1).1
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_eq h2.symm) h3)

theorem only_of {ids : List ColId} : ∀ vs, Asn.only ids (Asn.of ids vs) = Asn.of ids vs := by
  have key : ∀ (ids : List ColId) vs i, i ∉ ids → Asn.of ids vs i = none := by
    intro ids
    induction ids with
    | nil => intros; rfl
    | cons c ids ih =>
      intro vs i h
      cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [List.mem_cons, not_or] at h
        simp only [Asn.of, ite_eq_right h.1]; exact ih _ _ h.2
  intro vs
  funext i
  simp only [Asn.only]
  split
  · rfl
  · rename_i h; exact (key _ _ _ h).symm

theorem only_pick {f : Fading} {g : Aging} (h : f.rule = some g) {hd : Head} {is : List Nat} {r : Nat → Option Value} {v : Value} {vs : List Value}
    (h1 : r g.at = some v) (h2 : (hd.at is).mapM r = some vs) :
    Head.pick ⟨key g hd :: hd.all, false, []⟩ (g.at :: is) r (key g hd).id = some v ∧
      Asn.only hd.ids (Head.pick ⟨key g hd :: hd.all, false, []⟩ (g.at :: is) r) = hd.pick is r := by
  have e : Head.pick ⟨key g hd :: hd.all, false, []⟩ (g.at :: is) r = Asn.of ((maxId hd.all + 1) :: hd.ids) (v :: vs) := by
    rw [Head.pick, key_ids h, key_at h, List.mapM_cons, h1, h2]; rfl
  refine ⟨by rw [e]; exact ite_eq_left rfl, ?_⟩
  rw [e, Head.pick, h2]
  refine Eq.trans ?_ (only_of _)
  funext i
  simp only [Asn.only, Option.getD_some]
  split
  · rename_i hi
    show (if i = _ then _ else _) = _
    rw [ite_eq_right (fun h => key_new (h ▸ hi))]
  · rfl

theorem delivered_perm {h : Head} {k l : List Asn} (hd : Delivered h k l) : l.Perm (k.map (Asn.only h.ids)) := by
  unfold Delivered at hd
  split at hd
  · exact .of_eq hd
  · exact hd

theorem delivered_eq {h : Head} {k l : List Asn} (hd : l = k.map (Asn.only h.ids)) : Delivered h k l := by
  unfold Delivered
  split
  · exact hd
  · exact .of_eq hd

theorem pick_only {h : Head} {is : List Nat} (t : List (Nat → Option Value)) : (t.map (h.pick is)).map (Asn.only h.ids) = t.map (h.pick is) := by
  rw [List.map_map]; exact List.map_congr_left fun _ _ => only_of _

variable {D : Decls} {w : World} {node : String} {x : Ctx} {o : Asn}

theorem scan_error (f : Fading) {M : Meaning} {h : Head} {n a : String} {is : List Nat} {e : Err} (h1 : x.tables n (.error e)) :
    Scan.Ev M x o (f.scan h n a is) (.error e) := by
  unfold scan
  split
  · split
    · exact .input (.head _) (.tableErr h1)
    · exact .sampleErr (.tableErr h1)
  · exact .sampleErr (.tableErr h1)

section
variable {f : Fading} {h : Head} {is : List Nat} {t : List (Nat → Option Value)}

theorem total (hs : (h.at is).all f.places.contains = true) (ht : f.Full t) : ∀ r ∈ t, ∃ vs, (h.at is).mapM r = some vs := fun r hr =>
  mapM_total fun i hi => by rw [(ht r hr).1 i]; exact List.all_eq_true.1 hs i hi

variable {g : Aging} (hg : f.rule = some g) (hs : (h.at is).all f.places.contains = true) (ht : f.Full t)
include hg hs ht

theorem good : ∀ r ∈ t, ∃ v, r g.at = some v ∧ Aging.Timed v ∧ Head.pick ⟨key g h :: h.all, false, []⟩ (g.at :: is) r (key g h).id = some v ∧
    Asn.only h.ids (Head.pick ⟨key g h :: h.all, false, []⟩ (g.at :: is) r) = h.pick is r := by
  intro r hr
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (((ht r hr).1 g.at).trans (List.contains_iff_mem.2 (rule_some hg).2))
  obtain ⟨vs, hvs⟩ := total hs ht r hr
  exact ⟨v, hv, (ht r hr).2 g hg v hv, only_pick hg hv hvs⟩

theorem total_key : ∀ r ∈ t, ∃ vs, (Head.at ⟨key g h :: h.all, false, []⟩ (g.at :: is)).mapM r = some vs := by
  intro r hr
  obtain ⟨v, hv, -⟩ := good hg hs ht r hr
  obtain ⟨vs, hvs⟩ := total hs ht r hr
  exact ⟨v :: vs, by rw [key_at hg, List.mapM_cons, hv, hvs]; rfl⟩

theorem ev (hD : Aging.Free D) : ∀ r ∈ t, ∀ {res}, Expr.Ev (meaning D w node) x o (Head.pick ⟨key g h :: h.all, false, []⟩ (g.at :: is) r) (g.cond (key g h) true) res ↔
    ∃ d, res = .ok (some (.bool d)) ∧ (d = false → f.May w.env.now r) := by
  intro r hr res
  obtain ⟨v, hv, h1, h2, -⟩ := good hg hs ht r hr
  rw [Aging.cond_ev hD (rule_some hg).1 h2 h1]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  constructor
  · intro h3 hd a ha u hu
    rw [hg] at ha; cases ha
    rw [hv] at hu; cases hu
    cases h4 : g.stays w.env.now v with
    | false => rfl
    | true => rw [h3 h4] at hd; cases hd
  · intro h3 h4
    cases d with
    | true => rfl
    | false => rw [h3 rfl g hg v hv] at h4; cases h4
end

/-- 意味: 残った行を読む走査の結果は、もとのテーブルを読む `Fading.scan` に許される。テーブルに無い列を読む走査についても成り立つ。 -/
theorem scan_lost (hD : Aging.Free D) (f : Fading) {h : Head} {n a : String} {is : List Nat} {t t' : List (Nat → Option Value)} (h1 : x.tables n (.ok t))
    (hf : f.Full t) (h3 : Lost (f.May w.env.now) t t') (h4 : ∀ r ∈ t', ∃ vs, (h.at is).mapM r = some vs) {l : List Asn} (h5 : l.Perm (t'.map (h.pick is))) :
    Scan.Ev (meaning D w node) x o (f.scan h n a is) (.ok l) := by
  obtain ⟨gone, h2, h6⟩ := h3
  obtain ⟨t1, b1, rfl⟩ := perm_image h5 t' rfl
  unfold scan
  split
  · rename_i hs
    split
    · rename_i g hg
      have hp : (t1 ++ gone).Perm t := (b1.append_right gone).trans h2.symm
      have hF : f.Full (t1 ++ gone) := fun r hr => hf r (hp.mem_iff.1 hr)
      refine .filter (l := (t1 ++ gone).map (Head.pick ⟨key g h :: h.all, false, []⟩ (g.at :: is)))
        (k := t1.map (Head.pick ⟨key g h :: h.all, false, []⟩ (g.at :: is))) (table_ok (total_key hg hs hf) h1 (hp.map _)) ?_ ?_
      · clear b1 h2 h4 h5 hp
        have none : Keep.Ev (meaning D w node) x o (some (g.cond (key g h) true)) (gone.map (Head.pick ⟨key g h :: h.all, false, []⟩ (g.at :: is))) (.ok []) := by
          have hF' : f.Full gone := fun r hr => hF r (List.mem_append_right _ hr)
          clear hF
          induction gone with
          | nil => exact .nil
          | cons r gone ih =>
            exact .no ((ev hg hs hF' hD r (.head _)).2 ⟨false, rfl, fun _ => h6 r (.head _)⟩) (by simp) (ih (fun r hr => h6 r (.tail _ hr)) fun r hr => hF' r (.tail _ hr))
        induction t1 with
        | nil => exact none
        | cons r t1 ih =>
          exact .yes ((ev hg hs hF hD r (.head _)).2 ⟨true, rfl, nofun⟩) (ih fun r hr => hF r (.tail _ hr))
      · refine delivered_eq ?_
        rw [List.map_map]
        exact List.map_congr_left fun r hr => ((good hg hs hF r (List.mem_append_left _ hr)).choose_spec.2.2.2).symm
    · refine .sample (l := (t1 ++ gone).map (h.pick is)) (table_ok (total hs hf) h1 (((b1.append_right gone).trans h2.symm).map _)) ?_ (delivered_eq (pick_only _).symm)
      rw [List.map_append]; exact List.sublist_append_left ..
  · rename_i hs
    have hn : t' = [] := by
      cases t' with
      | nil => rfl
      | cons r t' =>
        refine absurd (List.all_eq_true.2 fun i hi => ?_) hs
        obtain ⟨vs, hv⟩ := h4 r (.head _)
        rw [← (hf r (h2.mem_iff.2 (.head _))).1 i]
        exact mapM_isSome hv i hi
    subst hn
    cases List.perm_nil.1 b1
    exact .sample (table_ok (h := ⟨[], false, []⟩) (is := []) (fun _ _ => ⟨[], rfl⟩) h1 (.refl _)) (List.nil_sublist _) (delivered_eq rfl)

/-- 題名: 期限で行が消えるテーブルを読む走査に許される行は、テーブルの行から、消えていてよい行のいくつかを除いたものを、そのまま読んだ行である

`t` はテーブルの行、`t'` はそのうち残った行。プロジェクトが、比較や時刻の計算の名前で外部の処理を宣言していないことを仮定する。宣言していれば、変換が断る。

変数:
* `D` — 解析木の宣言
* `w` — 実行の間に決まる値
* `node` — ノードの名前。例: `p.mart.sales`
* `x` — 読めるテーブル
* `o` — 外側の問い合わせの行
* `f` — 行が期限で消えるテーブル。例: `p.stg.events`
* `h` — 走査が渡す列
* `n` — テーブルの名前
* `a` — 走査に書かれた別名
* `is` — テーブルでの列の位置
* `l` — 走査が渡す行 -/
theorem scan_ok (hD : Aging.Free D) {f : Fading} {h : Head} {n a : String} {is : List Nat} (hs : (h.at is).all f.places.contains = true)
    (hf : ∀ t, x.tables n (.ok t) → f.Full t) {l : List Asn} :
    Scan.Ev (meaning D w node) x o (f.scan h n a is) (.ok l) ↔
      ∃ t t', x.tables n (.ok t) ∧ Lost (f.May w.env.now) t t' ∧ l.Perm (t'.map (h.pick is)) := by
  constructor
  · unfold scan
    rw [ite_eq_left hs]
    cases hg : f.rule with
    | none =>
      have may : ∀ r, f.May w.env.now r := fun r a ha => by rw [hg] at ha; cases ha
      intro hE
      cases hE with
      | sample h1 h2 h3 =>
        obtain ⟨t, a1, -, a3⟩ := table_inv h1
        obtain ⟨t0, b1, rfl⟩ := perm_image a3 t rfl
        obtain ⟨t1, c1, rfl⟩ := List.sublist_map_iff.1 h2
        exact ⟨t, t1, a1, (Lost.of_sublist c1 may).perm b1.symm (.refl _), (delivered_perm h3).trans (.of_eq (pick_only _))⟩
    | some g =>
      intro hE
      cases hE with
      | filter h1 h2 h3 =>
        obtain ⟨t, a1, -, a3⟩ := table_inv h1
        obtain ⟨t0, b1, rfl⟩ := perm_image a3 t rfl
        have ht := hf t a1
        have ht0 : f.Full t0 := fun r hr => ht r (b1.mem_iff.1 hr)
        have go : ∀ (t0 : List (Nat → Option Value)) k, f.Full t0 →
            Keep.Ev (meaning D w node) x o (some (g.cond (key g h) true)) (t0.map (Head.pick ⟨key g h :: h.all, false, []⟩ (g.at :: is))) (.ok k) →
            ∃ t1 : List (Nat → Option Value), Lost (f.May w.env.now) t0 t1 ∧ k = t1.map (Head.pick ⟨key g h :: h.all, false, []⟩ (g.at :: is)) := by
          intro t0
          induction t0 with
          | nil => intro k _ hk; cases hk; exact ⟨[], ⟨[], .refl _, nofun⟩, rfl⟩
          | cons r t0 ih =>
            intro k hF hk
            have hF' : f.Full t0 := fun r hr => hF r (.tail _ hr)
            cases hk with
            | yes _ h2 =>
              obtain ⟨t1, ⟨gone, c1, c2⟩, rfl⟩ := ih _ hF' h2
              exact ⟨r :: t1, ⟨gone, c1.cons r, c2⟩, rfl⟩
            | no h1 h2 h3 =>
              obtain ⟨t1, ⟨gone, c1, c2⟩, rfl⟩ := ih _ hF' h3
              obtain ⟨d, e1, e2⟩ := (ev hg hs hF hD r (.head _)).1 h1
              cases e1
              have : d = false := by cases d with | false => rfl | true => exact absurd rfl h2
              refine ⟨t1, ⟨r :: gone, (c1.cons r).trans List.perm_middle.symm, fun q hq => ?_⟩, rfl⟩
              rcases List.mem_cons.1 hq with rfl | hq
              · exact e2 this
              · exact c2 q hq
        obtain ⟨t1, c1, rfl⟩ := go t0 _ ht0 h2
        refine ⟨t, t1, a1, c1.perm b1.symm (.refl _), ?_⟩
        refine (delivered_perm h3).trans (.of_eq ?_)
        rw [List.map_map]
        exact List.map_congr_left fun r hr => (good hg hs ht0 r (c1.mem hr)).choose_spec.2.2.2
  · rintro ⟨t, t', h1, h2, h3⟩
    exact scan_lost hD f h1 (hf t h1) h2 (total hs fun r hr => hf t h1 r (h2.mem hr)) h3

end Fading

/-! ## Queries and statements -/

/-- 意味: `es` のテーブルを読む走査のそれぞれの代わりに、消えうる行が欠けていてもよい走査を置くもの。 -/
def losses (es : List Fading) : Swap where
  scan h n a is := match es.find? (·.table = n) with
    | some f => f.scan h n a is
    | none => .table h n a is
  head h n a is := by
    split
    · unfold Fading.scan; repeat' split
      all_goals rfl
    · rfl

/-! ## A whole statement -/

section
variable {D : Decls} {w : World} {node : String} {p : String → Bool} {T T' : Tables} {es : List Fading} {base : String → String}

/-- **What the places of a statement find.** Every place has a name of its own in `T'`; `base` gives the name in `T`.

意味: 名前 `n` の場所が見つけるもの `T' n` が、テーブル `base n` の内容か、それが行を失うテーブルなら、その行から、消えうる行のいくつかを除いたもの、または
同じエラーであること。再帰の作業テーブルは行を失わず、その名前は、`base` で変わらず、ほかの名前からもできない。

* `tables` — 場所のそれぞれが見つけるもの
* `work` — 作業テーブルの内容
* `apart` — 作業テーブルの名前になるのは、その名前だけであること
* `whole` — 行を失うテーブルに、作業テーブルが無いこと -/
structure Found (p : String → Bool) (base : String → String) (es : List Fading) (now : Int) (T T' : Tables) : Prop where
  tables : ∀ n, p n = true → ∀ r, T' n r → match es.find? (·.table = base n), r with
    | some f, .ok t' => ∃ t, T (base n) (.ok t) ∧ f.Full t ∧ Lost (f.May now) t t'
    | _, r => T (base n) r
  work : ∀ r, T' Core.workName r → T Core.workName r
  apart : ∀ n, p n = true → (base n = Core.workName ↔ n = Core.workName)
  whole : es.find? (·.table = Core.workName) = none

theorem Found.working {now : Int} (h : Found p base es now T T') (b : Option (List (List Value))) :
    Found p base es now (T.working b) (T'.working b) := by
  cases b with
  | none => exact h
  | some rows =>
    refine ⟨fun n hn r hr => ?_, fun r hr => by simpa only [Tables.working, ite_true] using hr, h.apart, h.whole⟩
    by_cases e : n = Core.workName
    · have e' := (h.apart n hn).2 e
      simp only [e', h.whole]
      simpa only [Tables.working, e, ite_true] using hr
    · have e' : base n ≠ Core.workName := fun c => e ((h.apart n hn).1 c)
      simp only [Tables.working, ite_eq_right e] at hr
      simp only [Tables.working, ite_eq_right e']
      exact h.tables n hn r hr

/-- 意味: `losses es` を、名前 `n` の場所が `base n` のテーブルを読むものとして使うもの。 -/
def lossesOf (es : List Fading) (base : String → String) : Swap :=
  { scan := fun h n a is => (losses es).scan h (base n) a is, head := fun h n a is => (losses es).head h (base n) a is }

theorem losses_twice (h : Head) (n a : String) (is : List Nat) : ((Swap.names base).scan h n a is).rename (losses es) = (lossesOf es base).scan h n a is := by
  simp only [Swap.names_scan, Scan.rename, lossesOf]

theorem found_renamed (hD : Aging.Free D) (h : Found p base es w.env.now T T') :
    Ctx.Renamed (meaning D w node) p (lossesOf es base) (.mk T' []) (.mk T []) := by
  refine .mk (fun _ => .mk T []) h.work (fun b hd n a is hn v v' o r hE => ?_) (fun _ _ _ _ _ _ h => h) (fun _ _ _ => .none) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  have hf := (h.working b).tables n hn
  show Scan.Ev _ _ _ (match es.find? (·.table = base n) with | some f => f.scan hd (base n) a is | none => .table hd (base n) a is) r
  cases r with
  | error e =>
    have h1 : T'.working b n (.error e) := by cases hE with | tableErr h1 => exact h1 | input h1 _ => cases h1
    have h2 := hf _ h1
    cases h3 : es.find? (·.table = base n) with
    | none => rw [h3] at h2; exact .tableErr h2
    | some f => rw [h3] at h2; exact f.scan_error h2
  | ok l =>
    obtain ⟨t', h1, h4, h5⟩ := table_inv hE
    have h2 := hf _ h1
    cases h3 : es.find? (·.table = base n) with
    | none => rw [h3] at h2; exact table_ok (x := .mk (T.working b) v') h4 h2 h5
    | some f =>
      rw [h3] at h2
      obtain ⟨t, a1, a2, a3⟩ := h2
      exact f.scan_lost (x := .mk (T.working b) v') hD a1 a2 a3 h4 h5

/-- **A statement whose scans find tables that lost rows is one the model allows.**

題名: 走査のそれぞれが、期限で消えうる行のいくつかを失ったテーブルを読んだ問い合わせ文の結果は、`losses` で走査を置き換えた文に許される

走査のそれぞれには、`T'` での自分の名前がある。`base` で元の名前に戻した文が、書かれた文である。だから、同じテーブルを 2 か所で読めば、失った行はそれぞれで違ってよい。

変数:
* `D` — 解析木の宣言
* `w` — 実行の間に決まる値
* `node` — ノードの名前。例: `p.mart.sales`
* `p` — 場所の名前
* `base` — 場所の名前から、テーブルの名前へ
* `es` — 行が期限で消えるテーブル
* `T` — テーブルの内容
* `T'` — 場所のそれぞれが見つける内容
* `s` — 場所のそれぞれに名前を付けた文
* `res` — 結果 -/
theorem Stmt.losses_ev (hD : Aging.Free D) (hT : Found p base es w.env.now T T') {s : Stmt} (hs : s.scan.only p = true) {res}
    (h : Stmt.Ev (meaning D w node) T' s res) : Stmt.Ev (meaning D w node) T ((s.rename base).rename (losses es)) res := by
  have e : ((s.rename base).rename (losses es)).scan = s.scan.rename (lossesOf es base) := Scan.rename_twice (fun h n a is _ => losses_twice h n a is) (Swap.names_over base) (Swap.names_lone base) rfl rfl s.scan hs
  cases h with
  | rows h1 h2 h3 => exact .rows (e ▸ h1.rename (found_renamed hD hT) hs) h2 h3
  | err h1 => exact .err (e ▸ h1.rename (found_renamed hD hT) hs)

theorem Dml.rename_twice {d : Dml} (hs : d.only p = true) : (d.rename base).rename (losses es) = d.rename (lossesOf es base) := by
  have he : ∀ {e : Expr}, e.only p = true → (e.rename base).rename (losses es) = e.rename (lossesOf es base) := fun {e} h =>
    Expr.rename_twice (fun h n a is _ => losses_twice h n a is) (Swap.names_over base) (Swap.names_lone base) rfl rfl e h
  have hl : ∀ {l : List Expr}, Expr.onlys p l = true → Expr.renames (losses es) (Expr.renames base l) = Expr.renames (lossesOf es base) l := fun {l} h =>
    Expr.renames_twice (fun h n a is _ => losses_twice h n a is) (Swap.names_over base) (Swap.names_lone base) rfl rfl l h
  have ht : ∀ {s : Scan}, s.only p = true → (s.rename base).rename (losses es) = s.rename (lossesOf es base) := fun {s} h =>
    Scan.rename_twice (fun h n a is _ => losses_twice h n a is) (Swap.names_over base) (Swap.names_lone base) rfl rfl s h
  cases d with
  | insert src =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hs
    simp only [Dml.rename, List.map_map, Dml.insert.injEq]
    exact List.map_congr_left fun s h => by simp [ht (hs s h).1, hl (hs s h).2]
  | update c sets =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hs
    simp only [Dml.rename, List.map_map, Dml.update.injEq, he hs.1, true_and]
    refine List.map_congr_left fun s h => ?_
    cases s with
    | none => rfl
    | some e => simp [he (by simpa using hs.2 _ h : e.only p = true)]
  | delete c => simp only [Dml.rename, he hs]
  | truncate => rfl
  | merge s on cs =>
    simp only [Dml.only, List.all_eq_true, Bool.and_eq_true] at hs
    simp only [Dml.rename, List.map_map, Dml.merge.injEq, ht hs.1.1, he hs.1.2, true_and]
    refine List.map_congr_left fun c h => ?_
    obtain ⟨side, cond, act⟩ := c
    have h1 := hs.2 _ h
    cases act with
    | none => simp [Clause.rename, he h1.1]
    | some l => simp [Clause.rename, he h1.1, hl (l := l) (by simpa [Clause.values] using h1.2)]

/-- 題名: 走査のそれぞれが、期限で消えうる行のいくつかを失ったテーブルを読んだ、行を変える文の結果は、`losses` で走査を置き換えた文に許される

文が行を変える対象 `t` は、走査ではない。対象の行は、もとの名前 `m` のテーブルにそのまま在るとする。

変数:
* `D` — 解析木の宣言
* `w` — 実行の間に決まる値
* `node` — ノードの名前。例: `p.mart.sales`
* `p` — 場所の名前
* `base` — 場所の名前から、テーブルの名前へ
* `es` — 行が期限で消えるテーブル
* `T` — テーブルの内容
* `T'` — 場所のそれぞれが見つける内容
* `t` — 対象
* `m` — 対象のもとの名前
* `d` — 場所のそれぞれに名前を付けた文
* `res` — 結果 -/
theorem Dml.losses_ev (hD : Aging.Free D) (hT : Found p base es w.env.now T T') {t : Target} {m : String} (ht : ∀ r, T' t.name r → T m r) {d : Dml}
    (hs : d.only p = true) {res} (h : Dml.Ev (meaning D w node) (.mk T' []) t d res) :
    Dml.Ev (meaning D w node) (.mk T []) { t with name := m } ((d.rename base).rename (losses es)) res := by
  rw [Dml.rename_twice hs]
  refine h.swap (found_renamed hD hT) (fun h1 => ?_) hs
  cases h1 with
  | table h1 h2 h3 => exact .table (ht _ h1) h2 h3
  | tableErr h1 => exact .tableErr (ht _ h1)
  | input h1 _ => cases h1
end

end Flowtract.GoogleSql.Tree

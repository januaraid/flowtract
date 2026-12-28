import Flowtract.Translate.CopiesRun
import Flowtract.GoogleSql.Tree.Script.Free

/-!
# Flowtract.Translate.CopiesAged — copy jobs while rows expire

dbt replaces the partitions one by one, and between two of its copy jobs rows of the intermediate table and of the table itself can expire. `CopiedAging` says what the jobs leave then, whatever goes at
whatever moment. Flowtract writes one MERGE in place of the jobs. `CopiedAging.at_once`: what the jobs leave is also left if the rows go at two moments only, those of the intermediate table before the
MERGE and those of the table after it. `copies_aged`: such a run of the statements ends with it.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value)
open Adapter (copyAll copyOne)

/-! ## Losses -/

namespace Lost
variable {α : Type} {may : α → Prop} {t t' u u' v : List α}

theorem again (h : Lost may t u) (h' : Lost may u v) : Lost may t v := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h3, h4⟩ := h'
  refine ⟨g' ++ g, h1.trans ((h3.append_right g).trans (.of_eq (List.append_assoc ..))), fun r hr => ?_⟩
  rcases List.mem_append.1 hr with hr | hr
  · exact h4 r hr
  · exact h2 r hr

theorem beside (h : Lost may t t') (h' : Lost may u u') : Lost may (t ++ u) (t' ++ u') := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨g', h3, h4⟩ := h'
  refine ⟨g ++ g', (h1.append h3).trans ?_, fun r hr => (List.mem_append.1 hr).elim (h2 r) (h4 r)⟩
  rw [List.append_assoc, List.append_assoc]
  exact .append_left _ (by rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right _)

theorem only (h : Lost may t t') (q : α → Bool) : Lost may (t.filter q) (t'.filter q) := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g.filter q, by rw [← List.filter_append]; exact h1.filter q, fun r hr => h2 r (List.mem_filter.1 hr).1⟩
end Lost

/-! ## What the jobs leave -/

section
variable {α β : Type} [DecidableEq β]

/-- 意味: パーティション `ps` を 1 つずつ複製で置き換えるジョブの間、いつでも行が消えてよいとき、対象のテーブルに残りうる行 `fin`。`new` は中間テーブルの行、`old` は対象の行。
消えてよい行は、中間テーブルでは `goes`、対象のテーブルでは `ages` による。
* `done` — すべてのジョブの後に、対象の行がいくつか消えた
* `copy` — 次のジョブの前に、中間テーブルと対象の行がいくつか消え、それから、パーティション `p` を、残っていた行で置き換えた -/
inductive CopiedAging (part : α → β) (goes ages : α → Prop) : List α → List α → List β → List α → Prop
  | done {new old fin} : Lost ages old fin → CopiedAging part goes ages new old [] fin
  | copy {new new' old old' p ps fin} : Lost goes new new' → Lost ages old old' → CopiedAging part goes ages new' (copyOne part new' old' p) ps fin → CopiedAging part goes ages new old (p :: ps) fin

/-- What copies leave, whatever the partitions of the intermediate table are. -/
theorem copyAll_rows (part : α → β) (new : List α) : ∀ {ps : List β}, ps.Nodup → ∀ old : List α,
    (copyAll part new old ps).Perm (old.filter (fun r => part r ∉ ps) ++ new.filter fun r => part r ∈ ps) := by
  intro ps hp old
  have same : ∀ (qs : List β) (old : List α), (∀ q ∈ qs, q ∈ ps) → copyAll part new old qs = copyAll part (new.filter fun r => part r ∈ ps) old qs := by
    intro qs
    induction qs with
    | nil => intro _ _; rfl
    | cons q qs ih =>
      intro old hq
      have e : copyOne part new old q = copyOne part (new.filter fun r => part r ∈ ps) old q := by
        simp only [copyOne, Adapter.copyJob, List.filter_filter]
        congr 1
        refine List.filter_congr fun r _ => ?_
        by_cases h : part r = q
        · simp [h, hq q (.head _)]
        · simp [h]
      show copyAll part new (copyOne part new old q) qs = copyAll part _ (copyOne part _ old q) qs
      rw [e, ih _ fun q h => hq q (.tail _ h)]
  rw [same ps old fun _ h => h]
  exact Adapter.copyAll_replaces part _ ps hp (fun r hr => by simpa using (List.mem_filter.1 hr).2) old

/-- **The jobs leave nothing that one replacement does not leave**, with the rows of the intermediate table gone before it and those of the table after it.

題名: 複製のジョブの間のいつ行が消えても、残る行は、先に中間テーブルの行が消え、まとめて置き換え、その後に対象の行が消えたときのものである

意味: ジョブの間に中間テーブルから消えた行を、すべて、置き換える前に消えたとし、対象から消えた行を、すべて、置き換えた後に消えたとしても、同じ行が残る。

変数:
* `part` — 行のパーティション。例: 日付の列の日
* `goes`、`ages` — 中間テーブルと、対象のテーブルから、消えてよい行
* `new` — 中間テーブルの行
* `old` — 対象の、ジョブの前の行
* `ps` — 置き換えるパーティション。重複は無い
* `fin` — ジョブの後に残った行
* `kept` — 中間テーブルに、置き換える時に残っていた行 -/
theorem CopiedAging.at_once {part : α → β} {goes ages : α → Prop} {new old fin : List α} {ps : List β} (h : CopiedAging part goes ages new old ps fin) (hp : ps.Nodup) :
    ∃ kept, Lost goes new kept ∧ Lost ages (copyAll part kept old ps) fin := by
  suffices ∃ kept, Lost goes (new.filter fun r => part r ∈ ps) kept ∧ (∀ r ∈ kept, part r ∈ ps) ∧ Lost ages (old.filter (fun r => part r ∉ ps) ++ kept) fin by
    obtain ⟨kept, h1, h2, h3⟩ := this
    refine ⟨kept ++ new.filter (fun r => part r ∉ ps), ?_, ?_⟩
    · refine (h1.beside (.none (new.filter fun r => part r ∉ ps))).perm ?_ (.refl _)
      simpa using (List.filter_append_perm (fun r => decide (part r ∈ ps)) new).symm
    · refine h3.perm ((copyAll_rows part _ hp old).trans (.of_eq ?_)) (.refl _)
      have e1 : kept.filter (fun r => part r ∈ ps) = kept := List.filter_eq_self.2 fun r hr => by simpa using h2 r hr
      have e2 : (new.filter fun r => part r ∉ ps).filter (fun r => part r ∈ ps) = [] := List.filter_eq_nil_iff.2 fun r hr => by simpa using (List.mem_filter.1 hr).2
      rw [List.filter_append, e1, e2, List.append_nil]
  induction h with
  | @done new old fin h =>
    have e1 : (new.filter fun r => part r ∈ ([] : List β)) = [] := List.filter_eq_nil_iff.2 fun r _ => by simp
    have e2 : (old.filter fun r => part r ∉ ([] : List β)) = old := List.filter_eq_self.2 fun r _ => by simp
    exact ⟨[], by rw [e1]; exact .none [], nofun, by rw [e2, List.append_nil]; exact h⟩
  | @copy new new' old old' p ps fin h1 h2 _ ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hp
    obtain ⟨kept, k1, k2, k3⟩ := ih n2
    refine ⟨new'.filter (fun r => part r = p) ++ kept, ?_, ?_, ?_⟩
    · refine Lost.again (h1.only fun r => part r ∈ p :: ps) (((Lost.none (new'.filter fun r => part r = p)).beside k1).perm ?_ (.refl _))
      have e := (List.filter_append_perm (fun r => decide (part r = p)) (new'.filter fun r => part r ∈ p :: ps)).symm
      refine e.trans (.of_eq ?_)
      rw [List.filter_filter, List.filter_filter]
      congr 1
      · exact List.filter_congr fun r _ => by by_cases h : part r = p <;> simp [h]
      · refine List.filter_congr fun r _ => ?_
        by_cases h : part r = p
        · simp [h, n1]
        · simp [h]
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact List.mem_cons.2 (.inl (by simpa using (List.mem_filter.1 hr).2))
      · exact .tail _ (k2 r hr)
    · refine Lost.again ?_ k3
      rw [← List.append_assoc]
      refine Lost.beside ?_ (.none kept)
      rw [copyOne, Adapter.copyJob, List.filter_append]
      have e1 : (old'.filter fun r => part r ≠ p).filter (fun r => part r ∉ ps) = old'.filter fun r => part r ∉ p :: ps := by
        rw [List.filter_filter]
        exact List.filter_congr fun r _ => by simp [Bool.and_comm]
      have e2 : (new'.filter fun r => part r = p).filter (fun r => part r ∉ ps) = new'.filter fun r => part r = p := by
        rw [List.filter_filter]
        refine List.filter_congr fun r _ => ?_
        by_cases h : part r = p
        · simp [h, n1]
        · simp [h]
      rw [e1, e2]
      exact (h2.only _).beside (.none _)
end

/-! ## The statements in place of the jobs -/

/-- Rows that go from the images go from the rows. -/
theorem Lost.image {α β : Type} {f : α → β} {may : β → Prop} {t : List α} {u : List β} (h : Lost may (t.map f) u) : ∃ t', Lost (fun r => may (f r)) t t' ∧ t'.map f = u := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨t1, h3, h4⟩ := perm_image h1.symm t rfl
  obtain ⟨a, b, rfl, h5, h6⟩ := List.map_eq_append_iff.1 h4.symm
  exact ⟨a, ⟨b, h3.symm, fun r hr => h2 _ (h6 ▸ List.mem_map_of_mem hr)⟩, h5⟩

/-- **Whatever the copy jobs leave while rows expire, the statements in their place can leave.**

題名: 複製のジョブの間のいつ行が消えても、残る行は、複製の代わりの文が、文と文の間で行の消える実行で残すものである

意味: dbt のジョブが、中間テーブルの行 `src` の分割 `qs` を 1 つずつ置き換える間に、中間テーブルと対象のテーブルから、消えてよい行がいつ消えて、`fin` が残ったとしても、次のような、中間テーブルの行の消え方 `src'` がある。
複製の代わりの文を、分割の一覧を作るまで行い、中間テーブルの行が `src'` に減り、それから残りの文を行う実行は、エラー無く終わったなら、`fin` を残す。すなわち、書いた行 `after` から、対象の消えてよい行がいくつか消えると、`fin` になる。
途中で止まって、分割の一部 `qs` だけが置き換わったときは、`after` の代わりに、どの分割も丸ごと前のものか丸ごと後のものである行 `mixed` から消える。

述べていないこと: その実行がエラー無く終わること。どの行がいつ消えてよいか。複製のジョブが、`copyOne` のように 1 つの分割だけを置き換えること。

変数:
* `D` — 読むときに使う宣言
* `target`、`source` — 対象のテーブルと、中間テーブルの名前
* `cs` — 読んだ文の並び
* `k` — 行の分割の決まり方。例: 日時の列を日に切り捨てた値
* `t`、`d` — 対象を書き換える MERGE と、その対象
* `goes`、`ages` — 中間テーブルと、対象のテーブルから、消えてよい行。例: 分割の期限に達した行
* `src` — 分割の一覧を作った時の、中間テーブルの行
* `old` — ジョブの前の、対象の行
* `qs` — 置き換えた分割
* `fin` — 残った行 -/
theorem copies_aged {D : Decls} {target source : String} {cs : List Command} {k : CopyKey} (h : copyForm? D.env target source cs = some k) {t : Target} {d : Dml} (ht : Command.dml t d ∈ cs)
    {goes ages : List Value → Prop} {src old fin : List (List Value)} {qs : List Value} (hq : qs.Nodup) (hi : ∀ q ∈ qs, ∃ r ∈ src, k.part (r.take t.cols.length) = q)
    (hj : CopiedAging k.part goes ages (src.map (·.take t.cols.length)) old qs fin) :
    ∃ src', Lost (fun r => goes (r.take t.cols.length)) src src' ∧
      ∀ (node : String) (E : String → Option Bool) (S : Meaning → Tables) (st mid mid' st' : State) (front back : List (Meaning × Command)),
        st.lookup source = some (some src) → (∀ p ∈ front ++ back, ∃ w, p.1 = meaning D w node) → (front ++ back).map (·.2) = cs → front.length = 4 →
        Script.Ev E S st front (mid, none) → mid'.lookup source = some (some src') → (∀ n, n ≠ source → n ≠ target → mid'.lookup n = mid.lookup n) →
        (∀ m ∈ back, ∀ u, HasRows (mid'.tables (S m.1)) target t.cols.length u → u.Perm old) → Script.Ev E S mid' back (st', none) →
        ∃ after now mixed, stored t.types after = .ok now ∧ st'.lookup target = some (some now) ∧ Adapter.Partly k.part old after mixed ∧
          ((∀ r ∈ src, k.part (r.take t.cols.length) ∈ qs) → mixed.Perm after) ∧ Lost ages mixed fin := by
  obtain ⟨kept, h1, h2⟩ := hj.at_once hq
  obtain ⟨src', h3, rfl⟩ := h1.image
  refine ⟨src', h3, fun node E S st mid mid' st' front back a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_⟩
  obtain ⟨t', old', after, now, ps, b1, ⟨m, b2, ⟨d', b3⟩, b4⟩, b5, b6, b7, b8, b9, b10⟩ := copies_worn h node E S st mid mid' st' src src' front back a1 a2 a3 a4 a5 a6 (fun r hr => h3.mem hr) a7 a9
  obtain rfl : t' = t := by
    have hm : Command.dml t' d' ∈ cs := a3 ▸ b3 ▸ List.mem_map_of_mem (List.mem_append_right _ b2)
    unfold copyForm? at h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Command.dml.injEq] at hm ht
      exact hm.1.trans ht.1.symm
    · cases h
  have ho := a8 m b2 old' b4
  have hsub : ∀ q ∈ qs, q ∈ ps := fun q hq' => (b8 q).2 (hi q hq')
  refine ⟨after, now, _, b5, b6, fun p => ?_, fun all => ?_, h2⟩
  · have e := (copyAll_perm (part := k.part) (.refl (src'.map (·.take t'.cols.length))) ho qs).filter fun r => k.part r = p
    exact (b10 qs hsub p).imp (fun h => e.symm.trans (h.trans (ho.filter _))) (fun h => e.symm.trans h)
  · refine .trans ?_ b9
    refine ((copyAll_rows k.part _ hq old).trans ?_).trans (copyAll_rows k.part _ b7 old').symm
    have e : ∀ v, v ∈ qs ↔ v ∈ ps := fun v => ⟨hsub v, fun hv => by obtain ⟨r, hr, rfl⟩ := (b8 v).1 hv; exact all r hr⟩
    refine .append ((List.Perm.of_eq (List.filter_congr fun r _ => ?_)).trans (ho.symm.filter _)) (.of_eq (List.filter_congr fun r _ => ?_))
    · have := e (k.part r); simp [this]
    · have := e (k.part r); simp [this]

end Flowtract.GoogleSql.Tree

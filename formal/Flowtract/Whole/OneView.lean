import Flowtract.Whole.OneVerified
import Flowtract.Whole.SentJob

/-!
# Flowtract.Whole.OneView — a run of one node that makes its view

What `Whole/OneTable.lean` says of a table, for a logical view: the job of the node, every run of it (`one_shown`), and what a reader finds afterwards (`finds_view`). Making a view reads no row, so the node always ends; the query is evaluated when the view is
read, at that moment, over what stands then.

**Not said here**: that BigQuery accepts the query of the view. That the compiled SQL is valid is an outside premise.
**Open**: the goals of a verification whose target is a view speak of the statement of the reader (`Stages.withReader`). That what `finds_view` says is what those goals speak about, as `one_run` shows for a table, is not proved.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Value Err Table)
open GoogleSql.Tree (Stmt Meaning Tables State)
open GoogleSql.Tree.Reference (Memory)

variable {T : String} {q : Stmt}

/-- 意味: ビュー `T` を作り直すジョブの働き。`table` は、実行の前にテーブルが見えて、先にそれを消すこと。 -/
def viewing (table : Bool) (T : String) (q : Stmt) : List Act := (if table then [.drop false T] else []) ++ [.view T q]

/-- 意味: ノード `n` の送るものが、自分のビューを問い合わせ `q` として作り直すジョブ 1 つであること。実行の前に見たものがテーブルなら、先に、同じジョブの中で、それを消す。 -/
def Node.Viewing (look : Look) (n : Node) (q : Stmt) : Prop := ∃ ls, n.sends look = .job ls .done ∧ actsOf ls = some (viewing (decide (look.object n.name = .table)) n.name q)

/-- Such a node shows its view in the sense in which the printed premises speak of views (`Node.Shows`). -/
theorem Node.Viewing.only {look : Look} {n : Node} (h : n.Viewing look q) : n.Shows look q := by
  obtain ⟨ls, h1, h2⟩ := h
  intro js hj
  rw [h1] at hj
  cases hj with
  | job hj =>
    cases hj
    refine ⟨_, by simpa using h2, ?_⟩
    unfold viewing; split <;> rfl

theorem ages_nil {W : GoogleSql.Tree.Reference.World} {m m' : Memory} (e : m.tables = []) (h : W.Ages m m') : m'.tables = [] := by
  obtain ⟨_, T, _, h, _, rfl⟩ := h
  rw [e] at h
  cases T with
  | nil => rfl
  | cons => exact h.elim

/-- **The job of a node that makes one view.** `F` is what was there before the node: nothing, a table or a view under the name.

意味: ビューを作り直すジョブの結果。必ず普通に終わり、名前の下に、そのビューを残し、ほかの名前のテーブルには、何も残さない。行を読む文は、1 つも行われない。 -/
theorem viewing_job {s : Site} {k : String} {clock : Nat → Nat} {finds : Nat → Store} {table : Bool} {t : Nat} {r : Option (Store × Nat)} {St : Marks} {F : Store} {m : Memory} {f : Store}
    (hF : r = none → ∀ i, finds i = F) (hv : F.isTable T ↔ table = true) (hot : F (.table T) = some none ∨ F.isTable T ∨ F.isView T)
    (hb : Begins f t m) {K₀ : String → Option Columns} (job : Job s k clock finds f 0 0 .none K₀ m (viewing table T q) r St) :
    (∀ x u, ¬ St x u) ∧ ∃ l e, r = some (l, e) ∧ l (.table T) = some (some (.view q)) ∧ ∀ n, n ≠ T → l (.table n) = none := by
  have ht0 : m.tables = [] := hb.tables
  -- the statement that makes the view, once no table is under the name
  have last : ∀ {a : Nat} {w : Store} {m' : Memory} {St : Marks}, m'.tables = [] → m'.saved = none → (∀ n, n ≠ T → w (.table n) = none) → ((w.over F) (.table T) = some none ∨ (w.over F).isView T) →
      Job s k clock finds f 0 a w K₀ m' [.view T q] r St → (∀ x u, ¬ St x u) ∧ ∃ l e, r = some (l, e) ∧ l (.table T) = some (some (.view q)) ∧ ∀ n, n ≠ T → l (.table n) = none := by
    intro a w m' St h1 h2 h3 h4 h5
    have h6 := h5
    cases h5 with
    | view _ _ _ h =>
      cases h with
      | done =>
        obtain ⟨g1, g2⟩ := view_alone h1 h6
        exact ⟨fun _ _ h => h, _, _, rfl, g1, fun n hn => (g2 n hn).trans (h3 n hn)⟩
    | kind _ g1 g2 =>
      rw [h1, written_nil, hF rfl] at g1 g2
      exact (h4.elim g1 g2).elim
    | «open» g => rw [h2] at g; cases g
  cases table with
  | false =>
    refine last ht0 hb.saved (fun _ _ => rfl) ?_ job
    rw [none_over]
    rcases hot with h | h | h
    · exact .inl h
    · cases hv.1 h
    · exact .inr h
  | true =>
    have h' : Job s k clock finds f 0 0 .none K₀ m (.drop false T :: [.view T q]) r St := job
    cases h' with
    | drop h1 h2 _ _ h4 =>
      have h5 := ages_nil ht0 h2
      refine last (by simp [h5]) ?_ (fun n hn => ?_) (.inl (by simp [Store.over, Store.put])) h4
      · obtain ⟨_, _, _, _, _, rfl⟩ := h2; exact h1
      · rw [h5]
        simp [Store.over, Store.put, Store.none, written, hn]
    | other _ _ h3 =>
      rw [ht0, written_nil, none_over, hF rfl] at h3
      exact absurd (hv.2 rfl) h3
    | «open» g => rw [hb.saved] at g; cases g

/-- 題名: 自分のビューを作り直すノードだけの、どの実行でも、そのノードは普通に終わり、名前の下に、送ったとおりの問い合わせのビューを残す

**Every run of one node that makes its view.** No statement of it reads a row, so the record has no moment of a statement.

変数:
* `s` — 実行の周り
* `look` — ツールが実行の前に見たもの
* `n` — ノード
* `r` — 実行の記録
* `q` — ビューの問い合わせ -/
theorem one_shown {s : Site} {look : Look} {n : Node} {r : Record} (hg : ∀ j x r, ¬ s.gone j x r) (hr : IsRun s look [n] r) (hs : n.Viewing look q) (hv : s.start.isTable n.name ↔ look.object n.name = .table)
    (hot : s.start (.table n.name) = some none ∨ s.start.isTable n.name ∨ s.start.isView n.name) :
    ∃ c e l, r n.name = some c ∧ c.fate = .ended e l ∧ (∀ x u, ¬ c.stood x u) ∧ l (.table n.name) = some (some (.view q)) ∧ ∀ m, m ≠ n.name → l (.table m) = none := by
  have hn : n ∈ [n] := List.mem_singleton.2 rfl
  have began : ∃ c, r n.name = some c ∧ c.fate ≠ .underway := by
    by_cases h : r.Stopped n.name
    · obtain ⟨c, h1, h2⟩ := h; exact ⟨c, h1, by rw [h2]; exact nofun⟩
    · obtain ⟨c, e, l, h1, h2⟩ := hr.whole (fun m hm => List.mem_singleton.1 hm ▸ h) n hn
      exact ⟨c, h1, by rw [h2]; exact nofun⟩
  obtain ⟨c, hc, hf⟩ := began
  have o := hr.each n hn c hc
  -- a node that has not ended finds everything as it was
  have finds : (∀ e l, c.fate ≠ .ended e l) → ∀ i, c.finds i = s.start := by
    intro hi i
    funext x
    rcases o.sees i x with h | ⟨m, hm, hne, -⟩
    · rcases unfaded hg h with ⟨k, e, t, ⟨c', l, h1, h2, -, -⟩, -⟩ | ⟨-, h⟩
      · obtain ⟨m, hm, e1⟩ := hr.named k c' h1
        rw [← e1, List.mem_singleton.1 hm, hc] at h1
        cases h1
        exact absurd h2 (hi _ _)
      · exact h
    · exact absurd (congrArg Node.name (List.mem_singleton.1 hm)) hne
  have go : ∀ r', n.Did s look c r' → (r' = none → ∀ i, c.finds i = s.start) → (∀ x u, ¬ c.stood x u) ∧ ∃ l e, r' = some (l, e) ∧ l (.table n.name) = some (some (.view q)) ∧ ∀ m, m ≠ n.name → l (.table m) = none := by
    intro r' h hF
    unfold Node.Did at h
    obtain ⟨ls, hs, ha⟩ := hs
    rw [hs] at h
    generalize c.stood = St at h ⊢
    cases h with
    | cons h0 h1 h2 h3 =>
      cases ha.symm.trans h0; cases h3
      obtain ⟨g1, g2⟩ := viewing_job (F := s.start) (table := decide (look.object n.name = .table)) (r := some _) nofun (by rw [hv]; simp) hot h1 h2
      exact ⟨fun x u h => h.elim (g1 x u) id, g2⟩
    | stops h0 h1 h2 =>
      cases ha.symm.trans h0
      exact viewing_job (F := s.start) hF (by rw [hv]; simp) hot h1 h2
    | mute h0 => cases ha.symm.trans h0
  have did := o.did
  cases e : c.fate with
  | underway => exact absurd e hf
  | stopped =>
    rw [e] at did
    obtain ⟨-, _, _, h, -⟩ := go _ did fun _ => finds fun _ _ h => by rw [e] at h; cases h
    cases h
  | ended u l =>
    rw [e] at did
    obtain ⟨j, did, -⟩ := did
    obtain ⟨g1, _, _, h, g2, g3⟩ := go _ did nofun
    cases h
    exact ⟨c, u, l, hc, e, g1, g2, g3⟩

/-- 題名: ビューを読む者が見つけるのは、ビューの問い合わせを、読む時刻に、そのときの入力の上で評価した結果か、そのエラーである

問い合わせの挙げる名前が、どれも、パイプラインの作るものでない場合を述べる。

変数:
* `s` — 実行の周り
* `h` — 読むときの倉庫
* `u` — 読む時刻
* `T`、`q` — ビューの名前と、その問い合わせ
* `out` — 読んだ結果 -/
theorem finds_view {s : Site} {h : Store} {u : Nat} {out : Except Err (List GoogleSql.Tree.Stored)} (e : h (.table T) = some (some (.view q)))
    (away : ∀ m ∈ GoogleSql.Core.workName :: q.scan.mentions, h (.table m) = none) :
    s.Finds h u T out ↔ ∃ res, Stmt.Ev (s.reader u) (s.outer u) q res ∧ out = res.map (·.map GoogleSql.Tree.store) := by
  have key : ∀ d {res}, Stmt.Ev (s.reader u) (seen (s.outer u) h [] (s.reader u) (d + 1)) q res ↔ Stmt.Ev (s.reader u) (s.outer u) q res := fun d {res} => by
    have hsame : GoogleSql.Tree.SameTables (fun m => (GoogleSql.Core.workName :: q.scan.mentions).contains m) id (seen (s.outer u) h [] (s.reader u) (d + 1)) (s.outer u) :=
      ⟨fun m hm r => by unfold seen; rw [away m (List.contains_iff_mem.1 hm)]; rfl, List.contains_iff_mem.2 (.head _), rfl⟩
    have honly : q.scan.only (fun m => (GoogleSql.Core.workName :: q.scan.mentions).contains m) = true :=
      (GoogleSql.Tree.Scan.only_mentions _).2 fun m hm => List.contains_iff_mem.2 (.tail _ hm)
    simpa only [GoogleSql.Tree.Readers.stmt_rename_id] using GoogleSql.Tree.Stmt.ev_rename (M := s.reader u) (τ := id) hsame (fun _ _ => rfl) honly
  constructor
  · rintro ⟨d, h1⟩
    cases d with
    | zero => exact h1.elim
    | succ d =>
      unfold seen at h1
      rw [e] at h1
      obtain ⟨res, h2, h3⟩ := h1
      rw [tables_nil] at h2
      refine ⟨res, ?_, h3⟩
      cases d with
      | zero => exact h2.wider (GoogleSql.Tree.Meaning.Wider.moment _ (s.reader u).moment).1 fun _ _ h => h.elim
      | succ d => exact (key d).1 h2
  · rintro ⟨res, h1, h2⟩
    refine ⟨2, ?_⟩
    unfold seen
    rw [e]
    exact ⟨res, by rw [tables_nil]; exact (key 0).2 h1, h2⟩

/-- 題名: 自分のビューだけを作り直すノードの、どの実行の後でも、対象を読んだ結果は、ツールの送った問い合わせを、読む時刻に、そのときの入力の上で評価したものである

**What is found after a run is what the text of the tool says.** The left side is about the record of a run and the warehouse behind it, the right side about the query alone.

変数:
* `S` — 実行と、その周り
* `cs` — プロジェクトの契約
* `n` — ノード
* `q` — ツールの送る文が表す、ビューの問い合わせ
* `out` — 読んだ結果 -/
theorem one_view {U : Type} {S : Setup U} {cs : List Translate.ContractDecl} {n : Node} (hl : Lawful cs S.look [n] S.site S.nature) (hr : IsRun S.site S.look [n] S.record) (hfade : n.fades = false) (hs : n.Viewing S.look q)
    (hother : S.site.start (.table n.name) ≠ some (some .other)) (hbehind : S.Behind) (hin : ∀ m ∈ GoogleSql.Core.workName :: q.scan.mentions, m ≠ n.name) :
    S.record.Ended n.name ∧ S.house (.table n.name) = some (some (.view q)) ∧
      ∀ out, S.site.Finds S.house S.read n.name out ↔ ∃ res, Stmt.Ev (S.site.reader S.read) (S.site.outer S.read) q res ∧ out = res.map (·.map GoogleSql.Tree.store) := by
  have hg : ∀ j x r, ¬ S.site.gone j x r := fun j x r h => by
    obtain ⟨m, hm, -, h⟩ := hl.fades _ _ _ h
    cases List.mem_singleton.1 hm; rw [hfade] at h; cases h
  have hlook := hl.looked n.name
  have hplaced := (hl.placed (.table n.name)).2 ⟨n, List.mem_singleton.2 rfl, rfl⟩
  have hkind : (S.site.start.isTable n.name ↔ S.look.object n.name = .table) ∧ (S.site.start (.table n.name) = some none ∨ S.site.start.isTable n.name ∨ S.site.start.isView n.name) := by
    unfold Store.isTable Store.isView
    cases e : S.site.start (.table n.name) with
    | none => exact absurd e hplaced
    | some t => cases t with
      | none => rw [e] at hlook; dsimp only at hlook; rw [hlook]; simp
      | some t => cases t with
        | rows => rw [e] at hlook; dsimp only at hlook; rw [hlook.1]; simp
        | view => rw [e] at hlook; dsimp only at hlook; rw [hlook]; simp
        | other => exact absurd e hother
        | function | procedure => exact (hl.kinded _ _ e).elim
  obtain ⟨c, e, l, h1, h2, -, h3, h4⟩ := one_shown hg hr hs hkind.1 hkind.2
  have hhouse := last_one hr h1 h2 h3 (hbehind.over _ _ h1 _ _ h2) (unfaded hg (hbehind.holds _))
  refine ⟨⟨c, e, l, h1, h2⟩, hhouse, fun out => finds_view hhouse fun m hm => ?_⟩
  rcases unfaded hg (hbehind.holds (.table m)) with ⟨k, e', t, ⟨c', l', g1, g2, -, g3⟩, -⟩ | ⟨-, h⟩
  · obtain ⟨n', hn', rfl⟩ := hr.named k c' g1
    cases List.mem_singleton.1 hn'
    cases h1.symm.trans g1
    cases h2.symm.trans g2
    rw [h4 m (hin m hm)] at g3; cases g3
  · rw [h]
    refine Classical.byContradiction fun h5 => ?_
    obtain ⟨k, hk, h6⟩ := (hl.placed _).1 h5
    exact hin m hm (by rw [Key.table.inj h6, List.mem_singleton.1 hk])

end Flowtract.Whole

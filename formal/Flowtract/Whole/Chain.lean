import Flowtract.Whole.OneTable
import Flowtract.GoogleSql.Tree.Script.ReferenceChain

/-!
# Flowtract.Whole.Chain — the jobs of a node are written jobs, one after the other

`Whole.Jobs` says what the jobs of a node do in the record of a run: every job has its own surroundings, made of what the jobs before it left and of what is found at the moments of its statements. `Reference.Chained` runs written jobs one after
the other in one world. For jobs of statements only (`Act.code`) the first is an instance of the second (`jobs_chain`): the tables that a job left stand in the memory of the next one (`Begins`), so the surroundings are the same for all of them.

A job that makes or drops a view in an act of its own, or that is deleted by the API, is not among them; it changes what stands around the next statement.

A job that does not succeed fails, breaks off with BREAK or CONTINUE, or never ends (`Code.Breaks`, `ChainFails`). **Where what was read for each job has one of the forms of `Told` (or `Matched`) and the jobs are joined by `Between`**, it answers each of these with a failure of its own (`Reference.jobs_permit`), so none of them
happens where the goals are proved. That what is delivered has such a form is not proved.
`Astray` names what is left: a place without a meaning, and a statement that writes where a view stands. Whoever claims that a run ends has to exclude it. `Whole.Astray` says what is known of the two.
-/

namespace Flowtract.Whole

open GoogleSql.Core (Value)
open GoogleSql.Tree (Tables Meaning State)
open GoogleSql.Tree
open GoogleSql.Tree.Reference (Code World Outcome Memory Leg Chained run_seq run_skip run_deeper walk_run ages_still)

/-! ## One job -/

/-- 意味: ジョブの文字列の働き `cs` を、続けて行うスクリプト。 -/
def joined : List Code → Code
  | [] => .skip
  | c :: cs => .seq c (joined cs)

/-- 意味: ジョブが、ビューか、テーブルでないものの在る名前に書くこと。`f` は、番号ごとの、見つけるもの。`Job.clash` のとき。 -/
def Clashes (W : World) (f : Nat → Store) (c : Code) (m : Memory) : Prop :=
  ∃ C n, Writes W (bodies m) c n ∧ (((written C m.tables).over (f m.now)).isView n ∨ ((written C m.tables).over (f m.now)) (.table n) = some (some .other))

/-- 意味: 働き `cs` のジョブが、成功とも失敗とも言えないこと。ある働きまで普通に進み、そこで、意味がどの結果も許さないか、ビューの在る名前に書く。 -/
def Astray (W : World) (f : Nat → Store) (cs : List Code) (m : Memory) : Prop :=
  ∃ pre c post d u, cs = pre ++ c :: post ∧ (joined pre).Run W d m (.on u) ∧ ((∃ d, c.Run W d u .unknown) ∨ Clashes W f c u)

variable {W : World} {s : Site} {k : String} {clock : Nat → Nat} {finds : Nat → Store}

theorem run_first {c q : Code} {d e : Nat} {m u : Memory} {o : Outcome} (h : c.Run W d m (.on u)) (h' : q.Run W e u o) (ho : o ≠ .going) : (Code.seq c q).Run W (d + e) m o :=
  run_seq.2 (.inl ⟨u, run_deeper e h nofun, Nat.add_comm e d ▸ run_deeper d h' ho⟩)

theorem Astray.next {f : Nat → Store} {c : Code} {cs : List Code} {d : Nat} {m u : Memory} (h : c.Run W d m (.on u)) : Astray W f cs u → Astray W f (c :: cs) m := fun ⟨pre, c', post, d', v, e, h1, h2⟩ =>
  ⟨c :: pre, c', post, d + d', v, by rw [e]; rfl, run_first h h1 nofun, h2⟩

open Classical in
/-- The surroundings of a statement do not depend on tables that are in the memory of the job. -/
theorem around_none {w : Store} (hw : ∀ n, w (.table n) = none) : s.around k clock finds w = s.around k clock finds .none := by
  have e : ∀ f : Store, ∀ n, (w.over f) (.table n) = (Store.none.over f) (.table n) := fun f n => by simp [Store.over, hw, Store.none]
  have e' : ∀ (O : Tables) (f : Store) st M, ∀ d, seen O (w.over f) st M d = seen O (Store.none.over f) st M d := fun O f st M d => by
    induction d with
    | zero => rfl
    | succ d ih => funext n r; unfold seen; rw [e, ih]
  unfold Site.around Sees
  simp only [e']
  congr 1
  funext n
  exact ite_congr (by simp only [e]) (fun _ => rfl) fun _ => ite_congr (by simp only [e]) (fun _ => rfl) fun _ => rfl

/-- 題名: 文だけからなるジョブが普通に終わったなら、その働きを続けて行うスクリプトが成功していて、残したテーブルは、終わりの状態のものから、期限によって消えてよい行のいくつかが消えたものである

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock`、`finds` — 文の番号ごとの、時刻と、そのとき見つけるもの
* `f` — ジョブの始めに見つけたもの
* `j`、`a` — 何番目のジョブの、何番目の働きか
* `w` — ノードがそれまでに残したもののうち、`m` が持たないもの
* `K` — 書いたテーブルの列
* `m` — ジョブの状態
* `cs` — ジョブの働き
* `l`、`i` — 残したものと、最後の文の番号
* `S` — いつどの文が行われたか -/
theorem job_ends {f : Store} {j a : Nat} {w : Store} {K : String → Option Columns} {m : Memory} {cs : List Code} {l : Store} {i : Nat} {S : Marks} (hw : ∀ n, w (.table n) = none)
    (h : Job s k clock finds f j a w K m (cs.map .code) (some (l, i)) S) :
    ∃ d u v C, (joined cs).Succeeds (s.around k clock finds .none) d m u ∧ (s.around k clock finds .none).Ages u.settled v ∧ i = v.now ∧ l = (written C v.tables).over ((routines f u).over w) := by
  induction cs generalizing a K m S with
  | nil =>
    cases h with
    | done h1 h2 => exact ⟨0, _, _, _, .inl (run_skip.2 rfl), around_none hw ▸ h1, rfl, rfl⟩
  | cons c cs ih =>
    cases h with
    | next h1 _ h3 =>
      obtain ⟨d, u, v, C, h4, h5⟩ := ih h3
      have h1 := walk_run.1 ⟨_, h1⟩
      rw [around_none hw] at h1
      exact ⟨_, u, v, C, h4.imp (run_first h1 · nofun) (run_first h1 · nofun), h5⟩
    | returned h1 _ _ h4 =>
      have h1 := walk_run.1 ⟨_, h1⟩
      rw [around_none hw] at h1 h4
      exact ⟨_, _, _, _, .inr (run_seq.2 (.inr ⟨h1, trivial⟩)), h4, rfl, rfl⟩

/-- 題名: 文だけからなるジョブが普通に終わらなかったなら、その働きを続けて行うスクリプトが、失敗しうるか、いつまでも終わらないか（`Code.Breaks`）、成功とも失敗とも言えない所に行き着く

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock`、`finds` — 文の番号ごとの、時刻と、そのとき見つけるもの
* `f` — ジョブの始めに見つけたもの
* `j`、`a` — 何番目のジョブの、何番目の働きか
* `w` — ノードがそれまでに残したもののうち、`m` が持たないもの
* `K` — 書いたテーブルの列
* `m` — ジョブの状態
* `cs` — ジョブの働き
* `S` — いつどの文が行われたか -/
theorem job_stops {f : Store} {j a : Nat} {w : Store} {K : String → Option Columns} {m : Memory} {cs : List Code} {S : Marks} (hw : ∀ n, w (.table n) = none)
    (h : Job s k clock finds f j a w K m (cs.map .code) none S) : (joined cs).Breaks (s.around k clock finds .none) m ∨ Astray (s.around k clock finds .none) finds cs m := by
  induction cs generalizing a K m S with
  | nil => cases h
  | cons c cs ih =>
    cases h with
    | next h1 _ h3 =>
      have h1 := walk_run.1 ⟨_, h1⟩
      rw [around_none hw] at h1
      exact (ih h3).imp (.seq h1) (Astray.next h1)
    | @stops _ _ _ _ _ _ d o _ h1 h2 h3 =>
      have h1 := walk_run.1 ⟨_, h1⟩
      rw [around_none hw] at h1
      cases o with
      | on t => exact absurd rfl (h2 t).1
      | returned t => exact absurd rfl (h2 t).2
      | going => exact absurd rfl h3
      | failed t => exact .inl (.first (.inl ⟨d, t, h1⟩))
      | broke t => exact .inl (.first (.inr (.inl ⟨d, t, .inl h1⟩)))
      | again t => exact .inl (.first (.inr (.inl ⟨d, t, .inr h1⟩)))
      | unknown => exact .inr ⟨[], c, cs, 0, m, rfl, run_skip.2 rfl, .inl ⟨d, h1⟩⟩
    | endless h1 =>
      refine .inl (.first (Reference.Code.Forever.breaks fun d => ?_))
      have := walk_run.1 ⟨_, h1 d⟩
      rwa [around_none hw] at this
    | @clash _ _ _ C _ _ _ n _ h1 h2 =>
      rw [around_none hw] at h1
      have e : ∀ f : Store, (((written C m.tables).over w).over f) (.table n) = ((written C m.tables).over f) (.table n) := fun f => by simp [Store.over, hw]
      refine .inr ⟨[], c, cs, 0, m, rfl, run_skip.2 rfl, .inr ⟨C, n, h1, ?_⟩⟩
      unfold Store.isView at h2 ⊢
      simpa only [e] using h2
    | «open» h1 h2 => exact absurd rfl (h2 c)

/-! ## All jobs -/

/-- 意味: 名前 `x` に、番号ごとの倉庫 `f` と違う関数か手続きを、ジョブ `cs` が残しうること。 -/
def Alters (W : World) (cs : List Code) (x : Key) : Prop := ∃ f t w m d u, Begins f w t m ∧ (joined cs).Succeeds W d m u ∧ (routines f u x).isSome = true

/-- 意味: 送る文字列の、どの場合も、どのジョブも、スクリプトの文だけからなり、その働きが分かること。ツールが、失敗したものとしてやめることも無い。API で消すこと（`Sending.delete`）も無い。データセットの関数と手続きのうち、ジョブが変えるものは、どれも `made` に当たる。 -/
def Sending.Written (W : World) (made : Key → Prop) : Sending → Prop
  | .done => True
  | .stop | .delete .. => False
  | .look f => ∀ x, (f x).Written W made
  | .job ls p => (∃ cs, actsOf ls = some (cs.map Act.code) ∧ ∀ x, Alters W cs x → made x) ∧ p.Written W made

/-- 意味: ジョブの並び `js` の働きが、ジョブごとに `cs` であること。 -/
def Spelled (js : List (List Line)) (css : List (List Code)) : Prop := js.map actsOf = css.map fun cs => some (cs.map Act.code)

/-- 意味: 書かれたジョブの並び `legs` のうち、初めのいくつかが成功し、その次のジョブが、成功とも失敗とも言えない所（`Astray`）に行き着くこと。`css` は、ジョブごとの働き。 -/
def ChainAstray (W : World) (lasts : String → Bool) (f : Nat → Store) : List (List Code) → List Leg → Memory → Prop
  | cs :: css, c :: legs, m => Astray W f cs m ∨ ∃ k u v, c.code.Succeeds W k m u ∧ u.Next W lasts c v ∧ ChainAstray W lasts f css legs v
  | _, _, _ => False

/-- 意味: 関数の並び `F` と手続きの並び `Q` が、ある番号に倉庫にあるものであること。`made` に当たらないものは、ノードのほかで見つけたものである。 -/
def InStore (finds : Nat → Store) (made : Key → Prop) (F : List (String × GoogleSql.Tree.FunDef)) (Q : List (String × GoogleSql.Tree.Reference.Procedure)) : Prop :=
  ∃ (w : Store) (i : Nat), (∀ x, (∀ n, x ≠ .table n) → (w x).isSome = true → made x) ∧ (∀ n d, F.lookup n = some d ↔ (w.over (finds i)) (.function n) = some (some (.function d))) ∧
    ∀ n d, Q.lookup n = some d ↔ (w.over (finds i)) (.procedure n) = some (some (.procedure d))

theorem rest_clear {C : String → Columns} {st : State} {f r w : Store} {m : Memory} (e : r = (written C st).over ((routines f m).over w)) (hw : ∀ n, w (.table n) = none) : ∀ n, r.rest (.table n) = none := by
  intro n
  have e' : r (.table n) = if lasting n then (st.lookup n).map (·.map (.rows (C n))) else none := by rw [e]; simp [Store.over, routines, hw, written]
  unfold Store.rest
  dsimp only
  cases hl : lasting n with
  | false => rw [e']; simp [hl]
  | true =>
    cases h : st.lookup n with
    | none => rw [e']; simp [hl, h]
    | some x => rw [ite_eq_left]; unfold Store.held; rw [e']; cases x <;> simp [hl, h]

theorem held_written {C : String → Columns} {st : State} {f r w : Store} {m : Memory} (e : r = (written C st).over ((routines f m).over w)) (hw : ∀ n, w (.table n) = none) (n : String) :
    r.held n = if lasting n = true then st.lookup n else none := by
  have e' : r (.table n) = if lasting n then (st.lookup n).map (·.map (.rows (C n))) else none := by rw [e]; simp [Store.over, routines, hw, written]
  unfold Store.held
  rw [e']
  cases hl : lasting n with
  | false => simp
  | true =>
    cases h : st.lookup n with
    | none => simp
    | some x => cases x <;> simp

theorem written_path {made : Key → Prop} : ∀ {p : Sending}, p.Written W made → ∃ js css, p.Path js ∧ Spelled js css
  | .done, _ => ⟨[], [], .done, rfl⟩
  | .stop, h | .delete .., h => h.elim
  | .look f, h => let ⟨js, css, h1, h2⟩ := written_path (h ⟨fun _ => .absent, fun _ => [], fun _ => ""⟩); ⟨js, css, .look h1, h2⟩
  | .job ls p, h => by
    obtain ⟨⟨cs, h0, -⟩, h⟩ := h
    obtain ⟨js, css, h1, h2⟩ := written_path h
    exact ⟨ls :: js, cs :: css, .job h1, by simp only [Spelled, List.map_cons, h0]; rw [h2]⟩

/-- 意味: `jobs_chain` の、実行の終わり方ごとの結論。`w` と `t` は、前のジョブの残したものと時刻、`r` はノードの結果。 -/
def ChainOf (W : World) (finds : Nat → Store) (css : List (List Code)) (legs : List Leg) (w : Store) (t : Nat) (r : Option (Store × Nat)) : Prop :=
  (css = [] ∧ ∃ i, t ≤ i ∧ r = some (w, i)) ∨ ∃ i m, t ≤ i ∧ Begins (w.over (finds i)) w i m ∧ match r with
    | some (l, e) => ∃ m', Chained W lasting legs m m' ∧ m'.now = e ∧ ∀ n, m'.tables.lookup n = l.held n
    | none => Reference.ChainFails W lasting legs m ∨ ChainAstray W lasting finds css legs m

/-- **The jobs of a node in the record of a run are its written jobs, one after the other.**

題名: 文だけからなるジョブを送るノードの、記録の中の実行は、書かれたジョブを順に行う実行である。ノードが普通に終わったなら、残したテーブルは、その終わりのものである。終わらなかったなら、どれかのジョブが、失敗しうるか、いつまでも終わらないか、成功とも失敗とも言えない所に行き着く

変数:
* `s` — 実行の周り
* `k` — ノードの名前
* `clock`、`finds` — 文の番号ごとの、時刻と、そのとき見つけるもの
* `made` — ノードが変えうる、データセットの関数と手続きの名前
* `j` — 何番目のジョブからか
* `w`、`t` — 前のジョブの残したものと、その終わりの番号
* `p` — ツールがすること
* `r` — ノードの残したものと、最後の番号。普通に終わらなければ「なし」
* `S` — いつどの文が行われたか -/
theorem jobs_chain {made : Key → Prop} {j : Nat} {w : Store} {t : Nat} {p : Sending} {r : Option (Store × Nat)} {S : Marks} (hp : p.Written (s.around k clock finds .none) made) (hw : ∀ n, w.rest (.table n) = none)
    (hm : ∀ x, (∀ n, x ≠ .table n) → (w x).isSome = true → made x) (h : Jobs s k clock finds j w t p r S) :
    ∃ js css legs, p.Path js ∧ Spelled js css ∧ legs.map Leg.code = css.map joined ∧ (∀ c ∈ legs, InStore finds made c.funs c.procs) ∧ ChainOf (s.around k clock finds .none) finds css legs w t r := by
  induction h with
  | nil => exact ⟨[], [], [], .done, rfl, rfl, nofun, .inl ⟨rfl, _, Nat.le_refl _, rfl⟩⟩
  | stop | deleted | refused => exact hp.elim
  | @look _ _ _ i x _ _ _ h1 _ _ ih =>
    obtain ⟨js, css, legs, h2, h3, h4, h5, h6⟩ := ih (hp x) hw hm
    exact ⟨js, css, legs, .look h2, h3, h4, h5, h6.imp (fun ⟨e, i, h, h'⟩ => ⟨e, i, Nat.le_trans h1 h, h'⟩) fun ⟨i, m, h, h'⟩ => ⟨i, m, Nat.le_trans h1 h, h'⟩⟩
  | mute h => obtain ⟨⟨cs, h0, -⟩, -⟩ := hp; rw [h] at h0; cases h0
  | @stops _ w t m ls as next _ h1 h2 h3 =>
    obtain ⟨⟨cs, h0, -⟩, hp⟩ := hp
    cases h1.symm.trans h0
    obtain ⟨js, css, g1, g2⟩ := written_path hp
    refine ⟨ls :: js, cs :: css, (cs :: css).map fun c => ⟨joined c, m.funs, m.procs⟩, .job g1, by simp only [Spelled, List.map_cons, h0]; rw [g2], by simp [List.map_map, Function.comp_def], fun c hc => ?_, .inr ⟨t, m, Nat.le_refl _, h2, ?_⟩⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc
      exact ⟨w, t, hm, h2.funs, h2.procs⟩
    · exact (job_stops hw h3).imp .inl .inl
  | @cons _ w t m w' t' ls as next r _ _ h1 h2 h3 _ ih =>
    obtain ⟨⟨cs, h0, ha⟩, hp⟩ := hp
    cases h1.symm.trans h0
    obtain ⟨d, u, v, C, g1, g2, rfl, g3⟩ := job_ends hw h3
    have hm' : ∀ x, (∀ n, x ≠ .table n) → (w' x).isSome = true → made x := fun x hx hs => by
      rw [g3] at hs
      cases e : routines (w.over (finds t)) u x with
      | some y => exact ha x ⟨_, _, _, _, _, _, h2, g1, by rw [e]; rfl⟩
      | none =>
        refine hm x hx ?_
        cases x with
        | table n => exact absurd rfl (hx n)
        | function | procedure => simpa [Store.over, e, written, Store.rest] using hs
    obtain ⟨js, css, legs, i1, i2, i3, i4, i5⟩ := ih hp (rest_clear g3 hw) hm'
    have spelled : Spelled (ls :: js) (cs :: css) := by simp only [Spelled, List.map_cons, h0]; rw [i2]
    -- the state in which the next job begins, and the last one
    have next : ∀ (c : Leg) {i : Nat} {T : State}, v.now ≤ i → (∀ n, T.lookup n = w'.held n) → u.Next (s.around k clock finds .none) lasting c { tables := T, funs := c.funs, procs := c.procs, now := i } := fun c i T hi hT =>
      ⟨v.at i, T, g2.trans (.at hi), fun n => (hT n).trans (held_written g3 hw n), rfl⟩
    rcases i5 with ⟨rfl, i, hi, rfl⟩ | ⟨i, m1, hi, b, i5⟩
    · cases legs with
      | cons _ _ => cases i3
      | nil =>
        refine ⟨_, _, [⟨joined cs, m.funs, m.procs⟩], .job i1, spelled, rfl, fun c hc => by cases List.mem_singleton.1 hc; exact ⟨w, t, hm, h2.funs, h2.procs⟩, .inr ⟨t, m, Nat.le_refl _, h2, _, ⟨d, u, _, g1, next ⟨joined cs, m.funs, m.procs⟩ (T := v.tables.filter (lasting ·.1)) hi fun n => ?_, rfl⟩, rfl, fun n => ?_⟩⟩
        · rw [held_written g3 hw]; exact Reference.lookup_filter
        · rw [held_written g3 hw]; exact Reference.lookup_filter
    · have e1 : m1 = { tables := m1.tables, funs := m1.funs, procs := m1.procs, now := i } := by
        obtain ⟨b1, -, b2, b3, b4, b5, b6, -, -⟩ := b
        cases m1; simp_all
      have hn := next ⟨joined cs, m1.funs, m1.procs⟩ hi b.tables
      rw [← e1] at hn
      refine ⟨_, _, ⟨joined cs, m1.funs, m1.procs⟩ :: legs, .job i1, spelled, by simp [i3], fun c hc => ?_, .inr ⟨t, m, Nat.le_refl _, h2, ?_⟩⟩
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨w', i, hm', b.funs, b.procs⟩
        · exact i4 c hc
      · cases r with
        | some x => obtain ⟨m', k1, k2⟩ := i5; exact ⟨m', ⟨d, u, m1, g1, hn, k1⟩, k2⟩
        | none => exact i5.imp (fun h => .inr ⟨d, u, m1, g1, hn, h⟩) fun h => .inr ⟨d, u, m1, g1, hn, h⟩

end Flowtract.Whole

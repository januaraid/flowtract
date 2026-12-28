import Flowtract.Translate.CopyRows
import Flowtract.GoogleSql.Tree.Script.Asserted

/-!
# The statements in place of the copy jobs, run as a whole

`copyForm?` says which statements these are. Here: a run of them that ends without an error replaces exactly the partitions of the rows of the intermediate table, each as a whole.
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Datum Value Err SqlType)
open Flowtract.Adapter (Partly copyAll copyOne)

variable {D : Decls} {E : String → Option Bool} {S : Meaning → Tables}

theorem each_get {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {k : List β}, Core.Each R l k → ∀ {i : Nat} {a}, l[i]? = some a → ∃ b, k[i]? = some b ∧ R a b
  | [], _, _, _, _, h => by cases h
  | _ :: _, [], h, _, _, _ => h.elim
  | _ :: _, _ :: _, h, 0, _, e => by cases e; exact ⟨_, rfl, h.1⟩
  | _ :: _, _ :: _, h, i + 1, _, e => each_get h.2 (i := i) e

theorem range_take {n : Nat} {r v : List Value} (h : (List.range n).mapM (store r) = some v) : v = r.take n := by
  have h1 := each_mapM.1 h
  have hl := each_length h1
  rw [List.length_range] at hl
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < n
  · obtain ⟨b, h2, h3⟩ := each_get h1 (i := i) (a := i) (by simp [hi])
    rw [List.getElem?_take_of_lt hi, h2]; exact h3.symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]

theorem takes_all {m : Nat} : ∀ {src rows' : List (List Value)}, Core.Each (fun a b => (List.range m).mapM a = some b) (src.map store) rows' → rows' = src.map (·.take m)
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => by rw [range_take h.1, takes_all h.2]; rfl

theorem reads_state {T : Tables} {st : State} {n : String} {m : Nat} {src : List (List Value)} (h : st.lookup n = some (some src)) :
    ReadsAt (.mk (st.tables T) []) n (List.range m) (src.map (·.take m)) := by
  intro t rows' h1 h2
  have h1 : t = src.map store := by
    simp only [Ctx.tables, State.tables, h] at h1
    exact Except.ok.inj h1
  subst h1
  exact takes_all (each_mapM.1 h2)

theorem plain_written : ∀ {ps : List Value} {t : SqlType} {xs}, (∀ p ∈ ps, Value.plain p = true) → Datum.writeElems ps t = some xs → xs = ps
  | [], _, _, _, h => by unfold Datum.writeElems at h; cases h; rfl
  | none :: _, _, _, hp, _ => absurd (hp none (.head _)) (by decide)
  | some d :: ps, t, xs, hp, h => by
    unfold Datum.writeElems at h
    split at h
    · rename_i d' xs' h1 h2
      cases h
      rw [plain_written (fun p hp' => hp p (.tail _ hp')) h2]
      have hd := hp _ (.head _)
      have : d.write t = some d := by
        cases d <;> first | (simp [Value.plain] at hd; done) | (cases t <;> simp [Datum.write])
      rw [this] at h1; cases h1; rfl
    · cases h

/-- 補助定理: 値の無い STRUCT か、一覧 1 つの STRUCT は、書き込んでも変わらない。 -/
theorem list_written {v v' : Value} {ps : List Value} {fs : List (String × SqlType)} (hv : v = none ∧ ps = [] ∨ v = some (.struct [some (.arr ps)]))
    (hp : ∀ p ∈ ps, Value.plain p = true) (h : Core.Row.write [v] [.struct fs] = some [v']) : v' = v := by
  rcases hv with ⟨rfl, -⟩ | rfl
  · simp [Core.Row.write, Datum.writeFields, SqlType.writtenNull] at h; exact h.symm
  · cases fs with
    | nil => simp [Core.Row.write, Datum.writeFields, Datum.write] at h; exact h.symm
    | cons f fs =>
      obtain ⟨n, t⟩ := f
      have key : ∀ d', (Datum.arr ps).write t = some d' → d' = .arr ps := by
        intro d' h1
        cases t with
        | array t =>
          simp only [Datum.write] at h1
          obtain ⟨zs, h6, rfl⟩ := Option.map_eq_some_iff.1 h1
          rw [plain_written hp h6]
        | _ => simp [Datum.write] at h1; exact h1.symm
      have e0 : ∀ xs gs, (Datum.struct xs).write (.struct gs) = (Datum.writeFields xs (gs.map (·.2))).map .struct := fun _ _ => by simp only [Datum.write]
      simp only [Core.Row.write, Datum.writeFields, e0, List.map_cons] at h
      cases e : (Datum.arr ps).write t with
      | none => rw [e] at h; simp at h
      | some d' => rw [e, key d' e] at h; simp at h; exact h.symm

theorem run_next {st : State} {M : Meaning} {c : Command} {ms : List (Meaning × Command)} {st' : State} (h : Script.Ev E S st ((M, c) :: ms) (st', none)) :
    ∃ s1, Step.Ev M E (S M) st c (.ok s1) ∧ Script.Ev E S s1 ms (st', none) := by
  cases h with
  | next h1 h2 => exact ⟨_, h1, h2⟩

theorem set_look {st : State} {v n : String} {vs : List Value} (h : v ≠ n) : (([v].zip (vs.map fun x => some [[x]]) ++ st : State)).lookup n = st.lookup n := by
  cases vs with
  | nil => rfl
  | cons a _ => simp [List.lookup_cons, beq_eq_false_iff_ne.2 h.symm]

theorem set_step {st s1 : State} {M : Meaning} {T : Tables} {v : String} {q : Stmt} (h : Step.Ev M E T st (.set [v] q) (.ok s1)) :
    ∃ R vs, Stmt.Ev M (st.tables T) q (.ok R) ∧ writeAll q.types R = some [vs] ∧ (∀ n, v ≠ n → s1.lookup n = st.lookup n) ∧ ∀ x, vs = [x] → s1.lookup v = some (some [[x]]) := by
  cases h with
  | run _ h =>
    cases h with
    | set h =>
      obtain ⟨res, h1, h2⟩ := h
      cases res with
      | error e => cases h2
      | ok R =>
        have h2 : Except.ok _ = stored q.types R := h2
        unfold stored at h2
        split at h2
        · rename_i h3; cases h2; 
          refine ⟨R, _, h1, h3, fun n hn => ?_, fun x hx => by subst hx; simp [Command.writes]⟩
          rw [List.map_map]; exact set_look hn
        · cases h2
  | keep h => cases h

theorem list_types {D : Decls} {q : Stmt} {k : CopyKey} (h : copyList? D.env q = some k) : ∃ fs, q.types = [.struct fs] := by
  unfold copyList? at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨-, -, -, -, -, -, h1, -⟩ := hc
      unfold isStruct at h1
      split at h1
      · rename_i fs h2; exact ⟨fs, by simp [Stmt.types, h2]⟩
      · cases h1
    · cases h
  · cases h

theorem merge_target {D : Decls} {t : Target} {d : Dml} {y} (h : copyMerge? D.env t d = some y) : t.Sound ∧ y.2.at = List.range t.cols.length := by
  unfold copyMerge? at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -, h2⟩ := hc
      split at h
      · obtain ⟨j, -, h⟩ := Option.map_eq_some_iff.1 h
        cases h; exact ⟨Target.sound_iff.1 h1, h2⟩
      · cases h
    · cases h
  · cases h

/-- 意味: 名前 `n` のテーブルの、先頭の `m` 列の行が、並びを別にして `rows` であること。 -/
def HasRows (T : Tables) (n : String) (m : Nat) (rows : List (List Value)) : Prop :=
  ∃ t rows', T n (.ok t) ∧ t.mapM (fun r => (List.range m).mapM r) = some rows' ∧ rows.Perm rows'

theorem target_at {t : Target} (ht : t.Sound) : Head.at ⟨t.cols, false, []⟩ (List.range t.cols.length) = List.range t.cols.length := by
  simp only [Head.at]
  rw [List.filter_eq_self.2 fun p hp => ht.types _ (List.of_mem_zip hp).1]
  exact List.map_snd_zip (by simp)

theorem target_rows {M : Meaning} {T : Tables} {t : Target} (ht : t.Sound) {ts : List Asn} (h : Scan.Ev M (.mk T []) .empty t.scan (.ok ts)) :
    HasRows T t.name t.cols.length (ts.map t.val) := by
  have h' := h
  unfold Target.scan at h'
  cases h' with
  | table h1 h2 h3 =>
    rename_i t0 rows'
    have e1 : Head.ids ⟨t.cols, false, []⟩ = t.ids := ht.types.ids
    rw [target_at ht] at h2
    rw [e1] at h3
    refine ⟨t0, rows', h1, h2, ?_⟩
    refine (h3.map _).trans (.of_eq ?_)
    rw [List.map_map]
    conv => rhs; rw [← List.map_id rows']
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨b, -, h4⟩ := Each.of_mem (each_mapM.1 h2) r hr
    have hl := each_length (each_mapM.1 h4)
    rw [List.length_range] at hl
    simp only [Function.comp, Target.val, of_vals ht.nodup (show t.ids.length = r.length by simp [Target.ids, ← hl]), Option.getD_some, id]

theorem copyAll_perm {α β : Type} [DecidableEq β] {part : α → β} {new new' : List α} (hn : new.Perm new') : ∀ {old old' : List α}, old.Perm old' → ∀ ps : List β,
    (copyAll part new old ps).Perm (copyAll part new' old' ps)
  | _, _, h, [] => h
  | _, _, h, p :: ps => copyAll_perm hn (old := copyOne part new _ p) ((h.filter _).append (hn.filter _)) ps

/-- **The commands do what the copy jobs do.** Every run of them that ends without an error, in every state in which the intermediate table is there.

意味: 文の並び `cs` を、中間テーブル `source` が在る状態から実行し、エラー無く終わったなら、対象のテーブル `target` の後の行は、前の行 `old` に、中間テーブルの行の分割 `ps` を 1 つずつ複製で
置き換えたものと同じであること。だから、ほかの分割の行は、前のままである。そのうち `qs` の複製だけが終わったときは、どの分割も、丸ごと前のものか、丸ごと後のものであること。行の分割は `k` が決める。`old` は、文の並びを始める前の
状態での、対象の行である。対象がその状態に在ればその内容で、無ければ、対象を書き換える文 `m` が、スクリプトの外に見つける内容である。`after` は書いた行、`now` は、
それをテーブルに書き込んだ後の行。 -/
def ReplacesParts (D : Decls) (target source : String) (cs : List Command) (k : CopyKey) : Prop :=
  ∀ (node : String) (E : String → Option Bool) (S : Meaning → Tables) (st st' : State) (src : List (List Value)) (ms : List (Meaning × Command)),
    st.lookup source = some (some src) → (∀ p ∈ ms, ∃ w, p.1 = meaning D w node) → ms.map (·.2) = cs → Script.Ev E S st ms (st', none) →
    ∃ (t : Target) (old after now : List (List Value)) (ps : List Value), t.name = target ∧
      (∃ m ∈ ms, (∃ d, m.2 = .dml t d) ∧ HasRows (st.tables (S m.1)) target t.cols.length old) ∧ stored t.types after = .ok now ∧
      st'.lookup target = some (some now) ∧ ps.Nodup ∧ (∀ p, p ∈ ps ↔ ∃ r ∈ src, k.part (r.take t.cols.length) = p) ∧
      (copyAll k.part (src.map (·.take t.cols.length)) old ps).Perm after ∧
      ∀ qs : List Value, (∀ q ∈ qs, q ∈ ps) → Adapter.Partly k.part old after (copyAll k.part (src.map (·.take t.cols.length)) old qs)

theorem two_of {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem four_of {α : Type} {l : List α} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- 題名: 複製の代わりの文の、初めの 4 つは、対象のテーブルも、中間テーブルも、変えない

変数:
* `target`、`source` — 対象のテーブルと、中間テーブルの名前
* `cs` — 読んだ文の並び
* `k` — 行の分割の決まり方
* `front` — 初めの 4 つの文
* `st`、`mid` — その前と後の状態 -/
theorem copies_front {target source : String} {cs : List Command} {k : CopyKey} (h : copyForm? D.env target source cs = some k) {E : String → Option Bool} {S : Meaning → Tables}
    {st mid : State} {front back : List (Meaning × Command)} (hc : (front ++ back).map (·.2) = cs) (hl : front.length = 4) (hf : Script.Ev E S st front (mid, none)) :
    mid.lookup target = st.lookup target ∧ mid.lookup source = st.lookup source := by
  unfold copyForm? at h
  split at h
  · split at h
    · split at h
      · rename_i hc'
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, n1, n2, n3⟩ := hc'
        obtain ⟨⟨M0, c0⟩, ⟨M1, c1⟩, ⟨M2, c2⟩, ⟨M3, c3⟩, rfl⟩ := four_of hl
        simp only [List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at hc
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hc
        obtain ⟨s0, g0, hf⟩ := run_next hf
        obtain ⟨s1, g1, hf⟩ := run_next hf
        obtain ⟨s2, g2, hf⟩ := run_next hf
        obtain ⟨s3, g3, hf⟩ := run_next hf
        cases hf
        obtain ⟨-, -, -, -, g0, -⟩ := set_step g0
        obtain ⟨-, -, -, -, g2, -⟩ := set_step g2
        obtain rfl : s1 = s0 := by
          cases g1 with
          | run _ h => cases h with | assert h => rfl
          | keep h => cases h
        obtain rfl : mid = s2 := by
          cases g3 with
          | run _ h => cases h with | query h => rfl
          | keep h => cases h
        exact ⟨(g2 _ n2).trans (g0 _ n2), (g2 _ n1).trans (g0 _ n1)⟩
      · cases h
    · cases h
  · cases h

/-- 意味: `ReplacesParts` を、分割の一覧を作る文と、対象を書き換える文の間に、行が消えてよいとしたもの。前の 4 つの文 `front` が終わった状態 `mid` と、後の文 `back` を始める状態 `mid'` は、
中間テーブルと対象のテーブルのほかでは、同じことを言う。中間テーブルの行は、`src` から、その一部の `src'` に減ってよく、対象の行は、何であってもよい。後の行 `after` は、一覧を作った時の行 `src` の分割 `ps` を、
残っていた行 `src'` で、1 つずつ置き換えたものと同じである。だから、行がすべて消えた分割は、空になる。`old` は、対象を書き換える文の見つける、対象の行である。 -/
def ReplacesWorn (D : Decls) (target source : String) (cs : List Command) (k : CopyKey) : Prop :=
  ∀ (node : String) (E : String → Option Bool) (S : Meaning → Tables) (st mid mid' st' : State) (src src' : List (List Value)) (front back : List (Meaning × Command)),
    st.lookup source = some (some src) → (∀ p ∈ front ++ back, ∃ w, p.1 = meaning D w node) → (front ++ back).map (·.2) = cs → front.length = 4 →
    Script.Ev E S st front (mid, none) → mid'.lookup source = some (some src') → (∀ r ∈ src', r ∈ src) → (∀ n, n ≠ source → n ≠ target → mid'.lookup n = mid.lookup n) →
    Script.Ev E S mid' back (st', none) →
    ∃ (t : Target) (old after now : List (List Value)) (ps : List Value), t.name = target ∧
      (∃ m ∈ back, (∃ d, m.2 = .dml t d) ∧ HasRows (mid'.tables (S m.1)) target t.cols.length old) ∧ stored t.types after = .ok now ∧
      st'.lookup target = some (some now) ∧ ps.Nodup ∧ (∀ p, p ∈ ps ↔ ∃ r ∈ src, k.part (r.take t.cols.length) = p) ∧
      (copyAll k.part (src'.map (·.take t.cols.length)) old ps).Perm after ∧
      ∀ qs : List Value, (∀ q ∈ qs, q ∈ ps) → Adapter.Partly k.part old after (copyAll k.part (src'.map (·.take t.cols.length)) old qs)

/-- 題名: 複製の代わりの文は、途中で中間テーブルの行が消えても、一覧に入れた分割を、残っていた行で、丸ごと置き換える

意味: `copyForm?` が受け付ける文の並びは、分割の一覧を作ってから対象を書き換えるまでに、中間テーブルの行と対象の行が消えた実行でも、エラー無く終われば、一覧の分割だけを、残っていた行で置き換える（`ReplacesWorn`）。

述べていないこと: どの行が、いつ消えうるか。1 つの文の途中で行が消えること。

変数:
* `D` — 読むときに使う宣言
* `target`、`source` — 対象のテーブルと、中間テーブルの名前
* `cs` — 読んだ文の並び
* `k` — 行の分割の決まり方。例: 日時の列を日に切り捨てた値 -/
theorem copies_worn {target source : String} {cs : List Command} {k : CopyKey} (h : copyForm? D.env target source cs = some k) : ReplacesWorn D target source cs k := by
  intro node E S st mid mid' st' src src' front back hs hm hc hl hf hs' hsub hsame hb
  unfold copyForm? at h
  split at h
  · rename_i v0 q0 a v q b q1 t d n b'
    split at h
    · rename_i k1 f u k2 h1 h2 h3
      split at h
      · rename_i hc'
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, n1, n2, n3⟩ := hc'
        cases h
        obtain ⟨m0, m1, m2, m3, rfl⟩ := four_of hl
        obtain ⟨m4, m5, rfl⟩ : ∃ m4 m5, back = [m4, m5] := two_of (by
          have := congrArg List.length hc
          simp only [List.map_append, List.length_append, List.length_map, List.length_cons, List.length_nil] at this
          omega)
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hc
        obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hc
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
        obtain ⟨-, ⟨w1, w1'⟩, ⟨w2, w2'⟩, -, ⟨w4, w4'⟩, -⟩ := hm
        obtain ⟨M0, c0⟩ := m0
        obtain ⟨M1, c1⟩ := m1
        obtain ⟨M2, c2⟩ := m2
        obtain ⟨M3, c3⟩ := m3
        obtain ⟨M4, c4⟩ := m4
        obtain ⟨M5, c5⟩ := m5
        simp only at e0 e1 e2 e3 e4 e5 w1' w2' w4'
        subst e0 e1 e2 e3 e4 e5 w1' w2' w4'
        obtain ⟨s0, g0, hf⟩ := run_next hf
        obtain ⟨s1, g1, hf⟩ := run_next hf
        obtain ⟨s2, g2, hf⟩ := run_next hf
        obtain ⟨s3, g3, hf⟩ := run_next hf
        cases hf
        obtain ⟨s4, g4, hb⟩ := run_next hb
        obtain ⟨s5, g5, hb⟩ := run_next hb
        cases hb
        obtain ⟨ht, hat⟩ := merge_target h3
        obtain ⟨-, -, -, -, g0, -⟩ := set_step g0
        have l0 := (g0 _ n1).trans hs
        have k1 : Stmt.Ev (meaning D w1 node) (s0.tables (S (meaning D w1 node))) a (.ok [[some (.bool true)]]) ∧ s1 = s0 := by
          cases g1 with
          | run _ h => cases h with | assert h => exact ⟨h, rfl⟩
          | keep h => cases h
        obtain ⟨k1, rfl⟩ := k1
        obtain ⟨R, vs, k2, k3, g2, g2'⟩ := set_step g2
        have rd : ∀ M, ReadsAt (.mk (s1.tables (S M)) []) k.source k.at (src.map (·.take t.cols.length)) := fun M => hat ▸ reads_state l0
        have nn := copyCheck_ok h2 (rd _) k1
        obtain ⟨val, ps, rfl, hl⟩ := list_ok h1 (rd _) k2
        obtain ⟨fs, hf⟩ := list_types h1
        rw [hf] at k3
        obtain ⟨val', k4, rfl⟩ : ∃ val', Core.Row.write [val] [.struct fs] = some [val'] ∧ vs = [val'] := by
          unfold writeAll at k3
          cases e : Core.Row.write [val] [.struct fs] with
          | none => simp [e] at k3
          | some y =>
            simp only [List.mapM_cons, List.mapM_nil, e] at k3
            obtain rfl : y = vs := by simpa using k3
            have : ∃ z, y = [z] := by
              cases val with
              | none => simp [Core.Row.write, Datum.writeFields] at e; exact ⟨_, e.symm⟩
              | some d =>
                simp only [Core.Row.write, Datum.writeFields] at e
                split at e
                · rename_i h; cases h; cases e; exact ⟨_, rfl⟩
                · cases e
            obtain ⟨y, rfl⟩ := this
            exact ⟨y, rfl, rfl⟩
        obtain rfl := list_written hl.1 hl.2.2.1 k4
        have v2 := g2' _ rfl
        obtain rfl : mid = s2 := by
          cases g3 with
          | run _ h => cases h with | query h => rfl
          | keep h => cases h
        have k5 : ∃ after now, Dml.Ev (meaning D w4 node) (.mk (mid'.tables (S (meaning D w4 node))) []) t d (.ok after) ∧ stored t.types after = .ok now ∧ s4 = (t.name, some now) :: mid' := by
          cases g4 with
          | run _ h =>
            cases h with
            | dml h =>
              obtain ⟨res, h1, h2⟩ := h
              cases res with
              | error e => cases h2
              | ok R => exact ⟨R, _, h1, h2.symm, rfl⟩
          | keep h => cases h
        obtain ⟨after, now, k5, k6, rfl⟩ := k5
        have hv : ∀ v, mid'.lookup v = some (some [[val']]) → HasValue (mid'.tables (S (meaning D w4 node))) v val' := fun v v2 x hx => by
          simp only [State.tables, v2] at hx
          exact Except.ok.inj hx
        obtain ⟨ts, new, k7, k8, k9, k10⟩ := mergeCopies_ok h3 (hat ▸ reads_state hs') (hv _ ((hsame _ n1 n2).trans v2)) hl k5
        have k11 := target_rows ht k7
        have pn : ∀ r ∈ src.map (·.take t.cols.length), k.part r ≠ none :=
          fun r hr e => nn r hr (hl.2.2.2.2 r hr e)
        have k12 := k9 fun r hr => by
          obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hr
          exact (hl.2.2.2.1 _).2 ⟨pn _ (List.mem_map.2 ⟨r1, hsub _ hr1, rfl⟩), _, List.mem_map.2 ⟨r1, hsub _ hr1, rfl⟩, rfl⟩
        have sw : ∀ qs : List Value, (copyAll k.part new (ts.map t.val) qs).Perm (copyAll k.part (src'.map (·.take t.cols.length)) (ts.map t.val) qs) := fun qs => copyAll_perm k8 (.refl _) qs
        refine ⟨t, ts.map t.val, after, now, ps, rfl, ⟨(meaning D w4 node, .dml t d), by simp, ⟨d, rfl⟩, ?_⟩, k6, ?_, hl.2.1, fun p => ?_, (sw ps).symm.trans k12, fun qs hq p => ?_⟩
        · exact k11
        · cases g5 with
          | run h _ => exact h.elim
          | drop _ => simp [List.lookup_cons, beq_eq_false_iff_ne.2 n3.symm]
          | keep h => cases h
        · rw [hl.2.2.2.1]
          constructor
          · rintro ⟨-, r, hr, e⟩
            obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hr
            exact ⟨r1, hr1, e⟩
          · rintro ⟨r, hr, rfl⟩
            exact ⟨pn _ (List.mem_map.2 ⟨r, hr, rfl⟩), _, List.mem_map.2 ⟨r, hr, rfl⟩, rfl⟩
        · exact ((k10 qs hq) p).imp (fun h => (((sw qs).filter _).symm).trans h) (fun h => (((sw qs).filter _).symm).trans h)
      · cases h
    · cases h
  · cases h

/-- 題名: 決まった形の、複製の代わりの文は、中間テーブルの行の分割だけを、丸ごと置き換える

意味: `copyForm?` が受け付ける文の並びは、エラー無く終わるどの実行でも、中間テーブルの行の分割を 1 つずつ複製で置き換えたときと同じ行を残す（`ReplacesParts`）。

述べていないこと: BigQuery の複製のジョブが、`copyAll` の 1 段のように働くこと。

変数:
* `D` — 読むときに使う宣言
* `target`、`source` — 対象のテーブルと、中間テーブルの名前
* `cs` — 読んだ文の並び
* `k` — 行の分割の決まり方。例: 日時の列を日に切り捨てた値 -/
theorem copies_run {target source : String} {cs : List Command} {k : CopyKey} (h : copyForm? D.env target source cs = some k) : ReplacesParts D target source cs k := by
  intro node E S st st' src ms hs hm hc he
  have e : ms.take 4 ++ ms.drop 4 = ms := List.take_append_drop 4 ms
  have hl : (ms.take 4).length = 4 := by
    have : ms.length = cs.length := by rw [← hc, List.length_map]
    have : cs.length = 6 := by
      unfold copyForm? at h
      split at h
      · rfl
      · cases h
    simp only [List.length_take]; omega
  obtain ⟨mid, h1, h2⟩ := Script.Ev.split (e.symm ▸ he)
  obtain ⟨t, old, after, now, ps, b1, ⟨m, b2, b3, b4⟩, b⟩ := copies_worn h node E S st mid mid st' src src (ms.take 4) (ms.drop 4) hs (e.symm ▸ hm) (e.symm ▸ hc) hl h1
    ((copies_front h (e.symm ▸ hc) hl h1).2.trans hs) (fun _ h => h) (fun _ _ _ => rfl) h2
  refine ⟨t, old, after, now, ps, b1, ⟨m, List.mem_of_mem_drop b2, b3, ?_⟩, b⟩
  obtain ⟨t1, rows', h4, h5⟩ := b4
  exact ⟨t1, rows', by simpa only [State.tables, (copies_front h (e.symm ▸ hc) hl h1).1] using h4, h5⟩

end Flowtract.GoogleSql.Tree

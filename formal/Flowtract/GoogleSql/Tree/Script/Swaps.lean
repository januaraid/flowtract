import Flowtract.GoogleSql.Tree.Script.Swapped
import Flowtract.GoogleSql.Tree.Script.Runs
import Flowtract.GoogleSql.Core.Merge.Variable

/-!
# A script that replaces partitions

`script_swaps`: in a run of a script that holds the statements with which dbt and Dataform replace the partitions of the new rows, the table has
afterwards the old rows of the partitions no new row is of, and all new rows, and no others. Where the user narrows the condition that
deletes rows (`incrementalPredicates` of Dataform), old rows of these partitions may stay as well.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each SqlType)

variable {D : Decls} {K : Core.Env → Prop}

/-- 意味: 分割の置き換えに使うもの。`target` は対象、`temp` は新しい行を置いたテーブル、`var` は分割の配列の変数、`place` は対象の分割の列の位置、`order` は対象の列ごとの、`temp` での位置、`source` は `temp` での分割の列の位置、`slicing` は列の値から分割を決める仕方。`narrowed` は、消す条件に、利用者がほかの条件を加えたか。 -/
structure Swapping where
  target : String
  temp : String
  var : String
  place : Nat
  order : List Nat
  source : Nat
  slicing : Slicing
  narrowed : Bool := false

/-- 意味: 文が、対象も、新しい行のテーブルも、変えないこと。 -/
def Swapping.spares (s : Swapping) : Command → Bool
  | .drop n _ => n != s.target && n != s.temp
  | c => c.writes.all fun n => n != s.target && n != s.temp

/-- 意味: 変数に入れる値の型が、書き込みで変わらない値の配列 1 つの STRUCT であること。 -/
def arrayInStruct : List SqlType → Bool
  | [.struct [(_, .array t)]] => t.storedAsIs
  | _ => false

/-- 意味: 何も書かない文のほかは、すぐに、分割を置き換える MERGE が続くこと。 -/
def Swapping.merges (s : Swapping) : List Command → Bool
  | .query _ _ :: cs | .assert _ :: cs => s.merges cs
  | .dml t d :: _ => t.name == s.target && d.swaps s.narrowed t s.temp s.var t.cols.length s.order s.place s.slicing
  | _ => false

/-- 意味: 対象と新しい行のテーブルを変えない文の後に、新しい行の分割を変数に集める文と、置き換える MERGE が続くこと。 -/
def Swapping.gathers (s : Swapping) : List Command → Bool
  | [] => false
  | c :: cs => (match c with
      | .set [p] q => p == s.var && q.collects s.temp s.source s.slicing && arrayInStruct q.types && s.merges cs
      | _ => false) || (s.spares c && s.gathers cs)

/-- 意味: 文の並びが、新しい行のテーブルを問い合わせから作り、その行の分割を置き換える文を含むこと。 -/
def Swapping.stands (s : Swapping) : List Command → Bool
  | [] => false
  | c :: cs => (match c with
      | .create n .replace _ _ => n == s.temp && s.gathers cs
      | _ => false) || s.stands cs

/-- 意味: テーブルの行 `old` から、`gone` である行だけを消し、すべての新しい行 `new` を加えて書き込んだものが、`after` であること。`narrowed` が真でなければ、`gone` である行はすべて消える。真なら、残るものもありうる。`types` は列の型、`m` は列の数、`order` は、列ごとの、新しい行での位置。書き込みは、NULL の配列を空の配列にするなど、どの表への書き込みとも同じである。 -/
def Remade (types : List SqlType) (m : Nat) (order : List Nat) (narrowed : Bool) (gone : Stored → Prop) (old new : List Stored) (after : List (List Value)) : Prop :=
  ∃ rows kept added left removed, writeAll types rows = some after ∧ rows.Perm (kept ++ added) ∧ old.Perm (left ++ removed) ∧ (∀ r ∈ removed, gone r) ∧
    (narrowed = false → ∀ r ∈ left, ¬ gone r) ∧ Each (RowAt (List.range m)) left kept ∧ Each (RowAt order) new added

/-- **The partition of an old row is one of a new row.**

意味: 古い行 `r` の分割が、新しい行 `new` のどれかの分割と等しいこと。分割は、`s` の位置の列の値から、`s` の仕方で決まる。`E` は新しい行の分割を求めた文の環境、`E'` は古い行の分割を求めた文の環境。
分割が NULL の行は、どの行とも同じ分割にない。 -/
def Swapping.Met (s : Swapping) (E E' : Core.Env) (new : List Stored) (r : Stored) : Prop :=
  ∃ a b, r s.place = some a ∧ s.slicing.value E' a = .ok b ∧ ∃ u ∈ new, SameSlice E s.slicing s.source b u

theorem Remade.congr {types : List SqlType} {m : Nat} {order : List Nat} {narrowed : Bool} {g g' : Stored → Prop} {old new : List Stored} {after : List (List Value)} (h : ∀ r, g r ↔ g' r)
    (hr : Remade types m order narrowed g old new after) : Remade types m order narrowed g' old new after := by
  rwa [show g = g' from funext fun r => propext (h r)] at hr

theorem writeElems_none {t : SqlType} : ∀ {xs ys : List (Option Core.Datum)}, Core.Datum.writeElems xs t = some ys → none ∉ xs
  | [], _, _ => by simp
  | none :: _, _, h => by simp [Core.Datum.writeElems] at h
  | some d :: xs, ys, h => by
    unfold Core.Datum.writeElems at h
    split at h
    · rename_i h2; simpa using writeElems_none h2
    · cases h

/-- What is stored holds the same partitions. -/
theorem holder_written {ts : List SqlType} (ht : arrayInStruct ts = true) {v u : Value} {vs : List Value} (hv : Holder v u) (hu : u = none ∨ ∃ xs, u = some (.arr xs) ∧ none ∉ xs)
    (h : Core.Row.write [v] ts = some vs) : ∃ v' u', vs = [v'] ∧ Holder v' u' ∧ ∀ b, HoldsSlice u' b ↔ HoldsSlice u b := by
  unfold arrayInStruct at ht
  split at ht
  rotate_left
  · cases ht
  rename_i n t
  rcases hv with rfl | ⟨rfl, rfl⟩
  · rcases hu with rfl | ⟨xs, rfl, hx⟩
    · simp [Core.Row.write, Core.Datum.writeFields, Core.Datum.write, Core.SqlType.writtenNull] at h
      subst h
      exact ⟨_, _, rfl, .inl rfl, fun b => by simp [HoldsSlice]⟩
    · rw [Core.Row.write_struct ht fun ys e => by cases e; exact hx] at h
      cases h
      exact ⟨_, _, rfl, .inl rfl, fun b => .rfl⟩
  · simp [Core.Row.write, Core.Datum.writeFields, Core.SqlType.writtenNull] at h
    subst h
    exact ⟨_, _, rfl, .inr ⟨rfl, rfl⟩, fun b => .rfl⟩

theorem script_joined {E : String → Option Bool} {S : Meaning → Tables} {b : List (Meaning × Command)} {res : State × Option Err} : ∀ {a : List (Meaning × Command)} {st m : State},
    Script.Ev E S st a (m, none) → Script.Ev E S m b res → Script.Ev E S st (a ++ b) res
  | [], _, _, h, h' => by cases h; exact h'
  | _ :: _, _, _, h, h' => by cases h with | next h1 h2 => exact .next h1 (script_joined h2 h')

/-- 意味: 意味 `M` が、宣言 `D` のもとで、環境が `E` の世界のものであること。`E` は、`K` の環境の 1 つである。 -/
def Meant (K : Core.Env → Prop) (D : Decls) (M : Meaning) (E : Core.Env) : Prop := K E ∧ ∃ w n, M = meaning D w n ∧ w.env = E

/-- Statements that spare a table leave what a name holds. -/
theorem spares_state {s : Swapping} {c : Command} (hc : s.spares c = true) {M : Meaning} {E : String → Option Bool} {T : Tables} {st st' : State}
    (h : Step.Ev M E T st c (.ok st')) : st'.lookup s.temp = st.lookup s.temp ∧ st'.lookup s.target = st.lookup s.target := by
  have look : ∀ {n : String} {ws : List String} {rs : List (Option (List (List Value)))}, n ∉ ws → (ws.zip rs ++ st).lookup n = st.lookup n := by
    intro n ws
    induction ws with
    | nil => intro rs _; rfl
    | cons a ws ih =>
      intro rs h
      cases rs with
      | nil => rfl
      | cons r rs =>
        simp only [List.mem_cons, not_or] at h
        rw [List.zip_cons_cons, List.cons_append, List.lookup_cons, show (n == a) = false by simpa using h.1]
        exact ih h.2
  have ne : ∀ {n a : String}, (a != n) = true → (n == a) = false := fun h => by
    rw [beq_eq_false_iff_ne]; exact fun e => by subst e; simp at h
  cases h with
  | run h1 h2 =>
    have : ∀ n ∈ c.writes, (n != s.target && n != s.temp) = true := by
      cases c with
      | drop => simp [Command.writes]
      | _ => exact List.all_eq_true.1 hc
    constructor
    · exact look fun hm => by have := this _ hm; simp at this
    · exact look fun hm => by have := this _ hm; simp at this
  | keep => exact ⟨rfl, rfl⟩
  | drop h1 =>
    have hc : (_ != s.target && _ != s.temp) = true := hc
    rw [Bool.and_eq_true] at hc
    rw [List.lookup_cons, List.lookup_cons, ne hc.1, ne hc.2]
    exact ⟨rfl, rfl⟩

theorem tables_of {T : Tables} {st st' : State} {n : String} (h : st'.lookup n = st.lookup n) : st'.tables T n = st.tables T n := by
  unfold State.tables; rw [h]

/-- The MERGE after the variable was set. -/
theorem merges_run (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {s : Swapping} {E : String → Option Bool} {S : Meaning → Tables} {fin : State} {v u : Value} (hu : Holder v u) :
    ∀ {cs : List (Meaning × Command)} {st : State}, s.merges (cs.map (·.2)) = true → (∀ c ∈ cs, ∃ E, Meant K D c.1 E) → st.lookup s.var = some (some [[v]]) →
      Script.Ev E S st cs (fin, none) → ∃ a M t d b st', cs = a ++ (M, .dml t d) :: b ∧ t.name = s.target ∧ Script.Ev E S st a (st, none) ∧
        Step.Ev M E (S M) st (.dml t d) (.ok st') ∧ Script.Ev E S st' b (fin, none) ∧ ∃ E', Meant K D M E' ∧
        ∃ old new after, st.tables (S M) s.target (.ok old) ∧ st.tables (S M) s.temp (.ok new) ∧ st'.lookup s.target = some (some after) ∧
          Remade t.types t.cols.length s.order s.narrowed (Struck E' s.slicing s.place u) old new after
  | [], _, h, _, _, _ => by cases h
  | (M, c) :: cs, st, h, hM, hv, hr => by
    cases hr with | @next _ _ _ stn _ _ h1 h2 =>
    have skip : s.merges (cs.map (·.2)) = true → stn = st → ∃ a M t d b st', cs = a ++ (M, .dml t d) :: b ∧ t.name = s.target ∧ Script.Ev E S st a (st, none) ∧
        Step.Ev M E (S M) st (.dml t d) (.ok st') ∧ Script.Ev E S st' b (fin, none) ∧ ∃ E', Meant K D M E' ∧
        ∃ old new after, st.tables (S M) s.target (.ok old) ∧ st.tables (S M) s.temp (.ok new) ∧ st'.lookup s.target = some (some after) ∧
          Remade t.types t.cols.length s.order s.narrowed (Struck E' s.slicing s.place u) old new after := fun hs e =>
      merges_run hD hu hs (fun c hc => hM c (List.mem_cons_of_mem _ hc)) hv (show Script.Ev E S st cs (fin, none) from e ▸ h2)
    cases c with
    | query b q =>
      have e : stn = st := by cases h1 with
        | run _ h => cases h; rfl
        | keep h => cases h
      obtain ⟨a, M', t, d, b', st', e', h3, h4, h5⟩ := skip h e
      exact ⟨(M, .query b q) :: a, M', t, d, b', st', by rw [e']; rfl, h3, .next (e ▸ h1) h4, h5⟩
    | assert q =>
      have e : stn = st := by cases h1 with
        | run _ h => cases h; rfl
        | keep h => cases h
      obtain ⟨a, M', t, d, b', st', e', h3, h4, h5⟩ := skip h e
      exact ⟨(M, .assert q) :: a, M', t, d, b', st', by rw [e']; rfl, h3, .next (e ▸ h1) h4, h5⟩
    | dml t d =>
      simp only [List.map_cons, Swapping.merges, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨_, hK, w, n, hw, rfl⟩ := hM _ List.mem_cons_self
      simp only at hw
      subst hw
      refine ⟨[], _, t, d, cs, _, rfl, h.1, .done, h1, h2, _, ⟨hK, w, n, rfl, rfl⟩, ?_⟩
      cases h1 with
      | keep h1 => cases h1
      | run _ h1 =>
        cases h1 with | @dml _ _ after h1 =>
        obtain ⟨res, h3, h4⟩ := h1
        cases res with
        | error => cases h4
        | ok rows =>
          have hT : ∀ l, st.tables (S (meaning D w n)) s.var (.ok l) → l = [store [v]] := fun l hl => by
            unfold State.tables at hl; rw [hv] at hl; cases hl; rfl
          obtain ⟨old, new, left, gone, kept, added, k1, k2, k3, k4⟩ := swaps_ev hD h.2 hT hu h3
          refine ⟨old, new, after, h.1 ▸ k1, k2, ?_, rows, kept, added, left, gone, ?_, k3, k4⟩
          · simp only [Command.writes, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append, h.1]
            exact List.lookup_cons_self
          · change _ = stored t.types rows at h4
            unfold stored at h4
            split at h4
            · rename_i e; cases h4; exact e
            · cases h4
    | _ => cases h

/-- The variable is given the partitions of the new rows, and the MERGE replaces them. -/
theorem gathers_run (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {s : Swapping} (hs : s.var ≠ s.temp ∧ s.var ≠ s.target) {E : String → Option Bool} {S : Meaning → Tables} {fin : State} :
    ∀ {cs : List (Meaning × Command)} {st : State}, s.gathers (cs.map (·.2)) = true → (∀ c ∈ cs, ∃ E, Meant K D c.1 E) →
      Script.Ev E S st cs (fin, none) → ∃ a M t d b st1 st2, cs = a ++ (M, .dml t d) :: b ∧ t.name = s.target ∧ Script.Ev E S st a (st1, none) ∧
        st1.lookup s.temp = st.lookup s.temp ∧ st1.lookup s.target = st.lookup s.target ∧
        Step.Ev M E (S M) st1 (.dml t d) (.ok st2) ∧ Script.Ev E S st2 b (fin, none) ∧ ∃ M1 E1 E2, (∃ q, (M1, .set [s.var] q) ∈ a) ∧ Meant K D M1 E1 ∧ Meant K D M E2 ∧
        ∃ new0 old new after, st1.tables (S M1) s.temp (.ok new0) ∧ st1.tables (S M) s.target (.ok old) ∧ st1.tables (S M) s.temp (.ok new) ∧ st2.lookup s.target = some (some after) ∧
          Remade t.types t.cols.length s.order s.narrowed (s.Met E1 E2 new0) old new after
  | [], _, h, _, _ => by cases h
  | (M, c) :: cs, st, h, hM, hr => by
    cases hr with | next h1 h2 =>
    have hM' : ∀ c ∈ cs, ∃ E, Meant K D c.1 E := fun c hc => hM c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, Swapping.gathers, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, h'⟩
    · split at h
      rotate_left
      · cases h
      rename_i p q
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := h
      obtain ⟨E1, hK, w, n, hw, hE⟩ := hM _ List.mem_cons_self
      simp only at hw
      subst hw
      have h1' := h1
      cases h1 with
      | keep h => cases h
      | run _ h1 =>
        cases h1 with | set h1 =>
        obtain ⟨res, h6, h7⟩ := h1
        cases res with
        | error => cases h7
        | ok rows =>
          obtain ⟨v, u, new0, rfl, k1, k2, k3, k4⟩ := collects_ev hD h3 h6
          change _ = stored q.types [[v]] at h7
          unfold stored writeAll at h7
          split at h7
          rotate_left
          · cases h7
          rename_i rows' e
          cases h7
          simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
          obtain ⟨vs, e1, _, rfl, e2⟩ := e
          cases e2
          obtain ⟨v', u', rfl, k5, k6⟩ := holder_written h4 k1 k3 e1
          have lk : ∀ n, n ≠ s.var → (((Command.set [s.var] q).writes.zip (([v'].map fun v => [[v]]).map some) ++ st : State)).lookup n = st.lookup n := fun n hn => by
            simp only [Command.writes, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append, List.lookup_cons]
            rw [show (n == s.var) = false by simpa using hn]
          obtain ⟨a, M', t, d, b, st', e, g1, g2, g3, g4, E2, g5, old, new, after, g6, g7, g8, g9⟩ := merges_run hD k5 h5 hM'
            (by simp only [Command.writes, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append]; exact List.lookup_cons_self) h2
          refine ⟨_ :: a, M', t, d, b, _, st', by rw [e]; rfl, g1, .next h1' g2, lk _ hs.1.symm, lk _ hs.2.symm, g3, g4, _, E1, E2, ⟨q, List.mem_cons_self⟩, ⟨hK, w, n, rfl, hE⟩, g5, new0, old, new, after, ?_, g6, g7, g8,
            g9.congr fun r => ?_⟩
          · rw [tables_of (lk _ hs.1.symm)]; exact k2
          · exact exists_congr fun a => exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => by rw [k6, k4, hE]
    · obtain ⟨p1, p2⟩ := spares_state h h1
      obtain ⟨a, M', t, d, b, st1, st2, e, g1, g2, g3, g4, g5, g6, M1, E1, E2, ⟨q, g7⟩, g8⟩ := gathers_run hD hs h' hM' h2
      exact ⟨_ :: a, M', t, d, b, st1, st2, by rw [e]; rfl, g1, .next h1 g2, g3.trans p1, g4.trans p2, g5, g6, M1, E1, E2, ⟨q, List.mem_cons_of_mem _ g7⟩, g8⟩

/-- **The statements replace exactly the partitions of the new rows.**

題名: 分割を置き換える文は、新しい行と同じ分割にある古い行だけを消し、新しい行をすべて加え、ほかの行を変えない

スクリプトが、新しい行のテーブルを問い合わせから作り、その分割を変数に集め、MERGE で置き換える文を含み、エラー無く終わったとする。新しい行 `new` は、そのテーブルの問い合わせの結果である。MERGE の直後の対象の行は、
テーブルを作る直前の対象の行のうち、分割がどの新しい行とも違うものと、すべての新しい行だけである（`Remade`、`Swapping.Met`）。分割が NULL の古い行は残る。
消す条件に利用者がほかの条件を加えていれば（`Swapping.narrowed`）、消えるのは新しい行と同じ分割の行だけであることまでを言い、それがすべて消えるとは言わない。

述べていないこと: MERGE の後の文が対象を変えること。分割の複製を 1 つずつ行うときの、途中の状態。範囲の外の整数を BigQuery が 1 つの分割にまとめること。式が分ける値と、テーブルの宣言の分割が同じであること。

変数:
* `s` — 対象、新しい行のテーブル、変数、分割の列の位置と、分割を決める仕方
* `cs` — 文と、それが使う関数の意味の並び
* `E`、`S` — スクリプトの前に、テーブルが在るかどうかと、その内容
* `st`、`fin` — スクリプトの最初と最後の状態 -/
theorem script_swaps (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {s : Swapping} (hs : (s.var ≠ s.temp ∧ s.var ≠ s.target) ∧ s.temp ≠ s.target) {E : String → Option Bool} {S : Meaning → Tables}
    {fin : State} : ∀ {cs : List (Meaning × Command)} {st : State}, s.stands (cs.map (·.2)) = true → (∀ c ∈ cs, ∃ E, Meant K D c.1 E) → Script.Ev E S st cs (fin, none) →
      ∃ a M0 p q b M t d c, ∃ st0 st1 st2 : State, ∃ new, cs = a ++ (M0, .create s.temp .replace p q) :: b ++ (M, .dml t d) :: c ∧ t.name = s.target ∧
        Script.Ev E S st a (st0, none) ∧ Put q.types (Stmt.Ev M0 (st0.tables (S M0)) q) (.ok new) ∧
        Script.Ev E S st ((a ++ (M0, .create s.temp .replace p q) :: b) ++ [(M, .dml t d)]) (st2, none) ∧ Script.Ev E S st2 c (fin, none) ∧ st1.lookup s.temp = some (some new) ∧
        ∃ M1 E1 E2, (∃ q, (M1, .set [s.var] q) ∈ b) ∧ Meant K D M1 E1 ∧ Meant K D M E2 ∧ ∃ old after, st0.tables (S M) s.target (.ok old) ∧ st2.lookup s.target = some (some after) ∧
          Remade t.types t.cols.length s.order s.narrowed (s.Met E1 E2 (new.map store)) old (new.map store) after
  | [], _, h, _, _ => by cases h
  | (M, c) :: cs, st, h, hM, hr => by
    cases hr with | next h1 h2 =>
    have hM' : ∀ c ∈ cs, ∃ E, Meant K D c.1 E := fun c hc => hM c (List.mem_cons_of_mem _ hc)
    simp only [List.map_cons, Swapping.stands, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      rotate_left
      · cases h
      rename_i n p q
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨a, M', t, d, b, st1, st2, e, g1, g2, g3, g4, g5, g6, M1, E1, E2, g7, g8, g9, new0, old, new, after, k1, k2, k3, k4, k5⟩ := gathers_run hD hs.1 h hM' h2
      have h1' := h1
      cases h1 with
      | keep h => cases h
      | run _ h1 =>
        cases h1 with | create h1 =>
        rename_i rows
        have l1 : (((Command.create s.temp .replace p q).writes.zip ([rows].map some) ++ st : State)).lookup s.temp = some (some rows) := List.lookup_cons_self
        have l2 : (((Command.create s.temp .replace p q).writes.zip ([rows].map some) ++ st : State)).lookup s.target = st.lookup s.target := by
          show List.lookup s.target ((s.temp, some rows) :: st) = _
          rw [List.lookup_cons, show (s.target == s.temp) = false by simpa using hs.2.symm]
        have own : ∀ {T l}, st1.tables T s.temp (.ok l) → l = rows.map store := fun hl => by
          unfold State.tables at hl; rw [g3, l1] at hl; cases hl; rfl
        cases own k1
        cases own k3
        refine ⟨[], M, p, q, a, M', t, d, b, st, st1, st2, rows, by rw [e]; rfl, g1, .done, h1, ?_, g6, g3.trans l1, M1, E1, E2, g7, g8, g9, old, after, ?_, k4, k5⟩
        · exact .next h1' (script_joined g2 (.next g5 .done))
        · rw [← tables_of (g4.trans l2)]; exact k2
    · obtain ⟨a, M0, p, q, b, M', t, d, c', st0, st1, st2, new, e, g1, g2, g3, g4, g5⟩ := script_swaps hD hs h hM' h2
      exact ⟨_ :: a, M0, p, q, b, M', t, d, c', st0, st1, st2, new, by rw [e]; rfl, g1, .next h1 g2, g3, .next h1 g4, g5⟩

/-- **The script replaces exactly the partitions of its new rows.**

意味: 成功して終わったスクリプト `cs` が、次のとおりであること。新しい行のテーブルを問い合わせから作る文があり、それが作った行 `new` は、問い合わせの結果を書き込んだものである。その後に、対象を変える文が 1 つあり、
その直後の対象の行は、作る文の直前の対象の行のうち、分割がどの新しい行とも違うものと、すべての新しい行だけである（`Remade`、`Swapping.Met`。消す条件に利用者の条件が加わっていれば、新しい行と同じ分割の行も残りうる）。`X` は、分割を求める環境、`fin` は、終わりの状態。 -/
def Swapping.Replaces (s : Swapping) (X : Core.Env) (E : String → Option Bool) (S : Meaning → Tables) (st : State) (cs : List (Meaning × Command)) (fin : State) : Prop :=
  ∃ a M0 p q b M t d c, ∃ st0 st2 : State, ∃ new, cs = a ++ (M0, .create s.temp .replace p q) :: b ++ (M, .dml t d) :: c ∧ t.name = s.target ∧
    Script.Ev E S st a (st0, none) ∧ Put q.types (Stmt.Ev M0 (st0.tables (S M0)) q) (.ok new) ∧
    Script.Ev E S st ((a ++ (M0, .create s.temp .replace p q) :: b) ++ [(M, .dml t d)]) (st2, none) ∧ Script.Ev E S st2 c (fin, none) ∧
    ∃ old after, st0.tables (S M) s.target (.ok old) ∧ st2.lookup s.target = some (some after) ∧
      Remade t.types t.cols.length s.order s.narrowed (s.Met X X (new.map store)) old (new.map store) after

/-- 補助定理: 分割の値が、どの文の環境でも同じなら、`script_swaps` の 2 つの環境は 1 つでよい。 -/
theorem script_replaces (hD : ∀ e ∈ D.externs, e.name ∉ swapNames) {s : Swapping} (hs : (s.var ≠ s.temp ∧ s.var ≠ s.target) ∧ s.temp ≠ s.target) {X : Core.Env}
    (hX : ∀ E, K E → ∀ v, s.slicing.value E v = s.slicing.value X v) {E : String → Option Bool} {S : Meaning → Tables} {fin : State} {cs : List (Meaning × Command)} {st : State}
    (h : s.stands (cs.map (·.2)) = true) (hM : ∀ c ∈ cs, ∃ E, Meant K D c.1 E) (hr : Script.Ev E S st cs (fin, none)) : s.Replaces X E S st cs fin := by
  obtain ⟨a, M0, p, q, b, M, t, d, c, st0, st1, st2, new, h1, h2, h3, h4, h5, h6, -, M1, E1, E2, -, ⟨k1, -⟩, ⟨k2, -⟩, old, after, h7, h8, h9⟩ := script_swaps hD hs h hM hr
  refine ⟨a, M0, p, q, b, M, t, d, c, st0, st2, new, h1, h2, h3, h4, h5, h6, old, after, h7, h8, h9.congr fun r => ?_⟩
  simp only [Swapping.Met, SameSlice, hX _ k1, hX _ k2]

end Flowtract.GoogleSql.Tree

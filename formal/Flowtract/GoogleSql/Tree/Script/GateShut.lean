import Flowtract.GoogleSql.Tree.Script.GateOpen
import Flowtract.GoogleSql.Tree.Script.Fading

/-!
# Flowtract.GoogleSql.Tree.Script.GateShut — what a gated source delivers

`Scan.shut_ev`: where the flag is not TRUE, a source whose rows are stopped where they come from (`Flag.shut`) permits the outcome without rows, whatever
its expressions would do on a row. So the run in which the statement is not run is among the permitted ones.

`Flag.renamed`: where the flag is TRUE, every outcome of the source as written stays permitted.

`Scan.shuts` says for which sources this holds; the reader refuses the others.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Build

/-! ## Which sources -/

/-- 意味: LIMIT か OFFSET の数が、無いか、0 以上の定数であること。 -/
def countable : Option Expr → Bool
  | none => true
  | some (.lit _ (.int k) _ _) => decide (0 ≤ k)
  | some _ => false

/-- 意味: 行が無いときにも値のある集約の呼び出しであること。`q` は、行が無いときに値のある関数と型。 -/
def Agg.starts (q : Fn → Ty → Bool) : Agg → Bool
  | .mk f t _ _ n hv _ l => q f t && countable l && (n != "RESPECT_NULLS" || f.respectsNulls) && hv.all ["MAX", "MIN", "WHERE"].contains

section
variable (p : Head → String → String → List Nat → Bool) (q : Fn → Ty → Bool)

mutual
/-- 意味: 行の生まれる所のどこからも行が来なければ、エラーにならずに 0 行になる問い合わせであること。`p` は、読めるテーブルの走査。`q` は、行が無いときにも値のある
集約関数。`ns` は、そこで見えている WITH の名前。テーブル関数を呼ぶ問い合わせと、キーの無い PIVOT は、含めない。 -/
def Scan.shuts (ns : List String) : Scan → Bool
  | .singleRow _ => true
  | .table h n a is => p h n a is
  | .filter _ i _ | .project _ _ i | .analytic _ i _ | .orderBy _ i _ | .sample _ i .. => i.shuts ns
  | .join _ k l r _ _ => ["INNER", "LEFT", "RIGHT", "FULL"].contains k && l.shuts ns && r.shuts ns
  | .aggregate _ i ks as => i.shuts ns && (!ks.isEmpty || as.all (·.2.starts q))
  | .grouping _ _ _ _ _ _ b | .keyed _ _ b => b.shuts ns
  | .setOp _ k is => (["UNION_ALL", "UNION_DISTINCT"].contains k || ["INTERSECT_DISTINCT", "EXCEPT_DISTINCT"].contains k && !is.isEmpty) && Scan.sidesShut ns is
  | .array _ none as es _ _ _ => as.length == 1 && es.length == 1
  | .array _ (some i) as es _ _ _ => as.length == 1 && es.length == 1 && i.shuts ns
  | .withs _ es s => Scan.entriesShut ns es && s.shuts (es.foldl (fun ns e => e.1 :: ns) ns)
  | .withRef _ n => ns.contains n
  | .recursive _ b _ => Scan.sidesShut ns b
  | .recursiveRef _ | .tvf .. => false
  | .limit _ i c d => countable c && countable d && i.shuts ns
  | .pivot _ i ks calls t vs cs => !ks.isEmpty && (pivotAggs calls t vs cs).isSome && i.shuts ns
  | .unpivot _ i vs _ ls as _ _ => (ls.mapM litOf?).isSome && ls.length == as.length && as.all (·.length == vs.length) && i.shuts ns
def Scan.sidesShut (ns : List String) : List (Scan × List Col) → Bool
  | [] => true
  | (s, _) :: is => s.shuts ns && Scan.sidesShut ns is
def Scan.entriesShut (ns : List String) : List (String × Scan) → Bool
  | [] => true
  | (n, s) :: es => s.shuts ns && Scan.entriesShut (n :: ns) es
end

end

/-! ## One gated scan -/

variable {M : Meaning} {x : Ctx} {o : Asn} {f : Flag} {v : Value} {b : ColId}

theorem Flag.shut_over (s : Scan) : (f.shut b).over s = if s.alone then f.only b s else s := rfl

theorem Flag.only_ok (h : f.Holds x v) {s : Scan} {l l' : List Asn} (hs : Scan.Ev M x o s (.ok l)) (hl : l' = if v = some (.bool true) then l.map (Asn.only s.head.ids) else []) :
    Scan.Ev M x o (f.only b s) (.ok l') := by
  have h1 : Each (fun r u => Expr.Ev M x o r (f.read b) (.ok u)) l (l.map fun _ => v) :=
    each_imp (fun _ _ _ _ h2 => (Flag.read_is h _).2 (by rw [h2])) (each_eq.2 rfl)
  refine .filter hs (keep_ok.2 ⟨_, h1, rfl⟩) (Fading.delivered_eq ?_)
  have h2 := held_map (f := id) (w := fun _ => v) (ps := l)
  simp only [List.map_id] at h2
  rw [hl, h2]
  split <;> rename_i hv
  · rw [List.filter_eq_self.2 fun _ _ => by simp [hv]]
  · simp [hv]

theorem Flag.only_shut (h : f.Holds x v) (hv : v ≠ some (.bool true)) {s : Scan} (hs : ∃ l, Scan.Ev M x o s (.ok l)) : Scan.Ev M x o (f.only b s) (.ok []) := by
  obtain ⟨l, hs⟩ := hs
  exact Flag.only_ok h hs (by rw [ite_eq_right hv])

theorem Flag.only_open (h : f.Holds x (some (.bool true))) {s : Scan} {res} (ht : Tidy s res) (hs : Scan.Ev M x o s res) : Scan.Ev M x o (f.only b s) res := by
  cases res with
  | error e => exact .input (by simp [Flag.only, Scan.inputs]) hs
  | ok l =>
    refine Flag.only_ok h hs ?_
    rw [ite_eq_left rfl]
    exact ((List.map_congr_left (ht l rfl)).trans (List.map_id' l)).symm

theorem empty_tidy {h : Head} : Tidy (.singleRow h) (.ok [Asn.empty]) := fun _ h r hr => by
  cases h; rw [List.mem_singleton.1 hr]; funext i; simp [Asn.only, Asn.empty]

theorem table_tidy {h : Head} {n a is res} (hr : Scan.Ev M x o (.table h n a is) res) : Tidy (.table h n a is) res := by
  intro l hl r hm
  subst hl
  cases hr with
  | table _ _ h3 =>
    obtain ⟨vs, _, rfl⟩ := List.mem_map.1 (h3.mem_iff.1 hm)
    exact Fading.only_of vs

/-! ## The flag is TRUE -/

/-- 意味: 変数が TRUE である所では、行の生まれる所に条件を付けても、付ける前に許される結果は、どれも許されること。 -/
theorem Flag.renamed (h : f.Holds x (some (.bool true))) (hx : x.withs = []) (hw : f.table ≠ Core.workName) {p : String → Bool} :
    Ctx.Renamed M p (f.shut b) x x := by
  obtain ⟨T, w⟩ := x
  cases hx
  have hb : ∀ r v, f.Holds (.mk (T.working r) v) (some (.bool true)) := fun r v => ⟨h.type, fun s => by
    cases r with
    | none => exact h.rows s
    | some rows => show (if _ then _ else _) ↔ _; rw [ite_eq_right hw]; exact h.rows s⟩
  refine .mk (fun _ => .mk T []) (fun _ => id) (fun r _ _ _ _ _ v v' _ _ hr => ?_) (fun r v _ s _ ht hs => ?_) (fun r v _ => ?_)
    (fun _ _ _ _ h => by simp at h) (fun _ _ _ _ h => by simp at h)
  · refine Flag.only_open (hb r v') (table_tidy hr) ?_
    cases hr with
    | table h1 h2 h3 => exact .table h1 h2 h3
    | tableErr h1 => exact .tableErr h1
    | input hm _ => cases hm
  · show Scan.Ev M _ _ (if s.alone then _ else _) _
    split
    · exact Flag.only_open (hb r v) ht hs
    · exact hs
  · exact .some (Flag.only_open (hb r v) empty_tidy .singleRow)

/-! ## The flag is not TRUE -/

/-- 意味: `ns` の名前のどれも、そこで見える WITH の問い合わせで、0 行の結果が許されること。 -/
def Rowless (M : Meaning) (x : Ctx) (ns : List String) : Prop :=
  ∀ n ∈ ns, ∃ s o' x', x.withs.lookup n = some (s, o', x') ∧ Scan.Ev M x' o' s (.ok [])

theorem Rowless.add {ns : List String} (h : Rowless M x ns) {n : String} {s : Scan} (hs : Scan.Ev M x o s (.ok [])) : Rowless M (x.add n s o) (n :: ns) := by
  intro m hm
  show ∃ s' o' x', List.lookup m ((n, s, o, x) :: x.withs) = _ ∧ _
  rw [List.lookup_cons]
  by_cases he : m = n
  · subst he; exact ⟨s, o, x, by simp, hs⟩
  · rw [show (m == n) = false by simpa using he]
    exact h m ((List.mem_cons.1 hm).resolve_left he)

theorem count_known {c : Option Expr} (h : countable c = true) : ∃ n, CountOf c n := by
  unfold countable at h
  split at h
  · exact ⟨none, rfl⟩
  · exact ⟨_, of_decide_eq_true h, rfl⟩
  · cases h

theorem aggs_start {x : Ctx} {o : Asn} {q : Fn → Ty → Bool} (hq : ∀ f t, q f t = true → ∃ v, M.agg f t [] (.ok v)) {σ : Swap} : ∀ {as : List (Col × Agg)}, as.all (·.2.starts q) = true →
    ∃ vs, Aggs.Ev M x o (Agg.columns σ as) [] (.ok vs)
  | [], _ => ⟨[], by simp only [Agg.columns]; exact .nil⟩
  | (c, .mk f t es d n hv is l) :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨vs, h3⟩ := aggs_start hq (x := x) (o := o) (σ := σ) h2
    simp only [Agg.starts, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h1
    obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h1
    obtain ⟨w, h8⟩ := hq f t h4
    obtain ⟨m, h9⟩ := count_known h5
    refine ⟨w :: vs, ?_⟩
    simp only [Agg.columns, Agg.rename]
    refine .cons (.mk .nil (.inl ⟨[], ⟨[], m, h9, fun e => h6.resolve_left (fun h => h e), fun k hk => ?_, .inl (.refl _), .nil, ?_⟩, h8⟩)) h3
    · subst hk; simpa using h7
    · have e1 : chosenRows hv (es.length - is.length - hv.toList.length) [] = [] := by unfold chosenRows; split <;> simp
      have e2 : ∀ s, withoutNulls s [] = [] := fun s => by unfold withoutNulls; split <;> rfl
      have e3 : once d [] = [] := by unfold once; split <;> rfl
      simp only [renames_length, e1, List.map_nil, e2, e3, List.take_nil]
      cases m <;> rfl

/-- 意味: 変数 `f` の値 `v` が TRUE でなく、`p` の走査のどれもがテーブルを読め、`q` の集約関数のどれもが、行が無いときに値を持つこと。 -/
structure Flag.Closed (M : Meaning) (T : Tables) (f : Flag) (v : Value) (p : Head → String → String → List Nat → Bool) (q : Fn → Ty → Bool) : Prop where
  holds : ∀ w, f.Holds (.mk T w) v
  no : v ≠ some (.bool true)
  reads : ∀ h n a is, p h n a is = true → ∀ w o, ∃ l, Scan.Ev M (.mk T w) o (.table h n a is) (.ok l)
  starts : ∀ f t, q f t = true → ∃ v, M.agg f t [] (.ok v)

variable {T : Tables} {p : Head → String → String → List Nat → Bool} {q : Fn → Ty → Bool}

mutual
/-- 題名: 変数が TRUE でない所では、行の生まれる所に条件を付けた問い合わせに、エラーでない 0 行の結果が許される

変数:
* `M` — 関数の意味
* `T` — テーブルの内容
* `f` — 文を実行するかどうかを決める変数
* `v` — その値
* `p` — 読めるテーブルの走査
* `q` — 行が無いときにも値のある集約関数
* `s` — 書かれた問い合わせ
* `w` — 見えている WITH の問い合わせ
* `o` — 外側の行
* `ns` — 見えている WITH の名前 -/
theorem Scan.shut_ev (H : f.Closed M T v p q) (s : Scan) {w o ns} (hn : Rowless M (.mk T w) ns) (h : s.shuts p q ns = true) :
    Scan.Ev M (.mk T w) o (s.rename (f.shut b)) (.ok []) := by
  match s with
  | .singleRow _ => simp only [Scan.rename]; exact Flag.only_shut (H.holds _) H.no ⟨_, .singleRow⟩
  | .table h1 n a is => simp only [Scan.rename]; exact Flag.only_shut (H.holds _) H.no (H.reads _ _ _ _ (by simpa only [Scan.shuts] using h) _ _)
  | .filter _ i _ =>
    simp only [Scan.shuts] at h; simp only [Scan.rename]
    exact .filter (Scan.shut_ev H i hn h) .nil (Fading.delivered_eq rfl)
  | .project _ _ i =>
    simp only [Scan.shuts] at h; simp only [Scan.rename]
    exact .project (Scan.shut_ev H i hn h) .nil (Fading.delivered_eq rfl)
  | .analytic _ i gs =>
    simp only [Scan.shuts] at h; simp only [Scan.rename]
    refine .analytic (Scan.shut_ev H i hn h) (k := []) ?_ (Fading.delivered_eq rfl)
    generalize List.flatMap WinGroup.flat _ = ws
    induction ws with
    | nil => exact .nil
    | cons c ws ih => exact .cons (parts := []) ⟨.refl _, by simp, .nil⟩ .nil ih
  | .orderBy _ i is =>
    simp only [Scan.shuts] at h; simp only [Scan.rename]
    exact .orderBy (Scan.shut_ev H i hn h) (k := []) ⟨.refl _, .nil⟩ (Fading.delivered_eq rfl)
  | .sample _ i _ _ _ =>
    simp only [Scan.shuts] at h; simp only [Scan.rename]
    exact .sample (Scan.shut_ev H i hn h) (.refl _) (Fading.delivered_eq rfl)
  | .join _ k l r on u =>
    simp only [Scan.shuts, Bool.and_eq_true, List.contains_iff_mem] at h
    have h1 := Scan.shut_ev H l (o := o) hn h.1.2
    have h2 := Scan.shut_ev H r (o := o) hn h.2
    cases on <;> simp only [Scan.rename] <;> exact .join h.1.1 h1 h2 .nil (Fading.delivered_eq (by simp))
  | .aggregate h1 i ks as =>
    simp only [Scan.shuts, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    have h2 := Scan.shut_ev H i (o := o) hn h.1
    simp only [Scan.rename]
    cases ks with
    | nil =>
      obtain ⟨vs, h3⟩ := aggs_start H.starts (x := .mk T w) (o := o) (σ := f.shut b) (h.2.resolve_left (fun h => h rfl))
      exact Flag.only_shut (H.holds _) H.no ⟨_, .aggregate h2 .nil (ks := [[]]) (by simp [Expr.columns]) (.cons (by simpa using h3) .nil) (Fading.delivered_eq rfl)⟩
    | cons k ks =>
      obtain ⟨c, e⟩ := k
      simp only [Flag.shut_over, Expr.columns, Scan.alone, Bool.false_eq_true, ite_false]
      exact .aggregate h2 .nil (ks := []) (by simp) .nil (Fading.delivered_eq rfl)
  | .grouping _ _ _ _ _ _ s =>
    simp only [Scan.shuts] at h; simp only [Scan.rename]
    exact .grouping (Scan.shut_ev H s hn h) (by split <;> simp)
  | .keyed _ _ s =>
    simp only [Scan.shuts] at h; simp only [Scan.rename]
    exact .keyed (Scan.shut_ev H s hn h) (by split <;> simp)
  | .setOp h1 k is =>
    simp only [Scan.shuts, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨h2, h3⟩ := Scan.sides_shut H is (o := o) hn h.2
    simp only [Scan.rename]
    rcases h.1 with (rfl | rfl) | ⟨hk, hi⟩
    · exact .unionAll h2 (.refl _)
    · exact .unionDistinct (ds := []) h2 .nil (by simp)
    · have h4 := Scan.Ev.setRows (M := M) (x := .mk T w) (o := o) (h := h1) (k := k) (is := Scan.sides (f.shut b) is)
        (vss := List.replicate (Scan.sides (f.shut b) is).length []) (ds := []) (by simp) (fun j i vs h5 h6 => by
          rw [List.getElem?_replicate] at h6
          split at h6
          · cases h6; exact h3 i (List.mem_of_getElem? h5)
          · cases h6) (by
          cases is with
          | nil => simp at hi
          | cons i is =>
            obtain ⟨s, c⟩ := i
            simp only [Scan.sides, List.length_cons, List.replicate_succ]
            rcases hk with rfl | rfl <;> exact ⟨.nil, by simp⟩)
      exact h4
  | .array _ none as es _ on _ =>
    simp only [Scan.shuts, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h.1
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h.2
    have h1 : InputOf.Ev M (.mk T w) o (f.shut b).lone (.ok []) := .some (Flag.only_shut (H.holds _) H.no ⟨_, .singleRow⟩)
    cases on <;> simp only [Scan.rename, Expr.renames] <;> exact .array h1 .nil (Fading.delivered_eq rfl)
  | .array _ (some i) as es _ on _ =>
    simp only [Scan.shuts, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h.1.1
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h.1.2
    have h1 := Scan.shut_ev H i (o := o) hn h.2
    cases on <;> simp only [Scan.rename, Expr.renames] <;> exact .array (.some h1) .nil (Fading.delivered_eq rfl)
  | .withs _ es s =>
    simp only [Scan.shuts, Bool.and_eq_true] at h
    simp only [Scan.rename]
    obtain ⟨w', h1, h2⟩ := Scan.entries_shut H es (o := o) hn h.1
    exact .withs (h1 ▸ Scan.shut_ev H s h2 h.2) (by split <;> simp)
  | .withRef _ n =>
    simp only [Scan.shuts, List.contains_iff_mem] at h
    obtain ⟨_, _, _, h1, h2⟩ := hn n h
    simp only [Scan.rename]
    exact .withRef h1 h2 (vs := []) (by simp) (.refl _)
  | .recursive _ s _ =>
    simp only [Scan.shuts] at h; simp only [Scan.rename]
    exact .recursive (Scan.sides_shut H s hn h).1 .done (.refl _)
  | .recursiveRef _ | .tvf .. => simp only [Scan.shuts, Bool.false_eq_true] at h
  | .limit _ i c d =>
    simp only [Scan.shuts, Bool.and_eq_true] at h
    obtain ⟨n, h1⟩ := count_known h.1.1
    obtain ⟨m, h2⟩ := count_known h.1.2
    simp only [Scan.rename]
    exact .limit (Scan.shut_ev H i hn h.2) h1 h2 (Fading.delivered_eq (by cases n <;> simp))
  | .pivot h1 i ks calls t vs cs =>
    simp only [Scan.shuts, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, Option.isSome_iff_exists] at h
    obtain ⟨as, h2⟩ := h.1.2
    have h3 := Scan.shut_ev H i (o := o) hn h.2
    simp only [Scan.rename]
    refine .pivot (by rw [pivotAggs_rename, h2]; rfl) (.aggregate h3 .nil (ks := []) ?_ .nil (Fading.delivered_eq rfl))
    rw [ite_eq_right fun e => h.1.1 (columns_nil.1 e)]
    simp
  | .unpivot _ i vs c ls as ps n =>
    simp only [Scan.shuts, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨l, h2⟩ := h.1.1.1
    have h3 := Scan.shut_ev H i (o := o) hn h.2
    simp only [Scan.rename]
    exact .unpivot (by rw [lits_rename]; exact h2) (by rw [renames_length]; exact h.1.1.2) h.1.2 (.project (k := []) h3 .nil (Fading.delivered_eq rfl))
      (rows := []) (by simp) (Fading.delivered_eq rfl)
theorem Scan.sides_shut (H : f.Closed M T v p q) (is : List (Scan × List Col)) {w o ns} (hn : Rowless M (.mk T w) ns) (h : Scan.sidesShut p q ns is = true) :
    Inputs.Ev M (.mk T w) o (Scan.sides (f.shut b) is) (.ok []) ∧ ∀ i ∈ Scan.sides (f.shut b) is, Inputs.Ev M (.mk T w) o [i] (.ok []) := by
  match is with
  | [] => simp only [Scan.sides]; exact ⟨.nil, by simp⟩
  | (s, cs) :: is =>
    simp only [Scan.sidesShut, Bool.and_eq_true] at h
    have h1 := Scan.shut_ev H s (o := o) hn h.1
    obtain ⟨h2, h3⟩ := Scan.sides_shut H is (o := o) hn h.2
    simp only [Scan.sides]
    refine ⟨.cons (vs := []) h1 (by simp) h2, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact .cons (vs := []) h1 (by simp) .nil
    · exact h3 i hi
theorem Scan.entries_shut (H : f.Closed M T v p q) (es : List (String × Scan)) {w o ns} (hn : Rowless M (.mk T w) ns) (h : Scan.entriesShut p q ns es = true) :
    ∃ w', (Ctx.mk T w).addAll o (Scan.entries (f.shut b) es) = .mk T w' ∧ Rowless M (.mk T w') (es.foldl (fun ns e => e.1 :: ns) ns) := by
  match es with
  | [] => simp only [Scan.entries]; exact ⟨w, rfl, hn⟩
  | (n, s) :: es =>
    simp only [Scan.entriesShut, Bool.and_eq_true] at h
    simp only [Scan.entries]
    exact Scan.entries_shut H es (hn.add (Scan.shut_ev H s hn h.1)) h.2
end

/-! ## The statement -/

/-- 意味: 行を変える文の読む走査が、どれも、行が来なければ 0 行になる問い合わせであること。 -/
def Dml.shuts (p : Head → String → String → List Nat → Bool) (q : Fn → Ty → Bool) : Dml → Bool
  | .insert src => src.all (·.1.shuts p q [])
  | .merge s _ _ => s.shuts p q []
  | .update .. | .delete _ | .truncate => true

variable {t : Target}

theorem chosen_zeros {r : Asn} : ∀ {cs : List (Nat × Clause)}, (∀ c ∈ cs, Expr.Ev M x .empty r c.2.cond (.ok (some (.bool false)))) → Chosen.Ev M x r cs (.ok 0)
  | [], _ => .nil
  | _ :: _, h => .miss (h _ List.mem_cons_self) (by simp) (chosen_zeros fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem each_all {α β : Type} {P : α → β → Prop} {u : β} : ∀ {l : List α}, (∀ a ∈ l, P a u) → Each P l (l.map fun _ => u)
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, each_all fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem gated_no (h : f.Holds x v) (hv : v ≠ some (.bool true)) {r : Asn} {c : Expr} : Expr.Ev M x .empty r (ifE boolT (f.read b) c no) (.ok (some (.bool false))) := by
  rw [if_known (Flag.read_is h), ite_eq_right hv]
  exact .inl ((is_no _).2 rfl)

theorem delete_rests {ts : List Asn} {old} (ht : Scan.Ev M x .empty t.scan (.ok ts)) (ho : Each (fun r v => r.vals t.ids = some v) ts old) {c : Expr} {u : Value}
    (hu : u ≠ some (.bool true)) (hc : ∀ r, Expr.Ev M x .empty r c (.ok u)) : Dml.Ev M x t (.delete c) (.ok old) := by
  refine .delete ht (each_all (u := u) fun r _ => hc r) ?_ (.refl _)
  have h1 : (ts.zip (ts.map fun _ => u)).filter (fun p => decide (p.2 ≠ some (.bool true))) = ts.zip (ts.map fun _ => u) :=
    List.filter_eq_self.2 fun p hp => by
      obtain ⟨_, _, h2⟩ := List.mem_map.1 (List.of_mem_zip hp).2
      exact decide_eq_true (h2 ▸ hu)
  rw [h1, List.map_fst_zip (by simp)]
  exact ho

/-- The rows a statement leaves are a table: their order is free. -/
theorem Dml.Ev.perm {d : Dml} {a b} (h : Dml.Ev M x t d (.ok a)) (hp : b.Perm a) : Dml.Ev M x t d (.ok b) := by
  cases h with
  | insert h1 h2 h3 h4 h5 => exact .insert h1 h2 h3 h4 (hp.trans h5)
  | update h1 h2 h3 h4 h5 => exact .update h1 h2 h3 h4 (hp.trans h5)
  | delete h1 h2 h3 h4 => exact .delete h1 h2 h3 (hp.trans h4)
  | truncate => rw [hp.eq_nil]; exact .truncate
  | merge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .merge h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (hp.trans h11)

theorem merge_rests (h : f.Holds x v) (hv : v ≠ some (.bool true)) {ts : List Asn} {old} (ht : Scan.Ev M x .empty t.scan (.ok ts))
    (ho : Each (fun r v => r.vals t.ids = some v) ts old) (hz : Core.InInt64 ts.length) {s : Scan} {on : Expr} {cs : List Clause}
    (hs : ∃ l, Scan.Ev M x .empty s (.ok l)) : Dml.Ev M x t (mergeUnder t f s on cs) (.ok old) := by
  obtain ⟨l, hs⟩ := hs
  unfold mergeUnder
  generalize above ((Dml.merge s on cs).ids t) = b
  have h1 : Source M x (s.under b f) [] := ⟨[], (under_ok h).2 ⟨l, hs, by rw [ite_eq_right hv]⟩, rfl⟩
  have hits : Each (fun r bs => OnEach.Ev M x .empty (some (Expr.under (Build.at_ (f.at b)) on)) r [] (.ok bs)) ts (ts.map fun _ => []) := each_all fun _ _ => .nil
  have hside : ∀ j ∈ joined t.scan.head (s.under b f).head ts.zipIdx [] (ts.map fun _ => []), j.side = .target := by
    intro j hj
    simp only [joined, List.zipIdx_nil, List.filter_nil, List.map_nil, List.append_nil, List.mem_flatMap, List.zip_nil_left] at hj
    obtain ⟨a, _, hj⟩ := hj
    split at hj
    · cases hj
    · rw [List.mem_singleton.1 hj]
  generalize hjs : joined t.scan.head (s.under b f).head ts.zipIdx [] (ts.map fun _ => []) = js at hside
  have hzip : ∀ q ∈ js.zip (js.map fun _ => 0), q.2 = 0 := fun q hq => by
    obtain ⟨_, _, h2⟩ := List.mem_map.1 (List.of_mem_zip hq).2; exact h2.symm
  have hnil : ∀ {l : List (Joined Nat × Nat)}, (l.map fun _ => (none : Option (List Value))).filterMap id = [] := by
    intro l; induction l <;> simp_all
  refine .merge ht hz h1 hits hjs.symm (ns := js.map fun _ => 0) (each_all fun j hj => ?_) (ws := (js.zip (js.map fun _ => 0)).map fun _ => none) (each_all fun q hq => ?_)
    ?_ ?_ (old := old) ?_ ?_
  · refine chosen_zeros fun c hc => ?_
    obtain ⟨d, _, h3, h4⟩ := clausesFor_under hc
    rw [hside j hj] at h3
    rw [h4]
    simp only [Clause.under, h3]
    exact gated_no h hv
  · rw [Wrote, hzip q hq, written_zero]
  · rintro ⟨_, ⟨q, hq, _, h2⟩, _⟩
    rw [hzip q hq, written_zero] at h2; cases h2
  · simp [hnil]
  · unfold untouched
    rw [List.filter_eq_self.2 fun t _ => List.all_eq_true.2 fun q hq => decide_eq_true fun _ => hzip q hq]
    simpa using ho
  · rw [hnil, List.append_nil]

/-- 意味: 変数が TRUE でなく、文の読むソースのどれにも許される結果があれば、テーブルの行がそのまま残る結果が許されること。 -/
theorem Dml.under_rests (h : f.Holds x v) (hv : v ≠ some (.bool true)) {d : Dml} (hs : ∀ s ∈ d.sources, ∃ l, Scan.Ev M x .empty s (.ok l)) {ts : List Asn} {old}
    (ht : Scan.Ev M x .empty t.scan (.ok ts)) (ho : Each (fun r v => r.vals t.ids = some v) ts old) (hz : (∃ s on cs, d = .merge s on cs) ∨ (∃ c ss, d = .update c ss) → Core.InInt64 ts.length) :
    Dml.Ev M x t (d.under t f) (.ok old) := by
  cases d with
  | insert src =>
    refine .insert ht ho (new := []) ?_ (by simp) (by simp)
    generalize above _ = c
    clear hz
    induction src with
    | nil => exact .nil
    | cons s src ih =>
      obtain ⟨l, h1⟩ := hs s.1 (List.mem_map_of_mem List.mem_cons_self)
      exact .cons (l := []) (new := []) ((under_ok h).2 ⟨l, h1, by rw [ite_eq_right hv]⟩) trivial
        (ih fun s hm => hs s (List.mem_cons_of_mem _ hm))
  | update c sets => exact merge_rests h hv ht ho (hz (.inr ⟨_, _, rfl⟩)) ⟨_, .singleRow⟩
  | delete c => exact delete_rests ht ho (by simp) fun _ => gated_no h hv
  | truncate => exact delete_rests ht ho hv fun _ => (Flag.read_is h _).2 rfl
  | merge s on cs => exact merge_rests h hv ht ho (hz (.inl ⟨_, _, _, rfl⟩)) (hs s List.mem_cons_self)

/-- 題名: 実行しない分岐の、行を変える文では、テーブルの行がそのまま残る結果が、いつも許される

意味: だから、文の読むものがどんなエラーになりうるときにも、分岐を実行しない回の結果は、許される結果の中にある。

変数:
* `M` — 関数の意味
* `T` — テーブルの内容
* `f` — 文を実行するかどうかを決める変数
* `v` — その値
* `p` — 読めるテーブルの走査
* `q` — 行が無いときにも値のある集約関数
* `t` — 文が行を変えるテーブル
* `d` — 書かれた文
* `ts` — テーブルの行
* `old` — その値の並び -/
theorem Dml.gated_closed (H : f.Closed M T v p q) {d : Dml} (hs : d.shuts p q = true) {ts : List Asn} {old}
    (ht : Scan.Ev M (.mk T []) .empty t.scan (.ok ts)) (ho : Each (fun r v => r.vals t.ids = some v) ts old) (hz : Core.InInt64 ts.length) :
    Dml.Ev M (.mk T []) t (d.gated t f) (.ok old) := by
  have hsrc : ∀ {s : Scan} {b}, s.shuts p q [] = true → Scan.Ev M (.mk T []) .empty (s.rename (f.shut b)) (.ok []) := fun {s} b hs =>
    Scan.shut_ev H s (fun _ hn => (List.not_mem_nil hn).elim) hs
  refine Dml.under_rests (H.holds []) H.no (fun s hm => ⟨[], ?_⟩) ht ho fun _ => hz
  cases d with
  | insert src =>
    simp only [Dml.rename, Dml.sources, List.map_map, List.mem_map] at hm
    obtain ⟨s, hm, rfl⟩ := hm
    exact hsrc (List.all_eq_true.1 hs s hm)
  | merge s on cs => rw [List.mem_singleton.1 hm]; exact hsrc hs
  | update | delete | truncate => cases hm

/-! ## The flag and the statement, as the script runs them -/

theorem added_all : ∀ {src : List (Scan × List Expr)} {new}, Added.Ev M x src (.ok new) → ∀ s ∈ src, ∃ l, Scan.Ev M x .empty s.1 (.ok l)
  | [], _, _, _, hs => (List.not_mem_nil hs).elim
  | _ :: _, _, .cons h1 _ h2, s, hs => by
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨_, h1⟩
    · exact added_all h2 s hs

theorem each_const {α β : Type} {u : β} : ∀ {l : List α} {m : List β}, Each (fun _ v => v = u) l m → m = l.map fun _ => u
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by rw [h.1, each_const h.2]; rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- 意味: ソースのどれかに許される結果が無ければ、条件を付けた文も、行を残す結果を持たないこと。逆に言えば、結果があれば、どのソースにもある。 -/
theorem Dml.under_sources (h : f.Holds x v) {d : Dml} {rows} (hr : Dml.Ev M x t (d.under t f) (.ok rows)) : ∀ s ∈ d.sources, ∃ l, Scan.Ev M x .empty s (.ok l) := by
  have hm : ∀ {s on cs}, Dml.Ev M x t (mergeUnder t f s on cs) (.ok rows) → ∃ l, Scan.Ev M x .empty s (.ok l) := by
    intro s on cs hr
    unfold mergeUnder at hr
    cases hr with
    | merge _ _ h1 => obtain ⟨l, h1, _⟩ := h1; obtain ⟨l, h2, _⟩ := (under_ok h).1 h1; exact ⟨l, h2⟩
  cases d with
  | insert src =>
    cases hr with
    | insert _ _ h1 =>
      intro s hs
      obtain ⟨a, h2, rfl⟩ := List.mem_map.1 hs
      obtain ⟨l, h3⟩ := added_all h1 _ (List.mem_map_of_mem h2)
      obtain ⟨l, h3, _⟩ := (under_ok h).1 h3
      exact ⟨l, h3⟩
  | merge s on cs => intro s' hs; rw [List.mem_singleton.1 hs]; exact hm hr
  | update | delete | truncate => exact fun _ h => (List.not_mem_nil h).elim

/-- 意味: 行を 1 つも消さない DELETE。 -/
def Dml.nothing : Dml := .delete no

/-- 題名: 実行しない分岐の、行を変える文は、テーブルに何もしない文に許される結果を許すか、エラーを許すか、許される結果を 1 つも持たない

変数:
* `M` — 関数の意味
* `x` — テーブルの内容と、実行の環境
* `f` — 文を実行するかどうかを決める変数
* `v` — その値
* `t` — 文が行を変えるテーブル
* `d` — 書かれた文
* `res` — 何もしない文の結果
* `e` — エラー
* `r` — 条件を付けた文の結果 -/
theorem Dml.gated_none (h : f.Holds x v) (hv : v ≠ some (.bool true)) {d : Dml} {res} (hr : Dml.Ev M x t .nothing res) :
    Dml.Ev M x t (d.gated t f) res ∨ (∃ e, Dml.Ev M x t (d.gated t f) (.error e)) ∨ ∀ r, ¬ Dml.Ev M x t (d.gated t f) r := by
  unfold Dml.gated
  generalize d.rename _ = d
  have isNo : ∀ {r res}, Expr.Ev M x .empty r no res → res = .ok (some (.bool false)) := fun h => (is_no _).1 h
  have hne : d.under t f ≠ .truncate := by cases d <;> simp [Dml.under, mergeUnder]
  by_cases hq : ∃ r, Dml.Ev M x t (d.under t f) r
  case neg => exact .inr (.inr fun r h => hq ⟨r, h⟩)
  obtain ⟨r, hq⟩ := hq
  cases r with
  | error e => exact .inr (.inl ⟨e, hq⟩)
  | ok r0 =>
  unfold Dml.nothing at hr
  cases hr with
  | @delete _ ts vs kept rows h1 h2 h3 h4 =>
    have hvs : vs = ts.map fun _ => some (.bool false) := each_const (each_imp (fun _ _ _ _ h => by cases isNo h; rfl) h2)
    subst hvs
    rw [List.filter_eq_self.2 fun p hp => by
      obtain ⟨_, _, h2⟩ := List.mem_map.1 (List.of_mem_zip hp).2; exact decide_eq_true (by rw [← h2]; simp), List.map_fst_zip (by simp)] at h3
    by_cases hz : (∃ s on cs, d = .merge s on cs) ∨ (∃ c ss, d = .update c ss) → Core.InInt64 ts.length
    · exact .inl ((Dml.under_rests h hv (Dml.under_sources h hq) h1 h3 hz).perm h4)
    · refine .inr (.inl ⟨.size .rowNumber, ?_⟩)
      have hz1 : ¬ Core.InInt64 ts.length := fun h => hz fun _ => h
      have hz2 := Classical.byContradiction fun h => hz fun h' => absurd h' h
      rcases hz2 with ⟨s, on, cs, rfl⟩ | ⟨c, ss, rfl⟩ <;> exact .mergeMany h1 hz1
  | deleteCond _ _ h3 => cases isNo h3
  | deleteBad _ h2 h3 h4 =>
    obtain ⟨_, _, h5⟩ := Tree.Each.of_mem h2 _ h3
    cases isNo h5; cases h4
  | scanErr _ h1 => exact .inl (.scanErr hne h1)

/-- 意味: 条件を付けても、付ける前に許される結果がすべて許されることの、文の形についての検査。式が、文の列だけを読むこと。UPDATE は、1 行だけのソースとの
MERGE に直してから付けるので、除く。 -/
def Dml.fits (t : Target) (d : Dml) : Bool :=
  d.only (fun _ => true) && (match d with
    | .update .. => false
    | .insert src => src.all fun s => (Expr.readsAll s.2).all (s.1.head.ids.contains ·)
    | _ => true) && d.reads.all ((d.ids t).contains ·)

/-- 意味: 文の形についての検査を、条件を付ける文と、行の生まれる所に条件を付けた後の文の両方に行ったもの。 -/
def Dml.opens (t : Target) (f : Flag) (d : Dml) : Bool := d.only (fun _ => true) && (d.rename (f.shut (above (d.ids t)))).fits t && decide (f.table ≠ Core.workName)

/-- 題名: 実行する分岐の、行を変える文は、書かれた文に許される結果を、どれも許す。テーブルを読んだ結果が 1 つも無いときの TRUNCATE は除く

変数:
* `M` — 関数の意味
* `T` — テーブルの内容
* `f` — 文を実行するかどうかを決める変数
* `t` — 文が行を変えるテーブル
* `d` — 書かれた文
* `res` — 書かれた文の結果
* `r` — 条件を付けた文の結果 -/
theorem Dml.gated_open (hP : Helpers M) (h : f.Holds (.mk T []) (some (.bool true))) {d : Dml} (hd : d.opens t f = true) {res} (hr : Dml.Ev M (.mk T []) t d res) :
    Dml.Ev M (.mk T []) t (d.gated t f) res ∨ (∃ e, Dml.Ev M (.mk T []) t (d.gated t f) (.error e)) ∨ ∀ r, ¬ Dml.Ev M (.mk T []) t (d.gated t f) r := by
  simp only [Dml.opens, Dml.fits, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨h1, ⟨_, h2⟩, h3⟩, h4⟩ := hd
  have hs : Dml.Ev M (.mk T []) t (d.rename (f.shut (above (d.ids t)))) res := hr.swap (m := t.name) (Flag.renamed h rfl h4) (fun h => h) h1
  unfold Dml.gated
  generalize d.rename _ = d' at h2 h3 hs ⊢
  have h3 : ∀ i ∈ d'.reads, i ∈ d'.ids t := fun i hi => List.contains_iff_mem.1 (List.all_eq_true.1 h3 i hi)
  by_cases hq : ∃ r, Dml.Ev M (.mk T []) t (d'.under t f) r
  case neg => exact .inr (.inr fun r h => hq ⟨r, h⟩)
  obtain ⟨r, hq⟩ := hq
  cases r with
  | error e => exact .inr (.inl ⟨e, hq⟩)
  | ok r0 =>
  refine .inl (Dml.under_open hP h (fun c ss hu => ?_) h3 (fun src hu s hm i hi => ?_) (fun hu => ?_) hs)
  · subst hu; cases h2
  · subst hu; exact List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 s hm) i hi)
  · subst hu; cases hq with | delete h1 => exact ⟨_, h1⟩

end Flowtract.GoogleSql.Tree

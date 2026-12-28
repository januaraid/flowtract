import Flowtract.GoogleSql.Tree.Script.Said.Tagged

/-!
# Flowtract.GoogleSql.Tree.Script.Said.Contracted — the effects of processing outside the script, as the project declares them

What was read for a CALL or a computed text says which function of a contract is asked for which table or variable (`Claims`). `Effects` says the same from the other side: from the contracts of the project and the statement as it is written, without
anything that was read. `Effects.fits` compares the two, so that an effect that is missing, that goes to another table or variable, or that rests on another function is noticed. Not compared: which column of a table goes to which column of the function,
and what stands in the expressions of the arguments; both are the answer of the analyzer for the text.

`partsOf` cuts the statements that were read for one place into the parts that `servesB` asks for.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each SqlType)

/-- 意味: 契約の述べる効果 1 つの、関数。`names` は、解析器の答えの中での、関数の名前のどれか。`reads` は、関数に渡すテーブル。順に並べる。 -/
structure Effect where
  names : List String
  reads : List String
  deriving DecidableEq, Repr

/-- 意味: 契約の述べる、外の処理 1 つの効果の全部。

* `process` — 契約での、処理の名前
* `computed` — `EXECUTE IMMEDIATE` であること
* `args` — 引数の数
* `quiets` — 何も変えないと述べる契約
* `gets` — 変数に入れる契約と、その変数
* `writes` — テーブルに書く契約と、そのテーブル -/
structure Effects where
  process : String
  computed : Bool
  args : Nat
  quiets : List Effect := []
  gets : List (Effect × String) := []
  writes : List (Effect × String) := []
  deriving DecidableEq, Repr

/-- 意味: 関数に渡す引数の番号。 -/
def Field.arg? : Field → Option Nat
  | .arg j => some j
  | .column _ => none

/-- 意味: 呼び出し `a` が、`e` の関数に、`e` のテーブルと、`n` 個の引数を、この順に渡すこと。 -/
def Effect.fits (n : Nat) (e : Effect) (a : Asked) : Bool :=
  e.names.contains a.name && decide (a.inputs.filterMap (·.table) = e.reads) && decide ((a.inputs.flatMap (·.fields)).filterMap Field.arg? = List.range n)

/-- 意味: 2 つの並びが、同じ長さで、組ごとに `f` に当たること。 -/
def pairsB {β γ : Type} (f : β → γ → Bool) (bs : List β) (cs : List γ) : Bool := decide (bs.length = cs.length) && (bs.zip cs).all fun y => f y.1 y.2

/-- 意味: 処理 `name` が、テーブル `ts` と変数 `ns` に書き、読んだ文が `C` を述べることが、契約の述べる効果の全部のとおりであること。効果が 1 つも無い処理は、当たらない。 -/
def Effects.fits (E : Effects) (name : String) (computed : Bool) (args : Nat) (ts ns : List String) (C : Claims) : Bool :=
  decide (name = E.process) && decide (computed = E.computed) && decide (args = E.args) && decide (ts = E.writes.map (·.2)) && decide (ns = E.gets.map (·.2)) && !C.asked.isEmpty &&
    pairsB (·.fits E.args) E.quiets C.quiets && pairsB (fun e g => e.1.fits E.args g.1) E.gets C.gets && pairsB (fun e w => e.1.fits E.args w.1) E.writes C.writes

/-! ## What the statements read and write -/

variable {α : Type} {rd wr : String → Prop} {hs : List (String × Ty)}

theorem handoutB_reads {x : TvfArg} {i : Handout} (h : handoutB hs x = some i) : ∀ {as : List TvfArg}, x ∈ as → Args.Meets (.within rd) as → ∀ n, i.table = some n → rd n := by
  intro as hx hm n hn
  unfold handoutB at h
  split at h
  · rename_i g cs j cols
    have h1 : (Scan.project g cs j).Meets (.within rd) := (args_meet.1 hm).2 _ _ hx
    split at h
    · split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; cases hn
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        split at h
        · cases h; cases hn; exact h1.2
        · cases h
      · cases h
    · cases h
  · cases h

theorem showsB_reads : ∀ {n : Nat} {s : Scan} {y : Source × List (ColId × Nat)}, showsB hs n s = some y → s.Meets (.within rd) → ∀ k ∈ y.1.names, rd k
  | 0, _, _, h, _ => by cases h
  | n + 1, s, y, h, hm => by
    unfold showsB at h
    split at h
    · split at h
      · cases h; intro k hk; cases List.mem_singleton.1 hk; exact hm
      · cases h
    · split at h
      · obtain ⟨is, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        intro k hk
        obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 hk
        obtain ⟨x, hx, h2⟩ := mapM_mem h1 hi
        exact handoutB_reads h2 hx hm.2 k e
      · cases h
    · obtain ⟨z, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      exact showsB_reads (y := z) h1 hm.2
    · cases h
where
  mapM_mem {β γ : Type} {f : β → Option γ} : ∀ {l : List β} {m : List γ}, l.mapM f = some m → ∀ {c}, c ∈ m → ∃ b ∈ l, f b = some c := fun h _ hc => by
    obtain ⟨b, hb, h⟩ := Each.of_mem (mapM_some.1 h) _ hc
    exact ⟨b, hb, h⟩

theorem value_meets {A : GoogleSql.Tree.Asks} {c : Command} {k : Col} {b : Expr} (h : (Original.other c).value? = some (k, b)) (hm : c.Meets A) : b.Meets A := by
  unfold Original.value? at h
  split at h
  · rename_i e
    cases e
    split at h
    · cases h; exact hm.1.1
    · cases h
  · rename_i e; cases e
  · cases h

theorem existsB_meets {A : GoogleSql.Tree.Asks} {b : Expr} {s : Scan} (h : existsB b = some s) (hm : b.Meets A) : s.Meets A := by
  unfold existsB at h
  split at h
  · split at h
    · cases h; exact hm.2.1.2.1.2
    · cases h
  · cases h

theorem notNullB_meets {A : GoogleSql.Tree.Asks} {b e : Expr} (h : notNullB b = some e) (hm : b.Meets A) : e.Meets A := by
  unfold notNullB at h
  split at h
  · split at h
    · cases h; exact hm.2.1.2.1
    · cases h
  · cases h

theorem quietB_reads {n : Nat} {x : List Nat × Reading α} {q : Quiet α} (h : quietB hs n x = some q) (hu : x.2.Uses rd wr) : ∀ k ∈ (Source.asked q.asked).names, rd k := by
  unfold quietB at h
  split at h
  · rename_i h0
    split at h
    · rename_i cmd h1
      split at h
      · rename_i a ps h2
        cases h
        obtain ⟨s, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨⟨k, b⟩, h5, h6⟩ := Option.bind_eq_some_iff.1 h3
        exact showsB_reads h4 (existsB_meets h6 (value_meets h5 ((hu h0.1).2.1 _ h1).1))
      · cases h
    · cases h
  · cases h

theorem getB_reads {P : String → Bool} {vars : Scope} {n : Nat} {x : List Nat × Reading α} {g : Get α} (h : getB P vars hs n x = some g) (hu : x.2.Uses rd wr) : ∀ k ∈ (Source.asked g.asked).names, rd k := by
  unfold getB at h
  split at h
  · rename_i h0
    split at h
    · rename_i h1
      split at h
      · rename_i h3
        split at h
        · split at h
          · cases h
            have hp := putsOf_ok h1
            obtain ⟨b, hb⟩ := hp.assign
            exact showsB_reads h3 ((hb ▸ hp).reads ((hu h0.1).2.2 _ hb)).2
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem writesB_reads {n : Nat} {as : List (Reading α)} {y : String × Source × List Nat × List SqlType} (h : writesB hs n as = some y) (hu : ∀ x ∈ as, x.Uses rd wr) : (∀ k ∈ y.2.1.names, rd k) ∧ wr y.1 := by
  unfold writesB at h
  split at h
  · rename_i x
    split at h
    · rename_i h0
      split at h
      · rename_i h1
        obtain ⟨z, h2, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨w, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h4
        have := (hu x List.mem_cons_self h0.1).2.1 _ h1
        exact ⟨showsB_reads h3 this.1, this.2 _ List.mem_cons_self⟩
      · cases h
    · cases h
  · rename_i x z
    split at h
    · rename_i h0
      split at h
      · rename_i h1 h2
        split at h
        · rename_i h3 h4
          split at h
          · split at h
            · cases h
              have := (hu z (List.mem_cons_of_mem _ List.mem_cons_self) h0.2.1).2.1 _ h2
              have h6 := (hu x List.mem_cons_self h0.1).2.1 _ h1
              exact ⟨showsB_reads h3 (this.1.2 _ List.mem_cons_self).1, h6.2 _ List.mem_cons_self⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem jobB_reads {P : String → Bool} {vars : Scope} {n : Nat} {x : List (List Nat × Reading α) × List (List Nat × Reading α)} {j : Job α} (h : jobB P vars hs n x = some j) (hu : ∀ a ∈ x.1 ++ x.2, a.2.Uses rd wr) :
    (∀ k ∈ (Source.asked j.asked).names, rd k) ∧ wr j.table := by
  have h1 : ∀ a ∈ x.1.map (·.2), a.Uses rd wr := fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact hu b (List.mem_append_left _ hb)
  have h2 : ∀ a ∈ x.2.map (·.2), a.Uses rd wr := fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact hu b (List.mem_append_right _ hb)
  unfold jobB at h
  split at h
  · split at h
    · rename_i h3
      split at h
      · cases h; exact writesB_reads h3 h2
      · cases h
    · rename_i h3
      split at h
      · rename_i h4
        split at h
        · split at h
          · cases h; exact ⟨(writesB_reads h4 h1).1, (writesB_reads h3 h2).2⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- 意味: 走査か文の条件を満たすものだけを、読むか書くこと。`servesB` の答えについて。 -/
theorem servesB_reads {P : String → Bool} {vars : Scope} {n : Nat} {text : Option Expr} {args : List Expr} {as xs ys zs : List (List Nat × Reading α)} {ts : List (List (List Nat × Reading α) × List (List Nat × Reading α))}
    {r : List (String × Ty) × List (Quiet α) × List (Get α) × List (Job α)} (h : servesB P n vars text args as xs ys zs ts = some r) (hu : ∀ x ∈ as ++ (xs ++ (ys ++ (zs ++ (ts.flatMap (·.1) ++ ts.flatMap (·.2))))), x.2.Uses rd wr) :
    (∀ a ∈ (claimsOf r.2.1 r.2.2.1 r.2.2.2).asked, ∀ k ∈ (Source.asked a).names, rd k) ∧ (∀ j ∈ r.2.2.2, wr j.table) ∧ ∀ e ∈ text.toList ++ args, e.Meets (.within rd) := by
  simp only [List.mem_append, List.mem_flatMap] at hu
  unfold servesB at h
  split at h
  · cases h
  rename_i hs h1
  split at h
  · rename_i qs gs js h2 h3 h4
    split at h
    · rename_i h5
      cases h
      have q : ∀ x ∈ qs, ∀ k ∈ (Source.asked x.asked).names, rd k := fun x hx => by
        obtain ⟨y, hy, e⟩ := Each.of_mem (mapM_some.1 h2) x hx; exact quietB_reads e (hu y (.inr (.inr (.inl hy))))
      have g : ∀ x ∈ gs, ∀ k ∈ (Source.asked x.asked).names, rd k := fun x hx => by
        obtain ⟨y, hy, e⟩ := Each.of_mem (mapM_some.1 h3) x hx; exact getB_reads e (hu y (.inr (.inr (.inr (.inl hy)))))
      have t : ∀ j ∈ js, (∀ k ∈ (Source.asked j.asked).names, rd k) ∧ wr j.table := fun j hj => by
        obtain ⟨y, hy, e⟩ := Each.of_mem (mapM_some.1 h4) j hj
        exact jobB_reads e fun a ha => hu a (.inr (.inr (.inr (.inr ((List.mem_append.1 ha).imp (fun h => ⟨y, hy, h⟩) fun h => ⟨y, hy, h⟩)))))
      refine ⟨fun a ha => ?_, fun j hj => (t j hj).2, fun e he => ?_⟩
      · simp only [claimsOf, Claims.asked, List.map_map, List.mem_append, List.mem_map] at ha
        rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact q x hx
        · exact g x hx
        · exact (t x hx).1
      · rcases List.mem_append.1 he with he | he
        · have h6 := h5.1
          unfold wordingB at h6
          split at h6
          · cases he
          · rename_i a0 _
            obtain ⟨h0, h6⟩ := Bool.and_eq_true_iff.1 h6
            split at h6
            · rename_i h7
              split at h6
              · rename_i h8
                obtain ⟨⟨k, b⟩, h9, h10⟩ := Option.bind_eq_some_iff.1 h8
                cases Expr.same_eq _ _ _ h6
                cases List.mem_singleton.1 he
                exact notNullB_meets h10 (value_meets h9 ((hu a0 (.inl List.mem_cons_self) h0).2.1 _ h7).1)
              · cases h6
            · cases h6
          · cases h6
        · obtain ⟨y, hy, h6, h7⟩ := Each.to_mem (pairedB_ok h1).2 e he
          have := hu y.1 (.inr (.inl h6))
          unfold arguedB at h7
          split at h7
          · rename_i h0
            split at h7
            · rename_i h8
              split at h7
              · rename_i h9
                cases Expr.same_eq _ _ _ h9.2.2.2.2
                have hp := putsOf_ok h8
                obtain ⟨b, hb⟩ := hp.assign
                exact (hb ▸ hp).reads ((this h0).2.2 _ hb)
              · cases h7
            · cases h7
          · cases h7
    · cases h
  · cases h

/-! ## The parts of what was read for one place -/

/-- 意味: 文が、テーブルを作るものであること。 -/
def makesTable (x : List Nat × Reading α) : Bool := match x.2.stmt with
  | .other (.create ..) => true
  | _ => false

/-- 意味: テーブルに書く文の並びを、テーブルごとに切ったもの。作り直す文 1 つか、空にする文と、行を入れる文。 -/
def perTable : List (List Nat × Reading α) → Option (List (List (List Nat × Reading α)))
  | [] => some []
  | w :: ws => if makesTable w then (perTable ws).map ([w] :: ·) else match ws with
    | [] => none
    | v :: ws => (perTable ws).map ([w, v] :: ·)

theorem perTable_ok : ∀ {ws : List (List Nat × Reading α)} {cs}, perTable ws = some cs → cs.flatten = ws
  | [], _, h => by cases h; rfl
  | w :: ws, _, h => by
    unfold perTable at h
    split at h
    · obtain ⟨cs, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [List.flatten_cons, perTable_ok h1]; rfl
    · match ws, h with
      | v :: ws, h =>
        obtain ⟨cs, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [List.flatten_cons, perTable_ok h1]; rfl

/-- 意味: テーブルごとの文が、前に取っておいた結果を読むこと。 -/
def fromKept (n : Nat) (c : List (List Nat × Reading α)) : Bool := match writesB [] n (c.map (·.2)) with
  | some (_, .kept .., _) => true
  | _ => false

/-- 意味: 結果を取っておく文 `fs` を、それを読むテーブルの文に、順に付けたもの。 -/
def withKept (n : Nat) : List (List Nat × Reading α) → List (List (List Nat × Reading α)) → Option (List (List (List Nat × Reading α) × List (List Nat × Reading α)))
  | [], [] => some []
  | _ :: _, [] => none
  | [], c :: cs => (withKept n [] cs).map (([], c) :: ·)
  | f :: fs, c :: cs => if fromKept n c then (withKept n fs cs).map (([f], c) :: ·) else (withKept n (f :: fs) cs).map (([], c) :: ·)

theorem withKept_ok {n : Nat} : ∀ {cs : List (List (List Nat × Reading α))} {fs : List (List Nat × Reading α)} {ts}, withKept n fs cs = some ts → ts.flatMap (·.1) = fs ∧ ts.flatMap (·.2) = cs.flatten
  | [], [], _, h => by cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, h => by cases h
  | c :: cs, [], _, h => by
    obtain ⟨ts, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h2, h3⟩ := withKept_ok h1
    exact ⟨by rw [List.flatMap_cons, h2]; rfl, by rw [List.flatMap_cons, h3]; rfl⟩
  | c :: cs, f :: fs, _, h => by
    unfold withKept at h
    split at h <;> (
      obtain ⟨ts, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h2, h3⟩ := withKept_ok h1
      exact ⟨by rw [List.flatMap_cons, h2]; rfl, by rw [List.flatMap_cons, h3]; rfl⟩)

/-- 意味: 1 つの場所のために読んだ文の部分。文字列の確認、引数、効果の無い処理の確認、変数への代入、テーブルごとの文。 -/
structure Parted (α : Type) where
  as : List (List Nat × Reading α)
  xs : List (List Nat × Reading α)
  ys : List (List Nat × Reading α)
  zs : List (List Nat × Reading α)
  ts : List (List (List Nat × Reading α) × List (List Nat × Reading α))

/-- 意味: 部分をつないだもの。 -/
def Parted.all (y : Parted α) : List (List Nat × Reading α) := y.as ++ (y.xs ++ (y.ys ++ (y.zs ++ (y.ts.flatMap (·.1) ++ y.ts.flatMap (·.2)))))

/-- 意味: 1 つの場所のために読んだ文を、契約の述べる効果 `E` の数で、部分に切ったもの。`P` は、Flowtract がスクリプトの中に作るテーブルの名前であること。 -/
def partsOf (P : String → Bool) (n : Nat) (E : Effects) (l : List (List Nat × Reading α)) : Option (Parted α) :=
  let a := if E.computed then 1 else 0
  let l1 := l.drop a
  let l2 := l1.drop E.args
  let l3 := l2.drop E.quiets.length
  let l4 := l3.drop E.gets.length
  let first (x : List Nat × Reading α) : Bool := match x.2.stmt with | .other (.create n ..) => P n | _ => false
  (perTable (l4.dropWhile first)).bind fun cs => (withKept n (l4.takeWhile first) cs).map fun ts => ⟨l.take a, l1.take E.args, l2.take E.quiets.length, l3.take E.gets.length, ts⟩

theorem partsOf_ok {P : String → Bool} {n : Nat} {E : Effects} {l : List (List Nat × Reading α)} {y : Parted α} (h : partsOf P n E l = some y) : y.all = l := by
  obtain ⟨cs, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ts, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨h4, h5⟩ := withKept_ok h3
  simp only [Parted.all, h4, h5, perTable_ok h1, List.takeWhile_append_dropWhile, List.take_append_drop]

end Flowtract.GoogleSql.Tree.Reference

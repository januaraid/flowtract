import Flowtract.GoogleSql.Tree.Script.ReferenceAltered
import Flowtract.GoogleSql.Tree.Script.ReferenceMany
import Flowtract.GoogleSql.Tree.Script.ReferenceRows
import Flowtract.GoogleSql.Tree.Script.ReferenceHold
import Flowtract.GoogleSql.Tree.Script.ReferenceTrail
import Flowtract.GoogleSql.Tree.Script.ReferenceCall
import Flowtract.GoogleSql.Tree.Script.ReferenceInto
import Flowtract.GoogleSql.Tree.Script.ReferenceUndo
import Flowtract.GoogleSql.Tree.Script.ReferenceMade

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceStraight — a script that was read in its own shape

* `Matched` — a written script and what was read for it: the forms that are covered, with what each of them asks.
* `straight_sim` — whatever the written script can do, the read one can do, or it can fail.
* `ends_choice`, `straight_choice` — a run is a run under one choice of a time and a meaning for every place (`Chosen`).
* `sim_permits` — from the written script to the list of statements without branches (`written_permits`).

What `Matched` asks besides the shape: variables of a type whose values are stored as they are (`Ty.steady`); read assignments that compute the written values (`Computes` with `Takes`, or `Splits`); one read statement for each name of a DECLARE (`GivesOne`);
handlers that never end normally; a FOR over rows that are the same at every time; a LOOP with one `IF … THEN BREAK; END IF;` among its own statements;
a default time zone that is a constant and that BigQuery knows (`World.isZone`); a computed text that the read script asserts and whose parse is the statement read for it (`Prologue`, and the premise on
`World.read`); a CALL of a procedure of the script that copies arguments and variables without changing them (`Calls`, `Backs`), outside a scene with a default time zone; texts and bodies that make no function, and bodies of procedures
that set no default time zone; a transaction that begins and ends in the same list of statements (`alike` regroups the list by `seq_assoc`), without DDL on what is permanent, and with ROLLBACK without a change of a variable, a function or the default time
zone that was there before (`Undoes`, with its premise that the rows of a table fit the columns by which it is read); statements that change neither rows nor columns, CREATE FUNCTION and CREATE OR REPLACE PROCEDURE, when nothing outside refuses them (`World.refuses`; for the first the premise is the delivered one, `World.Confirmed`); for INTO, columns of exactly the types of the variables (for another type the documents do not say whether BigQuery converts or refuses); below the limit of the depth of calls; no default time zone, no variable, function or procedure from outside at the start (`Like.start`). The times do not go back along the
places: this is `Core.MomentsFit.ordered`, for the statements of the script. What is assumed of the world stands in `Script.ReferenceSim`.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Core (Value Err Each)
open Control (Flow Out)

variable {W : World} {α : Type} {S : Meaning → Tables} {P : String → Bool} {wr : String → Prop} {Γ : Scene} {m : Memory} {s : State} {R : Parts α}
  {Can : α → Nat → Meaning → Prop}

/-! ## Straight scripts -/

/-- 意味: スクリプトの、文と条件の場所。RAISE と、分岐やハンドラーの目印は、入らない。 -/
def _root_.Flowtract.GoogleSql.Tree.Control.Flow.places : Flow α → List α
  | .done | .raise .. => []
  | .stmt a r => a :: r.places
  | .ifs c _ _ yes no r => c :: (yes.places ++ (no.places ++ r.places))
  | .guarded b _ h r => b.places ++ (h.places ++ r.places)

/-- 題名: 読まない文だけからなり、どの道も RAISE に行き着くハンドラーは、どの状態からも失敗して終わりうる

変数:
* `Can` — 場所ごとの、選べる意味
* `R` — 読んだ部分
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `g` — 読んだハンドラー -/
theorem unread_fails {Can : α → Nat → Meaning → Prop} (hC : ∀ a k, ∃ M, Can a k M) {R : Parts α} {E : String → Option Bool} {S : Meaning → Tables} {l : Nat → String → List Value → Prop} {g : Flow α} (hg : g.fails = true)
    (hr : ∀ a ∈ g.places, ¬ R.read a) (u : State × Nat) : ∃ v, (readsAny Can l R E S).Ends g u (.fail v) := by
  have go : ∀ (g : Flow α) (u : State × Nat), (∀ a ∈ g.places, ¬ R.read a) → ∃ o, (readsAny Can l R E S).Ends g u o := by
    intro g
    induction g with
    | done => exact fun u _ => ⟨_, rfl⟩
    | raise => exact fun u _ => ⟨_, rfl⟩
    | stmt a r => exact fun u h => ⟨.fail u, .inl ⟨u, rfl, (hC a u.2).elim fun M hM => ⟨u.2, M, _, .fail u.1, Nat.le_refl _, hM, .refl, ⟨rfl, .inr (h a (by simp [Flow.places]))⟩, rfl⟩⟩⟩
    | ifs c _ _ _ _ _ => exact fun u h => ⟨.fail u, .inl ⟨u, rfl, .inl ⟨u, (hC c u.2).elim fun M hM => ⟨u.2, M, _, Nat.le_refl _, hM, .refl, ⟨rfl, .inr ⟨rfl, h c (by simp [Flow.places])⟩⟩, rfl⟩, rfl⟩⟩⟩
    | guarded b h0 hd r ih1 ih2 ih3 =>
      intro u h
      have h1 : ∀ a ∈ b.places, ¬ R.read a := fun a ha => h a (by simp [Flow.places, ha])
      have h2 : ∀ a ∈ hd.places, ¬ R.read a := fun a ha => h a (by simp [Flow.places, ha])
      have h3 : ∀ a ∈ r.places, ¬ R.read a := fun a ha => h a (by simp [Flow.places, ha])
      have next : ∀ o, Control.caught ((readsAny Can l R E S).Ends b u) ((readsAny Can l R E S).Ends hd) o → ∃ o, (readsAny Can l R E S).Ends (Flow.guarded b h0 hd r) u o := by
        intro o ho
        cases o with
        | on t => exact (ih3 t h3).imp fun o h4 => .inr ⟨t, ho, h4⟩
        | fail t => exact ⟨.fail t, .inl ⟨t, rfl, ho⟩⟩
      obtain ⟨o, ho⟩ := ih1 u h1
      cases o with
      | on t => exact next _ (.inl ⟨t, ho, rfl⟩)
      | fail t => obtain ⟨o, h4⟩ := ih2 t h2; exact next _ (.inr ⟨t, ho, h4⟩)
  obtain ⟨o, h⟩ := go g u hr
  cases o with
  | on t => exact absurd h (Walk.fails_never_on _ g hg _ _)
  | fail t => exact ⟨t, h⟩

/-- **A straight script and what was read for it.** `Γ`: what is visible before it, `Γ'` behind it.

意味: 文、DECLARE、SET、IF、CASE、RAISE、ブロック、普通には終わらないハンドラー、回数だけ並べた WHILE、REPEAT、LOOP、FOR、定数の `SET @@time_zone`、`EXECUTE IMMEDIATE`、CALL、トランザクション、行も列も変えない文からなるスクリプトの、書かれたものと、読んだものが、形が同じで、文と条件が同じで、代入の式が、変換と制限を当てはめたものであること。`Can` は、
場所ごとの、選べる意味で、どの時刻の結果にも、選べる意味があること。`Γ` は、前と後の、見えるもの。`rd` は、読んでよい名前、`wr` は、書いてよい名前。
`holds` は、そこまでに書いたテーブルの内容の条件を、置き直すもの。置き直す条件は、書かれた文がそこで普通に終わるときの、どの状態でも成り立つものである。
契約のある外の処理（`outside`）についてだけは、条件ではなく、読んだ並びが、その処理のすることをすること（`Sim`）を、そのまま求める。形についての補題が示すもので、まだ無い。
`ROLLBACK` で終わるトランザクション（`undone`）の中の文についても、同じように `Sim` を求める。行が期限によって消えない周りでのもので、`straight_sim` から出る。中の文が、その周りでも同じことをすること（`Code.Calm`）は、`Code.Plain.calm` から出る。読んだものは、分岐に付ける変数を入れる前のもので、式は、変数を、書かれた名前で読む。 -/
inductive Matched (W : World) (S : Meaning → Tables) (P : String → Bool) (rd wr : String → Prop) (Can : α → Nat → Meaning → Prop) (R : Parts α) : Scene → Code → Flow α → Scene → Prop
  | skip {Γ : Scene} : Matched W S P rd wr Can R Γ .skip .done Γ
  | seq {Γ Γ1 Γ2 : Scene} {p q : Code} {f g : Flow α} : Matched W S P rd wr Can R Γ p f Γ1 → Matched W S P rd wr Can R Γ1 q g Γ2 → Matched W S P rd wr Can R Γ (.seq p q) (f.append g) Γ2
  | raise {Γ Γ' : Scene} {x : Option Expr} {a : α} : Matched W S P rd wr Can R Γ (.raise x) (.raise a .done) Γ'
  | ifs {Γ Γ' : Scene} {p q : Code} {f g : Flow α} {c a b : α} : (R.cond c).Meets (.within rd) → (W.frozen S).Timely Γ (Can c) (fun N m => (W.frozen S).Eval N m (R.cond c)) → VarTypes.Sees (R.vars c) Γ →
      Matched W S P rd wr Can R Γ p f Γ' → Matched W S P rd wr Can R Γ q g Γ' → Matched W S P rd wr Can R Γ (.ifs (R.cond c) p q) (.ifs c a b f g .done) Γ'
  | block {Γ Γ' : Scene} {N : Scope} {p : Code} {f : Flow α} : Matched W S P rd wr Can R Γ p f Γ' → Γ'.vars = N ++ Γ.vars → Matched W S P rd wr Can R Γ (.block p) f { Γ' with vars := Γ.vars }
  | guarded {Γ Γ' : Scene} {N : Scope} {p h : Code} {f g : Flow α} {a : α} : Matched W S P rd wr Can R Γ p f Γ' → Γ'.vars = N ++ Γ.vars → h.Stops W → g.fails = true → (∀ a ∈ g.places, ¬ R.read a) → Matched W S P rd wr Can R Γ (.guarded p h) (.guarded f a g .done) { Γ' with vars := Γ.vars }
  | dead {Γ Γ' : Scene} {p : Code} {f : Flow α} : p.Stops W → f.fails = true → (∀ a ∈ f.places, ¬ R.read a) → Matched W S P rd wr Can R Γ p f Γ'
  | tables {Γ : Scene} {as : List α} {cs cs' : List Command} {I : Meaning → Meaning → State → Prop} : (Code.tables cs).Uses rd wr → (∀ c ∈ cs', (∀ n ∈ c.writes ++ c.dropped, wr n) ∧ c.Leaves Γ.holds.written) →
      (Γ.saved = none ∨ ∀ c ∈ cs, c.barred = some false) →
      (W.frozen S).Timely Γ (fun k M => ∀ a ∈ as, Can a k M) (fun N m => Did W.there S (m.meaning N) N m.tables cs) → Covers S W.there I cs cs' →
      (∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → (∀ a ∈ as, Can a k M) → I (m.meaning M) M m.tables) → Reads R Γ P as cs' → Matched W S P rd wr Can R Γ (.tables cs) (as.foldr .stmt .done) Γ
  | alter {Γ : Scene} {as : List α} {name : String} {before : List HeldColumn} {acts : List Alteration} {cs' : List Command} {I : Meaning → Meaning → State → Prop} : rd name → wr name →
      (∀ c ∈ cs', (∀ n ∈ c.writes ++ c.dropped, wr n) ∧ c.Leaves Γ.holds.written) → Γ.saved = none → (∀ m, ¬ W.refuses m (.altered name acts)) →
      (W.frozen S).Timely Γ (fun k M => ∀ a ∈ as, Can a k M) (fun N m => Altered (m.meaning N) (S N) name before acts m.tables) → CoversBy S W.there I (fun M N st => Altered M (S N) name before acts st) cs' →
      (∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → (∀ a ∈ as, Can a k M) → I (m.meaning M) M m.tables) → Reads R Γ P as cs' → Matched W S P rd wr Can R Γ (.alter name before acts) (as.foldr .stmt .done) Γ
  | set {Γ : Scene} {a : α} {n : String} {b : Assign} {u : Ty} {l : Core.Conv} {e e' : Expr} : e.Meets (.within rd) → (W.frozen S).Timely Γ (Can a) (fun N m r => (W.frozen S).Given N m u l e (some r)) →
      VarTypes.Sees (R.vars a) Γ → R.stmt a = .set b → b.tables = [n] → b.cols.map (·.type) = [u] → Computes b [e'] → (∀ k M, Can a k M → Takes M u l e e') → (n, u, l) ∈ Γ.vars → P n = true →
      u.sql?.isSome = true → Ty.steady u = true → Matched W S P rd wr Can R Γ (.set n e) (.stmt a .done) Γ
  | fields {Γ : Scene} {a : α} {ns : List String} {b : Assign} {us : List (Ty × Core.Conv)} {e : Expr} : e.Meets (.within rd) → (W.frozen S).Timely Γ (Can a) (fun N m r => (W.frozen S).Fields N m ns e (some r)) →
      VarTypes.Sees (R.vars a) Γ → R.stmt a = .set b → b.tables = ns → b.cols.map (·.type) = us.map (·.1) → (∀ {m s} k M, Like (W.frozen S) S P wr Γ m s → Can a k M → Splits M (s.values (R.vars a)) (s.tables (S M)) us e b) → ns.Nodup → Holds Γ.vars ns us →
      (∀ n ∈ ns, P n = true) → (∀ u ∈ us, u.1.sql?.isSome = true ∧ Ty.steady u.1 = true) → Matched W S P rd wr Can R Γ (.fields ns e) (.stmt a .done) Γ
  | declare {Γ : Scene} {as : List α} {ns : List String} {u : Ty} {type : Option Ty} {l : Core.Conv} {value : Option Expr} :
      (∀ e ∈ value, e.Meets (.within rd)) → Each (GivesOne (W.frozen S) Can R Γ u l (startValue u value)) ns as → type.or (value.map (·.type)) = some u → ns.Nodup →
      (∀ n ∈ ns, n ∉ Γ.vars.map (·.1)) → (∀ n ∈ ns, P n = true) → u.sql?.isSome = true → Ty.steady u = true →
      Matched W S P rd wr Can R Γ (.declare ns type l value) (as.foldr .stmt .done) { Γ with vars := (ns.map fun n => (n, u, l)).reverse ++ Γ.vars }
  | whilstLast {Γ : Scene} {p : Code} {g : Flow α} {c a b r : α} : (R.cond c).Meets (.within rd) → (W.frozen S).Timely Γ (Can c) (fun N m => (W.frozen S).Eval N m (R.cond c)) → VarTypes.Sees (R.vars c) Γ → 
      (∀ v, (readsAny Can (W.Off P) R W.there S).Ends g v (.on v)) → Matched W S P rd wr Can R Γ (.whilst (R.cond c) p) (.ifs c a b (.raise r .done) g .done) Γ
  | whilstTurn {Γ Γ1 Γ' : Scene} {N : Scope} {p : Code} {f g : Flow α} {c a b r : α} : (R.cond c).Meets (.within rd) → (W.frozen S).Timely Γ (Can c) (fun N m => (W.frozen S).Eval N m (R.cond c)) → VarTypes.Sees (R.vars c) Γ → 
      Matched W S P rd wr Can R Γ p f Γ1 → Γ1.vars = N ++ Γ.vars → Matched W S P rd wr Can R { Γ1 with vars := Γ.vars } (.whilst (R.cond c) p) g Γ' →
      Matched W S P rd wr Can R Γ (.whilst (R.cond c) p) (.ifs c a b (f.append g) (.raise r .done) .done) Γ'
  | repeatsLast {Γ Γ1 : Scene} {N : Scope} {p : Code} {f g : Flow α} {c a b r : α} : Matched W S P rd wr Can R Γ p f Γ1 → Γ1.vars = N ++ Γ.vars →
      (R.cond c).Meets (.within rd) → (W.frozen S).Timely { Γ1 with vars := Γ.vars } (Can c) (fun N m => (W.frozen S).Eval N m (R.cond c)) → VarTypes.Sees (R.vars c) { Γ1 with vars := Γ.vars } → (∀ v, (readsAny Can (W.Off P) R W.there S).Ends g v (.on v)) →
      Matched W S P rd wr Can R Γ (.repeats p (R.cond c)) (f.append (.ifs c a b g (.raise r .done) .done)) { Γ1 with vars := Γ.vars }
  | repeatsTurn {Γ Γ1 Γ' : Scene} {N : Scope} {p : Code} {f g : Flow α} {c a b r : α} : Matched W S P rd wr Can R Γ p f Γ1 → Γ1.vars = N ++ Γ.vars →
      (R.cond c).Meets (.within rd) → (W.frozen S).Timely { Γ1 with vars := Γ.vars } (Can c) (fun N m => (W.frozen S).Eval N m (R.cond c)) → VarTypes.Sees (R.vars c) { Γ1 with vars := Γ.vars } →
      Matched W S P rd wr Can R { Γ1 with vars := Γ.vars } (.repeats p (R.cond c)) g Γ' → Matched W S P rd wr Can R Γ (.repeats p (R.cond c)) (f.append (.ifs c a b (.raise r .done) g .done)) Γ'
  | loopLast {Γ Γ1 : Scene} {N : Scope} {p q : Code} {f g : Flow α} {c a b r : α} : Matched W S P rd wr Can R Γ p f Γ1 → Γ1.vars = N ++ Γ.vars →
      (R.cond c).Meets (.within rd) → (W.frozen S).Timely Γ1 (Can c) (fun N m => (W.frozen S).Eval N m (R.cond c)) → VarTypes.Sees (R.vars c) Γ1 → (∀ v, (readsAny Can (W.Off P) R W.there S).Ends g v (.on v)) →
      Matched W S P rd wr Can R Γ (.loop (.seq p (.seq (.ifs (R.cond c) .leave .skip) q))) (f.append (.ifs c a b g (.raise r .done) .done)) { Γ1 with vars := Γ.vars }
  | loopTurn {Γ Γ1 Γ2 Γ' : Scene} {N : Scope} {p q : Code} {f f' g : Flow α} {c a b r : α} : Matched W S P rd wr Can R Γ p f Γ1 →
      (R.cond c).Meets (.within rd) → (W.frozen S).Timely Γ1 (Can c) (fun N m => (W.frozen S).Eval N m (R.cond c)) → VarTypes.Sees (R.vars c) Γ1 → Matched W S P rd wr Can R Γ1 q f' Γ2 → Γ2.vars = N ++ Γ.vars →
      Matched W S P rd wr Can R { Γ2 with vars := Γ.vars } (.loop (.seq p (.seq (.ifs (R.cond c) .leave .skip) q))) g Γ' →
      Matched W S P rd wr Can R Γ (.loop (.seq p (.seq (.ifs (R.cond c) .leave .skip) q))) (f.append (.ifs c a b (.raise r .done) (f'.append g) .done)) Γ'
  | each {Γ Γ' : Scene} {x : String} {rows : Rows} {t : Core.SqlType} {p : Code} {rs : List (Round α)} : rows.Uses rd → (∀ N m r, W.At m N → (W.frozen S).Listed N m rows (some r) → r = .ok (rs.map (·.row))) →
      (Ty.struct rows.fields).sql? = some t → t.storedAsIs = true → x ∉ Γ.vars.map (·.1) → P x = true → Linked Γ' Γ rs → (∀ r ∈ rs, Fills R x (.struct rows.fields) r) →
      (∀ r ∈ rs, Matched W S P rd wr Can R (r.scene x (.struct rows.fields)) p r.f r.after) → Matched W S P rd wr Can R Γ (.each x rows p) (turnsOf rs) Γ'
  | hold {Γ Γ' : Scene} {n : String} {e : Expr} {p : Code} {f : Flow α} : n ∉ Γ.vars.map (·.1) → Matched W S P rd wr Can R Γ (.block (.seq (.declare [n] none .keep (some e)) p)) f Γ' →
      Matched W S P rd wr Can R Γ (.hold n e p) f Γ'
  | zone {Γ : Scene} {e : Expr} {z : Value} : e.Meets (.within rd) → (∀ N m r, (W.frozen S).Eval N m e r → r = .ok z) → W.isZone z → Matched W S P rd wr Can R Γ (.zone e) .done { Γ with zone := z }
  | execute {Γ Γ' : Scene} {a : α} {as : List α} {e : Expr} {us : List (String × Expr)} {t : String} {p : Code} {f : Flow α} : e.Meets (.within rd) → (∀ u ∈ us, u.2.Meets (.within rd)) →
      Prologue W S P wr Can R Γ a as e us t → Γ.depth + 1 < depthLimit → (∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .other p) →
      (∀ C, Matched W S P rd wr Can R (Γ.inside (us.map fun u => (u.1, u.2.type)) C) p f { Γ' with callers := C }) → Γ'.funs = Γ.funs → Γ'.saved = Γ.saved → (∀ x ∈ Γ.vars, Spares R x.1 f) →
      Matched W S P rd wr Can R Γ (.execute e [] us) (.stmt a (Flow.append (as.foldr .stmt .done) f)) { Γ with procs := Γ'.procs, zone := Γ'.zone, holds := Γ'.holds }
  | lookup {Γ : Scene} {a b : α} {as : List α} {e : Expr} {us : List (String × Expr)} {t : String} {q : Stmt} {x : Bool} : e.Meets (.within rd) → (∀ u ∈ us, u.2.Meets (.within rd)) →
      Prologue W S P wr Can R Γ a as e us t → Γ.depth + 1 < depthLimit → (∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .query q) →
      q.scan.Meets (.within rd) → R.stmt b = .other (.query x q) → (∀ C, VarTypes.Sees (R.vars b) (Γ.inside (us.map fun u => (u.1, u.2.type)) C)) →
      (∀ C, (W.frozen S).Timely (Γ.inside (us.map fun u => (u.1, u.2.type)) C) (Can b) (fun N m => (W.frozen S).Query N m q)) →
      Matched W S P rd wr Can R Γ (.execute e [] us) (.stmt a (Flow.append (as.foldr .stmt .done) (.stmt b .done))) Γ
  | into {Γ : Scene} {a : α} {as : List α} {x : Receiver α} {e : Expr} {us : List (String × Expr)} {t : String} {q : Stmt} : e.Meets (.within rd) → (∀ u ∈ us, u.2.Meets (.within rd)) →
      Prologue W S P wr Can R Γ a as e us t → Γ.depth + 1 < depthLimit → (∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .query q) →
      q.scan.Meets (.within rd) → (∀ C, VarTypes.Sees (R.vars x.place) (Γ.inside (us.map fun u => (u.1, u.2.type)) C)) →
      (∀ C, (W.frozen S).Timely (Γ.inside (us.map fun u => (u.1, u.2.type)) C) (Can x.place) (fun N m => (W.frozen S).Query N m q)) → Fetches q x.value → x.Fits (Can x.place) P R Γ →
      Matched W S P rd wr Can R Γ (.execute e [x.name] us) (.stmt a (Flow.append (as.foldr .stmt .done) (.stmt x.place .done))) Γ
  | intos {Γ : Scene} {a d : α} {as : List α} {rs : List (Receiver α)} {e : Expr} {us : List (String × Expr)} {t : String} {q q' : Stmt} {n : String} {p : Bool} : e.Meets (.within rd) →
      (∀ u ∈ us, u.2.Meets (.within rd)) → Prologue W S P wr Can R Γ a as e us t → Γ.depth + 1 < depthLimit →
      (∀ C m s, Like W S P wr (Γ.inside (us.map fun u => (u.1, u.2.type)) C) m s → W.read m t = .query q) → q.scan.Meets (.within rd) →
      (∀ C, VarTypes.Sees (R.vars d) (Γ.inside (us.map fun u => (u.1, u.2.type)) C)) → (∀ C, (W.frozen S).Timely (Γ.inside (us.map fun u => (u.1, u.2.type)) C) (Can d) (fun N m => (W.frozen S).Query N m q)) →
      R.stmt d = .other (.create n .replace p q') → q'.scan = q.scan ∧ q'.output.map (·.2.id) = q.output.map (·.2.id) → q.output.map (·.2.type) = rs.map (·.type) → q'.types = (rs.map (·.type)).filterMap Ty.sql? →
      P n = true → n ∉ Γ.vars.map (·.1) → rs ≠ [] → (rs.map (·.name)).Nodup →
      (∀ x ∈ rs, x.Fits (Can x.place) P R Γ ∧ heldIn x.type = x.type ∧ ∀ C, W.Timely (Γ.inside (us.map fun u => (u.1, u.2.type)) C) (Can x.place) (fun _ _ (_ : Unit) => False)) →
      (∀ i x, rs[i]? = some x → Taken n rs.length i x.value) →
      Matched W S P rd wr Can R Γ (.execute e (rs.map (·.name)) us) (.stmt a (Flow.append (as.foldr .stmt .done) (.stmt d (rs.foldr (fun x f => .stmt x.place f) .done)))) Γ
  | call {Γ Γ' : Scene} {n : String} {p : Procedure} {args : List Argument} {as as' as'' : List α} {hs : List (Handed × String)} {cs cs' : List Copy} {save : String → String}
      {outs : List (String × String × Ty)} {f : Flow α} : Γ.procs.lookup n = some p → Γ.depth + 1 < depthLimit → p.params.length = args.length → Γ.zone = none → (∀ a ∈ args, a.Uses rd) →
      Calls (W.frozen S) S P wr Can R Γ as as' (p.params.zip args) hs cs save → Backs W P Can R Γ Γ' p.params args as'' cs' save outs →
      (∀ C, Matched W S P rd wr Can R (Γ.called hs C) p.body f { Γ' with callers := C }) → Γ'.funs = Γ.funs → Γ'.saved = Γ.saved → Γ'.zone = none → (∀ x ∈ Γ.vars, Spares R (save x.1) f) →
      Matched W S P rd wr Can R Γ (.call n args) (Flow.append (Flow.append (as.foldr .stmt .done) (as'.foldr .stmt .done)) (f.append (as''.foldr .stmt .done))) { Γ with procs := Γ'.procs, holds := Γ'.holds }
  | committed {Γ Γ' : Scene} {p : Code} {f : Flow α} : Γ.saved = none → (∀ v, Matched W S P rd wr Can R { Γ with saved := some v } p f { Γ' with saved := some v }) →
      Matched W S P rd wr Can R Γ (.seq .start (.seq p .commit)) f { Γ' with saved := none }
  | undone {Γ Γ' : Scene} {p : Code} {f : Flow α} {ss : List Tree.Saved} {as bs : List α} : Γ.saved = none → Undoes W S P R Γ ss as bs f → Γ.callers = [] → Γ'.callers = [] →
      Γ'.funs = Γ.funs → Γ'.zone = Γ.zone → p.Calm W Γ.procs →
      (∀ v, Sim W.still (Level W.still S P wr { Γ with saved := some v }) (Level W.still S P wr { Γ' with saved := some v }) (readsAny Can (W.still.Off P) R W.there S) p f) →
      Matched W S P rd wr Can R Γ (.seq .start (.seq p .rollback)) (Flow.append (as.foldr .stmt .done) (Flow.append f (bs.foldr .stmt .done))) { Γ' with saved := none, holds := Γ.holds }
  | passed {Γ : Scene} {what name : String} : Γ.saved = none → (∀ m, ¬ W.refuses m (.passed what name)) → Matched W S P rd wr Can R Γ (.passed what name) .done Γ
  | function {Γ : Scene} {n : String} {mode : CreateMode} {temp : Bool} {d : FunDef} : Creates Γ n mode temp →
      ((temp = true ∧ d.body.mentions = [] ∧ d.body.Meets (.known Γ.funs)) ∨ ∀ m, ¬ W.refuses m (.function n d)) → Matched W S P rd wr Can R Γ (.function n mode temp d) .done { Γ with funs := (n, d) :: Γ.funs }
  | procedure {Γ : Scene} {n : String} {d : Procedure} : Γ.saved = none → (∀ m, ¬ W.refuses m (.procedure n d)) →
      Matched W S P rd wr Can R Γ (.procedure n .replace d.params d.body) .done { Γ with procs := (n, d) :: Γ.procs }
  | outside {Γ : Scene} {name : String} {text : Option Expr} {args : List Expr} {ts ns : List String} {f : Flow α} :
      Sim W (Level W S P wr Γ) (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (.outside name text args ts ns) f → Matched W S P rd wr Can R Γ (.outside name text args ts ns) f Γ
  | holds {Γ Γ' : Scene} {p : Code} {f : Flow α} {J : AtPlace} : Matched W S P rd wr Can R Γ p f Γ' →
      (∀ {n m t s u}, Like (W.frozen S) S P wr Γ m s → p.Run W n m (.on t) → Like (W.frozen S) S P wr Γ' t u → (∀ k, Spares R k f → s.lookup k = none → u.lookup k = none) → J.Met t.tables) → Matched W S P rd wr Can R Γ p f { Γ' with holds := J }
  | alike {Γ Γ' : Scene} {p q : Code} {f : Flow α} : (∀ n m o, p.Run W n m o → q.Run W n m o) → Matched W S P rd wr Can R Γ q f Γ' → Matched W S P rd wr Can R Γ p f Γ'

/-- The conditions of `test_like` are asked where nothing that was there before changes. -/
theorem test_still {rd : String → Prop} (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) {c : α} (hu : (R.cond c).Meets (.within rd))
    (hW : (W.frozen S).Timely Γ (Can c) fun N m => (W.frozen S).Eval N m (R.cond c)) (hv : VarTypes.Sees (R.vars c) Γ) : SimTest W (Level W S P wr Γ) (readsAny Can (W.Off P) R W.there S) (R.cond c) c := by
  intro m s hm m' M ha hM b hb
  rw [test_same hS (hm.ages ha).1.choose_spec.2.wrote hu] at hb
  obtain ⟨t, h1, h2⟩ := test_like (W := W.frozen S) (fun _ => rfl) hP hW hv m s (Level.frozen.1 hm) m' M ha hM b hb
  exact ⟨t, Level.frozen.2 h1, h2⟩

/-- **Everything a straight script can do, the statements read for it can do, or they can fail** — if no view that it reads depends on a table that it writes (`World.Still`; `still_of_reads` derives it from the
dependencies). A statement may ask for the current time: it runs under one of the meanings its place may have (`readsAny`), and `straight_choice` gives one meaning for every place of the run. What else is asked of the
script is in `Matched`.

題名: 文、DECLARE、SET、IF、RAISE、ブロック、普通には終わらないハンドラー、繰り返し、`EXECUTE IMMEDIATE`、CALL、トランザクション、行も列も変えない文からなるスクリプトを、繰り返しは回数だけ並べ、文字列の文と手続きの本体はその場所に書いて読み、変数の値がどれもそのまま保存される型で、代入を読んだ式が書かれた代入のすることを許し、契約で扱う文の書かれたとおりにすることを読んだ文が許し（これは示さずに仮定する。`Matched.outside`）、
どの文にも、どの時刻の結果を許す意味もあり、スクリプトが読むビューの内容がスクリプトの書くもので変わらないなら、書かれたスクリプトが普通に終わるとき、
読んだものも、同じテーブルと変数の値で普通に終わりうるか、失敗しうる。書かれたスクリプトが失敗するとき、読んだものも失敗しうる

変数:
* `W` — スクリプトの周り
* `rd` — スクリプトが読む名前
* `wr` — スクリプトが書く名前
* `S` — 前からあるものの内容
* `P` — 変数のテーブルの名前であること
* `R` — 読んだ部分
* `Can` — 場所ごとの、選べる意味
* `Γ` — 前に見えるもの
* `Γ'` — 後に見えるもの
* `p` — 書かれたスクリプト
* `f` — 読んだスクリプト -/
theorem straight_sim (hC : ∀ a k, ∃ M, Can a k M) {rd : String → Prop} (hS : W.Still rd wr S) (hP : ∀ M n r, P n = true → ¬ S M n r) {Γ Γ' : Scene} {p : Code} {f : Flow α}
    (h : Matched W S P rd wr Can R Γ p f Γ') : Sim W (Level W S P wr Γ) (Level W S P wr Γ') (readsAny Can (W.Off P) R W.there S) p f := by
  have same : (W.frozen S).Fixed S := fun _ => rfl
  induction h with
  | skip => exact .skip
  | seq _ _ h1 h2 => exact h1.seq h2
  | raise => exact .raise
  | ifs hu hW hv _ _ h1 h2 => exact .ifs (test_still hS hP hu hW hv) h1 h2
  | block _ hN h1 => exact .block (fun _ _ _ _ h h' => h'.map rfl fun _ h' => h.1.choose_spec.2.leave h' hN) h1
  | guarded _ hN hh hg hr h1 => exact .guarded (fun _ _ _ _ h h' => h'.map rfl fun _ h' => h.1.choose_spec.2.leave h' hN) h1 hh (unread_fails hC hg hr)
  | dead hp hf hr => exact fun _ _ s _ => ⟨fun _ ht => absurd ht (hp _ _ _), fun _ _ _ => unread_fails hC hf hr s⟩
  | tables hu hu' hb hW hc hi hr => exact .leaf hS hu (sim_many same hP hW hc hi hr hu' hb)
  | alter hu hu' hw hs hq hW hc hi hr => exact .leaf hS ⟨hu, hu'⟩ (sim_altered same hP hs hq hW hc hi hr hw)
  | set hu hW hv hs hbt hbc hb hT hn hP' hq hy => exact .leaf hS hu (sim_sets same hP hW hv hs hbt hbc hb hT hn hP' hq (steady_ok hy))
  | fields hu hW hv hs hbt hbc hT hd hn hP' hq => exact .leaf hS hu (sim_fields same hP hW hv hs hbt hbc hT hd hn hP' fun u hu => ⟨(hq u hu).1, steady_ok (hq u hu).2⟩)
  | declare hu hg hc hd hn hP' hq hy => exact .leaf hS hu (sim_declares same hP hg hc hd hn hP' hq (steady_ok hy))
  | whilstLast hu hW hv hg => exact .whilst_last (test_still hS hP hu hW hv) hg
  | whilstTurn hu hW hv _ hN _ h1 h2 => exact .whilst_turn (test_still hS hP hu hW hv) h1 (fun _ _ _ _ h h' => h'.map rfl fun _ h' => h.1.choose_spec.2.leave h' hN) h2
  | repeatsLast _ hN hu hW hv hg h1 => exact .repeats_last (test_still hS hP hu hW hv) hg h1 fun _ _ _ _ h h' => h'.map rfl fun _ h' => h.1.choose_spec.2.leave h' hN
  | repeatsTurn _ hN hu hW hv _ h1 h2 => exact .repeats_turn (test_still hS hP hu hW hv) h1 (fun _ _ _ _ h h' => h'.map rfl fun _ h' => h.1.choose_spec.2.leave h' hN) h2
  | loopLast _ hN hu hW hv hg h1 => exact .loop_last (test_still hS hP hu hW hv) h1 (fun _ _ _ _ h h' => h'.map rfl fun _ h' => h.1.choose_spec.2.leave h' hN) hg
  | loopTurn _ hu hW hv _ hN _ h1 h2 h3 => exact .loop_turn (test_still hS hP hu hW hv) h1 h2 (fun _ _ _ _ h h' => h'.map rfl fun _ h' => h.1.choose_spec.2.leave h' hN) h3
  | each hu hrow hq hy hx hP' hl hf _ h1 => exact sim_each hC (fun N m r hw hM h => hrow N m r hM (listed_same hS hw hu ▸ h)) hq hy hx hP' hl hf h1
  | hold hn _ h1 => exact .hold (fun _ _ h => h.1.choose_spec.2.unseen hn) h1
  | zone hu he hz => exact .leaf hS hu (.zone he hz (fun m s h => h.map rfl fun _ h => ⟨h.tables, h.clean, h.scope, h.names, h.vars, h.funs, h.rest, h.saved, rfl, h.wrote, h.holds⟩) fun _ _ _ => Level.ages)
  | execute he hu ht hd hr _ hf hg hk h1 => exact sim_execute hS hP ht he hu hd hr h1 hf hg hk
  | lookup he hu ht hd hr hq hs hv hW => exact sim_lookup hS hP ht he hu hd hr hq hs hv hW
  | into he hu ht hd hr hq hv hW hf hx => exact sim_into hS hP ht he hu hd hr hq hv hW hf hx
  | intos he hu ht hd hr hq hv hW hs hq' hty hty' hn hnv h0 hnd hx hf => exact sim_intos hS hP ht he hu hd hr hq hv hW hs hq' hty hty' hn hnv h0 hnd hx hf
  | call hl hd ha hz hu hc hb _ hf hg hz' hk h1 => exact sim_call hS hl hd ha hz hu hc hb h1 hf hg hz' hk
  | committed hs _ h1 => exact sim_committed hs h1
  | undone hs hu hc hc' hf hz hq h1 => exact sim_undone hC hs hu hc hc' hf hz hq h1
  | passed hs h => exact sim_passed hs h
  | function hc h => exact sim_function hc h
  | procedure hs h => exact sim_procedure hs h
  | outside h => exact h
  | holds _ hj h1 =>
    exact fun n m s hm => ⟨fun t ht => ((h1 n m s hm).1 t ht).imp_left fun ⟨u, h2, ⟨⟨st, hw, h3⟩, h4⟩⟩ => ⟨u, h2, ⟨⟨st, hw, ⟨h3.tables, h3.clean, h3.scope, h3.names, h3.vars, h3.funs, h3.rest, h3.saved, h3.zone, h3.wrote,
      hj (Like.frozen.1 hm.1.choose_spec.2) ht (Like.frozen.1 h3) fun k hk e => (worn_none hw).2 (ends_none hk h2 ((worn_none hm.1.choose_spec.1).1 e))⟩⟩, h4⟩⟩, (h1 n m s hm).2⟩
  | alike hq _ h1 => exact fun n m s hm => ⟨fun t ht => (h1 n m s hm).1 t (hq _ _ _ ht), fun o ho => (h1 n m s hm).2 o (hq _ _ _ ho)⟩

/-! ### One meaning for every place -/

/-- 意味: `ss` が、時刻 `n` から始まって後戻りしない時刻の並びで、最後が `k` であること。空なら、`k` は `n`。 -/
def Rises : Nat → List Nat → Nat → Prop
  | n, [], k => k = n
  | n, s :: ss, k => n ≤ s ∧ Rises s ss k

variable {g : Nat → String → List Value → Prop} {G : Meaning → String → List Value → Prop}

theorem Rises.bound : ∀ {l : List Nat} {n k : Nat}, Rises n l k → n ≤ k ∧ ∀ x ∈ l, x ≤ k
  | [], _, _, h => ⟨Nat.le_of_eq h.symm, nofun⟩
  | _ :: _, _, _, h => ⟨Nat.le_trans h.1 h.2.bound.1, fun _ hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h.2.bound.1) (h.2.bound.2 _)⟩

/-- 意味: ある時刻に消えていてよい行が、その時刻に選べるどの意味の、読む文の前にも、消えてよいこと。 -/
def Drops (Can : α → Nat → Meaning → Prop) (R : Parts α) (g : Nat → String → List Value → Prop) (G : Meaning → String → List Value → Prop) : Prop := ∀ a k M, Can a k M → R.read a → ∀ n r, g k n r → G M n r


theorem ends_congr {E : String → Option Bool} {μ ν : α → Meaning} : ∀ (f : Flow α), (∀ a ∈ f.places, μ a = ν a) → ∀ {s : State} {o : Out State},
    f.Ends (losing G (Parts.under R μ) E S) s o → f.Ends (losing G (Parts.under R ν) E S) s o
  | .done, _, _, _, h | .raise .., _, _, _, h => h
  | .stmt a r, he, s, o, h => by
    have e : (losing G (Parts.under R μ) E S).step a = (losing G (Parts.under R ν) E S).step a := by
      simp only [losing, reads, Parts.under, he a List.mem_cons_self]
    exact h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, e ▸ h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, e ▸ h1, ends_congr r (fun a h => he a (List.mem_cons_of_mem _ h)) h2⟩
  | .ifs c _ _ yes no r, he, s, o, h => by
    have e : (losing G (Parts.under R μ) E S).test c = (losing G (Parts.under R ν) E S).test c := by
      simp only [losing, reads, Parts.under, he c List.mem_cons_self]
    have go : ∀ {o}, Control.choice (losing G (Parts.under R μ) E S) c (yes.Ends (losing G (Parts.under R μ) E S)) (no.Ends (losing G (Parts.under R μ) E S)) s o →
        Control.choice (losing G (Parts.under R ν) E S) c (yes.Ends (losing G (Parts.under R ν) E S)) (no.Ends (losing G (Parts.under R ν) E S)) s o := fun h1 =>
      h1.imp (fun ⟨t, h2, h3⟩ => ⟨t, e ▸ h2, h3⟩) fun h1 => h1.imp (fun ⟨t, h2, h3⟩ => ⟨t, e ▸ h2, ends_congr yes (fun a h => he a (by simp [Flow.places, h])) h3⟩)
        fun ⟨t, h2, h3⟩ => ⟨t, e ▸ h2, ends_congr no (fun a h => he a (by simp [Flow.places, h])) h3⟩
    exact h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, go h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, go h1, ends_congr r (fun a h => he a (by simp [Flow.places, h])) h2⟩
  | .guarded b _ g r, he, s, o, h => by
    have go : ∀ {o}, Control.caught (b.Ends (losing G (Parts.under R μ) E S) s) (fun t => g.Ends (losing G (Parts.under R μ) E S) t) o →
        Control.caught (b.Ends (losing G (Parts.under R ν) E S) s) (fun t => g.Ends (losing G (Parts.under R ν) E S) t) o := fun h1 =>
      h1.imp (fun ⟨t, h2, h3⟩ => ⟨t, ends_congr b (fun a h => he a (by simp [Flow.places, h])) h2, h3⟩)
        fun ⟨t, h2, h3⟩ => ⟨t, ends_congr b (fun a h => he a (by simp [Flow.places, h])) h2, ends_congr g (fun a h => he a (by simp [Flow.places, h])) h3⟩
    exact h.imp (fun ⟨t, h1, h2⟩ => ⟨t, h1, go h2⟩) fun ⟨t, h1, h2⟩ => ⟨t, go h1, ends_congr r (fun a h => he a (by simp [Flow.places, h])) h2⟩

/-- 意味: 場所ごとに、選べる時刻と意味を 1 つずつ選んだもの `κ` で、`l` の場所の時刻が `n` から `k` まで後戻りせず、`Q` であるものがあること。 -/
def Got (Can : α → Nat → Meaning → Prop) (n : Nat) (l : List α) (k : Nat) (Q : (α → Nat × Meaning) → Prop) : Prop :=
  ∃ κ : α → Nat × Meaning, (∀ a, Can a (κ a).1 (κ a).2) ∧ Rises n (l.map fun a => (κ a).1) k ∧ Q κ

/-- 意味: `Q` が、`l` の場所での選び方だけによること。 -/
def Rests (l : List α) (Q : (α → Nat × Meaning) → Prop) : Prop := ∀ κ κ', (∀ a ∈ l, κ a = κ' a) → Q κ → Q κ'

theorem rises_append : ∀ {l l' : List Nat} {n j k : Nat}, Rises n l j → Rises j l' k → Rises n (l ++ l') k
  | [], _, _, _, _, rfl, h => h
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, rises_append h.2 h'⟩

theorem rises_const (k : Nat) : ∀ l : List α, Rises k (l.map fun _ => k) k
  | [] => rfl
  | _ :: l => ⟨Nat.le_refl _, rises_const k l⟩

theorem Rises.sorted : ∀ {l : List Nat} {n k : Nat}, Rises n l k → (n :: l).Pairwise (· ≤ ·)
  | [], _, _, _ => List.pairwise_singleton ..
  | s :: l, n, _, h => by
    have h1 := h.2.sorted
    refine List.pairwise_cons.2 ⟨fun x hx => ?_, h1⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact Nat.le_trans h.1 ((List.pairwise_cons.1 h1).1 x hx)

theorem Got.mono {n k : Nat} {l : List α} {Q Q' : (α → Nat × Meaning) → Prop} (h : Got Can n l k Q) (hq : ∀ κ, Q κ → Q' κ) : Got Can n l k Q' :=
  h.imp fun _ h => ⟨h.1, h.2.1, hq _ h.2.2⟩

/-- Two choices are put together: the first on `l`, the second elsewhere. -/
theorem Got.append {n j k : Nat} {l l' : List α} {Q Q' : (α → Nat × Meaning) → Prop} (h : Got Can n l j Q) (h' : Got Can j l' k Q') (hd : ∀ a ∈ l, a ∉ l') (hq : Rests l Q) (hq' : Rests l' Q') :
    Got Can n (l ++ l') k fun κ => Q κ ∧ Q' κ := by
  classical
  obtain ⟨μ, h1, h2, h3⟩ := h
  obtain ⟨ν, h4, h5, h6⟩ := h'
  have e : ∀ a ∈ l, μ a = (fun a => if a ∈ l then μ a else ν a) a := fun a h => by simp [h]
  have e' : ∀ a ∈ l', ν a = (fun a => if a ∈ l then μ a else ν a) a := fun a h => by simp only [ite_eq_right fun h' => hd a h' h]
  refine ⟨fun a => if a ∈ l then μ a else ν a, fun a => ?_, ?_, hq _ _ e h3, hq' _ _ e' h6⟩
  · dsimp only
    split
    · exact h1 a
    · exact h4 a
  · rw [List.map_append]
    refine rises_append (j := j) ?_ ?_
    · rw [← List.map_congr_left fun a h => congrArg Prod.fst (e a h)]; exact h2
    · rw [← List.map_congr_left fun a h => congrArg Prod.fst (e' a h)]; exact h5

/-- The places a run does not come to get its last time. -/
theorem Got.fill (hC : ∀ a k, ∃ M, Can a k M) (k : Nat) (l : List α) : Got Can k l k fun _ => True :=
  ⟨fun a => (k, (hC a k).choose), fun a => (hC a k).choose_spec, rises_const k l, trivial⟩

theorem Got.one (hC : ∀ a k, ∃ M, Can a k M) {a : α} {n k : Nat} {M : Meaning} (hk : n ≤ k) (hM : Can a k M) : Got Can n [a] k fun κ => (κ a).2 = M := by
  classical
  refine ⟨fun b => if b = a then (k, M) else (k, (hC b k).choose), fun b => ?_, ⟨?_, ?_⟩, by simp⟩
  · dsimp only
    split
    · rename_i e; rw [e]; exact hM
    · exact (hC b k).choose_spec
  · simpa using hk
  · simp [Rises]

theorem rests_ends {E : String → Option Bool} {f : Flow α} {s : State} {o : Out State} : Rests f.places fun κ => f.Ends (losing G (Parts.under R fun a => (κ a).2) E S) s o :=
  fun _ _ h h1 => ends_congr f (fun a ha => congrArg Prod.snd (h a ha)) h1

theorem rests_true {l : List α} : Rests l fun _ => True := fun _ _ _ h => h

theorem rests_one {a : α} {M : Meaning} : Rests [a] fun κ => (κ a).2 = M := fun κ κ' h h1 => by show (κ' a).2 = M; rw [← h a (List.mem_singleton_self a)]; exact h1

/-- **A run is a run under one choice of times and meanings.** A script without loops comes to every place at most once, so the time at which it does is one time, and the times do not go back along the places as they
stand in the script. A place the run does not come to gets a time that fits. Where a place stands twice in the read script, as in a written-out loop, the two have to be told apart first (`Nodup`).

題名: どの場所も 1 度しか現れないスクリプトで、文ごとに、前の文より早くない時刻と、その時刻に選べる意味のどれかの下で実行した結果は、場所ごとに時刻と意味を 1 つずつ選んで実行した結果であり、その時刻は、場所の並びの順に後戻りしない

変数:
* `R` — 読んだ部分
* `Can` — 場所と時刻ごとの、選べる意味
* `E` — テーブルが前からあるか
* `S` — 前の内容
* `f` — 読んだスクリプト
* `s` — 始まりの状態と時刻
* `o` — 終わり方 -/
theorem ends_choice (hG : Drops Can R g G) (hC : ∀ a k, ∃ M, Can a k M) {E : String → Option Bool} : ∀ (f : Flow α), f.places.Nodup → ∀ {s : State × Nat} {o : Out (State × Nat)}, (readsAny Can g R E S).Ends f s o →
    ∃ k x, o = x.at k ∧ Got Can s.2 f.places k fun κ => f.Ends (losing G (Parts.under R fun a => (κ a).2) E S) s.1 x
  | .done, _, s, _, h => ⟨s.2, .on s.1, h, (Got.fill hC s.2 []).mono fun _ _ => rfl⟩
  | .raise .., _, s, _, h => ⟨s.2, .fail s.1, h, (Got.fill hC s.2 []).mono fun _ _ => rfl⟩
  | .stmt a r, hd, s, o, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hd
    have ha : ∀ b ∈ [a], b ∉ r.places := fun b hb hr => h1 (List.mem_singleton.1 hb ▸ hr)
    have step : ∀ {κ : α → Nat × Meaning} {k M s st x}, (κ a).2 = M → Can a k M → s.Worn (g k) st → (reads (Parts.under R fun _ => M) E S).step a st x → (losing G (Parts.under R fun a => (κ a).2) E S).step a s x := by
      intro κ k M s st x e hM hw h
      refine ⟨st, hw.mono fun n r h hr => ?_, ?_⟩
      · show G (κ a).2 n r; rw [e]; exact hG a k M hM hr n r h
      · simp only [reads, Parts.under, e] at h ⊢; exact h
    rcases h with ⟨t, rfl, k, M, _, x, hk, hM, hw, h3, e⟩ | ⟨t, ⟨k, M, _, x, hk, hM, hw, h3, e⟩, h4⟩
    · cases x <;> cases e
      exact ⟨k, .fail _, rfl, ((Got.one hC hk hM).append (Got.fill hC k r.places) ha rests_one rests_true).mono fun κ h => .inl ⟨_, rfl, step h.1 hM hw h3⟩⟩
    · cases x <;> cases e
      obtain ⟨j, y, rfl, h5⟩ := ends_choice hG hC r h2 h4
      exact ⟨j, y, rfl, ((Got.one hC hk hM).append h5 ha rests_one rests_ends).mono fun κ h => .inr ⟨_, step h.1 hM hw h3, h.2⟩⟩
  | .ifs c x y yes no r, hd, s, o, h => by
    have hall : (((c :: yes.places) ++ no.places) ++ r.places).Nodup := by simpa [Flow.places] using hd
    obtain ⟨h1, hr, h1r⟩ := List.nodup_append.1 hall
    obtain ⟨h2, hn, h2n⟩ := List.nodup_append.1 h1
    obtain ⟨hcy, hy⟩ := List.nodup_cons.1 h2
    have dr : ∀ a ∈ (c :: yes.places) ++ no.places, a ∉ r.places := fun a ha hb => h1r a ha a hb rfl
    have dn : ∀ a ∈ c :: yes.places, a ∉ no.places := fun a ha hb => h2n a ha a hb rfl
    have dy : ∀ a ∈ [c], a ∉ yes.places := fun a ha hb => hcy (List.mem_singleton.1 ha ▸ hb)
    have test : ∀ {κ : α → Nat × Meaning} {k M s st b t}, (κ c).2 = M → Can c k M → s.Worn (g k) st → (reads (Parts.under R fun _ => M) E S).test c st b t → (losing G (Parts.under R fun a => (κ a).2) E S).test c s b t := by
      intro κ k M s st b t e hM hw h
      refine ⟨st, hw.mono fun n r h hr => ?_, ?_⟩
      · show G (κ c).2 n r; rw [e]; exact hG c k M hM hr n r h
      · simp only [reads, Parts.under, e] at h ⊢; exact h
    -- the condition and the branch
    have go : ∀ {o}, (readsAny Can g R E S).choice c ((readsAny Can g R E S).Ends yes) ((readsAny Can g R E S).Ends no) s o →
        ∃ k z, o = z.at k ∧ Got Can s.2 (Flow.ifs c x y yes no .done).places k fun κ => (Flow.ifs c x y yes no .done).Ends (losing G (Parts.under R fun a => (κ a).2) E S) s.1 z := by
      have e : (Flow.ifs c x y yes no .done).places = ([c] ++ yes.places) ++ no.places := by simp [Flow.places]
      rw [e]
      have head : ∀ {k M}, s.2 ≤ k → Can c k M → Got Can s.2 ([c] ++ yes.places) k fun κ => (κ c).2 = M := fun hk hM =>
        ((Got.one hC hk hM).append (Got.fill hC _ yes.places) dy rests_one rests_true).mono fun _ h => h.1
      have rests_head : ∀ {M : Meaning}, Rests ([c] ++ yes.places) fun κ => (κ c).2 = M := fun κ κ' h h1 => by show (κ' c).2 = _; rw [← h c (by simp)]; exact h1
      rintro o (⟨⟨t, k⟩, ⟨j, M, _, hk, hM, hw, h1, e'⟩, rfl⟩ | ⟨⟨t, k⟩, ⟨j, M, _, hk, hM, hw, h1, e'⟩, h2⟩ | ⟨⟨t, k⟩, ⟨j, M, _, hk, hM, hw, h1, e'⟩, h2⟩) <;> cases e'
      · refine ⟨k, .fail _, rfl, ?_⟩
        exact ((head hk hM).append (Got.fill hC k no.places) dn rests_head rests_true).mono fun κ h => on_pure.2 (.inl ⟨_, test h.1 hM hw h1, rfl⟩)
      · obtain ⟨j, z, rfl, h3⟩ := ends_choice hG hC yes hy h2
        refine ⟨j, z, rfl, ?_⟩
        refine (((Got.one hC hk hM).append h3 dy rests_one rests_ends).append (Got.fill hC j no.places) dn ?_ rests_true).mono fun κ h => on_pure.2 (.inr (.inl ⟨_, test h.1.1 hM hw h1, h.1.2⟩))
        exact fun _ _ h h1 => ⟨rests_one _ _ (fun a ha => h a (List.mem_append_left _ ha)) h1.1, rests_ends _ _ (fun a ha => h a (List.mem_append_right _ ha)) h1.2⟩
      · obtain ⟨j, z, rfl, h3⟩ := ends_choice hG hC no hn h2
        refine ⟨j, z, rfl, ?_⟩
        exact ((head hk hM).append h3 dn rests_head rests_ends).mono fun κ h => on_pure.2 (.inr (.inr ⟨_, test h.1 hM hw h1, h.2⟩))
    have e : (Flow.ifs c x y yes no r).places = (Flow.ifs c x y yes no .done).places ++ r.places := by simp [Flow.places]
    have dr : ∀ a ∈ (Flow.ifs c x y yes no .done).places, a ∉ r.places := by simpa [Flow.places] using dr
    rw [e]
    rcases h with ⟨t, rfl, h1⟩ | ⟨t, h1, h2⟩
    · obtain ⟨k, z, h3, h4⟩ := go h1
      cases z <;> cases h3
      exact ⟨k, .fail _, rfl, (h4.append (Got.fill hC k r.places) dr rests_ends rests_true).mono fun κ h => .inl ⟨_, rfl, on_pure.1 h.1⟩⟩
    · obtain ⟨k, z, h3, h4⟩ := go h1
      cases z <;> cases h3
      obtain ⟨j, y', rfl, h5⟩ := ends_choice hG hC r hr h2
      exact ⟨j, y', rfl, (h4.append h5 dr rests_ends rests_ends).mono fun κ h => .inr ⟨_, on_pure.1 h.1, h.2⟩⟩
  | .guarded b x q r, hd, s, o, h => by
    have hall : ((b.places ++ q.places) ++ r.places).Nodup := by simpa [Flow.places] using hd
    obtain ⟨h1, hr, h1r⟩ := List.nodup_append.1 hall
    obtain ⟨hb, hg, h2g⟩ := List.nodup_append.1 h1
    have dg : ∀ a ∈ b.places, a ∉ q.places := fun a ha hb => h2g a ha a hb rfl
    have go : ∀ {o}, Control.caught ((readsAny Can g R E S).Ends b s) ((readsAny Can g R E S).Ends q) o →
        ∃ k z, o = z.at k ∧ Got Can s.2 (Flow.guarded b x q .done).places k fun κ => (Flow.guarded b x q .done).Ends (losing G (Parts.under R fun a => (κ a).2) E S) s.1 z := by
      have e : (Flow.guarded b x q .done).places = b.places ++ q.places := by simp [Flow.places]
      rw [e]
      rintro o (⟨t, h1, rfl⟩ | ⟨t, h1, h2⟩) <;> obtain ⟨k, z, h3, h4⟩ := ends_choice hG hC b hb h1 <;> cases z <;> cases h3
      · exact ⟨k, .on _, rfl, (h4.append (Got.fill hC k q.places) dg rests_ends rests_true).mono fun κ h => on_pure.2 (.inl ⟨_, h.1, rfl⟩)⟩
      · obtain ⟨j, y, rfl, h5⟩ := ends_choice hG hC q hg h2
        exact ⟨j, y, rfl, (h4.append h5 dg rests_ends rests_ends).mono fun κ h => on_pure.2 (.inr ⟨_, h.1, h.2⟩)⟩
    have e : (Flow.guarded b x q r).places = (Flow.guarded b x q .done).places ++ r.places := by simp [Flow.places]
    have dr : ∀ a ∈ (Flow.guarded b x q .done).places, a ∉ r.places := by
      have e' : (Flow.guarded b x q .done).places = b.places ++ q.places := by simp [Flow.places]
      rw [e']; exact fun a ha hb => h1r a ha a hb rfl
    rw [e]
    rcases h with ⟨t, rfl, h1⟩ | ⟨t, h1, h2⟩
    · obtain ⟨k, z, h3, h4⟩ := go h1
      cases z <;> cases h3
      exact ⟨k, .fail _, rfl, (h4.append (Got.fill hC k r.places) dr rests_ends rests_true).mono fun κ h => .inl ⟨_, rfl, on_pure.1 h.1⟩⟩
    · obtain ⟨k, z, h3, h4⟩ := go h1
      cases z <;> cases h3
      obtain ⟨j, y', rfl, h5⟩ := ends_choice hG hC r hr h2
      exact ⟨j, y', rfl, (h4.append h5 dr rests_ends rests_ends).mono fun κ h => .inr ⟨_, on_pure.1 h.1, h.2⟩⟩

/-! ### The theorem -/

/-- **One time and one meaning for every place.** The times do not go back along the places `l` as they stand in the script: this is what the goals ask of the clock (`Core.MomentsFit.ordered`), when the clock at a later
index is not earlier (`World.meaning`).

意味: `τ` が場所ごとの時刻で、`μ` が場所ごとの、その時刻に選べる意味で、`l` の順に、時刻が `n` から後戻りしないこと。 -/
structure Chosen (Can : α → Nat → Meaning → Prop) (n : Nat) (l : List α) (τ : α → Nat) (μ : α → Meaning) : Prop where
  can : ∀ a, Can a (τ a) (μ a)
  ordered : (n :: l.map τ).Pairwise (· ≤ ·)

/-- 題名: 読んだスクリプトが、文ごとに選べる時刻と意味のどれかの下で、書かれたスクリプトのすることを許し、どの場所も 1 度しか現れないなら、書かれたスクリプトのどの実行にも、場所ごとに 1 つずつの、後戻りしない時刻と、
その時刻の意味の選び方があって、その意味の下で読んだものが、同じように終わりうるか、失敗しうる

変数:
* `W` — スクリプトの周り
* `L` — 始まりの状態の対応
* `L'` — 終わりの状態の対応
* `S` — 前からあるものの内容
* `R` — 読んだ部分
* `Can` — 場所と時刻ごとの、選べる意味
* `p` — 書かれたスクリプト
* `f` — 読んだスクリプト
* `n` — 追う深さ
* `m` — 書かれたスクリプトの始まりの状態
* `s` — 読んだものの始まりの状態と時刻 -/
theorem straight_choice {E : String → Option Bool} {L L' : Memory → State × Nat → Prop} {p : Code} {f : Flow α} (h : Sim W L L' (readsAny Can g R E S) p f) (hG : Drops Can R g G) (hC : ∀ a k, ∃ M, Can a k M)
    (hd : f.places.Nodup) {n : Nat} {s : State × Nat} (hm : L m s) :
    (∀ t, p.Run W n m (.on t) → ∃ τ μ, Chosen Can s.2 f.places τ μ ∧
        ((∃ u, f.Ends (losing G (Parts.under R μ) E S) s.1 (.on u.1) ∧ L' t u ∧ s.2 ≤ u.2 ∧ ∀ a ∈ f.places, τ a ≤ u.2) ∨ ∃ u, f.Ends (losing G (Parts.under R μ) E S) s.1 (.fail u))) ∧
      ∀ o, p.Run W n m o → o.halts → ∃ τ μ, Chosen Can s.2 f.places τ μ ∧ ∃ u, f.Ends (losing G (Parts.under R μ) E S) s.1 (.fail u) := by
  obtain ⟨h1, h2⟩ := h n m s hm
  refine ⟨fun t ht => ?_, fun o ht ho => ?_⟩
  · rcases h1 t ht with ⟨u, h3, h4⟩ | ⟨u, h3⟩ <;> obtain ⟨k, x, e, κ, h5, h6, h7⟩ := ends_choice hG hC f hd h3 <;> cases x <;> cases e
    · exact ⟨_, _, ⟨h5, h6.sorted⟩, .inl ⟨(_, k), h7, h4, h6.bound.1, fun a ha => h6.bound.2 _ (List.mem_map_of_mem ha)⟩⟩
    · exact ⟨_, _, ⟨h5, h6.sorted⟩, .inr ⟨_, h7⟩⟩
  · obtain ⟨u, h3⟩ := h2 _ ht ho
    obtain ⟨k, x, e, κ, h5, h6, h7⟩ := ends_choice hG hC f hd h3
    cases x <;> cases e
    exact ⟨_, _, ⟨h5, h6.sorted⟩, _, h7⟩

/-- The script may start with tables in its state: those of its own from before, whose rows can go (`Translate.Opened`). -/
theorem Like.opened {F : List (String × FunDef)} {O : State} (hO : ∀ n, P n = true → O.lookup n = none) (hw : Wrote wr O) : Level W S P wr (.first F O) { funs := F, tables := O } (O, 0) :=
  Like.level (s := (_, _)) ⟨fun _ => .inl rfl, hO, rfl, .nil, nofun, rfl, rfl, rfl, rfl, ⟨hw, nofun⟩, AtPlace.since_met O⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- 題名: スクリプトの始まりでは、まだ何も書いていない -/
theorem Like.start {F : List (String × FunDef)} : Level W S P wr (.first F) { funs := F } ([], 0) := Like.opened (fun _ _ => rfl) fun _ h => absurd rfl h

theorem run_skip {n : Nat} {m : Memory} {o : Outcome} : Code.skip.Run W n m o ↔ o = .on m := by cases n <;> exact Iff.rfl

/-- 題名: 書いたテーブルの内容の条件を弱めた所から始めても対応するなら、弱める前の所から始めても対応する

変数:
* `W` — スクリプトの周り
* `S` — 前からあるものの内容
* `P` — 書かれたテーブルのものでない名前
* `rd` — 読む名前
* `wr` — 書く名前
* `Can` — 場所ごとの、選べる意味
* `R` — 読んだ部分
* `Γ`、`Γ'` — 前と後に見えるもの
* `I` — 弱めた条件
* `p` — 書かれた文
* `f` — 読んだ文 -/
theorem Matched.weaker {rd : String → Prop} {Can : α → Nat → Meaning → Prop} {R : Parts α} {Γ Γ' : Scene} {p : Code} {f : Flow α} {I : AtPlace} (hw : ∀ n x, Γ.holds n x → I n x) (h : Matched W S P rd wr Can R { Γ with holds := I } p f Γ') : Matched W S P rd wr Can R Γ p f Γ' := by
  have h1 : Matched W S P rd wr Can R Γ .skip .done { Γ with holds := I } := .holds .skip fun hm hr _ _ => by
    have := hm.holds
    cases (run_skip.1 hr)
    exact fun n => hw n _ (this n)
  exact .alike (q := .seq .skip p) (fun _ m _ h3 => run_seq.2 (.inl ⟨m, run_skip.2 rfl, h3⟩)) (.seq h1 h)

/-! ## The list without branches -/

/-- **From the script as it is written to the list of statements**. Nothing is asked for in states that no run reaches, so scripts with variables and with tables they make are covered. The statements of the list carry
the meanings chosen for their places, so the list depends on the choice (`ws μ`); what is shown for the list under every choice whose times do not go back is shown for the script. A RETURN ends the script with success; the premise is about the script without RETURN (`Code.trail`), in which what a RETURN skips stands in the branches that go on.

題名: どの場所も 1 度しか現れないなら、書かれたスクリプトのどの実行にも、場所ごとに 1 つずつの、後戻りしない時刻と、その時刻の意味の選び方があって、書かれたスクリプトが普通に、または RETURN で終わるとき、
分岐のために書いた文の並びも、同じテーブルで成功するか、失敗しうる。書かれたスクリプトが失敗するとき、並びも失敗しうる

変数:
* `W` — スクリプトの周り
* `P` — 変数のテーブルの名前であること
* `R` — 読んだ部分
* `Can` — 場所と時刻ごとの、選べる意味
* `name` — 条件の変数の名前
* `p` — 書かれたスクリプト
* `r` — 読んだスクリプト
* `ops` — 分岐の無い並び
* `k` — 次に使える番号
* `ws` — 意味の選び方ごとの、並びの要素ごとに書いた文の、読んだもの
* `b` — 始まりに分かっていること
* `L'` — 始まりの状態の対応
* `L` — 終わりの状態の対応
* `F` — 関数の定義
* `n` — 追う深さ -/
theorem sim_permits {F : List (String × FunDef)} {name : Nat → String} {p : Code} {r : Flow α} {ops : List (Control.Op α)} {k : Nat} {ws : (α → Meaning) → List (Meaning × VarTypes × Original)} {b : Place}
    {L' L : Memory → State × Nat → Prop} (hs : Sim W L' L (readsAny Can g R W.there S) p.trail r) (h0 : L' { funs := F } ([], 0)) (hd : r.places.Nodup)
    (hG : Drops Can R g G) (hC : ∀ a k, ∃ M, Can a k M) (hF : ∀ i, P (name i) = true)
    (hN : ∀ i j, name i = name j → i = j) (hP : ∀ M n r, P n = true → ¬ S M n r) (hr : r.flat none 0 = .ok (ops, k))
    (h : ∀ τ μ, Chosen Can 0 r.places τ μ → ∃ q, Control.Op.All (Parts.under R μ) name P b ops (ws μ) q)
    (hg : ∀ τ μ, Chosen Can 0 r.places τ μ → SteadyValues G (ws μ)) (hb : b.flags = []) (hv : ∀ n, b.vars n = none) (ht : b.tables.Hold W.there S []) (n : Nat) :
    (∀ t, p.Succeeds W n { funs := F } t → ∃ τ μ, Chosen Can 0 r.places τ μ ∧ ((∃ u u', L t u ∧ u.1.More P W.there S u' ∧ Original.Wears W.there S G [] (ws μ) (u', none)) ∨
        ∃ u' e, Original.Wears W.there S G [] (ws μ) (u', some e))) ∧
      ∀ t, p.Run W n { funs := F } (.failed t) → ∃ τ μ, Chosen Can 0 r.places τ μ ∧ ∃ u' e, Original.Wears W.there S G [] (ws μ) (u', some e) := by
  have go : ∀ τ μ, Chosen Can 0 r.places τ μ → (∀ t, r.Ends (losing G (Parts.under R μ) W.there S) [] (.on t) → ∃ t', Original.Wears W.there S G [] (ws μ) (t', none) ∧ t.More P W.there S t') ∧
      ∀ t, r.Ends (losing G (Parts.under R μ) W.there S) [] (.fail t) → ∃ t' e, Original.Wears W.there S G [] (ws μ) (t', some e) := by
    intro τ μ hμ
    obtain ⟨q, h⟩ := h τ μ hμ
    exact written_permits hP (losing_does _ _ _ G) hF hN hr h hb (fun n t h => by rw [hv n] at h; cases h) (hg τ μ hμ) (fun _ _ => rfl) (.empty hv) ht
  obtain ⟨h3, h4⟩ := straight_choice hs hG hC hd (n := n) h0
  refine ⟨fun t hk => ?_, fun t hk => ?_⟩
  · obtain ⟨τ, μ, hμ, h5⟩ : ∃ τ μ, Chosen Can 0 r.places τ μ ∧ ((∃ u, r.Ends (losing G (Parts.under R μ) W.there S) [] (.on u.1) ∧ L t u) ∨ ∃ u, r.Ends (losing G (Parts.under R μ) W.there S) [] (.fail u)) := by
      rcases succeeds_trail hk with h | ⟨o, h, ho⟩
      · obtain ⟨τ, μ, h1, h2⟩ := h3 t h; exact ⟨τ, μ, h1, h2.imp_left fun ⟨u, a, b, _⟩ => ⟨u, a, b⟩⟩
      · obtain ⟨τ, μ, h1, h2⟩ := h4 o h ho; exact ⟨τ, μ, h1, .inr h2⟩
    refine ⟨τ, μ, hμ, ?_⟩
    rcases h5 with ⟨u, h5, h6⟩ | ⟨u, h5⟩
    · obtain ⟨u', h7, h8⟩ := (go τ μ hμ).1 u.1 h5
      exact .inl ⟨u, u', h6, h8, h7⟩
    · exact .inr ((go τ μ hμ).2 u h5)
  · obtain ⟨τ, μ, hμ, u, h5⟩ := h4 _ (failed_trail hk) trivial
    exact ⟨τ, μ, hμ, (go τ μ hμ).2 u h5⟩

end Flowtract.GoogleSql.Tree.Reference

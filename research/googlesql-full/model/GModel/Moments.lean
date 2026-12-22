import GModel.Early

/-!
# Conditions applied at a later moment, for every operator

`GModel.Early` speaks about expressions on rows. This file states, for **every** operator, what
a plan may compute early, in one form: at any moment an operator may be computed on any table
its input can be at some moment (`Rel.Moment.op`). At that moment a filter, a join condition or
a LIMIT may have dropped all, some or none of the rows it drops in the end (`Part`), and the
reduction of a subquery to one value may still be missing. A row that is met before its join, or
before its aggregate or window, has NULL in the columns that do not exist yet (an expression
that reads them may give an error that cannot occur).

It is a reference only: `Cases/Holes.lean` has failures of it that the model does not permit.
**Not proved: that it contains every failure the model permits, or those of `GModel.Early`.** So
it is not called the widest reading. It is no claim about BigQuery either.
-/

namespace GModel

/-- The operator alone, on given inputs. -/
def Rel.on (t : Nat → List Row) : Rel → Rel
  | .table n => .table n
  | .values rows => .values rows
  | .filter e _ => .filter e (.values (t 0))
  | .project es _ => .project es (.values (t 0))
  | .join k wl wr c _ _ => .join k wl wr c (.values (t 0)) (.values (t 1))
  | .agg keys aggs _ => .agg keys aggs (.values (t 0))
  | .window part order f _ => .window part order f (.values (t 0))
  | .unnest e o _ => .unnest e o (.values (t 0))
  | .union _ _ => .union (.values (t 0)) (.values (t 1))
  | .distinct _ => .distinct (.values (t 0))
  | .limit order n _ => .limit order n (.values (t 0))
  | .apply k need sub _ => .apply k need sub (.values (t 0))
  | .volatile _ => .volatile (.values (t 0))

/-- The rows there may be while a condition is being applied: any part of the rows it drops, with
all the rows it keeps or, computed apart, without them. -/
inductive Part (kept dropped : List Row) : List Row → Prop
  | mixed {s} : s.Sublist dropped → Part kept dropped (kept ++ s)
  | apart {s} : s.Sublist dropped → Part kept dropped s

/-- `q` can be the table `t` at some moment. -/
inductive Rel.Moment (w : World) (ch : Choice) (db : Database) : Rel → List Nat → Row → List Row → Prop
  /-- Every operator is computed on what its inputs are at some moment. -/
  | op {q p out} (t : Nat → List Row) : (∀ q' i, (q', i) ∈ q.inputs → Moment w ch db q' (i :: p) out (t i)) →
      Moment w ch db q p out ((q.on t).den w ch db p out).rows
  | filter {e q p out t s} : Moment w ch db q (0 :: p) out t →
      Part (t.filter fun r => (e.den w (out ++ r)).val.isTrue) (t.filter fun r => !(e.den w (out ++ r)).val.isTrue) s →
      Moment w ch db (.filter e q) p out s
  | limit {order n q p out t d s} : Moment w ch db q (0 :: p) out t →
      t.Perm (((Rel.limit order n (.values t)).den w ch db p out).rows ++ d) →
      Part ((Rel.limit order n (.values t)).den w ch db p out).rows d s → Moment w ch db (.limit order n q) p out s
  /-- While the condition of the join is being applied to the pairs. -/
  | pairs {k wl wr on l r p out a b s} : Moment w ch db l (0 :: p) out a → Moment w ch db r (1 :: p) out b →
      Part ((Rel.join k wl wr on (.values a) (.values b)).den w ch db p out).rows
        ((Den.pairs a b).filter fun x => !(on.den w (out ++ x)).val.isTrue) s →
      Moment w ch db (.join k wl wr on l r) p out s
  /-- Before the join, on one side: any part of the rows without a partner. -/
  | left {k wl wr on l r p out a b s} : Moment w ch db l (0 :: p) out a → Moment w ch db r (1 :: p) out b →
      Part (a.filter fun x => b.any fun y => (on.den w (out ++ (x ++ y))).val.isTrue)
        (a.filter fun x => !b.any fun y => (on.den w (out ++ (x ++ y))).val.isTrue) s →
      Moment w ch db (.join k wl wr on l r) p out (s.map (· ++ Den.nulls wr))
  | right {k wl wr on l r p out a b s} : Moment w ch db l (0 :: p) out a → Moment w ch db r (1 :: p) out b →
      Part (b.filter fun y => a.any fun x => (on.den w (out ++ (x ++ y))).val.isTrue)
        (b.filter fun y => !a.any fun x => (on.den w (out ++ (x ++ y))).val.isTrue) s →
      Moment w ch db (.join k wl wr on l r) p out (s.map (Den.nulls wl ++ ·))
  /-- Before the aggregates, the window function, the array and the subquery. -/
  | keys {keys aggs q p out t} : Moment w ch db q (0 :: p) out t → Moment w ch db (.agg keys aggs q) p out
      (t.map fun r => (keys.map fun e => (e.den w (out ++ r)).val) ++ Den.nulls aggs.length)
  | window {part order f q p out t} : Moment w ch db q (0 :: p) out t →
      Moment w ch db (.window part order f q) p out (t.map (· ++ [.null]))
  | array {e o q p out t} : Moment w ch db q (0 :: p) out t →
      Moment w ch db (.unnest e o q) p out (t.map (· ++ [.null]))
  | apply {k need sub q p out t} : Moment w ch db q (0 :: p) out t →
      Moment w ch db (.apply k need sub q) p out (t.map (· ++ [.null]))
  /-- A row of a subquery beside its outer row: the subquery as a join. -/
  | element {k need sub q p out t r i s x} : Moment w ch db q (0 :: p) out t → (r, i) ∈ t.zipIdx →
      Moment w ch db sub (i :: 1 :: p) (out ++ r) s → x ∈ s →
      Moment w ch db (.apply k need sub q) p out [r ++ [x.headD .null]]
  /-- The value of a subquery computed on what it is at some moment. -/
  | value {k need sub q p out t r i s} : Moment w ch db q (0 :: p) out t → (r, i) ∈ t.zipIdx →
      Moment w ch db sub (i :: 1 :: p) (out ++ r) s →
      Moment w ch db (.apply k need sub q) p out [r ++ [(Den.subVal k ⟨s, true, [], [], []⟩).val]]

/-- **Some operator, computed at some moment, meets an error.** -/
inductive Rel.EarlyFault (w : World) (ch : Choice) (db : Database) : Rel → List Nat → Row → Prop
  | op {q p out} (t : Nat → List Row) : (∀ q' i, (q', i) ∈ q.inputs → Moment w ch db q' (i :: p) out (t i)) →
      ((q.on t).den w ch db p out).errs ≠ [] → EarlyFault w ch db q p out
  | value {k need sub q p out t r i s} : Moment w ch db q (0 :: p) out t → (r, i) ∈ t.zipIdx →
      Moment w ch db sub (i :: 1 :: p) (out ++ r) s → (Den.subVal k ⟨s, true, [], [], []⟩).errs ≠ [] →
      EarlyFault w ch db (.apply k need sub q) p out
  | sub {k need sub q p out t r i} : Moment w ch db q (0 :: p) out t → (r, i) ∈ t.zipIdx →
      EarlyFault w ch db sub (i :: 1 :: p) (out ++ r) → EarlyFault w ch db (.apply k need sub q) p out
  | input {q q' i p out} : (q', i) ∈ q.inputs → EarlyFault w ch db q' (i :: p) out → EarlyFault w ch db q p out

/-- What a table is at some moment: itself. -/
theorem Rel.Moment.table {w : World} {ch : Choice} {db : Database} {n : String} {t : Table} (h : db n = some t)
    (p : List Nat) (out : Row) : Moment w ch db (.table n) p out t := by
  have := Moment.op (w := w) (ch := ch) (db := db) (q := .table n) (p := p) (out := out) (fun _ => [])
    (fun _ _ h => nomatch h)
  simpa [Rel.on, Rel.den, h] using this

/-- An operator with one input, computed on a moment of it. -/
theorem Rel.Moment.one {w : World} {ch : Choice} {db : Database} {q q' : Rel} {p : List Nat} {out : Row} {t : List Row}
    (hq : q.inputs = [(q', 0)]) (h : Moment w ch db q' (0 :: p) out t) :
    Moment w ch db q p out ((q.on fun _ => t).den w ch db p out).rows :=
  .op _ fun _ _ hm => by rw [hq] at hm; cases List.mem_singleton.1 hm; exact h

theorem Rel.EarlyFault.one {w : World} {ch : Choice} {db : Database} {q q' : Rel} {p : List Nat} {out : Row}
    {t : List Row} (hq : q.inputs = [(q', 0)]) (h : Moment w ch db q' (0 :: p) out t)
    (he : ((q.on fun _ => t).den w ch db p out).errs ≠ []) : EarlyFault w ch db q p out :=
  .op _ (fun _ _ hm => by rw [hq] at hm; cases List.mem_singleton.1 hm; exact h) he

end GModel

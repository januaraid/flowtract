import Flowtract.GoogleSql.Core.Builtin.Shape

/-!
# Flowtract.GoogleSql.Core.Builtin.Distance — ML.DISTANCE

Source: the page "The ML.DISTANCE function" of the documentation. It states the types, the three kinds of distance and the kind that is meant when none is written, that a NULL
vector gives NULL, that two values with one identifier in a vector are an error, and that vectors without identifiers have the same length. **No distance is known**: the page does not
say how the sums and the root are rounded, nor that a distance is not negative.

The page says nothing of NULL elements, of an empty vector, of an identifier that only one vector has, of NaN and infinite values, of a NULL as the kind, and of a vector of zeros
with COSINE. The published distances of GoogleSQL, which are other functions (COSINE_DISTANCE, `public/functions/distance.cc`), fail for some of these, and where a square leaves the range
of FLOAT64. So all of them may fail here, and `DistanceKind.fits` says for which arguments the function does not.

**Nor does the page say in which type the sums are computed, or that a call with ordinary vectors succeeds.** That the calls of `fits` succeed rests on observations
(research/googlesql-full/bigquery-d20, "ML.DISTANCE and VECTOR_SEARCH"): vectors of INT64, NUMERIC and BIGNUMERIC with sizes whose squares and differences leave the range of their type
gave a distance, so the sums are not computed in these types. `bounded` stays within the sizes that were tried.
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: `ML.DISTANCE` の距離の種類。 -/
inductive DistanceKind where
  | euclidean | manhattan | cosine
  deriving DecidableEq, Repr

namespace DistanceKind

/-- 意味: 3 番目の引数が表す種類。書かなければ `EUCLIDEAN`。文書に無い書き方と NULL では「なし」。 -/
def of? : List Value → Option DistanceKind
  | [] | [some (.str "EUCLIDEAN")] => some .euclidean
  | [some (.str "MANHATTAN")] => some .manhattan
  | [some (.str "COSINE")] => some .cosine
  | _ => none

/-- 意味: ベクトルの 1 つの要素の、識別子（あれば）と大きさ。NULL の要素、NULL の識別子、NULL の大きさでは「なし」。 -/
def component? : Value → Option (Option Datum × Datum)
  | some (.struct [some k, some m]) => some (some k, m)
  | some (.struct _) | none => none
  | some m => some (none, m)

/-- 意味: 大きさが、計算の失敗しない範囲にあること。FLOAT64 では、絶対値が 1e140 以下で、2 乗して足し合わせても FLOAT64 の範囲に収まる。正確な数の型では、失敗しないと観測した大きさまで。INT64 はどの値も、NUMERIC は
絶対値が 9e28 以下、BIGNUMERIC は 5e38 以下。 -/
def bounded : Datum → Bool
  | .float x => x.abs.le (.ofScientific 1 140)
  | .int _ => true
  | .numeric n => n.natAbs ≤ 9 * 10 ^ 37
  | .bignumeric n => n.natAbs ≤ 5 * 10 ^ 76
  | _ => false

/-- 意味: 大きさが 0 でなく、2 乗しても 0 に丸められないこと。FLOAT64 では絶対値が 1e-140 以上であること。 -/
def sizable : Datum → Bool
  | .float x => (Float.Model.ofScientific 1 (-140)).le x.abs
  | .int n | .numeric n | .bignumeric n => n ≠ 0
  | _ => false

/-- 意味: ベクトルの中に、同じ識別子を持つ要素が 2 つ以上あること。 -/
def repeated (xs : List Value) : Bool := !decide (xs.filterMap fun v => (component? v).bind (·.1)).Nodup

/-- 意味: 2 つのベクトルの次元がそろうこと。識別子が無ければ同じ長さ、あれば、どちらにも同じ識別子が 1 つずつ。 -/
def matched (as bs : List (Option Datum × Datum)) : Bool :=
  match as.mapM (·.1), bs.mapM (·.1) with
  | some is, some js => decide (is.Nodup ∧ js.Nodup) && is.all (js.contains ·) && js.all (is.contains ·)
  | none, none => as.length == bs.length
  | _, _ => false

/-- 意味: 種類 `k` の距離が、失敗せずに求まる 2 つのベクトル。NULL の要素が無く、空でなく、次元がそろい、大きさが極端でない。`COSINE` では、どちらのベクトルにも 0 でない大きさがある。 -/
def fits (k : DistanceKind) (xs ys : List Value) : Bool :=
  match xs.mapM component?, ys.mapM component? with
  | some as, some bs => !as.isEmpty && matched as bs && (as ++ bs).all (bounded ·.2) &&
      (k != .cosine || (as.any (sizable ·.2) && bs.any (sizable ·.2)))
  | _, _ => false

/-- 意味: 引数の値から分かる結果。片方のベクトルが NULL なら NULL、同じベクトルの中に同じ識別子が 2 つあればエラー。両方に当てはまる引数と、種類が分からない引数では「なし」。 -/
def known : List Value → Option (Except Err Value)
  | none :: none :: k => (of? k).map fun _ => .ok none
  | none :: some (.arr xs) :: k | some (.arr xs) :: none :: k => if repeated xs then none else (of? k).map fun _ => .ok none
  | some (.arr xs) :: some (.arr ys) :: k => if repeated xs || repeated ys then (of? k).map fun _ => .error .argument else none
  | _ => none

/-- 意味: 失敗しうる引数。 -/
def fails (vs : List Value) : Bool :=
  !Entry.gives known vs && match vs with
    | some (.arr xs) :: some (.arr ys) :: k => (repeated xs || repeated ys) || !(of? k).any fun k => fits k xs ys
    | _ => true

/-- 意味: ベクトルの要素の数の型。 -/
def numberTypes : List SqlType := [.int64, .numeric, .bignumeric, .float64]

/-- 意味: ベクトルの型の、識別子の型（あれば）と数の型。ベクトルでなければ「なし」。STRUCT の欄の名前は問わない。 -/
def vector? : SqlType → Option (Option SqlType × SqlType)
  | .array (.struct [(_, k), (_, t)]) => if (k = .int64 ∨ k = .string) ∧ t ∈ numberTypes then some (some k, t) else none
  | .array t => if t ∈ numberTypes then some (none, t) else none
  | _ => none

/-- 意味: 受け付ける引数の型。同じ形のベクトルが 2 つと、あれば種類の STRING。 -/
def takes : List SqlType → Bool
  | a :: b :: k => (vector? a).isSome && vector? a == vector? b && (k == [] || k == [.string])
  | _ => false

def forms : List (List SqlType) :=
  numberTypes.map (fun t => [.array t, .array t]) ++ numberTypes.map (fun t => [.array t, .array t, .string])

/-- 意味: `ML.DISTANCE` について分かっていること。 -/
def entry : Entry := { Entry.giving "ML.DISTANCE" takes forms .float64 with known := known, fails := fails, nonNull := true }

theorem known_cases {vs : List Value} {r : Except Err Value} (h : known vs = some r) :
    (r = .ok none ∧ none ∈ vs) ∨ (r = .error .argument ∧ fails vs = true) := by
  have fail : ∀ {xs ys k}, vs = some (.arr xs) :: some (.arr ys) :: k → known vs = some (.error .argument) → (repeated xs || repeated ys) = true → fails vs = true := by
    intro xs ys k e h hr; subst e; simp [fails, Entry.gives, h, hr]
  unfold known at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inl ⟨rfl, .head _⟩
  · split at h
    · cases h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inl ⟨rfl, .head _⟩
  · split at h
    · cases h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h; exact .inl ⟨rfl, .tail _ (.head _)⟩
  · split at h
    · rename_i hr
      obtain ⟨_, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .inr ⟨rfl, fail rfl (by simp only [known, hr, ite_true, hk, Option.map_some]) hr⟩
    · cases h
  · cases h

theorem entry_ok : entry.Ok := by
  refine Entry.ok_of (takes := takes) (u := .float64) rfl rfl ?_ ?_ ?_ ?_ fun _ => ⟨trivial, rfl⟩
  · intro ts h hl
    match ts, h with
    | a :: b :: k, h =>
      simp only [takes, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
      obtain ⟨⟨ha, hab⟩, hk⟩ := h
      have one : ∀ t ∈ listedTypes, ∀ p, vector? t = some p → p.1 = none ∧ t = .array p.2 ∧ p.2 ∈ numberTypes := by
        intro t ht p hp
        unfold vector? at hp
        split at hp
        · simp [listedTypes, plainTypes] at ht
        · split at hp <;> cases hp; exact ⟨rfl, rfl, ‹_›⟩
        · cases hp
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ha
      obtain ⟨-, rfl, hm⟩ := one a (hl a (.head _)) p hp
      obtain ⟨-, rfl, -⟩ := one b (hl b (.tail _ (.head _))) p (hab ▸ hp)
      rcases hk with rfl | rfl
      · exact List.mem_append.2 (.inl (List.mem_map.2 ⟨_, hm, rfl⟩))
      · exact List.mem_append.2 (.inr (List.mem_map.2 ⟨_, hm, rfl⟩))
  · intro ts vs r _ _ h
    rcases known_cases h with ⟨rfl, hn⟩ | ⟨rfl, hf⟩
    · exact ⟨.inr hn, nofun⟩
    · exact ⟨⟨nofun, rfl, hf, rfl⟩, fun _ h => by cases h; rfl⟩
  · intro vs x h
    rcases known_cases h with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h; rfl
  · intro vs v h h'
    have := h'.2.2.1
    simp only [entry] at this h
    simp [fails, Entry.gives, h] at this

/-! ## What the page gives, and what it leaves open -/

section Examples
private def f (n : Int) : Value := some (.float (.ofInt n))
private def named (k : String) (n : Int) : Value := some (.struct [some (.str k), f n])
private def v (xs : List Value) : Value := some (.arr xs)

private def isNull (vs : List Value) : Bool := match known vs with
  | some (.ok none) => true
  | _ => false
private def isError (vs : List Value) : Bool := match known vs with
  | some (.error _) => true
  | _ => false

example : isNull [none, v [f 1]] ∧ isNull [v [f 1], none, some (.str "COSINE")] ∧ (known [none, none, none]).isNone ∧
    isError [v [named "a" 1, named "a" 2], v [named "a" 1]] := by decide +kernel
example : fails [v [f 4, f 0], v [f 3, f 2]] = false ∧ fails [v [f 4, f 0], v [f 3]] = true ∧ fails [v [f 4], v [none]] = true ∧ fails [v [], v []] = true ∧
    fails [v [named "a" 1, named "b" 2], v [named "b" 1, named "a" 0], some (.str "MANHATTAN")] = false ∧
    fails [v [named "a" 1], v [named "b" 1]] = true ∧ fails [v [f 0], v [f 1], some (.str "COSINE")] = true ∧
    fails [v [some (.numeric (9 * 10 ^ 37))], v [some (.numeric 0)]] = false ∧ fails [v [some (.numeric (95 * 10 ^ 36))], v [some (.numeric 0)]] = true ∧
    fails [v [f 0, f 1], v [f 1, f 0], some (.str "COSINE")] = false ∧ fails [v [f 1], v [f 1], some (.str "cosine")] = true := by decide +kernel
end Examples

end DistanceKind

end Flowtract.GoogleSql.Core

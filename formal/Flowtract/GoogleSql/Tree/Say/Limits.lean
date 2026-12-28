import Flowtract.GoogleSql.Tree.Say.Makes

/-!
# The limits a column declares

NOT NULL, a length, a precision and a rounding mode, at a column, at the elements of an ARRAY and at the fields of a STRUCT, as the page of CREATE TABLE writes them. `LimitSaid` states which limits the notes of a column (`RawNote`, the copy of what the
answer says) are, without the reader's functions; `columnLimit_said` shows that the reader takes these. The notes of the elements and the fields are inside the notes of the column and are read there with the same rule (`noteRule`).

Shared with the reader: which text is a rounding mode (`roundingOf`). What a limit does to a value (`Core.Conv`) is the meaning of the core and is not said here again.
-/

namespace Flowtract.GoogleSql.Tree.Change
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Proto

/-- 意味: 印 `p` に、長さも桁数も無いこと。 -/
def Unbounded (p : Option RawParameters) : Prop := p = none ∨ p = some (none, none)

/-- 意味: 列か欄の設定 `os` と、テーブルの既定の丸め方 `table` が、偶数への丸め（ROUND_HALF_EVEN）を言うこと。列か欄に書かれたものが優先し、どこにも書かれていなければ「いいえ」。 -/
def halfEven (table : Option Bool) (os : List RawOption) : Bool := (roundingOf "rounding_mode" os).or table == some true

mutual
/-- 意味: 型が `t` の要素か欄に付いた印が、値への変換 `c` を言うこと。

* `free` — 何も書かれていなければ、値はそのまま。
* `chars`、`octets` — STRING(n) は文字の数、BYTES(n) はバイトの数を、`n` までにする。
* `digits` — NUMERIC(p, s) と BIGNUMERIC(p, s) は、桁数を限り、書かれた丸め方で丸める。`s` が無ければ 0。
* `items` — ARRAY では、要素の印が、要素ごとに当てはまる。要素の NOT NULL は、NULL の要素を許さない。
* `parts` — STRUCT では、欄の印が、同じ場所の欄に当てはまる。 -/
inductive Within (table : Option Bool) : Core.SqlType → RawNote → Core.Conv → Prop
  | free {t r os p} : Unbounded p → Within table t (r, os, [], p) .keep
  | chars {r os n} : 1 ≤ n → Within table .string (r, os, [], some (some n, none)) (.limited .chars false n.toNat 0)
  | octets {r os n} : 1 ≤ n → Within table .bytes (r, os, [], some (some n, none)) (.limited .octets false n.toNat 0)
  | digits {t big r os n s} : (t = .numeric ∧ big = false ∨ t = .bignumeric ∧ big = true) → 1 ≤ n → 0 ≤ s.getD 0 →
      Within table t (r, os, [], some (none, some (n, s))) (.limited (.digits big) (halfEven table os) n.toNat (s.getD 0).toNat)
  | items {u r os c p note x} : Unbounded p → noteRule.parse c.msg = .ok note → Within table u note x →
      Within table (.array u) (r, os, [c], p) (if note.1.getD false = true then .full x else if x = .keep then .keep else .elems x)
  | parts {fs r os ks p xs} : Unbounded p → ks.length ≤ fs.length → WithinFields table fs ks xs →
      Within table (.struct fs) (r, os, ks, p) (if xs.all fun x => !x.2.1 && decide (x.2.2 = .keep) then .keep else .struct (xs.foldr (fun x rest => if x.2.1 then .needed x.1 x.2.2 rest else .field x.1 x.2.2 rest) .empty))
/-- 意味: STRUCT の欄 `fs` に、同じ場所の印が言う、NOT NULL かどうかと変換。後ろの欄の印は、省かれうる。省かれた欄には、制限が無い。 -/
inductive WithinFields (table : Option Bool) : List (String × Core.SqlType) → List Kept → List (String × Bool × Core.Conv) → Prop
  | nil : WithinFields table [] [] []
  | said {f fs k ks note x xs} : noteRule.parse k.msg = .ok note → Within table f.2 note x → WithinFields table fs ks xs → WithinFields table (f :: fs) (k :: ks) ((f.1, note.1.getD false, x) :: xs)
  | unsaid {f fs xs} : WithinFields table fs [] xs → WithinFields table (f :: fs) [] ((f.1, false, .keep) :: xs)
end

theorem unbounded_of {p : Option RawParameters} (h : p.getD (none, none) = (none, none)) : Unbounded p := by
  cases p with
  | none => exact .inl rfl
  | some => exact .inr (congrArg some h)

theorem written_of {p : Option RawParameters} {x : RawParameters} (h : p.getD (none, none) = x) (hx : x ≠ (none, none)) : p = some x := by
  cases p with
  | none => exact absurd h.symm hx
  | some => exact congrArg some h

theorem each_mapV {α β : Type} {f : α → V β} : ∀ {l : List α} {m : List β}, Each (fun a b => f a = .ok b) l m → mapV f l = .ok m
  | [], [], _ => rfl
  | a :: l, b :: m, ⟨h1, h2⟩ => by unfold mapV; rw [h1, each_mapV h2]; rfl

/-- The fields of a STRUCT, from the place `n` on. -/
theorem fields_said {table : Option Bool} {ks : List Kept} {g : (String × Core.SqlType) × Nat → V (String × Bool × Core.Conv × List String)}
    (hg : ∀ f n y, g (f, n) = .ok y → y.1 = f.1 ∧ (match ks[n]? with
      | some c => ∃ note, noteRule.parse c.msg = .ok note ∧ y.2.1 = note.1.getD false ∧ Within table f.2 note y.2.2.1
      | none => y.2.1 = false ∧ y.2.2.1 = .keep)) :
    ∀ {fs : List (String × Core.SqlType)} {n : Nat} {ys : List (String × Bool × Core.Conv × List String)}, mapV g (fs.zipIdx n) = .ok ys → ks.length ≤ n + fs.length →
      WithinFields table fs (ks.drop n) (ys.map fun y => (y.1, y.2.1, y.2.2.1)) := by
  intro fs
  induction fs with
  | nil =>
    intro n ys h hl
    cases mapV_each h |> fun h => (show ys = [] by cases ys with | nil => rfl | cons => exact h.elim)
    rw [List.drop_eq_nil_of_le (by simpa using hl)]
    exact .nil
  | cons f fs ih =>
    intro n ys h hl
    obtain ⟨y, ys, rfl, h1, h2⟩ := each_cons (show Each _ ((f, n) :: fs.zipIdx (n + 1)) ys from mapV_each h)
    have h3 : WithinFields table fs (ks.drop (n + 1)) (ys.map fun y => (y.1, y.2.1, y.2.2.1)) := ih (n := n + 1) (each_mapV h2) (by simp at hl; omega)
    obtain ⟨h4, h5⟩ := hg f n y h1
    cases hk : ks[n]? with
    | none =>
      rw [hk] at h5
      have h6 := List.getElem?_eq_none_iff.1 hk
      rw [List.drop_eq_nil_of_le h6]
      rw [List.drop_eq_nil_of_le (Nat.le_succ_of_le h6)] at h3
      rw [List.map_cons, h4, h5.1, h5.2]
      exact .unsaid h3
    | some c =>
      rw [hk] at h5
      obtain ⟨note, h7, h8, h9⟩ := h5
      obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hk
      rw [List.drop_eq_getElem_cons hn, List.map_cons, h4, h8]
      exact .said h7 h9 h3

theorem inside_free {table : Option Bool} {k : Nat} {path : String} {t : Core.SqlType} {x : Core.Conv × List String} (h : insideLimit table k false path t (none, [], [], none) = .ok x) : x.1 = .keep := by
  cases k with
  | zero => cases h
  | succ k =>
    unfold insideLimit at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    simp only [Option.getD_none] at h
    cases h
    rfl

theorem inside_said {table : Option Bool} : ∀ (k : Nat) {elem : Bool} {path : String} {t : Core.SqlType} {note : RawNote} {x : Core.Conv × List String}, insideLimit table k elem path t note = .ok x → Within table t note x.1
  | 0, _, _, _, _, _, h => by cases h
  | k + 1, elem, path, t, (r, os, ks, p), x, h => by
    unfold insideLimit at h
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    dsimp only at h
    split at h
    · rename_i hp _; cases h; exact .free (unbounded_of hp)
    · rename_i hp _; rw [written_of hp nofun]; split at h
      · rename_i hn; cases h; exact .chars hn
      · cases h
    · rename_i hp _; rw [written_of hp nofun]; split at h
      · rename_i hn; cases h; exact .octets hn
      · cases h
    · rename_i hp _; rw [written_of hp nofun]; split at h
      · cases h
      · rename_i hn; cases h; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hn; exact .digits (.inl ⟨rfl, rfl⟩) hn.1 hn.2
    · rename_i hp _; rw [written_of hp nofun]; split at h
      · cases h
      · rename_i hn; cases h; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hn; exact .digits (.inr ⟨rfl, rfl⟩) hn.1 hn.2
    · rename_i hp _
      obtain ⟨note, h1, h⟩ := bind_ok.1 h
      obtain ⟨y, h2, h⟩ := bind_ok.1 h
      cases h
      exact .items (unbounded_of hp) h1 (inside_said k h2)
    · rename_i ks _ _ _ fs hp _ _
      split at h
      · cases h
      rename_i hl
      obtain ⟨ys, h1, h⟩ := bind_ok.1 h
      cases h
      have h2 := fields_said (table := table) (ks := ks) (fun f n y hy => by
        dsimp only at hy
        cases hk : ks[n]? with
        | none =>
          rw [hk] at hy
          obtain ⟨_, h0, hy⟩ := bind_ok.1 hy
          cases h0
          obtain ⟨z, h3, hy⟩ := bind_ok.1 hy
          cases hy
          refine ⟨rfl, rfl, ?_⟩
          exact inside_free h3
        | some c =>
          rw [hk] at hy
          obtain ⟨note, h3, hy⟩ := bind_ok.1 hy
          obtain ⟨z, h4, hy⟩ := bind_ok.1 hy
          cases hy
          exact ⟨rfl, note, h3, rfl, inside_said k h4⟩) h1 (by omega)
      have := Within.parts (r := r) (os := os) (unbounded_of hp) (Nat.not_lt.1 hl) h2
      rw [List.all_map, List.foldr_map] at this
      exact this
    · cases h

/-- 意味: 列の印が言う制限 `l`。`table` は、テーブルの既定の丸め方。

* `none` — 印が無ければ、制限も無い。
* `free` — NOT NULL だけ。
* `length` — STRING(n) と BYTES(n) の長さ。
* `digits` — NUMERIC(p, s) と BIGNUMERIC(p, s) の桁数と、書かれた丸め方。列に書かれたものが、テーブルのものに優先する。どちらも無ければ、分からないまま（`even` は「なし」）。
* `inside` — 要素か欄の印（`Within`）。何も言わなければ、NOT NULL だけ。 -/
inductive LimitSaid (table : Option Bool) (t : Ty) : Option RawNote → Limit → Prop
  | none : LimitSaid table t none {}
  | free {r os p} : Unbounded p → LimitSaid table t (some (r, os, [], p)) { required := r.getD false }
  | length {r os n} : (t = .simple "STRING" ∨ t = .simple "BYTES") → 1 ≤ n → LimitSaid table t (some (r, os, [], some (some n, .none))) { required := r.getD false, length := some n.toNat }
  | digits {r os d} : (t = .simple "NUMERIC" ∨ t = .simple "BIGNUMERIC") → LimitSaid table t (some (r, os, [], some (.none, some d))) { required := r.getD false, digits := some d, even := (roundingOf "rounding_mode" os).or table }
  | inside {r os ks p u c l} : ks ≠ [] → t.sql? = some u → Within table u (.none, [], ks, p) c → l.required = r.getD false → l.length = .none → l.digits = .none → l.even = .none → l.inside = (if c = .keep then .none else some c) →
      LimitSaid table t (some (r, os, ks, p)) l

/-- 題名: 新しい列の制限として読むものは、列の印の言う NOT NULL、長さ、桁数、丸め方と、要素か欄の中のそれらである

**例えば、`a NUMERIC(5, 2) NOT NULL` の列は、NULL を受け付けず、値を全体で 5 桁、小数点以下 2 桁に丸める。`b ARRAY<STRING(3)>` の列は、どの要素も 3 文字までである。**

述べていないこと: 丸め方として読む文字列（`roundingOf`）の誤り。桁数の指定があり、丸め方がどこにも書かれていない所の一覧（`Limit.unsaid`）。読み取りが断る印。

変数:
* `table` — テーブルの既定の丸め方
* `c` — 列の定義の写し
* `l` — 読み取りの定める制限 -/
theorem columnLimit_said {table : Option Bool} {c : RawColumn} {l : Limit} (h : columnLimit table c = .ok l) : LimitSaid table c.2.1 c.2.2.1 l := by
  unfold columnLimit at h
  split at h
  · rename_i e; cases h; rw [e]; exact .none
  rename_i r os ks p e
  rw [e]
  split at h
  · rename_i hk
    have hk : ks ≠ [] := by simpa using hk
    split at h
    · cases h
    rename_i u hu
    obtain ⟨x, h1, h⟩ := bind_ok.1 h
    have h2 := inside_said _ h1
    split at h
    · rename_i h3; cases h; exact .inside hk hu h2 rfl rfl rfl rfl (by rw [ite_eq_left h3])
    · rename_i h3
      split at h
      · cases h; exact .inside hk hu h2 rfl rfl rfl rfl (by rw [ite_eq_right h3])
      · cases h
  · rename_i hk
    have hk : ks = [] := by simpa using hk
    subst hk
    split at h
    · rename_i hp; cases h; exact .free (unbounded_of hp)
    · rename_i h1 hp; rw [written_of hp nofun, h1]; split at h
      · rename_i hn; cases h; exact .length (.inl rfl) hn
      · cases h
    · rename_i h1 hp; rw [written_of hp nofun, h1]; split at h
      · rename_i hn; cases h; exact .length (.inr rfl) hn
      · cases h
    · rename_i h1 hp; rw [written_of hp nofun, h1]; cases h; exact .digits (.inl rfl)
    · rename_i h1 hp; rw [written_of hp nofun, h1]; cases h; exact .digits (.inr rfl)
    · cases h

/-- 題名: CREATE TABLE の後に見えるテーブルの制限は、宣言した列の印の言う制限である

変数:
* `known` — 文の前に見えるテーブルの、列と制限
* `c` — 文の写し
* `ls` — 後に見えるテーブルの、列ごとの制限 -/
theorem limits_said {known : String → Option Held} {c : RawTable} {ls : List Limit} (h : LimitsSaid known c ls) (hl : likeWritten c.1.2.2.2.2.2.1 = none) :
    Each (fun d l => LimitSaid (roundingOf "default_rounding_mode" c.1.2.1) d.2.1 d.2.2.1 l) (written c) ls := by
  unfold LimitsSaid at h
  rw [hl] at h
  exact Each.mono (fun _ _ => columnLimit_said) h

end Flowtract.GoogleSql.Tree.Change

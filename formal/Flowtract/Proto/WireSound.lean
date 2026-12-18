import Flowtract.Proto.Wire

/-!
# Flowtract.Proto.WireSound — what the bytes are when `parse` accepts them

`Wire.parse_emit` says that `parse` reads back what `emit` wrote. This module states the other
direction, for **every** input the reader accepts, also one that `emit` did not write: when
`parseRange` answers a list of fields for a range of bytes, those bytes are exactly the
records of these fields, one after the other, with nothing before, between or after them
(`parseRange_sound`). "The records of the fields" is a relation written here without any
reader (`IsFields`): a record is the tag as a varint, followed by the content of the value;
a varint may be written with more bytes than necessary (`IsVarint`), and that is the only
freedom — a fixed-width value and the content of a length-delimited value are the bytes
themselves. The same is stated for the content of a packed field (`parsePackedRange_sound`,
`IsBodies`).

So no byte of an accepted input is skipped by the reader of the wire format, and the list of
fields determines the bytes up to the length of the varints.

The relation has one reading only: the same bytes are the records of one list of fields
(`IsFields.unique`), and packed content of a given element wire type is the content of one
list of values (`IsBodies.unique`).

Not stated here: that an `IsFields` whose varints are at most 10 bytes long and fit 64 bits
is accepted by `parseRange` (completeness).
-/

namespace Flowtract.Proto.Wire

/-- 意味: バイト列 `b` の範囲 `start … stop` のバイトの並び。

例: `b` が `08 01 10` のとき、`seg b 1 3` は `[01, 10]`。 -/
def seg (b : ByteArray) (start stop : Nat) : List UInt8 :=
  (b.data.toList.drop start).take (stop - start)

theorem seg_self (b : ByteArray) (p : Nat) : seg b p p = [] := by
  simp [seg]

theorem seg_whole (b : ByteArray) : seg b 0 b.size = b.data.toList := by
  unfold seg
  rw [List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (Nat.le_of_eq (by simp))

theorem seg_extract (b : ByteArray) (s e : Nat) : (b.extract s e).data.toList = seg b s e := by
  simp [seg, ByteArray.data_extract, Array.toList_extract, List.extract]

theorem seg_append {b : ByteArray} {s m e : Nat} (h1 : s ≤ m) (h2 : m ≤ e) :
    seg b s e = seg b s m ++ seg b m e := by
  unfold seg
  have h : e - s = (m - s) + (e - m) := by omega
  have hm : s + (m - s) = m := by omega
  rw [h, List.take_add, List.drop_drop, hm]

theorem seg_cons {b : ByteArray} {pos stop : Nat} (h : pos < b.size) (h2 : pos < stop) :
    seg b pos stop = b[pos] :: seg b (pos + 1) stop := by
  unfold seg
  have hlt : pos < b.data.toList.length := by simpa using h
  have hs : stop - pos = (stop - (pos + 1)) + 1 := by omega
  rw [List.drop_eq_getElem_cons hlt, hs, List.take_succ_cons]
  simp [ByteArray.getElem_eq_getElem_data]

/-- 意味: バイトの並び `l` が、自然数 `n` の可変長整数としての 1 つの書き方である。各バイトの下位
7 ビットが下位から順に値を作り、最後のバイトだけ最上位ビットが 0。最短の形とは限らない
（上位に 0 を足した長い形も含む）。

例: `[01]` も `[81, 00]` も 1 の書き方。 -/
inductive IsVarint : List UInt8 → Nat → Prop
  | last (x : UInt8) : x.toNat < 128 → IsVarint [x] x.toNat
  | more (x : UInt8) (rest : List UInt8) (v : Nat) :
      ¬ x.toNat < 128 → IsVarint rest v → IsVarint (x :: rest) (x.toNat - 128 + 128 * v)

/-- 意味: バイトの並び `l` が、値 `w` の中身（タグを除く部分）の 1 つの書き方である。可変長整数は
その書き方のいずれか、固定幅の値は下位バイトが先のちょうどその幅のバイト、長さ付きの値は長さの
可変長整数に続けて中身のバイトそのもの。 -/
inductive IsBody : WireVal → List UInt8 → Prop
  | varint {v : UInt64} {l : List UInt8} : IsVarint l v.toNat → IsBody (.varint v) l
  | fixed64 (v : UInt64) : IsBody (.fixed64 v) (fixedList 8 v.toNat)
  | bytes {p : ByteArray} {l : List UInt8} :
      IsVarint l p.size → IsBody (.bytes p) (l ++ p.data.toList)
  | fixed32 (v : UInt32) : IsBody (.fixed32 v) (fixedList 4 v.toNat)

/-- 意味: バイトの並びが、フィールド（番号と値）の並び `fs` のレコードをその順に隙間なく並べた
ものである。1 つのレコードは、タグ（番号 × 8 + wire type）の可変長整数に続けて値の中身。番号は
1 以上 `maxFieldNumber` 以下。並びの前後にも間にも、他のバイトは無い。

例: `[08, 01]` も `[08, 81, 00]` も、番号 1 の可変長整数 1 のフィールド 1 つの並びの書き方。 -/
inductive IsFields : List (Nat × WireVal) → List UInt8 → Prop
  | nil : IsFields [] []
  | cons {num : Nat} {w : WireVal} {t body rest : List UInt8} {fs : List (Nat × WireVal)} :
      1 ≤ num → num ≤ maxFieldNumber → IsVarint t (num * 8 + w.wireType) → IsBody w body →
      IsFields fs rest → IsFields ((num, w) :: fs) (t ++ (body ++ rest))

/-- 意味: バイトの並びが、値の並び `ws` の中身をタグなしでその順に隙間なく並べたもの（packed
形式の中身）である。 -/
inductive IsBodies : List WireVal → List UInt8 → Prop
  | nil : IsBodies [] []
  | cons {w : WireVal} {l r : List UInt8} {ws : List WireVal} :
      IsBody w l → IsBodies ws r → IsBodies (w :: ws) (l ++ r)

theorem Item.wireType_toVal (b : ByteArray) (it : Item) : (it.toVal b).wireType = it.wireType := by
  cases it <;> rfl

/-! ## The readers of single values -/

theorem readVarintNat_sound (b : ByteArray) (stop : Nat) :
    ∀ (fuel pos n p : Nat), readVarintNat b stop fuel pos = .ok (n, p) →
      pos < p ∧ p ≤ stop ∧ p ≤ b.size ∧ IsVarint (seg b pos p) n := by
  intro fuel
  induction fuel with
  | zero => intro pos n p h; simp [readVarintNat] at h
  | succ fuel ih =>
    intro pos n p h
    rw [readVarintNat] at h
    by_cases hc : pos < b.size ∧ pos < stop
    · simp only [hc, and_self, dite_true] at h
      by_cases hx : (b[pos]'hc.1).toNat < 128
      · simp only [hx, ite_true] at h
        injection h with h
        injection h with h1 h2
        subst h1; subst h2
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [seg_cons hc.1 (by omega), seg_self]
        exact IsVarint.last _ hx
      · simp only [hx, ite_false] at h
        cases hr : readVarintNat b stop fuel (pos + 1) with
        | error e => rw [hr] at h; cases h
        | ok r =>
          obtain ⟨v, p'⟩ := r
          rw [hr] at h
          injection h with h
          injection h with h1 h2
          subst h1; subst h2
          obtain ⟨g1, g2, g3, g4⟩ := ih _ _ _ hr
          refine ⟨by omega, g2, g3, ?_⟩
          rw [seg_cons hc.1 (by omega)]
          exact IsVarint.more _ _ _ hx g4
    · simp only [hc, dite_false] at h; cases h

theorem readVarint_sound {b : ByteArray} {stop pos p : Nat} {v : UInt64}
    (h : readVarint b stop pos = .ok (v, p)) :
    pos < p ∧ p ≤ stop ∧ p ≤ b.size ∧ IsVarint (seg b pos p) v.toNat := by
  unfold readVarint at h
  cases hr : readVarintNat b stop 10 pos with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨n, p'⟩ := r
    rw [hr] at h
    dsimp only at h
    by_cases hn : n < 18446744073709551616
    · simp only [hn, ite_true] at h
      injection h with h
      injection h with h1 h2
      subst h1; subst h2
      obtain ⟨g1, g2, g3, g4⟩ := readVarintNat_sound b stop _ _ _ _ hr
      have : n.toUInt64.toNat = n := by simp; omega
      rw [this]
      exact ⟨g1, g2, g3, g4⟩
    · simp only [hn, ite_false] at h; cases h

theorem readFixed_sound (b : ByteArray) (stop : Nat) :
    ∀ (width pos n : Nat), readFixed b stop width pos = some n →
      n < 256 ^ width ∧ seg b pos (pos + width) = fixedList width n ∧
        (0 < width → pos + width ≤ stop ∧ pos + width ≤ b.size) := by
  intro width
  induction width with
  | zero =>
    intro pos n h
    simp only [readFixed, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp [seg_self, fixedList], fun h => absurd h (by omega)⟩
  | succ w ih =>
    intro pos n h
    rw [readFixed] at h
    by_cases hc : pos < b.size ∧ pos < stop
    · simp only [hc, and_self, dite_true] at h
      cases hr : readFixed b stop w (pos + 1) with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        injection h with h
        subst h
        obtain ⟨g1, g2, g3⟩ := ih _ _ hr
        have hx := (b[pos]'hc.1).toNat_lt
        have e1 : pos + (w + 1) = pos + 1 + w := by omega
        refine ⟨?_, ?_, fun _ => ?_⟩
        · rw [Nat.pow_succ]; omega
        · rw [e1, seg_cons hc.1 (by omega), g2, fixedList]
          have h1 : ((b[pos]'hc.1).toNat + 256 * r) % 256 = (b[pos]'hc.1).toNat := by omega
          have h2 : ((b[pos]'hc.1).toNat + 256 * r) / 256 = r := by omega
          rw [h1, h2]
          simp
        · rcases Nat.eq_zero_or_pos w with hw | hw
          · omega
          · have := g3 hw; omega
    · simp only [hc, dite_false] at h; cases h

/-! ## The reader of a message -/

theorem IsFields.cons' {num : Nat} {w : WireVal} {t body rest bs : List UInt8}
    {fs : List (Nat × WireVal)} (h1 : 1 ≤ num) (h2 : num ≤ maxFieldNumber)
    (ht : IsVarint t (num * 8 + w.wireType)) (hb : IsBody w body) (hr : IsFields fs rest)
    (e : bs = t ++ (body ++ rest)) : IsFields ((num, w) :: fs) bs :=
  e ▸ IsFields.cons h1 h2 ht hb hr

theorem pow_256_8 : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
theorem pow_256_4 : (256 : Nat) ^ 4 = 4294967296 := by decide

theorem isBody_fixed64 {b : ByteArray} {stop p n : Nat} (h : readFixed b stop 8 p = some n) :
    IsBody (.fixed64 n.toUInt64) (seg b p (p + 8)) ∧ p + 8 ≤ stop := by
  obtain ⟨g1, g2, g3⟩ := readFixed_sound b stop _ _ _ h
  rw [pow_256_8] at g1
  have hn : n.toUInt64.toNat = n := by simp; omega
  have := IsBody.fixed64 n.toUInt64
  rw [hn, ← g2] at this
  exact ⟨this, (g3 (by omega)).1⟩

theorem isBody_fixed32 {b : ByteArray} {stop p n : Nat} (h : readFixed b stop 4 p = some n) :
    IsBody (.fixed32 n.toUInt32) (seg b p (p + 4)) ∧ p + 4 ≤ stop := by
  obtain ⟨g1, g2, g3⟩ := readFixed_sound b stop _ _ _ h
  rw [pow_256_4] at g1
  have hn : n.toUInt32.toNat = n := by simp; omega
  have := IsBody.fixed32 n.toUInt32
  rw [hn, ← g2] at this
  exact ⟨this, (g3 (by omega)).1⟩

theorem parseLoop_sound (b : ByteArray) (stop : Nat) (hstop : stop ≤ b.size) :
    ∀ (fuel pos : Nat) (acc : Array (Nat × Item)) (rs : List (Nat × Item)), pos ≤ stop →
      parseLoop b stop fuel pos acc = .ok rs →
      ∃ fs, rs = acc.toList ++ fs ∧
        IsFields (fs.map (fun f => (f.1, f.2.toVal b))) (seg b pos stop) := by
  intro fuel
  induction fuel with
  | zero => intro pos acc rs _ h; simp [parseLoop] at h
  | succ fuel ih =>
    intro pos acc rs hpos h
    rw [parseLoop] at h
    by_cases hs : stop ≤ pos
    · simp only [hs, ite_true] at h
      injection h with h
      have : pos = stop := by omega
      subst this
      exact ⟨[], by simp [h], by simpa [seg_self] using IsFields.nil⟩
    · simp only [hs, ite_false] at h
      cases htag : readVarint b stop pos with
      | error e => rw [htag] at h; cases h
      | ok r =>
        obtain ⟨tag, p⟩ := r
        rw [htag] at h
        dsimp only at h
        obtain ⟨t1, t2, t3, t4⟩ := readVarint_sound htag
        by_cases hz : tag.toNat / 8 = 0
        · simp only [hz, ite_true] at h; cases h
        · simp only [hz, ite_false] at h
          by_cases hmax : maxFieldNumber < tag.toNat / 8
          · simp only [hmax, ite_true] at h; cases h
          · simp only [hmax, ite_false] at h
            split at h
            · rename_i hwt
              cases hv : readVarint b stop p with
              | error e => rw [hv] at h; cases h
              | ok r =>
                obtain ⟨v, p'⟩ := r
                rw [hv] at h
                dsimp only at h
                obtain ⟨v1, v2, v3, v4⟩ := readVarint_sound hv
                obtain ⟨fs, e1, e2⟩ := ih _ _ _ v2 h
                refine ⟨(tag.toNat / 8, .varint v) :: fs, by simp [e1], ?_⟩
                have ht : IsVarint (seg b pos p) (tag.toNat / 8 * 8 + (WireVal.varint v).wireType) := by
                  have e : tag.toNat / 8 * 8 + (WireVal.varint v).wireType = tag.toNat := by
                    show tag.toNat / 8 * 8 + 0 = tag.toNat
                    omega
                  rw [e]; exact t4
                exact IsFields.cons' (by omega) (by omega) ht (IsBody.varint v4) e2
                  (by rw [seg_append (m := p) (by omega) t2,
                        seg_append (s := p) (m := p') (by omega) v2])
            · rename_i hwt
              cases hv : readFixed b stop 8 p with
              | none => rw [hv] at h; cases h
              | some n =>
                rw [hv] at h
                dsimp only at h
                obtain ⟨hb, hle⟩ := isBody_fixed64 hv
                obtain ⟨fs, e1, e2⟩ := ih _ _ _ hle h
                refine ⟨(tag.toNat / 8, .fixed64 n.toUInt64) :: fs, by simp [e1], ?_⟩
                have ht : IsVarint (seg b pos p)
                    (tag.toNat / 8 * 8 + (WireVal.fixed64 n.toUInt64).wireType) := by
                  have e : tag.toNat / 8 * 8 + (WireVal.fixed64 n.toUInt64).wireType = tag.toNat := by
                    show tag.toNat / 8 * 8 + 1 = tag.toNat
                    omega
                  rw [e]; exact t4
                exact IsFields.cons' (by omega) (by omega) ht hb e2
                  (by rw [seg_append (m := p) (by omega) t2,
                        seg_append (s := p) (m := p + 8) (by omega) hle])
            · rename_i hwt
              cases hv : readVarint b stop p with
              | error e => rw [hv] at h; cases h
              | ok r =>
                obtain ⟨len, p'⟩ := r
                rw [hv] at h
                dsimp only at h
                obtain ⟨v1, v2, v3, v4⟩ := readVarint_sound hv
                by_cases hle : p' + len.toNat ≤ stop
                · simp only [hle, ite_true] at h
                  obtain ⟨fs, e1, e2⟩ := ih _ _ _ hle h
                  refine ⟨(tag.toNat / 8, .span p' (p' + len.toNat)) :: fs, by simp [e1], ?_⟩
                  have ht : IsVarint (seg b pos p) (tag.toNat / 8 * 8
                      + (WireVal.bytes (b.extract p' (p' + len.toNat))).wireType) := by
                    have e : tag.toNat / 8 * 8
                        + (WireVal.bytes (b.extract p' (p' + len.toNat))).wireType = tag.toNat := by
                      show tag.toNat / 8 * 8 + 2 = tag.toNat
                      omega
                    rw [e]; exact t4
                  have hsz : (b.extract p' (p' + len.toNat)).size = len.toNat := by
                    rw [ByteArray.size_extract]; omega
                  have hb : IsBody (.bytes (b.extract p' (p' + len.toNat)))
                      (seg b p p' ++ (b.extract p' (p' + len.toNat)).data.toList) :=
                    IsBody.bytes (by rw [hsz]; exact v4)
                  exact IsFields.cons' (by omega) (by omega) ht hb e2
                    (by rw [seg_extract, seg_append (m := p) (by omega) t2,
                          seg_append (s := p) (m := p') (by omega) v2,
                          seg_append (s := p') (m := p' + len.toNat) (by omega) hle]
                        simp [List.append_assoc])
                · simp only [hle, ite_false] at h; cases h
            · rename_i hwt
              cases hv : readFixed b stop 4 p with
              | none => rw [hv] at h; cases h
              | some n =>
                rw [hv] at h
                dsimp only at h
                obtain ⟨hb, hle⟩ := isBody_fixed32 hv
                obtain ⟨fs, e1, e2⟩ := ih _ _ _ hle h
                refine ⟨(tag.toNat / 8, .fixed32 n.toUInt32) :: fs, by simp [e1], ?_⟩
                have ht : IsVarint (seg b pos p)
                    (tag.toNat / 8 * 8 + (WireVal.fixed32 n.toUInt32).wireType) := by
                  have e : tag.toNat / 8 * 8 + (WireVal.fixed32 n.toUInt32).wireType = tag.toNat := by
                    show tag.toNat / 8 * 8 + 5 = tag.toNat
                    omega
                  rw [e]; exact t4
                exact IsFields.cons' (by omega) (by omega) ht hb e2
                  (by rw [seg_append (m := p) (by omega) t2,
                        seg_append (s := p) (m := p + 4) (by omega) hle])
            · cases h
            · cases h
            · cases h

/-- 題名: 読み取りが受け付けた範囲は入力の内側にあり、そのバイトは答えたフィールドのレコードをちょうど順に並べたものである

**`parseRange` が受け付けた範囲のバイトは、答えたフィールドのレコードを順に並べたもの
ちょうどそのものである。読み飛ばされたバイトは無い。**

変数:
* `b` — 入力のバイト列。
* `start`、`stop` — 読んだ範囲。
* `items` — `parseRange` が答えたフィールドの並び（長さ付きの値は範囲で指す）。 -/
theorem parseRange_sound {b : ByteArray} {start stop : Nat} {items : List (Nat × Item)}
    (h : parseRange b start stop = .ok items) :
    start ≤ stop ∧ stop ≤ b.size ∧
      IsFields (items.map (fun f => (f.1, f.2.toVal b))) (seg b start stop) := by
  unfold parseRange at h
  by_cases hc : start ≤ stop ∧ stop ≤ b.size
  · simp only [hc, and_self, ite_true] at h
    obtain ⟨fs, e1, e2⟩ := parseLoop_sound b stop hc.2 _ _ _ _ hc.1 h
    simp only [List.nil_append] at e1
    subst e1
    exact ⟨hc.1, hc.2, e2⟩
  · simp only [hc, ite_false] at h; cases h

/-- **`parse` が受け付けたバイト列は、答えたフィールドのレコードを順に並べたものちょうど
そのものである。**

変数:
* `b` — 入力のバイト列。
* `fs` — `parse` が答えたフィールド（番号と値）の並び。 -/
theorem parse_sound {b : ByteArray} {fs : List (Nat × WireVal)} (h : parse b = .ok fs) :
    IsFields fs b.data.toList := by
  unfold parse at h
  cases hr : parseRange b 0 b.size with
  | error e => rw [hr] at h; cases h
  | ok items =>
    rw [hr] at h
    injection h with h
    subst h
    have := (parseRange_sound hr).2.2
    rwa [seg_whole] at this

/-! ## The reader of the content of a packed field -/

theorem packedVarintLoop_sound (b : ByteArray) (stop : Nat) :
    ∀ (fuel pos : Nat) (acc : Array Item) (rs : List Item), pos ≤ stop →
      packedVarintLoop b stop fuel pos acc = .ok rs →
      ∃ ws, rs = acc.toList ++ ws ∧ IsBodies (ws.map (Item.toVal b)) (seg b pos stop) ∧
        ∀ it ∈ ws, it.wireType = 0 := by
  intro fuel
  induction fuel with
  | zero => intro pos acc rs _ h; simp [packedVarintLoop] at h
  | succ fuel ih =>
    intro pos acc rs hpos h
    rw [packedVarintLoop] at h
    by_cases hs : stop ≤ pos
    · simp only [hs, ite_true] at h
      injection h with h
      have : pos = stop := by omega
      subst this
      exact ⟨[], by simp [h], by simpa [seg_self] using IsBodies.nil, by simp⟩
    · simp only [hs, ite_false] at h
      cases hv : readVarint b stop pos with
      | error e => rw [hv] at h; cases h
      | ok r =>
        obtain ⟨v, p⟩ := r
        rw [hv] at h
        dsimp only at h
        obtain ⟨v1, v2, v3, v4⟩ := readVarint_sound hv
        obtain ⟨ws, e1, e2, e3⟩ := ih _ _ _ v2 h
        refine ⟨.varint v :: ws, by simp [e1], ?_, ?_⟩
        · rw [seg_append (m := p) (by omega) v2]
          exact IsBodies.cons (IsBody.varint v4) e2
        · intro it hit
          cases hit with
          | head => rfl
          | tail _ hit => exact e3 it hit

theorem packedFixedLoop_sound (b : ByteArray) (stop : Nat) (wide : Bool) :
    ∀ (fuel pos : Nat) (acc : Array Item) (rs : List Item), pos ≤ stop →
      packedFixedLoop b stop wide fuel pos acc = .ok rs →
      ∃ ws, rs = acc.toList ++ ws ∧ IsBodies (ws.map (Item.toVal b)) (seg b pos stop) ∧
        ∀ it ∈ ws, it.wireType = if wide then 1 else 5 := by
  intro fuel
  induction fuel with
  | zero => intro pos acc rs _ h; simp [packedFixedLoop] at h
  | succ fuel ih =>
    intro pos acc rs hpos h
    rw [packedFixedLoop] at h
    by_cases hs : stop ≤ pos
    · simp only [hs, ite_true] at h
      injection h with h
      have : pos = stop := by omega
      subst this
      exact ⟨[], by simp [h], by simpa [seg_self] using IsBodies.nil, by simp⟩
    · simp only [hs, ite_false] at h
      cases wide with
      | true =>
        simp only [ite_true] at h
        cases hv : readFixed b stop 8 pos with
        | none => rw [hv] at h; cases h
        | some n =>
          rw [hv] at h
          dsimp only at h
          obtain ⟨hb, hle⟩ := isBody_fixed64 hv
          obtain ⟨ws, e1, e2, e3⟩ := ih _ _ _ hle h
          refine ⟨.fixed64 n.toUInt64 :: ws, by simp [e1], ?_, ?_⟩
          · rw [seg_append (m := pos + 8) (by omega) hle]
            exact IsBodies.cons hb e2
          · intro it hit
            cases hit with
            | head => rfl
            | tail _ hit => exact e3 it hit
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        cases hv : readFixed b stop 4 pos with
        | none => rw [hv] at h; cases h
        | some n =>
          rw [hv] at h
          dsimp only at h
          obtain ⟨hb, hle⟩ := isBody_fixed32 hv
          obtain ⟨ws, e1, e2, e3⟩ := ih _ _ _ hle h
          refine ⟨.fixed32 n.toUInt32 :: ws, by simp [e1], ?_, ?_⟩
          · rw [seg_append (m := pos + 4) (by omega) hle]
            exact IsBodies.cons hb e2
          · intro it hit
            cases hit with
            | head => rfl
            | tail _ hit => exact e3 it hit

/-- **`parsePackedRange` が受け付けた範囲のバイトは、答えた値の中身を順に並べたものちょうど
そのものであり、どの値も指定した wire type（0、1、5 のいずれか）である。**

変数:
* `wireType` — 要素の wire type。
* `b` — 入力のバイト列。
* `start`、`stop` — 読んだ範囲。
* `items` — `parsePackedRange` が答えた値の並び。 -/
theorem parsePackedRange_sound {wireType : Nat} {b : ByteArray} {start stop : Nat}
    {items : List Item} (h : parsePackedRange wireType b start stop = .ok items) :
    IsBodies (items.map (Item.toVal b)) (seg b start stop) ∧
      (∀ it ∈ items, it.wireType = wireType) ∧ wireType ≠ 2 := by
  unfold parsePackedRange at h
  by_cases hc : start ≤ stop ∧ stop ≤ b.size
  · simp only [hc, and_self, ite_true] at h
    split at h
    · obtain ⟨ws, e1, e2, e3⟩ := packedVarintLoop_sound b stop _ _ _ _ hc.1 h
      simp only [List.nil_append] at e1
      subst e1
      exact ⟨e2, e3, by omega⟩
    · obtain ⟨ws, e1, e2, e3⟩ := packedFixedLoop_sound b stop true _ _ _ _ hc.1 h
      simp only [List.nil_append] at e1
      subst e1
      exact ⟨e2, by simpa using e3, by omega⟩
    · obtain ⟨ws, e1, e2, e3⟩ := packedFixedLoop_sound b stop false _ _ _ _ hc.1 h
      simp only [List.nil_append] at e1
      subst e1
      exact ⟨e2, by simpa using e3, by omega⟩
    · cases h
  · simp only [hc, ite_false] at h; cases h

/-! ## The records determine the fields: one reading only -/

theorem IsVarint.prefix_unique {l l' r r' : List UInt8} {n n' : Nat} (h : IsVarint l n)
    (h' : IsVarint l' n') (e : l ++ r = l' ++ r') : l = l' ∧ n = n' ∧ r = r' := by
  induction h generalizing l' n' with
  | last x hx =>
    cases h' with
    | last x' hx' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1
      exact ⟨rfl, rfl, e2⟩
    | more x' rest' v' hx' _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨e1, _⟩ := e
      subst e1
      exact absurd hx hx'
  | more x rest v hx _ ih =>
    cases h' with
    | last x' hx' =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨e1, _⟩ := e
      subst e1
      exact absurd hx' hx
    | more x' rest' v' hx' ht' =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1
      obtain ⟨g1, g2, g3⟩ := ih ht' e2
      subst g1; subst g2
      exact ⟨rfl, rfl, g3⟩

theorem fixedList_inj : ∀ (width n n' : Nat), n < 256 ^ width → n' < 256 ^ width →
    fixedList width n = fixedList width n' → n = n' := by
  intro width
  induction width with
  | zero => intro n n' h h' _; simp at h h'; omega
  | succ w ih =>
    intro n n' h h' e
    simp only [fixedList, List.cons.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [Nat.pow_succ] at h h'
    have := ih (n / 256) (n' / 256) (by omega) (by omega) e2
    have e3 : (n % 256).toUInt8.toNat = (n' % 256).toUInt8.toNat := by rw [e1]
    simp at e3
    omega

theorem append_inj_of_length {l l' r r' : List UInt8} (e : l ++ r = l' ++ r')
    (hl : l.length = l'.length) : l = l' ∧ r = r' :=
  List.append_inj e hl

theorem IsBody.unique {w w' : WireVal} {l l' r r' : List UInt8} (h : IsBody w l)
    (h' : IsBody w' l') (hw : w.wireType = w'.wireType) (e : l ++ r = l' ++ r') :
    w = w' ∧ l = l' ∧ r = r' := by
  cases h with
  | varint hv =>
    cases h' with
    | varint hv' =>
      obtain ⟨g1, g2, g3⟩ := hv.prefix_unique hv' e
      exact ⟨by rw [UInt64.toNat.inj g2], g1, g3⟩
    | fixed64 v' => cases hw
    | bytes _ => cases hw
    | fixed32 v' => cases hw
  | fixed64 v =>
    cases h' with
    | varint _ => cases hw
    | fixed64 v' =>
      obtain ⟨g1, g2⟩ := append_inj_of_length e (by simp [fixedList_length])
      have := fixedList_inj 8 _ _ (by rw [pow_256_8]; simpa using v.toNat_lt)
        (by rw [pow_256_8]; simpa using v'.toNat_lt) g1
      exact ⟨by rw [UInt64.toNat.inj this], g1, g2⟩
    | bytes _ => cases hw
    | fixed32 v' => cases hw
  | bytes hv =>
    cases h' with
    | varint _ => cases hw
    | fixed64 v' => cases hw
    | bytes hv' =>
      rename_i p l1 p' l1'
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨g1, g2, g3⟩ := hv.prefix_unique hv' e
      obtain ⟨g4, g5⟩ := append_inj_of_length g3 (by simpa using g2)
      have : p = p' := by
        apply ByteArray.ext
        apply Array.ext'
        exact g4
      subst this; subst g1
      exact ⟨rfl, rfl, g5⟩
    | fixed32 v' => cases hw
  | fixed32 v =>
    cases h' with
    | varint _ => cases hw
    | fixed64 v' => cases hw
    | bytes _ => cases hw
    | fixed32 v' =>
      obtain ⟨g1, g2⟩ := append_inj_of_length e (by simp [fixedList_length])
      have := fixedList_inj 4 _ _ (by rw [pow_256_4]; simpa using v.toNat_lt)
        (by rw [pow_256_4]; simpa using v'.toNat_lt) g1
      exact ⟨by rw [UInt32.toNat.inj this], g1, g2⟩

theorem WireVal.wireType_lt (w : WireVal) : w.wireType < 8 := by
  cases w <;> simp [WireVal.wireType]

theorem IsVarint.ne_nil {l : List UInt8} {n : Nat} (h : IsVarint l n) : l ≠ [] := by
  cases h <;> simp

theorem IsBody.ne_nil {w : WireVal} {l : List UInt8} (h : IsBody w l) : l ≠ [] := by
  cases h with
  | varint hv => exact hv.ne_nil
  | fixed64 v => simp [fixedList]
  | bytes hv => simp [hv.ne_nil]
  | fixed32 v => simp [fixedList]

theorem IsFields.unique' {fs : List (Nat × WireVal)} {bs : List UInt8} (h : IsFields fs bs) :
    ∀ {fs' : List (Nat × WireVal)} {bs' : List UInt8}, IsFields fs' bs' → bs = bs' → fs = fs' := by
  induction h with
  | nil =>
    intro fs' bs' h' e
    cases h' with
    | nil => rfl
    | cons _ _ ht _ _ =>
      have := ht.ne_nil
      simp at e
      exact absurd e.1 this
  | @cons num w t body rest fs0 h1 h2 ht hb _ ih =>
    intro fs' bs' h' e
    cases h' with
    | nil =>
      have := ht.ne_nil
      simp at e
      exact absurd e.1 this
    | @cons num' w' t' body' rest' fs0' h1' h2' ht' hb' hr' =>
      obtain ⟨g1, g2, g3⟩ := ht.prefix_unique ht' e
      have hw := w.wireType_lt
      have hw' := w'.wireType_lt
      have hn : num = num' := by omega
      have hwt : w.wireType = w'.wireType := by omega
      obtain ⟨g4, g5, g6⟩ := hb.unique hb' hwt g3
      subst hn; subst g4
      rw [ih hr' g6]

/-- **1 つのバイトの並びをレコードの並びとして読む読み方は 1 通りしかない：同じバイトの並びが
2 つのフィールドの並びのレコードであるなら、2 つの並びは等しい。**

変数:
* `fs`、`fs'` — フィールド（番号と値）の並び。
* `bs` — バイトの並び。 -/
theorem IsFields.unique {fs fs' : List (Nat × WireVal)} {bs : List UInt8} (h : IsFields fs bs)
    (h' : IsFields fs' bs) : fs = fs' :=
  h.unique' h' rfl

theorem IsBodies.unique' {wt : Nat} {ws : List WireVal} {bs : List UInt8}
    (h : IsBodies ws bs) :
    ∀ {ws' : List WireVal} {bs' : List UInt8}, IsBodies ws' bs' → bs = bs' →
      (∀ x ∈ ws, x.wireType = wt) → (∀ x ∈ ws', x.wireType = wt) → ws = ws' := by
  induction h with
  | nil =>
    intro ws' bs' h' e _ _
    cases h' with
    | nil => rfl
    | cons hb _ =>
      have := hb.ne_nil
      simp at e
      exact absurd e.1 this
  | @cons w l r ws0 hb _ ih =>
    intro ws' bs' h' e hw hw'
    cases h' with
    | nil =>
      have := hb.ne_nil
      simp at e
      exact absurd e.1 this
    | @cons w' l' r' ws0' hb' hr' =>
      have e1 := hw w (by simp)
      have e2 := hw' w' (by simp)
      obtain ⟨g1, g2, g3⟩ := hb.unique hb' (by rw [e1, e2]) e
      subst g1
      rw [ih hr' g3 (fun x hx => hw x (by simp [hx])) (fun x hx => hw' x (by simp [hx]))]

/-- **packed 形式の中身を、決まった wire type の値の並びとして読む読み方は 1 通りしかない。**

変数:
* `wt` — 要素の wire type。
* `ws`、`ws'` — 値の並び。どの値も wire type は `wt`。
* `bs` — バイトの並び。 -/
theorem IsBodies.unique {wt : Nat} {ws ws' : List WireVal} {bs : List UInt8} (h : IsBodies ws bs)
    (h' : IsBodies ws' bs) (hw : ∀ x ∈ ws, x.wireType = wt) (hw' : ∀ x ∈ ws', x.wireType = wt) :
    ws = ws' :=
  h.unique' h' rfl hw hw'

end Flowtract.Proto.Wire

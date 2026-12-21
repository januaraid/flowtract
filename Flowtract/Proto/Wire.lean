/-!
# Flowtract.Proto.Wire — the protobuf wire format

The analyzer of GoogleSQL answers with a serialized protobuf message. This module is the
lowest layer of reading it: the bytes of one message become the list of its fields — field
number and raw value — in the order of the bytes, and such a list becomes bytes again.
Nothing here knows a message type; what a field means is decided one layer up
(`Flowtract.Proto.Decode`), with the descriptors of the analyzer build.

`parse` accepts exactly the four wire types that proto2 and proto3 messages without groups
use, and refuses everything else:

* a group (wire types 3 and 4) and the wire types 6 and 7;
* field number 0 and a field number above `maxFieldNumber` (2^29 - 1);
* a varint longer than 10 bytes, and a 10-byte varint whose value does not fit 64 bits;
* input that ends inside a tag, a varint, a fixed-width value or a length-delimited value
  (a declared length that exceeds the buffer).

A varint that is longer than necessary (for example `0x80 0x00` for 0) is accepted, as
protobuf accepts it; `emit` always writes the shortest form. Numbers are computed as
natural numbers and only then stored as `UInt64` / `UInt32`, so that the statements about
them are statements of ordinary arithmetic.

`parse_emit` states that `parse` reads back what `emit` wrote, for every field list whose
field numbers are in the valid range. It says nothing about bytes that `emit` did not write
(for example that different byte strings give different field lists: they do not, because
of the longer varints). What holds of every input that `parse` accepts — the bytes are
exactly the records of the fields read, and nothing is skipped — is stated in
`Flowtract.Proto.WireSound`.

All recursion is structural on a fuel value bounded by the input size. Reading works on
indices into one byte array: `parseRange` reads a range of it and answers a
length-delimited value as a range (`Item.span`), so that a nested message is read in place
and nothing is copied; `parse` is `parseRange` over the whole array with the contents
extracted.
-/

namespace Flowtract.Proto.Wire

/-- 意味: フィールド番号の上限（2^29 - 1）。これを超える番号と 0 は受け付けない。 -/
def maxFieldNumber : Nat := 536870911

/-- 意味: ワイヤ形式の 1 つのフィールドの値。可変長整数（wire type 0）、固定 64 ビット（1）、
長さ付きのバイト列（2）、固定 32 ビット（5）のいずれか。型の解釈（符号、文字列、入れ子の
メッセージ）はここでは行わない。 -/
inductive WireVal where
  | varint (v : UInt64)
  | fixed64 (v : UInt64)
  | bytes (b : ByteArray)
  | fixed32 (v : UInt32)
  deriving DecidableEq, Inhabited

/-- 意味: 値の wire type の番号。 -/
def WireVal.wireType : WireVal → Nat
  | .varint _ => 0
  | .fixed64 _ => 1
  | .bytes _ => 2
  | .fixed32 _ => 5

/-- 意味: 読み取りの途中の、1 つのフィールドの値。長さ付きの値は中身を複写せず、元のバイト列の
中の範囲（開始位置と終了位置）で指す。 -/
inductive Item where
  | varint (v : UInt64)
  | fixed64 (v : UInt64)
  | span (start stop : Nat)
  | fixed32 (v : UInt32)
  deriving DecidableEq, Inhabited

/-- 意味: 値の wire type の番号。 -/
def Item.wireType : Item → Nat
  | .varint _ => 0
  | .fixed64 _ => 1
  | .span _ _ => 2
  | .fixed32 _ => 5

/-- 意味: 範囲で指した値を、元のバイト列 `b` から中身を取り出した値にする。 -/
def Item.toVal (b : ByteArray) : Item → WireVal
  | .varint v => .varint v
  | .fixed64 v => .fixed64 v
  | .span start stop => .bytes (b.extract start stop)
  | .fixed32 v => .fixed32 v

/-! ## Reading

Every reader works on a range `pos … stop` of one byte array and never looks at a byte at or
after `stop`; a nested message is read in place, as a range of the same array. -/

/-- 意味: 位置 `pos` から可変長整数を自然数として読む。結果は値と次の位置。`fuel` は読んでよい
バイト数で、使い切ると拒否する。`stop` より前で終わらないときも拒否する。 -/
def readVarintNat (b : ByteArray) (stop : Nat) :
    (fuel : Nat) → (pos : Nat) → Except String (Nat × Nat)
  | 0, _ => .error "varint longer than 10 bytes"
  | fuel + 1, pos =>
    if h : pos < b.size ∧ pos < stop then
      let x := (b[pos]'h.1).toNat
      if x < 128 then .ok (x, pos + 1)
      else
        match readVarintNat b stop fuel (pos + 1) with
        | .ok (v, p) => .ok (x - 128 + 128 * v, p)
        | .error e => .error e
    else .error "truncated varint"

/-- 意味: 位置 `pos` から可変長整数（最大 10 バイト、64 ビットに収まる値）を読む。 -/
def readVarint (b : ByteArray) (stop pos : Nat) : Except String (UInt64 × Nat) :=
  match readVarintNat b stop 10 pos with
  | .ok (n, p) =>
    if n < 18446744073709551616 then .ok (n.toUInt64, p)
    else .error "varint overflows 64 bits"
  | .error e => .error e

/-- 意味: 位置 `pos` からの `width` バイトを、下位バイトが先の自然数として読む。`stop` より前に
足りなければ「なし」。 -/
def readFixed (b : ByteArray) (stop : Nat) : (width : Nat) → (pos : Nat) → Option Nat
  | 0, _ => some 0
  | width + 1, pos =>
    if h : pos < b.size ∧ pos < stop then
      match readFixed b stop width (pos + 1) with
      | some r => some ((b[pos]'h.1).toNat + 256 * r)
      | none => none
    else none

/-- The loop of `parseRange`: one field per step, results collected in `acc`. -/
def parseLoop (b : ByteArray) (stop : Nat) :
    (fuel : Nat) → (pos : Nat) → Array (Nat × Item) → Except String (List (Nat × Item))
  | 0, _, _ => .error "internal: parse fuel exhausted"
  | fuel + 1, pos, acc =>
    if stop ≤ pos then .ok acc.toList
    else
      match readVarint b stop pos with
      | .error e => .error e
      | .ok (tag, p) =>
        let num := tag.toNat / 8
        if num = 0 then .error "field number 0"
        else if maxFieldNumber < num then .error "field number above 2^29 - 1"
        else
          match tag.toNat % 8 with
          | 0 =>
            match readVarint b stop p with
            | .error e => .error e
            | .ok (v, p') => parseLoop b stop fuel p' (acc.push (num, .varint v))
          | 1 =>
            match readFixed b stop 8 p with
            | none => .error "truncated fixed64"
            | some n => parseLoop b stop fuel (p + 8) (acc.push (num, .fixed64 n.toUInt64))
          | 2 =>
            match readVarint b stop p with
            | .error e => .error e
            | .ok (len, p') =>
              if p' + len.toNat ≤ stop then
                parseLoop b stop fuel (p' + len.toNat) (acc.push (num, .span p' (p' + len.toNat)))
              else .error "length exceeds the buffer"
          | 5 =>
            match readFixed b stop 4 p with
            | none => .error "truncated fixed32"
            | some n => parseLoop b stop fuel (p + 4) (acc.push (num, .fixed32 n.toUInt32))
          | 3 => .error "group (wire type 3) is not supported"
          | 4 => .error "group (wire type 4) is not supported"
          | _ => .error "invalid wire type"

/-- 意味: バイト列 `b` の範囲 `start … stop` を 1 つのメッセージとして、フィールド（番号と値）の
並びに読む。長さ付きの値は `b` の中の範囲で指す。範囲が `b` に収まらないときと、`parse` が拒否する
内容は拒否する。 -/
def parseRange (b : ByteArray) (start stop : Nat) : Except String (List (Nat × Item)) :=
  if start ≤ stop ∧ stop ≤ b.size then parseLoop b stop (stop - start + 1) start #[]
  else .error "internal: range outside the buffer"

/-- 意味: 1 つのメッセージのバイト列を、フィールド（番号と値）の並びに読む。並びはバイト列に
現れた順。グループ、wire type 6・7、範囲外のフィールド番号、長すぎる・64 ビットに収まらない
可変長整数、途中で終わる入力は拒否する。

例: バイト列 `08 01` は、番号 1 の可変長整数 1 のフィールド 1 つ。 -/
def parse (b : ByteArray) : Except String (List (Nat × WireVal)) :=
  match parseRange b 0 b.size with
  | .ok fs => .ok (fs.map (fun f => (f.1, f.2.toVal b)))
  | .error e => .error e

/-- The loop of `parsePackedRange` for varints. -/
def packedVarintLoop (b : ByteArray) (stop : Nat) :
    (fuel : Nat) → (pos : Nat) → Array Item → Except String (List Item)
  | 0, _, _ => .error "internal: parse fuel exhausted"
  | fuel + 1, pos, acc =>
    if stop ≤ pos then .ok acc.toList
    else
      match readVarint b stop pos with
      | .error e => .error e
      | .ok (v, p) => packedVarintLoop b stop fuel p (acc.push (.varint v))

/-- The loop of `parsePackedRange` for fixed-width values (`wide`: 8 bytes, otherwise 4). -/
def packedFixedLoop (b : ByteArray) (stop : Nat) (wide : Bool) :
    (fuel : Nat) → (pos : Nat) → Array Item → Except String (List Item)
  | 0, _, _ => .error "internal: parse fuel exhausted"
  | fuel + 1, pos, acc =>
    if stop ≤ pos then .ok acc.toList
    else
      match readFixed b stop (if wide then 8 else 4) pos with
      | none => .error "packed fixed-width values end inside a value"
      | some n =>
        packedFixedLoop b stop wide fuel (pos + (if wide then 8 else 4))
          (acc.push (if wide then .fixed64 n.toUInt64 else .fixed32 n.toUInt32))

/-- 意味: バイト列 `b` の範囲 `start … stop` を packed 形式（長さ付きフィールドの中に、タグなしで
値を並べた形式）の中身として、wire type `wireType`（0、1、5 のいずれか）の値の並びに読む。
それ以外の wire type は拒否する。 -/
def parsePackedRange (wireType : Nat) (b : ByteArray) (start stop : Nat) :
    Except String (List Item) :=
  if start ≤ stop ∧ stop ≤ b.size then
    match wireType with
    | 0 => packedVarintLoop b stop (stop - start + 1) start #[]
    | 1 => packedFixedLoop b stop true (stop - start + 1) start #[]
    | 5 => packedFixedLoop b stop false (stop - start + 1) start #[]
    | _ => .error "values of this wire type cannot be packed"
  else .error "internal: range outside the buffer"

/-- 意味: packed 形式の中身のバイト列を、wire type `wireType`（0、1、5 のいずれか）の値の並びに
読む。 -/
def parsePacked (wireType : Nat) (b : ByteArray) : Except String (List WireVal) :=
  match parsePackedRange wireType b 0 b.size with
  | .ok vs => .ok (vs.map (Item.toVal b))
  | .error e => .error e

/-! ## Writing -/

/-- 意味: 自然数の可変長整数としてのバイトの並び（最短の形）。`fuel` はバイト数の上限。 -/
def varintList : (fuel : Nat) → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: varintList fuel (n / 128)

/-- 意味: 自然数の、下位バイトが先の `width` バイト。 -/
def fixedList : (width : Nat) → Nat → List UInt8
  | 0, _ => []
  | width + 1, n => (n % 256).toUInt8 :: fixedList width (n / 256)

/-- 意味: 値の中身（タグを除く部分）のバイト列を `acc` の後ろに書く。 -/
def emitBody (acc : ByteArray) : WireVal → ByteArray
  | .varint v => acc ++ ByteArray.mk (varintList 10 v.toNat).toArray
  | .fixed64 v => acc ++ ByteArray.mk (fixedList 8 v.toNat).toArray
  | .bytes p => acc ++ ByteArray.mk (varintList 10 p.size).toArray ++ p
  | .fixed32 v => acc ++ ByteArray.mk (fixedList 4 v.toNat).toArray

/-- 意味: 1 つのフィールド（タグと中身）を `acc` の後ろに書く。 -/
def emitField (acc : ByteArray) (f : Nat × WireVal) : ByteArray :=
  emitBody (acc ++ ByteArray.mk (varintList 10 (f.1 * 8 + f.2.wireType)).toArray) f.2

/-- 意味: フィールドの並びを、その順に 1 つのメッセージのバイト列として書く。可変長整数は最短の
形で書く。

例: 番号 1 の可変長整数 1 のフィールド 1 つは、バイト列 `08 01`。 -/
def emit (fs : List (Nat × WireVal)) : ByteArray :=
  fs.foldl emitField ByteArray.empty

/-- 意味: 値の並びを packed 形式の中身（タグなしで値を並べたバイト列）として書く。 -/
def emitPacked (vs : List WireVal) : ByteArray :=
  vs.foldl emitBody ByteArray.empty

/-! ## Signed values -/

/-- 意味: ZigZag 符号化（`sint32` / `sint64`）：0, -1, 1, -2, … を 0, 1, 2, 3, … に写す。 -/
def zigzag (i : Int) : Nat :=
  if 0 ≤ i then (2 * i).toNat else (-2 * i - 1).toNat

/-- 意味: ZigZag 符号化の逆。 -/
def unzigzag (n : Nat) : Int :=
  if n % 2 = 0 then (n / 2 : Nat) else -((n / 2 : Nat) : Int) - 1

/-- 意味: 64 ビットの 2 の補数として読んだ値（`n < 2^64` のとき）。 -/
def signed64 (n : Nat) : Int :=
  if n < 9223372036854775808 then (n : Int) else (n : Int) - 18446744073709551616

/-- 意味: 32 ビットの 2 の補数として読んだ値（`n < 2^32` のとき）。 -/
def signed32 (n : Nat) : Int :=
  if n < 2147483648 then (n : Int) else (n : Int) - 4294967296

/-- 意味: 整数の 64 ビットの 2 の補数表現。`-2^63 ≤ i < 2^63` の外は「なし」。 -/
def unsigned64? (i : Int) : Option Nat :=
  if 0 ≤ i then
    if i < 9223372036854775808 then some i.toNat else none
  else if -9223372036854775808 ≤ i then some (i + 18446744073709551616).toNat
  else none

/-- 意味: 整数の 32 ビットの 2 の補数表現。`-2^31 ≤ i < 2^31` の外は「なし」。 -/
def unsigned32? (i : Int) : Option Nat :=
  if 0 ≤ i then
    if i < 2147483648 then some i.toNat else none
  else if -2147483648 ≤ i then some (i + 4294967296).toNat
  else none

/-! ## What is proved: `parse` reads back what `emit` wrote -/

/-- 意味: `emit` が書けるフィールド：番号が 1 以上 `maxFieldNumber` 以下で、長さ付きの値の長さが
64 ビットに収まる。 -/
def FieldOk (f : Nat × WireVal) : Prop :=
  1 ≤ f.1 ∧ f.1 ≤ maxFieldNumber ∧ ∀ p, f.2 = .bytes p → p.size < 18446744073709551616

/-- 意味: ZigZag 符号化してから戻すと、元の整数になる。 -/
theorem unzigzag_zigzag (i : Int) : unzigzag (zigzag i) = i := by
  unfold unzigzag zigzag; split <;> split <;> omega

/-- 意味: ZigZag 符号化を戻してから符号化すると、元の自然数になる。 -/
theorem zigzag_unzigzag (n : Nat) : zigzag (unzigzag n) = n := by
  unfold unzigzag zigzag; split <;> split <;> omega

/-- 意味: 64 ビットの値を符号付きとして読み、再び 2 の補数表現にすると、元の値になる。 -/
theorem unsigned64?_signed64 (n : Nat) (h : n < 18446744073709551616) :
    unsigned64? (signed64 n) = some n := by
  unfold unsigned64? signed64; split <;> split <;> (try split) <;> first | omega | (simp only [Option.some.injEq]; omega)

/-- 意味: 32 ビットの値を符号付きとして読み、再び 2 の補数表現にすると、元の値になる。 -/
theorem unsigned32?_signed32 (n : Nat) (h : n < 4294967296) :
    unsigned32? (signed32 n) = some n := by
  unfold unsigned32? signed32; split <;> split <;> (try split) <;> first | omega | (simp only [Option.some.injEq]; omega)

/-- A byte list seen at a position of a byte array. -/
theorem byte_at {b : ByteArray} {pos : Nat} {x : UInt8} {rest : List UInt8}
    (h : b.data.toList.drop pos = x :: rest) :
    ∃ hp : pos < b.size, b[pos] = x ∧ b.data.toList.drop (pos + 1) = rest := by
  have hlt : pos < b.data.toList.length := by
    apply Nat.lt_of_not_le; intro hle
    rw [List.drop_of_length_le hle] at h; cases h
  rw [List.drop_eq_getElem_cons hlt] at h
  injection h with h1 h2
  have hp : pos < b.size := by simpa using hlt
  exact ⟨hp, by simpa [ByteArray.getElem_eq_getElem_data] using h1, h2⟩

theorem drop_add_append {b : ByteArray} {pos : Nat} {l rest : List UInt8}
    (h : b.data.toList.drop pos = l ++ rest) :
    b.data.toList.drop (pos + l.length) = rest := by
  rw [← List.drop_drop, h]; simp

theorem readVarintNat_list (b : ByteArray) :
    ∀ (fuel n pos : Nat) (rest : List UInt8), n < 128 ^ (fuel + 1) →
      b.data.toList.drop pos = varintList (fuel + 1) n ++ rest →
      readVarintNat b b.size (fuel + 1) pos = .ok (n, pos + (varintList (fuel + 1) n).length) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n pos rest hn h
    have hn : n < 128 := by simpa using hn
    simp only [varintList, hn, ite_true, List.cons_append, List.nil_append] at h ⊢
    obtain ⟨hp, hx, _⟩ := byte_at h
    have : (n.toUInt8).toNat = n := by simp; omega
    simp [readVarintNat, hp, hx, this, hn]
  | succ fuel ih =>
    intro n pos rest hn h
    rw [varintList] at h ⊢
    by_cases hlt : n < 128
    · simp only [hlt, ite_true, List.cons_append, List.nil_append] at h ⊢
      obtain ⟨hp, hx, _⟩ := byte_at h
      have : (n.toUInt8).toNat = n := by simp; omega
      simp [readVarintNat, hp, hx, this, hlt]
    · simp only [hlt, ite_false, List.cons_append] at h ⊢
      obtain ⟨hp, hx, hrest⟩ := byte_at h
      have hb : ((n % 128 + 128).toUInt8).toNat = n % 128 + 128 := by simp; omega
      have hn' : n / 128 < 128 ^ (fuel + 1) := by
        rw [Nat.pow_succ] at hn; omega
      have := ih (n / 128) (pos + 1) rest hn' hrest
      rw [readVarintNat]
      simp only [hp, and_self, dite_true, hx, hb, this]
      have : ¬ (n % 128 + 128 < 128) := by omega
      simp only [this, ite_false, List.length_cons]
      congr 2
      · omega
      · omega

theorem varintList_length_pos (n : Nat) : 0 < (varintList 10 n).length := by
  rw [varintList]; split <;> simp

theorem readVarint_list {b : ByteArray} {n pos : Nat} {rest : List UInt8}
    (hn : n < 18446744073709551616)
    (h : b.data.toList.drop pos = varintList 10 n ++ rest) :
    readVarint b b.size pos = .ok (n.toUInt64, pos + (varintList 10 n).length) := by
  have := readVarintNat_list b 9 n pos rest (by omega) h
  simp [readVarint, this, hn]

theorem fixedList_length (width n : Nat) : (fixedList width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ w ih => simp [fixedList, ih]

theorem readFixed_list (b : ByteArray) :
    ∀ (width n pos : Nat) (rest : List UInt8), n < 256 ^ width →
      b.data.toList.drop pos = fixedList width n ++ rest → readFixed b b.size width pos = some n := by
  intro width
  induction width with
  | zero => intro n pos rest hn _; simp at hn; simp [readFixed, hn]
  | succ w ih =>
    intro n pos rest hn h
    simp only [fixedList, List.cons_append] at h
    obtain ⟨hp, hx, hrest⟩ := byte_at h
    have hn' : n / 256 < 256 ^ w := by rw [Nat.pow_succ] at hn; omega
    have hb : ((n % 256).toUInt8).toNat = n % 256 := by simp
    rw [readFixed]
    simp only [hp, and_self, dite_true, ih (n / 256) (pos + 1) rest hn' hrest, hx, hb]
    congr 1; omega

theorem extract_list {b p : ByteArray} {pos : Nat} {rest : List UInt8}
    (h : b.data.toList.drop pos = p.data.toList ++ rest) :
    b.extract pos (pos + p.size) = p := by
  apply ByteArray.ext
  apply Array.ext'
  simp [ByteArray.data_extract, Array.toList_extract, List.extract, h]

/-- The bytes of the content of a value, as a list. -/
def bodyList : WireVal → List UInt8
  | .varint v => varintList 10 v.toNat
  | .fixed64 v => fixedList 8 v.toNat
  | .bytes p => varintList 10 p.size ++ p.data.toList
  | .fixed32 v => fixedList 4 v.toNat

/-- The bytes of a field, as a list. -/
def fieldList (f : Nat × WireVal) : List UInt8 :=
  varintList 10 (f.1 * 8 + f.2.wireType) ++ bodyList f.2

theorem emitBody_list (acc : ByteArray) (w : WireVal) :
    (emitBody acc w).data.toList = acc.data.toList ++ bodyList w := by
  cases w <;> simp [emitBody, bodyList, ByteArray.data_append]

theorem emitField_list (acc : ByteArray) (f : Nat × WireVal) :
    (emitField acc f).data.toList = acc.data.toList ++ fieldList f := by
  simp [emitField, fieldList, emitBody_list, ByteArray.data_append]

theorem foldl_emitField_list (fs : List (Nat × WireVal)) (acc : ByteArray) :
    (fs.foldl emitField acc).data.toList = acc.data.toList ++ fs.flatMap fieldList := by
  induction fs generalizing acc with
  | nil => simp
  | cons f fs ih => simp [ih, emitField_list]

@[simp] theorem Item.toVal_varint (b : ByteArray) (v : UInt64) :
    Item.toVal b (.varint v) = .varint v := rfl
@[simp] theorem Item.toVal_fixed64 (b : ByteArray) (v : UInt64) :
    Item.toVal b (.fixed64 v) = .fixed64 v := rfl
@[simp] theorem Item.toVal_fixed32 (b : ByteArray) (v : UInt32) :
    Item.toVal b (.fixed32 v) = .fixed32 v := rfl
@[simp] theorem Item.toVal_span (b : ByteArray) (i j : Nat) :
    Item.toVal b (.span i j) = .bytes (b.extract i j) := rfl

theorem parseLoop_list (b : ByteArray) :
    ∀ (fs : List (Nat × WireVal)), (∀ f ∈ fs, FieldOk f) →
      ∀ (fuel pos : Nat) (acc : Array (Nat × Item)), b.size - pos < fuel →
        b.data.toList.drop pos = fs.flatMap fieldList →
        ∃ rs, parseLoop b b.size fuel pos acc = .ok rs ∧
          rs.map (fun f => (f.1, f.2.toVal b))
            = acc.toList.map (fun f => (f.1, f.2.toVal b)) ++ fs := by
  intro fs
  induction fs with
  | nil =>
    intro _ fuel pos acc hf h
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have : b.size ≤ pos := by
      have := congrArg List.length h
      simp at this; omega
    exact ⟨acc.toList, by simp [parseLoop, this], by simp⟩
  | cons f fs ih =>
    intro hwf fuel pos acc hf h
    obtain ⟨num, w⟩ := f
    have hnum := hwf (num, w) (by simp)
    simp only [FieldOk, maxFieldNumber] at hnum
    have ih := ih (fun f hf => hwf f (by simp [hf]))
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.flatMap_cons, fieldList, List.append_assoc] at h
    have hwt : w.wireType < 8 := by cases w <;> simp [WireVal.wireType]
    have htag := readVarint_list (b := b) (n := num * 8 + w.wireType) (pos := pos) (by omega) h
    have hpos : pos < b.size := by
      have h1 := congrArg List.length h
      have h2 := varintList_length_pos (num * 8 + w.wireType)
      simp at h1; omega
    have hrest := drop_add_append h
    generalize hp : pos + (varintList 10 (num * 8 + w.wireType)).length = p at htag hrest
    have hpp : pos < p := by
      have := varintList_length_pos (num * 8 + w.wireType); omega
    have htn : (num * 8 + w.wireType).toUInt64.toNat = num * 8 + w.wireType := by
      simp; omega
    rw [parseLoop]
    simp only [Nat.not_le.mpr hpos, ite_false, htag, htn]
    have h8 : (num * 8 + w.wireType) / 8 = num := by omega
    have hm : (num * 8 + w.wireType) % 8 = w.wireType := by omega
    simp only [h8, hm, maxFieldNumber]
    have hz : ¬ num = 0 := by omega
    have hmax : ¬ 536870911 < num := by omega
    simp only [hz, hmax, ite_false]
    cases w with
    | varint v =>
      simp only [WireVal.wireType, bodyList] at hrest ⊢
      have hv := readVarint_list (b := b) (n := v.toNat) (pos := p) (by simpa using v.toNat_lt) hrest
      have hr := drop_add_append hrest
      have hl := varintList_length_pos v.toNat
      simp only [hv]
      obtain ⟨rs, h1, h2⟩ := ih fuel _ (acc.push (num, .varint v.toNat.toUInt64)) (by omega) hr
      exact ⟨rs, h1, by simp [h2]⟩
    | fixed64 v =>
      simp only [WireVal.wireType, bodyList] at hrest ⊢
      have hv := readFixed_list b 8 v.toNat p _ (by simpa using v.toNat_lt) hrest
      have hr := drop_add_append hrest
      rw [fixedList_length] at hr
      simp only [hv]
      obtain ⟨rs, h1, h2⟩ := ih fuel _ (acc.push (num, .fixed64 v.toNat.toUInt64)) (by omega) hr
      exact ⟨rs, h1, by simp [h2]⟩
    | bytes q =>
      simp only [WireVal.wireType, bodyList, List.append_assoc] at hrest ⊢
      have hsz : q.size < 18446744073709551616 := hnum.2.2 q rfl
      have hv := readVarint_list (b := b) (n := q.size) (pos := p) hsz hrest
      have hr := drop_add_append hrest
      have hl := varintList_length_pos q.size
      generalize hp' : p + (varintList 10 q.size).length = p' at hv hr
      have hx := extract_list hr
      have hr2 := drop_add_append hr
      have hqn : q.size.toUInt64.toNat = q.size := by simp; omega
      have hle : p' + q.size ≤ b.size := by
        have h1 := congrArg List.length hr
        simp at h1
        have h0 := congrArg List.length hrest
        simp at h0
        omega
      simp only [hv, hqn, hle, ite_true]
      have : q.data.toList.length = q.size := by simp
      rw [this] at hr2
      obtain ⟨rs, h1, h2⟩ := ih fuel _ (acc.push (num, .span p' (p' + q.size))) (by omega) hr2
      exact ⟨rs, h1, by simp [h2, hx]⟩
    | fixed32 v =>
      simp only [WireVal.wireType, bodyList] at hrest ⊢
      have hv := readFixed_list b 4 v.toNat p _ (by simpa using v.toNat_lt) hrest
      have hr := drop_add_append hrest
      rw [fixedList_length] at hr
      simp only [hv]
      obtain ⟨rs, h1, h2⟩ := ih fuel _ (acc.push (num, .fixed32 v.toNat.toUInt32)) (by omega) hr
      exact ⟨rs, h1, by simp [h2]⟩

/-- 意味: 書けるフィールドだけの並びを `emit` で書いたバイト列を `parse` で読むと、元の並びが
そのまま得られる。`emit` が書いていないバイト列については何も述べない。 -/
theorem parse_emit (fs : List (Nat × WireVal))
    (h : ∀ f ∈ fs, FieldOk f) : parse (emit fs) = .ok fs := by
  obtain ⟨rs, h1, h2⟩ := parseLoop_list (emit fs) fs h ((emit fs).size + 1) 0 #[] (by omega)
    (by simp [emit, foldl_emitField_list])
  simp [parse, parseRange, h1, h2]

theorem packedVarintLoop_list (b : ByteArray) :
    ∀ (vs : List UInt64) (fuel pos : Nat) (acc : Array Item), b.size - pos < fuel →
      b.data.toList.drop pos = vs.flatMap (fun v => varintList 10 v.toNat) →
      packedVarintLoop b b.size fuel pos acc = .ok (acc.toList ++ vs.map .varint) := by
  intro vs
  induction vs with
  | nil =>
    intro fuel pos acc hf h
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have : b.size ≤ pos := by
      have := congrArg List.length h
      simp at this; omega
    simp [packedVarintLoop, this]
  | cons v vs ih =>
    intro fuel pos acc hf h
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.flatMap_cons] at h
    have hv := readVarint_list (b := b) (n := v.toNat) (pos := pos) (by simpa using v.toNat_lt) h
    have hl := varintList_length_pos v.toNat
    have hpos : pos < b.size := by
      have h1 := congrArg List.length h
      simp at h1; omega
    have hr := drop_add_append h
    rw [packedVarintLoop]
    simp only [Nat.not_le.mpr hpos, ite_false, hv]
    rw [ih fuel _ _ (by omega) hr]
    simp

/-- 意味: 可変長整数の並びを packed 形式で書いたバイト列を読むと、元の並びが得られる。 -/
theorem parsePacked_emitPacked_varint (vs : List UInt64) :
    parsePacked 0 (emitPacked (vs.map .varint)) = .ok (vs.map .varint) := by
  have hl : ∀ (ws : List UInt64) (acc : ByteArray),
      ((ws.map WireVal.varint).foldl emitBody acc).data.toList
        = acc.data.toList ++ ws.flatMap (fun v => varintList 10 v.toNat) := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih => intro acc; simp [ih, emitBody_list, bodyList]
  have := packedVarintLoop_list (emitPacked (vs.map .varint)) vs
    ((emitPacked (vs.map .varint)).size + 1) 0 #[] (by omega) (by simp [emitPacked, hl])
  simp [parsePacked, parsePackedRange, this, Function.comp_def]

end Flowtract.Proto.Wire

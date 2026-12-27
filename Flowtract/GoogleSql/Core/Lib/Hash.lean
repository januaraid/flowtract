import Flowtract.GoogleSql.Core.Lib.Text.Rule
import Flowtract.GoogleSql.Core.Lib.Hash.Md5
import Flowtract.GoogleSql.Core.Lib.Hash.Sha
import Flowtract.GoogleSql.Core.Lib.Hash.Farm

/-!
# Flowtract.GoogleSql.Core.Lib.Hash — the hash functions

The page "Hash functions" of the GoogleSQL reference names the algorithm of each: MD5, SHA-1, SHA-256 and SHA-512, and for
`FARM_FINGERPRINT` the function `Fingerprint64` of the open-source library FarmHash. They are written here from their public definitions, for
every argument; a STRING is hashed as its UTF-8 bytes.

**Two texts can have the same hash.** Nothing here says otherwise, and it could not be proved: there are more texts than hashes. What a
specification can assume is that the texts that occur in its tables do not collide (`Hash.NoCollision`).
-/

namespace Flowtract.GoogleSql.Core

/-- 意味: ハッシュ関数。 -/
inductive HashFn where
  | md5
  | sha1
  | sha256
  | sha512
  | farmFingerprint
  deriving DecidableEq, Repr

namespace HashFn
open Txt (utf8)

/-- 意味: 値のバイトの並び（STRING では UTF-8 で表したもの）に、BYTES を返すハッシュ関数 `hash` を適用した結果。 -/
def bytesOn (hash : List UInt8 → List UInt8) : List Datum → Except Err Value
  | [.str s] => .ok (bytesV (hash (utf8 s.toList)))
  | [.bytes s] => .ok (bytesV (hash s))
  | _ => .error .typeMismatch

/-- 意味: `FARM_FINGERPRINT(値)`。値のバイトの並び（STRING では UTF-8 で表したもの）の指紋。INT64。 -/
def farmOn : List Datum → Except Err Value
  | [.str s] => .ok (some (.int (Hash.farmFingerprint (utf8 s.toList))))
  | [.bytes s] => .ok (some (.int (Hash.farmFingerprint s)))
  | _ => .error .typeMismatch

/-- 意味: 関数それぞれの、SQL での名前、引数と結果の型、値。どれも STRING か BYTES を 1 つ取り、NULL には NULL を返し、失敗しない。 -/
def rule : HashFn → TextRule
  | .md5 => bytes "MD5" Hash.md5
  | .sha1 => bytes "SHA1" Hash.sha1
  | .sha256 => bytes "SHA256" Hash.sha256
  | .sha512 => bytes "SHA512" Hash.sha512
  | .farmFingerprint => .strict "FARM_FINGERPRINT" [([.string], .int64), ([.bytes], .int64)] farmOn
where
  bytes (text : String) (hash : List UInt8 → List UInt8) : TextRule :=
    .strict text [([.string], .bytes), ([.bytes], .bytes)] (bytesOn hash)

theorem rule_ok (f : HashFn) : f.rule.Ok := by
  cases f
  case farmFingerprint => text_rule farmOn with exact hasType_some.2 (Hash.farmFingerprint_range _)
  all_goals (unfold rule rule.bytes; text_rule bytesOn)

theorem never_fails (f : HashFn) : f.rule.refuses = false ∧ f.rule.measured = false := by cases f <;> exact ⟨rfl, rfl⟩

end HashFn

instance : Family HashFn where
  sig f := f.rule.sig
  forms f := f.rule.forms
  app f := f.rule.app
  total _ := true
  text f := f.rule.text
  code f := [f.ctorIdx]
  ctor
    | .md5 => .mk "md5" []
    | .sha1 => .mk "sha1" []
    | .sha256 => .mk "sha256" []
    | .sha512 => .mk "sha512" []
    | .farmFingerprint => .mk "farmFingerprint" []
  forms_all {f _ _ hl} hs _ := f.rule_ok.forms hs hl
  code_inj {f g} h := by cases f <;> cases g <;> first | rfl | (revert h; decide)
  typed {f _ _ _ _} hs ht h := by have := f.rule_ok.typed hs ht; rw [h] at this; exact this
  totals {f _ _ vs} hs ht _ := by
    have := f.rule_ok.typed hs ht
    cases e : f.rule.app vs with
    | ok v => exact ⟨v, rfl⟩
    | error x =>
      rw [e, f.never_fails.1] at this
      rcases this with rfl | this
      · exact absurd (f.rule_ok.size e).1 (by rw [f.never_fails.2]; decide)
      · exact absurd this.1 (by decide)
  proper {f _ _ _ _} hs ht h := by
    have := f.rule_ok.typed hs ht; rw [h] at this
    rcases this with rfl | ⟨_, rfl⟩ <;> rfl
  size {f _ _} h := absurd (f.rule_ok.size h).1 (by rw [f.never_fails.2]; decide)
  statics {f _ _ _ _} hs ht _ h := by
    have := f.rule_ok.typed hs ht; rw [h] at this
    rcases this with rfl | this
    · exact ⟨_, rfl⟩
    · rw [f.never_fails.1] at this; exact absurd this.1 (by decide)

/-! ## Keys made with a hash

What a proof about such a key needs: the functions on a text and on bytes, that a text is determined by its UTF-8 bytes and bytes by
their hexadecimal digits, and the assumption that the texts of the tables do not collide. -/

namespace Hash
open Txt (utf8 toHex)

section
variable (s : String) (b : List UInt8)

@[simp] theorem md5_str : Family.app HashFn.md5 [some (.str s)] = .ok (bytesV (md5 (utf8 s.toList))) := rfl
@[simp] theorem md5_bytes : Family.app HashFn.md5 [some (.bytes b)] = .ok (bytesV (md5 b)) := rfl
@[simp] theorem sha1_str : Family.app HashFn.sha1 [some (.str s)] = .ok (bytesV (sha1 (utf8 s.toList))) := rfl
@[simp] theorem sha1_bytes : Family.app HashFn.sha1 [some (.bytes b)] = .ok (bytesV (sha1 b)) := rfl
@[simp] theorem sha256_str : Family.app HashFn.sha256 [some (.str s)] = .ok (bytesV (sha256 (utf8 s.toList))) := rfl
@[simp] theorem sha256_bytes : Family.app HashFn.sha256 [some (.bytes b)] = .ok (bytesV (sha256 b)) := rfl
@[simp] theorem sha512_str : Family.app HashFn.sha512 [some (.str s)] = .ok (bytesV (sha512 (utf8 s.toList))) := rfl
@[simp] theorem sha512_bytes : Family.app HashFn.sha512 [some (.bytes b)] = .ok (bytesV (sha512 b)) := rfl
@[simp] theorem farmFingerprint_str :
    Family.app HashFn.farmFingerprint [some (.str s)] = .ok (some (.int (farmFingerprint (utf8 s.toList)))) := rfl
@[simp] theorem farmFingerprint_bytes : Family.app HashFn.farmFingerprint [some (.bytes b)] = .ok (some (.int (farmFingerprint b))) := rfl
@[simp] theorem hash_null (f : HashFn) : Family.app f [none] = .ok none := by cases f <;> rfl
end

/-- 題名: UTF-8 で表したバイトの並びが同じなら、もとの文字の並びも同じである -/
theorem utf8_inj {s t : List Char} : utf8 s = utf8 t ↔ s = t := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have e : s.utf8Encode = t.utf8Encode := by unfold List.utf8Encode; exact congrArg List.toByteArray h
  have := congrArg ByteArray.utf8Decode? e
  simpa using this

/-- 題名: 16 進数で書いた文字列が同じなら、もとのバイトの並びも同じである -/
theorem toHex_inj : ∀ {a b : List UInt8}, toHex a = toHex b ↔ a = b
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [toHex]
  | x :: a, y :: b => by
    have digit : ∀ m n : Fin 16, Txt.hexDigits.getD m.val '0' = Txt.hexDigits.getD n.val '0' → m = n := by decide
    have key : ∀ m n, m < 16 → n < 16 → Txt.hexDigits.getD m '0' = Txt.hexDigits.getD n '0' → m = n := fun m n hm hn h =>
      congrArg Fin.val (digit ⟨m, hm⟩ ⟨n, hn⟩ h)
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    simp only [toHex, List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    have hx := x.toNat_lt; have hy := y.toNat_lt
    have h1 := key _ _ (by omega) (by omega) h.1
    have h2 := key _ _ (by omega) (by omega) h.2.1
    rw [toHex_inj.1 h.2.2, UInt8.toNat_inj.1 (by omega : x.toNat = y.toNat)]

/-- 意味: バイトの並び `texts` の中では、`hash` の値が衝突しないこと。値の同じ 2 つは、もとも同じである。`texts` の外の並びについては、何も述べない。

例: `[1]` と `[2]` の MD5 は異なるので、`NoCollision md5 [[1], [2]]` は成り立つ。 -/
def NoCollision {α : Type} (hash : List UInt8 → α) (texts : List (List UInt8)) : Prop :=
  ∀ a ∈ texts, ∀ b ∈ texts, hash a = hash b → a = b

instance {α : Type} [DecidableEq α] {hash : List UInt8 → α} {texts : List (List UInt8)} : Decidable (NoCollision hash texts) :=
  inferInstanceAs (Decidable (∀ a ∈ texts, ∀ b ∈ texts, hash a = hash b → a = b))

/-- 意味: 行の、番号 `column`（先頭が 0）の列の値が、ハッシュ関数に渡すバイトの並び。STRING では UTF-8 で表したもの。NULL と、ほかの型の値では「なし」。 -/
def textAt (column : Nat) (row : Row) : Option (List UInt8) :=
  match row[column]? with
  | some (some (.str s)) => some (utf8 s.toList)
  | some (some (.bytes b)) => some b
  | _ => none

section
variable {α : Type} {hash : List UInt8 → α} {texts : List (List UInt8)}

/-- 題名: 衝突しない範囲では、ハッシュ値が同じことと、もとが同じことは、同じである -/
theorem NoCollision.eq_iff (h : NoCollision hash texts) {a b : List UInt8} (ha : a ∈ texts) (hb : b ∈ texts) : hash a = hash b ↔ a = b :=
  ⟨h a ha b hb, fun e => e ▸ rfl⟩

/-- The same for texts, as the SQL has them. -/
theorem NoCollision.str_iff (h : NoCollision hash texts) {s t : String} (hs : utf8 s.toList ∈ texts) (ht : utf8 t.toList ∈ texts) :
    hash (utf8 s.toList) = hash (utf8 t.toList) ↔ s = t := by
  rw [h.eq_iff hs ht, utf8_inj, String.toList_inj]

theorem NoCollision.subset (h : NoCollision hash texts) {l : List (List UInt8)} (hl : ∀ a ∈ l, a ∈ texts) : NoCollision hash l :=
  fun a ha b hb => h a (hl a ha) b (hl b hb)

/-- 題名: 異なるものだけの並びは、衝突しなければ、ハッシュ値も異なるものだけになる -/
theorem NoCollision.nodup (h : NoCollision hash texts) (hd : texts.Nodup) : (texts.map hash).Nodup :=
  List.pairwise_map.2 (hd.imp_of_mem fun ha hb hne e => hne (h _ ha _ hb e))

/-- Writing the hash in hexadecimal digits, as surrogate keys do, makes no new collision. -/
theorem NoCollision.toHex {hash : List UInt8 → List UInt8} (h : NoCollision hash texts) : NoCollision (fun s => String.ofList (toHex (hash s))) texts :=
  fun a ha b hb e => h a ha b hb (toHex_inj.1 (String.ofList_injective e))
end

end Hash

end Flowtract.GoogleSql.Core

import Flowtract.GoogleSql.Core.Builtin.CastLaws
import Flowtract.GoogleSql.Core.Agg.Pos

/-!
# Flowtract.Translate.BatchWindow — the time span of a batch of dbt can be any

`Flowtract.Adapter.windowDeclarations` draws the start of a batch from the first seven hexadecimal digits of a new UUID. The model lets
GENERATE_UUID return every text of the form of a UUID (`FreshFn.Allows`); here it is shown that the digits can be every number below 16 ^ 7. The hours
from 0001-01-01 to 9999-01-01 are 87640656, which is less.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Core

/-- 意味: 16 より小さい数を表す、小文字の 16 進の数字。 -/
def hexChar (k : Nat) : Char := if k < 10 then Char.ofNat (48 + k) else Char.ofNat (87 + k)

private theorem hexChar_ok : ∀ k < 16, hexDigit? (hexChar k) = some k ∧ isHexLower (hexChar k) = true := by decide +kernel

/-- 意味: 先頭の 7 桁が、16 進で数 `n` を表す UUID の文字の並び。

例: `n` が 255 なら `00000ff0-0000-4000-8000-000000000000`。 -/
def windowUuid (n : Nat) : List Char :=
  [hexChar (n / 16777216 % 16), hexChar (n / 1048576 % 16), hexChar (n / 65536 % 16), hexChar (n / 4096 % 16),
    hexChar (n / 256 % 16), hexChar (n / 16 % 16), hexChar (n % 16),
    '0', '-', '0', '0', '0', '0', '-', '4', '0', '0', '0', '-', '8', '0', '0', '0', '-',
    '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0']

private theorem uuid_of {a b c d e f g : Char} (ha : isHexLower a = true) (hb : isHexLower b = true) (hc : isHexLower c = true)
    (hd : isHexLower d = true) (he : isHexLower e = true) (hf : isHexLower f = true) (hg : isHexLower g = true) :
    isUuid (String.ofList [a, b, c, d, e, f, g,
      '0', '-', '0', '0', '0', '0', '-', '4', '0', '0', '0', '-', '8', '0', '0', '0', '-',
      '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0']) = true := by
  have h0 : isHexLower '0' = true := by decide
  simp [isUuid, List.zipIdx_cons, ha, hb, hc, hd, he, hf, hg, h0]

/-- 題名: バッチの始まりを決める 7 桁の 16 進の数は、16 の 7 乗より小さいどの数にもなりうる

**No start of a batch is left out.** For every such number there is a value GENERATE_UUID may return whose first seven digits are that number.
This speaks about the text of the UUID. That the declaration (`Adapter.windowDeclarations`) reads these digits as this number and makes the start from it is seen in its
text and is no theorem here.

変数:
* `n` — 0001-01-01 からの時間数。例: 17739864
* `s` — UUID の文字列。例: `10eb0580-0000-4000-8000-000000000000` -/
theorem every_hour_reached (n : Nat) (h : n < 16 ^ 7) :
    ∃ s : String, FreshFn.uuid.Allows (some (.str s)) = true ∧ hexOf? (s.toList.take 7) = some n := by
  have k (m : Nat) := hexChar_ok (m % 16) (Nat.mod_lt _ (by decide))
  have k1 (m : Nat) : hexDigit? (hexChar (m % 16)) = some (m % 16) := (k m).1
  refine ⟨String.ofList (windowUuid n), ?_, ?_⟩
  · exact uuid_of (k _).2 (k _).2 (k _).2 (k _).2 (k _).2 (k _).2 (k _).2
  · have h' : n < 268435456 := h
    simp only [String.toList_ofList, windowUuid, List.take_succ_cons, List.take_zero, hexOf?, reduceCtorEq, ↓reduceIte,
      List.foldl_cons, List.foldl_nil, k1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact congrArg some (by omega)

end Flowtract.Translate

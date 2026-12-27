/-!
# Flowtract.Adapter.Json — the JSON value the reading rules are written over

The compiled artifacts of Dataform and dbt are JSON documents. The reading rules
(`Flowtract.Adapter.Dataform`, `Flowtract.Adapter.Dbt`) are definitions over the value type
of this module, so that every decision about a field of an artifact is a definition of the
formal specification and is run as it is.

What is **not** here: turning the bytes of a file into such a value. The Rust shell parses
the file strictly and hands the value over; the executable `flowtract-read` converts that
hand-over into this type. Both steps are a trust boundary (`Flowtract.TrustBoundary`).

A number is kept as a text. It is the text the conversion hands over — the number as the
executable's JSON parser prints it again, not necessarily the characters of the file
(`1.0` and `1` of a file may arrive as the same text or not, as that parser decides). No
reading rule computes with a number of an artifact; the only use is the comparison of a
feature value with its default (for example `lookback` with `1`), and a number that
arrives in another spelling is then reported as a feature that is used: the failure is on
the rejecting side.

An object is a list of key/value pairs **in the order in which the file wrote them**: the
transport keeps that order (`Flowtract.TrustBoundary`). The order is information where an
artifact uses an object as a list — the declared columns of a dbt model are an object
keyed by the column name, in the order of the project's YAML — and the reading rules read
such lists in that order. For the comparison of two values the order of the members of an
object does not matter: `Json.same` compares objects as sets of members (the same number
of members, and every member of the first with the same value in the second), so a
default value of a key table can be written in any order. `get?` takes the first pair
with the key.

A repeated key in an object is **not** detected here. It is rejected twice before the
reading rules see a value: the shell's parser rejects a file with a repeated key (unusable
input), and the conversion of the reader, which receives every object as the list of its
members, rejects a list in which a key occurs twice (a failure of the hand-over). Both
rejections are outside the formal specification: a trust boundary
(`Flowtract.TrustBoundary`). If an object with a repeated key did arrive,
`get?` would read the first value, `classify` would classify every pair, and `same` — which
looks every key of its first argument up in the second — could call two objects the same
that are not.
-/

namespace Flowtract.Adapter

/-- 意味: 成果物（JSON 文書）の値。null、真偽値、数（渡された文字のまま）、文字列、配列、
オブジェクト（キーと値の組の並び）のいずれか。読み取りの規則は、この型の上の定義として書く。

例: `{"type": "table", "disabled": false}` は、キー `type` と `disabled` を持つオブジェクト。 -/
inductive Json where
  | null
  | bool (b : Bool)
  /-- A number, as its text. -/
  | num (text : String)
  | str (s : String)
  | arr (items : List Json)
  | obj (fields : List (String × Json))
  deriving Inhabited

namespace Json

/-- 意味: オブジェクトのキーと値の組の並び。オブジェクトでない値では空。 -/
def fields : Json → List (String × Json)
  | .obj fs => fs
  | _ => []

/-- 意味: オブジェクトのキーの並び（渡された順）。オブジェクトでない値では空。 -/
def keys (j : Json) : List String := j.fields.map (·.1)

/-- 意味: オブジェクトの、キー `k` の値。キーが無い、またはオブジェクトでないときは「なし」。

例: `{"type": "table"}` のキー `type` の値は文字列 `table`。 -/
def get? (j : Json) (k : String) : Option Json := j.fields.lookup k

/-- 意味: 値が文字列なら、その文字列。そうでなければ「なし」。 -/
def str? : Json → Option String
  | .str s => some s
  | _ => none

/-- 意味: 値が真偽値なら、その値。そうでなければ「なし」。 -/
def bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

/-- 意味: 値が配列なら、その要素の並び。そうでなければ「なし」。 -/
def items? : Json → Option (List Json)
  | .arr xs => some xs
  | _ => none

/-- 意味: 値が、文字列だけからなる配列なら、その文字列の並び。そうでなければ「なし」。

例: `["order_id", "day"]` は `order_id`、`day`。`["a", 1]` は「なし」。 -/
def strs? (j : Json) : Option (List String) := j.items?.bind fun xs => xs.mapM str?

/-- 意味: 値がオブジェクトであること。 -/
def isObj : Json → Bool
  | .obj _ => true
  | _ => false

/-- 意味: 値が `null` であること。 -/
def isNull : Json → Bool
  | .null => true
  | _ => false

/-- 意味: オブジェクトのキー `k` の値が文字列なら、その文字列。 -/
def getStr? (j : Json) (k : String) : Option String := (j.get? k).bind str?

/-- 意味: オブジェクトから、挙げたキーの組を取り除いたもの（いちばん外側だけ）。オブジェクトで
ない値はそのまま。

例: `{"a": 1, "created_at": 2}` から `created_at` を除くと `{"a": 1}`。 -/
def without (drop : List String) : Json → Json
  | .obj fs => .obj (fs.filter fun kv => !drop.contains kv.1)
  | j => j

/-- 意味: 0 から 15 までの数を表す、16 進数の 1 文字。 -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- 意味: JSON の文字列の中での、1 文字の書き方。引用符、逆斜線、制御文字（U+0000〜U+001F）は、エスケープして書く。 -/
def quoteChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"'] else if c = '\\' then ['\\', '\\'] else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r'] else if c = '\t' then ['\\', 't']
  else if c.toNat < 32 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

/-- 意味: 文字列を、JSON の文字列として書いたもの。Flowtract が JSON を書く所は、すべてこの書き方による。 -/
def quote (s : String) : String := "\"" ++ String.ofList (s.toList.flatMap quoteChar) ++ "\""

mutual
/-- 意味: 値を 1 行の JSON の文字として書いたもの。宣言された内容を「書かれたまま」報告するのに
使う。数は渡された文字のまま、オブジェクトのキーは渡された順。

例: 配列 `["a", true]` は `["a",true]`。 -/
def render : Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num t => t
  | .str s => quote s
  | .arr xs => "[" ++ renderItems xs ++ "]"
  | .obj fs => "{" ++ renderFields fs ++ "}"
/-- 意味: 配列の要素を、`,` で区切って書いたもの。 -/
def renderItems : List Json → String
  | [] => ""
  | [x] => x.render
  | x :: y :: xs => x.render ++ "," ++ renderItems (y :: xs)
/-- 意味: オブジェクトのキーと値の組を、`,` で区切って書いたもの。 -/
def renderFields : List (String × Json) → String
  | [] => ""
  | [(k, v)] => quote k ++ ":" ++ v.render
  | (k, v) :: y :: xs => quote k ++ ":" ++ v.render ++ "," ++ renderFields (y :: xs)
end

mutual
/-- 意味: 2 つの値が同じかどうか。構造を順にたどって比べる。数は文字として、配列は順序も含めて
比べる。オブジェクトは、キーと値の組の集まりとして比べ、組の順序は問わない（組の数が同じで、
1 つ目のどの組のキーも 2 つ目にあって値が同じ）。同じキーが 2 度現れるオブジェクトは渡されない
ことを前提にしている（信頼境界）。

例: `{"a": 1, "b": 2}` と `{"b": 2, "a": 1}` は同じ。`{"a": 1}` と `{"a": 2}` は違う。`[1, 2]` と
`[2, 1]` は違う。 -/
def same : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr a, .arr b => sameItems a b
  | .obj a, .obj b => a.length == b.length && sameFields a b
  | _, _ => false
/-- 意味: 2 つの配列の要素が、順に同じであること。 -/
def sameItems : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x y && sameItems xs ys
  | _, _ => false
/-- 意味: 1 つ目のオブジェクトのどの組についても、2 つ目のオブジェクトに同じキーがあり、その値が
同じであること。 -/
def sameFields : List (String × Json) → List (String × Json) → Bool
  | [], _ => true
  | (k, x) :: xs, b =>
    (match b.lookup k with
      | some y => same x y
      | none => false) && sameFields xs b
end

end Json

end Flowtract.Adapter

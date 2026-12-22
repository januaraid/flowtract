import Flowtract.GoogleSql.Resolved.Convert
import Flowtract.Proto.Decode
import Flowtract.GoogleSql.PlainWords

/-!
# Flowtract.GoogleSql.Resolved.Rule — reading rules that can be written back

The answer of the analyzer is read by **rules that go both ways**. A `Rule α β` has a
reader `parse : α → R β`, a writer `unparse : β → α` and the proof `sound`: whatever the
reader accepts is exactly what the writer writes from the result,

    parse a = .ok b → a = unparse b.

So the result of a rule holds **everything** that was in the accepted input: nothing can be
present in the input and absent from the result, because the input is recomputed from the
result. The combinators of this file build rules from rules and carry the proof along;
`Flowtract.GoogleSql.Resolved.Read` builds the rules of the analyzer's answer from them, and its
theorems about what `read` forgets rest on `sound` alone.

A message is read **field by field in the order of its descriptor** (`FRule`, `message`):
each rule looks at the first field that is left, and a message is accepted only if no field
is left at the end. `Flowtract.Proto.decode` lists the fields of a message in the order of
the descriptor and a field that is not repeated with exactly one value, so a decoded message
is never refused for its order; a `Msg` built by hand with another order, with a field
twice or with a field without a value is refused.

Only `sound` is proved. The other direction (`parse (unparse b) = .ok b`) does not hold in
general (a writer can write what a later check refuses) and is not needed.
-/

namespace Flowtract.GoogleSql.Resolved

open Flowtract.Proto (Msg Val)

/-- 意味: 解析器の答えを読めない理由。対応範囲の外（表に無い項目、期待と違う値、知らない種類の
ノード、値の意味論が扱わない型、レジストリに無い関数）か、木そのものの不整合。 -/
inductive ReadRefusal where
  /-- A field that is present and is not in the table of its message type. -/
  | field (message field : String)
  /-- An expected field with another value than the stated one. -/
  | value (message field found expected : String)
  /-- A statement, scan or expression kind without a rule. -/
  | node (message arm : String)
  /-- An expression of a type without value semantics. -/
  | exprType (kind : String)
  /-- A column of a type without value semantics is read. -/
  | noValueRead (table column kind : String)
  /-- A function, or a signature of it, without a usable registry entry. -/
  | function (name : String) (contextId : Int) (signature : String)
  /-- The tree contradicts itself or the descriptors. -/
  | inconsistent (message detail : String)
  deriving DecidableEq, Repr

/-- 意味: 理由の分類。対応範囲の外か、道具の側の失敗（木の不整合）か。 -/
def ReadRefusal.kind : ReadRefusal → RefusalKind
  | .inconsistent _ _ => .toolFailure
  | _ => .unsupported

/-- What to say beside a refused AND or OR: the reader has them with two operands.

意味: 断った関数が AND か OR のときに添える、2 つずつ書けば読めるという案内。ほかの関数では空。 -/
def twoOperands (name : String) : String :=
  if name == "GoogleSQL:$and" || name == "GoogleSQL:$or" then
    "; AND and OR are read with exactly two operands, so (a AND b) AND c and (a OR b) OR c are read. Whether to add the parentheses is decided by the people who own the pipeline; compile again afterwards"
  else ""

/-- 意味: 読めない理由を述べた文。メッセージの型と項目の名前を含む。 -/
def ReadRefusal.describe : ReadRefusal → String
  | .field m f =>
    "the analyzer's answer has the field " ++ f ++ " in " ++ m ++ ", for which no rule exists"
  | .value m f found expected =>
    "the analyzer's answer has " ++ f ++ " = " ++ found ++ " in " ++ m ++
      "; only " ++ expected ++ " has a rule"
  | .node m arm => "the analyzer's answer has a node of kind " ++ arm ++ inSql arm ++ ", in " ++ m ++
      ", for which no rule exists"
  | .exprType k => "an expression of type " ++ k ++ ", which has no value semantics"
  | .noValueRead t c k =>
    "column " ++ c ++ " of table " ++ t ++ " has type " ++ k ++
      ", which has no value semantics, and the statement reads it"
  | .function n id sig =>
    "function " ++ n ++ inSql n ++ " (signature number " ++ toString id ++ ") with signature " ++ sig ++
      " has no entry in the function registry" ++ twoOperands n
  | .inconsistent m d => "the analyzer's answer is inconsistent: " ++ m ++ ": " ++ d

abbrev R := Except ReadRefusal

/-- A sequence of two readings succeeds exactly when both do. -/
theorem bind_ok {α β : Type} {x : R α} {f : α → R β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- A short text for a value, for refusal messages. -/
def showVal : Val → String
  | .int i => toString i
  | .nat n => toString n
  | .bool b => if b then "true" else "false"
  | .enum e => e
  | .str s => "\"" ++ s ++ "\""
  | .bytes _ => "(bytes)"
  | .float _ => "(float)"
  | .double _ => "(double)"
  | .msg m => "(" ++ m.type ++ ")"

/-! ## Rules -/

/-- A reading rule that can be written back.

意味: 双方向の読み取り規則。読む関数 `parse`、書き戻す関数 `unparse`、そして「読めた入力は、
結果から書き戻したものと一致する」という証明 `sound` から成る。読めた入力にあった情報は、
すべて結果の中にある。

例: 「`.str s` の形の値から文字列 `s` を取り出す」規則は、`s` から `.str s` を書き戻す。 -/
structure Rule (α β : Type) where
  parse : α → R β
  unparse : β → α
  sound : ∀ a b, parse a = .ok b → a = unparse b

/-- 意味: 2 つの規則をつなぐ。`f` で読んだ結果を `g` で読む。 -/
def Rule.comp {α β γ : Type} (f : Rule α β) (g : Rule β γ) : Rule α γ where
  parse a := f.parse a >>= g.parse
  unparse c := f.unparse (g.unparse c)
  sound a c h := by
    obtain ⟨b, h1, h2⟩ := bind_ok.mp h
    exact (f.sound a b h1).trans (congrArg f.unparse (g.sound b c h2))

/-- 意味: 検査だけを足す規則。`p` が通った値をそのまま返す。値は変えない。 -/
def Rule.check {β : Type} (p : β → R Unit) : Rule β β where
  parse b := p b >>= fun _ => .ok b
  unparse b := b
  sound a b h := by
    obtain ⟨_, _, h2⟩ := bind_ok.mp h
    exact Except.ok.inj h2

/-- 意味: 値がちょうど `b` であることを求める規則。結果には何も残さない（書き戻すときは `b` を
書く）。別の値は `err` の理由で断る。 -/
def Rule.exact {β : Type} [DecidableEq β] (b : β) (err : β → ReadRefusal) : Rule β Unit where
  parse x := if x = b then .ok () else .error (err x)
  unparse _ := b
  sound x _ h := by
    by_cases hx : x = b
    · exact hx
    · simp [hx] at h

/-- 意味: 全域の変換による規則。`back (to a) = a` なので、変換の前の値は結果から戻せる。 -/
def Rule.iso {α β : Type} (to : α → β) (back : β → α) (h : ∀ a, back (to a) = a) :
    Rule α β where
  parse a := .ok (to a)
  unparse := back
  sound a b hp := by
    have : to a = b := Except.ok.inj hp
    rw [← this, h]

/-- The readings of a list, in order; the first refusal is the refusal of the list. -/
def mapR {α β : Type} (f : α → R β) : List α → R (List β)
  | [] => .ok []
  | a :: as => f a >>= fun b => mapR f as >>= fun bs => .ok (b :: bs)

/-- 意味: 並びの各要素に同じ規則を当てる規則。 -/
def Rule.list {α β : Type} (f : Rule α β) : Rule (List α) (List β) where
  parse := mapR f.parse
  unparse := List.map f.unparse
  sound := by
    intro as
    induction as with
    | nil => intro bs h; cases Except.ok.inj h; rfl
    | cons a as ih =>
      intro bs h
      obtain ⟨b, h1, h⟩ := bind_ok.mp h
      obtain ⟨bs', h2, h⟩ := bind_ok.mp h
      cases Except.ok.inj h
      simp [← f.sound a b h1, ← ih bs' h2]

/-- 意味: 組の規則。左を `f` で読み、その結果で決まる規則 `g` で右を読む。 -/
def Rule.dep {α β α' β' : Type} (f : Rule α β) (g : β → Rule α' β') :
    Rule (α × α') (β × β') where
  parse x := f.parse x.1 >>= fun b => (g b).parse x.2 >>= fun b' => .ok (b, b')
  unparse y := (f.unparse y.1, (g y.1).unparse y.2)
  sound x y h := by
    obtain ⟨b, h1, h⟩ := bind_ok.mp h
    obtain ⟨b', h2, h⟩ := bind_ok.mp h
    cases Except.ok.inj h
    obtain ⟨x1, x2⟩ := x
    simp only at h1 h2 ⊢
    rw [← f.sound x1 b h1, ← (g b).sound x2 b' h2]

/-- 意味: 何もしない規則。値をそのまま返す。 -/
def Rule.same {α : Type} : Rule α α where
  parse a := .ok a
  unparse a := a
  sound _ _ h := Except.ok.inj h

/-- 意味: 「なし」かもしれない値に規則を当てる規則。 -/
def Rule.opt {α β : Type} (f : Rule α β) : Rule (Option α) (Option β) where
  parse o :=
    match o with
    | none => .ok none
    | some a => f.parse a >>= fun b => .ok (some b)
  unparse := Option.map f.unparse
  sound o p h := by
    cases o with
    | none => cases Except.ok.inj h; rfl
    | some a =>
      obtain ⟨b, h1, h⟩ := bind_ok.mp h
      cases Except.ok.inj h
      simp [← f.sound a b h1]

/-- 意味: 組の左がちょうど `a` であることを求め、右だけを結果に残す規則。左は、すでに分かって
いる値 `a` の写しなので、結果に残さなくても書き戻せる。 -/
def Rule.fstIs {α β : Type} [DecidableEq α] (a : α) (err : α → ReadRefusal) :
    Rule (α × β) β where
  parse x := if x.1 = a then .ok x.2 else .error (err x.1)
  unparse b := (a, b)
  sound x b h := by
    obtain ⟨x1, x2⟩ := x
    simp only at h
    split at h
    · rename_i hx
      cases Except.ok.inj h
      rw [hx]
    · cases h

/-! ## Rules on the fields of a message -/

/-- The fields of a message that are still to be read, in order. -/
abbrev Fields := List (String × List Val)

/-- A rule on the front of the fields of a message.

意味: メッセージの項目の並びの先頭を読む規則。読んだ結果と、残りの項目を返す。`sound` は、
「読む前の並びは、結果から書き戻した項目を残りの前に置いたものと一致する」こと。

例: 項目 `name` を読む規則は、先頭が `name` ならその値を取り、残りを返す。 -/
structure FRule (β : Type) where
  parse : Fields → R (β × Fields)
  unparse : β → Fields → Fields
  sound : ∀ fs b rest, parse fs = .ok (b, rest) → fs = unparse b rest

/-- 意味: 項目の規則を続けて当てる。後の規則は前の結果で決めてよい。 -/
def FRule.seq {β γ : Type} (f : FRule β) (g : β → FRule γ) : FRule (β × γ) where
  parse fs := f.parse fs >>= fun x => (g x.1).parse x.2 >>= fun y => .ok ((x.1, y.1), y.2)
  unparse p rest := f.unparse p.1 ((g p.1).unparse p.2 rest)
  sound fs p rest h := by
    obtain ⟨⟨b, r1⟩, h1, h⟩ := bind_ok.mp h
    obtain ⟨⟨c, r2⟩, h2, h⟩ := bind_ok.mp h
    cases Except.ok.inj h
    simp only at h2 ⊢
    rw [← (g b).sound _ _ _ h2]
    exact f.sound _ _ _ h1

/-- Two independent rules, one after the other. -/
def FRule.and {β γ : Type} (f : FRule β) (g : FRule γ) : FRule (β × γ) := f.seq fun _ => g

@[inherit_doc] infixr:35 " ** " => FRule.and

/-- 意味: 項目の規則で読んだ結果を、さらに規則 `g` で読む。 -/
def FRule.andThen {β γ : Type} (f : FRule β) (g : Rule β γ) : FRule γ where
  parse fs := f.parse fs >>= fun x => g.parse x.1 >>= fun c => .ok (c, x.2)
  unparse c rest := f.unparse (g.unparse c) rest
  sound fs c rest h := by
    obtain ⟨⟨b, r1⟩, h1, h⟩ := bind_ok.mp h
    obtain ⟨c', h2, h⟩ := bind_ok.mp h
    cases Except.ok.inj h
    simp only at h2
    rw [← g.sound _ _ h2]
    exact f.sound _ _ _ h1

/-- 意味: 繰り返しでない項目 `f`。先頭が `f` ならその 1 つの値、そうでなければ「なし」（項目は
現れていない）。値がちょうど 1 つでない項目は不整合として断る。 -/
def fOpt (t f : String) : FRule (Option Val) where
  parse fs :=
    match fs with
    | (n, vs) :: rest =>
      if n = f then
        match vs with
        | [v] => .ok (some v, rest)
        | _ => .error (.inconsistent t (f ++ " does not have exactly one value"))
      else .ok (none, fs)
    | [] => .ok (none, [])
  unparse o rest :=
    match o with
    | some v => (f, [v]) :: rest
    | none => rest
  sound fs b rest h := by
    split at h
    · split at h
      · split at h
        · cases Except.ok.inj h; simp_all
        · cases h
      · cases Except.ok.inj h; rfl
    · cases Except.ok.inj h; rfl

/-- 意味: 繰り返しの項目 `f`。先頭が `f` ならその値の並び（1 つ以上）、そうでなければ空の並び。
値を持たない項目は不整合として断る。 -/
def fMany (t f : String) : FRule (List Val) where
  parse fs :=
    match fs with
    | (n, vs) :: rest =>
      if n = f then
        match vs with
        | [] => .error (.inconsistent t (f ++ " is listed without a value"))
        | _ :: _ => .ok (vs, rest)
      else .ok ([], fs)
    | [] => .ok ([], [])
  unparse vs rest :=
    match vs with
    | [] => rest
    | _ :: _ => (f, vs) :: rest
  sound fs b rest h := by
    split at h
    · split at h
      · split at h
        · cases h
        · cases Except.ok.inj h; simp_all
      · cases Except.ok.inj h; rfl
    · cases Except.ok.inj h; rfl

/-! ### Rules on one value -/

/-- A value that must be present. -/
def oReq (t f : String) : Rule (Option Val) Val where
  parse o :=
    match o with
    | some v => .ok v
    | none => .error (.inconsistent t (f ++ " is missing"))
  unparse := some
  sound o v h := by
    cases o with
    | none => cases h
    | some x => cases Except.ok.inj h; rfl

/-- A value that must be a message. -/
def vMsg (t f : String) : Rule Val Msg where
  parse v :=
    match v with
    | .msg x => .ok x
    | _ => .error (.inconsistent t (f ++ " is not a message"))
  unparse := .msg
  sound v x h := by
    cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A value that must be a text. -/
def vStr (t f : String) : Rule Val String where
  parse v :=
    match v with
    | .str x => .ok x
    | _ => .error (.inconsistent t (f ++ " is not a text"))
  unparse := .str
  sound v x h := by
    cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A value that must be a signed integer. -/
def vInt (t f : String) : Rule Val Int where
  parse v :=
    match v with
    | .int x => .ok x
    | _ => .error (.inconsistent t (f ++ " is not a signed integer"))
  unparse := .int
  sound v x h := by
    cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A value that must be an enum value. -/
def vEnum (t f : String) : Rule Val String where
  parse v :=
    match v with
    | .enum x => .ok x
    | _ => .error (.inconsistent t (f ++ " is not an enum value"))
  unparse := .enum
  sound v x h := by
    cases v <;> first | (cases Except.ok.inj h; rfl) | cases h

/-- A signed integer that is not negative, as a natural number. -/
def iNat (t what : String) : Rule Int Nat where
  parse i := if i < 0 then .error (.inconsistent t (what ++ " is negative")) else .ok i.toNat
  unparse n := (n : Int)
  sound i n h := by
    split at h
    · cases h
    · cases Except.ok.inj h; omega

/-- An expected value: absent, or exactly `v` (the default of the field). The result says
whether the field was written. -/
def oDefault (t f : String) (v : Val) : Rule (Option Val) Bool where
  parse o :=
    match o with
    | none => .ok false
    | some x => if x = v then .ok true else .error (.value t f (showVal x) (showVal v))
  unparse b := if b then some v else none
  sound o b h := by
    cases o with
    | none => cases Except.ok.inj h; rfl
    | some x =>
      simp only at h
      split at h
      · cases Except.ok.inj h; simp_all
      · cases h

/-- An expected value: absent, or a message of type `ty` without any field. The result
says whether the field was written. -/
def oEmptyMsg (t f ty : String) : Rule (Option Val) Bool where
  parse o :=
    match o with
    | none => .ok false
    | some (.msg (.mk ty' [])) =>
      if ty' = ty then .ok true else .error (.inconsistent t (f ++ " is not a " ++ ty))
    | some (.msg (.mk ty' ((g, _) :: _))) => .error (.field ty' g)
    | some _ => .error (.inconsistent t (f ++ " is not a message"))
  unparse b := if b then some (.msg (.mk ty [])) else none
  sound o b h := by
    split at h
    · cases Except.ok.inj h; rfl
    · split at h
      · cases Except.ok.inj h; simp_all
      · cases h
    · cases h
    · cases h

/-! ### The fields of the tables -/

/-- A field that must be present. -/
def fReq (t f : String) : FRule Val := (fOpt t f).andThen (oReq t f)

/-- 意味: 必ず現れるメッセージの項目を、規則 `r` で読む。 -/
def fMsg {β : Type} (t f : String) (r : Rule Msg β) : FRule β :=
  (fReq t f).andThen ((vMsg t f).comp r)

/-- A text field that must be present. -/
def fStr (t f : String) : FRule String := (fReq t f).andThen (vStr t f)

/-- An integer field that must be present. -/
def fInt (t f : String) : FRule Int := (fReq t f).andThen (vInt t f)

/-- An enum field that must be present. -/
def fEnum (t f : String) : FRule String := (fReq t f).andThen (vEnum t f)

/-- 意味: メッセージの繰り返しの項目を、要素ごとに規則 `r` で読む。 -/
def fMsgs {β : Type} (t f : String) (r : Rule Msg β) : FRule (List β) :=
  (fMany t f).andThen (Rule.list ((vMsg t f).comp r))

/-- 意味: 期待する値を持つ項目。現れないか、ちょうど既定値 `v` を持つかのどちらか。結果は、項目が
書かれていたかどうかだけ。 -/
def fDefault (t f : String) (v : Val) : FRule Bool := (fOpt t f).andThen (oDefault t f v)

/-- 意味: 必ず現れ、ちょうど値 `v` を持つ項目。結果には何も残さない。 -/
def fIs (t f : String) (v : Val) : FRule Unit :=
  (fReq t f).andThen (Rule.exact v fun x => .value t f (showVal x) (showVal v))

/-- 意味: 現れないか、項目を 1 つも持たないメッセージであるかのどちらかである項目。 -/
def fEmptyMsg (t f ty : String) : FRule Bool := (fOpt t f).andThen (oEmptyMsg t f ty)

/-! ## Messages -/

/-- Every field of the message is one of `allowed`. -/
def only (m : Msg) (allowed : List String) : R Unit :=
  match m.fields.find? fun f => !allowed.contains f.1 with
  | some f => .error (.field m.type f.1)
  | none => .ok ()

/-- 意味: メッセージ 1 つの規則。型の名前が `t` であること、どの項目も `allowed` にあること
（無ければ「規則の無い項目」として断る）を確かめ、項目を記述の順に `f` で読み、読み残しが
あれば断る。書き戻すときは、`f` が書く項目だけを持つメッセージを書く。

`allowed` は断る理由の分類のためだけにある: 項目が読まれることは、読み残しの検査が保証する。 -/
def message {β : Type} (t : String) (allowed : List String) (f : FRule β) : Rule Msg β where
  parse m :=
    if m.type ≠ t then .error (.inconsistent m.type ("not a " ++ t))
    else
      only m allowed >>= fun _ =>
      f.parse m.fields >>= fun x =>
      match x.2 with
      | [] => .ok x.1
      | (g, _) :: _ =>
        .error (.inconsistent t
          ("the field " ++ g ++ " is not at its place in the order of the descriptor, or occurs twice"))
  unparse b := .mk t (f.unparse b [])
  sound m b h := by
    obtain ⟨t', fs⟩ := m
    split at h
    · cases h
    · rename_i ht
      obtain ⟨_, _, h⟩ := bind_ok.mp h
      obtain ⟨⟨b', rest⟩, h1, h⟩ := bind_ok.mp h
      simp only at h
      split at h
      · cases Except.ok.inj h
        have := f.sound _ _ _ h1
        simp only [Msg.type, ne_eq, Decidable.not_not] at ht
        simp only [Msg.fields] at this
        rw [ht, this]
      · cases h

/-- 題名: メッセージの規則が受け入れたメッセージのどの項目も、許可リストにある名前を持つ

**規則 `message` が受け入れたメッセージの項目は、どれも許可リスト `allowed` にある。**
許可リストに無い名前の項目を持つメッセージは、必ず断られる。

変数:
* `t` — メッセージの型
* `allowed` — 許可リスト
* `f` — 項目の規則
* `m` — メッセージ
* `b` — 読んだ結果 -/
theorem message_fields_allowed {β : Type} {t : String} {allowed : List String} {f : FRule β}
    {m : Msg} {b : β} (h : (message t allowed f).parse m = .ok b) :
    ∀ x ∈ m.fields, x.1 ∈ allowed := by
  simp only [message] at h
  split at h
  · cases h
  · obtain ⟨_, ho, _⟩ := bind_ok.mp h
    intro x hx
    simp only [only] at ho
    split at ho
    · cases ho
    · rename_i hnone
      have := List.find?_eq_none.mp hnone x hx
      simpa using this

/-- The one member of a message of type `t` that is a choice of node kinds. -/
def armOf (t : String) (m : Msg) : R (String × Msg) :=
  match m with
  | .mk t' [(name, [.msg x])] =>
    if t' = t then .ok (name, x) else .error (.inconsistent t' ("not a " ++ t))
  | .mk t' _ => .error (.inconsistent t' "not exactly one node")

/-- The message of type `t` whose one member `name` is `x`. -/
def wrap (t name : String) (x : Msg) : Msg := .mk t [(name, [.msg x])]

/-- A message that `armOf` accepts is the wrapped member. -/
theorem armOf_ok {t : String} {m : Msg} {name : String} {x : Msg}
    (h : armOf t m = .ok (name, x)) : m = wrap t name x := by
  unfold armOf at h
  split at h
  · split at h
    · cases Except.ok.inj h; simp_all [wrap]
    · cases h
  · cases h

/-- 意味: 選択のメッセージ（型 `t`）で、種類 `name` だけに規則がある場合の規則。ほかの種類は
「規則の無い種類」として断る。 -/
def oneArm {β : Type} (t name : String) (r : Rule Msg β) : Rule Msg β where
  parse m :=
    armOf t m >>= fun a =>
      if a.1 = name then r.parse a.2 else .error (.node t a.1)
  unparse b := wrap t name (r.unparse b)
  sound m b h := by
    obtain ⟨⟨n, x⟩, h1, h⟩ := bind_ok.mp h
    simp only at h
    split at h
    · rename_i hn
      rw [armOf_ok h1, hn, r.sound x b h]
    · cases h

end Flowtract.GoogleSql.Resolved

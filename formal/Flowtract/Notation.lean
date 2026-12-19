import Flowtract.Reading.Ja

/-!
# Flowtract.Notation — the symbols of the formulas and their explanations

The catalog shows a proposition also as a formula in mathematical notation. The generator
turns a Lean term into a display model by a fixed list of rules; every rule has one fixed
entry here: how it is drawn, its symbol, how it is read and what it means. The same symbol on
different types is a different rule (`+` on natural numbers, on integers, on another type).

* Every rule has exactly one entry (`rules_unique`), with a reading and a meaning that are not
  empty, and the entries of one symbol name different kinds of values (`rules_told_apart`).
* A formula comes with the entries of the rules it uses, or it is not shown (`entries?`,
  `entries_sound`).

Outside this module: the choice of the rule for a term and the comparison of the model with
the term (`Generator.Math`, run at every generation), and whether the words are right, which
people judge.
-/

namespace Flowtract.Notation

open Flowtract.Reading.Ja (explain)

/-- 意味: 数学記法の規則 1 つと、その説明。描き方、記号、優先順位、値の種類、読み方、意味を持つ。

例: 自然数の `+`（読み方「加算」）。 -/
structure Rule where
  id : String
  /-- How it is drawn: infix, infixrev (second argument first), prefix, bind, call, dot,
  abs, big, tuple, list, ite, word, lean. -/
  form : String
  sym : String
  /-- 1 implication, 2 and/or, 3 relation, 4 sum, 5 product, 6 prefix, 9 closed, 0 binder.
  An argument is put in parentheses unless its number is higher than the operator's. -/
  prec : Nat
  group : String
  read : String
  mean : String
  /-- Lean's notation, where it differs from the symbol. -/
  lean : String := ""

def arith (op sym : String) (prec : Nat) (name natMean intMean : String) : List Rule := [
  { id := op ++ "-nat", form := "infix", sym, prec, group := "自然数", read := name, mean := natMean },
  { id := op ++ "-int", form := "infix", sym, prec, group := "整数", read := name, mean := intMean },
  { id := op ++ "-inst", form := "infix", sym, prec, group := "型ごとに定義された演算", read := name,
    mean := s!"自然数と整数の標準の演算ではない「{name}」。意味は、使われているインスタンスの定義で決まる（下の「参照している定義」にある）。" }]

def order (op sym name : String) : List Rule := [
  { id := op ++ "-nat", form := "infix", sym, prec := 3, group := "自然数", read := name,
    mean := s!"自然数の大小比較（{name}）。命題である。" },
  { id := op ++ "-int", form := "infix", sym, prec := 3, group := "整数", read := name,
    mean := s!"整数の大小比較（{name}）。命題である。" },
  { id := op ++ "-inst", form := "infix", sym, prec := 3, group := "型ごとに定義された演算", read := name,
    mean := s!"自然数と整数の標準の順序ではない順序（{name}）。意味は、使われているインスタンスの定義で決まる。" }]

def rules : List Rule := [
  { id := "all", form := "bind", sym := "∀", prec := 0, group := "論理", read := "すべての",
    mean := "∀ x : T, P は、型 T のどの x についても P が成り立つことを表す。x が使えるのは、その後ろ（式の終わり、または閉じ括弧まで）である。" },
  { id := "ex", form := "bind", sym := "∃", prec := 0, group := "論理", read := "ある…が存在する",
    mean := "∃ x : T, P は、P が成り立つような型 T の x が少なくとも 1 つあることを表す。" },
  { id := "imp", form := "infix", sym := "⇒", prec := 1, group := "論理", read := "ならば",
    mean := "A ⇒ B は、A が成り立つときには B も成り立つことを表す。A が成り立たないときについては何も求めない。行に分けて「A」「⇒ B」「⇒ C」と並ぶときは、上の行すべてが成り立つならば最後の行が成り立つ、と読む（A ⇒ (B ⇒ C)。左に線のある行は、括弧でくくった 1 つのまとまり）。", lean := "→" },
  { id := "and", form := "infix", sym := "∧", prec := 2, group := "論理", read := "かつ",
    mean := "両方が成り立つ。並べた順序に意味は無く、手順でもない。" },
  { id := "or", form := "infix", sym := "∨", prec := 2, group := "論理", read := "または",
    mean := "少なくとも一方が成り立つ。両方成り立ってもよい。" },
  { id := "not", form := "prefix", sym := "¬", prec := 6, group := "論理", read := "でない",
    mean := "その命題が成り立たない。" },
  { id := "iff", form := "infix", sym := "⇔", prec := 1, group := "論理", read := "同値",
    mean := "一方が成り立つのは、他方が成り立つとき、そのときに限る。", lean := "↔" },
  { id := "eq", form := "infix", sym := "=", prec := 3, group := "論理", read := "等しい",
    mean := "両辺が同じ値である、という命題。真偽値を計算する == とは別のものである。" },
  { id := "ne", form := "infix", sym := "≠", prec := 3, group := "論理", read := "等しくない",
    mean := "両辺が同じ値ではない、という命題（= の否定）。" },
  { id := "true", form := "word", sym := "True", prec := 9, group := "論理", read := "真",
    mean := "常に成り立つ命題。真偽値の true とは別のものである。" },
  { id := "false", form := "word", sym := "False", prec := 9, group := "論理", read := "偽",
    mean := "決して成り立たない命題。真偽値の false とは別のものである。" },
  { id := "app", form := "call", sym := "f(x)", prec := 9, group := "関数と値", read := "f の x での値",
    mean := "関数または述語 f に引数を与えた結果。Lean が自動で補う引数（暗黙の引数、インスタンス）は表示していない。省略のない形は「Lean の形式命題」と宣言のページにある。", lean := "f x" },
  { id := "lam", form := "bind", sym := "↦", prec := 0, group := "関数と値", read := "…を…に対応させる関数",
    mean := "x ↦ e は、x を受け取って e を返す関数。", lean := "fun x => e" },
  { id := "proj", form := "dot", sym := "x.f", prec := 9, group := "関数と値", read := "x の f",
    mean := "構造を持つ値 x の、f という名前の項目。" },
  { id := "pair", form := "tuple", sym := "(a, b)", prec := 9, group := "関数と値", read := "組",
    mean := "a と b の組。順序に意味がある。" },
  { id := "ite", form := "ite", sym := "if … then … else …", prec := 0, group := "関数と値", read := "もし…ならば…、そうでなければ…",
    mean := "条件が成り立つときは then の値、成り立たないときは else の値。" },
  { id := "mem-list", form := "infixrev", sym := "∈", prec := 3, group := "リスト", read := "に現れる",
    mean := explain "mem-list" },
  { id := "mem-inst", form := "infixrev", sym := "∈", prec := 3, group := "型ごとに定義された演算", read := "に属する",
    mean := "リストの標準の定義ではない「属する」。意味は、使われているインスタンスの定義で決まる。" },
  { id := "subset-list", form := "infix", sym := "⊆", prec := 3, group := "リスト", read := "の要素はすべて…に現れる",
    mean := explain "subset-list" },
  { id := "subset-inst", form := "infix", sym := "⊆", prec := 3, group := "型ごとに定義された演算", read := "に含まれる",
    mean := "リストの標準の定義ではない「含まれる」。意味は、使われているインスタンスの定義で決まる。" },
  { id := "append-list", form := "infix", sym := "++", prec := 4, group := "リスト", read := "連結",
    mean := explain "append-list" },
  { id := "append-inst", form := "infix", sym := "++", prec := 4, group := "型ごとに定義された演算", read := "連結",
    mean := explain "append-inst" },
  { id := "cons", form := "infix", sym := "::", prec := 4, group := "リスト", read := "先頭に付ける",
    mean := "a :: l は、リスト l の先頭に a を付けたリスト。" },
  { id := "list", form := "list", sym := "[a, b]", prec := 9, group := "リスト", read := "リスト",
    mean := "書かれた順に要素を並べたリスト。[] は要素の無いリスト。順序と重複に意味がある。" },
  { id := "length", form := "abs", sym := "|l|", prec := 9, group := "リスト", read := "長さ",
    mean := "リストの要素の個数。同じ値が複数回現れていれば、その回数だけ数える。", lean := "l.length" },
  { id := "band", form := "infix", sym := "&&", prec := 2, group := "真偽値（Bool）", read := "かつ（計算）",
    mean := "2 つの真偽値がどちらも true のとき true、それ以外は false。計算で決まる値であり、命題の ∧ とは別のものである。" },
  { id := "bor", form := "infix", sym := "||", prec := 2, group := "真偽値（Bool）", read := "または（計算）",
    mean := "2 つの真偽値の少なくとも一方が true のとき true。計算で決まる値であり、命題の ∨ とは別のものである。" },
  { id := "bnot", form := "prefix", sym := "!", prec := 6, group := "真偽値（Bool）", read := "否定（計算）",
    mean := "true を false に、false を true にする。計算で決まる値であり、命題の ¬ とは別のものである。" },
  { id := "beq", form := "infix", sym := "==", prec := 3, group := "真偽値（Bool）", read := "等しいかの判定",
    mean := "両辺が等しいかを計算した真偽値。判定の方法はその型のインスタンスの定義で決まる。命題の = とは別のものである。" },
  { id := "bne", form := "infix", sym := "!=", prec := 3, group := "真偽値（Bool）", read := "等しくないかの判定",
    mean := "== の結果の否定（真偽値）。" },
  { id := "lean", form := "lean", sym := "（Lean の表記）", prec := 9, group := "変換していない部分", read := "Lean の表記のまま",
    mean := "数学記法に変換していない部分。意味を変えずに表せる規則が無いので、Lean の標準の表記のまま示している。等幅の文字で表示される。" }
  ] ++ arith "add" "+" 4 "加算" (explain "add-nat") (explain "add-int")
    ++ arith "sub" "−" 4 "減算" (explain "sub-nat") (explain "sub-int")
    ++ arith "mul" "×" 5 "乗算" (explain "mul-nat") (explain "mul-int")
    ++ arith "div" "/" 5 "除算" (explain "div-nat") (explain "div-int")
    ++ arith "mod" "mod" 4 "余り" (explain "mod-nat") (explain "mod-int")
    ++ order "le" "≤" "以下" ++ order "lt" "<" "より小さい" ++ order "ge" "≥" "以上" ++ order "gt" ">" "より大きい"

/-- The symbol reference has the same entry for a rule wherever it is used: the first with
this identifier, which is the only one (`rules_unique`). -/
def entry? (id : String) : Option Rule := rules.find? (·.id == id)

/-- 意味: 式が使う規則 `used` の、説明の項目。項目の無い規則が 1 つでもあれば「無し」で、その式は示さない。 -/
def entries? (used : List String) : Option (List Rule) := used.mapM entry?

set_option maxRecDepth 10000 in
/-- No identifier of a rule occurs twice. -/
theorem ids_nodup : (rules.map (·.id)).Nodup := by decide

/-- 題名: 数学記法のどの規則にも、説明の項目がちょうど 1 つある

変数:
* `r` — 規則。例: 自然数の `+` -/
theorem rules_unique (r : Rule) (hr : r ∈ rules) : rules.filter (·.id == r.id) = [r] := by
  have gen : ∀ l : List Rule, (l.map (·.id)).Nodup → r ∈ l → l.filter (·.id == r.id) = [r] := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons a l ih =>
      intro hnd h
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 h with rfl | h
      · have : l.filter (·.id == r.id) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb he
          exact hnd.1 (List.mem_map.2 ⟨b, hb, by simpa using he⟩)
        simp [this]
      · have hne : a.id ≠ r.id := fun he => hnd.1 (he ▸ List.mem_map.2 ⟨r, h, rfl⟩)
        simp [hne, ih hnd.2 h]
  exact gen rules ids_nodup hr

set_option maxRecDepth 100000 in
/-- 題名: どの規則の説明にも読み方と意味があり、同じ記号の 2 つの規則は、値の種類で見分けられる

変数:
* `r` — 規則。例: 自然数の `+`
* `q` — 同じ記号の、別の規則。例: 整数の `+` -/
theorem rules_told_apart : ∀ r ∈ rules, r.read ≠ "" ∧ r.mean ≠ "" ∧
    ∀ q ∈ rules, q.sym = r.sym → q.group = r.group → q.id = r.id := by
  decide

/-- 題名: 式に添える説明は、その式が使う規則の項目だけであり、使う規則のそれぞれに、その規則の項目がある

変数:
* `used` — 式が使う規則の識別子。例: 「すべての」と、自然数の「以下」
* `l` — 式に添える説明の項目。例: その 2 つの項目 -/
theorem entries_sound (used : List String) (l : List Rule) (h : entries? used = some l) :
    l.map (·.id) = used ∧ ∀ r ∈ l, r ∈ rules := by
  induction used generalizing l with
  | nil => simp [entries?] at h; subst h; simp
  | cons id used ih =>
    simp only [entries?, List.mapM_cons] at h
    cases he : entry? id with
    | none => simp [he] at h
    | some r =>
      cases hm : entries? used with
      | none => unfold entries? at hm; simp [he, hm] at h
      | some rs =>
        have hm' := hm
        unfold entries? at hm'
        simp [he, hm'] at h
        subst h
        obtain ⟨h1, h2⟩ := ih rs hm
        refine ⟨by simpa [h1] using List.find?_some he, ?_⟩
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact List.mem_of_find?_eq_some he
        · exact h2 q hq

end Flowtract.Notation

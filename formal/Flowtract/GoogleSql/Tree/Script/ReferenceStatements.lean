import Flowtract.GoogleSql.Tree.Script.ReferenceOnward

/-!
# Flowtract.GoogleSql.Tree.Script.ReferenceStatements — every statement the reader accepts is put together from its written parts

`listFlow_gathers` and `ladder_gathers` speak of lists of statements and suppose it of each statement. Here that is proved of `statementFlow`, for every statement of a syntax tree: `codeOf` is the script a tree writes, by the parts the
language has (blocks, handlers, IF, CASE, RAISE, RETURN), and what the reader makes of the tree is gathered from it. With `gathers_trail`, everything the reader accepts has the shape of the written script without RETURN.

**What it does not say.** What a single statement, a loop, a CALL, a condition or a message writes is left open (`Syntax`): `Syntax.reads` pairs them with what was read from **the same node of the tree**, and says nothing of what they mean. That is
`Said.Told`. A loop and a CALL are one part each, so nothing is said of the statements inside them. What the parser says of a text is trusted.
-/

namespace Flowtract.GoogleSql.Tree.Reference

open Control (Prog)
open Proto (Msg Val)

/-- 意味: 構文木の節の、書かれたもの。中身は問わない。
* `single` — ほかの文から組み立てたのでない文 1 つか、繰り返しか、CALL
* `test` — IF か WHEN の条件。`CASE x` の中では、`x` の節も渡す
* `value`、`held` — `CASE x` の `x` と、その値の名前
* `message` — RAISE のメッセージ -/
structure Syntax where
  single : Msg → Code
  test : Option Msg → Msg → Expr
  value : Msg → Expr
  held : Msg → String
  message : Msg → Option Expr

/-- 意味: 手続きの言語の文の、構文木での種類と中身。ほかの文なら「なし」。 -/
def controlOf (m : Msg) : Option (String × Msg) := match armOf "AnyASTStatementProto" m with
  | .ok (a, x) => if a = "ast_script_statement_node" then (armOf "AnyASTScriptStatementProto" x).toOption else none
  | .error _ => none

/-- 意味: 節 `m` の項目 `list` にある文。 -/
def heldIn (m : Msg) (list : String) : List Val := (bodyOf m list).toOption.getD []

/-- **The script that a statement of the syntax tree writes.**

意味: 構文木の文 1 つの、書かれたスクリプト。ブロック、ハンドラー、IF、CASE、RAISE、RETURN を、書かれたとおりに組み立てる。ほかは `s.single` のとおり。最初の引数は、追う入れ子の深さ。 -/
def codeOf (s : Syntax) : Nat → Msg → Code
  | 0, m => s.single m
  | n + 1, m => match controlOf m with
    | none => s.single m
    | some (b, y) =>
      if b = "ast_begin_end_block_node" then
        let body : Code := .block (seqOf (codeOf s n) (heldIn y "statement_list_node"))
        match (oneMsg y "handler_list").bind (·.get? "exception_handler_list") with
        | some [.msg h] => .guarded body (seqOf (codeOf s n) (heldIn h "statement_list"))
        | _ => body
      else if b = "ast_if_statement_node" then
        match clauseOf "then_list" (.msg y), mapV (clauseOf "body") (clausesIn y "elseif_clauses" "elseif_clauses") with
        | .ok first, .ok more => ladderOf (codeOf s n) (s.test none) (clausesIn y "else_list" "statement_list") (first :: more)
        | _, _ => s.single m
      else if b = "ast_case_statement_node" then
        match mapV (clauseOf "body") (clausesIn y "when_then_clauses" "when_then_clauses"), oneMsg y "expression" with
        | .ok cs, none => ladderOf (codeOf s n) (s.test none) (clausesIn y "else_list" "statement_list") cs
        | .ok cs, some e => .hold (s.held y) (s.value e) (ladderOf (codeOf s n) (s.test (some e)) (clausesIn y "else_list" "statement_list") cs)
        | _, _ => s.single m
      else if b = "ast_raise_statement_node" then .raise (s.message y)
      else if b = "ast_return_statement_node" then .return
      else s.single m

/-- 意味: 書かれたものと、同じ節から読んだ部分の対応。手続きの本体の外で、知っている手続きが `w` のときに読んだもの。条件の部分の始まりは、その条件を持つ節（IF の枝か WHEN）の始まりである。 -/
def Syntax.reads (s : Syntax) (w : Around) : Pairing where
  whole c f := ∃ m n last, c = s.single m ∧ statementFlow n w last m = .ok f
  test e a := ∃ x c place start value, e = s.test x c ∧ oneMsg place "condition" = some c ∧ spanOf 16 place = .ok start ∧ spanIn 8 c = .ok value ∧
    ∃ subject : Option Nat, (match x with | none => subject = none | some x => ∃ v, spanIn 8 x = .ok v ∧ subject = some v.1) ∧ a = ⟨.test subject value, (start.1, value.2), false⟩
  subject e a := ∃ x y v p, e = s.value x ∧ spanIn 8 x = .ok v ∧ spanOf 16 y = .ok p ∧ a = ⟨.subject v, (p.1, v.2), false⟩
  raised e a := ∃ y p, e = s.message y ∧ spanOf 16 y = .ok p ∧ a = ⟨.region, p, false⟩

theorem ite_ok {β : Type} {c : Prop} [Decidable c] {p q : V β} {b : β} (h : (if c then p else q) = .ok b) : (c ∧ p = .ok b) ∨ (¬ c ∧ q = .ok b) := by
  split at h
  · next hc => exact .inl ⟨hc, h⟩
  · next hc => exact .inr ⟨hc, h⟩

/-! ## No RETURN goes on behind a loop, a handler or a procedure -/

/-- 意味: `f` の途中に、スクリプトを終わらせる RETURN が無いこと。手続きの本体の中（`away`）では、必ずそこで終わる部分も無い。 -/
def Stays (away : Bool) (f : Prog Part) : Prop := returnsIn f = false ∧ (away = true → quitsIn f = false)

theorem Stays.append {a : Bool} {f g : Prog Part} (h : Stays a f) (h' : Stays a g) : Stays a (f.append g) :=
  ⟨by rw [returnsIn_append, h.1, h'.1]; rfl, fun ha => by rw [quitsIn_append, h.2 ha, h'.2 ha]; rfl⟩

theorem listFlow_stays {a : Bool} {read : Bool → Msg → V (Prog Part)} {last : Bool} (hr : ∀ z p, read last z = .ok p → Stays a p) : ∀ {vs : List Val} {f : Prog Part}, listFlow read last vs = .ok f → Stays a f
  | [], f, h => by cases h; exact ⟨rfl, fun _ => rfl⟩
  | .msg z :: vs, f, h => by
    simp only [listFlow] at h
    obtain ⟨p, hp, h⟩ := bind_ok.1 h
    obtain ⟨q, hq, h⟩ := bind_ok.1 h
    have h1 := hr z p hp
    rw [h1.1, Bool.not_false, Bool.or_true, ite_eq_left rfl] at h
    cases h
    exact h1.append (listFlow_stays hr hq)
  | .int _ :: _, _, h | .nat _ :: _, _, h | .bool _ :: _, _, h | .enum _ :: _, _, h | .str _ :: _, _, h | .bytes _ :: _, _, h | .float _ :: _, _, h | .double _ :: _, _, h => by cases h

theorem ladder_stays {a : Bool} {read : Bool → Msg → V (Prog Part)} {last away : Bool} {subject : Option Nat} {els : List Val} (hr : ∀ z p, read last z = .ok p → Stays a p) :
    ∀ {cs : List Branch} {f : Prog Part × Part}, ladder read last away subject els cs = .ok f → Stays a f.1
  | [], f, h => listFlow_stays hr (both_ok.1 h).1
  | c :: cs, f, h => by
    simp only [ladder] at h
    obtain ⟨start, h1, h⟩ := bind_ok.1 h
    obtain ⟨value, h2, h⟩ := bind_ok.1 h
    obtain ⟨_, _, h⟩ := bind_ok.1 h
    obtain ⟨x, hx, h⟩ := bind_ok.1 h
    cases h
    have h3 := listFlow_stays hr (both_ok.1 hx).1
    have h4 := ladder_stays hr (both_ok.1 hx).2
    exact ⟨by simp [returnsIn, h3.1, h4.1], fun _ => by simp [quitsIn, h3.1, h4.1]⟩

theorem loopFlow_closed {read : Msg → V (Prog Part)} {away : Bool} {arm : String} {z : Msg} {f : Prog Part} (h : loopFlow read away arm z = .ok f) : returnsIn f = false ∧ quitsIn f = false := by
  unfold loopFlow at h
  split at h
  · cases h
  · split at h
    · cases h
    · obtain ⟨body, -, h⟩ := bind_ok.1 h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok.1 h
        obtain ⟨_, _, h⟩ := bind_ok.1 h
        obtain ⟨_, _, h⟩ := bind_ok.1 h
        cases h; exact ⟨rfl, rfl⟩
      · split at h
        · cases h
        · obtain ⟨_, _, h⟩ := bind_ok.1 h
          obtain ⟨_, _, h⟩ := bind_ok.1 h
          obtain ⟨_, _, h⟩ := bind_ok.1 h
          obtain ⟨_, _, h⟩ := bind_ok.1 h
          obtain ⟨_, _, h⟩ := bind_ok.1 h
          cases h; exact ⟨rfl, rfl⟩
      · split at h
        · cases h
        · obtain ⟨_, _, h⟩ := bind_ok.1 h
          obtain ⟨_, _, h⟩ := bind_ok.1 h
          obtain ⟨_, _, h⟩ := bind_ok.1 h
          cases h; exact ⟨rfl, rfl⟩
      · split at h
        · cases h
        · obtain ⟨_, _, h⟩ := bind_ok.1 h
          obtain ⟨_, _, h⟩ := bind_ok.1 h
          obtain ⟨_, _, h⟩ := bind_ok.1 h
          cases h; exact ⟨rfl, rfl⟩
        · split at h
          · cases h
          · obtain ⟨_, _, h⟩ := bind_ok.1 h
            obtain ⟨_, _, h⟩ := bind_ok.1 h
            obtain ⟨_, _, h⟩ := bind_ok.1 h
            obtain ⟨_, _, h⟩ := bind_ok.1 h
            cases h; exact ⟨rfl, rfl⟩
      · cases h

/-- A part of its own that ends nothing. -/
theorem onePart_stays {a : Bool} {s : Shape} {p : Nat × Nat} {w : Bool} (h : (s matches .leave) = false) : Stays a (onePart s p w) :=
  by cases s <;> first | exact ⟨rfl, fun _ => rfl⟩ | cases h

theorem plain_shape {c d : Prop} [Decidable c] [Decidable d] {b : Bool} {a : String} : ((if c then Shape.change else if d then .statement b else .other a) matches .leave) = false := by
  by_cases hc : c
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    by_cases hd : d
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]

theorem blockEnd_stays {a : Bool} {f : Prog Part} (h : Stays a f) : Stays a (blockEnd f) := h.append (onePart_stays rfl)

/-- What `statementFlow` accepts in the body of a procedure, in a loop and in a handler ends nothing but itself. -/
theorem statementFlow_stays : ∀ {n : Nat} {w : Around} {last : Bool} {m : Msg} {f : Prog Part}, (w.away = true ∨ last = false) → statementFlow n w last m = .ok f → Stays w.away f
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, w, last, m, f, hw, h => by
    have ih : ∀ z p, statementFlow n w last z = .ok p → Stays w.away p := fun z p => statementFlow_stays hw
    unfold statementFlow at h
    obtain ⟨⟨a, x⟩, -, h⟩ := bind_ok.1 h
    rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨⟨b, y⟩, -, h⟩ := bind_ok.1 h
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨vs, -, h⟩ := bind_ok.1 h
        obtain ⟨body, hb, h⟩ := bind_ok.1 h
        have hb := blockEnd_stays (listFlow_stays ih hb)
        split at h
        · cases h; exact hb
        · split at h
          · obtain ⟨vs, -, h⟩ := bind_ok.1 h
            obtain ⟨r, -, h⟩ := bind_ok.1 h
            obtain ⟨g, hg, h⟩ := bind_ok.1 h
            cases h
            have hg := listFlow_stays (fun z p => statementFlow_stays (n := n) (w := w) (.inr rfl)) hg
            exact ⟨by simp [returnsIn, hb.1, hg.1], fun _ => rfl⟩
          · cases h
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨g, hg, h⟩ := bind_ok.1 h
        cases h; exact ladder_stays ih hg
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨cs, -, h⟩ := bind_ok.1 h
        split at h
        · obtain ⟨g, hg, h⟩ := bind_ok.1 h
          cases h; exact ladder_stays ih hg
        · split at h
          · cases h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨g, hg, h⟩ := bind_ok.1 h
          cases h
          have := ladder_stays ih hg
          exact ⟨by simp [returnsIn, this.1], fun ha => by simp [quitsIn, this.2 ha]⟩
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h; exact ⟨rfl, fun ha => by simp [quitsIn, ha]⟩
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · split at h
        · cases h
        · next ha => split at h
                     · next hl => exact absurd hl (by rcases hw with hw | hw; exact absurd hw ha; simp [hw])
                     · cases h
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h; exact onePart_stays rfl
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h; exact onePart_stays rfl
        · cases h
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h; exact onePart_stays rfl
        · cases h
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        exact ⟨(loopFlow_closed h).1, fun _ => (loopFlow_closed h).2⟩
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
    · obtain ⟨p, -, h⟩ := bind_ok.1 h
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨name, -, h⟩ := bind_ok.1 h
        obtain ⟨args, -, h⟩ := bind_ok.1 h
        split at h
        · split at h
          · cases h
          · cases h; exact onePart_stays rfl
        · split at h
          · cases h
          split at h
          · cases h
          split at h
          · cases h
          obtain ⟨body, hb, h⟩ := bind_ok.1 h
          cases h
          have hb : Stays true body := listFlow_stays (fun _ _ => statementFlow_stays (n := n) (w := w.enter _ p.1) (.inl rfl)) hb
          have hb : ∀ {c : ProcCall}, Stays true ((onePart (.call c) p w.away).append ((blockEnd body).append (onePart (.back c) p true))) := (onePart_stays rfl).append ((blockEnd_stays hb).append (onePart_stays rfl))
          exact ⟨hb.1, fun _ => hb.2 rfl⟩
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h; exact onePart_stays rfl
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact onePart_stays rfl
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact onePart_stays rfl
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact onePart_stays rfl
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          split at h
          · cases h
          split at h
          · cases h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h; exact onePart_stays rfl
        · cases h
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · split at h
        · cases h; exact onePart_stays rfl
        · cases h
      split at h
      · rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
        · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
        rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
        · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
        · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
        cases h; exact onePart_stays rfl
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact onePart_stays rfl
      · cases h; exact onePart_stays plain_shape

/-! ## The theorem -/

private theorem clauseOf_place {body : String} {v : Val} {c : Branch} (h : clauseOf body v = .ok c) : oneMsg c.place "condition" = some c.condition := by
  unfold clauseOf at h
  split at h
  · split at h
    · next hc => obtain ⟨_, -, rfl⟩ := map_ok.1 h; exact hc
    · cases h
  · cases h

private theorem clauses_place {body : String} {vs : List Val} {cs : List Branch} (h : mapV (clauseOf body) vs = .ok cs) : ∀ c ∈ cs, oneMsg c.place "condition" = some c.condition := fun c hc =>
  let ⟨_, _, hv⟩ := mapV_from h c hc
  clauseOf_place hv

/-- **`Gathers` holds of everything the reader accepts outside a procedure.** It would fail if the reader put a statement into another branch than the written one, left a statement out, or took one from another place of the tree.

題名: 構文木の文 1 つを受け付けて読んだ並びは、どの種類の文でも、同じ節に書かれたスクリプトの部分から、同じ順で組み立てられている

変数:
* `s` — 構文木の節の、書かれたもの。`hs`: ほかの文から組み立てたのでない文を、組み立てたものとして述べないこと
* `n` — 追う入れ子の深さ
* `w` — 知っている手続き。`hw`: 手続きの本体の外であること
* `last` — RETURN を受け付ける所であること
* `m` — 構文木の文
* `f` — 読んだ結果 -/
theorem statementFlow_gathers {s : Syntax} (hs : ∀ m, (s.single m).single = true) {w : Around} (hw : w.away = false) : ∀ {n : Nat} {last : Bool} {m : Msg} {f : Prog Part}, statementFlow n w last m = .ok f → Gathers (s.reads w) (codeOf s n m) f
  | 0, _, _, _, h => by cases h
  | n + 1, last, m, f, h => by
    have ih : ∀ {last : Bool} z p, statementFlow n w last z = .ok p → Gathers (s.reads w) (codeOf s n z) p := fun z p => statementFlow_gathers hs hw
    have alone : returnsIn f = false → quitsIn f = false → Gathers (s.reads w) (s.single m) f := fun h1 h2 => .single ⟨m, n + 1, last, rfl, h⟩ (hs m) h1 h2
    have part : ∀ {a : Shape} {p : Nat × Nat}, (a matches .leave) = false → f = onePart a p w.away → Gathers (s.reads w) (s.single m) f := fun ha e => by
      have := onePart_stays (a := true) (w := w.away) (p := ‹_›) ha
      exact alone (e ▸ this.1) (e ▸ this.2 rfl)
    have clause : ∀ {x : Option Msg} {subject : Option Nat} {cs : List Branch}, (match x with | none => subject = none | some x => ∃ v, spanIn 8 x = .ok v ∧ subject = some v.1) →
        (∀ c ∈ cs, oneMsg c.place "condition" = some c.condition) → ∀ c ∈ cs, ∀ start value, spanOf 16 c.place = .ok start → spanIn 8 c.condition = .ok value → (s.reads w).test (s.test x c.condition) ⟨.test subject value, (start.1, value.2), w.away⟩ :=
      fun hx hc c hm start value h1 h2 => ⟨_, _, c.place, start, value, rfl, hc c hm, h1, h2, _, hx, by rw [hw]⟩
    unfold statementFlow at h
    obtain ⟨⟨a, x⟩, ha, h⟩ := bind_ok.1 h
    rcases ite_ok h with ⟨ea, h⟩ | ⟨ea, h⟩
    · obtain ⟨⟨b, y⟩, hb, h⟩ := bind_ok.1 h
      have hk : controlOf m = some (b, y) := by simp only [controlOf, ha]; rw [ite_eq_left ea, hb]; rfl
      unfold codeOf
      rw [hk]
      dsimp only
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · rw [ite_eq_left eb]
        obtain ⟨vs, hv, h⟩ := bind_ok.1 h
        obtain ⟨body, hb, h⟩ := bind_ok.1 h
        have hb : Gathers (s.reads w) (.block (seqOf (codeOf s n) (heldIn y "statement_list_node"))) (blockEnd body) := .block rfl (by
          rw [show heldIn y "statement_list_node" = vs by simp only [heldIn, hv]; rfl]; exact listFlow_gathers (fun z _ => ih z) hb)
        split at h
        · next e => cases h; rw [e]; exact hb
        · next l e =>
          rw [e, Option.bind_some]
          split at h
          · next z e =>
            obtain ⟨vs, hv, h⟩ := bind_ok.1 h
            obtain ⟨r, -, h⟩ := bind_ok.1 h
            obtain ⟨g, hg, h⟩ := bind_ok.1 h
            cases h
            rw [e]
            refine .guarded hb ?_ (listFlow_stays (fun z p => statementFlow_stays (n := n) (w := w) (.inr rfl)) hg).1
            rw [show heldIn z "statement_list" = vs by simp only [heldIn, hv]; rfl]
            exact listFlow_gathers (fun z _ => ih z) hg
          · cases h
      rw [ite_eq_right eb]
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · rw [ite_eq_left eb]
        obtain ⟨first, h1, h⟩ := bind_ok.1 h
        obtain ⟨more, h2, h⟩ := bind_ok.1 h
        obtain ⟨g, hg, h⟩ := bind_ok.1 h
        cases h
        rw [h1, h2]
        exact ladder_gathers ih (clause (x := none) rfl fun c hc => (List.mem_cons.1 hc).elim (· ▸ clauseOf_place h1) (clauses_place h2 c)) hg
      rw [ite_eq_right eb]
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · rw [ite_eq_left eb]
        obtain ⟨cs, h1, h⟩ := bind_ok.1 h
        rw [h1]
        split at h
        · next e =>
          obtain ⟨g, hg, h⟩ := bind_ok.1 h
          cases h
          rw [e]
          exact ladder_gathers ih (clause (x := none) rfl (clauses_place h1)) hg
        · next x e =>
          split at h
          · cases h
          next hc =>
          obtain ⟨v, h2, h⟩ := bind_ok.1 h
          obtain ⟨p, h3, h⟩ := bind_ok.1 h
          obtain ⟨g, hg, h⟩ := bind_ok.1 h
          cases h
          rw [e]
          have key := ladder_gathers (L := (s.reads w)) (test := s.test (some x)) ih (clause (x := some x) ⟨v, h2, rfl⟩ (clauses_place h1)) hg
          cases cs with
          | nil => exact absurd rfl hc
          | cons c cs =>
            simp only [ladder] at hg
            obtain ⟨_, _, hg⟩ := bind_ok.1 hg
            obtain ⟨_, _, hg⟩ := bind_ok.1 hg
            obtain ⟨_, _, hg⟩ := bind_ok.1 hg
            obtain ⟨_, _, hg⟩ := bind_ok.1 hg
            cases hg
            exact .hold rfl ⟨x, y, v, p, rfl, h2, h3, by rw [hw]⟩ key
      rw [ite_eq_right eb]
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · rw [ite_eq_left eb]
        obtain ⟨p, h1, h⟩ := bind_ok.1 h
        cases h
        exact .raise hw ⟨y, p, rfl, h1, by rw [hw]⟩
      rw [ite_eq_right eb]
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · rw [ite_eq_left eb]
        split at h
        · cases h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h; exact .return rfl
        · cases h
      rw [ite_eq_right eb]
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h; exact part rfl rfl
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h; exact part rfl rfl
        · cases h
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h; exact part rfl rfl
        · cases h
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        exact alone (loopFlow_closed h).1 (loopFlow_closed h).2
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
    · have hk : codeOf s (n + 1) m = s.single m := by
        unfold codeOf controlOf
        simp only [ha]
        rw [ite_eq_right ea]
      rw [hk]
      obtain ⟨p, -, h⟩ := bind_ok.1 h
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · obtain ⟨name, -, h⟩ := bind_ok.1 h
        obtain ⟨args, -, h⟩ := bind_ok.1 h
        split at h
        · split at h
          · cases h
          · cases h; exact part rfl rfl
        · split at h
          · cases h
          split at h
          · cases h
          split at h
          · cases h
          obtain ⟨body, hb, h⟩ := bind_ok.1 h
          cases h
          have hb : Stays true body := listFlow_stays (fun _ _ => statementFlow_stays (n := n) (w := w.enter _ p.1) (.inl rfl)) hb
          have hb : ∀ {c : ProcCall}, Stays true ((onePart (.call c) p w.away).append ((blockEnd body).append (onePart (.back c) p true))) := (onePart_stays rfl).append ((blockEnd_stays hb).append (onePart_stays rfl))
          exact alone hb.1 (hb.2 rfl)
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · obtain ⟨_, -, h⟩ := bind_ok.1 h
        cases h; exact part rfl rfl
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · cases h; exact part rfl rfl
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · cases h; exact part rfl rfl
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · cases h; exact part rfl rfl
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok.1 h
          split at h
          · cases h
          split at h
          · cases h
          obtain ⟨_, -, h⟩ := bind_ok.1 h
          cases h; exact part rfl rfl
        · cases h
      rcases ite_ok h with ⟨eb, h⟩ | ⟨eb, h⟩
      · split at h
        · cases h; exact part rfl rfl
        · cases h
      split at h
      · rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
        · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
        rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
        · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
        obtain ⟨_, -, h⟩ := bind_ok.1 h
        rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
        · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
        cases h; exact part rfl rfl
      rcases ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact part rfl rfl
      · cases h; exact part plain_shape rfl

/-- 題名: 構文木の文の並びを受け付けて読んだものは、書かれた文の並びを、RETURN の後の文を続く分岐に移して書いたものと、同じ形である

変数:
* `s` — 構文木の節の、書かれたもの。`hs`: ほかの文から組み立てたのでない文を、組み立てたものとして述べないこと
* `n` — 追う入れ子の深さ
* `w` — 知っている手続き。`hw`: 手続きの本体の外であること
* `last` — RETURN を受け付ける所であること
* `vs` — 構文木の文の並び
* `f` — 読んだ結果 -/
theorem script_shaped {s : Syntax} (hs : ∀ m, (s.single m).single = true) {n : Nat} {w : Around} (hw : w.away = false) {last : Bool} {vs : List Val} {f : Prog Part} (h : listFlow (statementFlow n w) last vs = .ok f) :
    Shaped (s.reads w) (seqOf (codeOf s n) vs).trail f :=
  gathers_trail (listFlow_gathers (fun _ _ _ hp => statementFlow_gathers hs hw hp) h)

end Flowtract.GoogleSql.Tree.Reference

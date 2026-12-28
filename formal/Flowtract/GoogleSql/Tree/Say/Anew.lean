import Flowtract.GoogleSql.Tree.Say.Stated
import Flowtract.GoogleSql.Tree.Say.Reads

/-!
# Flowtract.GoogleSql.Tree.Say.Anew — what stands in an answer in place of what the analyzer computed

`Restated` lists the places at which an answer is written anew before it is read. Here it is said **where this has to be done and what stands there afterwards** (`Anew`, `Hidden`), so that the
answer and the statement determine the message that is read (`stated_anew`, `anew_unique`). What stands there is said as an expression of the tree, not by the functions that build messages:

* a TIMESTAMP constant whose text names a zone without settled rules at that time is the call that reads this text (`zonedCall`), with the meaning the call has in the tree;
* a constant in FOR SYSTEM_TIME AS OF is the call that reads its text in the zone of that clause (`pastZone`), when the text names none;
* `@@time_zone` is the text UTC, which is the zone the analyzer is asked with.

* the type of a column whose values the model does not have is the one with `fineKind` in place of TIMESTAMP (`finer_said`). No operation of the model takes this kind, so a statement that reads
  such a column is refused.

With this an answer says one query, and it is the one that is read (`answer_unique`, `answer_only`).

Shared with the reader, so that an error there is not noticed here:

* what is said of the SQL text and not of the answer: how a text is cut into words (`textTokens`), and which texts are settled (`harmless`);
* where a constant stands and what the text has there (`placeOf`, `textAt`), and which types a constant names (`enumsIn`);
* what is left out of the answer before anything else (`withoutSyntax`);
* where the columns of a table and of a query of WITH stand (`tablesOf`, `blindOf`, `links`, `columnId`). A column that is missed keeps the type the analyzer gave it;
* `inZone` and `statedExpr`, for the time of FOR SYSTEM_TIME AS OF that is no constant, and for PARTITION BY. Neither is a value of the query. The value of the first is used only if it is a call with two texts
  (`momentOf`), and what `inZone` writes for a cast of a text is said by `castIn_zone`; any other time is not known, and at most one statement of a run may read it. The second stands beside
  the query (`besideQuery`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-! ## Constants -/

/-- 意味: TIMESTAMP の定数の書き方 `ts` が、文字列 `b` を、ほかの計算なしに TIMESTAMP にするものであること。`safe` は、失敗を NULL にする `SAFE_CAST` かどうか。DATE と DATETIME の定数を
TIMESTAMP にするものは、その日時の文字列を TIMESTAMP として読むのと同じである。 -/
inductive StampForm : List Token → List Char → Bool → Prop
  | text (b : List Char) : StampForm [.quoted b] b false
  | constant (b : List Char) : StampForm [.word "TIMESTAMP", .quoted b] b false
  | cast {c : String} {safe : Bool} {b : List Char} {type : List Token} : (c = "CAST" ∧ safe = false ∨ c = "SAFE_CAST" ∧ safe = true) → type = [] ∨ type = [.word "DATE"] ∨ type = [.word "DATETIME"] →
      StampForm (.word c :: .sign '(' :: (type ++ [.quoted b, .word "AS", .word "TIMESTAMP", .sign ')'])) b safe

/-- 意味: 答えの定数 `l` が、文 `sql` の、答えの述べる場所に、文字列 `b` からの TIMESTAMP として書かれていること（`StampForm`）。文字列にエスケープは無い。 -/
def StampWritten (sql : String) (l : Msg) (b : List Char) (safe : Bool) : Prop :=
  ((oneMsg l "value").bind (oneMsg · "type")).map enumsIn = some ["TYPE_TIMESTAMP"] ∧ '\\' ∉ b ∧
    ∃ p s ts, placeOf l = some p ∧ textAt sql p = some s ∧ textTokens s.toList = some ts ∧ StampForm ts b safe

/-- 意味: 文字列 `b` が名指すタイムゾーンの規則が、その時刻について分かっていないこと。解析器の計算した値は、BigQuery の値と限らない。 -/
def Unsettled (b : List Char) : Prop := harmless b = false ∧ ∃ x, Core.namedText (String.ofList b) = some x ∧ Core.isZone x.2 = true

theorem stampTokens_iff {ts : List Token} {b : List Char} {safe : Bool} : stampTokens ts = some (b, safe) ↔ StampForm ts b safe := by
  constructor
  · intro h
    unfold stampTokens at h
    split at h
    · cases h; exact .text _
    · cases h; exact .constant _
    · rename_i c rest
      split at h
      · rename_i hc
        have hc : ∀ {s : Bool}, s = decide (c = "SAFE_CAST") → (c = "CAST" ∧ s = false ∨ c = "SAFE_CAST" ∧ s = true) := by
          rintro s rfl
          rcases (by simpa using hc : c = "CAST" ∨ c = "SAFE_CAST") with rfl | rfl
          · exact .inl ⟨rfl, by decide⟩
          · exact .inr ⟨rfl, by decide⟩
        split at h <;> cases h
        · exact .cast (type := []) (hc rfl) (.inl rfl)
        · exact .cast (type := [.word "DATE"]) (hc rfl) (.inr (.inl rfl))
        · exact .cast (type := [.word "DATETIME"]) (hc rfl) (.inr (.inr rfl))
      · cases h
    · cases h
  · rintro (_ | _ | ⟨h1 | h1, h2 | h2 | h2⟩) <;> first | rfl | (obtain ⟨rfl, rfl⟩ := h1; subst h2; rfl)

/-- What the reader looks up is what `StampWritten` says. -/
theorem stampText_iff {sql : String} {l : Msg} {b : List Char} {safe : Bool} : stampText sql l = some (b, safe) ↔ StampWritten sql l b safe := by
  unfold stampText StampWritten
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ts, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, h3, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, h4, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨p, hp, hs⟩ := Option.bind_eq_some_iff.1 hs
    refine ⟨?_, ?_, p, s, ts, hp, hs, h2, stampTokens_iff.1 h3⟩
    · simp only [guard] at h1
      split at h1
      · rename_i h; rw [ht, Option.map_some, beq_iff_eq.1 h]
      · cases h1
    · simp only [guard] at h4
      split at h4
      · rename_i h; simpa using h
      · cases h4
  · rintro ⟨h1, h4, p, s, ts, hp, hs, h2, h3⟩
    obtain ⟨t, ht, h1⟩ := Option.map_eq_some_iff.1 h1
    refine Option.bind_eq_some_iff.2 ⟨t, ht, Option.bind_eq_some_iff.2 ⟨(), by simp [guard, h1], Option.bind_eq_some_iff.2 ⟨s, Option.bind_eq_some_iff.2 ⟨p, hp, hs⟩,
      Option.bind_eq_some_iff.2 ⟨ts, h2, Option.bind_eq_some_iff.2 ⟨(b, safe), stampTokens_iff.2 h3, Option.bind_eq_some_iff.2 ⟨(), by simp [guard, h4], rfl⟩⟩⟩⟩⟩⟩

theorem unsettled_iff {b : List Char} : (!harmless b && (Core.namedText (String.ofList b)).any (fun x => Core.isZone x.2)) = true ↔ Unsettled b := by
  simp [Unsettled, Option.any_eq_true]

/-! ## The call that reads a text -/

/-- 意味: 文字列 `b` を TIMESTAMP として読む呼び出し。`b` がタイムゾーンを名指していなければ、`z` で読む。関数の意味は、ほかの組み込みの関数と同じく、名前の表にある。

例: `b` が `2024-07-01 09:00:00`、`z` が `America/Los_Angeles`。 -/
def zonedCall (b z : String) (safe : Bool) : Expr :=
  let text : SigArg := ⟨"ARG_KIND_EXPR_FIXED", some (.simple "STRING"), 1, none⟩
  .call ⟨zonedText, ⟨[text, text], ⟨"ARG_KIND_EXPR_FIXED", some (.simple "TIMESTAMP"), 1, none⟩, 0, none⟩, safe⟩ (.simple "TIMESTAMP")
    [.lit (.simple "STRING") (.string b) false 0, .lit (.simple "STRING") (.string z) false 0]

theorem simpleMsg_said (s : String) : simpleMsg s = Say.ty (.simple s) := by with_unfolding_all rfl

theorem textMsg_said (s : String) : textMsg s = Say.expr leftOut.rewrites (.lit (.simple "STRING") (.string s) false 0) := by
  simp only [textMsg, simpleMsg_said]; rfl

theorem callMsg_said (b z : String) (safe : Bool) :
    callMsg zonedText [simpleMsg "STRING", simpleMsg "STRING"] [textMsg b, textMsg z] (simpleMsg "TIMESTAMP") safe = Say.expr leftOut.rewrites (zonedCall b z safe) := by
  have hd : "GoogleSQL:$timestamp_in" ∉ drawnNames := by decide
  have hj : "GoogleSQL:$timestamp_in" ≠ jsonStringName := by decide
  simp only [callMsg, textMsg, simpleMsg_said]
  cases safe <;> simp [zonedCall, Say.expr, Say.call, Say.exprs, Say.sig, Say.sigArg, Say.literal, Say.lit, exprMsg, typedMsg, argumentMsg, Say.any, Say.node, Say.one, Say.exprOf, Say.many, Say.str,
    Say.int, Say.name, Say.opt, Say.flag, Say.number, zonedText, jsonFieldName, castFormatName, typeLengthName, typeDigitsName, hd, hj]

/-- A constant in FOR SYSTEM_TIME AS OF is read in the zone of the clause. -/
theorem past_constant (sql b : String) (safe : Bool) : inZone (textMsg pastZone) (mapUnless (fun _ => false) (statedExpr sql true)
      (callMsg "GoogleSQL:timestamp" [simpleMsg "STRING"] [textMsg b] (simpleMsg "TIMESTAMP") safe)) = Say.expr leftOut.rewrites (zonedCall b pastZone safe) := by
  rw [← callMsg_said]
  cases safe <;> with_unfolding_all rfl

/-! ## Types without a value semantics -/

mutual
/-- 意味: 型の中の TIMESTAMP を、解析器に無い種類 `fineKind` にしたもの。その種類には値の意味が無く、その列を読む文は、読み取りが断る。 -/
def fineTy : Ty → Ty
  | .simple s => .simple (if s = "TIMESTAMP" then fineKind else s)
  | .array e => .array (fineTy e)
  | .struct fs => .struct (fineTys fs)
  | .enum n f => .enum n f
  | .range e => .range (fineTy e)
def fineTys : List (String × Ty) → List (String × Ty)
  | [] => []
  | (n, t) :: fs => (n, fineTy t) :: fineTys fs
end

mutual
/-- What `finer` makes of a message that says a type says the type with `fineKind` in place of TIMESTAMP. -/
theorem finer_said : ∀ t : Ty, finer (Say.ty t) = Say.ty (fineTy t)
  | .simple s => by
    by_cases h : s = "TIMESTAMP"
    · subst h; decide +kernel
    · have : "TYPE_" ++ s ≠ "TYPE_TIMESTAMP" := fun e => h ((String.append_right_inj "TYPE_").1 e)
      have hv : finerV [.enum ("TYPE_" ++ s)] = [.enum ("TYPE_" ++ s)] := by rw [finerV.eq_4 _ _ (by simp) (by simpa using this)]; rfl
      simp [Say.ty, fineTy, h, Say.node, Say.name, finer, finerF, hv]
  | .array e => by simp [Say.ty, fineTy, Say.node, Say.name, Say.one, finer, finerF, finerV, finer_said e]
  | .struct fs => by
    have := finerV_said fs
    cases fs with
    | nil => simp [Say.ty, fineTy, fineTys, Say.node, Say.name, Say.one, Say.many, Say.tyFields, finer, finerF, finerV]
    | cons f fs => simpa [Say.ty, fineTy, fineTys, Say.node, Say.name, Say.one, Say.many, Say.tyFields, finer, finerF, finerV] using this
  | .enum n f => by
    simp only [Say.ty, fineTy]
    cases opaqueMark n <;> simp [Say.node, Say.name, Say.one, Say.str, finer, finerF, finerV]
  | .range e => by simp [Say.ty, fineTy, Say.node, Say.name, Say.one, finer, finerF, finerV, finer_said e]
theorem finerV_said : ∀ fs : List (String × Ty), finerV ((Say.tyFields fs).map .msg) = (Say.tyFields (fineTys fs)).map .msg
  | [] => rfl
  | (n, t) :: fs => by simp [Say.tyFields, fineTys, finerV, finerV_said fs, Say.node, Say.str, Say.one, finer, finerF, finer_said t]
end

/-! ## Where, and what stands there -/

/-- 意味: 定数 `l` である式を言うメッセージ。 -/
def literalExpr (l : Msg) : Msg := .mk "googlesql.AnyResolvedExprProto" [("resolved_literal_node", [.msg l])]

/-- 意味: `FOR SYSTEM_TIME AS OF` の時点の式 `e` の所に立つもの。文字列からの定数なら、その文字列を、この句の既定のタイムゾーン `pastZone` で読む呼び出しである。 -/
inductive PastTime (sql : String) (e : Msg) : Msg → Prop
  | constant {l : Msg} {b : List Char} {safe : Bool} : e = literalExpr l → StampWritten sql l b safe →
      PastTime sql e (Say.expr leftOut.rewrites (zonedCall (String.ofList b) pastZone safe))
  | other : (¬ ∃ l b safe, e = literalExpr l ∧ StampWritten sql l b safe) →
      PastTime sql e (inZone (textMsg pastZone) (mapUnless (fun _ => false) (statedExpr sql true) e))

/-- 意味: 項目の値の並びのうち、メッセージを、どれも `P` の関係にあるものに変えたもの。 -/
inductive EachMsg (P : Msg → Msg → Prop) : List Val → List Val → Prop
  | nil : EachMsg P [] []
  | msg {m m' : Msg} {vs vs' : List Val} : P m m' → EachMsg P vs vs' → EachMsg P (.msg m :: vs) (.msg m' :: vs')
  | other {v : Val} {vs vs' : List Val} : (∀ m, v ≠ .msg m) → EachMsg P vs vs' → EachMsg P (v :: vs) (v :: vs')

/-- 意味: 項目 `f` の中のメッセージを、どれも `P` の関係にあるものに変え、ほかの項目はそのままにしたもの。 -/
inductive InField (f : String) (P : Msg → Msg → Prop) : List (String × List Val) → List (String × List Val) → Prop
  | nil : InField f P [] []
  | here {vs vs' : List Val} {fs fs' : List (String × List Val)} : EachMsg P vs vs' → InField f P fs fs' → InField f P ((f, vs) :: fs) ((f, vs') :: fs')
  | other {g : String} {vs : List Val} {fs fs' : List (String × List Val)} : g ≠ f → InField f P fs fs' → InField f P ((g, vs) :: fs) ((g, vs) :: fs')

mutual
/-- 意味: メッセージの中のメッセージを、中のものから順に、どれも `P` の関係にあるものに変えたもの。 -/
inductive Throughout (P : Msg → Msg → Prop) : Msg → Msg → Prop
  | mk {t : String} {fs fs' : List (String × List Val)} {m : Msg} : ThroughoutF P fs fs' → P (.mk t fs') m → Throughout P (.mk t fs) m
inductive ThroughoutF (P : Msg → Msg → Prop) : List (String × List Val) → List (String × List Val) → Prop
  | nil : ThroughoutF P [] []
  | cons {f : String} {vs vs' : List Val} {fs fs' : List (String × List Val)} : ThroughoutV P vs vs' → ThroughoutF P fs fs' → ThroughoutF P ((f, vs) :: fs) ((f, vs') :: fs')
inductive ThroughoutV (P : Msg → Msg → Prop) : List Val → List Val → Prop
  | nil : ThroughoutV P [] []
  | msg {m m' : Msg} {vs vs' : List Val} : Throughout P m m' → ThroughoutV P vs vs' → ThroughoutV P (.msg m :: vs) (.msg m' :: vs')
  | other {v : Val} {vs vs' : List Val} : (∀ m, v ≠ .msg m) → ThroughoutV P vs vs' → ThroughoutV P (v :: vs) (v :: vs')
end

/-- 意味: 答えの中のメッセージ 1 つ（中のものは、もう書いてある）の所に立つもの。`sql` は解析した文。

* `constant` — 文字列 `b` から書かれた TIMESTAMP の定数で、`b` の名指すタイムゾーンの規則が分かっていないもの（`Unsettled`）。`b` を読む呼び出しになる
* `zone` — 既定のタイムゾーン `@@time_zone`。`SET` の無い文では UTC である。解析器に知らせるシステム変数は、これだけである
* `past` — テーブルの走査の、`FOR SYSTEM_TIME AS OF` の時点（`PastTime`）
* `partition` — CREATE TABLE の `PARTITION BY` の式。UTC で計算する式になる。問い合わせには、この項目が無い
* `same` — ほかのもの。そのまま -/
inductive Anew (sql : String) : Msg → Msg → Prop
  | constant {l : Msg} {b : List Char} {safe : Bool} : StampWritten sql l b safe → Unsettled b →
      Anew sql (literalExpr l) (Say.expr leftOut.rewrites (zonedCall (String.ofList b) "UTC" safe))
  | zone {vs : List Val} : Anew sql (.mk "googlesql.AnyResolvedExprProto" [("resolved_system_variable_node", vs)]) (Say.expr leftOut.rewrites (.lit (.simple "STRING") (.string "UTC") false 0))
  | past {fs fs' : List (String × List Val)} : InField "for_system_time_expr" (PastTime sql) fs fs' → Anew sql (.mk "googlesql.ResolvedTableScanProto" fs) (.mk "googlesql.ResolvedTableScanProto" fs')
  | partition {t : String} {fs fs' : List (String × List Val)} : t = "googlesql.ResolvedCreateTableStmtProto" ∨ t = "googlesql.ResolvedCreateTableAsSelectStmtBaseProto" →
      InField "partition_by_list" (fun e e' => e' = inZone (textMsg "UTC") e) fs fs' → Anew sql (.mk t fs) (.mk t fs')
  | same {m : Msg} : (¬ ∃ l b safe, m = literalExpr l ∧ StampWritten sql l b safe ∧ Unsettled b) →
      (∀ vs, m ≠ .mk "googlesql.AnyResolvedExprProto" [("resolved_system_variable_node", vs)]) →
      m.type ∉ ["googlesql.ResolvedTableScanProto", "googlesql.ResolvedCreateTableStmtProto", "googlesql.ResolvedCreateTableAsSelectStmtBaseProto"] → Anew sql m m

/-! ## Columns whose values the model does not have -/

/-- 意味: 列の番号 `i` に、番号が `start` にある列の値が、`ls` をたどって渡ること。 -/
inductive PassedTo (ls : List (Int × Int)) (start : List Int) : Int → Prop
  | start {i : Int} : i ∈ start → PassedTo ls start i
  | link {i j : Int} : PassedTo ls start i → (i, j) ∈ ls → PassedTo ls start j

/-- 意味: 番号が `ids` を満たす列の、型の中の TIMESTAMP を、解析器に無い種類 `fineKind` にしたもの。その種類には値の意味が無く、その列を読む文は、読み取りが断る。ほかのメッセージは、そのまま。 -/
inductive Hidden (ids : Int → Prop) : Msg → Msg → Prop
  | column {fs : List (String × List Val)} {i : Int} : columnId (.mk "googlesql.ResolvedColumnProto" fs) = some i → ids i →
      Hidden ids (.mk "googlesql.ResolvedColumnProto" fs) (.mk "googlesql.ResolvedColumnProto" (fs.map fun f => if f.1 = "type" then (f.1, finerV f.2) else f))
  | same {m : Msg} : (∀ i, m.type = "googlesql.ResolvedColumnProto" → columnId m = some i → ¬ ids i) → Hidden ids m m

/-- 意味: 答え `m` の列のうち、テーブルの、値の意味を持たない列（`blind` が位置を言う）の値が渡るもの。 -/
def BlindColumns (blind : String → List Nat) (m : Msg) : Int → Prop := PassedTo (links m) ((tablesOf m).flatMap (blindOf blind))

/-! ## The reader does this -/

theorem filter_shorter {α : Type} {p q : α → Bool} (h : ∀ x, q x = true → p x = true) {l : List α} {x : α} (hx : x ∈ l) (hp : p x = true) (hq : ¬ q x = true) :
    (l.filter q).length < (l.filter p).length := by
  have e : l.filter q = (l.filter p).filter q := by
    rw [List.filter_filter]; exact List.filter_congr fun y _ => by cases hq : q y with
      | false => rfl
      | true => rw [h y hq]; rfl
  rw [e, List.length_filter_lt_length_iff_exists]
  exact ⟨x, List.mem_filter.2 ⟨hx, hp⟩, hq⟩

theorem mem_reached {ls : List (Int × Int)} {start : List Int} : ∀ (n : Nat) (known : List Int), (ls.filter fun l => !known.contains l.2).length ≤ n →
    (∀ i ∈ start, i ∈ known) → (∀ i ∈ known, PassedTo ls start i) → ∀ i, i ∈ reached ls n known ↔ PassedTo ls start i := by
  have closed {known : List Int} (h0 : ∀ i ∈ start, i ∈ known) (h1 : ∀ i ∈ known, PassedTo ls start i) (h : ∀ l ∈ ls, l.1 ∈ known → l.2 ∈ known) (i : Int) : i ∈ known ↔ PassedTo ls start i := by
    refine ⟨h1 i, fun hr => ?_⟩
    induction hr with
    | start h => exact h0 _ h
    | link _ hl ih => exact h _ hl ih
  intro n
  induction n with
  | zero =>
    intro known hn h0 h1 i
    refine closed h0 h1 (fun l hl hk => ?_) i
    have := List.filter_eq_nil_iff.1 (List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)) l hl
    simpa using this
  | succ n ih =>
    intro known hn h0 h1 i
    unfold reached
    split
    · rename_i hf
      refine closed h0 h1 (fun l hl hk => ?_) i
      have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 hf) l hl
      simpa [hk] using this
    · rename_i hf
      have hmem : ∀ j, j ∈ ((ls.filter fun l => known.contains l.1 && !known.contains l.2).map (·.2)).eraseDups ++ known ↔ (∃ l ∈ ls, l.1 ∈ known ∧ l.2 ∉ known ∧ l.2 = j) ∨ j ∈ known := by
        intro j; simp [List.mem_eraseDups, and_assoc]
      refine ih _ ?_ (fun i hi => (hmem i).2 (.inr (h0 i hi))) (fun j hj => ?_) i
      · obtain ⟨l, hl⟩ : ∃ l, l ∈ ls.filter fun l => known.contains l.1 && !known.contains l.2 := by
          rcases h : ls.filter fun l => known.contains l.1 && !known.contains l.2 with _ | ⟨l, _⟩
          · rw [h] at hf; exact absurd rfl hf
          · exact ⟨l, by rw [h]; exact List.mem_cons_self⟩
        rw [List.mem_filter] at hl
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at hl
        refine Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (filter_shorter (fun x hp => ?_) hl.1 (by simpa using hl.2.2) ?_) hn)
        · simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hp ⊢
          exact fun h => hp ((hmem _).2 (.inr h))
        · simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
          exact fun h => h ((hmem _).2 (.inl ⟨l, hl.1, hl.2.1, hl.2.2, rfl⟩))
      · rcases (hmem j).1 hj with ⟨l, hl, h2, -, rfl⟩ | h
        · exact .link (h1 _ h2) hl
        · exact h1 _ h

/-- 意味: 答え `m` を読む前に書き直したものが `y` であること。添えた印（`syntaxField`）を除き、書き直す所（`Anew`）のすべてを書き直してから、値の意味を持たない列の型のすべてを書き直す（`Hidden`）。
`blind` は、テーブルの、値の意味を持たない列の位置。 -/
def AnewFrom (blind : String → List Nat) (sql : String) (m y : Msg) : Prop :=
  ∃ x, Throughout (Anew sql) (.mk m.type (m.fields.filter (·.1 ≠ syntaxField))) x ∧ Throughout (Hidden (BlindColumns blind x)) x y

section Function

variable {P : Msg → Msg → Prop} {f : Msg → Msg}

theorem eachMsg_iff (h : ∀ m m', P m m' ↔ m' = f m) : ∀ {vs vs' : List Val}, EachMsg P vs vs' ↔ vs' = vs.map fun | .msg e => .msg (f e) | v => v
  | [], vs' => ⟨fun h => by cases h; rfl, fun e => e ▸ .nil⟩
  | v :: vs, vs' => by
    constructor
    · rintro (_ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [(h _ _).1 h1, (eachMsg_iff h).1 h2]; rfl
      · rw [(eachMsg_iff h).1 h2]
        cases v <;> first | rfl | exact absurd rfl (h1 _)
    · rintro rfl
      cases v <;> first | exact .msg ((h _ _).2 rfl) ((eachMsg_iff h).2 rfl) | exact .other (fun _ e => by cases e) ((eachMsg_iff h).2 rfl)

theorem inField_iff (h : ∀ m m', P m m' ↔ m' = f m) {g : String} : ∀ {fs fs' : List (String × List Val)},
    InField g P fs fs' ↔ fs' = fs.map fun x => if x.1 = g then (x.1, x.2.map fun | .msg e => .msg (f e) | v => v) else x
  | [], fs' => ⟨fun h => by cases h; rfl, fun e => e ▸ .nil⟩
  | (k, vs) :: fs, fs' => by
    constructor
    · rintro (_ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [(eachMsg_iff h).1 h1, (inField_iff h).1 h2, List.map_cons, ite_eq_left rfl]
      · rw [(inField_iff h).1 h2, List.map_cons, ite_eq_right h1]
    · rintro rfl
      rw [List.map_cons]
      by_cases hk : k = g
      · subst hk; rw [ite_eq_left rfl]; exact .here ((eachMsg_iff h).2 rfl) ((inField_iff h).2 rfl)
      · rw [ite_eq_right hk]; exact .other hk ((inField_iff h).2 rfl)

mutual
theorem throughout_iff (h : ∀ m m', P m m' ↔ m' = f m) : ∀ {m m' : Msg}, Throughout P m m' ↔ m' = mapUnless (fun _ => false) f m
  | .mk t fs, m' => by
    rw [mapUnless, ite_eq_right (by decide)]
    constructor
    · rintro ⟨h1, h2⟩; rw [(h _ _).1 h2, (throughoutF_iff h).1 h1]
    · rintro rfl; exact .mk ((throughoutF_iff h).2 rfl) ((h _ _).2 rfl)
theorem throughoutF_iff (h : ∀ m m', P m m' ↔ m' = f m) : ∀ {fs fs' : List (String × List Val)}, ThroughoutF P fs fs' ↔ fs' = mapUnlessF (fun _ => false) f fs
  | [], fs' => ⟨fun h => by cases h; rfl, fun e => e ▸ .nil⟩
  | (g, vs) :: fs, fs' => by
    rw [mapUnlessF]
    constructor
    · rintro ⟨⟩; rename_i h1 h2; rw [(throughoutV_iff h).1 h1, (throughoutF_iff h).1 h2]
    · rintro rfl; exact .cons ((throughoutV_iff h).2 rfl) ((throughoutF_iff h).2 rfl)
theorem throughoutV_iff (h : ∀ m m', P m m' ↔ m' = f m) : ∀ {vs vs' : List Val}, ThroughoutV P vs vs' ↔ vs' = mapUnlessV (fun _ => false) f vs
  | [], vs' => ⟨fun h => by cases h; rfl, fun e => e ▸ .nil⟩
  | v :: vs, vs' => by
    constructor
    · rintro (_ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [(throughout_iff h).1 h1, (throughoutV_iff h).1 h2, mapUnlessV]
      · rw [(throughoutV_iff h).1 h2]
        cases v <;> first | rfl | exact absurd rfl (h1 _)
    · rintro rfl
      cases v <;> first | exact .msg ((throughout_iff h).2 rfl) ((throughoutV_iff h).2 rfl) | exact .other (fun _ e => by cases e) ((throughoutV_iff h).2 rfl)
end

end Function

theorem past_iff {sql : String} (e e' : Msg) : PastTime sql e e' ↔ e' = pastExpr sql false e := by
  have hs : (∃ l b safe, e = literalExpr l ∧ StampWritten sql l b safe) ∨ ¬ ∃ l b safe, e = literalExpr l ∧ StampWritten sql l b safe := Classical.em _
  have one {l : Msg} {b : List Char} {safe : Bool} (h : StampWritten sql l b safe) :
      pastExpr sql false (literalExpr l) = Say.expr leftOut.rewrites (zonedCall (String.ofList b) pastZone safe) := by
    rw [← past_constant sql]
    simp only [pastExpr, literalExpr, stampText_iff.2 h, Bool.false_eq_true, ite_false]
  have two (h : ¬ ∃ l b safe, e = literalExpr l ∧ StampWritten sql l b safe) : pastExpr sql false e = inZone (textMsg pastZone) (mapUnless (fun _ => false) (statedExpr sql true) e) := by
    unfold pastExpr
    simp only [Bool.false_eq_true, ite_false]
    split
    · split
      · rename_i l _ b safe hb
        exact absurd ⟨l, b, safe, rfl, stampText_iff.1 hb⟩ h
      · rfl
    · rfl
  constructor
  · rintro (⟨rfl, h⟩ | h)
    · exact (one h).symm
    · exact (two h).symm
  · rintro rfl
    rcases hs with ⟨l, b, safe, rfl, h⟩ | h
    · rw [one h]; exact .constant rfl h
    · rw [two h]; exact .other h

/-- `Anew` is what the reader does with one message. -/
theorem anew_iff {sql : String} (m m' : Msg) : Anew sql m m' ↔ m' = statedMsg sql false m := by
  have table (fs : List (String × List Val)) : statedMsg sql false (.mk "googlesql.ResolvedTableScanProto" fs) = .mk "googlesql.ResolvedTableScanProto" (fs.map fun f =>
      if f.1 = "for_system_time_expr" then (f.1, f.2.map fun | .msg e => .msg (pastExpr sql false e) | v => v) else f) := rfl
  have create {t : String} (fs : List (String × List Val)) (h : t = "googlesql.ResolvedCreateTableStmtProto" ∨ t = "googlesql.ResolvedCreateTableAsSelectStmtBaseProto") :
      statedMsg sql false (.mk t fs) = .mk t (partitionedIn fs) := by
    rcases h with rfl | rfl <;> rfl
  have other {m : Msg} (h : m.type ∉ ["googlesql.ResolvedTableScanProto", "googlesql.ResolvedCreateTableStmtProto", "googlesql.ResolvedCreateTableAsSelectStmtBaseProto"]) :
      statedMsg sql false m = statedExpr sql false m := by
    obtain ⟨t, fs⟩ := m
    simp only [Msg.type, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    unfold statedMsg
    split
    · rename_i e; cases e; exact absurd rfl h.1
    · rename_i e; cases e; rw [ite_eq_right (by simp [createTableTypes, h.2.1, h.2.2])]
  have said {l : Msg} {b : List Char} {safe : Bool} (h : StampWritten sql l b safe) (hu : Unsettled b) :
      statedExpr sql false (literalExpr l) = Say.expr leftOut.rewrites (zonedCall (String.ofList b) "UTC" safe) := by
    rw [← callMsg_said]
    simp only [statedExpr, literalExpr, stampText_iff.2 h, Bool.false_and, Bool.false_eq_true, ite_false, unsettled_iff.2 hu, ite_true]
  have kept {m : Msg} (h1 : ¬ ∃ l b safe, m = literalExpr l ∧ StampWritten sql l b safe ∧ Unsettled b)
      (h2 : ∀ vs, m ≠ .mk "googlesql.AnyResolvedExprProto" [("resolved_system_variable_node", vs)]) : statedExpr sql false m = m := by
    unfold statedExpr
    split
    · split
      · rename_i l _ b safe hb
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        exact ite_eq_right fun hu => h1 ⟨l, b, safe, rfl, stampText_iff.1 hb, unsettled_iff.1 hu⟩
      · rfl
    · exact absurd rfl (h2 _)
    · rfl
  constructor
  · intro h
    cases h with
    | constant h hu => rw [other (by simp [literalExpr, Msg.type]), said h hu]
    | zone => rw [← textMsg_said]; rfl
    | past h => rw [table, (inField_iff past_iff).1 h]
    | partition ht h => rw [create _ ht, (inField_iff (f := inZone (textMsg "UTC")) fun _ _ => Iff.rfl).1 h]; rfl
    | same h1 h2 h3 => rw [other h3, kept h1 h2]
  · rintro rfl
    by_cases h3 : m.type ∈ ["googlesql.ResolvedTableScanProto", "googlesql.ResolvedCreateTableStmtProto", "googlesql.ResolvedCreateTableAsSelectStmtBaseProto"]
    · obtain ⟨t, fs⟩ := m
      rcases List.mem_cons.1 h3 with h | h
      · cases h; rw [table]; exact .past ((inField_iff past_iff).2 rfl)
      · have ht : t = "googlesql.ResolvedCreateTableStmtProto" ∨ t = "googlesql.ResolvedCreateTableAsSelectStmtBaseProto" := by simpa [Msg.type] using h
        rw [create _ ht]
        exact .partition ht ((inField_iff (f := inZone (textMsg "UTC")) fun _ _ => Iff.rfl).2 rfl)
    · rw [other h3]
      by_cases h1 : ∃ l b safe, m = literalExpr l ∧ StampWritten sql l b safe ∧ Unsettled b
      · obtain ⟨l, b, safe, rfl, h, hu⟩ := h1
        rw [said h hu]; exact .constant h hu
      · by_cases h2 : ∀ vs, m ≠ .mk "googlesql.AnyResolvedExprProto" [("resolved_system_variable_node", vs)]
        · rw [kept h1 h2]; exact .same h1 h2 h3
        · obtain ⟨vs, h2⟩ := Classical.not_forall.1 h2
          rw [Classical.not_not.1 h2, show statedExpr sql false (.mk "googlesql.AnyResolvedExprProto" [("resolved_system_variable_node", vs)]) = textMsg "UTC" from rfl, textMsg_said]
          exact .zone

theorem hidden_iff {ids : List Int} {R : Int → Prop} (h : ∀ i, i ∈ ids ↔ R i) (m m' : Msg) : Hidden R m m' ↔ m' = blindColumn ids m := by
  have yes {fs : List (String × List Val)} {i : Int} (h1 : columnId (.mk "googlesql.ResolvedColumnProto" fs) = some i) (h2 : R i) : blindColumn ids (.mk "googlesql.ResolvedColumnProto" fs) =
      .mk "googlesql.ResolvedColumnProto" (fs.map fun f => if f.1 = "type" then (f.1, finerV f.2) else f) := by
    simp only [blindColumn]
    rw [ite_eq_left (by rw [h1]; simpa using (h i).2 h2)]
  have no {m : Msg} (h1 : ∀ i, m.type = "googlesql.ResolvedColumnProto" → columnId m = some i → ¬ R i) : blindColumn ids m = m := by
    unfold blindColumn
    split
    · refine ite_eq_right fun hc => ?_
      obtain ⟨i, hi, hc⟩ := Option.any_eq_true _ _ |>.1 hc
      exact h1 i rfl hi ((h i).1 (by simpa using hc))
    · rfl
  constructor
  · rintro (⟨h1, h2⟩ | h1)
    · exact (yes h1 h2).symm
    · exact (no h1).symm
  · rintro rfl
    by_cases h1 : ∀ i, m.type = "googlesql.ResolvedColumnProto" → columnId m = some i → ¬ R i
    · rw [no h1]; exact .same h1
    · simp only [Classical.not_forall, Classical.not_not] at h1
      obtain ⟨i, ht, hi, hr⟩ := h1
      obtain ⟨t, fs⟩ := m
      cases ht
      rw [yes hi hr]; exact .column hi hr

mutual
theorem mapUnless_id {f : Msg → Msg} (h : ∀ m, f m = m) : ∀ m, mapUnless (fun _ => false) f m = m
  | .mk t fs => by rw [mapUnless, ite_eq_right (by decide), h, mapUnlessF_id h fs]
theorem mapUnlessF_id {f : Msg → Msg} (h : ∀ m, f m = m) : ∀ fs, mapUnlessF (fun _ => false) f fs = fs
  | [] => rfl
  | (g, vs) :: fs => by rw [mapUnlessF, mapUnlessV_id h vs, mapUnlessF_id h fs]
theorem mapUnlessV_id {f : Msg → Msg} (h : ∀ m, f m = m) : ∀ vs, mapUnlessV (fun _ => false) f vs = vs
  | [] => rfl
  | .msg m :: vs => by rw [mapUnlessV, mapUnless_id h m, mapUnlessV_id h vs]
  | .int _ :: vs | .nat _ :: vs | .bool _ :: vs | .enum _ :: vs | .str _ :: vs | .bytes _ :: vs | .float _ :: vs | .double _ :: vs => by
    rw [mapUnlessV, mapUnlessV_id h vs]; all_goals simp
end

theorem blinded_iff {blind : String → List Nat} (x y : Msg) : Throughout (Hidden (BlindColumns blind x)) x y ↔ y = blinded blind x := by
  have hr : ∀ i, i ∈ reached (links x) (links x).length ((tablesOf x).flatMap (blindOf blind)) ↔ BlindColumns blind x i :=
    mem_reached _ _ (List.length_filter_le _ _) (fun _ h => h) (fun _ h => .start h)
  rw [throughout_iff (hidden_iff hr)]
  unfold blinded
  split
  · rename_i he
    have none : ∀ i, ¬ BlindColumns blind x i := by
      intro i h
      unfold BlindColumns at h
      rw [he] at h
      induction h with
      | start h => cases h
      | link _ _ ih => exact ih
    have : mapUnless (fun _ => false) (blindColumn (reached (links x) (links x).length ((tablesOf x).flatMap (blindOf blind)))) x = x := by
      exact mapUnless_id (fun m => ((hidden_iff hr m m).1 (.same fun i _ _ => none i)).symm) x
    rw [this]
  · exact Iff.rfl

/-- 題名: 読む前の書き直しは、答えと、文と、値の意味を持たない列から、1 つに決まり、読み取りの行うものである

変数:
* `blind` — テーブルの、値の意味を持たない列の位置
* `sql` — 解析した文
* `m` — 解析器の答え
* `y` — 書き直したもの -/
theorem anewFrom_iff {blind : String → List Nat} {sql : String} {m y : Msg} :
    AnewFrom blind sql m y ↔ y = blinded blind (mapUnless (fun _ => false) (statedMsg sql false) (withoutSyntax m)) := by
  have e : (Msg.mk m.type (m.fields.filter (·.1 ≠ syntaxField))) = withoutSyntax m := by
    unfold withoutSyntax; congr 1
  unfold AnewFrom
  rw [e]
  constructor
  · rintro ⟨x, h1, h2⟩; rw [(blinded_iff _ _).1 h2, (throughout_iff anew_iff).1 h1]
  · rintro rfl; exact ⟨_, (throughout_iff anew_iff).2 rfl, (blinded_iff _ _).2 rfl⟩

/-! ## An answer says one query -/

/-- 意味: 文 `sql` への解析器の答え `m` が、問い合わせ `q` を言うこと。`m` か、`m` がテーブルを作る文の答えならその中の問い合わせ（`AsksFor`）が、書き直す所のすべてを書き直して（`AnewFrom`）、
公式のノード、項目、列挙の名前で述べたとおりに（`Says`）、`q` を言う。`q` のうち答えの言わない部分は、どれも、その定義が答えの言う部分から作るものである（`Stmt.Written`）。
`vol` は、同じ引数に違う値を返しうる関数。`blind` は、テーブルの、値の意味を持たない列の位置。 -/
def AnswerSays (vol : Option (Fn → Bool)) (blind : String → List Nat) (sql : String) (m : Msg) (q : Stmt) : Prop :=
  ∃ y y', AsksFor m y ∧ AnewFrom blind sql y y' ∧ Says leftOut y' q ∧ q.Written vol

/-- What is written anew keeps a path through fields that are not written anew. -/
theorem AnewFrom.has {blind : String → List Nat} {sql : String} {m y : Msg} (h : AnewFrom blind sql m y) {ps : List String} (hp : ∀ p ∈ ps, p ∉ writtenAnew) (hh : Along ps m) : Along ps y := by
  rw [anewFrom_iff.1 h]
  obtain ⟨t, fs⟩ := m
  exact (Rewritten.more (.more (.here (.beside t fs)) (mapUnless_rewritten statedMsg_rewritten _)) (blinded_rewritten blind _)).has hp hh

/-- 題名: 読めた答えでは、読む前の書き直しは、書き直す所のすべてを書き直したものである

読み取りは、テーブルの名前か、`STRUCT(…)` の中の定数のために断る答えを、書き直さずに断る。

変数:
* `env` — 読み取りが木の外に尋ねること
* `blind` — テーブルの、値の意味を持たない列の位置
* `sql` — 解析した文
* `m` — 解析器の答え
* `q` — 読んだ問い合わせ -/
theorem stated_anew {env : Env} {blind : String → List Nat} {sql : String} {m : Msg} {q : Stmt} (h : read env sql (stated blind sql false m) = .ok q) :
    ∃ y, AnewFrom blind sql m y ∧ stated blind sql false m = .mk y.type (y.fields ++ (m.get? syntaxField).toList.map (syntaxField, ·)) := by
  refine ⟨_, anewFrom_iff.2 rfl, ?_⟩
  have hr := (withReasons_ok.1 h).1
  simp only [List.append_eq_nil_iff, constantReasons] at hr
  by_cases hs : tableReasons sql m = [] ∧ structReasons sql m = []
  · unfold stated; rw [ite_eq_left hs]; rfl
  · have e : stated blind sql false m = m := ite_eq_right hs
    rw [e] at hr
    exact absurd ⟨hr.2.2.2, hr.1.1.2⟩ hs

/-- 題名: 書き直してから問い合わせとして読めた答えは、その問い合わせを言う

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `blind` — テーブルの、値の意味を持たない列の位置
* `m` — 解析器の答え
* `q` — 読んだ問い合わせ -/
theorem stated_says {env : Env} {sql : String} {blind : String → List Nat} {m : Msg} {q : Stmt} (h : read env sql (stated blind sql false (createdQuery m)) = .ok q) :
    AnswerSays env.varies blind sql m q := by
  have hs := read_says h
  obtain ⟨y, hy, e⟩ := stated_anew h
  have hq : Says leftOut y q := by rw [e] at hs; exact says_beside hs
  rcases createdQuery_asks m with ha | ⟨e, ho⟩
  · exact ⟨_, y, ha, hy, hq, read_as_written h⟩
  · refine absurd (hy.has (by decide +kernel) ?_) (says_query hq)
    rw [e]
    obtain ⟨o, hmem, -⟩ := List.any_eq_true.1 ho
    obtain ⟨m', hm', hh⟩ := has_of_folded hmem
    cases List.mem_singleton.1 hm'
    have : Along (createdPath ++ ["parent"]) (undecorated m) := has_mapAt (qs := []) (by simpa using Along.start (qs := ["option_list"]) (by simpa using hh))
    exact Along.start (qs := createdPath.drop 2 ++ ["parent"]) this

theorem Under.only : ∀ {ps : List String} {m c c' : Msg}, Under ps m c → Under ps m c' → c = c'
  | _, _, _, _, .here _, .here _ => rfl
  | _, _, _, _, .field h1 _ h2, .field h1' _ h2' => by
    rw [h1] at h1'
    cases h1'
    exact h2.only h2'

theorem Under.along : ∀ {ps qs : List String} {m c : Msg}, Under (ps ++ qs) m c → Along ps m
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, _, .field h1 _ h2 => ⟨_, (List.mem_filter.1 (h1 ▸ List.mem_cons_self)).1, rfl, _, .head _, h2.along⟩

/-- 題名: 1 つの答えの言う問い合わせは、1 つしか無い

読む前に書き直す所のある答えでも、テーブルを作る文の答えでも成り立つ。

変数:
* `vol` — 同じ引数に違う値を返しうる関数
* `blind` — テーブルの、値の意味を持たない列の位置
* `sql` — 解析した文
* `m` — 解析器の答え
* `q` — 答えの言う問い合わせ
* `q'` — 答えの言う、もう 1 つの問い合わせ -/
theorem answer_unique {vol : Option (Fn → Bool)} {blind : String → List Nat} {sql : String} {m : Msg} {q q' : Stmt} (h : AnswerSays vol blind sql m q) (h' : AnswerSays vol blind sql m q') :
    q = q' := by
  obtain ⟨y, z, ha, hz, hs, hw⟩ := h
  obtain ⟨y', z', ha', hz', hs', hw'⟩ := h'
  have created {y z : Msg} {q : Stmt} {t : String} {fs : List (String × List Val)} (hz : AnewFrom blind sql y z) (hs : Says leftOut z q) (e : y = m)
      (hu : Under ["resolved_statement", "resolved_create_statement_node", "resolved_create_table_stmt_base_node", "resolved_create_table_as_select_stmt_base_node",
        "resolved_create_table_as_select_stmt_node", "parent"] m (.mk t fs)) : False := by
    subst e
    exact says_query hs (hz.has (by decide +kernel) (hu.along (ps := ["resolved_statement", "resolved_create_statement_node"])))
  have e : z = z' := by
    have he : withoutSyntax y = withoutSyntax y' := by
      rcases ha with rfl | ⟨ht, t, fs, hu, -, -, hf⟩ <;> rcases ha' with e | ⟨ht', t', fs', hu', -, -, hf'⟩
      · rw [e]
      · exact (created hz hs rfl hu').elim
      · exact (created hz' hs' e hu).elim
      · cases hu.only hu'
        have (y : Msg) : withoutSyntax y = .mk y.type (y.fields.filter (fun f => f.1 ≠ syntaxField)) := by unfold withoutSyntax; congr 1
        rw [this y, this y', ht, ht', hf, hf']
    rw [anewFrom_iff.1 hz, anewFrom_iff.1 hz', he]
  subst e
  exact says_unique hs hs' hw hw'

/-- 題名: 答えの言う問い合わせは、読み取りがその答えから読むものだけである

変数:
* `env` — 読み取りが木の外に尋ねること
* `blind` — テーブルの、値の意味を持たない列の位置
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ問い合わせ
* `q` — 答えの言う問い合わせ -/
theorem answer_only {env : Env} {blind : String → List Nat} {sql : String} {m : Msg} {s q : Stmt} (h : read env sql (stated blind sql false (createdQuery m)) = .ok s)
    (hq : AnswerSays env.varies blind sql m q) : q = s := answer_unique hq (stated_says h)

end Flowtract.GoogleSql.Tree

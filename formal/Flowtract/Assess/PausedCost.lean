import Flowtract.Assess.Paused
import Std.Data.String.ToNat

/-!
# Flowtract.Assess.PausedCost — every answer of a script is read once, however many rounds it takes

The functions of `Flowtract.Assess.Paused` hand on the list of the answers they decoded (`ReadAnswer`), over all rounds of a script. The size of what was read is a
property of that list, so nothing has to be counted beside the computation:

* `Rounds.read_once`: no answer stands in the list twice, and each is one that was given;
* `Stopped.next_keeps`: the list keeps what earlier rounds read, so that it counts all of them;
* `Rounds.read_size`: the bytes read in all rounds together are at most the bytes of the answers given. Reading from the first statement in every round would break this.
* `Rounds.read_whole`: when the script ends, the list is what one reading of `Translate.Desk.jobs`, the function `Translate.step` runs, takes from the answers.
* `Place.next_open` and `tail_unread`: where a script stops, the requests of the statements that can be asked for together are collected without any answer.

**From the operation to these theorems.** `flowtract translate`, `verify`, `instruct` and `assess` ask the analyzer in one conversation: `Session.next`, `round`, `advance`,
`Paused.next`, `Stopped.next`, `Place.stop`. `Translate.step` itself keeps nothing between two calls; the conversation runs it once, with all answers.

**What is not said here.** How often a node is read as a whole (when one of its scripts ends or is refused, and in `Translate.step`); time; the size of the requests; the search for
an answer by its name; that a waiting script is in fact gone on from (`advance` does it by its definition); the way in rounds, in which every call of `Translate.step` reads the scripts from the first statement.
-/

namespace Flowtract.Assess

open Flowtract.GoogleSql.Tree (Scope)
open Flowtract.Translate

/-! ## The names of the requests of a script -/

private theorem digits (n : Nat) : ∀ c ∈ (toString n).toList, c ≠ ':' := by
  intro c hc e
  have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) (by rwa [Nat.toString_eq_repr, Nat.toList_repr] at hc)
  subst e
  exact absurd this (by decide)

private theorem toString_inj {a b : Nat} (h : (toString a).toList = (toString b).toList) : a = b :=
  Nat.repr_injective (by simpa only [Nat.toString_eq_repr] using String.toList_inj.1 h)

private theorem colon_split : ∀ {a b s t : List Char}, (∀ c ∈ a, c ≠ ':') → (∀ c ∈ b, c ≠ ':') → a ++ ':' :: s = b ++ ':' :: t → a = b ∧ s = t
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: _, _, _, _, hb, h => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd h.1.symm (hb c (by simp))
  | c :: _, [], _, _, ha, _, h => by simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd h.1 (ha c (by simp))
  | c :: a, d :: b, _, _, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := colon_split (fun c h => ha c (by simp [h])) (fun c h => hb c (by simp [h])) h.2
    exact ⟨by rw [h.1, h1], h2⟩

/-- 意味: スクリプトの要求の名前。`o` が「なし」なら `j` 番目のジョブの構文木、`k` ならその `k` 番目の文。 -/
def scriptId (node path : String) (j : Nat) : Option Nat → String
  | none => parseId node path j
  | some k => statementId node path j k

theorem scriptId_inj {node path : String} {j j' : Nat} {o o' : Option Nat} (h : scriptId node path j o = scriptId node path j' o') : j = j' ∧ o = o' := by
  have h := congrArg String.toList h
  cases o <;> cases o' <;> simp only [scriptId, parseId, statementId, String.toList_append, List.append_assoc] at h
  · simp only [List.append_cancel_left_eq] at h
    exact ⟨toString_inj h, rfl⟩
  · simp at h
  · simp at h
  · simp only [List.append_cancel_left_eq] at h
    obtain ⟨h1, h2⟩ := colon_split (digits _) (digits _) h
    exact ⟨toString_inj h1, congrArg some (toString_inj h2)⟩

theorem encodeRequest_id {ds id entry m r} (h : encodeRequest ds id entry m = .ok r) : r.id = id := by
  unfold encodeRequest at h
  split at h
  · cases h; rfl
  · unfold stopFailed at h; cases h

theorem parse_id {t : Desk} {j : Nat} {text : String} {r : Translate.Request} (h : t.parse j text = .ok r) : r.id = scriptId t.node t.path j none := encodeRequest_id h

private theorem stopAsk_ne {α : Type} {n : String} {l : List AskRefusal} {a : α} : stopAsk n l ≠ (.ok a : M α) := by
  unfold stopAsk stopUnsupported stopInput
  dsimp only
  repeat' split
  all_goals nofun

theorem statement_id {t : Desk} {j k : Nat} {s : Scope} {it} {r : Translate.Request} (h : t.statement j k s it = .ok r) : r.id = scriptId t.node t.path j (some k) := by
  unfold Desk.statement at h
  dsimp only at h
  repeat' split at h
  all_goals first | exact encodeRequest_id h | (unfold stopUnsupported at h; cases h) | exact absurd h stopAsk_ne

/-! ## What was read -/

/-- 意味: 名前 `id` の答えが、`rs` の中に、内容 `b` で在ること。 -/
def Given (rs : List Response) (x : ReadAnswer) : Prop := rs.find? (·.id == x.1) = some ⟨x.1, .answer 0 x.2⟩

theorem answerOf_given {ds rs node r say m payload} (h : answerOf ds rs node r say = .ok (some (m, payload))) : Given rs (r.id, payload) := by
  unfold answerOf at h
  split at h
  · cases h
  · rename_i resp hf
    have hi : resp.id = r.id := by simpa using List.find?_some hf
    obtain ⟨id, reply⟩ := resp
    subst hi
    split at h
    · cases h
    · rename_i hr
      split at h
      · cases h; have hr : reply = _ := hr; subst hr; exact hf
      · split at h <;> cases h
    · cases h
    · split at h <;> cases h
    all_goals first | cases h | (split at h <;> first | cases h | (split at h <;> cases h))

theorem answerOf_unread {ds rs node r say} (h : answerOf ds rs node r say = .ok none) : rs.find? (·.id == r.id) = none :=
  List.find?_eq_none.2 fun a ha => by simpa using answerOf_none h a ha

/-- 意味: `(j, o)` が、`(j', k')` より前の要求であること。どのジョブでも、構文木（`o` が「なし」）が文より前にある。 -/
def Before (j k : Nat) (j' : Nat) (o : Option Nat) : Prop := j' < j ∨ j' = j ∧ ∀ k', o = some k' → k' < k

/-- 意味: `read` が、`rs` にある答えだけを、どれも 1 回だけ持ち、そのどれもが、`j` 番目のジョブの構文木とその初めの `k` 文か、それより前のジョブのものであること。 -/
structure ReadBefore (node path : String) (rs : List Response) (j k : Nat) (read : List ReadAnswer) : Prop where
  given : ∀ x ∈ read, Given rs x
  nodup : (read.map (·.1)).Nodup
  before : ∀ x ∈ read, ∃ j' o, x.1 = scriptId node path j' o ∧ Before j k j' o

theorem ReadBefore.add {node path rs j k read j' k' o b} (h : ReadBefore node path rs j k read) (hg : Given rs (scriptId node path j' o, b)) (hn : ¬ Before j k j' o)
    (hb : Before j' k' j' o) (hm : ∀ i o, Before j k i o → Before j' k' i o) : ReadBefore node path rs j' k' ((scriptId node path j' o, b) :: read) where
  given := List.forall_mem_cons.2 ⟨hg, h.given⟩
  nodup := by
    refine List.nodup_cons.2 ⟨fun hx => ?_, h.nodup⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hx
    obtain ⟨i, p, e', hp⟩ := h.before x hx
    obtain ⟨rfl, rfl⟩ := scriptId_inj (e.symm.trans e')
    exact hn hp
  before := List.forall_mem_cons.2 ⟨⟨j', o, rfl, hb⟩, fun x hx => let ⟨i, p, e, hp⟩ := h.before x hx; ⟨i, p, e, hm i p hp⟩⟩

/-- 意味: `read` が、`rs` にある答えだけを、どれも 1 回だけ持つこと。 -/
def ReadOnce (rs : List Response) (read : List ReadAnswer) : Prop := (∀ x ∈ read, Given rs x) ∧ (read.map (·.1)).Nodup

theorem stopItems_once {t : Desk} {j : Nat} {texts : List String} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {read : List ReadAnswer},
    ReadBefore t.node t.path t.responses j k read → ∃ k', ReadBefore t.node t.path t.responses j k' (stopItems t j texts k s its read).2
  | [], k, s, read, h => ⟨k, h⟩
  | it :: its, k, s, read, h => by
    unfold stopItems
    split
    · rename_i m payload ha
      obtain ⟨r, h1, h2⟩ := bind_ok ha
      have hg := answerOf_given h2
      rw [statement_id h1] at hg
      have h' : ReadBefore t.node t.path t.responses j (k + 1) ((scriptId t.node t.path j (some k), payload) :: read) :=
        h.add hg (by simp [Before]) (.inr ⟨rfl, fun _ e => by cases e; omega⟩) fun i o hb => hb.imp id fun hb => ⟨hb.1, fun k' e => by have := hb.2 k' e; omega⟩
      split
      · exact stopItems_once h'
      · exact ⟨_, h'⟩
    · split <;> exact ⟨k, h⟩
    · exact ⟨k, h⟩

theorem stopJobs_once {t : Desk} : ∀ {texts : List String} {j : Nat} {s : Scope} {read : List ReadAnswer},
    (∃ i k, ReadBefore t.node t.path t.responses i k read ∧ i < j) ∨ read = [] → ReadOnce t.responses (stopJobs t j s texts read).2
  | [], j, s, read, h => h.elim (fun ⟨_, _, h, _⟩ => ⟨h.given, h.nodup⟩) fun h => by subst h; simp [stopJobs, ReadOnce]
  | text :: texts, j, s, read, h => by
    have h0 : ReadOnce t.responses read := h.elim (fun ⟨_, _, h, _⟩ => ⟨h.given, h.nodup⟩) fun h => by subst h; simp [ReadOnce]
    unfold stopJobs
    split
    · exact h0
    · rename_i r h1
      split
      · rename_i m payload h2
        have hg := answerOf_given h2
        rw [parse_id h1] at hg
        have h' : ReadBefore t.node t.path t.responses j 0 ((scriptId t.node t.path j none, payload) :: read) := by
          rcases h with ⟨i, k, h, hi⟩ | rfl
          · exact h.add hg (by rintro (h | h) <;> omega) (.inr ⟨rfl, nofun⟩) fun i' o hb => .inl (by rcases hb with hb | hb <;> omega)
          · exact ⟨by simpa using hg, by simp, by simpa using ⟨j, none, rfl, .inr ⟨rfl, nofun⟩⟩⟩
        split
        · exact ⟨h'.given, h'.nodup⟩
        · rename_i its _
          obtain ⟨k', h''⟩ := stopItems_once (texts := texts) (its := its) (s := s) h'
          change ReadBefore _ _ _ _ _ (stopItems t j texts 0 s its ((parseId t.node t.path j, payload) :: read)).2 at h''
          split
          · rename_i e; rw [e] at h''; exact ⟨h''.given, h''.nodup⟩
          · rename_i e; rw [e] at h''; exact stopJobs_once (.inl ⟨j, k', h'', by omega⟩)
      · exact h0
      · exact h0

/-- 意味: 答え 1 つの大きさ（バイト）。 -/
def replyBytes : Reply → Nat
  | .answer _ payload => payload.size
  | .trap _ => 0

/-- 意味: 答えの大きさの合計（バイト）。 -/
def givenBytes (rs : List Response) : Nat := (rs.map fun r => replyBytes r.reply).sum

/-- 意味: 読んだ答えの大きさの合計（バイト）。同じ答えを 2 回読めば、2 回数える。 -/
def readBytes (read : List ReadAnswer) : Nat := (read.map fun x => x.2.size).sum

private theorem bytes_le : ∀ {read : List ReadAnswer} {rs : List Response}, (∀ x ∈ read, (⟨x.1, .answer 0 x.2⟩ : Response) ∈ rs) → (read.map (·.1)).Nodup →
    readBytes read ≤ givenBytes rs
  | [], rs, _, _ => by simp [readBytes]
  | x :: read, rs, h, hn => by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (h x (by simp))
    obtain ⟨hx, hn⟩ := List.nodup_cons.1 hn
    have := bytes_le (read := read) (rs := a ++ b) (fun y hy => by
      have hy' := h y (by simp [hy])
      simp only [List.mem_append, List.mem_cons] at hy' ⊢
      rcases hy' with hy' | hy' | hy'
      · exact .inl hy'
      · exact absurd (List.mem_map.2 ⟨y, hy, congrArg Response.id hy'⟩) hx
      · exact .inr hy') hn
    simp only [readBytes, givenBytes, List.map_append, List.map_cons, List.sum_append, List.sum_cons, replyBytes] at this ⊢
    omega

theorem ReadOnce.bytes {rs : List Response} {read : List ReadAnswer} (h : ReadOnce rs read) : readBytes read ≤ givenBytes rs :=
  bytes_le (fun x hx => List.mem_of_find?_eq_some (h.1 x hx)) h.2

/-! ## All rounds of a script -/

/-- 意味: スクリプトの読み取りの段の列。`t` の答えを `rs` に代えたもので最初に読んで止まり（`first`）、増えた答えで読み進めてまた止まる（`next`）。`x` は、最後の段で止まった
もの、`l` は、そこで要る要求。 -/
inductive Rounds (t : Desk) (s : Scope) (texts : List String) : List Response → Stopped → List Translate.Request → Prop
  | first {rs p l read} : stopJobs { t with responses := rs } 0 s texts [] = (some (p, l), read) → Rounds t s texts rs ⟨t.path, p, read⟩ l
  | next {rs rs' x x' l l'} : Rounds t s texts rs x l → More rs rs' → x.next { t with responses := rs' } = some (x', l') → Rounds t s texts rs' x' l'

theorem Rounds.eq_first {t : Desk} {s texts rs x l} (h : Rounds t s texts rs x l) : stopJobs { t with responses := rs } 0 s texts [] = (some (x.place, l), x.read) := by
  induction h with
  | first h => exact h
  | next _ hm h ih =>
    rw [stopJobs_resume (t := { t with responses := _ }) hm ih]
    unfold Stopped.next at h
    split at h
    · rename_i e; cases h; exact e
    · cases h

/-- 題名: スクリプトの読み取りが何段にわたっても、どの答えも、多くても 1 回しか読まれない

**Every answer of a script is read once**, in all rounds together.

変数:
* `t` — スクリプトの読み取りに渡すもの
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `rs` — 最後の段で渡された答え
* `x` — 最後の段で止まったもの
* `l` — そこで要る要求 -/
theorem Rounds.read_once {t : Desk} {s texts rs x l} (h : Rounds t s texts rs x l) : ReadOnce rs x.read := by
  have := stopJobs_once (t := { t with responses := rs }) (texts := texts) (j := 0) (s := s) (.inr rfl)
  rwa [h.eq_first] at this

/-- 題名: スクリプトの読み取りが何段にわたっても、すべての段で読んだ答えの大きさの合計は、渡された答えの大きさの合計を超えない

**The answers read in all rounds together are no larger than the answers given**: the work grows with the answers, not with the square of their number.

変数:
* `t` — スクリプトの読み取りに渡すもの
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `rs` — 最後の段で渡された答え
* `x` — 最後の段で止まったもの
* `l` — そこで要る要求

述べていないこと: 時間、要求の大きさ、答えを名前で探す手間、ノードを全体として読み直す回数。 -/
theorem Rounds.read_size {t : Desk} {s texts rs x l} (h : Rounds t s texts rs x l) : readBytes x.read ≤ givenBytes rs := h.read_once.bytes

/-- 題名: 止まったスクリプトを読み進める 1 段も、その段までに読んだものに、新しく読んだものを加えるだけで、合わせて渡された答えの大きさを超えない

The last round, in which the script ends or is refused, is within the bound too.

変数:
* `t` — スクリプトの読み取りに渡すもの
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `rs`、`rs'` — 前の段と、この段で渡された答え
* `x` — 前の段で止まったもの
* `l` — そこで要った要求 -/
theorem Rounds.stop_size {t : Desk} {s texts rs rs' x l} (h : Rounds t s texts rs x l) (hm : More rs rs') :
    readBytes (x.place.stop { t with responses := rs' } x.read).2 ≤ givenBytes rs' := by
  have := stopJobs_once (t := { t with responses := rs' }) (texts := texts) (j := 0) (s := s) (.inr rfl)
  rw [stopJobs_resume (t := { t with responses := rs }) hm h.eq_first] at this
  exact this.bytes

theorem stopItems_keeps {t : Desk} {j : Nat} {texts : List String} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {read : List ReadAnswer},
    read <:+ (stopItems t j texts k s its read).2
  | [], _, _, _ => List.suffix_refl _
  | it :: its, k, s, read => by
    unfold stopItems
    split
    · split
      · exact (List.suffix_cons _ _).trans stopItems_keeps
      · exact List.suffix_cons _ _
    · split <;> exact List.suffix_refl _
    · exact List.suffix_refl _

theorem stopJobs_keeps {t : Desk} : ∀ {texts : List String} {j : Nat} {s : Scope} {read : List ReadAnswer}, read <:+ (stopJobs t j s texts read).2
  | [], _, _, _ => List.suffix_refl _
  | text :: texts, j, s, read => by
    unfold stopJobs
    split
    · exact List.suffix_refl _
    · split
      · rename_i payload _
        split
        · exact List.suffix_cons _ _
        · rename_i its _
          have h := (List.suffix_cons (parseId t.node t.path j, payload) read).trans (stopItems_keeps (t := t) (j := j) (texts := texts) (its := its) (k := 0) (s := s))
          split
          · rename_i e; rw [e] at h; exact h
          · rename_i e; rw [e] at h; exact h.trans stopJobs_keeps
      · exact List.suffix_refl _
      · exact List.suffix_refl _

/-- 題名: 読んだ答えの一覧は、段を重ねても、前の段までの分を失わない

The list counts all rounds, not only the last one: a round adds to it and drops nothing.

変数:
* `t` — スクリプトの読み取りに渡すもの
* `x`、`x'` — 前の段と、この段で止まったもの
* `l` — そこで要る要求 -/
theorem Stopped.next_keeps {t : Desk} {x x' : Stopped} {l : List Translate.Request} (h : x.next t = some (x', l)) : x.read <:+ x'.read := by
  have hs : x.read <:+ (x.place.stop t x.read).2 := by
    unfold Place.stop
    split
    · exact stopJobs_keeps
    · rename_i j k s its texts _
      have := stopItems_keeps (t := t) (j := j) (texts := texts) (its := its) (k := k) (s := s) (read := x.read)
      split
      · rename_i e; rw [e] at this; exact this
      · rename_i e; rw [e] at this; exact this.trans stopJobs_keeps
  unfold Stopped.next at h
  split at h
  · rename_i e; cases h; rw [e] at hs; exact hs
  · cases h

/-! ## One reading of the whole script -/

theorem items_exchanges {t : Desk} {j : Nat} {texts : List String} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {read cs s' ex},
    t.items j k s its [] = .ok (.read cs s' ex) → stopItems t j texts k s its read = (.inr s', (ex.map fun e => (e.1.id, e.2.1)).reverse ++ read)
  | [], k, s, read, cs, s', ex, h => by simp only [Desk.items, List.isEmpty_nil, ite_true] at h; cases h; rfl
  | it :: its, k, s, read, cs, s', ex, h => by
    have h := h
    simp only [Desk.items] at h
    obtain ⟨r, h1, h⟩ := bind_ok h
    obtain ⟨a, h2, h⟩ := bind_ok h
    split at h
    · split at h
      · cases h
      · have := (Desk.items_ok h).1; simp at this
    · split at h
      · exact absurd h stopReasons_ne
      · rename_i h3
        obtain ⟨b, h4, h⟩ := bind_ok h
        split at h
        · cases h
        · cases h
          unfold stopItems
          have h2' : (t.statement j k s it).bind (answerOf t.ds t.responses t.node ·) = _ := bind_ok_iff.2 ⟨r, h1, Desk.answer_ok.1 h2⟩
          simp only [h2', h3, items_exchanges h4, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, statement_id h1]
          rfl

theorem jobs_exchanges {t : Desk} : ∀ {texts : List String} {j : Nat} {s : Scope} {read cs s' ex},
    t.jobs j s texts = .ok (.read cs s' ex) → stopJobs t j s texts read = (none, (ex.map fun e => (e.1.id, e.2.1)).reverse ++ read)
  | [], j, s, read, cs, s', ex, h => by simp only [Desk.jobs] at h; cases h; rfl
  | text :: texts, j, s, read, cs, s', ex, h => by
    simp only [Desk.jobs] at h
    obtain ⟨r, h1, h⟩ := bind_ok h
    obtain ⟨a, h2, h⟩ := bind_ok h
    split at h
    · cases h
    · split at h
      · exact absurd h stopReasons_ne
      · rename_i h3
        obtain ⟨b, h4, h⟩ := bind_ok h
        split at h
        · cases h
        · obtain ⟨c, h5, h⟩ := bind_ok h
          split at h
          · cases h
          · cases h
            unfold stopJobs
            simp only [h1, h2, h3, items_exchanges h4, jobs_exchanges h5, List.map_cons, List.map_append, List.cons_append, List.reverse_cons, List.reverse_append,
              List.append_assoc, parse_id h1]
            rfl

/-- 題名: スクリプトを最初から最後まで 1 回読むと、どの答えも多くても 1 回しか読まれず、その大きさの合計は、渡された答えの大きさの合計を超えない

**One reading of a script by the function that `Translate.step` runs** takes every answer at most once.

変数:
* `t` — スクリプトの読み取りに渡すもの
* `texts` — ジョブの文字列
* `s`、`s'` — 最初の文の前と、最後の文の後に見えるもの
* `cs` — 読んだ文
* `ex` — 読んだ答え -/
theorem jobs_size {t : Desk} {texts s cs s' ex} (h : t.jobs 0 s texts = .ok (.read cs s' ex)) : (ex.map fun e => e.2.1.size).sum ≤ givenBytes t.responses := by
  have := (stopJobs_once (t := t) (texts := texts) (j := 0) (s := s) (.inr rfl)).bytes
  rw [jobs_exchanges (read := []) h] at this
  simpa [readBytes, List.map_reverse, List.sum_reverse, Function.comp_def] using this

/-- 題名: 段を重ねて最後まで読んだスクリプトの、すべての段で読んだ答えは、最初から 1 回で読んだときに読む答えと同じである

変数:
* `t` — スクリプトの読み取りに渡すもの
* `texts` — ジョブの文字列
* `s`、`s'` — 最初の文の前と、最後の文の後に見えるもの
* `rs`、`rs'` — 前の段と、最後の段で渡された答え
* `x` — 前の段で止まったもの
* `l` — そこで要った要求
* `cs` — 読んだ文
* `ex` — 1 回で読んだときに読む答え -/
theorem Rounds.read_whole {t : Desk} {s texts rs rs' x l cs s' ex} (h : Rounds t s texts rs x l) (hm : More rs rs')
    (hj : Desk.jobs { t with responses := rs' } 0 s texts = .ok (.read cs s' ex)) :
    x.place.stop { t with responses := rs' } x.read = (none, (ex.map fun e => (e.1.id, e.2.1)).reverse) := by
  rw [← stopJobs_resume (t := { t with responses := rs }) hm h.eq_first, jobs_exchanges hj, List.append_nil]

/-! ## Where a script stops -/

/-- 意味: 止まった場所か、それより後の要求であること。 -/
def Place.Ahead : Place → Nat → Option Nat → Prop
  | .job j _ _, j', _ => j ≤ j'
  | .item j k _ _ _, j', o => j < j' ∨ j' = j ∧ ∃ k', o = some k' ∧ k ≤ k'

/-- 意味: 止まった場所で最初に要る要求。 -/
def Place.first : Place → Nat × Option Nat
  | .job j _ _ => (j, none)
  | .item j k _ _ _ => (j, some k)

/-- 意味: 止まった場所の要求にも、それより後の要求にも、答えがまだ無いこと。 -/
def Place.Open (node path : String) (rs : List Response) (p : Place) : Prop := ∀ j o, p.Ahead j o → rs.find? (·.id == scriptId node path j o) = none

/-- 意味: 1 段の答え。`rs'` は、`rs` の答えと、要求 `l` のすべてへの答えを持ち、ほかの答えを持たない。 -/
structure Replied (rs : List Response) (l : List Translate.Request) (rs' : List Response) : Prop where
  more : More rs rs'
  all : ∀ r ∈ l, rs'.find? (·.id == r.id) ≠ none
  only : ∀ id, rs'.find? (·.id == id) ≠ none → rs.find? (·.id == id) ≠ none ∨ ∃ r ∈ l, r.id = id

theorem stopItems_ahead {t : Desk} {j : Nat} {texts : List String} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {read p l read'},
    stopItems t j texts k s its read = (.inl (some (p, l)), read') →
      ∃ k' s' it its', p = .item j k' s' (it :: its') texts ∧ k ≤ k' ∧ t.responses.find? (·.id == scriptId t.node t.path j (some k')) = none ∧
        t.items j k' s' (it :: its') [] = .ok (.wait l)
  | [], k, s, read, p, l, read', h => by simp [stopItems] at h
  | it :: its, k, s, read, p, l, read', h => by
    unfold stopItems at h
    split at h
    · split at h
      · obtain ⟨k', s', it', its', h1, h2, h3⟩ := stopItems_ahead h
        exact ⟨k', s', it', its', h1, by omega, h3⟩
      · cases h
    · rename_i ha
      obtain ⟨r, h1, h2⟩ := bind_ok ha
      split at h
      · rename_i hw
        cases h
        exact ⟨k, s, it, its, rfl, Nat.le_refl _, statement_id h1 ▸ answerOf_unread h2, hw⟩
      · cases h
    · cases h

/-- 意味: 止まった場所 `p` で要る要求が `l` であること。 -/
def Place.Asks (t : Desk) : Place → List Translate.Request → Prop
  | .job j _ _, l => ∃ r, l = [r] ∧ r.id = scriptId t.node t.path j none
  | .item j k s its _, l => t.items j k s its [] = .ok (.wait l) ∧ its ≠ []

theorem stopJobs_ahead {t : Desk} : ∀ {texts : List String} {j : Nat} {s : Scope} {read p l read'}, stopJobs t j s texts read = (some (p, l), read') →
    (∀ j' o, p.Ahead j' o → j ≤ j') ∧ t.responses.find? (·.id == scriptId t.node t.path p.first.1 p.first.2) = none ∧ p.Asks t l
  | [], j, s, read, p, l, read', h => by simp [stopJobs] at h
  | text :: texts, j, s, read, p, l, read', h => by
    unfold stopJobs at h
    split at h
    · cases h
    · rename_i r h1
      split at h
      · split at h
        · cases h
        · split at h
          · rename_i e
            cases h
            obtain ⟨k', s', it, its', rfl, -, h2, h3⟩ := stopItems_ahead e
            exact ⟨fun j' o h => by rcases h with h | h <;> omega, h2, h3, nofun⟩
          · obtain ⟨h2, h3⟩ := stopJobs_ahead h
            exact ⟨fun j' o h => by have := h2 j' o h; omega, h3⟩
      · rename_i h2
        cases h
        exact ⟨fun _ _ h => h, parse_id h1 ▸ answerOf_unread h2, r, rfl, parse_id h1⟩
      · cases h

theorem Place.stop_ahead {t : Desk} {p p' : Place} {read l read'} (h : p.stop t read = (some (p', l), read')) :
    (∀ j o, p'.Ahead j o → p.Ahead j o) ∧ t.responses.find? (·.id == scriptId t.node t.path p'.first.1 p'.first.2) = none ∧ p'.Asks t l := by
  cases p with
  | job j s texts => exact stopJobs_ahead h
  | item j k s its texts =>
    unfold Place.stop at h
    dsimp only at h
    split at h
    · rename_i e
      cases h
      obtain ⟨k', s', it, its', rfl, h1, h2, h3⟩ := stopItems_ahead e
      exact ⟨fun j' o h => h.imp id fun ⟨e, i, e', hi⟩ => ⟨e, i, e', by omega⟩, h2, h3, nofun⟩
    · obtain ⟨h1, h2⟩ := stopJobs_ahead h
      exact ⟨fun j' o h => .inl (h1 j' o h), h2⟩

/-- 補助定理: 後の文に答えが無ければ、まとめて求める要求は、続いた番号の文のものである。 -/
theorem items_batch {t : Desk} {j : Nat} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {needed l : List Translate.Request},
    (∀ k', k ≤ k' → t.responses.find? (·.id == scriptId t.node t.path j (some k')) = none) → t.items j k s its needed = .ok (.wait l) →
      ∃ n, l.map (·.id) = needed.map (·.id) ++ (List.range' k n).map fun i => scriptId t.node t.path j (some i)
  | [], k, s, needed, l, _, h => by
    simp only [Desk.items] at h
    split at h
    · cases h
    · cases h; exact ⟨0, by simp⟩
  | it :: its, k, s, needed, l, ho, h => by
    simp only [Desk.items] at h
    obtain ⟨r, h1, h⟩ := bind_ok h
    obtain ⟨a, h2, h⟩ := bind_ok h
    split at h
    · split at h
      · cases h; exact ⟨1, by simp [statement_id h1]⟩
      · obtain ⟨n, e⟩ := items_batch (fun k' hk => ho k' (by omega)) h
        exact ⟨n + 1, by rw [e]; simp [statement_id h1, List.range'_succ]⟩
    · have := answerOf_given (Desk.answer_ok.1 h2)
      rw [Given, statement_id h1, ho k (Nat.le_refl _)] at this
      cases this

/-- 題名: 求めた要求のすべてに答えが来るなら、スクリプトがまた止まる場所の後にも、答えはまだ無い

**A script never has an answer behind the place where it stops**, if every round answers all that was asked, and nothing else. The shell does so; that is trusted, not proved here.

変数:
* `t` — スクリプトの読み取りに渡すもの
* `rs`、`rs'` — 前の段と、この段で渡された答え
* `p`、`p'` — 前の段と、この段で止まった場所
* `l`、`l'` — そこで要る要求
* `read`、`read'` — 前の段までと、この段までに読んだ答え -/
theorem Place.next_open {t : Desk} {rs rs' : List Response} {p p' : Place} {l l' : List Translate.Request} {read read' : List ReadAnswer} (ha : p.Asks { t with responses := rs } l) (ho : p.Open t.node t.path rs) (hr : Replied rs l rs')
    (h : p.stop { t with responses := rs' } read = (some (p', l'), read')) : p'.Open t.node t.path rs' := by
  obtain ⟨h1, h2, -⟩ := Place.stop_ahead h
  intro j o hp
  refine Classical.byContradiction fun hc => ?_
  rcases hr.only _ hc with hc | ⟨r, hrl, he⟩
  · exact hc (ho j o (h1 j o hp))
  · cases p with
    | job i s texts =>
      obtain ⟨q, rfl, hq⟩ := ha
      cases List.mem_singleton.1 hrl
      obtain ⟨rfl, rfl⟩ := scriptId_inj (hq.symm.trans he)
      cases p' with
      | job i' s' texts' =>
        have : i ≤ i' := h1 i' none (Nat.le_refl i')
        have hp : i' ≤ i := hp
        cases Nat.le_antisymm this hp
        exact hc h2
      | item i' k' s' its' texts' =>
        rcases hp with hp | ⟨-, _, hp, -⟩
        · have : i ≤ i' := h1 i' (some k') (.inr ⟨rfl, k', rfl, Nat.le_refl _⟩)
          omega
        · cases hp
    | item i k s its texts =>
      obtain ⟨n, hn⟩ := items_batch (fun k' hk => ho i (some k') (.inr ⟨rfl, k', rfl, hk⟩)) ha.1
      have mem {q : Nat} (h1 : k ≤ q) (h2 : q < k + n) : rs'.find? (·.id == scriptId t.node t.path i (some q)) ≠ none := by
        have : scriptId t.node t.path i (some q) ∈ l.map (·.id) := by
          rw [hn]; exact List.mem_append_right _ (List.mem_map.2 ⟨q, List.mem_range'_1.2 ⟨h1, h2⟩, rfl⟩)
        obtain ⟨r, hr', e⟩ := List.mem_map.1 this
        exact e ▸ hr.all r hr'
      have hm : r.id ∈ l.map (·.id) := List.mem_map.2 ⟨r, hrl, rfl⟩
      rw [hn] at hm
      simp only [List.map_nil, List.nil_append] at hm
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
      obtain ⟨hq1, hq2⟩ := List.mem_range'_1.1 hq
      obtain ⟨rfl, rfl⟩ := scriptId_inj (e.trans he)
      cases p' with
      | job i' s' texts' =>
        have hp : i' ≤ i := hp
        rcases h1 i' none (Nat.le_refl i') with h | ⟨-, _, h, -⟩
        · omega
        · cases h
      | item i' k' s' its' texts' =>
        have hi := h1 i' (some k') (.inr ⟨rfl, k', rfl, Nat.le_refl _⟩)
        rcases hp with hp | ⟨rfl, q', e', hk⟩
        · rcases hi with hi | ⟨hi, -⟩ <;> omega
        · cases e'
          rcases hi with hi | ⟨-, _, e', hk'⟩
          · omega
          · cases e'
            exact mem hk' (by omega) h2

/-- 題名: 止まった場所の後に答えがまだ無ければ、まとめて求める要求は、答えを 1 つも見ずに集めたものと同じである

**Collecting the requests of a stop reads no answer.**

変数:
* `t` — スクリプトの読み取りに渡すもの
* `j` — ジョブの番号
* `its` — 残りの文
* `k` — その最初の文の番号
* `s` — その文の前に見えるもの
* `needed` — それまでに集めた要求 -/
theorem tail_unread {t : Desk} {j : Nat} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {needed : List Translate.Request},
    (∀ k', k ≤ k' → t.responses.find? (·.id == scriptId t.node t.path j (some k')) = none) →
      t.items j k s its needed = Desk.items { t with responses := [] } j k s its needed
  | [], k, s, needed, _ => rfl
  | it :: its, k, s, needed, h => by
    unfold Desk.items
    change _ = (t.statement j k s it >>= _)
    cases h1 : t.statement j k s it with
    | error e => rfl
    | ok r =>
      have none_ (t : Desk) (h : t.responses.find? (·.id == r.id) = none) : t.answer it r = .ok none := by
        simp only [Desk.answer, answerOf, h, Option.map_none]
      have e1 := none_ t (statement_id h1 ▸ h k (Nat.le_refl _))
      have e2 := none_ { t with responses := [] } rfl
      simp only [bind, Except.bind, e1, e2, tail_unread (its := its) (k := k + 1) (s := s) fun k' hk => h k' (by omega)]

end Flowtract.Assess

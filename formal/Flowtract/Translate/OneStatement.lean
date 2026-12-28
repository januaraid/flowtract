import Flowtract.Translate.Meanwhile
import Flowtract.Translate.Written

/-!
# Flowtract.Translate.OneStatement — the parts of a statement stay in the statement

A MERGE can become several queries. Rows go between two statements and not between the parts of one, and `Command.isBeside` marks a part that belongs to what follows. `step_meanwhile` uses the same
mark, so that a wrong one would hide runs there too. Here the mark is compared with the statements that were cut from the text: the reader refuses a statement whose last part carries it
(`Script.closed`), so nothing that is marked is joined with another statement.

Only this direction is stated. A statement can also have parts without the mark (the rows of a contract, the check of a key); rows can go between these too, which adds runs and hides none.
-/

namespace Flowtract.Translate

open Flowtract.Adapter (RawNode)
open Flowtract.Proto (Msg)
open Flowtract.GoogleSql.Core (RunWorld)
open Flowtract.GoogleSql.Tree (Command Scope Doing Names State Wear Timed)

/-! ## Lists cut into pieces -/

/-- A group whose parts are all marked, but for the last, lies in one piece, if no piece ends with a mark. -/
theorem group_within {P : List Command → Prop} : ∀ {ds : List (List Command)}, (∀ d ∈ ds, P d ∧ GoogleSql.Tree.Script.closed d = true) → ∀ {as ps bs : List Command} {m : Command},
    ds.flatten = as ++ (ps ++ m :: bs) → (∀ c ∈ ps, c.isBeside = true) → ∃ a a' b b', as = a ++ a' ∧ bs = b ++ b' ∧ P (a' ++ (ps ++ m :: b))
  | [], _, as, ps, bs, m, e, _ => by simp at e
  | d :: ds, h, as, ps, bs, m, e, hp => by
    have rest : ∀ {as' : List Command}, as = d ++ as' → ds.flatten = as' ++ (ps ++ m :: bs) → ∃ a a' b b', as = a ++ a' ∧ bs = b ++ b' ∧ P (a' ++ (ps ++ m :: b)) := by
      intro as' e1 e2
      obtain ⟨a, a', b, b', h1, h2, h3⟩ := group_within (fun d hd => h d (.tail _ hd)) e2 hp
      exact ⟨d ++ a, a', b, b', by rw [e1, h1, List.append_assoc], h2, h3⟩
    have ends : ∀ {x : List Command} {c : Command}, d = x ++ [c] → c.isBeside = true → False := by
      intro x c e1 e2
      have := (h d (.head _)).2
      rw [e1] at this
      simp [GoogleSql.Tree.Script.closed, e2] at this
    have last : ∀ {q : List Command}, q ≠ [] → (∀ c ∈ q, c ∈ ps) → d = as ++ q → False := by
      intro q hq hs e1
      refine ends (x := as ++ q.dropLast) (c := q.getLast hq) ?_ (hp _ (hs _ (List.getLast_mem hq)))
      rw [e1, List.append_assoc, List.dropLast_concat_getLast]
    rw [List.flatten_cons] at e
    rcases List.append_eq_append_iff.1 e with ⟨as', e1, e2⟩ | ⟨c, e1, e2⟩
    · exact rest e1 e2
    · by_cases hc : c = []
      · subst hc
        exact rest (as' := []) (by simpa using e1.symm) (by simpa using e2.symm)
      rcases List.append_eq_append_iff.1 e2 with ⟨c', e3, e4⟩ | ⟨p, e3, e4⟩
      · cases c' with
        | nil => exact (last hc (fun x hx => by simpa [e3] using hx) e1).elim
        | cons x c' =>
          cases e4
          exact ⟨[], as, c', ds.flatten, rfl, rfl, by rw [← e3, ← e1]; exact (h d (.head _)).1⟩
      · exact (last hc (fun x hx => e3 ▸ List.mem_append_left _ hx) e1).elim

/-! ## The statements of the jobs -/

/-- 意味: `ds` が、ジョブの文字列 `texts` の 1 つから切り出した文の、ただ 1 つを、その要求への答えから読んだもののすべてであること。 -/
def FromOne (t : Desk) (texts : List String) (ds : List Command) : Prop :=
  ∃ (j k : Nat) (text : String) (r : Request) (m : Msg) (its : List GoogleSql.Tree.Script.Item) (it : GoogleSql.Tree.Script.Item) (s s' : Scope) (q : Request) (a : Msg),
    texts[j]? = some text ∧ t.parse j text = .ok r ∧ Answered t.ds t.responses r m ∧ GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its ∧ its[k]? = some it ∧
      t.statement j k s it = .ok q ∧ Answered t.ds t.responses q a ∧ t.reads s it a = .ok (ds, s')

theorem Items.pieces {t : Desk} {j k : Nat} {s : Scope} {its : List GoogleSql.Tree.Script.Item} {cs : List Command} {s' : Scope} (h : Items t j k s its cs s') :
    ∃ ds : List (List Command), cs = ds.flatten ∧ ∀ d ∈ ds, ∃ i it s q a s', its[i]? = some it ∧ t.statement j (k + i) s it = .ok q ∧ Answered t.ds t.responses q a ∧ t.reads s it a = .ok (d, s') := by
  induction h with
  | nil => exact ⟨[], rfl, nofun⟩
  | @cons k s it its r m cs s' cs' s'' h1 h2 h3 _ ih =>
    obtain ⟨ds, rfl, hd⟩ := ih
    refine ⟨cs :: ds, rfl, fun d h => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, it, s, r, m, s', rfl, h1, h2, h3⟩
    · obtain ⟨i, it', s1, q, a, s2, e1, e2, e3, e4⟩ := hd d h
      exact ⟨i + 1, it', s1, q, a, s2, e1, by rw [← e2]; congr 1; omega, e3, e4⟩

theorem Jobs.pieces {t : Desk} {j : Nat} {s : Scope} {texts : List String} {cs : List Command} {s' : Scope} (h : Jobs t j s texts cs s') : ∀ {all : List String}, all.drop j = texts →
    ∃ ds : List (List Command), cs = ds.flatten ∧ ∀ d ∈ ds, FromOne t all d ∧ GoogleSql.Tree.Script.closed d = true := by
  induction h with
  | nil => exact fun _ => ⟨[], rfl, nofun⟩
  | @cons j s text texts r m its cs s' cs' s'' h1 h2 h3 h4 _ ih =>
    intro all e
    obtain ⟨ds, rfl, hd⟩ := h4.pieces
    obtain ⟨ds', rfl, hd'⟩ := ih (all := all) (by rw [← List.drop_drop, e]; rfl)
    refine ⟨ds ++ ds', by rw [List.flatten_append], fun d h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨i, it, s1, q, a, s2, e1, e2, e3, e4⟩ := hd d h
      refine ⟨⟨j, i, text, r, m, its, it, s1, s2, q, a, ?_, h1, h2, h3, e1, by simpa using e2, e3, e4⟩, GoogleSql.Tree.item_closed (Desk.reads_ok e4)⟩
      have := congrArg (·[0]?) e
      simpa using this
    · exact hd' d h

/-! ## The runs -/

/-- 意味: 並び `cs` で、次の文の一部とされた計算（`Command.isBeside`）のひと続き `ps` と、その次の `c` が、いつも、`texts` の 1 つの文から来たものの中にあり、並びの最後は、次の文の一部ではないこと。 -/
def Whole (t : Desk) (texts : List String) (cs : List Command) : Prop :=
  (∀ as ps c bs, cs = as ++ (ps ++ c :: bs) → ps ≠ [] → (∀ x ∈ ps, x.isBeside = true) → ∃ a a' b b', as = a ++ a' ∧ bs = b ++ b' ∧ FromOne t texts (a' ++ (ps ++ c :: b))) ∧
    GoogleSql.Tree.Script.closed cs = true

theorem closed_flatten : ∀ {ds : List (List Command)}, (∀ d ∈ ds, GoogleSql.Tree.Script.closed d = true) → GoogleSql.Tree.Script.closed ds.flatten = true
  | [], _ => rfl
  | d :: ds, h => by
    have ih := closed_flatten fun d hd => h d (.tail _ hd)
    have h0 := h d (.head _)
    unfold GoogleSql.Tree.Script.closed at ih h0 ⊢
    rw [List.flatten_cons, List.getLast?_append]
    cases h1 : ds.flatten.getLast? with
    | none => simpa using h0
    | some c => simpa [h1] using ih

/-- Checks before and after the statements that were read change nothing: each stands alone. -/
theorem Jobs.whole {t : Desk} {s : Scope} {texts : List String} {cs before behind : List Command} {s' : Scope} (h : Jobs t 0 s texts cs s') (h1 : ∀ c ∈ before, ∃ q, c = .assert q)
    (h2 : ∀ c ∈ behind, ∃ q, c = .assert q) : Whole t texts (before ++ (cs ++ behind)) := by
  obtain ⟨ds, rfl, hd⟩ := h.pieces (all := texts) rfl
  have one (l : List Command) : (l.map fun c => [c]).flatten = l := by induction l <;> simp_all
  let all := before.map (fun c => [c]) ++ (ds ++ behind.map fun c => [c])
  have e : all.flatten = before ++ (ds.flatten ++ behind) := by simp only [all, List.flatten_append, one]
  have ha : ∀ d ∈ all, (FromOne t texts d ∨ d.length = 1) ∧ GoogleSql.Tree.Script.closed d = true := by
    have alone : ∀ {l : List Command}, (∀ c ∈ l, ∃ q, c = .assert q) → ∀ d ∈ l.map (fun c => [c]), (FromOne t texts d ∨ d.length = 1) ∧ GoogleSql.Tree.Script.closed d = true := by
      intro l hl d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
      obtain ⟨q, rfl⟩ := hl c hc
      exact ⟨.inr rfl, rfl⟩
    intro d h
    rcases List.mem_append.1 h with h | h
    · exact alone h1 d h
    rcases List.mem_append.1 h with h | h
    · exact ⟨.inl (hd d h).1, (hd d h).2⟩
    · exact alone h2 d h
  rw [← e]
  refine ⟨fun as ps c bs e' hn hp => ?_, closed_flatten fun d h => (ha d h).2⟩
  obtain ⟨a, a', b, b', k1, k2, k3⟩ := group_within ha e' hp
  refine ⟨a, a', b, b', k1, k2, k3.resolve_right fun k => ?_⟩
  have := List.length_pos_iff.2 hn
  simp only [List.length_append, List.length_cons] at k
  omega

/-- 意味: `texts` が、ノード `n` が場合 `b` に送るスクリプトか、操作のジョブの文字列で、`path` が、その要求の名前の一部であること。 -/
def SentBy (desk : String → Desk) (tables : List Schema.Table) (moved : List String) (n : RawNode) (b : GoogleSql.Core.Branch) (path : String) (texts : List String) : Prop :=
  (∃ w, Chosen desk tables moved n b w ∧ path = w.path ∧ texts = w.texts) ∨ n.kind = .operation ∧ path = "create" ∧ jobsOf n [] .create = .ok texts

/-- **Where rows cannot go in the runs of `step_meanwhile` is inside one written statement.**

題名: 行が文と文の間で消える実行（`step_meanwhile` の実行）で、途中では行が消えないとしている所は、どれも、送るスクリプトから切り出した 1 つの文の中にある

スクリプトを送る、渡された変換のどのノードについても言う。行を変える文の対象をほかの者も書くとき、同じ内容を見つけるとする範囲（`Tree.Grouped`）も、同じ印で決まるので、1 つの文を越えない。
述べていないこと: 1 つの文を分けた部分の間が、どれも、文の途中とされること。契約の述べる行を入れる 2 つの部分や、文の後のキーの確認の前には、印が無い。そこでは、行が消える実行も消えない実行も含めるので、落ちる実行は無い。

変数:
* `i`、`d` — 変換の段の引数と、渡された変換
* `rep`、`ds`、`cs` — コンパイル成果物の読み取り、記述子、契約の全体
* `p` — 場合
* `n` — 渡された変換のノード
* `q` — 読んだとおりの文の実行
* `E` — 文ごとの時点と、外部の処理の答え
* `start`、`outs` — スクリプトの前に分かっていることと、残すテーブル
* `run` — スクリプトの実行 -/
theorem AsRead.one_statement {i : StepInput} {d : Delivered} {rep : Adapter.ReadReport} {ds : Proto.Descriptors} {cs : List ContractDecl} {p : String → GoogleSql.Core.Branch} {n : CoreNode}
    {q : RunWorld → Doing} (h : AsRead i d rep ds cs p n q) {E : RunWorld} {start : Names} {outs : List (String × String)} {run} (hq : q E = .script start outs run) :
    ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ tables path texts xs, ∃ A : (String → GoogleSql.Tree.Tables) → Wear, let desk := deskOf ds i.responses cs (d.treeDecls cs).env tables raw
      SentBy desk tables (movedBefore (d.trees.before n.name)) raw (p n.name) path texts ∧ Whole (desk path) texts (xs.map (·.read)) ∧
        ∀ S r, run S r → ∃ st C, GoogleSql.Tree.Script.Free (d.caseDecls cs p) E.at (start.has.lookup ·) S (A S) st C xs r := by
  obtain ⟨raw, hraw, hname, sql, tables, snap, w, -, -, -, hm⟩ := h
  refine ⟨raw, hraw, hname, tables, ?_⟩
  cases hm with
  | asks => cases hq
  | query => cases hq
  | cached => cases hq
  | script h1 h2 _ h4 =>
    cases hq
    refine ⟨_, _, _, _, .inl ⟨_, h1, rfl, rfl⟩, ?_, fun S r ⟨st, C, _, h5⟩ => ⟨st, C, h5⟩⟩
    rw [h4.reads]
    exact h2.whole (by cases h1 <;> exact firstChecks_assert) lastChecks_assert
  | operation h0 _ h1 h2 _ _ h4 =>
    cases hq
    refine ⟨"create", _, _, _, .inr ⟨h0, rfl, h1⟩, ?_, fun S r hr => ⟨_, _, hr⟩⟩
    rw [h4.reads]
    exact h2.whole firstChecks_assert lastChecks_assert

end Flowtract.Translate

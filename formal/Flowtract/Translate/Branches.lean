import Flowtract.GoogleSql.Core.GroupKey
import Flowtract.Translate.BranchCheck
import Flowtract.Translate.Followed
import Flowtract.Translate.Variables

/-!
# Flowtract.Translate.Branches — the statements written for the branches of a script, in the scripts that were read

`Tree.jobs_permit` says that a list of statements permits what the script with its branches permits, where a check of the list succeeds (`followed`, `Translate.BranchCheck`). Here the
list is the one the translation was made from: `Written.readJobs` says that the statements `Desk.readJobs` reads are those `Written` speaks about. `Jobs.branches` puts this together with
`Jobs.nodes`: the nodes made of a script permit what the script permits with its branches as they are written. `step_branches` says it of every script of a delivered translation: one for
which the check fails is refused (`Script.read`, `operationStep`).
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope Original ReadStmt ReadJob Stand Part VarTypes Meaning Target Control.Op Tables State Helpers entries stmtsOf typesOf)
open Flowtract.GoogleSql.Tree.Control (Flow World)

theorem Desk.entries_length {t : Desk} {j : Nat} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {y}, t.entries j k s its = some y → y.1.length = its.length
  | [], _, _, _, h => by cases h; rfl
  | it :: its, k, s, y, h => by
    unfold Desk.entries at h
    split at h
    · cases h
    · split at h
      · split at h
        · split at h
          · obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.1 h
            simp [entries_length h1]
          · cases h
        · cases h
      · cases h

theorem answered_answer {t : Desk} {r : Request} {m : Proto.Msg} (h : Answered t.ds t.responses r m) : ∃ b, answerOf t.ds t.responses t.node r = .ok (some (m, b)) := by
  obtain ⟨resp, payload, h1, h2, h3⟩ := h
  exact ⟨payload, by simp [answerOf, h1, h2, h3]⟩

theorem WrittenItems.entries {t : Desk} {j k : Nat} {s : Scope} {its ws} (h : WrittenItems t j k s its ws) :
    ∃ y, t.entries j k s its = some y ∧ y.1.flatten.map (fun e => (e.vars, e.stmt)) = ws ∧ ∀ cs s', Items t j k s its cs s' → y.2 = s' := by
  induction h with
  | nil => exact ⟨_, rfl, rfl, fun _ _ h => by cases h; rfl⟩
  | @cons k s it its r m cs s' os ds gs ws h1 h2 h3 h4 h5 _ ih =>
    obtain ⟨y, h6, h7, h8⟩ := ih
    obtain ⟨b, hb⟩ := answered_answer h2
    refine ⟨_, by simp only [Desk.entries, h1, hb, h3, h4, h5, h6]; rfl, ?_, fun _ _ h => ?_⟩
    · simp only [List.flatten_cons, List.map_append, h7, List.map_map]; rfl
    · cases h with
      | cons a1 a2 a3 a4 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        exact h8 _ _ a4

/-- 意味: `p` が、ジョブの文字列 `text` の構文木から読んだスクリプトで、繰り返しは、計算した回数だけ書き並べてあり、`x` の並びは、`p` から作った、分岐の無い並びであること。 -/
def FromText (t : Desk) (j : Nat) (text : String) (p : Flow Part) (x : ReadJob Part) : Prop :=
  ∃ r m q p' n, t.parse j text = .ok r ∧ Answered t.ds t.responses r m ∧ GoogleSql.Tree.scriptFlow m = .ok q ∧ GoogleSql.Tree.withRounds text q [] = .ok p' ∧ p = p'.unroll ∧
    p.flat none 0 = .ok (x.1, n)

/-- 意味: `ps` が、`j` 番から後のジョブの文字列 `texts` のそれぞれから読んだスクリプトで、`js` が、その並びであること（`FromText`）。 -/
def FromTexts (t : Desk) : Nat → List String → List (Flow Part) → List (ReadJob Part) → Prop
  | _, [], [], [] => True
  | j, text :: texts, p :: ps, x :: js => FromText t j text p x ∧ FromTexts t (j + 1) texts ps js
  | _, _, _, _ => False

theorem FromTexts.flat {t : Desk} : ∀ {j : Nat} {texts : List String} {ps : List (Flow Part)} {js : List (ReadJob Part)}, FromTexts t j texts ps js →
    GoogleSql.Core.Each (fun p x => ∃ n, p.flat none 0 = .ok (x.1, n)) ps js
  | _, [], [], [], _ => trivial
  | _, _ :: _, _ :: _, _ :: _, ⟨⟨_, _, _, _, n, _, _, _, _, _, h⟩, h2⟩ => ⟨⟨n, h⟩, h2.flat⟩
  | _, [], _ :: _, _, h | _, [], [], _ :: _, h | _, _ :: _, [], _, h | _, _ :: _, _ :: _, [], h => h.elim

theorem Written.readJobs {t : Desk} {j : Nat} {s : Scope} {texts : List String} {ws : List (VarTypes × Original)} (h : Written t j s texts ws) :
    ∃ js ps, t.readJobs j s texts = some js ∧ FromTexts t j texts ps js ∧ (stmtsOf js).map (fun e => (e.vars, e.stmt)) = ws := by
  induction h with
  | nil => exact ⟨[], [], rfl, trivial, rfl⟩
  | @cons j s text texts r m its cs s' vs ws h1 h2 h3 h4 h5 _ ih =>
    obtain ⟨js, ps, a1, a2, a3⟩ := ih
    obtain ⟨y, b1, b2, b3⟩ := h5.entries
    obtain ⟨b, hb⟩ := answered_answer h2
    obtain ⟨q, p, ops, n, _, _, gs, c1, c2, -, c3, -, -, -, -, c4, c5⟩ := GoogleSql.Tree.items_steps h3
    subst c5
    have e := b3 _ _ h4
    refine ⟨(ops, (GoogleSql.Tree.chunks ((gs.map List.flatten).map (·.length)) y.1).map List.flatten) :: js, p.unroll :: ps,
      by simp only [Desk.readJobs, h1, hb, c4, b1, e, a1]; rfl, show FromText _ _ _ _ _ ∧ _ from ⟨⟨r, m, q, p, n, h1, h2, c1, c2, rfl, c3⟩, a2⟩, ?_⟩
    have l : y.1.length = ((gs.map List.flatten).map (·.length)).sum := by rw [Desk.entries_length b1, List.length_flatten]
    show List.map _ (((GoogleSql.Tree.chunks _ y.1).map List.flatten).flatten ++ stmtsOf js) = _
    rw [List.map_append, a3, ← List.flatten_flatten, GoogleSql.Tree.chunks_flatten l, b2]

/-! ## The names of the variables -/

theorem holdsChars_app (x : List Char) (b : List Char) : ∀ a : List Char, holdsChars x (a ++ (x ++ b)) = true
  | [] => by
    have h : x.isPrefixOf (x ++ b) = true := List.isPrefixOf_iff_prefix.2 (List.prefix_append x b)
    rw [List.nil_append]
    generalize x ++ b = l at h
    cases l with
    | nil => exact h
    | cons c l => rw [holdsChars, h]; rfl
  | c :: a => by rw [List.cons_append, holdsChars, holdsChars_app x b a, Bool.or_true]

theorem addedNames_chars (declared : List String) (j i : Nat) :
    ((addedNames declared j).name i).toList = '@' :: ((toString j).toList ++ (flagMark ++ Nat.toDigits 10 i)) := by
  have d : (Nat.toDigits 10 i).map Char.toLower = Nat.toDigits 10 i := by
    conv => rhs; rw [← List.map_id (Nat.toDigits 10 i)]
    refine List.map_congr_left fun c hc => ?_
    have hd : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have : ¬ (c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val) := fun h => absurd (UInt32.le_trans h.1 hd.2) (by decide)
    simp only [Char.toLower, id]
    split
    · rename_i h; exact absurd h this
    · rfl
  simp only [addedNames, GoogleSql.Tree.variableKey, GoogleSql.Tree.openName, String.toList_append, String.toList_map, List.map_append]
  rw [show (toString i).toList = Nat.toDigits 10 i from by simp [toString, Nat.repr], d]
  simp [flagMark]

/-- The name of a flag is the name of a table that holds a variable. -/
theorem isVariable_added (declared : List String) (j i : Nat) : GoogleSql.Core.isVariable ((addedNames declared j).name i) = true := by
  have digits : ∀ {k : Nat}, ∀ c ∈ Nat.toDigits 10 k, c.isDigit = true := fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have key : (GoogleSql.Tree.variableKey (GoogleSql.Tree.openName i)).toList = "flowtract_if_".toList ++ Nat.toDigits 10 i := by
    have h := addedNames_chars declared j i
    simp only [addedNames, String.toList_append] at h
    exact List.append_cancel_left (as := "@".toList ++ (toString j).toList ++ ":".toList) (by rw [h]; simp [flagMark])
  have none : ∀ {c : Char}, c.isDigit = false → c ∉ "flowtract_if_".toList → c ∉ (GoogleSql.Tree.variableKey (GoogleSql.Tree.openName i)).toList := fun h1 h2 h => by
    rw [key] at h
    rcases List.mem_append.1 h with h | h
    · exact h2 h
    · rw [digits _ h] at h1; cases h1
  have h := Scope.varTable_isVariable { target := "", job := j } (none (c := '/') (by decide) (by decide)) (none (c := '#') (by decide) (by decide)) ""
  have hs : ∀ c ∈ ((addedNames declared j).name i).toList.reverse, (c != '/') = true := by
    intro c hc
    rw [List.mem_reverse, addedNames_chars] at hc
    simp only [bne_iff_ne]
    rintro rfl
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with h | h | h | h
    · cases h
    · exact absurd (digits (k := j) _ (by simpa [toString, Nat.repr] using h)) (by decide)
    · exact absurd h (by decide)
    · exact absurd (digits _ h) (by decide)
  unfold GoogleSql.Core.isVariable at h ⊢
  rw [show ("" ++ "/" ++ Scope.varTable { target := "", job := j } (GoogleSql.Tree.openName i)).toList.reverse = ((addedNames declared j).name i).toList.reverse ++ ['/'] from by
    simp [Scope.varTable, addedNames, String.toList_append], List.takeWhile_append_of_pos hs] at h
  rw [show List.takeWhile (· != '/') ['/'] = [] from by decide, List.append_nil] at h
  rwa [show List.takeWhile (· != '/') ((addedNames declared j).name i).toList.reverse = ((addedNames declared j).name i).toList.reverse from by simpa using List.takeWhile_append_of_pos (l₂ := []) hs]

theorem isScriptVar_added (declared : List String) (j i : Nat) : isScriptVar ((addedNames declared j).name i) = true := by
  have digits : ∀ {k : Nat}, ∀ c ∈ Nat.toDigits 10 k, c.isDigit = true := fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have h0 : '/' ∉ ((addedNames declared j).name i).toList := by
    rw [addedNames_chars]
    intro h
    simp only [List.mem_cons, List.mem_append] at h
    rcases h with h | h | h | h
    · cases h
    · exact absurd (digits (k := j) _ (by simpa [toString, Nat.repr] using h)) (by decide)
    · exact absurd h (by decide)
    · exact absurd (digits _ h) (by decide)
  simp [isScriptVar, isVariable_added, h0]

theorem addedNames_fine (declared : List String) (j : Nat) : (addedNames declared j).Fine := by
  refine ⟨fun i => ?_, fun a b h => ?_⟩
  · show isFlag _ = true
    rw [isFlag, isScriptVar_added, addedNames_chars, ← List.cons_append, holdsChars_app]; rfl
  · have h := congrArg String.toList h
    rw [addedNames_chars, addedNames_chars] at h
    have h := List.append_cancel_left (List.append_cancel_left (List.cons.inj h).2)
    rw [← Nat.ofDigitChars_ten_toDigits (n := a), h, Nat.ofDigitChars_ten_toDigits]

theorem blanked_straight {js : List (ReadJob Part)} (h : (js.all fun x => GoogleSql.Tree.straight x.1 x.2) = true) : blanked js = [] := by
  refine List.flatMap_eq_nil_iff.2 fun x hx => List.flatMap_eq_nil_iff.2 fun y hy => ?_
  have plain : ∀ {ops : List (Control.Op Part)} {gs : List (List ReadStmt)}, GoogleSql.Tree.straight ops gs = true → ∀ y ∈ ops.zip gs, ∀ g a, y.1 ≠ .run (some g) a := by
    intro ops
    induction ops with
    | nil => exact fun _ y hy => nomatch hy
    | cons op ops ih =>
      intro gs h y hy
      cases gs with
      | nil => cases hy
      | cons g gs =>
        rcases List.mem_cons.1 hy with rfl | hy1
        · cases op with
          | run c _ => cases c with
            | none => exact fun _ _ h => nomatch h
            | some _ => cases h
          | _ => exact fun _ _ h => nomatch h
        · cases op with
          | run c _ => cases c with
            | none => exact ih (gs := gs) h y hy1
            | some _ => cases h
          | skip _ => exact ih (Bool.and_eq_true_iff.1 h).2 y hy1
          | _ => cases h
  split
  · rename_i g a e
    exact absurd e (plain (List.all_eq_true.1 h x hx) y hy g a)
  · rfl

/-- 補助定理: 検査を通るスクリプトでは、並びのために加えた変数の名前は、どれも、スクリプトの中で変数を指す名前である。 -/
theorem addedIn_own {before : Scope} {js : List (ReadJob Part)} (hf : followed before js = true) {n : String} (hn : addedIn js n = true) :
    isScriptVar n = true := by
  rcases Bool.or_eq_true_iff.1 hn with h | h
  · exact (Bool.and_eq_true_iff.1 h).1
  · rcases Bool.or_eq_true_iff.1 hf with h1 | h1
    · rw [blanked_straight h1] at h; cases h
    · exact List.all_eq_true.1 (Bool.and_eq_true_iff.1 h1).1 n (List.contains_iff_mem.1 h)

/-- **What the branches of a script permit, the statements written for them permit.**

意味: ジョブの並び `texts` のそれぞれが、解析器の答えから、分岐のあるスクリプト `ps` に読んであり、その文を、文ごとの、変数を残したままの読み `js` に切ってあること。`js` は検査を通る。
文がどの意味 `Ms` を持っても、`ps` の文と条件を、そのために `js` に読んだものに置き換えたスクリプト（`JobsRead`）に許される結果は、`js` の文を順に実行する並びにも許されること（`JobsPermit`）。 -/
def BranchesKept (t : Desk) (before : Scope) (texts : List String) : Prop :=
  ∃ js ps, t.readJobs 0 before texts = some js ∧ FromTexts t 0 texts ps js ∧ Written t 0 before texts ((stmtsOf js).map fun e => (e.vars, e.stmt)) ∧
    followed before js = true ∧ (∀ n, addedIn js n = true → isScriptVar n = true) ∧
    (∀ (M0 : Meaning) (Ms : List Meaning), Ms.length = (stmtsOf js).length → (∀ M ∈ Ms, GoogleSql.Tree.Truths M) →
      ∃ rs, GoogleSql.Tree.JobsRead M0 Ms ps js rs ∧ GoogleSql.Tree.JobsPermit (addedIn js) (startTables before js) rs (entries Ms (stmtsOf js)))

/-- 意味: `followed` が真なら、分岐のあるスクリプトに許される結果は、読んだ文の並びにも許される。 -/
theorem followed_permit {before : Scope} {js : List (ReadJob Part)} {ps : List (Flow Part)} (h : followed before js = true)
    (hp : GoogleSql.Core.Each (fun p x => ∃ n, p.flat none 0 = .ok (x.1, n)) ps js) (M0 : Meaning) {Ms : List Meaning} (hl : Ms.length = (stmtsOf js).length)
    (hT : ∀ M ∈ Ms, GoogleSql.Tree.Truths M) :
    ∃ rs, GoogleSql.Tree.JobsRead M0 Ms ps js rs ∧ GoogleSql.Tree.JobsPermit (addedIn js) (startTables before js) rs (entries Ms (stmtsOf js)) :=
  GoogleSql.Tree.jobs_permit (names := addedNames (blanked js)) (addedNames_fine _) (fun _ => rfl) M0 ((Bool.or_eq_true_iff.1 h).imp_right fun h => (Bool.and_eq_true_iff.1 h).2) hp hl hT

theorem Written.branches {t : Desk} {before : Scope} {texts : List String} {ws : List (VarTypes × Original)} (h : Written t 0 before texts ws)
    (hf : t.follows before texts = true) : BranchesKept t before texts := by
  obtain ⟨js, ps, a1, a2, rfl⟩ := h.readJobs
  rw [Desk.follows_of a1, Bool.and_eq_true] at hf
  have hf := hf.2
  refine ⟨js, ps, a1, a2, h, hf, fun _ => addedIn_own hf, fun M0 Ms hl hT => ?_⟩
  exact followed_permit hf a2.flat M0 hl hT

/-- Every script that was read is written in the sense of `Written`. -/
theorem Jobs.written {t : Desk} {before : Scope} {texts : List String} {commands s} (hj : Jobs t 0 before texts commands s) : ∃ ws, Written t 0 before texts ws := by
  let E : GoogleSql.Core.RunWorld := ⟨fun _ => .sample, .plain, fun _ _ _ => .error .external, fun _ => .plain⟩
  let M := GoogleSql.Tree.meaning { tables := fun _ => none } (E.at "") ""
  have hM : Helpers M := GoogleSql.Tree.helpers_meaning fun _ he => absurd he List.not_mem_nil
  obtain ⟨ws, h1, -, -⟩ := hj.original (ms := commands.map fun _ => M) (by simp) fun x hx => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact hM
  exact ⟨_, h1⟩

theorem entries_of : ∀ {es : List ReadStmt} {ws : List (Meaning × VarTypes × Original)}, es.map (fun e => (e.vars, e.stmt)) = ws.map (·.2) → entries (ws.map (·.1)) es = ws
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | e :: es, (M, w) :: ws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    show ReadStmt.entry M e :: entries (ws.map (·.1)) es = _
    rw [entries_of h]; rfl

/-- **The nodes made of a script permit what the script permits with its branches**, where the nodes permit no error (`safe`; the proof of normal execution shows it) and the script comes
to no statement without any result (`free`). A run along the branches can still fail with an error that only the statement as it is written permits (`Original.Idle`).

題名: 分岐のために書いた文が検査を通るスクリプトでは、そこから作ったノードがエラーを許さなければ、書かれたとおりの分岐をたどって成功した後の対象のテーブルを、ノードも許し、分岐をたどって失敗することは、
元の文でだけ起きる失敗を除いて、無い

`cs` は読んだ文である。製品がノードを作る並び（`Script.commands`、`operationCommands`）は、期限で消える行、ほかの者も書くテーブルの写し、最初と最後のキーの確認を書き加えたもので、それらが無ければ `cs` と同じである
（`commands_same`、`operationCommands_same`）。書き加えた並びとつなぐ定理は無い。

変数:
* `t` — スクリプトの読み取りに渡すもの
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `cs` — 読んだ文
* `s'` — 最後の文の後に見えるもの
* `js` — ジョブごとの、分岐の無い並びと、読んだ文
* `M` — ノードごとの、関数の意味
* `M0` — 読まない部分に付ける、関数の意味
* `T` — スクリプトの外のテーブルの内容
* `its` — スクリプトより前のノードの内容
* `helpers` — 対象のほかに、スクリプトが書いてよいテーブル
* `start` — スクリプトの前に分かっていること
* `target` — 対象のテーブル
* `final` — 対象の最後の版の名前
* `ns` — 直したノード
* `names` — 文ごとの、式を計算するノードの名前
* `ps` — ジョブごとの、書かれたスクリプト
* `ms` — 読んだ文ごとの、関数の意味。どれもノードのもので、どの文がどのノードのものを持つかは述べない
* `rs` — `ps` の文と条件を、そのために読んだものに置き換えたスクリプト -/
theorem Jobs.branches {t : Desk} {s : Scope} {texts : List String} {cs : List GoogleSql.Tree.Command} {s' : Scope} (h : Jobs t 0 s texts cs s') (hs : s.vars = [])
    {js : List (ReadJob Part)} (hj : t.readJobs 0 s texts = some js) (hf : followed s js = true)
    {M : String → Meaning} (hP : ∀ n, Helpers (M n)) (hT : ∀ n, GoogleSql.Tree.Truths (M n)) (M0 : Meaning) {T : Tables} {its : List (String × GoogleSql.Tree.Item)}
    {helpers : List String} {start : GoogleSql.Tree.Names} {target final : String} {ns : List GoogleSql.Tree.Node} {names : List String}
    (hn : GoogleSql.Tree.Script.nodes helpers start target final cs = .ok (ns, names)) (hr : start.Right T its)
    (safe : ∀ e, ¬ GoogleSql.Tree.Nodes.Ev T M its ns (.error e))
    (free : ¬ GoogleSql.Tree.Script.Stuck (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] (GoogleSql.Tree.withMeaning M names cs))
    (own : ∀ M n r, isScriptVar n = true → ¬ GoogleSql.Tree.before T its start M n r)
    (fits : (startTables s js).Hold (start.has.lookup ·) (GoogleSql.Tree.before T its start) []) :
    ∃ ps rs, ∃ ms : List Meaning, FromTexts t 0 texts ps js ∧ (ms.length = (stmtsOf js).length ∧ ∀ N ∈ ms, ∃ n ∈ names, N = M n) ∧ GoogleSql.Tree.JobsRead M0 ms ps js rs ∧
      ∀ W : World (GoogleSql.Tree.Reading Part) State, (GoogleSql.Tree.readings Part).Does (start.has.lookup ·) (GoogleSql.Tree.before T its start) W →
        (∀ st rows, GoogleSql.Tree.endsAll W rs [] (.on st) → st.lookup target = some (some rows) →
          ∃ its', GoogleSql.Tree.Nodes.Ev T M its ns (.ok its') ∧ its'.lookup final = some (.table rows)) ∧
        ∀ st, GoogleSql.Tree.endsAll W rs [] (.fail st) → ∃ M' τ w st' e, Original.Idle M' τ (GoogleSql.Tree.before T its start M') st' w e := by
  obtain ⟨ws, h1, h2, h3, h4⟩ := h.nodes hs hP hn hr safe free
  obtain ⟨js', ps, a1, a2, a3⟩ := h1.readJobs
  cases hj.symm.trans a1
  obtain ⟨rs, b1, b2⟩ := followed_permit hf a2.flat M0 (Ms := ws.map (·.1)) (by simpa using (congrArg List.length a3).symm) fun M' hM => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hM
    obtain ⟨n, -, h5⟩ := h2 x hx
    rw [h5]; exact hT n
  rw [entries_of a3] at b2
  refine ⟨ps, rs, ws.map (·.1), a2, ⟨by simpa using (congrArg List.length a3).symm, fun N hN => ?_⟩, b1, fun W hW => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hN; exact h2 x hx
  obtain ⟨c1, c2⟩ := b2 _ _ W [] hW (fun M n r ha => own M n r (addedIn_own hf ha)) (fun _ _ => rfl) fits
  refine ⟨fun st rows hst ht => ?_, fun st hst => ?_⟩
  · obtain ⟨st', d1, d2⟩ := c1 st hst
    refine h3 st' rows d1 ?_
    rcases d2 target with e | e | e
    · rw [e]; exact ht
    · rw [ht] at e; cases e.1
    · rw [ht] at e; cases e.1
  · obtain ⟨st', e, d1⟩ := c2 st hst
    obtain ⟨M', τ, w, -, d2⟩ := h4 st' e d1
    exact ⟨M', τ, w, st', e, d2⟩

/-- 題名: 渡された変換のどのスクリプトでも、分岐のために書いた文の並びは検査を通っていて、分岐のあるスクリプトに許される結果は、その並びにも許される

分岐は、解析器の答えから読んだものである。検査（`followed`）は、条件の値を入れる文、条件の付いた文、条件の下で宣言する変数に NULL を入れる文、ASSERT のそれぞれが、並びの中のその場所で、要る形をしていることを、文ごとに確かめる。
分岐の無いスクリプトには、確かめるものが無い。比べるスクリプトの、文と条件のそれぞれは、その部分のために読んだ文から決まる（`Tree.JobsRead`、`Tree.jobsRead_unique`）。分岐の中の文は、読んだ文から、並びのために付けた条件を
除いたもの、条件は、そのために読んだ文の中の条件の式である。

検査は、変換のたびに計算し、通らないスクリプトは断る。比べるのは、繰り返しを回数だけ並べて書き、手続きの呼び出しと EXECUTE IMMEDIATE を、それが実行する文に置き換えた後のスクリプトである。宣言されたキーを確かめるために
Flowtract が加えた ASSERT（`keyMark`）も、その文の 1 つとして入る。送られる SQL には、その文は無い。

`CREATE TABLE IF NOT EXISTS` の後では、テーブルは、前から在って行の型が合うか、前に無くて文が作ったかのどちらかなので、条件の下で行を変えてよい（`KnownTables`）。

述べていないこと: 繰り返しを並べて書いたスクリプトが、書かれたスクリプトと同じことをすること（`Control.loops_ok`）。部分のために読んだ文の並びが、書かれた文のすることを表していること（トランザクションの取り消し、手続きの呼び出し、
EXECUTE IMMEDIATE を書き直した文も、ここでは読んだ文である）。次の 3 つは、結論の側の仮定である（`JobsPermit`）。スクリプトの前に、加えた変数の名前のテーブルが無いこと：加えた名前がどれも変数の名前であることを、この定理が述べ、
変換は、その名前のテーブルを断る（`readers?`）。スクリプトが条件の下で行を変えるテーブルの行が、列の型に合うこと：検証の命題は、入力のテーブルと実行前からあるテーブルについて、これを前提に置くが
（`Verify.InputRow`、`Verify.statePremise`）、2 つをつなぐ定理は無い。最初に `CREATE TABLE IF NOT EXISTS` で作る対象のテーブルが、
無いとして読んだ場合に、無いこと：変換は、在る場合と無い場合に分けて読み、どちらか分からない `CREATE TABLE IF NOT EXISTS` を断る（`Command.step`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_branches {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d BranchesKept) :=
  step_every_branched (fun _ _ _ _ _ hj _ hn => (let ⟨_, h1⟩ := hj.written; h1.branches hn)) h

end Flowtract.Translate

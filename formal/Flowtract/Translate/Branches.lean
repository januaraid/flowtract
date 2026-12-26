import Flowtract.GoogleSql.Core.GroupKey
import Flowtract.GoogleSql.Tree.Script.Checked
import Flowtract.Translate.Followed
import Flowtract.Translate.Variables

/-!
# Flowtract.Translate.Branches — the statements written for the branches of a script, in the scripts that were read

`Tree.jobs_permit` says that a list of statements permits what the script with its branches permits, where a check of the list succeeds. Here the list is the one the
translation was made from: `Desk.readJobs` reads the statements of a script once more, with the element of the list each belongs to, and `Written.readJobs` says that these are the
statements `Written` speaks about. `Desk.follows` is the check of them. `Jobs.branches` puts this together with `Jobs.nodes`: the nodes made of a script permit what the
script permits with its branches as they are written. `step_branches` takes the check to every script of a delivered translation.

The check is no part of the translation: a script for which it fails is translated as before, and nothing here speaks about its branches.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope Original ReadStmt ReadJob Stand Part VarTypes Meaning Target Control.Op Tables State Helpers entries stmtsOf typesOf)
open Flowtract.GoogleSql.Tree.Control (Flow World)

/-! ## Reading once more -/

/-- 意味: ジョブの文 `its` を順に、変数と関数の呼び出しを残したまま読んだもの。文ごとの並びと、最後の文の後に見えるもの。答えが無いか、読めなければ「なし」。 -/
def Desk.entries (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → Option (List (List ReadStmt) × Scope)
  | _, s, [] => some ([], s)
  | k, s, it :: its =>
    match t.statement j k s it with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match t.reads s it m, (widened s it).original t.env s (t.view it m) with
        | .ok (_, s'), .ok (os, ds) => match (widened s it).behind s os with
          | .ok gs => (t.entries j (k + 1) s' its).map fun y => (gs.map (⟨(s.hiding it.hides).types, ds, ·⟩) :: y.1, y.2)
          | .error _ => none
        | _, _ => none
      | _ => none

/-- 意味: スクリプトを順に読み、ジョブごとに、分岐の無い並びと、その要素ごとの、読んだ文を返す。読めなければ「なし」。 -/
def Desk.readJobs (t : Desk) : Nat → Scope → List String → Option (List (ReadJob Part))
  | _, _, [] => some []
  | j, s, text :: texts =>
    match t.parse j text with
    | .error _ => none
    | .ok r => match answerOf t.ds t.responses t.node r with
      | .ok (some (m, _)) => match GoogleSql.Tree.Script.grouped t.served (t.joined j) text m with
        | .error _ => none
        | .ok (ops, gs) =>
          let its := gs.map List.flatten
          match t.entries j 0 s its.flatten with
          | none => none
          | some (es, s') => (t.readJobs (j + 1) s'.nextJob texts).map fun js => (ops, (GoogleSql.Tree.chunks (its.map (·.length)) es).map List.flatten) :: js
      | _ => none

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

/-- 意味: 文字の並び `l` の中に、並び `x` が続けて現れること。 -/
def holdsChars (x : List Char) : List Char → Bool
  | [] => x.isPrefixOf []
  | c :: l => x.isPrefixOf (c :: l) || holdsChars x l

theorem holdsChars_app (x : List Char) (b : List Char) : ∀ a : List Char, holdsChars x (a ++ (x ++ b)) = true
  | [] => by
    have h : x.isPrefixOf (x ++ b) = true := List.isPrefixOf_iff_prefix.2 (List.prefix_append x b)
    rw [List.nil_append]
    generalize x ++ b = l at h
    cases l with
    | nil => exact h
    | cons c l => rw [holdsChars, h]; rfl
  | c :: a => by rw [List.cons_append, holdsChars, holdsChars_app x b a, Bool.or_true]

/-- 意味: 条件の変数の名前に入っている文字の並び。 -/
def flagMark : List Char := ":flowtract_if_".toList

/-- 意味: テーブルの名前 `n` が、条件の変数の名前の形であること。どのジョブの変数でもよい。 -/
def isFlag (n : String) : Bool := n.toList.head? == some '@' && holdsChars flagMark n.toList

/-- 意味: ジョブ `j` の、並びのために加えた変数の名前。`declared` は、条件の下で宣言する変数。 -/
def addedNames (declared : List String) (j : Nat) : GoogleSql.Tree.Added.Names where
  name i := "@" ++ toString j ++ ":" ++ GoogleSql.Tree.variableKey (GoogleSql.Tree.openName i)
  flag := isFlag
  declared := declared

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

theorem addedNames_fine (declared : List String) (j : Nat) : (addedNames declared j).Fine := by
  refine ⟨fun i => ?_, fun a b h => ?_⟩
  · show isFlag _ = true
    rw [isFlag, addedNames_chars, List.head?_cons, ← List.cons_append, holdsChars_app]; rfl
  · have h := congrArg String.toList h
    rw [addedNames_chars, addedNames_chars] at h
    have h := List.append_cancel_left (List.append_cancel_left (List.cons.inj h).2)
    rw [← Nat.ofDigitChars_ten_toDigits (n := a), h, Nat.ofDigitChars_ten_toDigits]

/-! ## The check of a script -/

/-- 意味: 条件の下で宣言する変数。条件の付いた部分のために書いた、条件の無い SET が書く変数である。 -/
def blanked (js : List (ReadJob Part)) : List String :=
  js.flatMap fun x => (x.1.zip x.2).flatMap fun y => match y.1 with
    | .run (some _) _ => y.2.flatMap fun e => match e.stmt with
      | .set a => a.tables
      | _ => []
    | _ => []

/-- 意味: 行を変える文の対象のテーブル。 -/
def changedTables (js : List (ReadJob Part)) : List Target :=
  ((stmtsOf js).filterMap fun e => match e.stmt with
    | .other (.dml t _) | .other (.gated _ (.dml t _)) => some t
    | _ => none).eraseDups

/-- 意味: スクリプトの前に在って、行が列の型に合うことを、仮定として使うテーブル。スクリプトが行を変えるもののうち、`before` に見えるものである。 -/
def startTables (before : Scope) (js : List (ReadJob Part)) : List Target := (changedTables js).filter fun t => (before.table? t.name).isSome

/-- 意味: 並びのために加えた変数の名前であること。条件の変数か、条件の下で宣言する変数である。 -/
def addedIn (js : List (ReadJob Part)) (n : String) : Bool := isFlag n || (blanked js).contains n

/-- 意味: 読んだスクリプト `js` に分岐が無いか、分岐のために書いた文の並びが、検査を通ること。 -/
def followed (before : Scope) (js : List (ReadJob Part)) : Bool :=
  (js.all fun x => GoogleSql.Tree.straight x.1 x.2) ||
    GoogleSql.Tree.checkJobs (addedNames (blanked js)) (changedTables js) 0 { tables := startTables before js } js

/-- **What the branches of a script permit, the statements written for them permit.**

意味: ジョブの並び `texts` のそれぞれが、解析器の答えから、分岐のあるスクリプト `ps` に読んであり、その文を、文ごとの、変数を残したままの読み `js` に切ってあること。`js` の検査が
通るなら、文がどの意味 `Ms` を持っても、`ps` に許される結果は、`js` の文を順に実行する並びにも許されること（`JobsPermit`）。 -/
def BranchesKept (t : Desk) (before : Scope) (texts : List String) : Prop :=
  ∃ js ps, t.readJobs 0 before texts = some js ∧ FromTexts t 0 texts ps js ∧ Written t 0 before texts ((stmtsOf js).map fun e => (e.vars, e.stmt)) ∧
    (followed before js = true → ∀ (M0 : Meaning) (Ms : List Meaning), Ms.length = (stmtsOf js).length → (∀ M ∈ Ms, GoogleSql.Tree.Truths M) →
      ∃ rs, GoogleSql.Core.Each (Flow.Fills M0) ps rs ∧ GoogleSql.Tree.JobsPermit (addedIn js) (startTables before js) rs (entries Ms (stmtsOf js)))

theorem followed_permit {before : Scope} {js : List (ReadJob Part)} {ps : List (Flow Part)} (h : followed before js = true)
    (hp : GoogleSql.Core.Each (fun p x => ∃ n, p.flat none 0 = .ok (x.1, n)) ps js) (M0 : Meaning) {Ms : List Meaning} (hl : Ms.length = (stmtsOf js).length)
    (hT : ∀ M ∈ Ms, GoogleSql.Tree.Truths M) :
    ∃ rs, GoogleSql.Core.Each (Flow.Fills M0) ps rs ∧ GoogleSql.Tree.JobsPermit (addedIn js) (startTables before js) rs (entries Ms (stmtsOf js)) :=
  GoogleSql.Tree.jobs_permit (names := addedNames (blanked js)) (addedNames_fine _) (fun _ => rfl) M0 (by simpa [followed] using h) hp hl hT

theorem Written.branches {t : Desk} {before : Scope} {texts : List String} {ws : List (VarTypes × Original)} (h : Written t 0 before texts ws) : BranchesKept t before texts := by
  obtain ⟨js, ps, a1, a2, rfl⟩ := h.readJobs
  refine ⟨js, ps, a1, a2, h, ?_⟩
  intro hf M0 Ms hl hT
  exact followed_permit hf a2.flat M0 hl hT

theorem entries_of : ∀ {es : List ReadStmt} {ws : List (Meaning × VarTypes × Original)}, es.map (fun e => (e.vars, e.stmt)) = ws.map (·.2) → entries (ws.map (·.1)) es = ws
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | e :: es, (M, w) :: ws, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    show ReadStmt.entry M e :: entries (ws.map (·.1)) es = _
    rw [entries_of h]; rfl

/-- **The nodes made of a script permit what the script permits with its branches.**

題名: 分岐のために書いた文が検査を通るスクリプトでは、そこから作ったノードがエラーを許さなければ、書かれたとおりの分岐をたどって成功した後の対象のテーブルを、ノードも許し、分岐をたどって失敗することは、
元の文でだけ起きる失敗を除いて、無い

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
* `names` — 文ごとの、式を計算するノードの名前 -/
theorem Jobs.branches {t : Desk} {s : Scope} {texts : List String} {cs : List GoogleSql.Tree.Command} {s' : Scope} (h : Jobs t 0 s texts cs s') (hs : s.vars = [])
    {js : List (ReadJob Part)} (hj : t.readJobs 0 s texts = some js) (hf : followed s js = true)
    {M : String → Meaning} (hP : ∀ n, Helpers (M n)) (hT : ∀ n, GoogleSql.Tree.Truths (M n)) (M0 : Meaning) {T : Tables} {its : List (String × GoogleSql.Tree.Item)}
    {helpers : List String} {start : GoogleSql.Tree.Names} {target final : String} {ns : List GoogleSql.Tree.Node} {names : List String}
    (hn : GoogleSql.Tree.Script.nodes helpers start target final cs = .ok (ns, names)) (hr : start.Right T its)
    (safe : ∀ e, ¬ GoogleSql.Tree.Nodes.Ev T M its ns (.error e))
    (free : ¬ GoogleSql.Tree.Script.Stuck (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] (GoogleSql.Tree.withMeaning M names cs))
    (own : ∀ M n r, addedIn js n = true → ¬ GoogleSql.Tree.before T its start M n r)
    (fits : ∀ x ∈ startTables s js, x.Ready (start.has.lookup ·) (GoogleSql.Tree.before T its start) []) :
    ∃ ps rs, FromTexts t 0 texts ps js ∧ GoogleSql.Core.Each (Flow.Fills M0) ps rs ∧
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
  refine ⟨ps, rs, a2, b1, fun W hW => ?_⟩
  obtain ⟨c1, c2⟩ := b2 _ _ W [] hW own (fun _ _ => rfl) fits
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

/-- 題名: 渡された変換のどのスクリプトでも、分岐は、解析器の答えから読んだものであり、分岐のために書いた文の並びが検査を通るなら、分岐のあるスクリプトに許される結果は、その並びにも許される

検査（`followed`）は、条件の値を入れる文、条件の付いた文、条件の下で宣言する変数に NULL を入れる文、ASSERT のそれぞれが、並びの中のその場所で、要る形をしていることを、文ごとに確かめる。
分岐の無いスクリプトには、確かめるものが無い。スクリプトの部分のそれぞれには、その部分のために読んだ文の並びを当てる（`Flow.Fills`）。

述べていないこと: 検査が通ること。通らないスクリプトも、変換は渡す。部分のために読んだ文の並びが、書かれた文のすることを表していること（トランザクションの取り消し、手続きの呼び出し、
EXECUTE IMMEDIATE を書き直した文も、ここでは読んだ文である）。スクリプトの前に、加えた変数の名前のテーブルが無いことと、スクリプトが条件の下で行を変えるテーブルの行が、列の型に合うことは、
結論の側の仮定である（`JobsPermit`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_branches {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d BranchesKept) :=
  step_every_script (fun t before texts commands s hj _ => by
    let E : GoogleSql.Core.RunWorld := ⟨fun _ => .sample, .plain, fun _ _ _ => .error .external, fun _ => .plain⟩
    let M := GoogleSql.Tree.meaning { tables := fun _ => none } (E.at "") ""
    have hM : Helpers M := GoogleSql.Tree.helpers_meaning fun _ he => absurd he List.not_mem_nil
    obtain ⟨ws, h1, -, -⟩ := hj.original (ms := commands.map fun _ => M) (by simp) fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; exact hM
    exact h1.branches) h

end Flowtract.Translate

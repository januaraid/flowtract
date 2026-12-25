import Flowtract.Translate.Sends

/-!
# Flowtract.Translate.Variables — the scripts of a node before their variables became tables and their calls became bodies

`Written` reads the statements of the jobs as they are written: a variable is read by a function that returns its value
(`Tree.Script.Item.original`), and DECLARE and SET give it one. A call of a function that the script makes stays a call: it computes the arguments first and then the body on
their values (`Tree.FunDef.Ev`). `Jobs.reads` says that the commands of a node permit what these
statements permit, for a script that was read: `Tree.Script.Item.read` has checked every statement (`Tree.item_rewritten`). With
`step_statements`, which has these commands on its right side (`Sends`), this reaches the delivered nodes.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (startsAgg Command Scope Meaning Tables State Original VarTypes Helpers typesOf)

/-- 意味: `ws` が、ジョブの文 `its` を順に、変数と関数の呼び出しを残したまま読んだものであること。文ごとに、見える変数の型と、呼ぶ関数の定義を持つ。 -/
inductive WrittenItems (t : Desk) (j : Nat) : Nat → Scope → List GoogleSql.Tree.Script.Item → List (VarTypes × Original) → Prop
  | nil {k s} : WrittenItems t j k s [] []
  | cons {k s it its r m cs s' os ds ws} : t.statement j k s it = .ok r → Answered t.ds t.responses r m → it.read t.env s m = .ok (cs, s') →
      it.original t.env s m = .ok (os, ds) → WrittenItems t j (k + 1) s' its ws → WrittenItems t j k s (it :: its) (os.map (fun o => (typesOf s.types ds, o)) ++ ws)

/-- **The statements of the jobs, with their variables.**

意味: `ws` が、ジョブの文字列 `texts` を順に文に切り、それぞれの文の答えから、変数と関数の呼び出しを残したまま読んだものであること。 -/
inductive Written (t : Desk) : Nat → Scope → List String → List (VarTypes × Original) → Prop
  | nil {j s} : Written t j s [] []
  | cons {j s text texts r m its cs s' vs ws} : t.parse j text = .ok r → Answered t.ds t.responses r m →
      GoogleSql.Tree.Script.items t.served (t.joined j) text m = .ok its → Items t j 0 s its cs s' → WrittenItems t j 0 s its vs → Written t (j + 1) s'.nextJob texts ws →
      Written t j s (text :: texts) (vs ++ ws)

/-- 意味: 元のスクリプト `ws` の、最初の文に見える変数は、どれも `s` に見えること。 -/
def Seen (s : Scope) (ws : List (Meaning × VarTypes × Original)) : Prop := ∀ M τ w, ws.head? = some (M, τ, w) → τ.Within (typesOf s.types)

theorem Items.reads {t : Desk} {j k : Nat} {s : Scope} {its : List GoogleSql.Tree.Script.Item} {cs : List Command} {s' : Scope} (h : Items t j k s its cs s') :
    ∀ {ms : List Meaning} {ws : List (Meaning × VarTypes × Original)} {ds : List (Meaning × Command)}, ms.length = cs.length → (∀ M ∈ ms, Helpers M) →
      GoogleSql.Tree.Script.Reads ws ds → Seen s' ws →
      ∃ xs : List (Meaning × VarTypes × Original), WrittenItems t j k s its (xs.map (·.2)) ∧ (∀ x ∈ xs, x.1 ∈ ms) ∧
        GoogleSql.Tree.Script.Reads (xs ++ ws) (ms.zip cs ++ ds) ∧ Seen s (xs ++ ws) := by
  induction h with
  | nil => intro ms ws ds hl _ hr hs; rw [List.length_eq_zero_iff.1 hl]; exact ⟨[], .nil, nofun, hr, hs⟩
  | @cons k s it its r m cs s' cs' s'' h1 h2 h3 h4 ih =>
    intro ms ws ds hl hP hr hs
    obtain ⟨os, fs, bs, h5, h6, h7⟩ := GoogleSql.Tree.item_rewritten h3
    dsimp only at h6 h7
    subst h7
    simp only [Scope.rewritten, Bool.and_eq_true, Option.isNone_iff_eq_none] at h6
    obtain ⟨⟨h6, h7⟩, h8⟩ := h6
    have hl1 : (ms.take bs.length).length = bs.length := by simp at hl ⊢; omega
    have hl2 : (ms.drop bs.length).length = cs'.length := by simp at hl ⊢; omega
    obtain ⟨xs, a1, a2, a3, a4⟩ := ih hl2 (fun M h => hP M (List.mem_of_mem_drop h)) hr hs
    obtain ⟨ys, b1, b2, b3, b4⟩ := GoogleSql.Tree.Originals.readsB_sound h6 h7 h8 hl1 (fun M h => hP M (List.mem_of_mem_take h)) a3 a4
    refine ⟨ys ++ xs, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append, b1]; exact .cons h1 h2 h3 h5 a1
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_of_mem_take (b2 x hx)
      · exact List.mem_of_mem_drop (a2 x hx)
    · have : ms.zip (bs.map Original.command ++ cs') = (ms.take bs.length).zip (bs.map Original.command) ++ (ms.drop bs.length).zip cs' := by
        conv => lhs; rw [← List.take_append_drop bs.length ms]
        exact List.zip_append (by simpa using hl1)
      rw [this, List.append_assoc, List.append_assoc]; exact b3
    · rw [List.append_assoc]; exact b4

theorem Jobs.original {t : Desk} {j : Nat} {s : Scope} {texts : List String} {cs : List Command} {s' : Scope} (h : Jobs t j s texts cs s') :
    ∀ {ms : List Meaning}, ms.length = cs.length → (∀ M ∈ ms, Helpers M) →
      ∃ ws : List (Meaning × VarTypes × Original), Written t j s texts (ws.map (·.2)) ∧ (∀ x ∈ ws, x.1 ∈ ms) ∧
        GoogleSql.Tree.Script.Reads ws (ms.zip cs) ∧ Seen s ws := by
  induction h with
  | nil => intro ms hl _; rw [List.length_eq_zero_iff.1 hl]; exact ⟨[], .nil, nofun, .nil, nofun⟩
  | @cons j s text texts r m its cs s' cs' s'' h1 h2 h3 h4 _ ih =>
    intro ms hl hP
    have hl1 : (ms.take cs.length).length = cs.length := by simp at hl ⊢; omega
    have hl2 : (ms.drop cs.length).length = cs'.length := by simp at hl ⊢; omega
    obtain ⟨ws, a1, a2, a3, a4⟩ := ih hl2 fun M h => hP M (List.mem_of_mem_drop h)
    have hs : Seen s' ws := fun M τ w hw n ty hn => by have := a4 M τ w hw n ty hn; simp [Scope.nextJob, Scope.types, typesOf] at this
    obtain ⟨xs, b1, b2, b3, b4⟩ := h4.reads hl1 (fun M h => hP M (List.mem_of_mem_take h)) a3 hs
    refine ⟨xs ++ ws, ?_, ?_, ?_, b4⟩
    · rw [List.map_append]; exact .cons h1 h2 h3 h4 b1 a1
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_of_mem_take (b2 x hx)
      · exact List.mem_of_mem_drop (a2 x hx)
    · have : ms.zip (cs ++ cs') = (ms.take cs.length).zip cs ++ (ms.drop cs.length).zip cs' := by
        conv => lhs; rw [← List.take_append_drop cs.length ms]
        exact List.zip_append hl1
      rw [this]; exact b3

/-- 題名: 分岐の中の文のソースとして変換が受け付ける集約関数には、宣言した契約が何であっても、行の無いとき、エラーでない値が許される

変数:
* `tables` — 宣言された表
* `cs` — 契約の並び
* `w` — 世界
* `node` — ノードの名前
* `f` — 関数
* `t` — 結果の型 -/
theorem agg_starts (tables : List Schema.Table) (cs : List ContractDecl) {w : GoogleSql.Core.World} {node : String} {f : GoogleSql.Tree.Fn} {t : GoogleSql.Tree.Ty} (h : startsAgg f t = true) :
    ∃ v, (GoogleSql.Tree.meaning (treeDecls tables cs) w node).agg f t [] (.ok v) :=
  GoogleSql.Tree.startsAgg_value (known_no_contract tables cs (GoogleSql.Tree.startsAgg_known h)) h

/-- **The commands of the jobs permit what the statements permit as they are written.**

題名: 読めたスクリプトから作った文の並びは、変数を変数として、スクリプトか、その前の操作が SQL で定義した関数の呼び出しを呼び出しとして扱う元の文に許される結果をどれも許すか、エラーで終わる実行を許す。元の文のエラーのうち、行を変える文の値と条件の中のサブクエリか外部の呼び出しが、テーブルに在るとは限らない何かの行の上で起こしうるものと、書き直しが加えた問い合わせか分岐の条件を付けた文に許される結果が無いときは除く

変数:
* `t` — スクリプトの読み取りに渡すもの
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `cs` — 読んだ文
* `s'` — 最後の文の後に見えるもの
* `ms` — 文ごとの、関数の意味
* `E` — スクリプトの前にテーブルがあるか
* `S` — スクリプトの前のテーブルの内容
* `st` — 始まりの状態
* `ws` — 変数と関数の呼び出しを残したままの文と、文ごとの関数の意味と、見える変数の型と、呼ぶ関数の定義。どの文がどの意味を持つかは、この定理は述べない
* `res` — 終わりの状態と、エラーで終わったときはそのエラー
* `st'` — エラーで終わったときの状態
* `e` — エラー
* `M` — 関数の意味
* `τ` — 変数の型と関数の定義
* `w` — 文 -/
theorem Jobs.reads {t : Desk} {s : Scope} {texts : List String} {cs : List Command} {s' : Scope} (h : Jobs t 0 s texts cs s') (hs : s.vars = [])
    {ms : List Meaning} (hl : ms.length = cs.length) (hP : ∀ M ∈ ms, Helpers M) {E : String → Option Bool} {S : Meaning → Tables} {st : State} :
    ∃ ws : List (Meaning × VarTypes × Original), Written t 0 s texts (ws.map (·.2)) ∧ (∀ x ∈ ws, x.1 ∈ ms) ∧
      ∀ res, Original.Ev E S st ws res →
        GoogleSql.Tree.Script.Ev E S st (ms.zip cs) res ∨ (∃ st' e, GoogleSql.Tree.Script.Ev E S st (ms.zip cs) (st', some e)) ∨
          GoogleSql.Tree.Script.Stuck E S st (ms.zip cs) ∨
          ∃ M τ w st' e, (M, τ, w) ∈ ws ∧ res = (st', some e) ∧ Original.Idle M τ (S M) st' w e := by
  obtain ⟨ws, h1, h2, h3, h4⟩ := h.original hl hP
  refine ⟨ws, h1, h2, fun res hr => hr.reads h3 fun M τ w hw n ty hn => ?_⟩
  have := h4 M τ w hw n ty hn
  simp [Scope.types, typesOf, hs] at this

/-- **The nodes made of a script permit what the script permits as it is written.**

題名: スクリプトから作ったノードがエラーを許さなければ、変数を変数として、スクリプトか、その前の操作が SQL で定義した関数の呼び出しを呼び出しとして扱う元のスクリプトが正常に終わったときの対象のテーブルの行は、どれもノードに許され、元のスクリプトのエラーは、行を変える文の中のサブクエリか外部の呼び出しが何かの行の上で起こしうるものだけである。書き直しが加えた問い合わせか分岐の条件を付けた文に許される結果が無いときは除く。元のスクリプトの意味には、行を変える文が落とす行の上のエラーを含めない

変数:
* `t` — スクリプトの読み取りに渡すもの
* `s` — 最初の文の前に見えるもの
* `texts` — ジョブの文字列
* `cs` — 読んだ文
* `s'` — 最後の文の後に見えるもの
* `helpers` — 対象のほかに、スクリプトが書いてよいテーブル
* `start` — スクリプトの前に分かっていること
* `target` — 対象のテーブル
* `final` — 対象の最後の版の名前
* `ns` — 直したノード
* `names` — 文ごとの、式を計算するノードの名前
* `its` — スクリプトより前のノードの内容
* `ws` — 変数と関数の呼び出しを残したままの文と、文ごとの関数の意味と、見える変数の型と、呼ぶ関数の定義。どの文がどの意味を持つかは、この定理は述べない
* `st` — 終わりの状態
* `rows` — 対象のテーブルの行
* `e` — 元のスクリプトのエラー
* `τ` — 変数の型と関数の定義
* `w` — 文 -/
theorem Jobs.nodes {t : Desk} {s : Scope} {texts : List String} {cs : List Command} {s' : Scope} (h : Jobs t 0 s texts cs s') (hs : s.vars = [])
    {M : String → Meaning} (hP : ∀ n, Helpers (M n)) {T : Tables} {its : List (String × GoogleSql.Tree.Item)} {helpers : List String}
    {start : GoogleSql.Tree.Names} {target final : String} {ns : List GoogleSql.Tree.Node} {names : List String}
    (hn : GoogleSql.Tree.Script.nodes helpers start target final cs = .ok (ns, names)) (hr : start.Right T its)
    (safe : ∀ e, ¬ GoogleSql.Tree.Nodes.Ev T M its ns (.error e))
    (free : ¬ GoogleSql.Tree.Script.Stuck (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] (GoogleSql.Tree.withMeaning M names cs)) :
    ∃ ws : List (Meaning × VarTypes × Original), Written t 0 s texts (ws.map (·.2)) ∧ (∀ x ∈ ws, ∃ n ∈ names, x.1 = M n) ∧
      (∀ st rows, Original.Ev (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] ws (st, none) → st.lookup target = some (some rows) →
        ∃ its', GoogleSql.Tree.Nodes.Ev T M its ns (.ok its') ∧ its'.lookup final = some (.table rows)) ∧
      ∀ st e, Original.Ev (start.has.lookup ·) (GoogleSql.Tree.before T its start) [] ws (st, some e) →
        ∃ M τ w, (M, τ, w) ∈ ws ∧ Original.Idle M τ (GoogleSql.Tree.before T its start M) st w e := by
  have hN := GoogleSql.Tree.script_nodes hP hn hr
  obtain ⟨ws, h1, h2, h3⟩ := h.reads hs (ms := names.map M) (by simpa using scriptNodes_length hn) (by simpa using fun n _ => hP n) (E := (start.has.lookup ·))
    (S := GoogleSql.Tree.before T its start) (st := [])
  refine ⟨ws, h1, fun x hx => ?_, fun st rows hw ht => ?_, fun st e hw => ?_⟩
  · obtain ⟨n, h4, h5⟩ := List.mem_map.1 (h2 x hx); exact ⟨n, h4, h5.symm⟩
  · rcases h3 _ hw with h4 | ⟨st', e, h4⟩ | h4 | ⟨_, _, _, _, _, _, h4, _⟩
    · exact (hN.1 rows).2 ⟨st, h4, ht⟩
    · obtain ⟨e', h5⟩ := hN.2.2.2 ⟨st', e, h4⟩; exact absurd h5 (safe e')
    · exact absurd h4 free
    · cases h4
  · rcases h3 _ hw with h4 | ⟨st', e', h4⟩ | h4 | ⟨M', τ, w, _, _, h4, h5, h6⟩
    · obtain ⟨e', h5⟩ := hN.2.2.2 ⟨st, e, h4⟩; exact absurd h5 (safe e')
    · obtain ⟨e'', h5⟩ := hN.2.2.2 ⟨st', e', h4⟩; exact absurd h5 (safe e'')
    · exact absurd h4 free
    · cases h5; exact ⟨M', τ, w, h4, h6⟩

end Flowtract.Translate

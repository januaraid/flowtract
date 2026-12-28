import Flowtract.GoogleSql.Tree.Script.KeysFree
import Flowtract.Translate.KeysAlong
import Flowtract.Translate.KeysTold

/-!
# Flowtract.Translate.KeysMeanwhile — the declared keys hold also while rows expire

`HoldsAlong` and `KeptAtEnd` speak of the statements as they were read, in any run of `Tree.Script.Near`. Here is what they say of the runs `step_meanwhile` speaks about (`Tree.Script.Free`), in which rows go at
any moment and every scan may miss some: what the check found of the table a key refers to stays the measure, also after some of its rows have gone.

The one case left out is a table a key refers to that the same script writes: its rows go from the state, and `Tree.Firm` excludes it. `agedPremises` tells it.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope Command State Stored KeepsKey KeysStand Firm Lasting CheckMeant CheckGiven Tables Timed Wear Shapes Decls keysOf)
open Flowtract.GoogleSql (TableKey)
open Flowtract.GoogleSql.Core (World)
open Flowtract.Adapter (RawNode)

/-- 意味: 読んだ文 `xs` を、状態 `st` から順に行い、エラーなく `st'` に終わった実行。行は、期限によってどこで消えてもよく、走査のそれぞれは、消えうる行のいくつかを欠いてよい（`Tree.Script.Free`）。次のことを仮定する。
* `safe` — この文の並びの、どの実行にもエラーが許されない。証明された正常な実行である
* `shown` — 確認の読むテーブルのどの行にも、確認が知る列の値がある
* `ages` — 期限で行が消えうるテーブルは、`gone` か `still` に挙げてある
* `kept`、`out` — `still` のテーブルを、どの文も書かず、消さない。最初の文の前にも、書かれていない
* `own` — スクリプトの変数は、期限を持たない -/
structure Expiring (D : Decls) (W : String → World) (E : String → Option Bool) (S : String → Tables) (A : Wear) (T0 : String → List Stored) (gone still : List String) (st : State) (C : Shapes) (xs : List Timed)
    (st' : State) : Prop where
  run : GoogleSql.Tree.Script.Free D W E S A st C xs (st', none)
  safe : GoogleSql.Tree.Script.Safe D W E S A st C xs
  shown : GoogleSql.Tree.Script.Shown D W E S A st C xs
  ages : ∀ n, A.age n ≠ .never → n ∈ gone ∨ n ∈ still
  kept : ∀ x ∈ xs, ∀ n ∈ still, n ∉ x.read.writes ∧ n ∉ x.read.dropped
  out : ∀ n ∈ still, st.lookup n = none
  own : ∀ n, GoogleSql.Tree.ofVariable n = true → Lasting (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 n ∧ n ∉ gone

theorem checks_given {D : Decls} {cs : List ContractDecl} (h : D.externs = externs cs) {w : World} {n : String} : CheckGiven (GoogleSql.Tree.meaning D w n) := by
  refine GoogleSql.Tree.check_given fun e he hn => ?_
  rw [h] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with hn | hn | hn
  · have := (externs_not_builtin cs e he "$equal" hn).2; rw [hn] at this; exact absurd this (by decide +kernel)
  · have := (externs_not_builtin cs e he "$not" hn).2; rw [hn] at this; exact absurd this (by decide +kernel)
  · have := (externs_not_builtin cs e he "$is_null" hn).2; rw [hn] at this; exact absurd this (by decide +kernel)

section
variable {D : Decls} {W : String → World} {E : String → Option Bool} {S : String → Tables} {A : Wear} {T0 : String → List Stored} {gone still : List String} {st st' : State} {C : Shapes} {xs : List Timed}

theorem Expiring.near {cs : List ContractDecl} (hD : D.externs = externs cs) (h : Expiring D W E S A T0 gone still st C xs st') :
    GoogleSql.Tree.Script.Near (GoogleSql.Tree.everSeen S (xs.map (·.node))) gone still st (xs.map fun x => (GoogleSql.Tree.meaning D (W x.node) x.node, x.read)) st' :=
  GoogleSql.Tree.Script.Free.near (fun _ _ => checks_given hD) h.ages (fun _ hx => List.mem_map_of_mem hx) h.kept h.out h.safe h.shown h.run
end

/-- **`HoldsAlong`, for the runs in which rows expire.**

意味: `HoldsAlong` の述べることが、行が期限でどこで消える実行（`Expiring`）についても言えること。指すテーブルをスクリプトが書かないなら、行は、確認が見つけた、消える前の行 `T0` を含めて、キーを守る。 -/
def HoldsMeanwhile (D : Decls) (desk : String → Desk) (raw : RawNode) (w : Script) : Prop :=
  ∀ cs s, Jobs (desk w.path) 0 w.before w.texts cs s → ∃ zs, cs = zs.flatMap (·.does.1) ∧ (∀ z, JobIn (desk w.path) 0 w.before w.texts z ↔ z ∈ zs) ∧
    ∀ as bs c, zs = as ++ bs → (∀ z bs', bs = z :: bs' → c = z.before) → (bs = [] → c = s) →
      ∀ t ∈ c.tables, ∀ k, Standing (desk w.path).env (StartsWith raw) as.reverse t.name k → (∀ r, k.refers = some r → (c.columns? r.1).isSome = true) → c.pending t k = false →
        ∀ W E S A T0 gone still st C xs st', xs.map (·.read) = w.first ++ as.flatMap (·.does.1) → Expiring D W E S A T0 gone still st C xs st' →
          Lasting (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 t.name → Firm (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 gone still k →
          (∀ u ∈ w.before.tables, ∀ k ∈ keysOf w.before.known true u.name [] [] w.before.keys, k.refers = none → u.name ∉ raw.rewritten → KeepsKey T0 w.before u k st) → KeepsKey T0 c t k st'

/-- 意味: `KeptAtEnd` の述べることが、行が期限でどこで消える実行（`Expiring`）についても言えること。 -/
def EndsMeanwhile (D : Decls) (desk : String → Desk) (there : GoogleSql.Tree.Surroundings) (raw : RawNode) (t : String) (k : TableKey) : Prop :=
  ∀ path before texts, Sent desk there raw path before texts → ∃ cs s, Jobs (desk path) 0 before texts cs s ∧
    ∀ others, (raw.kind = .operation → t = raw.name ∨ t ∈ others) →
      ∀ W E S A T0 gone still st C xs st', xs.map (·.read) = cs ++ s.lastChecks (if raw.kind = .operation then raw.lateOn others else raw.late) → Expiring D W E S A T0 gone still st C xs st' →
        KeysStand (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 gone still before st →
        ∀ u, s.table? t = some u → Lasting (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 u.name → Firm (GoogleSql.Tree.everSeen S (xs.map (·.node))) T0 gone still k → KeepsKey T0 s u k st'

theorem HoldsAlong.meanwhile {D : Decls} {cs : List ContractDecl} (hD : D.externs = externs cs) {desk : String → Desk} {raw : RawNode} {w : Script} (h : HoldsAlong desk raw w) : HoldsMeanwhile D desk raw w := by
  intro cs s hj
  obtain ⟨zs, a, b, hz⟩ := h cs s hj
  refine ⟨zs, a, b, fun as bs c e1 e2 e3 t ht k h1 h2 h3 W E S A T0 gone still st C xs st' hx hr h4 h5 h6 => ?_⟩
  refine hz as bs c e1 e2 e3 t ht k h1 h2 h3 _ T0 gone still st st' (xs.map fun x => (GoogleSql.Tree.meaning D (W x.node) x.node, x.read)) (by rw [List.map_map]; exact hx) (fun x hx => ?_) hr.own h4 h5 h6 (hr.near hD)
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact checks_declared hD

theorem KeptAtEnd.meanwhile {D : Decls} {cs : List ContractDecl} (hD : D.externs = externs cs) {desk : String → Desk} {there : GoogleSql.Tree.Surroundings} {raw : RawNode} {t : String} {k : TableKey}
    (h : KeptAtEnd desk there raw t k) : EndsMeanwhile D desk there raw t k := by
  intro path before texts hs
  obtain ⟨cs, s, hj, hz⟩ := h path before texts hs
  refine ⟨cs, s, hj, fun others ho W E S A T0 gone still st C xs st' hx hr hk u hu h1 h2 => ?_⟩
  refine hz others ho _ T0 gone still st st' (xs.map fun x => (GoogleSql.Tree.meaning D (W x.node) x.node, x.read)) (by rw [List.map_map]; exact hx) (fun x hx => ?_) hr.own hk (hr.near hD) u hu h1 h2
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact checks_declared hD

/-- **`step_keys_hold`, for the runs in which rows expire.**

題名: 渡された変換のどのスクリプトでも、行が期限でどこで消えても、宣言されたキーは、在ると数える間、確認が見つけた行について守られているか、実行がそこまで進まない

`step_keys_hold` と同じことを、`step_meanwhile` の述べる実行（`Tree.Script.Free`）について言う。走査は、消えうる行のいくつかを欠いてよく、文のあいだに行が消えてよい。だから、確認の走査が行を欠いたために通っただけ、ということは無い。正常な実行が証明されていれば、確認は、在るとおりの行でも通る。

述べていないこと: スクリプトが自分で書くテーブルを指す外部キー（`Tree.Firm`）。仮定することは `HoldsAlong` と `Expiring` に挙げる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_meanwhile {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ raw ∈ rep.reading.extraction.content.nodes, ∀ tables moved b w p,
        Chosen (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) tables moved raw b w → HoldsMeanwhile (d.caseDecls cs p) (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) raw w := by
  obtain ⟨rep, ds, cs, h1, h2, h3, h4⟩ := step_keys_hold h
  exact ⟨rep, ds, cs, h1, h2, h3, fun raw hr tables moved b w p hc => (h4 raw hr tables moved b w hc).meanwhile rfl⟩

/-! ## Which readings the last check covers -/

theorem askedLast_ok {t : String} {k : TableKey} {p : String} : ∀ {ds : List Done}, askedLast t k p ds = true → ∃ later a earlier, ds = later ++ a :: earlier ∧ a.asks t k = true ∧ t ∉ a.raw.rewritten ∧
    (∀ x ∈ a :: later, x.writesTo p = false) ∧ ∀ x ∈ later, x.writesTo t = false
  | [], h => by cases h
  | a :: ds, h => by
    simp only [askedLast, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h2
      exact ⟨[], a, ds, rfl, h2.1, h2.2, fun x hx => by rw [List.mem_singleton.1 hx]; exact h1, fun _ hx => absurd hx List.not_mem_nil⟩
    · rename_i h3
      obtain ⟨later, b, earlier, rfl, h4, h5, h6, h7⟩ := askedLast_ok h2
      refine ⟨a :: later, b, earlier, rfl, h4, h5, fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact h6 _ List.mem_cons_self
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact h1
          · exact h6 x (List.mem_cons_of_mem _ hx)
      · rcases List.mem_cons.1 hx with rfl | hx
        · simpa using h3
        · exact h7 x hx

/-- **A foreign key to a table whose rows expire is checked against all rows a later reading can still find, or it is told.**

題名: 指すテーブルの行が期限で消えうる外部キーは、読む前に、消える前の行について確かめてあるか、前提に挙げてある

在りうるどの外部キーについても、また、両方のテーブルを読むか書くどのノード `e` についても、次のどちらかである。
* `e` までで、テーブルを最後に書いたノード `a` が、どの実行でも、行がどこで消えても、終わりに、キーを行が守ることを確かめてある（`EndsMeanwhile`）。`a` も、その後のノードも、指すテーブルを書かない。だから、確認が見つけた、指される行は、モデルの後の走査のどれもが、欠いても、見つけてもよい行である
* そのキーと、指すテーブルを名指す前提が、渡された前提に載っている

述べていないこと: BigQuery がキーに頼って返す結果が、指される行が在るときの結果であること。信頼の境界である。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_aged {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧
      ∀ t k r, (t, k) ∈ keysMet done → k.refers = some r → agesIn done r.1 = true → ∀ before e after, done = before ++ e :: after → e.nearBoth done t r.1 = true →
        (∃ earlier a later tables, before ++ [e] = earlier ++ a :: later ∧ (∀ x ∈ a :: later, x.writesTo r.1 = false) ∧ (∀ x ∈ later, x.writesTo t = false) ∧ t ∉ a.raw.rewritten ∧
          Sending (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env tables a.raw) (aroundTables a.raw tables) a.raw ∧
          ∀ p, EndsMeanwhile (d.caseDecls f.contracts p) (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env tables a.raw) (aroundTables a.raw tables) a.raw t k) ∨
        ∃ n, (n, GoogleSql.agedText t k r.1) ∈ d.statementPremises := by
  obtain ⟨f, ds, done, h1, h2, -, -, -, -, h3, -⟩ := step_told h
  refine ⟨f, ds, done, h1, h2, fun t k r hk hr ha before e after hd hn => ?_⟩
  cases hc : askedLast t k r.1 (before ++ [e]).reverse with
  | true =>
    obtain ⟨later, a, earlier, e1, h4, h5, h6, h7⟩ := askedLast_ok hc
    have e2 : before ++ [e] = earlier.reverse ++ a :: later.reverse := by
      rw [← List.reverse_reverse (before ++ [e]), e1]; simp
    have hm : a ∈ done := by
      have : a ∈ before ++ [e] := by rw [e2]; simp
      rw [hd]
      rcases List.mem_append.1 this with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton.1 h]; simp
    obtain ⟨tables, h8, h9⟩ := h3 a hm t k h4
    exact .inl ⟨_, a, _, tables, e2, fun x hx => h6 x (by simpa using hx), fun x hx => h7 x (by simpa using hx), h5, h8, fun p => h9.meanwhile rfl⟩
  | false =>
    refine .inr ?_
    have hx : (e, before.length) ∈ done.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by rw [hd]; simp)
    have ht : (done.take (before.length + 1)).reverse = (before ++ [e]).reverse := by
      rw [hd, List.append_cons, List.take_left' (by simp)]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun x : Done × Nat => x.1.nearBoth done t r.1 && !askedLast t k r.1 (done.take (x.2 + 1)).reverse) |>.2 ⟨_, hx, by
      simp only [ht, hn, hc]; rfl⟩)
    refine ⟨y.1.raw.name, h2.keyed ?_⟩
    unfold keyPremises
    have : (y.1.raw.name, GoogleSql.agedText t k r.1) ∈ agedPremises done := by
      refine List.mem_filterMap.2 ⟨(t, k), hk, ?_⟩
      simp only [hr, Option.bind_some, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, agedReader?, hy, Option.map_some]
    exact List.mem_append_left _ (List.mem_append_right _ this)

end Flowtract.Translate

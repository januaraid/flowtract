import Flowtract.GoogleSql.Tree.Script.KeysStand
import Flowtract.Translate.Copied
import Flowtract.Translate.Rollback

/-!
# Flowtract.Translate.KeysHold — the known keys hold at every place between two statements of a script that was read

`Tree.item_keys` speaks of one statement. Here is the same for the statements of a script in their order, and for the scripts of a delivered translation.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope Command State KeysStand CheckMeant Lasting Tables Meaning Stored)

/-- 意味: スクリプトの文がすることの初めの部分 `cs` が、行が途中で消える実行も含めて、どの実行でも、エラーなく終わったとき（`Tree.Script.Near`）、`before` で在ると分かっていたキーを行が守っていたなら、`after` で在ると分かっているキーを行が守ること。 -/
def KeepsKeys (before : Scope) (cs : List Command) (after : Scope) : Prop :=
  ∀ (S : Meaning → Tables) (T0 : String → List Stored) (gone still : List String) (st st' : State) (xs : List (Meaning × Command)), xs.map (·.2) = cs →
    (∀ x ∈ xs, CheckMeant x.1) → (∀ n, GoogleSql.Tree.ofVariable n = true → Lasting S T0 n ∧ n ∉ gone) → KeysStand S T0 gone still before st →
    GoogleSql.Tree.Script.Near S gone still st xs st' → KeysStand S T0 gone still after st'

theorem command_append {E : String → Option Bool} {S : Meaning → Tables} : ∀ {ws us : List (Meaning × Command)} {st st' : State}, GoogleSql.Tree.Script.Ev E S st (ws ++ us) (st', none) →
    ∃ st1, GoogleSql.Tree.Script.Ev E S st ws (st1, none) ∧ GoogleSql.Tree.Script.Ev E S st1 us (st', none)
  | [], _, st, _, h => ⟨st, .done, h⟩
  | _ :: _, _, _, _, h => by
    cases h with
    | next h1 h2 => obtain ⟨st1, h3, h4⟩ := command_append h2; exact ⟨st1, .next h1 h3, h4⟩

theorem KeepsKeys.nil {s : Scope} : KeepsKeys s [] s := fun _ _ _ _ _ _ xs hx _ _ hk hr => by
  cases xs with
  | nil => cases hr; exact hk
  | cons => cases hx

theorem KeepsKeys.trans {a b c : Scope} {cs cs' : List Command} (h : KeepsKeys a cs b) (h' : KeepsKeys b cs' c) : KeepsKeys a (cs ++ cs') c := by
  intro S T0 gone still st st' xs hx hM hv hk hr
  obtain ⟨x1, x2, rfl, e1, e2⟩ := List.map_eq_append_iff.1 hx
  obtain ⟨st1, r1, r2⟩ := hr.split
  exact h' S T0 gone still st1 st' x2 e2 (fun x hx => hM x (List.mem_append_right _ hx)) hv (h S T0 gone still st st1 x1 e1 (fun x hx => hM x (List.mem_append_left _ hx)) hv hk r1) r2

theorem KeepsKeys.nextJob {a b : Scope} {cs : List Command} (h : KeepsKeys a cs b) : KeepsKeys a cs b.nextJob :=
  fun S T0 gone still st st' xs hx hM hv hk hr => (h S T0 gone still st st' xs hx hM hv hk hr).nextJob

theorem reads_keys {t : Desk} {s : Scope} {it : GoogleSql.Tree.Script.Item} {m : Proto.Msg} {x : List Command × Scope} (h : t.reads s it m = .ok x) : KeepsKeys s x.1 x.2 :=
  fun _ _ _ _ _ _ _ hx hM hv hk hr => GoogleSql.Tree.item_near (Desk.reads_ok h) hx hM (fun _ h => h) hv hk hr

theorem Items.keys {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') : KeepsKeys s cs s' := by
  induction h with
  | nil => exact .nil
  | cons _ _ h3 _ ih => exact (reads_keys h3).trans ih

theorem ItemIn.keys {t : Desk} {j k : Nat} {s : Scope} {its z} (hz : ItemIn t j k s its z) : ∀ {cs s'}, Items t j k s its cs s' →
    ∃ a b, cs = a ++ (z.does.1 ++ b) ∧ KeepsKeys s a z.before := by
  induction hz with
  | here h1 h2 h3 =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      exact ⟨[], _, rfl, .nil⟩
  | later h1 h2 h3 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      obtain ⟨a, b, rfl, k⟩ := ih a4
      exact ⟨_ ++ a, b, (List.append_assoc ..).symm, (reads_keys h3).trans k⟩

theorem Jobs.keys {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') : KeepsKeys s cs s' := by
  induction h with
  | nil => exact .nil
  | cons _ _ _ h4 _ ih => exact h4.keys.nextJob.trans ih

theorem JobIn.keys {t : Desk} {j : Nat} {s : Scope} {texts z} (hz : JobIn t j s texts z) : ∀ {cs s'}, Jobs t j s texts cs s' →
    ∃ a b, cs = a ++ (z.does.1 ++ b) ∧ KeepsKeys s a z.before := by
  have items : ∀ {j k s its cs s'}, Items t j k s its cs s' → ∀ {cs2 s2}, Items t j k s its cs2 s2 → cs = cs2 := by
    intro j k s its cs s' h
    induction h with
    | nil => intro _ _ h; cases h; rfl
    | cons h1 h2 h3 _ ih =>
      intro _ _ h
      cases h with
      | cons a1 a2 a3 a4 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        rw [ih a4]
  induction hz with
  | here h1 h2 h3 hz =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      obtain ⟨a, b, rfl, k⟩ := hz.keys a4
      exact ⟨a, b ++ _, by simp only [List.append_assoc]; rfl, k⟩
  | later h1 h2 h3 h4 _ ih =>
    intro _ _ h
    cases h with
    | cons a1 a2 a3 a4 a5 =>
      cases h1.symm.trans a1
      cases answered_unique h2 a2
      cases h3.symm.trans a3
      cases h4.unique a4
      cases items h4 a4
      obtain ⟨a, b, rfl, k⟩ := ih a5
      exact ⟨_ ++ a, b, (List.append_assoc ..).symm, h4.keys.nextJob.trans k⟩

/-- What a script leaves has no key that cannot be asked. -/
theorem left_seen {n : Adapter.RawNode} {s : Scope} (hg : s.given = []) (h : keyUnseen? n s = none) : ∀ u ∈ s.tables, ∀ k ∈ GoogleSql.Tree.keysOf s.known true u.name [] [] s.keys, (s.keyCheck u k).isSome = true := by
  intro u hu k hk
  have h1 := List.head?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).1
  refine GoogleSql.Tree.check_seen.2 fun r hr => Classical.byContradiction fun hn => ?_
  refine List.not_mem_nil (a := (u.name, r.1)) (h1 ▸ List.mem_flatMap.2 ⟨u, hu, List.mem_filterMap.2 ⟨k, List.mem_eraseDups.2 hk, ?_⟩⟩)
  have hp : s.pending u k = false := by simp [Scope.pending, hg]
  simp only [hp, hr, Option.bind_some, hn, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- 題名: ほかの要素が宣言するキーも、スクリプトの残すテーブルに列がそろっていれば、最後の文の後に確かめられる

変数:
* `n` — ノード
* `s` — 最後の文の後に見えるもの
* `x` — ほかの要素が宣言するキーと、そのテーブル
* `t` — そのテーブル -/
theorem late_seen {n : Adapter.RawNode} {s : Scope} (h : keyUnseen? n s = none) {x : String × GoogleSql.TableKey} (hx : x ∈ n.lateOn (s.tables.map (·.name))) {t : GoogleSql.Tree.ScopeTable} (ht : s.table? x.1 = some t)
    (hc : t.hasColumns x.2.columns = true) : (s.keyCheck t x.2).isSome = true := by
  have h1 := List.findSome?_eq_none_iff.1 (Option.or_eq_none_iff.1 h).2 x hx
  rw [ht, Option.filter_some, ite_eq_left hc, Option.bind_some] at h1
  refine GoogleSql.Tree.check_seen.2 fun r hr => Classical.byContradiction fun hn => ?_
  rw [hr, Option.bind_some, ite_eq_right hn] at h1
  cases h1

/-- 意味: スクリプトのどの文の前でも後でも、また、最後の文の後でも、最初の文の前に在ったキーを行が守っていたなら、そこで在ると分かっているどのキーも行が守ること（`KeepsKeys`）。最後の文の後には、契約の述べる処理の途中にあるキー（`Scope.pending`）は無く、指すテーブルの見えない外部キーも無い。 -/
def KeysBetween (t : Desk) (before : Scope) (texts : List String) : Prop := ∃ cs s, Jobs t 0 before texts cs s ∧ s.given = [] ∧ KeepsKeys before cs s ∧ (∀ u ∈ s.tables, ∀ k ∈ GoogleSql.Tree.keysOf s.known true u.name [] [] s.keys, (s.keyCheck u k).isSome = true) ∧
  ∀ z, JobIn t 0 before texts z → ∃ a b, cs = a ++ (z.does.1 ++ b) ∧ KeepsKeys before a z.before ∧ KeepsKeys before (a ++ z.does.1) z.does.2

/-- 題名: 渡された変換のどのスクリプトでも、最初の文の前に在ったキーを行が守っていたなら、文と文の間のどこでも、在ると分かっているどのキーも、行が守っている。契約の述べる処理の途中にあるキーと、期限で行が消えることは除く

最初の文の前のことは `step_keys_first` が、ほかの要素が宣言するキーのことは `Tree.last_keys` が述べる。除くキーは `Tree.KeysStand` に挙げてある。

述べていないこと: 期限で行が消えることを書き加えた後の文の並びのこと（行が消えても守られるのは、指すテーブルの行が消えないキーである。`Tree.keys_lost`）。複製の上で行う文（`Tree.onCopies`）のこと。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    EveryNode sha i d (OfScripts i d KeysBetween) := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_passes h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, hp⟩ := hn n hn'
  refine ⟨raw, a1, a2, fun hq => ?_⟩
  obtain ⟨tables, hs, hp⟩ := hp hq
  refine ⟨tables, hs, fun path before texts ht => ?_⟩
  obtain ⟨cs, s, own, hj, ⟨e, extra, scopes, -, -, hm, hc⟩, -⟩ := hp path before texts ht
  have hu := checkScopes_ok hc hm
  refine ⟨cs, s, hj, hu.2.2.2.2.1, hj.keys, left_seen hu.2.2.2.2.1 hu.2.2.2.2.2, fun z hz => ?_⟩
  obtain ⟨a, b, e, k⟩ := hz.keys hj
  exact ⟨a, b, e, k, k.trans fun _ _ _ _ _ _ _ hx hM hv hk hr => GoogleSql.Tree.item_near hz.does hx hM (fun _ h => h) hv hk hr⟩

/-- 題名: 確認の ASSERT が使う等号、NOT、IS NULL は、どの契約を宣言していても、GoogleSQL の意味を持つ

変数:
* `D` — 宣言。外部の処理は、契約 `cs` から作ったものである
* `cs` — 契約の並び
* `w` — 世界
* `n` — ノードの名前 -/
theorem checks_declared {D : GoogleSql.Tree.Decls} {cs : List ContractDecl} (h : D.externs = externs cs) {w : GoogleSql.Core.World} {n : String} : CheckMeant (GoogleSql.Tree.meaning D w n) := by
  refine GoogleSql.Tree.check_meant fun e he hn => ?_
  rw [h] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with hn | hn | hn
  · have := (externs_not_builtin cs e he "$equal" hn).2; rw [hn] at this; exact absurd this (by decide +kernel)
  · have := (externs_not_builtin cs e he "$not" hn).2; rw [hn] at this; exact absurd this (by decide +kernel)
  · have := (externs_not_builtin cs e he "$is_null" hn).2; rw [hn] at this; exact absurd this (by decide +kernel)

end Flowtract.Translate

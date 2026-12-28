import Flowtract.Translate.KeysAlong
import Flowtract.Translate.KeysTold
import Flowtract.GoogleSql.Tree.Script.Expiries

/-!
# Flowtract.Translate.KeysFound — every key that a statement of a delivered translation declares is found

Which keys the project declares is searched for in the texts of its entries (`Adapter.declaredKeys`), because a node has to know the keys that other entries give to its tables. For the entries whose statements
the analyzer resolved the search can be compared with the answers. Here the reference is `KeyStanding`: which key is there after the last statement, said from the resolved statements alone. No function by which Flowtract finds keys is in it.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (KeyFact keysOf)
open Flowtract.GoogleSql (TableKey)

/-- Knowing more keys before the first statement takes no key away. -/
theorem keysOf_known {known known' : List (String × TableKey)} (hs : known ⊆ known') {ends : Bool} : ∀ {l : List (String × KeyFact)} {t gone over}, keysOf known ends t gone over l ⊆ keysOf known' ends t gone over l
  | [], t, gone, over => fun k h => by
    obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
    exact List.mem_filterMap.2 ⟨x, hs hx, h⟩
  | (n, f) :: l, t, gone, over => fun k h => by
    unfold keysOf at h ⊢
    dsimp only at h ⊢
    split
    · rename_i hn
      rw [ite_eq_left hn] at h
      exact keysOf_known hs h
    · rename_i hn
      rw [ite_eq_right hn] at h
      cases f with
      | fresh => exact h
      | took s => exact keysOf_known hs h
      | unsure => exact keysOf_known hs h
      | touched => exact keysOf_known hs h
      | refers =>
        rcases List.mem_append.1 h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (keysOf_known hs h)
      | key k cs =>
        cases cs with
        | none => exact keysOf_known hs h
        | some cs =>
          cases k with
          | some _ => exact keysOf_known hs h
          | none =>
            rcases List.mem_append.1 h with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (keysOf_known hs h)

/-- **What a script leaves declared is among what the search in the texts found, wherever it can be there before a statement that counts on it.**

題名: 渡された変換では、読んだ文が宣言し、スクリプトの最後の文の後にも在るどのキーも、実行の前から在りうるテーブルか、LIKE、COPY、CLONE の元のものなら、成果物の文字列から見つけたキーの中に在るか、どの文も行を読まないテーブルのもので、どの実行も最後に確かめる

どのキーが在るかは、解析器の答えた文だけから言う（`KeyStanding`）。文 `zs` は、スクリプトの読んだ文のすべてを、順に並べたものである。文字列から見つける規則（`Adapter.declaredKeys`）が、依存閉包の中の文の宣言を 1 つでも落とし、変換がそれを断らなければ、この命題は偽になる。
スクリプトの中で作り直すテーブルのキーは、見つける規則によらず、答えから数える（`step_keys_hold`）。

述べていないこと: 依存閉包の外の要素の文が宣言するキー。それは解析器に渡さないので、照らす答えが無い。後の文が消したキーと、途中で失敗した実行が残したキー。契約の述べる処理が宣言するキー。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_found {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧ ∀ e ∈ done, queryOnly e.raw = false →
      ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
        ∃ zs s, Trail (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env before zs s ∧
          (∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z ↔ z ∈ zs) ∧
          ∀ t k, KeyStanding (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env (StartsWith e.raw) zs.reverse t k →
            ∀ e' ∈ done, t ∈ e'.there ++ (e'.keys.flatMap (GoogleSql.Tree.tookKeys true)).map (·.2) → (t, k) ∈ e'.raw.known ∨ (e'.asks t k = true ∧ e'.leavesUnread done t = true) := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  have hk := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2).1
  refine ⟨f, ds, done, hf.report, hd, fun e he hq path before texts ht => ?_⟩
  obtain ⟨h1, -, -⟩ := hd.free e he hq
  obtain ⟨cs, s, hj, hn, -⟩ := h1.2 path before texts ht
  obtain ⟨zs, a, -, b⟩ := hj.trail
  refine ⟨zs, s, a, b, fun t k hs e' he' ht' => left_known hk he' ht' (List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨s.keys, hn.keys, ?_⟩⟩)⟩
  have hbase : Tracks (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env (StartsWith e.raw) [] before := by
    refine ⟨fun t k h => ?_, fun u n cs hm => ?_⟩
    · cases h with
      | first h => rw [ht.known]; cases ht <;> exact starts_known h
    · cases ht <;> cases hm
  have := (a.follows hbase).found t k (by simpa using hs)
  rw [hj.known, ht.known] at this
  exact keysOf_known (fun _ hx => (List.mem_filter.1 hx).1) this

/-! ## The key that is written in a CREATE TABLE IF NOT EXISTS

`KeyStanding` does not have it: whether the statement makes the table, and with it the key, depends on the run. It can be there after the script all the same, in the runs in which the table was missing. -/

section
open Flowtract.GoogleSql.Tree (Env RawTable KeyFact)

variable {env : Env} {t : String} {k : TableKey}

/-- 意味: 文 `zs` のどれも、テーブル `t` のキー `k` を無くしうるものでなく、どの文の前でも、テーブルが、消されたか、まだ無いと分かっているものでないこと。 -/
def KeySpared (env : Env) (t : String) (k : TableKey) (zs : List ReadItem) : Prop := ∀ z ∈ zs, z.before.Stands t k ∧ ∀ r, z.Writes env r → ¬ r.MayEnd t k

/-- What no statement ends is counted to the end, whatever was known before. -/
theorem Trail.spared {known : List (String × TableKey)} {s s' : GoogleSql.Tree.Scope} {zs : List ReadItem} (h : Trail env s zs s') :
    KeySpared env t k zs → k ∈ keysOf known true t [] [] s.keys → k ∈ keysOf known true t [] [] s'.keys := by
  induction h with
  | nil => exact fun _ h => h
  | @item z zs s' h1 _ ih =>
    intro hs hk
    refine ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) ?_
    obtain ⟨g1, g2⟩ := hs z List.mem_cons_self
    obtain ⟨e1, e2⟩ := GoogleSql.Tree.item_keysLeft h1
    by_cases hw : ∃ r, z.Writes env r
    · obtain ⟨r, hr⟩ := hw
      rcases e1 _ hr with ⟨joined, y, a, b⟩ | ⟨-, b⟩
      · rw [b]; exact GoogleSql.Tree.commands_kept a g1 hk (g2 r hr)
      · rw [b]; exact hk
    · rw [e2 fun r hr => hw ⟨r, hr⟩]; exact hk
  | job _ ih => exact fun hs hk => ih hs hk

theorem Trail.tail {z : ReadItem} {zs : List ReadItem} {s s' : GoogleSql.Tree.Scope} (h : Trail env s (z :: zs) s') : z.item.read env z.before z.answer = .ok z.does ∧ Trail env z.does.2 zs s' := by
  generalize e : z :: zs = ys at h
  induction h with
  | nil => cases e
  | item h1 h2 => cases e; exact ⟨h1, h2⟩
  | job _ ih => exact ih e

/-- A key that would still be there if the table had had it before the first statement is counted once a CREATE TABLE IF NOT EXISTS that may have made the table is added as the oldest fact. -/
theorem keysOf_oldest {known : List (String × TableKey)} {t : String} {cs : List String} : ∀ {l : List (String × KeyFact)} {u gone over},
    (⟨none, cs, none⟩ : TableKey) ∈ keysOf ((t, ⟨none, cs, none⟩) :: known) true u gone over l →
    (⟨none, cs, none⟩ : TableKey) ∈ keysOf known true u gone over (l ++ [(t, .unsure), (t, .key none (some cs))])
  | [], u, gone, over => fun h => by
    obtain ⟨⟨x, k⟩, hx, h⟩ := List.mem_filterMap.1 h
    split at h
    · rename_i hc
      obtain rfl : k = _ := Option.some.inj h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      rcases List.mem_cons.1 hx with hx | hx
      · cases hx
        simp only [List.nil_append, keysOf, hc.1.1, ne_eq, not_true_eq_false, ↓reduceIte, hc.1.2, Bool.false_eq_true]
        exact List.mem_append_left _ (List.mem_singleton_self _)
      · refine GoogleSql.Tree.keysOf_append (l := []) (fun y hy => ?_) (List.mem_filterMap.2 ⟨(x, _), hx, ?_⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact .inl rfl
          · exact .inr ⟨_, rfl⟩
        · simp only [hc, Bool.not_false, Bool.and_self, ↓reduceIte, decide_true]
    · cases h
  | (n, f) :: l, u, gone, over => fun h => by
    rw [List.cons_append]
    unfold keysOf at h ⊢
    dsimp only at h ⊢
    split
    · rename_i hn; rw [ite_eq_left hn] at h; exact keysOf_oldest h
    · rename_i hn
      rw [ite_eq_right hn] at h
      cases f with
      | fresh => cases h
      | took | unsure | touched => exact keysOf_oldest h
      | refers to places ts cols =>
        rcases List.mem_append.1 h with h | h
        · exfalso
          split at h
          · split at h
            · cases List.mem_singleton.1 h
            · cases h
          · cases h
        · exact List.mem_append_right _ (keysOf_oldest h)
      | key m b =>
        cases b with
        | none => exact keysOf_oldest h
        | some cs' =>
          cases m with
          | some => exact keysOf_oldest h
          | none => exact (List.mem_append.1 h).elim (List.mem_append_left _) fun h => List.mem_append_right _ (keysOf_oldest h)

/-- The statement is read as one that may make the table. -/
theorem created_keys {s : GoogleSql.Tree.Scope} {c : RawTable} {place : Option String} {joined : List (GoogleSql.Tree.Col × String)} {x : List GoogleSql.Tree.Command × GoogleSql.Tree.Scope}
    (h : (GoogleSql.Tree.RawStmt.create c).commands s place joined = .ok x) (hd : s.does c) (hp : c.1.2.2.2.1.isSome = true) : x.2.keys = s.madeKeys c := by
  rcases GoogleSql.Tree.create_keys h with ⟨-, e⟩ | e
  · unfold GoogleSql.Tree.RawStmt.commands at h
    dsimp only at h
    split at h
    · rename_i hi; rw [hd.1] at hi; cases hi
    split at h
    · rename_i ho
      obtain ⟨-, -, _, -, hm⟩ := GoogleSql.Tree.Scope.beginOf_ok h
      rcases hm with ⟨-, hb⟩ | ⟨o, _, -, hm⟩
      · exact absurd ⟨ho, hb⟩ hd.2
      · have hf := hm.first
        unfold GoogleSql.Tree.Scope.openFault? at hf
        rw [hp] at hf
        split at hf
        · cases hf
        · simp at hf
    · obtain ⟨y, -, rfl⟩ := GoogleSql.Tree.map_ok.1 h; rfl
  · exact e

/-- **A primary key that a CREATE TABLE IF NOT EXISTS declares is counted after it**, unless the script has made the table or an earlier statement can have ended the key. -/
theorem kept_counted {known : List (String × TableKey)} {s : GoogleSql.Tree.Scope} {c : RawTable} {p} {place : Option String} {joined : List (GoogleSql.Tree.Col × String)} {x : List GoogleSql.Tree.Command × GoogleSql.Tree.Scope}
    (h : (GoogleSql.Tree.RawStmt.create c).commands s place joined = .ok x) (hd : s.does c) (hg : GoogleSql.Tree.pathName c.1.1.2.1 ∉ s.given) (hp : c.1.2.2.2.1 = some p) (hc : c.1.1.2.2.2 = "CREATE_IF_NOT_EXISTS")
    (hm : (s.table? (GoogleSql.Tree.pathName c.1.1.2.1)).any (·.made) = false)
    (hs : s.lacks (GoogleSql.Tree.pathName c.1.1.2.1) = true ∨ (⟨none, p.2.2.2.2, none⟩ : TableKey) ∈ keysOf ((GoogleSql.Tree.pathName c.1.1.2.1, ⟨none, p.2.2.2.2, none⟩) :: known) true (GoogleSql.Tree.pathName c.1.1.2.1) [] [] s.keys) :
    (⟨none, p.2.2.2.2, none⟩ : TableKey) ∈ keysOf known true (GoogleSql.Tree.pathName c.1.1.2.1) [] [] x.2.keys := by
  rw [created_keys h hd (by rw [hp]; rfl)]
  have here : ∀ {n cs l}, (⟨none, cs, none⟩ : TableKey) ∈ keysOf known true n [] [] ((n, KeyFact.key none (some cs)) :: l) := by
    intro n cs l; unfold keysOf; simp
  unfold GoogleSql.Tree.Scope.madeKeys
  dsimp only
  rw [hp]
  simp only [List.contains_iff_mem, hg, ↓reduceIte, hc, beq_self_eq_true, Bool.true_and, hm, Bool.false_eq_true, Option.toList_some, List.map_cons, List.map_nil]
  split
  · rename_i ht
    refine keysOf_oldest (hs.resolve_left fun hl => ?_)
    unfold GoogleSql.Tree.Scope.lacks at hl
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hl
    rw [hl.1] at ht; cases ht
  split
  · exact GoogleSql.Tree.keysOf_cons here GoogleSql.Tree.spares_unsure
  · rw [List.append_assoc]
    refine GoogleSql.Tree.keysOf_prepend here fun y hy => ?_
    split at hy
    · obtain ⟨_, -, hy⟩ := List.mem_flatMap.1 hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨fun _ => ⟨nofun, nofun, nofun⟩, nofun⟩
      · exact GoogleSql.Tree.spares_key
    · cases hy

end

/-- **The same for the primary key that is written in a CREATE TABLE IF NOT EXISTS.**

題名: 渡された変換では、CREATE TABLE IF NOT EXISTS に書かれた主キーも、ほかの文が無くしうるものでなければ、実行の前から在りうるテーブルのものなら、成果物の文字列から見つけたキーの中に在るか、どの文も行を読まないテーブルのもので、どの実行も最後に確かめる

この文がテーブルを作るか、したがって主キーが在るかは、実行による。だから `step_keys_found` の述べるキー（`KeyStanding`）には入らない。ここでは、文が作る実行のことを述べる。`xs` は文の前の文、`ys` は後の文である。

除くもの: 必ず何もしない文（`Scope.does`）と、スクリプトが先に作ったテーブルについての文。どちらでも、書かれた主キーは加わらない。契約の述べる処理が書くテーブル（`Scope.given`）。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_kept_keys_found {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ f ds done, i.reading.report = some f.static.report ∧ Finished ds i.responses f d done ∧ ∀ e ∈ done, queryOnly e.raw = false →
      ∀ path before texts, Sent (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw) (aroundTables e.raw e.tables) e.raw path before texts →
        ∃ zs s, Trail (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env before zs s ∧
          (∀ z, JobIn (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path) 0 before texts z ↔ z ∈ zs) ∧
          ∀ xs z ys c p t k, zs = xs ++ z :: ys → z.Writes (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env (.create c) →
            c.1.1.2.2.2 = "CREATE_IF_NOT_EXISTS" → c.1.2.2.2.1 = some p → t = GoogleSql.Tree.pathName c.1.1.2.1 → k = ⟨none, p.2.2.2.2, none⟩ →
            z.before.does c → t ∉ z.before.given → (z.before.table? t).any (·.made) = false →
            (z.before.lacks t = true ∨ KeySpared (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env t k xs) →
            KeySpared (deskOf ds i.responses f.contracts (d.treeDecls f.contracts).env e.tables e.raw path).env t k ys →
            ∀ e' ∈ done, t ∈ e'.there ++ (e'.keys.flatMap (GoogleSql.Tree.tookKeys true)).map (·.2) → (t, k) ∈ e'.raw.known ∨ (e'.asks t k = true ∧ e'.leavesUnread done t = true) := by
  obtain ⟨f, ds, done, hf, -, hd⟩ := run_noted (step_done h)
  obtain ⟨_, hc, -⟩ := hd.fits
  unfold crossFault? at hc
  have hk := (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 (Option.or_eq_none_iff.1 hc).2).2).1
  refine ⟨f, ds, done, hf.report, hd, fun e he hq path before texts ht => ?_⟩
  obtain ⟨h1, -, -⟩ := hd.free e he hq
  obtain ⟨cs, s, hj, hn, -⟩ := h1.2 path before texts ht
  obtain ⟨zs, a, -, b⟩ := hj.trail
  refine ⟨zs, s, a, b, ?_⟩
  rintro xs z ys c p t k rfl hz hc hp rfl rfl hdo hg hm hx hy e' he' ht'
  refine left_known hk he' ht' (List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨s.keys, hn.keys, ?_⟩⟩)
  obtain ⟨u, a1, a2⟩ := a.split
  obtain ⟨a3, a4⟩ := a2.tail
  have a5 := a1.append a2.head
  rw [List.append_nil] at a5
  refine a4.spared hy ?_
  obtain ⟨joined, y, e1, e2⟩ := ((GoogleSql.Tree.item_keysLeft a3).1 _ hz).resolve_right fun ⟨⟨_, e⟩, _⟩ => by cases e
  rw [e2]
  refine kept_counted e1 hdo hg hp hc hm (hx.imp id fun hx => a5.spared hx ?_)
  have hk0 : before.keys = [] := by cases ht <;> rfl
  rw [hk0]
  exact List.mem_filterMap.2 ⟨_, List.mem_cons_self .., by simp⟩

end Flowtract.Translate

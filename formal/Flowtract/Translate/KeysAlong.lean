import Flowtract.GoogleSql.Tree.Script.KeysDeclared
import Flowtract.Translate.KeysFirst

/-!
# Flowtract.Translate.KeysAlong — a declared key holds at every place of a delivered script, from its first statement to its last

Which key is there is said by `KeyStanding`, from what the artifact declares and from the statements as the analyzer resolved them: a key is there when it was there before the first statement or a statement declared it or
took it over, and no statement since can have ended it. Nothing in it is a function by which Flowtract finds keys or writes checks (`keysOf`, `keyCheck`, `keysFollow`): if Flowtract lost a declaration, or left out a
check that is needed, `step_keys_hold` would be false.
-/

namespace Flowtract.Translate

open Flowtract.GoogleSql.Tree (Scope ScopeTable Command State Stored KeepsKey SteadyParent Lasting CheckMeant Tables Meaning RawStmt keysOf)
open Flowtract.GoogleSql (TableKey)
open Flowtract.Adapter (RawNode)

/-- 意味: 読んだ文 `z` が、文 `r` であること。 -/
def ReadItem.Writes (env : GoogleSql.Tree.Env) (z : ReadItem) (r : RawStmt) : Prop := z.item.Writes env z.before z.answer r

/-- **Which key is there**, said from the declarations alone.

意味: 文 `zs`（新しいものが先）を読んだ所で、テーブル `t` に、宣言されたキー `k` が在ること。`first` は、最初の文の前から在りうるキー。

* `first` — 最初の文の前から在りえた
* `added` — いまの文が宣言した。IF NOT EXISTS と書かれているなら、前のどの文も、同じ名前のキーを加えていないとする（在れば、文は何もしない）
* `taken` — いまの文が、LIKE、COPY、CLONE で、元のテーブルから引き継いだ
* `kept` — 前から在り、いまの文は、それを無くしうる文でない（`RawStmt.MayEnd`） -/
inductive KeyStanding (env : GoogleSql.Tree.Env) (first : String → TableKey → Prop) : List ReadItem → String → TableKey → Prop
  | first {t k} : first t k → KeyStanding env first [] t k
  | added {z zs r q t k} : z.Writes env r → t ∉ z.before.given → r.Adds z.before.typesOf? q t k → (q = true → ∀ y ∈ zs, ∀ r', y.Writes env r' → ¬ r'.Names k.name) → KeyStanding env first (z :: zs) t k
  | taken {z zs r t u k} : z.Writes env r → t ∉ z.before.given → r.Takes t u → (∀ p, k.refers = some p → p.1 ≠ t) → KeyStanding env first zs u k → KeyStanding env first (z :: zs) t k
  | kept {z zs t k} : KeyStanding env first zs t k → z.before.Stands t k → (∀ r, z.Writes env r → ¬ r.MayEnd t k) → KeyStanding env first (z :: zs) t k

/-- 意味: `s` が見える所から、文 `zs` を順に読んで、`s'` が見える所に来ること。ジョブの境では、`Scope.nextJob` になる。 -/
inductive Trail (env : GoogleSql.Tree.Env) : Scope → List ReadItem → Scope → Prop
  | nil {s} : Trail env s [] s
  | item {z zs s'} : z.item.read env z.before z.answer = .ok z.does → Trail env z.does.2 zs s' → Trail env z.before (z :: zs) s'
  | job {s zs s'} : Trail env s.nextJob zs s' → Trail env s zs s'

theorem Trail.append {env : GoogleSql.Tree.Env} {s u s' : Scope} {xs ys : List ReadItem} (h : Trail env s xs u) (h' : Trail env u ys s') : Trail env s (xs ++ ys) s' := by
  induction h with
  | nil => exact h'
  | item h1 _ ih => exact .item h1 (ih h')
  | job _ ih => exact .job (ih h')

theorem Trail.split {env : GoogleSql.Tree.Env} : ∀ {xs ys : List ReadItem} {s s' : Scope}, Trail env s (xs ++ ys) s' → ∃ u, Trail env s xs u ∧ Trail env u ys s'
  | [], _, _, _, h => ⟨_, .nil, h⟩
  | x :: xs, ys, s, s', h => by
    generalize e : (x :: xs) ++ ys = zs at h
    induction h with
    | nil => cases e
    | item h1 h2 =>
      cases e
      obtain ⟨u, h3, h4⟩ := Trail.split h2
      exact ⟨u, .item h1 h3, h4⟩
    | job _ ih =>
      obtain ⟨u, h3, h4⟩ := ih e
      exact ⟨u, .job h3, h4⟩

theorem Trail.head {env : GoogleSql.Tree.Env} {z : ReadItem} {zs : List ReadItem} {s s' : Scope} (h : Trail env s (z :: zs) s') : Trail env s [] z.before := by
  generalize e : z :: zs = ys at h
  induction h with
  | nil => cases e
  | item => cases e; exact .nil
  | job _ ih => exact .job (ih e)

theorem Items.trail {t : Desk} {j k : Nat} {s : Scope} {its cs s'} (h : Items t j k s its cs s') :
    ∃ zs, Trail t.env s zs s' ∧ cs = zs.flatMap (·.does.1) ∧ ∀ z, ItemIn t j k s its z ↔ z ∈ zs := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, fun z => ⟨(nomatch ·), (nomatch ·)⟩⟩
  | @cons k s it its r m cs1 s1 cs s' h1 h2 h3 _ ih =>
    obtain ⟨zs, a, rfl, b⟩ := ih
    refine ⟨⟨s, it, t.view it m, (cs1, s1)⟩ :: zs, Trail.item (z := ⟨s, it, t.view it m, (cs1, s1)⟩) (Desk.reads_ok h3) a, rfl, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h with
      | here a1 a2 a3 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        exact List.mem_cons_self
      | later a1 a2 a3 a4 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        exact List.mem_cons_of_mem _ ((b z).1 a4)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .here h1 h2 h3
      · exact .later h1 h2 h3 ((b z).2 h)

theorem Jobs.trail {t : Desk} {j : Nat} {s : Scope} {texts cs s'} (h : Jobs t j s texts cs s') :
    ∃ zs, Trail t.env s zs s' ∧ cs = zs.flatMap (·.does.1) ∧ ∀ z, JobIn t j s texts z ↔ z ∈ zs := by
  induction h with
  | nil => exact ⟨[], .nil, rfl, fun z => ⟨(nomatch ·), (nomatch ·)⟩⟩
  | cons h1 h2 h3 h4 _ ih =>
    obtain ⟨xs, a, rfl, b⟩ := h4.trail
    obtain ⟨ys, a', rfl, b'⟩ := ih
    refine ⟨xs ++ ys, a.append (.job a'), by simp, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
    · cases h with
      | here a1 a2 a3 a4 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        exact List.mem_append_left _ ((b z).1 a4)
      | later a1 a2 a3 a4 a5 =>
        cases h1.symm.trans a1
        cases answered_unique h2 a2
        cases h3.symm.trans a3
        cases h4.unique a4
        exact List.mem_append_right _ ((b' z).1 a5)
    · rcases List.mem_append.1 h with h | h
      · exact .here h1 h2 h3 ((b z).2 h)
      · exact .later h1 h2 h3 h4 ((b' z).2 h)

theorem Trail.keeps {env : GoogleSql.Tree.Env} {s s' : Scope} {zs : List ReadItem} (h : Trail env s zs s') : KeepsKeys s (zs.flatMap (·.does.1)) s' := by
  induction h with
  | nil => exact .nil
  | item h1 _ ih => exact KeepsKeys.trans (fun _ _ _ _ _ _ _ hx hM hv hk hr => GoogleSql.Tree.item_near h1 hx hM (fun _ h => h) hv hk hr) ih
  | job _ ih => exact (KeepsKeys.nil.nextJob).trans ih

/-- 意味: 文 `zs` を読んだ所 `s` で、在るキーがどれも `keysOf` に挙がり、事実に名前の挙がるキーは、どれも、読んだ文のどれかが加えうるものであること。 -/
structure Tracks (env : GoogleSql.Tree.Env) (first : String → TableKey → Prop) (zs : List ReadItem) (s : Scope) : Prop where
  found : ∀ t k, KeyStanding env first zs t k → k ∈ keysOf s.known true t [] [] s.keys
  named : ∀ u n cs, (u, GoogleSql.Tree.KeyFact.key n (some cs)) ∈ s.keys → ∃ y ∈ zs, ∃ r, y.Writes env r ∧ r.Names n

theorem Tracks.item {env : GoogleSql.Tree.Env} {first : String → TableKey → Prop} {zs : List ReadItem} {z : ReadItem} (h : Tracks env first zs z.before) (hz : z.item.read env z.before z.answer = .ok z.does) :
    Tracks env first (z :: zs) z.does.2 := by
  obtain ⟨h1, h2⟩ := GoogleSql.Tree.item_keysLeft hz
  have hk := (GoogleSql.Tree.item_knows hz).1
  constructor
  · intro t k hs
    rw [hk]
    cases hs with
    | added a b c d =>
      obtain ⟨joined, y, e1, e2⟩ := (h1 _ a).resolve_right fun ⟨⟨_, e⟩, _⟩ => by cases c <;> cases e
      rw [e2]
      refine GoogleSql.Tree.commands_added e1 b c fun hq u cs hm => ?_
      obtain ⟨y, hy, r', h3, h4⟩ := h.named u _ cs hm
      exact d hq y hy r' h3 h4
    | taken a b c d e =>
      obtain ⟨joined, y, e1, e2⟩ := (h1 _ a).resolve_right fun ⟨⟨_, e⟩, _⟩ => by obtain ⟨_, e', _⟩ := c; cases e.symm.trans e'
      rw [e2]
      exact GoogleSql.Tree.commands_taken e1 b c (h.found _ _ e) d
    | kept a b c =>
      by_cases hw : ∃ r, z.Writes env r
      · obtain ⟨r, hr⟩ := hw
        rcases h1 _ hr with ⟨joined, y, e1, e2⟩ | ⟨-, e2⟩
        · rw [e2]; exact GoogleSql.Tree.commands_kept e1 b (h.found _ _ a) (c r hr)
        · rw [e2]; exact h.found _ _ a
      · rw [h2 fun r hr => hw ⟨r, hr⟩]
        exact h.found _ _ a
  · intro u n cs hm
    have old (hm : (u, GoogleSql.Tree.KeyFact.key n (some cs)) ∈ z.before.keys) : ∃ y ∈ z :: zs, ∃ r, y.Writes env r ∧ r.Names n := by
      obtain ⟨y, hy, r⟩ := h.named u n cs hm
      exact ⟨y, List.mem_cons_of_mem _ hy, r⟩
    by_cases hw : ∃ r, z.Writes env r
    · obtain ⟨r, hr⟩ := hw
      rcases h1 _ hr with ⟨joined, y, e1, e2⟩ | ⟨-, e2⟩
      · rw [e2] at hm
        exact (GoogleSql.Tree.commands_name_keys e1 u n cs hm).elim old fun hn => ⟨z, List.mem_cons_self, r, hr, hn⟩
      · rw [e2] at hm; exact old hm
    · rw [h2 fun r hr => hw ⟨r, hr⟩] at hm
      exact old hm

theorem Trail.follows {env : GoogleSql.Tree.Env} {first : String → TableKey → Prop} {s s' : Scope} {zs : List ReadItem} (h : Trail env s zs s') :
    ∀ {ys}, Tracks env first ys s → Tracks env first (zs.reverse ++ ys) s' := by
  induction h with
  | nil => exact fun h => h
  | item h1 _ ih =>
    intro ys hy
    rw [List.reverse_cons, List.append_assoc]
    exact ih (hy.item h1)
  | job _ ih => exact fun hy => ih ⟨hy.found, hy.named⟩

/-- 意味: 成果物が宣言する、ノード `n` の最初の文の前から在りうるキー。自分のテーブルの外部キーのうち、もう無いと扱うもの（`RawNode.gone`）は除く。除いてよいのがどれかは、`linked_gone` が述べる。 -/
def StartsWith (n : RawNode) (t : String) (k : TableKey) : Prop := (t, k) ∈ n.known ∧ ¬ (t = n.name ∧ k ∈ n.gone)

theorem starts_known {n : RawNode} {t : String} {k : TableKey} (h : StartsWith n t k) : k ∈ keysOf n.knownFirst true t [] [] [] := by
  have : (t, k) ∈ n.knownFirst := by
    refine List.mem_filter.2 ⟨h.1, ?_⟩
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_cases e : t = n.name
    · exact .inr (Bool.eq_false_iff.2 fun hc => h.2 ⟨e, List.contains_iff_mem.1 hc⟩)
    · exact .inl e
  exact List.mem_filterMap.2 ⟨(t, k), this, by simp⟩

/-- **A key that some entry of unknown order declares can stand anywhere.** No statement of the script takes it out of the count: the entry can declare it after that statement.

意味: ノード `raw` の文 `zs`（新しいものが先）を読んだ所で、テーブル `t` にキー `k` が在りうること。最初の文の前からか文から在る（`KeyStanding`）か、または、ほかの要素が文のどの間にも宣言しうる（`RawNode.anytime`。どの要素がそうかは、`Adapter.anytime_entries` が述べる）。後者では、キーの列がテーブルにそろっている。そろっていなければ、宣言する文が失敗する。 -/
def MayStand (env : GoogleSql.Tree.Env) (raw : RawNode) (zs : List ReadItem) (t : ScopeTable) (k : TableKey) : Prop :=
  KeyStanding env (StartsWith raw) zs t.name k ∨ ((t.name, k) ∈ raw.anytime ∧ ∀ c ∈ k.columns, ∃ x ∈ t.cols, GoogleSql.Tree.sameColumn x.1 c = true)

/-- **A key that is there holds, wherever a statement can read the table, or the run does not come so far.**

意味: スクリプト `w` のどの読み方 `cs`（`Jobs`）でも、文を順に並べた `zs` のどこ（文 `as` を終えた所。次の文から見えるものが `c`）でも、そこに在りうるキー（`MayStand`）は、そこまでの実行がエラーなく終わったなら、テーブル `t` のそのときの行が守っていること。
実行するのは、最初の確認 `w.first` と、読んだ文がすることの並びである。走査が行を欠き、文のあいだに `gone` のテーブルの行が消える実行も含む（`Tree.Script.Near`）。次のことを仮定する。

* 外部キーの指すテーブルの列が見えること。見えなければ、キーを破りうる文と、最後まで見えないことを、変換が断る
* 契約の述べる 1 つの処理の途中でないこと
* スクリプトの前の行が、どの文が読んでも同じこと（`Lasting`）。実行の間に、ほかの誰かが書くことは、述べない
* 指すテーブルの、スクリプトの書いた行が、期限で消えないこと。書かないテーブルの行は、読む時によって消えていてもよい（`SteadyParent`）
* 主キーのうち、ほかの要素が書かないテーブルのものを、実行の前の行が守っていること -/
def HoldsAlong (desk : String → Desk) (raw : RawNode) (w : Script) : Prop :=
  ∀ cs s, Jobs (desk w.path) 0 w.before w.texts cs s → ∃ zs, cs = zs.flatMap (·.does.1) ∧ (∀ z, JobIn (desk w.path) 0 w.before w.texts z ↔ z ∈ zs) ∧
    ∀ as bs c, zs = as ++ bs → (∀ z bs', bs = z :: bs' → c = z.before) → (bs = [] → c = s) →
      ∀ t ∈ c.tables, ∀ k, MayStand (desk w.path).env raw as.reverse t k → (∀ r, k.refers = some r → (c.columns? r.1).isSome = true) → c.pending t k = false →
        ∀ (S : Meaning → Tables) (T0 : String → List Stored) (gone still : List String) (st st' : State) (xs : List (Meaning × Command)), xs.map (·.2) = w.first ++ as.flatMap (·.does.1) →
          (∀ x ∈ xs, CheckMeant x.1) → (∀ n, GoogleSql.Tree.ofVariable n = true → Lasting S T0 n ∧ n ∉ gone) → Lasting S T0 t.name → SteadyParent S T0 gone still k →
          (∀ u ∈ w.before.tables, ∀ k ∈ w.before.mayHave u, k.refers = none → u.name ∉ raw.rewritten → KeepsKey T0 w.before u k st) →
          GoogleSql.Tree.Script.Near S gone still st xs st' → KeepsKey T0 c t k st'

theorem holds_along {desk : String → Desk} {raw n : RawNode} {tables : List Schema.Table} {moved : List String} {existing : Option ScopeTable} {w : Script}
    (h1 : w.before = .start raw.name existing (aroundTables raw tables)) (h2 : w.first = (startOf raw moved tables).first n existing) (h3 : n.name = raw.name) (h4 : n.rewritten = raw.rewritten) (h5 : n.readKeys = raw.readKeys) :
    HoldsAlong desk raw w := by
  intro cs s hj
  obtain ⟨zs, ht, hc, hz⟩ := hj.trail
  refine ⟨zs, hc, hz, fun as bs c e hb he t htc k hk hr hp S T0 gone still st st' xs hx hM hv hs hf h0 hrun => ?_⟩
  have hto : ∃ v, Trail (desk w.path).env w.before as v ∧ Trail (desk w.path).env v [] c := by
    subst e
    obtain ⟨v, a, b⟩ := ht.split
    cases bs with
    | nil => cases he rfl; exact ⟨v, a, b⟩
    | cons z bs' => cases hb z bs' rfl; exact ⟨v, a, b.head⟩
  obtain ⟨v, a, b⟩ := hto
  have hac : Trail (desk w.path).env w.before as c := by simpa using a.append b
  have hbase : Tracks (desk w.path).env (StartsWith raw) [] w.before := by
    rw [h1]
    refine ⟨fun t k h => ?_, fun _ _ _ h => by cases h⟩
    cases h with
    | first h => exact starts_known h
  have hany : ∀ {ys : List ReadItem} {a b : Scope}, Trail (desk w.path).env a ys b → b.anytime = a.anytime := by
    intro ys a b h
    induction h with
    | nil => rfl
    | item h1 _ ih => exact ih.trans (GoogleSql.Tree.item_knows h1).2
    | job _ ih => exact ih
  have hfound : k ∈ c.mayHave t := by
    unfold Scope.mayHave
    refine List.mem_append.2 (hk.imp (fun hk => (hac.follows hbase).found t.name k (by simpa using hk)) fun hk => ?_)
    rw [hany hac, h1]
    refine List.mem_filterMap.2 ⟨(t.name, k), hk.1, ?_⟩
    have : t.hasColumns k.columns = true := List.all_eq_true.2 fun c hc => List.any_eq_true.2 (hk.2 c hc)
    simp [this]
  obtain ⟨x1, x2, rfl, e1, e2⟩ := List.map_eq_append_iff.1 hx
  obtain ⟨st1, r1, r2⟩ := hrun.split
  have k1 : GoogleSql.Tree.KeysStand S T0 gone still w.before st1 := by
    refine GoogleSql.Tree.first_near (others := raw.rewritten) (read := raw.readKeys) ?_ (fun x hx => hM x (List.mem_append_left _ hx)) h0 (fun _ h => h) r1
    rw [e1, h2, h1]
    unfold Start.first
    rw [h3, h4, h5]
    rfl
  exact hac.keeps S T0 gone still st1 st' x2 e2 (fun x hx => hM x (List.mem_append_right _ hx)) hv k1 r2 t htc k hfound hp (GoogleSql.Tree.check_seen.2 hr) hs hf

theorem ran_along {desk : String → Desk} {ages tables : List Schema.Table} {moved : List String} {raw : RawNode} {b : GoogleSql.Core.Branch} {w : Script} {all : List Command}
    (h : Ran desk ages tables moved raw b w all) : HoldsAlong desk raw w := by
  cases h with
  | operation => exact holds_along rfl rfl rfl rfl rfl
  | script h =>
    cases h with
    | table | create | update | refresh => exact holds_along rfl rfl rfl rfl rfl
    | first | again => exact holds_along rfl rfl rfl rfl rfl

/-- **From the first statement to the last, every declared key holds wherever a statement reads the table.**

題名: 渡された変換のどのスクリプトでも、前の実行から在る行が、途中で消えも変わりもせず、外で確認する主キーを守っていれば、宣言されたキーは、在ると数える間、どの文の前でも、最後の文の後でも、テーブルの行が守っているか、実行がそこまで進まない

どのキーが在るかは、成果物の宣言と、解析器が答えた文だけから言う（`MayStand`）。キーを探す規則や、確認を置く規則は使わない。読み取りが宣言を 1 つでも落とすか、要る確認を置かなければ、この命題は偽になる。
スクリプト `w` は、渡されたノードが実際に送る並び（`Sends`）のものである（`Ran`）。

述べていないこと: 期限で行が消えることを書き加えた後の文の並び（`Script.commands`）と、行の写しの上で行う文。契約が宣言する外部キーを、作った直後から在るとすること。IF NOT EXISTS の付いた CREATE TABLE が書く主キー。
成果物の文字列からキーを見つける規則に漏れが無いこと（`Adapter.declaredKeys`）。仮定することは `HoldsAlong` に挙げる。

変数:
* `sha` — バイト列の SHA-256 を求める関数。例: 実行ファイルが渡す実装
* `i` — シェルが渡したもの全体
* `format`、`toFile` — 出力の形式と、ファイルに書くかどうか
* `d` — 渡された変換 -/
theorem step_keys_hold {sha : ByteArray → String} {i : StepInput} {format : Cli.Format} {toFile : Bool} {d : Delivered} (h : step sha i = .done format toFile d) :
    ∃ rep ds cs, i.reading.report = some rep ∧ Proto.Descriptors.ofFileDescriptorSet i.descriptor = .ok ds ∧ contractsOf sha i = .ok cs ∧
      ∀ n ∈ d.nodes, ∃ raw ∈ rep.reading.extraction.content.nodes, raw.name = n.name ∧ ∃ snap sql tables, Origin snap (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw sql n.source ∧
        ∀ b start outs all ms, Sends (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw n.source b (.script start outs all ms) →
          (∃ w, Ran (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw b w all) ∧
          ∀ w, Ran (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) i.ages tables (movedBefore (d.trees.before n.name)) raw b w all → HoldsAlong (deskOf ds i.responses cs (d.treeDecls cs).env tables raw) raw w := by
  obtain ⟨rep, ds, cs, h1, h2, h3, hn⟩ := step_ages h
  refine ⟨rep, ds, cs, h1, h2, h3, fun n hn' => ?_⟩
  obtain ⟨raw, a1, a2, snap, sql, tables, -, -, -, -, ho⟩ := hn n hn'
  exact ⟨raw, a1, a2, snap, sql, tables, ho, fun _ _ _ _ _ hs => ⟨hs.ran, fun _ hc => ran_along hc⟩⟩

end Flowtract.Translate

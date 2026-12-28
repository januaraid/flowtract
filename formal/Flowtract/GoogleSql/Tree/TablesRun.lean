import Flowtract.GoogleSql.Tree.TablesSim
import Flowtract.GoogleSql.Tree.Fails
import Flowtract.GoogleSql.Core.SeveralTables

/-!
# Flowtract.GoogleSql.Tree.TablesRun — the one table of a call: its successes and its failures
-/

namespace Flowtract.GoogleSql.Tree

open Core (World Row Table Each Rel Form SqlType)

variable {w : World} {G : Core.Reading} {F : String → Row → Prop} {node : String} {ρo : Row}

theorem uniteRel_runs : ∀ {tss : List (List SqlType)} {qs : List (Rel × Nat)} {i : Nat} {b : List SqlType},
    qs.map (·.2) = tss.map (·.length) → (∀ q ∈ qs, ∀ {u}, q.1.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = q.2) → ∀ {t}, (uniteRel i b tss qs).Runs w G node ρo t →
    ∃ us, Each (fun (q : Rel × Nat) t => q.1.Runs w G node ρo t) qs us ∧ t.Perm (Form.unite i b.length tss us)
  | [], [], _, _, _, _, _, h => ⟨[], trivial, h.symm⟩
  | ts :: tss, q :: qs, i, b, h, hq, t, ht => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨a, c, ⟨u, h1, -, h2⟩, h3, h4⟩ := ht
    obtain ⟨us, h5, h6⟩ := uniteRel_runs h.2 (fun q hm => hq q (.tail _ hm)) h3
    refine ⟨u :: us, ⟨h1, h5⟩, h4.symm.trans ((h2.symm.trans (.of_eq (List.map_congr_left fun ρ hρ => ?_))).append (h6.trans (.of_eq ?_)))⟩
    · exact uniteRow_eval ((hq q (.head _) h1 ρ hρ).trans h.1)
    · rw [List.length_append]

/-- 意味: 1 つにまとめる実行計画が成功して返す表は、それぞれの表の成功した結果を 1 つにまとめたもの。行の順序は問わない。 -/
theorem handed_runs {f : Form} {qs : List (Rel × Nat)} {q : Rel} {m : Nat} (h : handedRel f qs = some (q, m))
    (hq : ∀ q ∈ qs, ∀ {u}, q.1.Runs w G node ρo u → ∀ ρ ∈ u, ρ.length = q.2) {t : Table} (ht : q.Runs w G node ρo t) :
    ∃ us, Each (fun (q : Rel × Nat) t => q.1.Runs w G node ρo t) qs us ∧ (∃ rows, f.handed us = some rows ∧ t.Perm rows) ∧ ∀ ρ ∈ t, ρ.length = m := by
  have key : ∃ us, Each (fun (q : Rel × Nat) t => q.1.Runs w G node ρo t) qs us ∧ ∃ rows, f.handed us = some rows ∧ t.Perm rows := by
    unfold handedRel at h
    split at h
    · split at h
      · rename_i hl; cases h
        obtain ⟨us, h1, h2⟩ := uniteRel_runs (b := []) hl hq ht
        refine ⟨us, h1, _, ite_eq_left ?_, h2⟩
        rw [← Each.length h1, ← List.length_map (f := (·.2)), hl, List.length_map]
      · cases h
    · cases h
      exact ⟨[t], ⟨ht, trivial⟩, t, by unfold Form.handed; split <;> first | rfl | simp_all, .refl _⟩
    · cases h
  obtain ⟨us, h1, rows, h2, h3⟩ := key
  refine ⟨us, h1, ⟨rows, h2, h3⟩, fun ρ hρ => ?_⟩
  have : Each (fun (q : Rel × Nat) t => q.1.Runs w G node ρo t ∧ ∀ ρ ∈ t, ρ.length = q.2) qs us := by
    clear h h2 h3 ht
    induction qs generalizing us with
    | nil => cases us with | nil => trivial | cons => exact h1.elim
    | cons q qs ih => match us, h1 with | u :: us, h1 => exact ⟨⟨h1.1, hq q (.head _) h1.1⟩, ih (fun q hm => hq q (.tail _ hm)) us h1.2⟩
  obtain ⟨rows', h4, h5⟩ := handed_some h this
  rw [h2] at h4; cases h4
  exact h5 ρ (h3.mem_iff.1 hρ)

/-- **Two converted calls that `same` counts as equal got the same rows in every table**, whatever the tables hold and however often they are read. `q` and `q'` are what the plans of the two calls
hand over (`Core.Rel.table`); the calls may stand in different statements.

題名: 変換した計画の 2 つの呼び出しを、列を選ばない約束（`same`）が同じとみなすのは、それぞれの呼び出しに渡った表が、番号ごとに、順序を除いて同じ行を持つときだけである。1 行の表で渡した引数も同じである。どれか 1 つの表の行か、引数の値が違えば、約束は、結果が同じだとは言わない

述べていないこと: 渡った表の問い合わせが、契約の挙げる列と引数であること。書いた文がそうであることは `call_hands` と `Translate.statement_columns` が述べる。その文を解析器が読んだ木が、書いたとおりの表を同じ順に渡すことは、解析器の答えを信頼する。

変数:
* `w`、`w'` — 2 つの呼び出しの世界
* `G`、`G'` — データベースの読み方
* `node`、`node'` — 呼び出しのあるノード
* `o`、`o'` — 外側の行
* `c` — 契約
* `k` — 同じ引数に同じ結果を返すという約束
* `is` — 表ごとの列の型
* `out` — 結果の列
* `qs`、`qs'` — それぞれの呼び出しに渡す表の計画と、列の数
* `q`、`q'` — それを 1 つにまとめた計画
* `m`、`m'` — その列の数
* `consts`、`consts'` — 定数の引数
* `t`、`t'` — 外部の処理が受け取った 1 つの表 -/
theorem handed_apart {w w' : World} {G G' : Core.Reading} {node node' : String} {o o' : Row} {c : Core.Contract} {k : Core.Same} {is : List (List SqlType)} {out : List (String × SqlType)}
    (hf : c.form = .tables is out) (hk : k.columns = none) {qs qs' : List (Rel × Nat)} {q q' : Rel} {m m' : Nat}
    (h : handedRel c.form qs = some (q, m)) (h' : handedRel c.form qs' = some (q', m'))
    (hq : ∀ x ∈ qs, ∀ {u}, x.1.Runs w G node o u → ∀ ρ ∈ u, ρ.length = x.2) (hq' : ∀ x ∈ qs', ∀ {u}, x.1.Runs w' G' node' o' u → ∀ ρ ∈ u, ρ.length = x.2)
    {consts consts' : Row} {t t' : Table} (ht : q.Runs w G node o t) (ht' : q'.Runs w' G' node' o' t') (ha : c.Alike k ⟨consts, t⟩ ⟨consts', t'⟩) :
    ∃ us us', Each (fun (x : Rel × Nat) u => x.1.Runs w G node o u) qs us ∧ Each (fun (x : Rel × Nat) u => x.1.Runs w' G' node' o' u) qs' us' ∧
      us.length = is.length ∧ us'.length = is.length ∧
      (∀ (j : Nat) (u u' : Table), us[j]? = some u → us'[j]? = some u' → u.Perm u') ∧
      ∀ (j : Nat) (r r' : Row), us[j]? = some [r] → us'[j]? = some [r'] → r = r' := by
  have shape : ∀ {w : World} {G : Core.Reading} {node : String} {o : Row} {qs : List (Rel × Nat)} {q : Rel} {m : Nat} {t : Table}, handedRel c.form qs = some (q, m) →
      (∀ x ∈ qs, ∀ {u}, x.1.Runs w G node o u → ∀ ρ ∈ u, ρ.length = x.2) → q.Runs w G node o t →
      ∃ us, Each (fun (x : Rel × Nat) u => x.1.Runs w G node o u) qs us ∧ us.length = is.length ∧ t.Perm (Form.unite 0 0 is us) ∧
        ∀ (j : Nat) (u : Table) (ts : List SqlType), us[j]? = some u → is[j]? = some ts → ∀ r ∈ u, r.length = ts.length := by
    intro w G node o qs q m t h hq ht
    rw [hf] at h
    unfold handedRel at h
    dsimp only at h
    split at h
    · rename_i hl
      cases h
      obtain ⟨us, h1, h2⟩ := uniteRel_runs (b := []) hl hq ht
      have hn : qs.length = is.length := by simpa using congrArg List.length hl
      refine ⟨us, h1, by rw [← Each.length h1, hn], h2, fun j u ts hu hi r hr => ?_⟩
      have hj : j < qs.length := by rw [Each.length h1]; exact (List.getElem?_eq_some_iff.1 hu).1
      obtain ⟨u', hu', hrun⟩ := Each.get h1 (List.getElem?_eq_getElem hj)
      rw [hu] at hu'; cases hu'
      rw [hq _ (List.getElem_mem hj) hrun r hr]
      have := congrArg (·[j]?) hl
      simpa [List.getElem?_eq_getElem hj, hi] using this
    · cases h
  obtain ⟨us, h1, h2, h3, h4⟩ := shape h hq ht
  obtain ⟨us', h1', h2', h3', h4'⟩ := shape h' hq' ht'
  exact ⟨us, us', h1, h1', h2, h2', fun j u u' hu hu' => Core.alike_tables hf hk h2 h2' h4 h4' h3 h3' ha hu hu',
    fun j r r' hr hr' => Core.alike_arguments hf hk h2 h2' h4 h4' h3 h3' ha hr hr'⟩

/-- **The same for a contract that gets one table**: one that is read, without arguments, or the row of the arguments, without a table that is read (`handed_apart` is about the form for several tables). The one table of the call is handed over as it is.

題名: 表を 1 つだけ渡す契約（`table`）でも、列を選ばない約束（`same`）が 2 つの呼び出しを同じとみなすのは、渡った表が、順序を除いて同じ行を持つときだけである

述べていないこと: 渡った表の問い合わせが、契約の挙げる列であること（`handed_apart` と同じ）。読むテーブルと引数の両方がある呼び出しは、この形では断る（`Served.parts`）。

変数:
* `w`、`w'` — 2 つの呼び出しの世界
* `G`、`G'` — データベースの読み方
* `node`、`node'` — 呼び出しのあるノード
* `o`、`o'` — 外側の行
* `c` — 契約
* `k` — 同じ引数に同じ結果を返すという約束
* `is` — 表の列の型
* `out` — 結果の列
* `qs`、`qs'` — それぞれの呼び出しに渡す表の計画と、列の数
* `q`、`q'` — 外部の処理に渡す計画
* `m`、`m'` — その列の数
* `consts`、`consts'` — 定数の引数
* `t`、`t'` — 外部の処理が受け取った表 -/
theorem handed_apart_one {w w' : World} {G G' : Core.Reading} {node node' : String} {o o' : Row} {c : Core.Contract} {k : Core.Same} {is : List SqlType} {out : List (String × SqlType)}
    (hf : c.form = .table is out) (hk : k.columns = none) {qs qs' : List (Rel × Nat)} {q q' : Rel} {m m' : Nat}
    (h : handedRel c.form qs = some (q, m)) (h' : handedRel c.form qs' = some (q', m')) {consts consts' : Row} {t t' : Table}
    (ht : q.Runs w G node o t) (ht' : q'.Runs w' G' node' o' t') (ha : c.Alike k ⟨consts, t⟩ ⟨consts', t'⟩) :
    ∃ p p' u u', qs = [p] ∧ qs' = [p'] ∧ p.1.Runs w G node o u ∧ p'.1.Runs w' G' node' o' u' ∧ u.Perm u' := by
  have one : ∀ {qs : List (Rel × Nat)} {q : Rel} {m : Nat}, handedRel c.form qs = some (q, m) → qs = [(q, m)] := by
    intro qs q m h
    rw [hf] at h
    unfold handedRel at h
    split at h
    · rename_i e; cases e
    · cases h; rfl
    · cases h
  refine ⟨_, _, t, t', one h, one h', ht, ht', ?_⟩
  have h := ha.2
  have e : k.key = id := funext fun r => by simp [Core.Same.key, hk]
  rw [hf, e] at h
  simpa [Form.ordered] using h

theorem uniteRel_fails : ∀ {tss : List (List SqlType)} {qs : List (Rel × Nat)} {i : Nat} {b : List SqlType},
    (uniteRel i b tss qs).Fails w G F node ρo → ∃ r ∈ qs, r.1.Fails w G F node ρo
  | [], _, _, _, h => by simp [uniteRel, Rel.Fails] at h
  | _ :: _, [], _, _, h => by simp [uniteRel, Rel.Fails] at h
  | ts :: tss, q :: qs, i, b, h => by
    rcases h with (h | ⟨u, _, h⟩) | h
    · exact ⟨q, .head _, h⟩
    · refine (Core.Breaks.columns h fun e he => ?_).elim
      simp only [uniteRow, List.mem_cons, List.mem_append, List.mem_map] at he
      rcases he with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact .inr (.inr ⟨_, _, rfl⟩)
      · exact .inr (.inr ⟨_, _, rfl⟩)
      · exact .inl ⟨_, rfl⟩
      · exact .inr (.inr ⟨_, _, rfl⟩)
    · obtain ⟨r, h1, h2⟩ := uniteRel_fails h; exact ⟨r, .tail _ h1, h2⟩

theorem handed_fails {f : Form} {qs : List (Rel × Nat)} {q : Rel} {m : Nat} (h : handedRel f qs = some (q, m)) (hf : q.Fails w G F node ρo) :
    ∃ r ∈ qs, r.1.Fails w G F node ρo := by
  unfold handedRel at h
  split at h
  · split at h
    · cases h; exact uniteRel_fails hf
    · cases h
  · cases h; exact ⟨_, .head _, hf⟩
  · cases h

end Flowtract.GoogleSql.Tree

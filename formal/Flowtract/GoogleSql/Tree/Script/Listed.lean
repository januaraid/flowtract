import Flowtract.GoogleSql.Tree.Script.Notes

/-!
# Flowtract.GoogleSql.Tree.Script.Listed — a round of FOR has the row of its query

`Cut.pieces` puts the query of the FOR, as a statement of its own, before the statement that gives the variable the value of a round. `Script.Item.read` keeps the row that the query has for the
round (`Scope.await`) and lets the next statement pass only if it gives the variable that row (`Script.Item.follows`). `for_round` says what the two answers of the analyzer then mean.
-/

namespace Flowtract.GoogleSql.Tree

open Core (Value Err Each)
open Proto

/-- 題名: GENERATE_ARRAY と、要素を並べた配列は、外部の処理として宣言されていなければ、GoogleSQL の意味を持つ（GENERATE_ARRAY は、整数の引数で）

変数:
* `D` — 宣言
* `w` — 世界
* `n` — ノードの名前 -/
theorem generates_meaning {D : Decls} {w : Core.World} {n : String} (hD : ∀ e ∈ D.externs, e.name ≠ generateName ∧ e.name ≠ makeArrayName) : Generates (meaning D w n) := by
  have callee : ∀ {f : Fn}, f.name = generateName ∨ f.name = makeArrayName → scalarCallee D f = none := fun {f} hf => by
    rw [scalarCallee, show D.extern? f.name f.sig = none from ?_]
    · rfl
    · rw [Decls.extern?, Option.map_eq_none_iff, List.find?_eq_none]
      intro e he h
      have h1 := (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1
      exact hf.elim (fun hf => (hD e he).1 (h1.trans hf)) fun hf => (hD e he).2 (h1.trans hf)
  have plain : ∀ {f : Fn}, f.name = generateName ∨ f.name = makeArrayName → typedOf f = none := fun {f} hf => by
    cases h : typedOf f with
    | none => rfl
    | some g => exact hf.elim (fun hf => absurd (hf ▸ typedOf_name h) (by decide +kernel)) fun hf => absurd (hf ▸ typedOf_name h) (by decide +kernel)
  have op : opOf generateName [] = some (.fn (.builtin (.arr .generateArray))) := by decide +kernel
  have op' : opOf makeArrayName [] = some (.fn (.lib (.arr .make))) := by decide +kernel
  refine ⟨fun f t ds l res hf hs hl => ?_, fun f t vs res hf hs => ?_, fun f ps rs res hf h => ?_⟩
  · simp only [meaning, callee (.inl hf)]
    rw [hf, show freshOf generateName = none by decide +kernel]
    simp only [calledFor, plain (.inl hf), calledOp, hf, hs, op, Option.bind_some, Op.withSafe, Op.at, Option.some.injEq, exists_eq_left', Op.value]
    have : (Core.Fn.builtin (.arr .generateArray)).app w.env (ds.map fun i => some (.int i)) = .ok (some (.arr (l.map fun i => some (.int i)))) := by
      have known : ∀ r, (Core.BuiltinFn.arr .generateArray).entry.known (ds.map fun i => some (.int i)) = some r →
          (Core.Fn.builtin (.arr .generateArray)).app w.env (ds.map fun i => some (.int i)) = r := fun r h => by
        show w.env.fns.value _ _ = r
        unfold Core.Fns.value; rw [h]
      refine known _ ?_
      unfold generatedBy at hl
      split at hl <;> first | (cases hl; done) | simp [Core.BuiltinFn.entry, Core.Partly.entry, Core.ArrFact.spec, Core.Spec.entry, Core.ArrFact.val, Core.ArrFact.generated, hl]
    rw [this]
  · simp only [meaning, callee (.inr hf)]
    rw [hf, show freshOf makeArrayName = none by decide +kernel]
    simp only [calledFor, plain (.inr hf), calledOp, hf, hs, op', Option.bind_some, Op.withSafe, Op.at, Option.some.injEq, exists_eq_left', Op.value]
    rfl
  · obtain ⟨_, _, _, op1, h1, h2⟩ := h
    obtain ⟨o, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    rcases hf with hf | hf
    · rw [hf] at h3
      have hp : ps ∈ partsOf generateName := mem_partsOf.2 (by rw [h3]; rfl)
      rw [show partsOf generateName = [[]] by decide +kernel, List.mem_singleton] at hp
      subst hp
      rw [op] at h3
      cases h3
      cases hs : f.safe <;> rw [hs] at h4 <;> cases h4 <;> exact h2
    · rw [hf] at h3
      have hp : ps ∈ partsOf makeArrayName := mem_partsOf.2 (by rw [h3]; rfl)
      rw [show partsOf makeArrayName = [[]] by decide +kernel, List.mem_singleton] at hp
      subst hp
      rw [op'] at h3
      cases h3
      cases hs : f.safe <;> rw [hs] at h4 <;> cases h4 <;> exact h2

/-- 題名: FOR の 1 回分は、その問い合わせと、すぐ後に続く、変数に値を入れる文の 2 つに書き直される

変数:
* `served` — 契約が宣言した効果
* `sql` — スクリプト
* `whole` — 書かれたままの文
* `st` — ここまでに覚えたこと
* `c` — FOR の 1 回分
* `r` — 書き直した結果
* `name` — FOR の変数
* `q` — 問い合わせの場所
* `k` — 何回目か（0 から）
* `n` — 全部の回数 -/
theorem row_pieces {served : List Served} {sql whole : String} {st : Cutting} {c : Cut} {r : Piece × List Piece × Cutting} {name : String}
    {fields : List (String × Option (Nat × Nat) × Cell)} {q : Nat × Nat} {k n : Nat} (h : c.pieces served sql whole st = .ok r)
    (hc : c.duty = .plain (.row name fields q k n)) :
    r.1.kind = .listed k n ∧ textAt sql q = some r.1.sql ∧ ∃ p, r.2.1 = [p] ∧ p.kind = .declare [name] true := by
  unfold Cut.pieces at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  simp only [hc] at h
  obtain ⟨y, h1, h⟩ := bind_ok.1 h
  obtain ⟨t, h2, h⟩ := bind_ok.1 h
  cases h
  refine ⟨rfl, ?_, _, rfl, ?_⟩
  · unfold spanText at h2
    split at h2
    · rename_i e; cases h2; exact e
    · cases h2
  · unfold Cut.item at h1
    obtain ⟨_, _, h1⟩ := bind_ok.1 h1
    simp only [hc, itemOf] at h1
    obtain ⟨_, _, h1⟩ := bind_ok.1 h1
    obtain ⟨_, _, h1⟩ := bind_ok.1 h1
    cases h1; rfl

/-- What reading a statement went through. -/
theorem read_parts {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} (h : it.read env s m = .ok x) :
    ∃ y os, it.steps env s m (it.raw env s) = .ok y ∧ it.original env s m = .ok os ∧ Script.Item.follows s os.1 = true ∧
      x.2.awaited = if it.kind.lists then y.2.awaited else none := by
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h8 : z.2.unzoned.awaited = z.2.awaited := by unfold Scope.unzoned; split <;> rfl
  exact ⟨(raw, z.2), (os, ds), p.steps, p.original, p.follows, by simp only [h8]⟩

theorem listed_ok {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {k n : Nat} (h : it.read env s m = .ok x) (hk : it.kind = .listed k n) :
    ∃ q joined rs, it.raw env s m = .ok (.query q, joined) ∧ q.rounds = some rs ∧ rs.length = n ∧ (n ≠ 0 → ∃ r, rs[k]? = some r ∧ x.2.awaited = some r) := by
  obtain ⟨y, _, h1, _, _, h2⟩ := read_parts h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨⟨w, joined⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨q, h4, h1⟩ := bind_ok.1 h1
  obtain ⟨s', h5, h1⟩ := bind_ok.1 h1
  cases h1
  obtain ⟨rs, r, h6, h7, h8, rfl⟩ := await_ok h5
  cases w <;> cases h4
  refine ⟨_, joined, rs, h3, h6, h7, fun hn => ?_⟩
  obtain ⟨r', rfl⟩ := Option.isSome_iff_exists.1 (h8.2 hn)
  exact ⟨r', h8.1, by rw [h2, hk]; rfl⟩

theorem follows_ok {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {r : RoundRow} (h : it.read env s m = .ok x) (hs : s.awaited = some r) :
    ∃ o ds a, it.original env s m = .ok ([o], ds) ∧ o = .set a ∧ (Original.set a).round = some r := by
  obtain ⟨_, ⟨os, ds⟩, _, h1, h2, _⟩ := read_parts h
  unfold Script.Item.follows at h2
  rw [hs] at h2
  simp only [Option.all_some] at h2
  split at h2
  · rename_i o
    obtain ⟨r', h3, h4⟩ := (Option.any_eq_true ..).1 h2
    cases RoundRow.same_eq h4
    cases o with
    | set a => exact ⟨_, ds, a, h1, rfl, h3⟩
    | _ => simp [Original.round] at h3
  · cases h2

/-- The names and the types of a round's row are those of the fields of the STRUCT. -/
theorem round_fields {a : Assign} {r : RoundRow} (h : (Original.set a).round = some r) :
    ∃ fs, a.cols.map (·.type) = [.struct fs] ∧ (fs.map fun f => (variableKey f.1, f.2)) = r.map fun c => (c.1, c.2.1) := by
  unfold Original.round at h
  split at h
  · rename_i ha
    cases ha
    split at h
    · split at h
      · rename_i fs hb
        obtain ⟨cs, h4, h5⟩ := Option.bind_eq_some_iff.1 h
        split at h5
        · rename_i hl
          cases h5
          refine ⟨fs, by simp [hb], ?_⟩
          clear h hb h4
          induction fs generalizing cs with
          | nil => rfl
          | cons f fs ih => cases cs with
            | nil => cases hl
            | cons c cs =>
              simp only [List.map_cons, List.cons.injEq] at hl
              simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
              exact ⟨by rw [hl.1], ih cs hl.2⟩
        · cases h5
      · cases h
    · cases h
  · cases h

private theorem cells_names {f : String × Col → Option (Ty × Lit)} : ∀ {out : List (String × Col)} {r : RoundRow},
    Each (fun o z => (f o).map (variableKey o.1, ·) = some z) out r → r.map (·.1) = out.map fun o => variableKey o.1
  | [], [], _ => rfl
  | o :: out, z :: r, h => by
    obtain ⟨w, _, h4⟩ := Option.map_eq_some_iff.1 h.1
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by rw [← h4], cells_names h.2⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem roundsFrom_names {out : List (String × Col)} {hs : List Head} {cs : List (Col × Expr)} {g : Head} {c : Col} {e : Expr} {rs : List RoundRow}
    (h : roundsFrom out hs cs g c e = some rs) : ∀ r ∈ rs, r.map (·.1) = out.map fun o => variableKey o.1 := by
  unfold roundsFrom at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · intro r hr
    obtain ⟨l, _, h1⟩ := each_member (each_mapM.1 h) r hr
    obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.1 h1
    exact cells_names (each_mapM.1 h2)
  · cases h

theorem rounds_names {q : Stmt} {rs : List RoundRow} (h : q.rounds = some rs) : ∀ r ∈ rs, r.map (·.1) = q.output.map fun o => variableKey o.1 := by
  unfold Stmt.rounds at h
  split at h
  · exact roundsFrom_names (Option.filter_eq_some_iff.1 h).1
  · split at h
    · exact roundsFrom_names h
    · cases h
  · split at h
    · exact roundsFrom_names h
    · cases h
  · cases h

/-- 題名: FOR の問い合わせと、その直後の文が読めたなら、書き出した回数は問い合わせの行の数と同じで、その文が変数に入れる値は、その回の行である

行は、書かれた定数の配列の順に数える。問い合わせが返す行の全体は、この並びと、行の順序を除いて同じである。条件の下の FOR では、変数に値を入れる文に付く条件を除いた文に
ついて述べる。

変数:
* `M` — 関数の意味
* `T` — テーブルの内容
* `env` — 読み取りが木の外に尋ねること
* `s` — 問い合わせの前に見えるもの
* `it` — FOR の問い合わせ
* `it'` — 変数に値を入れる文
* `m` — 問い合わせへの、解析器の答え
* `m'` — 変数に値を入れる文への、解析器の答え
* `x` — 問い合わせを読んだ結果
* `y` — 変数に値を入れる文を読んだ結果
* `k` — 何回目か（0 から）
* `n` — 書き出した回数。0 でない -/
theorem for_round {M : Meaning} (hM : Generates M) {T : Tables} {env : Env} {s : Scope} {it it' : Script.Item} {m m' : Msg} {x y : List Command × Scope} {k n : Nat}
    (h : it.read env s m = .ok x) (hk : it.kind = .listed k n) (hn : n ≠ 0) (h' : it'.read env x.2 m' = .ok y) :
    ∃ q joined rows row, it.raw env s m = .ok (.query q, joined) ∧ (∀ res, Stmt.Ev M T q res ↔ ∃ K, res = .ok K ∧ K.Perm rows) ∧ rows.length = n ∧ rows[k]? = some row ∧
      ∃ o ds a fs, it'.original env x.2 m' = .ok ([o], ds) ∧ o = .set a ∧
        (∀ res, Stmt.Ev M T a.query res ↔ res = .ok [[some (.struct row)]]) ∧
        a.cols.map (·.type) = [.struct fs] ∧ (fs.map fun f => variableKey f.1) = q.output.map fun o => variableKey o.1 := by
  obtain ⟨q, joined, rs, h1, h2, h3, h45⟩ := listed_ok h hk
  obtain ⟨r, h4, h5⟩ := h45 hn
  obtain ⟨o, ds, a, h6, h7, h8⟩ := follows_ok h' h5
  obtain ⟨rows, h9, h10⟩ := rounds_ev hM (T := T) h2
  have h11 := each_mapM.1 h9
  obtain ⟨row, h12, h13⟩ := h11.get h4
  obtain ⟨fs, h14, h15⟩ := round_fields h8
  refine ⟨q, joined, rows, row, h1, h10, h11.length.symm.trans h3, h12, o, ds, a, fs, h6, h7, round_ev h8 h13, h14, ?_⟩
  rw [← rounds_names h2 r (List.mem_of_getElem? h4)]
  have h16 := congrArg (List.map Prod.fst) h15
  rw [List.map_map, List.map_map] at h16
  exact h16

/-- 題名: 1 回も繰り返さない FOR は、その問い合わせだけに書き直す

変数:
* `served` — 契約が宣言した、スクリプトの外の処理の効果
* `sql` — スクリプト
* `whole` — 書かれたままの文
* `st` — ここまでに覚えたこと
* `c` — FOR の全体
* `r` — 書き直した結果
* `name` — FOR の変数の名前
* `q` — 問い合わせの場所 -/
theorem unturned_pieces {served : List Served} {sql whole : String} {st : Cutting} {c : Cut} {r : Piece × List Piece × Cutting} {name : String} {q : Nat × Nat}
    (h : c.pieces served sql whole st = .ok r) (hc : c.duty = .plain (.unturned name q)) :
    (st.known.lookup (variableKey name)).isSome = false ∧ r.1.kind = .listed 0 0 ∧ textAt sql q = some r.1.sql ∧ r.2.1 = [] ∧ r.2.2 = st := by
  unfold Cut.pieces at h
  obtain ⟨_, _, h⟩ := bind_ok.1 h
  simp only [hc] at h
  obtain ⟨_, h1, h⟩ := bind_ok.1 h
  obtain ⟨t, h2, h⟩ := bind_ok.1 h
  cases h
  refine ⟨?_, rfl, ?_, rfl, rfl⟩
  · unfold Declared.withOwn at h1
    split at h1
    · cases h1
    · rename_i hn; exact Bool.eq_false_iff.2 hn
  unfold spanText at h2
  split at h2
  · rename_i e; cases h2; exact e
  · cases h2

/-- 題名: 1 回も繰り返さないと読んだ FOR の問い合わせは、行を返さず、失敗することも無い

変数:
* `M` — 関数の意味
* `T` — テーブルの内容
* `env` — 読み取りが木の外に尋ねること
* `s` — 問い合わせの前に見えるもの
* `it` — FOR の問い合わせ
* `m` — 問い合わせへの、解析器の答え
* `x` — 問い合わせを読んだ結果
* `k` — 回の番号 -/
theorem for_unturned {M : Meaning} (hM : Generates M) {T : Tables} {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {x : List Command × Scope} {k : Nat}
    (h : it.read env s m = .ok x) (hk : it.kind = .listed k 0) :
    ∃ q joined, it.raw env s m = .ok (.query q, joined) ∧ ∀ res, Stmt.Ev M T q res ↔ res = .ok [] := by
  obtain ⟨q, joined, rs, h1, h2, h3, -⟩ := listed_ok h hk
  obtain ⟨rows, h4, h5⟩ := rounds_ev hM (T := T) h2
  cases List.length_eq_zero_iff.1 h3
  cases h4
  refine ⟨q, joined, h1, fun res => (h5 res).trans ⟨?_, ?_⟩⟩
  · rintro ⟨K, rfl, h⟩; rw [List.perm_nil.1 h]
  · rintro rfl; exact ⟨[], rfl, .refl _⟩

end Flowtract.GoogleSql.Tree

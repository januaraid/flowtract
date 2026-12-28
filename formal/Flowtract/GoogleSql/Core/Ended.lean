import Flowtract.GoogleSql.Core.Several

/-!
# Flowtract.GoogleSql.Core.Ended — a statement about the runs that end, table by table

`Closure.Goal` asks for the statement and for the absence of errors together. Where a run is permitted to fail, such as the first run of a pipeline that reads what earlier runs left, the second is false, and the proof of a
statement about the result has to do without it. `Closure.OkSteps` is `Closure.Steps` for this: nothing has to be shown about errors, and what is known of a table is that its query had a result.
-/

namespace Flowtract.GoogleSql.Core.Closure

/-- 意味: ノードを順に進めて、最後まで成功した実行について示すこと。テーブルごとに、問い合わせに結果があるとし、その行をどの順に保存しても、残りのノードについて同じことが言え、最後の状態が `inv` を満たすこと。
失敗の可能性（`Rel.Risks`）が無いと示せるテーブルでは、エラーが無いことも使ってよい。 -/
def OkSteps (E : RunWorld) (inv : Database → Prop) : Decls → Views → Closure → Database → Prop
  | _, _, [], db => inv db
  | D, vs, (n, .view q _) :: rest, db => OkSteps E inv D ((n, vs.plan q) :: vs) rest db
  | D, vs, (n, .result q cols) :: rest, db => ∀ ch,
    (((cols.pick db (vs.plan q)).push []).den (E.at n) db ch (.top n) (Row.full [])).ok = true →
    (((cols.pick db (vs.plan q)).push []).Risks D (E.at n) db ch (.top n) (Row.full []) → (((cols.pick db (vs.plan q)).push []).den (E.at n) db ch (.top n) (Row.full [])).errs = []) →
      ∀ t, ((((cols.pick db (vs.plan q)).push []).den (E.at n) db ch (.top n) (Row.full [])).rows.filterMap (·.give cols)).Perm t →
        OkSteps E inv (D.left n cols) vs rest (db.set n t)

/-- **One table whose rows are stored as they are.** `plan` is the query with its conditions in place; `hp` is `rfl`. -/
theorem OkSteps.table {E : RunWorld} {inv : Database → Prop} {D : Decls} {vs : Views} {n : String} {q : Rel} {ts : List SqlType} {b : Bool} {rest : Closure} {db : Database} (plan : Rel)
    (h : ∀ ch, (plan.den (E.at n) db ch (.top n) (Row.full [])).ok = true → (plan.Risks D (E.at n) db ch (.top n) (Row.full []) → (plan.den (E.at n) db ch (.top n) (Row.full [])).errs = []) →
      ∀ t, (plan.den (E.at n) db ch (.top n) (Row.full [])).rows.Perm t → OkSteps E inv (D.left n ⟨ts, b, none⟩) vs rest (db.set n t))
    (hp : (vs.plan q).push [] = plan := by rfl) (hs : ts.all SqlType.storedAsIs = true := by decide) : OkSteps E inv D vs ((n, .result q ⟨ts, b, none⟩) :: rest) db := by
  subst hp
  refine fun ch ok he t ht => h ch ok he t ?_
  rwa [show (fun r : Row => r.give ⟨ts, b, none⟩) = some from funext (Row.give_asIs hs), List.filterMap_some] at ht

theorem runNodes_okSteps {E : RunWorld} {inv : Database → Prop} : ∀ (nodes : Closure) {D : Decls} {vs : Views} {db : Database}
    (st : Nat → Step), E.Conforms D.contracts → D.Fits db → typed D vs nodes = true → OkSteps E inv D vs nodes db →
    NoSize (runNodes E vs nodes st db).errs → (runNodes E vs nodes st db).ok = true → inv (runNodes E vs nodes st db).db
  | [], _, _, _, _, _, _, _, h, _, _ => h
  | (n, .view q cols) :: rest, D, vs, db, st, hE, hf, ht, h, hs, ok => by
    simp only [typed, Bool.and_eq_true] at ht
    unfold runNodes at hs ok ⊢
    exact runNodes_okSteps rest _ hE hf ht.2 h hs ok
  | (n, .result q cols) :: rest, D, vs, db, st, hE, hf, ht, h, hs, ok => by
    simp only [typed, Bool.and_eq_true, decide_eq_true_eq] at ht
    unfold runNodes at hs ok ⊢
    dsimp only at hs ok ⊢
    split at ok
    case isFalse => cases ok
    rename_i hok
    simp only [hok, ↓reduceIte] at hs ⊢
    have hq := Delivery.pick_type ht.1.1 ht.1.2 db
    have h1 : ((cols.pick db (vs.plan q)).run (E.at n) db (st 0).choice n).ok = true := by
      unfold Rel.answer at hok
      exact (Bool.and_eq_true_iff.1 hok).1
    refine runNodes_okSteps rest (D := D.left n cols) _ (by rwa [Decls.left_contracts])
      (fits_left hf fun hd r hr => (Rel.answer_delivered (hE n) hf hq r (((st 0).stored.perm _).mem_iff.1 hr)).stored hd) ht.2
      (h (st 0).choice h1 (fun hr => Rel.run_errs (hE n) hf hq hr fun k hk => hs k (List.mem_append_left _ (List.mem_append_left _ hk))) _ ((st 0).stored.perm _).symm)
      (fun k hk => hs k (List.mem_append_right _ hk)) ok

/-- 題名: 複数のテーブルからなるパイプラインの、最後まで成功した実行の結果についての証明は、テーブル 1 つずつの証明から得られる

**The statement about the results, without the absence of errors.** `hw` and `ht` are computed. What is left is `OkSteps`.

変数:
* `D` — 入力テーブルの宣言と契約
* `nodes` — パイプラインの閉包
* `target` — 対象の名前
* `E` — 実行のときの環境
* `db` — 入力
* `st` — エンジンの選択
* `post` — 結果の行について示すこと -/
theorem ok_steps {D : Decls} {nodes : Closure} {target : String} {E : RunWorld} {db : Database} {st : Nat → Step} {post : Table → Prop}
    (hE : E.Conforms D.contracts) (hf : D.Fits db) (hs : ∀ k ∈ sizes nodes target, SizeFits E nodes target db st k)
    (h : OkSteps E (fun db' => ∃ t, db' target = some t ∧ post t) D [] nodes db) (ok : (run E nodes target st db).ok = true)
    (hw : typed D [] nodes = true := by decide +kernel) (ht : hasTable nodes target = true := by decide) : post (run E nodes target st db).rows := by
  have hsize := sizes_enough.1 hs
  have hv : nodes.all (·.2.isView) = false := by
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 ht
    refine Bool.eq_false_iff.2 fun hall => ?_
    have := List.all_eq_true.1 hall x hx
    simp [this] at h
  unfold run at hsize ok ⊢
  simp only [hv, Bool.false_eq_true, ↓reduceIte, ht] at hsize ok ⊢
  split at ok
  · rename_i t e
    simp only [e] at hsize ⊢
    obtain ⟨t', e', hp⟩ := runNodes_okSteps nodes st hE hf hw h hsize ok
    cases e.symm.trans e'
    exact hp
  · cases ok

end Flowtract.GoogleSql.Core.Closure

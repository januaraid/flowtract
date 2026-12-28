import Flowtract.GoogleSql.Tree.Script.Inside

/-!
# Flowtract.GoogleSql.Tree.Script.Objects — what is there after a statement that makes or drops an external table, a view or a model

`Scope.objects` records what every such statement of a script leaves, and `Scope.makeFault?`, `Scope.make` and `Scope.dropObject` decide from it. This file states what BigQuery does, by its public
documentation, apart from that record, and shows that the two agree: a statement that the statements before it make fail is not read, and the record says what is there. Of a name that no statement
before speaks of nothing is known; the note of the statement asks to confirm that it succeeds.
-/

namespace Flowtract.GoogleSql.Tree.Script

/-- 意味: BigQuery に在るもの。データセットであるかどうかと、名前ごとに、その種類。外部テーブルなら、その列（`ObjectKind.files`）も言う。無ければ「なし」。ビューの問い合わせと、モデルの学んだことは、言わない。 -/
abbrev Things := Bool → String → Option ObjectKind

/-- **What CREATE does to what has the name**, by the documentation of the statements.

意味: `kind` のとおりのものを、作り方 `mode` で作る文の後に、その名前で在るもの。引数は、文の前に在るもの。IF NOT EXISTS なら、前から在るものが、その列のまま残る。「なし」は、文が失敗すること。 -/
def created (kind : ObjectKind) (mode : String) : Option ObjectKind → Option (Option ObjectKind)
  | none => some (some kind)
  | some old =>
    if mode = "CREATE_IF_NOT_EXISTS" then some (some old)
    else if mode = "CREATE_OR_REPLACE" ∧ old.said = kind.said then some (some kind)
    else none

/-- 意味: `kind` と同じ種類のものを消す文の後に、その名前で在るもの。`quiet` は、IF EXISTS と書かれていること。「なし」は、文が失敗すること。 -/
def dropped (kind : ObjectKind) (quiet : Bool) : Option ObjectKind → Option (Option ObjectKind)
  | none => if quiet then some none else none
  | some old => if old.said = kind.said then some none else none

/-- 意味: CREATE EXTERNAL TABLE の文 `c` が作るもの。列は、文に書かれた順の列に、WITH PARTITION COLUMNS の列を続けたもの。 -/
def written (c : RawFiles) : ObjectKind :=
  .files ((c.2.2.1 ++ c.2.2.2.2.2.2.2.getD []).map fun d => d.2.2.2.2.1) (c.2.2.2.2.2.2.2.getD []).length (namesFiles c.2.1)

/-- 意味: 外部テーブル、ビュー、モデル、データセットを作るか消す文の、作るか消すもの（消す文では、種類だけに意味がある）と、名前と、することの表。ほかの文では「なし」。 -/
def effect? : RawStmt → Option (ObjectKind × String × (Option ObjectKind → Option (Option ObjectKind)))
  | .unstored (.files c) => some (written c, pathName c.1.2.1, created (written c) c.1.2.2.2)
  | .unstored (.model c) => some (.model, pathName c.1.2.1, created .model c.1.2.2.2)
  | .create c => if c.view then some (.view, c.name, created .view c.mode) else none
  | .aside (.schema c) => some (.schema, pathName c.1.1.2.1, created .schema c.1.1.2.2.2)
  | .drop object quiet path _ => (rowless.lookup object).map fun k => (k, pathName path, dropped k (quiet.getD false))
  | _ => none

/-- 意味: スクリプトの前の文が残した記録が、在るもの `w` のとおりであること。種類だけでなく、外部テーブルの列も同じである。 -/
def Knows (w : Things) (s : Scope) : Prop :=
  ∀ d name o, s.object? name d = some o → w d name = if o.there then some o.kind else none

/-- 意味: `w` のうち、名前 `name` で在るものだけを `v` に替えたもの。 -/
def put (w : Things) (d : Bool) (name : String) (v : Option ObjectKind) : Things := fun e n => if e = d ∧ n = name then v else w e n

/-- 補助定理: 記録を 1 つ加えると、その名前についての記録だけが替わる。 -/
theorem object_cons {s : Scope} {o : ScopeObject} {name : String} {d : Bool} {r : Scope} (h : r.objects = o :: s.objects) :
    r.object? name d = if o.name = name ∧ o.kind.apart = d then some o else s.object? name d := by
  simp only [Scope.object?, h, List.find?_cons]
  by_cases hc : o.name = name ∧ o.kind.apart = d
  · simp [hc.1, hc.2]
  · rw [ite_eq_right hc]
    have : (o.name == name && o.kind.apart == d) = false := by
      cases hb : (o.name == name && o.kind.apart == d) with
      | false => rfl
      | true => exact absurd (by simpa using hb) hc
    rw [this]

/-- 補助定理: 名前についての記録を 1 つ加えた後の `Knows`。 -/
theorem Knows.cons {w : Things} {s r : Scope} {o : ScopeObject} (hk : Knows w s) (h : r.objects = o :: s.objects) :
    Knows (put w o.kind.apart o.name (if o.there then some o.kind else none)) r := by
  intro d name x hx
  rw [object_cons h] at hx
  split at hx
  · rename_i he; cases hx; simp [put, he.1, he.2]
  · rename_i he
    rw [← hk d name x hx, put, ite_eq_right fun hh => he ⟨hh.2.symm, hh.1.symm⟩]

/-- 補助定理: 作る文について、`Scope.makeFault?` と `Scope.make` は、`created` のとおりである。 -/
theorem make_known {w : Things} {s r : Scope} {kind : ObjectKind} {name mode : String} (hk : Knows w s) (hm : mode = "CREATE_DEFAULT" ∨ mode = "CREATE_OR_REPLACE" ∨ mode = "CREATE_IF_NOT_EXISTS")
    (hf : s.makeFault? kind name mode = none) (hr : r.objects = s.make { name, kind } mode) :
    ((s.object? name kind.apart).isSome = true → (created kind mode (w kind.apart name)).isSome = true) ∧
    ∀ v, created kind mode (w kind.apart name) = some v → ((s.object? name kind.apart).isSome = true ∨ v = some kind) → Knows (put w kind.apart name v) r := by
  unfold Scope.makeFault? at hf
  unfold Scope.make at hr
  cases ho : s.object? name kind.apart with
  | none =>
    simp only [ho, Option.any_none, Bool.and_false, Bool.false_eq_true, ite_false] at hr
    refine ⟨nofun, fun v _ hv => ?_⟩
    rcases hv with hv | rfl
    · cases hv
    · exact hk.cons hr
  | some o =>
    simp only [ho] at hf hr
    split at hf
    · cases hf
    split at hf
    · cases hf
    · rename_i hs
      have hs : o.kind.said = kind.said := Classical.byContradiction hs
      split at hf
      · cases hf
      · rename_i hd
        have hw := hk _ _ _ ho
        cases ht : o.there with
        | false =>
          simp only [ht, Option.any_some, Bool.and_false, Bool.false_eq_true, ite_false] at hr hw
          rw [hw]
          exact ⟨fun _ => rfl, fun v hv _ => by cases hv; exact hk.cons hr⟩
        | true =>
          simp only [ht, ite_true] at hw
          rw [hw]
          rcases hm with hm | hm | hm
          · exact absurd (by rw [ht, hm]; rfl) hd
          · subst hm
            simp only [show ("CREATE_OR_REPLACE" == "CREATE_IF_NOT_EXISTS") = false from rfl, Bool.false_and, Bool.false_eq_true, ite_false] at hr
            have hc : created kind "CREATE_OR_REPLACE" (some o.kind) = some (some kind) := by simp [created, hs]
            exact ⟨fun _ => by rw [hc]; rfl, fun v hv _ => by rw [hc] at hv; cases hv; exact hk.cons hr⟩
          · subst hm
            simp only [ht, Option.any_some, beq_self_eq_true, Bool.and_self, ite_true] at hr
            refine ⟨fun _ => by simp [created], fun v hv _ d n x hx => ?_⟩
            have hc : created kind "CREATE_IF_NOT_EXISTS" (some o.kind) = some (some o.kind) := by simp [created]
            rw [hc] at hv
            cases hv
            have hx : s.object? n d = some x := by simpa only [Scope.object?, hr] using hx
            rw [← hk d n x hx]
            unfold put
            split
            · rename_i he; rw [he.1, he.2, hw]
            · rfl

private theorem one_mode {m : String} (h : ¬(m ≠ "CREATE_DEFAULT" ∧ m ≠ "CREATE_OR_REPLACE" ∧ m ≠ "CREATE_IF_NOT_EXISTS")) :
    m = "CREATE_DEFAULT" ∨ m = "CREATE_OR_REPLACE" ∨ m = "CREATE_IF_NOT_EXISTS" :=
  Decidable.byContradiction fun hh => h ⟨fun e => hh (.inl e), fun e => hh (.inr (.inl e)), fun e => hh (.inr (.inr e))⟩

theorem filesOf_made {s : Scope} {c : RawFiles} {r : List Command × Scope} (h : s.filesOf c = .ok r) :
    s.makeFault? (written c) (pathName c.1.2.1) c.1.2.2.2 = none ∧
      (c.1.2.2.2 = "CREATE_DEFAULT" ∨ c.1.2.2.2 = "CREATE_OR_REPLACE" ∨ c.1.2.2.2 = "CREATE_IF_NOT_EXISTS") := by
  unfold Scope.filesOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hn
    replace h := (withReasons_ok.1 h).2
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hm
        exact ⟨(Option.or_eq_none_iff.1 hn).2, one_mode hm⟩

theorem modelOf_made {s : Scope} {c : RawModel} {r : List Command × Scope} (h : s.modelOf c = .ok r) :
    s.makeFault? .model (pathName c.1.2.1) c.1.2.2.2 = none ∧ (c.1.2.2.2 = "CREATE_DEFAULT" ∨ c.1.2.2.2 = "CREATE_OR_REPLACE" ∨ c.1.2.2.2 = "CREATE_IF_NOT_EXISTS") := by
  unfold Scope.modelOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hm
        exact ⟨(Option.or_eq_none_iff.1 hn).2, one_mode hm⟩

theorem asideOf_made {s : Scope} {c : RawSchema} {r : List Command × Scope} (h : s.asideOf (.schema c) = .ok r) :
    s.makeFault? .schema (pathName c.1.1.2.1) c.1.1.2.2.2 = none ∧
      (c.1.1.2.2.2 = "CREATE_DEFAULT" ∨ c.1.1.2.2.2 = "CREATE_OR_REPLACE" ∨ c.1.1.2.2.2 = "CREATE_IF_NOT_EXISTS") := by
  unfold Scope.asideOf at h
  split at h
  · cases h
  · rename_i hn
    unfold RawAside.fault? at hn
    dsimp only at hn
    split at hn
    · cases hn
    split at hn
    · cases hn
    · rename_i hm
      exact ⟨(Option.or_eq_none_iff.1 hn).1, (Classical.not_and_iff_not_or_not.1 hm).imp Classical.not_not.1 fun h => .inr (Classical.not_not.1 h)⟩

theorem createOf_made {s : Scope} {c : RawTable} {place : Option String} {joined : List (Col × String)} {r : List Command × Scope} (hv : c.view = true)
    (h : (RawStmt.create c).commands s place joined = .ok r) :
    s.makeFault? .view c.name c.mode = none ∧ (c.mode = "CREATE_DEFAULT" ∨ c.mode = "CREATE_OR_REPLACE" ∨ c.mode = "CREATE_IF_NOT_EXISTS") ∧
      r.2.objects = s.make { name := c.name, kind := .view } c.mode := by
  rw [RawStmt.create_view hv] at h
  obtain ⟨b, h1, rfl⟩ := map_ok.1 h
  have key : Yields (fun _ => s.viewReasons c = [] ∧ (c.mode = "CREATE_DEFAULT" ∨ c.mode = "CREATE_OR_REPLACE" ∨ c.mode = "CREATE_IF_NOT_EXISTS")) (s.createOf c) := by
    unfold Scope.createOf
    dsimp only
    refine yields_bind fun src _ => yields_bind fun temp _ => yields_bind fun mode' hm => ?_
    refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
    refine yields_ite (fun _ => yields_bind nofun) fun _ => ?_
    refine yields_bind fun _ hr => fun _ _ => ⟨(by have h := (withReasons_ok.1 hr).1; simp only [List.append_eq_nil_iff] at h; exact h.1.1.1.1.1.1), ?_⟩
    refine one_mode fun ⟨h1, h2, h3⟩ => ?_
    unfold createMode at hm
    split at hm
    · exact h1 ‹_›
    · exact h2 ‹_›
    · exact h3 ‹_›
    · cases hm
  obtain ⟨hr, hm⟩ := key _ h1
  refine ⟨?_, hm, by simp only [Scope.shown, hv, ite_true]⟩
  have := (List.append_eq_nil_iff.1 hr).1
  rw [List.map_eq_nil_iff, Option.toList_eq_nil_iff, ite_eq_left hv, Option.or_eq_none_iff] at this
  exact this.1

/-- 題名: 外部テーブル、ビュー、モデルを作るか消す文は、前の文のためにいつも失敗するなら、読まれない。読めれば、後に在るものは、外部テーブルの列まで、記録のとおりである

意味: 文の後に在るもの `v` は、公式文書の言う、文の効果 `f` による。前の文が言っている名前では、`v` がどれであっても、記録と同じである。IF NOT EXISTS の文では、`v` は前の文が作ったもので、その列を持つ。
前のどの文も言っていない名前では、後に在るものが、文の言うとおりのものである（`v = some kind`）か、無い（`v = none`）ときに同じである。

述べていないこと: 前の文が何も言っていない名前のものが、ジョブの前から在るかどうか。それで文が失敗しないことと、IF NOT EXISTS の文が残すものが、文の言うとおりのものであることは、文についての前提の文が、外で確かめることとして挙げる。
ビューの問い合わせと、モデルが学んだことは、`Things` が言わない。行を保存するテーブルも `Things` に無い。その名前で普通のテーブルが在るときのこと（文は失敗する）は、
`Translate.step_drops` が言う。列の一覧の無い CREATE EXTERNAL TABLE では、記録の列は空で、後に在るものの列については何も言わない。スクリプトの全体については、`Translate.step_objects` が言う。

変数:
* `w` — 文の前に、BigQuery に在るもの
* `s` — 文の前に見えるもの
* `st` — 文。例: `CREATE EXTERNAL TABLE IF NOT EXISTS …`
* `r` — 文を読んだ結果
* `kind` — 文が作るか消すもの。外部テーブルなら、文に書かれた列も言う
* `f` — 文が、同じ名前で在るものに対してすること。「なし」は失敗 -/
theorem object_followed {w : Things} {s : Scope} {st : RawStmt} {place : Option String} {joined : List (Col × String)} {r : List Command × Scope} {kind : ObjectKind} {name : String}
    {f : Option ObjectKind → Option (Option ObjectKind)} (h : st.commands s place joined = .ok r) (he : effect? st = some (kind, name, f)) (hk : Knows w s) :
    ((s.object? name kind.apart).isSome = true → (f (w kind.apart name)).isSome = true) ∧
    ∀ v, f (w kind.apart name) = some v → ((s.object? name kind.apart).isSome = true ∨ v = none ∨ v = some kind) → Knows (put w kind.apart name v) r.2 := by
  have making {k : ObjectKind} {n mode : String} (hc : mode = "CREATE_DEFAULT" ∨ mode = "CREATE_OR_REPLACE" ∨ mode = "CREATE_IF_NOT_EXISTS") (hf : s.makeFault? k n mode = none)
      (hr : r.2.objects = s.make { name := n, kind := k } mode) : ((s.object? n k.apart).isSome = true → (created k mode (w k.apart n)).isSome = true) ∧
      ∀ v, created k mode (w k.apart n) = some v → ((s.object? n k.apart).isSome = true ∨ v = none ∨ v = some k) → Knows (put w k.apart n v) r.2 := by
    have key := make_known hk hc hf hr
    refine ⟨key.1, fun v hv hh => key.2 v hv ?_⟩
    rcases hh with hh | rfl | hh
    · exact .inl hh
    · exfalso
      unfold created at hv
      split at hv
      · cases hv
      · repeat' split at hv
        all_goals cases hv
    · exact .inr hh
  unfold effect? at he
  split at he
  · rename_i c
    cases he
    obtain ⟨hf, hc⟩ := filesOf_made h
    exact making (k := written c) hc hf (by rw [filesOf_ok h]; rfl)
  · rename_i c
    cases he
    obtain ⟨hf, hc⟩ := modelOf_made h
    exact making (k := .model) hc hf (by rw [modelOf_ok h])
  · rename_i c
    split at he
    · rename_i hv
      cases he
      obtain ⟨hf, hc, hr⟩ := createOf_made hv h
      exact making (k := .view) hc hf hr
    · cases he
  · rename_i c
    cases he
    obtain ⟨hf, hc⟩ := asideOf_made h
    exact making (k := .schema) hc hf (by rw [asideOf_ok h]; rfl)
  · rename_i object quiet path mode
    obtain ⟨k, hl, he⟩ := Option.map_eq_some_iff.1 he
    cases he
    dsimp only [RawStmt.commands] at h
    rw [hl] at h
    obtain ⟨hr, h1, h2⟩ := dropObject_ok h
    have hr : r.2.objects = { name := pathName path, kind, there := false } :: s.objects := by rw [hr]
    have ha : (s.object? (pathName path) kind.apart) = s.object? (pathName path) := by
      have : kind.apart = false := by
        simp only [rowless, List.lookup] at hl
        repeat' split at hl
        all_goals cases hl
        all_goals rfl
      rw [this]
    refine ⟨fun hs => ?_, fun v hv hh => ?_⟩
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hs
      have hw := hk _ _ _ ho
      rw [ha] at ho
      simp only [ho, Option.all_some, beq_iff_eq] at h1 h2
      rw [hw]
      cases ht : o.there with
      | true => simp [dropped, h2]
      | false =>
        cases hq : quiet.getD false with
        | true => simp [dropped]
        | false => exact absurd (h1 hq) (by simp [ht])
    · have hv : v = none := by
        unfold dropped at hv
        repeat' split at hv
        all_goals cases hv
        all_goals rfl
      subst hv
      exact hk.cons hr
  · cases he

theorem latest_find {o : ScopeObject} : ∀ {l : List ScopeObject}, o ∈ latest l → l.find? (·.name == o.name) = some o
  | [], h => by cases h
  | x :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
      have : (x.name == o.name) = false := beq_eq_false_iff_ne.2 fun e => bne_iff_ne.1 h2 e.symm
      rw [List.find?_cons, this]
      exact latest_find h1

/-- 題名: スクリプトの後に在るとする外部テーブル、ビュー、モデルは、BigQuery に、その名前で在り、外部テーブルなら、その列も同じである

意味: 下流のノードが読む外部テーブルの列は、この一覧（`Scope.present`）から決まる（`Translate.step_files`）。

述べていないこと: 記録が在るもののとおりであること（`Knows`）。1 つの文がそれを保つことは、`object_followed` が、渡された変換のスクリプトのすべての文の後にもそうであることは、`Translate.step_objects` が述べる。

変数:
* `w` — スクリプトの後に、BigQuery に在るもの
* `s` — スクリプトの後に見えるもの
* `o` — 在るとする 1 つ。例: 列が `id` と `amount` の外部テーブル `p.lake.files` -/
theorem present_known {w : Things} {s : Scope} (hk : Knows w s) : ∀ o ∈ s.present, w false o.name = some o.kind := by
  intro o ho
  obtain ⟨h1, h2⟩ := List.mem_filter.1 ho
  have h3 := latest_find h1
  rw [List.find?_filter] at h3
  have h4 : s.object? o.name = some o := by
    rw [← h3]
    unfold Scope.object?
    congr 1
    funext x
    cases x.kind.apart <;> simp <;> rfl
  rw [hk _ _ _ h4, ite_eq_left h2]

end Flowtract.GoogleSql.Tree.Script

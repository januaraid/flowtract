import Flowtract.Assess.Scripts

/-!
# Flowtract.Assess.Paused — a script that waits for an answer goes on where it stopped

A statement that makes a table changes what the next one can see, so a script of `k` such statements takes `k` rounds.
`Translate.Desk.jobs` reads a script from its first statement. Read again in every round, the work grows with the square of the
script. Here the place of the first statement without an answer is kept (`Place`), and the next round reads on from there.

What is asked is the same: going on from the place is stopping again from the first statement (`stopJobs_resume`), and where a script
stops, `Desk.jobs` waits for the same requests (`stopJobs_waits`).
-/

namespace Flowtract.Assess

open Flowtract.GoogleSql.Tree (Scope)
open Flowtract.Translate

/-- 意味: スクリプトの読み取りが止まった場所。`job` は、`j` 番目のジョブの構文木がまだ無いところ。`item` は、`j` 番目のジョブの `k` 番目の文の答えが
まだ無いところで、`its` は残りの文、`texts` は後のジョブ。`s` は、そこで見えるもの。 -/
inductive Place where
  | job (j : Nat) (s : Scope) (texts : List String)
  | item (j k : Nat) (s : Scope) (its : List GoogleSql.Tree.Script.Item) (texts : List String)

/-- 意味: ジョブの文を順に読み、答えの無い最初の文の場所と、そこで要る要求を返す。すべて読めれば、後に見えるもの。断られれば「なし」。 -/
def stopItems (t : Desk) (j : Nat) (texts : List String) : Nat → Scope → List GoogleSql.Tree.Script.Item →
    Option (Place × List Translate.Request) ⊕ Scope
  | _, s, [] => .inr s
  | k, s, it :: its =>
    match (t.statement j k s it).bind (answerOf t.ds t.responses t.node ·) with
    | .ok (some (m, _)) =>
      match t.reads s it m with
      | .ok (_, s') => stopItems t j texts (k + 1) s' its
      | .error _ => .inl none
    | .ok none =>
      match t.items j k s (it :: its) [] with
      | .ok (.wait rs) => .inl (some (.item j k s (it :: its) texts, rs))
      | _ => .inl none
    | .error _ => .inl none

/-- 意味: ジョブを順に読み、最初に止まる場所と、そこで要る要求を返す。止まらなければ「なし」。 -/
def stopJobs (t : Desk) : Nat → Scope → List String → Option (Place × List Translate.Request)
  | _, _, [] => none
  | j, s, text :: texts =>
    match t.parse j text with
    | .error _ => none
    | .ok r =>
      match answerOf t.ds t.responses t.node r (jobPlacesIn t.queries (t.joined j) text) with
      | .ok (some (m, _)) =>
        match GoogleSql.Tree.Script.items t.served (t.joined j) text m with
        | .error _ => none
        | .ok its =>
          match stopItems t j texts 0 s its with
          | .inl r => r
          | .inr s' => stopJobs t (j + 1) s'.nextJob texts
      | .ok none => some (.job j s (text :: texts), [r])
      | .error _ => none

/-- 意味: 止まった場所から読み進め、次に止まる場所と、そこで要る要求を返す。止まらなければ「なし」。 -/
def Place.stop (t : Desk) : Place → Option (Place × List Translate.Request)
  | .job j s texts => stopJobs t j s texts
  | .item j k s its texts =>
    match stopItems t j texts k s its with
    | .inl r => r
    | .inr s' => stopJobs t (j + 1) s'.nextJob texts

theorem stopItems_waits {t : Desk} {j : Nat} {texts : List String} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope},
    (∀ p rs, stopItems t j texts k s its = .inl (some (p, rs)) → t.items j k s its [] = .ok (.wait rs)) ∧
      ∀ s', stopItems t j texts k s its = .inr s' → ∃ cs ex, t.items j k s its [] = .ok (.read cs s' ex)
  | [], k, s => ⟨fun p rs h => by simp [stopItems] at h, fun s' h => by
      simp only [stopItems, Sum.inr.injEq] at h; subst h; exact ⟨[], [], by simp [Desk.items]⟩⟩
  | it :: its, k, s => by
    unfold stopItems
    split
    · rename_i m payload ha
      obtain ⟨r, h1, h2⟩ := bind_ok ha
      split
      · rename_i cs s' hr
        obtain ⟨hw, hd⟩ := stopItems_waits (t := t) (j := j) (texts := texts) (its := its) (k := k + 1) (s := s')
        refine ⟨fun p rs h => ?_, fun s'' h => ?_⟩
        · simp only [Desk.items]
          exact bind_ok_iff.2 ⟨r, h1, bind_ok_iff.2 ⟨_, Desk.answer_ok.2 h2, by simp only [hr]; exact bind_ok_iff.2 ⟨_, hw p rs h, rfl⟩⟩⟩
        · obtain ⟨cs', ex, h⟩ := hd s'' h
          refine ⟨cs ++ cs', (r, payload, cs.flatMap fun c => (queriedWrites s c).map (·, t.shown it)) :: ex, ?_⟩
          simp only [Desk.items]
          exact bind_ok_iff.2 ⟨r, h1, bind_ok_iff.2 ⟨_, Desk.answer_ok.2 h2, by simp only [hr]; exact bind_ok_iff.2 ⟨_, h, rfl⟩⟩⟩
      · exact ⟨nofun, nofun⟩
    · split
      · rename_i rs h
        refine ⟨fun p rs' h' => ?_, nofun⟩
        cases h'
        exact h
      · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩

/-- 題名: スクリプトの読み取りが止まる場所で要る要求は、最初の文から読んだときに待つ要求と同じである

変数:
* `t` — スクリプトの読み取りに渡すもの
* `texts` — ジョブの文字列
* `j` — 最初のジョブの番号
* `s` — 最初の文の前に見えるもの
* `p` — 止まった場所
* `rs` — そこで要る要求 -/
theorem stopJobs_waits {t : Desk} : ∀ {texts : List String} {j : Nat} {s : Scope} {p : Place} {rs : List Translate.Request},
    stopJobs t j s texts = some (p, rs) → t.jobs j s texts = .ok (.wait rs)
  | [], j, s, p, rs, h => by simp [stopJobs] at h
  | text :: texts, j, s, p, rs, h => by
    unfold stopJobs at h
    simp only [Desk.jobs]
    split at h
    · cases h
    · rename_i r h1
      refine bind_ok_iff.2 ⟨r, h1, ?_⟩
      split at h
      · rename_i h2
        refine bind_ok_iff.2 ⟨_, h2, ?_⟩
        split at h
        · cases h
        · rename_i its h3
          simp only [h3]
          split at h
          · rename_i h4
            subst h
            exact bind_ok_iff.2 ⟨_, stopItems_waits.1 _ _ h4, rfl⟩
          · rename_i s' h4
            obtain ⟨cs, ex, h5⟩ := stopItems_waits.2 _ h4
            exact bind_ok_iff.2 ⟨_, h5, bind_ok_iff.2 ⟨_, stopJobs_waits h, rfl⟩⟩
      · rename_i h2
        cases h
        exact bind_ok_iff.2 ⟨_, h2, rfl⟩
      · cases h

theorem stopItems_resume {t : Desk} {rs' : List Response} (h : More t.responses rs') {j : Nat} {texts : List String} :
    ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope},
    (∀ p rs, stopItems t j texts k s its = .inl (some (p, rs)) → ∃ k' s' its', p = .item j k' s' its' texts ∧
      stopItems { t with responses := rs' } j texts k s its = stopItems { t with responses := rs' } j texts k' s' its') ∧
      ∀ s', stopItems t j texts k s its = .inr s' → stopItems { t with responses := rs' } j texts k s its = .inr s'
  | [], k, s => ⟨fun p rs h => by simp [stopItems] at h, fun s' h => by simpa only [stopItems] using h⟩
  | it :: its, k, s => by
    rw [stopItems]
    split
    · rename_i m payload ha
      obtain ⟨r, h1, h2⟩ := bind_ok ha
      have ha' : (Desk.statement { t with responses := rs' } j k s it).bind (answerOf t.ds rs' t.node ·) = .ok (some (m, payload)) :=
        bind_ok_iff.2 ⟨r, h1, answerOf_more h h2⟩
      split
      · rename_i cs s' hr
        have e : stopItems { t with responses := rs' } j texts k s (it :: its) = stopItems { t with responses := rs' } j texts (k + 1) s' its := by
          have hr : Desk.reads { t with responses := rs' } s it m = _ := hr
          rw [stopItems]; simp only [ha', hr]
        rw [e]
        exact stopItems_resume h
      · exact ⟨nofun, nofun⟩
    · split
      · refine ⟨fun p rs h' => ?_, nofun⟩
        cases h'
        exact ⟨_, _, _, rfl, rfl⟩
      · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩

/-- 題名: 答えが増えた後に、止まった場所から読み進めた結果は、最初の文から読み直した結果と同じである

**Going on is reading again from the first statement**, with the answers of before and more.

変数:
* `t` — スクリプトの読み取りに渡すもの
* `rs'` — 増えた後の答え
* `texts` — ジョブの文字列
* `j` — 最初のジョブの番号
* `s` — 最初の文の前に見えるもの
* `p` — 前に止まった場所
* `rs` — そこで要った要求 -/
theorem stopJobs_resume {t : Desk} {rs' : List Response} (h : More t.responses rs') :
    ∀ {texts : List String} {j : Nat} {s : Scope} {p : Place} {rs : List Translate.Request},
    stopJobs t j s texts = some (p, rs) → stopJobs { t with responses := rs' } j s texts = p.stop { t with responses := rs' }
  | [], j, s, p, rs, he => by simp [stopJobs] at he
  | text :: texts, j, s, p, rs, he => by
    unfold stopJobs at he
    split at he
    · cases he
    · rename_i r h1
      split at he
      · rename_i m payload h2
        have h1' : Desk.parse { t with responses := rs' } j text = .ok r := h1
        have h2' : answerOf t.ds rs' t.node r (jobPlacesIn t.queries (Desk.joined { t with responses := rs' } j) text) = _ := answerOf_more h h2
        split at he
        · cases he
        · rename_i its h3
          have h3' : GoogleSql.Tree.Script.items (Desk.served { t with responses := rs' }) (Desk.joined { t with responses := rs' } j) text m = .ok its := h3
          rw [stopJobs]
          simp only [h1', h2', h3']
          split at he
          · rename_i h4
            subst he
            obtain ⟨k', s', its', rfl, e⟩ := (stopItems_resume h).1 _ _ h4
            rw [e]
            rfl
          · rename_i s' h4
            rw [(stopItems_resume h).2 _ h4]
            exact stopJobs_resume h he
      · cases he
        rfl
      · cases he

/-- 意味: ノードの、止まっているスクリプト。`desk` は、答えと実行の種類から、読み取りに渡すものを作る。`places` は、実行の種類ごとの、止まった場所。 -/
structure Paused where
  desk : List Response → String → Desk
  places : List (String × Place)

/-- 意味: 増えた答えで、止まっているスクリプトのどれをも読み進める。どれもまた止まれば、その場所と要求。1 つでも終わるか断られれば「なし」で、ノードは
最初から読み直す。 -/
def Paused.next (w : Paused) (responses : List Response) : Option (Paused × List Translate.Request) :=
  if w.places.isEmpty then none else
  (w.places.mapM fun (x : String × Place) => (x.2.stop (w.desk responses x.1)).map fun y => ((x.1, y.1), y.2)).map fun l =>
    ({ w with places := l.map (·.1) }, l.flatMap (·.2))

end Flowtract.Assess

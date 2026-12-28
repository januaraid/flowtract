import Flowtract.Assess.Scripts

/-!
# Flowtract.Assess.Paused — a script that waits for an answer goes on where it stopped

A statement that makes a table changes what the next one can see, so a script of `k` such statements takes `k` rounds.
`Translate.Desk.jobs` reads a script from its first statement. Read again in every round, the work grows with the square of the
script. Here the place of the first statement without an answer is kept (`Place`), and the next round reads on from there.

What is asked is the same: going on from the place is stopping again from the first statement (`stopJobs_resume`), and where a script
stops, `Desk.jobs` waits for the same requests (`stopJobs_waits`).

The functions hand on the answers they read, over all rounds (`ReadAnswer`). No decision uses this list; it is there so that a theorem can say how much is
read: every answer of a script at most once, however many rounds it takes (`Flowtract.Assess.ReadOnce`).
-/

namespace Flowtract.Assess

open Flowtract.GoogleSql.Tree (Scope)
open Flowtract.Translate

/-- 意味: スクリプトの読み取りが止まった場所。`job` は、`j` 番目のジョブの構文木がまだ無いところ。`item` は、`j` 番目のジョブの `k` 番目の文の答えが
まだ無いところで、`its` は残りの文、`texts` は後のジョブ。`s` は、そこで見えるもの。 -/
inductive Place where
  | job (j : Nat) (s : Scope) (texts : List String)
  | item (j k : Nat) (s : Scope) (its : List GoogleSql.Tree.Script.Item) (texts : List String)

/-- 意味: 読み取りが内容を読んだ答え 1 つ。要求の名前と、答えの内容。 -/
abbrev ReadAnswer := String × ByteArray

/-- 意味: ジョブの文を順に読み、答えの無い最初の文の場所と、そこで要る要求を返す。すべて読めれば、後に見えるもの。断られれば「なし」。2 つ目の結果は、`read` の前に、
ここで読んだ答えを、後に読んだものから順に加えたもの。 -/
def stopItems (t : Desk) (j : Nat) (texts : List String) : Nat → Scope → List GoogleSql.Tree.Script.Item → List ReadAnswer →
    (Option (Place × List Translate.Request) ⊕ Scope) × List ReadAnswer
  | _, s, [], read => (.inr s, read)
  | k, s, it :: its, read =>
    match (t.statement j k s it).bind (answerOf t.ds t.responses t.node ·) with
    | .ok (some (m, payload)) =>
      match t.reads s it m with
      | .ok (_, s') => stopItems t j texts (k + 1) s' its ((statementId t.node t.path j k, payload) :: read)
      | .error _ => (.inl none, (statementId t.node t.path j k, payload) :: read)
    | .ok none =>
      match t.items j k s (it :: its) [] with
      | .ok (.wait rs) => (.inl (some (.item j k s (it :: its) texts, rs)), read)
      | _ => (.inl none, read)
    | .error _ => (.inl none, read)

/-- 意味: ジョブを順に読み、最初に止まる場所と、そこで要る要求を返す。止まらなければ「なし」。2 つ目の結果は、`read` に、ここで読んだ答えを加えたもの。 -/
def stopJobs (t : Desk) : Nat → Scope → List String → List ReadAnswer → Option (Place × List Translate.Request) × List ReadAnswer
  | _, _, [], read => (none, read)
  | j, s, text :: texts, read =>
    match t.parse j text with
    | .error _ => (none, read)
    | .ok r =>
      match answerOf t.ds t.responses t.node r (jobPlacesIn t.queries (t.joined j) text) with
      | .ok (some (m, payload)) =>
        match GoogleSql.Tree.Script.items t.served (t.joined j) text m with
        | .error _ => (none, (parseId t.node t.path j, payload) :: read)
        | .ok its =>
          match stopItems t j texts 0 s its ((parseId t.node t.path j, payload) :: read) with
          | (.inl r, read) => (r, read)
          | (.inr s', read) => stopJobs t (j + 1) s'.nextJob texts read
      | .ok none => (some (.job j s (text :: texts), [r]), read)
      | .error _ => (none, read)

/-- 意味: 止まった場所から読み進め、次に止まる場所と、そこで要る要求を返す。止まらなければ「なし」。2 つ目の結果は、`read` に、ここで読んだ答えを加えたもの。 -/
def Place.stop (t : Desk) (read : List ReadAnswer) : Place → Option (Place × List Translate.Request) × List ReadAnswer
  | .job j s texts => stopJobs t j s texts read
  | .item j k s its texts =>
    match stopItems t j texts k s its read with
    | (.inl r, read) => (r, read)
    | (.inr s', read) => stopJobs t (j + 1) s'.nextJob texts read

theorem stopItems_waits {t : Desk} {j : Nat} {texts : List String} : ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {read : List ReadAnswer},
    (∀ p rs, (stopItems t j texts k s its read).1 = .inl (some (p, rs)) → t.items j k s its [] = .ok (.wait rs)) ∧
      ∀ s', (stopItems t j texts k s its read).1 = .inr s' → ∃ cs ex, t.items j k s its [] = .ok (.read cs s' ex)
  | [], k, s, read => ⟨fun p rs h => by simp [stopItems] at h, fun s' h => by
      simp only [stopItems, Sum.inr.injEq] at h; subst h; exact ⟨[], [], by simp [Desk.items]⟩⟩
  | it :: its, k, s, read => by
    unfold stopItems
    split
    · rename_i m payload ha
      obtain ⟨r, h1, h2⟩ := bind_ok ha
      split
      · rename_i cs s' hr
        obtain ⟨hw, hd⟩ := stopItems_waits (t := t) (j := j) (texts := texts) (its := its) (k := k + 1) (s := s') (read := (statementId t.node t.path j k, payload) :: read)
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
* `read` — それまでに読んだ答え
* `p` — 止まった場所
* `rs` — そこで要る要求 -/
theorem stopJobs_waits {t : Desk} : ∀ {texts : List String} {j : Nat} {s : Scope} {read : List ReadAnswer} {p : Place} {rs : List Translate.Request},
    (stopJobs t j s texts read).1 = some (p, rs) → t.jobs j s texts = .ok (.wait rs)
  | [], j, s, read, p, rs, h => by simp [stopJobs] at h
  | text :: texts, j, s, read, p, rs, h => by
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
            dsimp only at h
            subst h
            exact bind_ok_iff.2 ⟨_, stopItems_waits.1 _ _ (congrArg Prod.fst h4), rfl⟩
          · rename_i s' h4
            obtain ⟨cs, ex, h5⟩ := stopItems_waits.2 _ (congrArg Prod.fst h4)
            exact bind_ok_iff.2 ⟨_, h5, bind_ok_iff.2 ⟨_, stopJobs_waits h, rfl⟩⟩
      · rename_i h2
        cases h
        exact bind_ok_iff.2 ⟨_, h2, rfl⟩
      · cases h

theorem stopItems_resume {t : Desk} {rs' : List Response} (h : More t.responses rs') {j : Nat} {texts : List String} :
    ∀ {its : List GoogleSql.Tree.Script.Item} {k : Nat} {s : Scope} {read : List ReadAnswer},
    (∀ p rs read', stopItems t j texts k s its read = (.inl (some (p, rs)), read') → ∃ k' s' its', p = .item j k' s' its' texts ∧
      stopItems { t with responses := rs' } j texts k s its read = stopItems { t with responses := rs' } j texts k' s' its' read') ∧
      ∀ s' read', stopItems t j texts k s its read = (.inr s', read') → stopItems { t with responses := rs' } j texts k s its read = (.inr s', read')
  | [], k, s, read => ⟨fun p rs _ h => by simp [stopItems] at h, fun s' _ h => by simpa only [stopItems] using h⟩
  | it :: its, k, s, read => by
    rw [stopItems]
    split
    · rename_i m payload ha
      obtain ⟨r, h1, h2⟩ := bind_ok ha
      have ha' : (Desk.statement { t with responses := rs' } j k s it).bind (answerOf t.ds rs' t.node ·) = .ok (some (m, payload)) :=
        bind_ok_iff.2 ⟨r, h1, answerOf_more h h2⟩
      split
      · rename_i cs s' hr
        have e : stopItems { t with responses := rs' } j texts k s (it :: its) read =
            stopItems { t with responses := rs' } j texts (k + 1) s' its ((statementId t.node t.path j k, payload) :: read) := by
          have hr : Desk.reads { t with responses := rs' } s it m = _ := hr
          rw [stopItems]; simp only [ha', hr]
        rw [e]
        exact stopItems_resume h
      · exact ⟨nofun, nofun⟩
    · split
      · refine ⟨fun p rs _ h' => ?_, nofun⟩
        cases h'
        exact ⟨_, _, _, rfl, rfl⟩
      · exact ⟨nofun, nofun⟩
    · exact ⟨nofun, nofun⟩

/-- 題名: 答えが増えた後に、止まった場所から読み進めた結果は、最初の文から読み直した結果と同じで、読んだ答えも、合わせれば、1 回だけ通して読んだときと同じである

**Going on is reading again from the first statement**, with the answers of before and more. So are the answers read: those of before with those of now are what
one reading from the first statement reads.

変数:
* `t` — スクリプトの読み取りに渡すもの
* `rs'` — 増えた後の答え
* `texts` — ジョブの文字列
* `j` — 最初のジョブの番号
* `s` — 最初の文の前に見えるもの
* `read`、`read'` — それより前に読んだ答えと、止まるまでに読んだものを加えたもの
* `p` — 前に止まった場所
* `rs` — そこで要った要求 -/
theorem stopJobs_resume {t : Desk} {rs' : List Response} (h : More t.responses rs') :
    ∀ {texts : List String} {j : Nat} {s : Scope} {read read' : List ReadAnswer} {p : Place} {rs : List Translate.Request},
    stopJobs t j s texts read = (some (p, rs), read') → stopJobs { t with responses := rs' } j s texts read = p.stop { t with responses := rs' } read'
  | [], j, s, read, read', p, rs, he => by simp [stopJobs] at he
  | text :: texts, j, s, read, read', p, rs, he => by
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
            cases he
            obtain ⟨k', s', its', rfl, e⟩ := (stopItems_resume h).1 _ _ _ h4
            rw [e]
            rfl
          · rename_i s' _ h4
            rw [(stopItems_resume h).2 _ _ h4]
            exact stopJobs_resume h he
      · cases he
        rfl
      · cases he

/-- 意味: 止まっているスクリプト 1 つ。実行の種類、止まった場所、初めからこれまでのすべての段で読んだ答え。 -/
structure Stopped where
  path : String
  place : Place
  read : List ReadAnswer

/-- 意味: スクリプトを最初の文から読んで、止まれば、止まったものと、そこで要る要求。止まらなければ空。 -/
def stopped (t : Desk) (s : Scope) (texts : List String) : List (Stopped × List Translate.Request) :=
  match stopJobs t 0 s texts [] with
  | (some (p, rs), read) => [(⟨t.path, p, read⟩, rs)]
  | (none, _) => []

/-- 意味: ノードの、止まっているスクリプト。`desk` は、答えと実行の種類から、読み取りに渡すものを作る。`places` は、実行の種類ごとの、止まった場所。 -/
structure Paused where
  desk : List Response → String → Desk
  places : List Stopped

/-- 意味: 止まっているスクリプト `x` を、`t` の答えで読み進める。また止まれば、その場所と要求。終わるか断られれば「なし」。 -/
def Stopped.next (t : Desk) (x : Stopped) : Option (Stopped × List Translate.Request) :=
  match x.place.stop t x.read with
  | (some (p, rs), read) => some (⟨x.path, p, read⟩, rs)
  | (none, _) => none

/-- 意味: 増えた答えで、止まっているスクリプトのどれをも読み進める。どれもまた止まれば、その場所と要求。1 つでも終わるか断られれば「なし」で、ノードは
最初から読み直す。 -/
def Paused.next (w : Paused) (responses : List Response) : Option (Paused × List Translate.Request) :=
  if w.places.isEmpty then none else
  (w.places.mapM fun (x : Stopped) => x.next (w.desk responses x.path)).map fun l => ({ w with places := l.map (·.1) }, l.flatMap (·.2))

end Flowtract.Assess

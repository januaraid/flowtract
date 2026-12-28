import Flowtract.GoogleSql.Tree.Rule

/-!
# Flowtract.GoogleSql.Tree.Script.Control — a script with IF and handlers as a list of statements

`Flow` is a script with branches and handlers, `Flow.Ends` its meaning. `Op` is a statement of a list without branches: each one may have a flag that says whether it is
run. `Flow.flat` turns the first into the second. `flat_permits` says that the list can do whatever the script can do, whether or not every statement has a result in every
state; `flat_ok` says that it does nothing else, where every statement and condition has a result in every state (`World.Total`).

The statements themselves are abstract (`α`), and so is what they do (`World`): `Script.Items` puts the pieces of the text there. Three rules:

* A branch that never ends successfully (`Flow.fails`: it ends with RAISE) needs no flag: the script goes on only if the condition is not met. The branch is
  passed over (`Op.skip`).
* A handler that never ends successfully changes nothing for the runs that succeed: the block is its body. A handler that can end successfully is refused. It would
  turn failures the model does not know (quota, access rights, a conflict) into successful runs.
* Otherwise the condition is evaluated once and written to two flags, one per branch. A flag contains the flag around it, so that one flag per statement is enough.

RETURN is not here: `Script.Items` accepts it where nothing follows, and where it ends the THEN part of an IF, whose ELSE part then takes what follows (`onward`). In both cases nothing is left to skip in the script that is read.
-/

namespace Flowtract.GoogleSql.Tree.Control

variable {α σ β : Type}

/-! ## Scripts and their meaning -/

/-- 意味: 分岐とハンドラーのあるスクリプト。`rest` は、その後に続く部分。

* `stmt` — 文
* `raise` — RAISE。いつも失敗する
* `ifs` — 条件 `c` が TRUE なら `yes`、FALSE か NULL なら `no`。`y` と `n` は、2 つの部分の、文字列の中での場所
* `guarded` — `EXCEPTION WHEN ERROR` のあるブロック。`body` が失敗すると、失敗したときの状態から `handler` を実行する。`h` は、`handler` の場所 -/
inductive Flow (α : Type) where
  | done
  | stmt (a : α) (rest : Flow α)
  | raise (a : α) (rest : Flow α)
  | ifs (c y n : α) (yes no rest : Flow α)
  | guarded (body : Flow α) (h : α) (handler rest : Flow α)

/-- 意味: スクリプト `p` の後に `q` を続けたもの。 -/
def Flow.append : Flow α → Flow α → Flow α
  | .done, q => q
  | .stmt a r, q => .stmt a (r.append q)
  | .raise a r, q => .raise a (r.append q)
  | .ifs c y n yes no r, q => .ifs c y n yes no (r.append q)
  | .guarded b h hd r, q => .guarded b h hd (r.append q)

/-- 意味: 実行の終わり方。続けられる状態 `s` で終わるか、状態 `s` で失敗する。 -/
inductive Out (σ : Type) where
  | on (s : σ)
  | fail (s : σ)

/-- 意味: 文と条件がすること。`step` は文の結果、`test` は条件の値（TRUE なら `some true`、FALSE か NULL なら `some false`、エラーなら `none`）と、値を求めた後の状態。
条件は何も書かないが、その前に、行が期限で消えることがある。
結果の無い状態があってもよい。例えば、変数にまだ値の無い状態で、変数を読む条件。 -/
structure World (α σ : Type) where
  step : α → σ → Out σ → Prop
  test : α → σ → Option Bool → σ → Prop

/-- 意味: `W` で、どの文と条件にも、どの状態でも何かの結果があること。 -/
structure World.Total {α σ : Type} (W : World α σ) : Prop where
  step : ∀ a s, ∃ o, W.step a s o
  test : ∀ c s, ∃ b t, W.test c s b t

/-- 意味: `W` で結果の無い状態を、失敗とみなしたもの。結果のある状態では、`W` と同じ。 -/
def World.filled {α σ : Type} (W : World α σ) : World α σ where
  step a s o := W.step a s o ∨ ((¬ ∃ o, W.step a s o) ∧ o = .fail s)
  test c s b t := W.test c s b t ∨ ((¬ ∃ b t, W.test c s b t) ∧ b = none ∧ t = s)

theorem World.filled_total {α σ : Type} (W : World α σ) : W.filled.Total where
  step a s := (Classical.em (∃ o, W.step a s o)).elim (fun ⟨o, h⟩ => ⟨o, .inl h⟩) fun h => ⟨_, .inr ⟨h, rfl⟩⟩
  test c s := (Classical.em (∃ b t, W.test c s b t)).elim (fun ⟨b, t, h⟩ => ⟨b, t, .inl h⟩) fun h => ⟨_, _, .inr ⟨h, rfl, rfl⟩⟩

/-- 題名: どの文と条件にもどの状態でも結果があるなら、結果の無い状態を失敗とみなしても、何も変わらない

変数:
* `W` — 文と条件がすること -/
theorem World.Total.filled {α σ : Type} {W : World α σ} (h : W.Total) : W.filled = W := by
  obtain ⟨step, test⟩ := W
  simp only [World.filled, World.mk.injEq]
  refine ⟨funext fun a => funext fun s => funext fun o => propext ⟨fun h1 => h1.resolve_right fun h2 => h2.1 (h.step a s), .inl⟩,
    funext fun c => funext fun s => funext fun b => funext fun t => propext ⟨fun h1 => h1.resolve_right fun h2 => h2.1 (h.test c s), .inl⟩⟩

/-- 意味: `R` の結果が成功なら、その状態から `Q` を続ける。失敗なら、そこで終わる。 -/
def andThen (R : Out σ → Prop) (Q : σ → Out σ → Prop) (o : Out σ) : Prop :=
  (∃ t, o = .fail t ∧ R (.fail t)) ∨ ∃ t, R (.on t) ∧ Q t o

/-- 意味: 条件 `c` が TRUE なら `Y` の結果、FALSE か NULL なら `N` の結果、エラーなら失敗。どちらも、条件の値を求めた後の状態から始める。 -/
def choice (W : World α σ) (c : α) (Y N : σ → Out σ → Prop) (s : σ) (o : Out σ) : Prop :=
  (∃ t, W.test c s none t ∧ o = .fail t) ∨ (∃ t, W.test c s (some true) t ∧ Y t o) ∨ (∃ t, W.test c s (some false) t ∧ N t o)

/-- 意味: `B` の結果が成功ならそのまま。失敗なら、失敗したときの状態からの `H` の結果。 -/
def caught (B : Out σ → Prop) (H : σ → Out σ → Prop) (o : Out σ) : Prop :=
  (∃ t, B (.on t) ∧ o = .on t) ∨ ∃ t, B (.fail t) ∧ H t o

/-- **The meaning of a script with branches and handlers.**

意味: スクリプトを状態 `s` から実行した結果が、`o` でありうること。 -/
def Flow.Ends (W : World α σ) : Flow α → σ → Out σ → Prop
  | .done, s => fun o => o = .on s
  | .stmt a r, s => andThen (W.step a s) fun t => Flow.Ends W r t
  | .raise _ _, s => fun o => o = .fail s
  | .ifs c _ _ yes no r, s => andThen (choice W c (Flow.Ends W yes) (Flow.Ends W no) s) fun t => Flow.Ends W r t
  | .guarded b _ h r, s => andThen (caught (Flow.Ends W b s) fun t => Flow.Ends W h t) fun t => Flow.Ends W r t

/-- 意味: スクリプトの形から、決して成功して終わらないと分かること。どの道も RAISE に行き着く。 -/
def Flow.fails : Flow α → Bool
  | .done => false
  | .stmt _ r => r.fails
  | .raise _ _ => true
  | .ifs _ _ _ yes no r => (yes.fails && no.fails) || r.fails
  | .guarded b _ h r => (b.fails && h.fails) || r.fails

/-! ## Lists with flags -/

/-- 意味: 分岐の無い並びの文 1 つ。`gate` は、文を実行するかどうかを決めるフラグの番号。「なし」なら、いつも実行する。

* `run` — 文
* `ask` — 条件 `c` が TRUE かどうかが `want` と違えば、失敗する
* `raise` — 失敗する
* `flag` — 条件 `c` が TRUE かどうかを、フラグ `k` に、その否定をフラグ `k + 1` に書く。`gate` が閉じていれば、どちらも偽にする
* `skip` — 実行しない部分 -/
inductive Op (α : Type) where
  | run (gate : Option Nat) (a : α)
  | ask (gate : Option Nat) (c : α) (want : Bool)
  | raise (gate : Option Nat) (a : α)
  | flag (gate : Option Nat) (k : Nat) (c : α)
  | skip (a : α)

/-- 意味: 番号ごとのフラグの値。 -/
abbrev Flags := Nat → Bool

/-- 意味: フラグの値 `f` の下で、`gate` の付いた文を実行すること。 -/
def opened (f : Flags) : Option Nat → Bool
  | none => true
  | some k => f k

/-- 意味: フラグ `k` を `yes` に、`k + 1` を `no` にしたもの。 -/
def marked (f : Flags) (k : Nat) (yes no : Bool) : Flags := fun i => if i = k then yes else if i = k + 1 then no else f i

def Out.kept : Out σ → Option σ
  | .on s => some s
  | .fail _ => none

/-- 意味: 失敗したときの状態を忘れた、`R` の結果。「なし」は失敗。 -/
def Reach (R : Out σ → Prop) (o : Option σ) : Prop := ∃ x, R x ∧ x.kept = o

/-- 意味: `R` の結果が成功なら、`Q` を続ける。「なし」は失敗。 -/
def follow (R : Option β → Prop) (Q : β → Option β → Prop) (o : Option β) : Prop := (o = none ∧ R none) ∨ ∃ t, R (some t) ∧ Q t o

/-- 意味: 並びの文 1 つを、状態とフラグ `x` から実行した結果が、`o` でありうること。 -/
def Op.Ends (W : World α σ) : Op α → σ × Flags → Option (σ × Flags) → Prop
  | .run g a, x, o => match opened x.2 g with
    | true => ∃ t, Reach (W.step a x.1) t ∧ o = t.map fun s => (s, x.2)
    | false => o = some x
  | .ask g c want, x, o => match opened x.2 g with
    | true => (∃ t, W.test c x.1 (some want) t ∧ o = some (t, x.2)) ∨ ((∃ b t, b ≠ some want ∧ W.test c x.1 b t) ∧ o = none)
    | false => o = some x
  | .raise g _, x, o => match opened x.2 g with
    | true => o = none
    | false => o = some x
  | .flag g k c, x, o => match opened x.2 g with
    | true => ((∃ t, W.test c x.1 none t) ∧ o = none) ∨ ∃ b t, W.test c x.1 (some b) t ∧ o = some (t, marked x.2 k b !b)
    | false => o = some (x.1, marked x.2 k false false)
  | .skip _, x, o => o = some x

/-- 意味: 文の並びを、状態とフラグ `x` から順に実行した結果が、`o` でありうること。「なし」は失敗。 -/
def Op.Run (W : World α σ) : List (Op α) → σ × Flags → Option (σ × Flags) → Prop
  | [], x, o => o = some x
  | p :: ps, x, o => follow (p.Ends W x) (fun y => Op.Run W ps y) o

/-! ## From one to the other -/

/-- **The list of a script.** `g` is the flag around the part, `k` the next free number of a flag; the second result is the next free number behind it.

意味: スクリプトを、分岐の無い文の並びにする。成功して終わりうるハンドラーは断る。 -/
def Flow.flat : Flow α → (g : Option Nat) → (k : Nat) → V (List (Op α) × Nat)
  | .done, _, k => .ok ([], k)
  | .stmt a r, g, k => do
    let x ← r.flat g k
    .ok ([Op.run g a] ++ x.1, x.2)
  | .raise a r, g, k => do
    let x ← r.flat g k
    .ok ([Op.raise g a] ++ x.1, x.2)
  | .ifs c y n yes no r, g, k =>
    if yes.fails then do
      let b ← no.flat g k
      let x ← r.flat g b.2
      .ok (([Op.ask g c false] ++ (Op.skip y :: b.1)) ++ x.1, x.2)
    else if no.fails then do
      let a ← yes.flat g k
      let x ← r.flat g a.2
      .ok (([Op.ask g c true] ++ (a.1 ++ [Op.skip n])) ++ x.1, x.2)
    else do
      let a ← yes.flat (some k) (k + 2)
      let b ← no.flat (some (k + 1)) a.2
      let x ← r.flat g b.2
      .ok ((Op.flag g k c :: (a.1 ++ b.1)) ++ x.1, x.2)
  | .guarded b h hd r, g, k =>
    if hd.fails then do
      let a ← b.flat g k
      let x ← r.flat g a.2
      .ok ((a.1 ++ [Op.skip h]) ++ x.1, x.2)
    else refuse (.value "script" "EXCEPTION WHEN ERROR" "a handler that can end without an error" "a handler that ends with RAISE")

/-! ## Results in a row -/

theorem follow_pure {R : Option β → Prop} {o : Option β} : follow R (fun t o => o = some t) o ↔ R o := by
  constructor
  · rintro (⟨rfl, h⟩ | ⟨t, h, rfl⟩) <;> exact h
  · intro h
    cases o with
    | none => exact .inl ⟨rfl, h⟩
    | some t => exact .inr ⟨t, h, rfl⟩

theorem pure_follow {s : β} {Q : β → Option β → Prop} {o : Option β} : follow (fun o => o = some s) Q o ↔ Q s o := by
  constructor
  · rintro (⟨_, h⟩ | ⟨t, h, h2⟩)
    · cases h
    · cases h; exact h2
  · intro h; exact .inr ⟨s, rfl, h⟩

theorem follow_assoc {R : Option β → Prop} {Q P : β → Option β → Prop} {o : Option β} :
    follow (follow R Q) P o ↔ follow R (fun t => follow (Q t) P) o := by
  constructor
  · rintro (⟨rfl, ⟨_, h⟩ | ⟨t, h1, h2⟩⟩ | ⟨y, ⟨e, _⟩ | ⟨t, h1, h2⟩, h3⟩)
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨t, h1, .inl ⟨rfl, h2⟩⟩
    · cases e
    · exact .inr ⟨t, h1, .inr ⟨y, h2, h3⟩⟩
  · rintro (⟨rfl, h⟩ | ⟨t, h1, ⟨rfl, h2⟩ | ⟨y, h2, h3⟩⟩)
    · exact .inl ⟨rfl, .inl ⟨rfl, h⟩⟩
    · exact .inl ⟨rfl, .inr ⟨t, h1, h2⟩⟩
    · exact .inr ⟨y, .inr ⟨t, h1, h2⟩, h3⟩

theorem follow_congr {R R' : Option β → Prop} {Q Q' : β → Option β → Prop} {o : Option β}
    (h1 : ∀ o, R o ↔ R' o) (h2 : ∀ t o, Q t o ↔ Q' t o) : follow R Q o ↔ follow R' Q' o := by
  simp only [follow, h1, h2]

theorem reach_congr {R R' : Out σ → Prop} {o : Option σ} (h : ∀ o, R o ↔ R' o) : Reach R o ↔ Reach R' o := by simp only [Reach, h]

theorem reach_andThen {R : Out σ → Prop} {Q : σ → Out σ → Prop} {o : Option σ} :
    Reach (andThen R Q) o ↔ follow (Reach R) (fun t => Reach (Q t)) o := by
  constructor
  · rintro ⟨x, ⟨t, rfl, h⟩ | ⟨t, h1, h2⟩, rfl⟩
    · exact .inl ⟨rfl, _, h, rfl⟩
    · exact .inr ⟨t, ⟨_, h1, rfl⟩, _, h2, rfl⟩
  · rintro (⟨rfl, x, h, e⟩ | ⟨t, ⟨x, h1, e⟩, y, h2, rfl⟩)
    · cases x with
      | on t => cases e
      | fail t => exact ⟨_, .inl ⟨t, rfl, h⟩, rfl⟩
    · cases x with
      | on u => cases e; exact ⟨y, .inr ⟨_, h1, h2⟩, rfl⟩
      | fail u => cases e

theorem reach_choice {W : World α σ} {c : α} {Y N : σ → Out σ → Prop} {s : σ} {o : Option σ} : Reach (choice W c Y N s) o ↔
    ((∃ t, W.test c s none t) ∧ o = none) ∨ (∃ t, W.test c s (some true) t ∧ Reach (Y t) o) ∨ (∃ t, W.test c s (some false) t ∧ Reach (N t) o) := by
  constructor
  · rintro ⟨x, ⟨t, h, rfl⟩ | ⟨t, h, h2⟩ | ⟨t, h, h2⟩, rfl⟩
    · exact .inl ⟨⟨t, h⟩, rfl⟩
    · exact .inr (.inl ⟨t, h, _, h2, rfl⟩)
    · exact .inr (.inr ⟨t, h, _, h2, rfl⟩)
  · rintro (⟨⟨t, h⟩, rfl⟩ | ⟨t, h, x, h2, rfl⟩ | ⟨t, h, x, h2, rfl⟩)
    · exact ⟨.fail t, .inl ⟨t, h, rfl⟩, rfl⟩
    · exact ⟨x, .inr (.inl ⟨t, h, h2⟩), rfl⟩
    · exact ⟨x, .inr (.inr ⟨t, h, h2⟩), rfl⟩

/-! ## A part that always fails -/

theorem andThen_some {R : Out σ → Prop} {Q : σ → Out σ → Prop} (h1 : ∃ o, R o) (h2 : ∀ t, ∃ o, Q t o) : ∃ o, andThen R Q o := by
  obtain ⟨o, h⟩ := h1
  cases o with
  | on t => obtain ⟨o, h3⟩ := h2 t; exact ⟨o, .inr ⟨t, h, h3⟩⟩
  | fail t => exact ⟨.fail t, .inl ⟨t, rfl, h⟩⟩

/-- 題名: どの文と条件にも、どの状態でも結果があるなら、どのスクリプトの実行にも、成功か失敗の結果がある

変数:
* `W` — 文と条件がすること
* `hW` — どの文と条件にも、どの状態でも結果があること
* `p` — スクリプト
* `s` — 始まりの状態 -/
theorem ends_some {W : World α σ} (hW : W.Total) : ∀ (p : Flow α) (s : σ), ∃ o, p.Ends W s o
  | .done, s => ⟨_, rfl⟩
  | .stmt a r, s => by
    simp only [Flow.Ends]
    exact andThen_some (hW.step a s) (ends_some hW r)
  | .raise a r, s => ⟨_, rfl⟩
  | .ifs c y n yes no r, s => by
    simp only [Flow.Ends]
    refine andThen_some ?_ (ends_some hW r)
    obtain ⟨b, t, h⟩ := hW.test c s
    match b, h with
    | none, h => exact ⟨.fail t, .inl ⟨t, h, rfl⟩⟩
    | some true, h => obtain ⟨o, h2⟩ := ends_some hW yes t; exact ⟨o, .inr (.inl ⟨t, h, h2⟩)⟩
    | some false, h => obtain ⟨o, h2⟩ := ends_some hW no t; exact ⟨o, .inr (.inr ⟨t, h, h2⟩)⟩
  | .guarded b _ hd r, s => by
    simp only [Flow.Ends]
    refine andThen_some ?_ (ends_some hW r)
    obtain ⟨o, h⟩ := ends_some hW b s
    match o, h with
    | .on t, h => exact ⟨.on t, .inl ⟨t, h, rfl⟩⟩
    | .fail t, h => obtain ⟨o, h2⟩ := ends_some hW hd t; exact ⟨o, .inr ⟨t, h, h2⟩⟩

theorem andThen_on {R : Out σ → Prop} {Q : σ → Out σ → Prop} {t : σ} (h : andThen R Q (.on t)) : ∃ u, R (.on u) ∧ Q u (.on t) := by
  rcases h with ⟨u, e, _⟩ | h
  · cases e
  · exact h

/-- 題名: 形から失敗すると分かるスクリプトは、決して成功して終わらない

変数:
* `W` — 文と条件がすること
* `p` — スクリプト
* `s` — 始まりの状態
* `t` — 終わりの状態 -/
theorem fails_never_on (W : World α σ) : ∀ (p : Flow α), p.fails = true → ∀ s t, ¬ p.Ends W s (.on t)
  | .done, h, _, _ => by simp [Flow.fails] at h
  | .stmt a r, h, s, t => fun h' => by
    simp only [Flow.Ends] at h'
    obtain ⟨u, _, h2⟩ := andThen_on h'
    exact fails_never_on W r (by simpa only [Flow.fails] using h) _ _ h2
  | .raise a r, _, s, t => fun h' => by
    simp only [Flow.Ends] at h'
    cases h'
  | .ifs c y n yes no r, h, s, t => fun h' => by
    simp only [Flow.Ends] at h'
    simp only [Flow.fails, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨u, h1, h2⟩ := andThen_on h'
    rcases h with ⟨hy, hn⟩ | hr
    · rcases h1 with ⟨_, _, e⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩
      · cases e
      · exact fails_never_on W yes hy _ _ h1
      · exact fails_never_on W no hn _ _ h1
    · exact fails_never_on W r hr _ _ h2
  | .guarded b _ hd r, h, s, t => fun h' => by
    simp only [Flow.Ends] at h'
    simp only [Flow.fails, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨u, h1, h2⟩ := andThen_on h'
    rcases h with ⟨hb, hh⟩ | hr
    · rcases h1 with ⟨v, h1, _⟩ | ⟨v, _, h1⟩
      · exact fails_never_on W b hb _ _ h1
      · exact fails_never_on W hd hh _ _ h1
    · exact fails_never_on W r hr _ _ h2

theorem reach_fails {W : World α σ} {p : Flow α} (h : p.fails = true) {s : σ} {o : Option σ} : Reach (p.Ends W s) o → o = none := by
  rintro ⟨x, hx, rfl⟩
  cases x with
  | on t => exact absurd hx (fails_never_on W p h s t)
  | fail t => rfl

theorem reach_of_fails {W : World α σ} (hW : W.Total) {p : Flow α} (h : p.fails = true) {s : σ} {o : Option σ} : Reach (p.Ends W s) o ↔ o = none := by
  refine ⟨reach_fails h, ?_⟩
  rintro rfl
  obtain ⟨x, hx⟩ := ends_some hW p s
  cases x with
  | on t => exact absurd hx (fails_never_on W p h s t)
  | fail t => exact ⟨_, hx, rfl⟩

theorem reach_caught {W : World α σ} {b hd : Flow α} (hf : hd.fails = true) {s : σ} {o : Option σ} :
    Reach (caught (b.Ends W s) (fun t => hd.Ends W t)) o → Reach (b.Ends W s) o := by
  rintro ⟨x, ⟨t, h, rfl⟩ | ⟨t, h, h2⟩, rfl⟩
  · exact ⟨_, h, rfl⟩
  · have e : x.kept = none := reach_fails hf ⟨x, h2, rfl⟩
    exact ⟨.fail t, h, e.symm⟩

theorem reach_of_caught {W : World α σ} (hW : W.Total) {b hd : Flow α} (hf : hd.fails = true) {s : σ} {o : Option σ} :
    Reach (b.Ends W s) o → Reach (caught (b.Ends W s) (fun t => hd.Ends W t)) o := by
  rintro ⟨x, h, rfl⟩
  cases x with
  | on t => exact ⟨.on t, .inl ⟨t, h, rfl⟩, rfl⟩
  | fail t =>
    obtain ⟨y, hy, e⟩ := (reach_of_fails hW hf (s := t)).2 rfl
    exact ⟨y, .inr ⟨t, h, hy⟩, e⟩

/-! ## Lists -/

theorem run_append {W : World α σ} : ∀ {a b : List (Op α)} {x : σ × Flags} {o : Option (σ × Flags)},
    Op.Run W (a ++ b) x o ↔ follow (Op.Run W a x) (fun y => Op.Run W b y) o
  | [], b, x, o => (pure_follow (s := x) (Q := fun y => Op.Run W b y)).symm
  | p :: a, b, x, o => by
    show follow (p.Ends W x) (fun y => Op.Run W (a ++ b) y) o ↔ follow (follow (p.Ends W x) (fun y => Op.Run W a y)) (fun y => Op.Run W b y) o
    rw [follow_assoc]
    exact follow_congr (fun _ => Iff.rfl) fun _ _ => run_append

/-- The flags below `k` are the same. -/
def Agree (k : Nat) (f f' : Flags) : Prop := ∀ i, i < k → f' i = f i

theorem Agree.trans {k : Nat} {f f' f'' : Flags} (h : Agree k f f') (h' : Agree k f' f'') : Agree k f f'' := fun i hi => (h' i hi).trans (h i hi)

theorem marked_agree {k : Nat} {f : Flags} {y n : Bool} : Agree k f (marked f k y n) := fun i hi => by
  have h1 : i ≠ k := by omega
  have h2 : i ≠ k + 1 := by omega
  simp [marked, h1, h2]

theorem opened_agree {k : Nat} {f f' : Flags} {g : Option Nat} (h : Agree k f f') (hg : ∀ i, g = some i → i < k) : opened f' g = opened f g := by
  cases g with
  | none => rfl
  | some i => exact h i (hg i rfl)

/-- The list `ops`, started in `s` with the flags `f`, has the results `R` and changes no flag below `k`. That it has no other results is said only where every
statement and condition has a result: a part that always fails is left out of the list, and without a result in it the script ends nowhere. -/
structure Means (W : World α σ) (k : Nat) (f : Flags) (ops : List (Op α)) (R : Option σ → Prop) (s : σ) : Prop where
  sound : W.Total → ∀ o, Op.Run W ops (s, f) o → R (o.map Prod.fst)
  agree : ∀ y, Op.Run W ops (s, f) (some y) → Agree k f y.2
  complete : ∀ o, R o → ∃ x, Op.Run W ops (s, f) x ∧ x.map Prod.fst = o

theorem Means.change {W : World α σ} {k f ops s} {R R' : Option σ → Prop} (h : Means W k f ops R s) (e1 : W.Total → ∀ o, R o → R' o) (e2 : ∀ o, R' o → R o) :
    Means W k f ops R' s :=
  ⟨fun hW o ho => e1 hW _ (h.sound hW o ho), h.agree, fun o ho => h.complete o (e2 o ho)⟩

theorem Means.congr {W : World α σ} {k f ops s} {R R' : Option σ → Prop} (h : Means W k f ops R s) (e : ∀ o, R o ↔ R' o) : Means W k f ops R' s :=
  h.change (fun _ o => (e o).1) fun o => (e o).2

theorem Means.mono {W : World α σ} {k k' f ops s} {R : Option σ → Prop} (h : Means W k' f ops R s) (hk : k ≤ k') : Means W k f ops R s :=
  ⟨h.sound, fun y ho i hi => h.agree y ho i (Nat.lt_of_lt_of_le hi hk), h.complete⟩

theorem Means.nil {W : World α σ} {k f} {s : σ} : Means W k f ([] : List (Op α)) (fun o => o = some s) s where
  sound _ o h := by
    have h : o = some (s, f) := h
    subst h
    rfl
  agree y h := by
    have h : some y = some (s, f) := h
    cases h; exact fun _ _ => rfl
  complete o h := ⟨some (s, f), rfl, h.symm⟩

theorem Means.append {W : World α σ} {k f a b s} {R : Option σ → Prop} {Q : σ → Option σ → Prop} (ha : Means W k f a R s)
    (hb : ∀ t f', Agree k f f' → Means W k f' b (Q t) t) : Means W k f (a ++ b) (follow R Q) s where
  sound hW o h := by
    rcases run_append.1 h with ⟨rfl, h1⟩ | ⟨⟨t, f'⟩, h1, h2⟩
    · exact .inl ⟨rfl, ha.sound hW _ h1⟩
    · exact .inr ⟨t, ha.sound hW _ h1, (hb t f' (ha.agree _ h1)).sound hW _ h2⟩
  agree y h := by
    rcases run_append.1 h with ⟨e, _⟩ | ⟨⟨t, f'⟩, h1, h2⟩
    · cases e
    · have a1 : Agree k f f' := ha.agree _ h1
      exact a1.trans ((hb t f' a1).agree y h2)
  complete o h := by
    rcases h with ⟨rfl, h⟩ | ⟨t, h1, h2⟩
    · obtain ⟨x, h3, e⟩ := ha.complete _ h
      cases x with
      | none => exact ⟨none, run_append.2 (.inl ⟨rfl, h3⟩), rfl⟩
      | some y => cases e
    · obtain ⟨x, h3, e⟩ := ha.complete _ h1
      cases x with
      | none => cases e
      | some y =>
        obtain ⟨u, f'⟩ := y
        cases e
        obtain ⟨z, h4, e2⟩ := (hb _ f' (ha.agree _ h3)).complete _ h2
        exact ⟨z, run_append.2 (.inr ⟨_, h3, h4⟩), e2⟩

/-- One operation from what it does. -/
theorem Means.one {W : World α σ} {k f s} {p : Op α} {R : Option σ → Prop}
    (h1 : ∀ o, p.Ends W (s, f) o → R (o.map Prod.fst) ∧ ∀ y, o = some y → Agree k f y.2)
    (h2 : ∀ o, R o → ∃ x, p.Ends W (s, f) x ∧ x.map Prod.fst = o) : Means W k f [p] R s where
  sound _ o h := (h1 o (follow_pure.1 h)).1
  agree y h := (h1 _ (follow_pure.1 h)).2 y rfl
  complete o h := let ⟨x, h3, e⟩ := h2 o h; ⟨x, follow_pure.2 h3, e⟩

theorem Means.skip_left {W : World α σ} {k f ops s} {a : α} {R : Option σ → Prop} (h : Means W k f ops R s) : Means W k f (.skip a :: ops) R s where
  sound hW o ho := h.sound hW o (pure_follow.1 ho)
  agree y ho := h.agree y (pure_follow.1 ho)
  complete o ho := let ⟨x, h1, e⟩ := h.complete o ho; ⟨x, pure_follow.2 h1, e⟩

theorem run_skip_right {W : World α σ} {ops : List (Op α)} {a : α} {x o} : Op.Run W (ops ++ [Op.skip a]) x o ↔ Op.Run W ops x o := by
  rw [run_append]
  exact (follow_congr (fun _ => Iff.rfl) fun y _ => pure_follow (s := y) (Q := fun z => Op.Run W ([] : List (Op α)) z)).trans follow_pure

theorem Means.skip_right {W : World α σ} {k f ops s} {a : α} {R : Option σ → Prop} (h : Means W k f ops R s) : Means W k f (ops ++ [Op.skip a]) R s where
  sound hW o ho := h.sound hW o (run_skip_right.1 ho)
  agree y ho := h.agree y (run_skip_right.1 ho)
  complete o ho := let ⟨x, h1, e⟩ := h.complete o ho; ⟨x, run_skip_right.2 h1, e⟩

/-! ## A part under a flag -/

/-- The results `R` if the flag is set, nothing otherwise. -/
def Under : Bool → (Option σ → Prop) → σ → Option σ → Prop
  | true, R, _, o => R o
  | false, _, s, o => o = some s

theorem under_congr {b : Bool} {R R' : Option σ → Prop} {s : σ} (h : ∀ o, R o ↔ R' o) (o : Option σ) : Under b R s o ↔ Under b R' s o := by
  cases b with
  | true => exact h o
  | false => exact Iff.rfl

theorem under_mono {b : Bool} {R R' : Option σ → Prop} {s : σ} (h : ∀ o, R o → R' o) (o : Option σ) : Under b R s o → Under b R' s o := by
  cases b with
  | true => exact h o
  | false => exact id

theorem under_follow {b : Bool} {R : Option σ → Prop} {Q : σ → Option σ → Prop} {s : σ} {o : Option σ} :
    follow (Under b R s) (fun t => Under b (Q t) t) o ↔ Under b (follow R Q) s o := by
  cases b with
  | true => exact Iff.rfl
  | false => exact pure_follow

/-- Two parts, the second under the opposite flag. -/
theorem under_either {b : Bool} {Y : Option σ → Prop} {N : σ → Option σ → Prop} {s : σ} {o : Option σ} :
    follow (Under b Y s) (fun t => Under (!b) (N t) t) o ↔ (cond b Y (N s)) o := by
  cases b with
  | true => exact follow_pure
  | false => exact pure_follow

theorem Means.andThen {W : World α σ} {k f a b s} {g : Option Nat} {R : Out σ → Prop} {Q : σ → Out σ → Prop}
    (ha : Means W k f a (Under (opened f g) (Reach R) s) s) (hg : ∀ i, g = some i → i < k)
    (hb : ∀ t f', Means W k f' b (Under (opened f' g) (Reach (Q t)) t) t) :
    Means W k f (a ++ b) (Under (opened f g) (Reach (Control.andThen R Q)) s) s := by
  have h1 : Means W k f (a ++ b) (follow (Under (opened f g) (Reach R) s) fun t => Under (opened f g) (Reach (Q t)) t) s :=
    ha.append fun t f' h => by rw [← opened_agree h hg]; exact hb t f'
  exact h1.congr fun o => under_follow.trans (under_congr (fun _ => reach_andThen.symm) o)

theorem run_means {W : World α σ} {k f s} {g : Option Nat} {a : α} : Means W k f [.run g a] (Under (opened f g) (Reach (W.step a s)) s) s := by
  cases h : opened f g with
  | false =>
    refine .one (fun o ho => ?_) fun o ho => ⟨some (s, f), by simp only [Op.Ends, h], ho.symm⟩
    simp only [Op.Ends, h] at ho
    subst ho
    exact ⟨rfl, fun y e => by cases e; exact fun _ _ => rfl⟩
  | true =>
    refine .one (fun o ho => ?_) fun o ho => ⟨o.map fun t => (t, f), by simp only [Op.Ends, h]; exact ⟨o, ho, rfl⟩, by cases o <;> rfl⟩
    simp only [Op.Ends, h] at ho
    obtain ⟨t, ht, rfl⟩ := ho
    cases t with
    | none => exact ⟨ht, fun y e => by cases e⟩
    | some t => exact ⟨ht, fun y e => by cases e; exact fun _ _ => rfl⟩

theorem raise_means {W : World α σ} {k f s} {g : Option Nat} {a : α} : Means W k f [.raise g a] (Under (opened f g) (Reach fun o => o = .fail s) s) s := by
  cases h : opened f g with
  | false =>
    refine .one (fun o ho => ?_) fun o ho => ⟨some (s, f), by simp only [Op.Ends, h], ho.symm⟩
    simp only [Op.Ends, h] at ho
    subst ho
    exact ⟨rfl, fun y e => by cases e; exact fun _ _ => rfl⟩
  | true =>
    refine .one (fun o ho => ?_) fun o ho => ?_
    · simp only [Op.Ends, h] at ho
      subst ho
      exact ⟨⟨_, rfl, rfl⟩, fun y e => by cases e⟩
    · obtain ⟨x, rfl, rfl⟩ := ho
      exact ⟨none, by simp only [Op.Ends, h], rfl⟩

/-- The results of a condition that has to be `want`. -/
def Asked (W : World α σ) (c : α) (want : Bool) (s : σ) (o : Option σ) : Prop :=
  (∃ t, W.test c s (some want) t ∧ o = some t) ∨ ((∃ b t, b ≠ some want ∧ W.test c s b t) ∧ o = none)

theorem ask_means {W : World α σ} {k f s} {g : Option Nat} {c : α} {want : Bool} :
    Means W k f [.ask g c want] (Under (opened f g) (Asked W c want s) s) s := by
  cases h : opened f g with
  | false =>
    refine .one (fun o ho => ?_) fun o ho => ⟨some (s, f), by simp only [Op.Ends, h], ho.symm⟩
    simp only [Op.Ends, h] at ho
    subst ho
    exact ⟨rfl, fun y e => by cases e; exact fun _ _ => rfl⟩
  | true =>
    refine .one (fun o ho => ?_) fun o ho => ?_
    · simp only [Op.Ends, h] at ho
      rcases ho with ⟨t, h1, rfl⟩ | ⟨h1, rfl⟩
      · exact ⟨.inl ⟨t, h1, rfl⟩, fun y e => by cases e; exact fun _ _ => rfl⟩
      · exact ⟨.inr ⟨h1, rfl⟩, fun y e => by cases e⟩
    · rcases ho with ⟨t, h1, rfl⟩ | ⟨h1, rfl⟩
      · exact ⟨some (t, f), by simp only [Op.Ends, h]; exact .inl ⟨t, h1, rfl⟩, rfl⟩
      · exact ⟨none, by simp only [Op.Ends, h]; exact .inr ⟨h1, trivial⟩, rfl⟩

/-- `F` is the branch that always fails, `Q` the other one. -/
theorem asked_follow {W : World α σ} {c : α} {want : Bool} {s : σ} {F Q : σ → Option σ → Prop} (hF : ∀ t, F t none) {o : Option σ} :
    follow (Asked W c want s) Q o → ((∃ t, W.test c s none t) ∧ o = none) ∨ (∃ t, W.test c s (some !want) t ∧ F t o) ∨ (∃ t, W.test c s (some want) t ∧ Q t o) := by
  rintro (⟨rfl, ⟨_, _, e⟩ | ⟨⟨b, u, hb, h⟩, _⟩⟩ | ⟨t, ⟨_, h, e⟩ | ⟨_, e⟩, h2⟩)
  · cases e
  · cases b with
    | none => exact .inl ⟨⟨u, h⟩, rfl⟩
    | some b =>
      have : b = !want := by cases b <;> cases want <;> simp_all
      subst this
      exact .inr (.inl ⟨u, h, hF u⟩)
  · cases e; exact .inr (.inr ⟨_, h, h2⟩)
  · cases e

theorem follow_asked {W : World α σ} {c : α} {want : Bool} {s : σ} {F Q : σ → Option σ → Prop} (hF : ∀ t o, F t o → o = none) {o : Option σ} :
    ((∃ t, W.test c s none t) ∧ o = none) ∨ (∃ t, W.test c s (some !want) t ∧ F t o) ∨ (∃ t, W.test c s (some want) t ∧ Q t o) → follow (Asked W c want s) Q o := by
  rintro (⟨⟨t, h⟩, rfl⟩ | ⟨t, h, h2⟩ | ⟨t, h, h2⟩)
  · exact .inl ⟨rfl, .inr ⟨⟨none, t, by simp, h⟩, rfl⟩⟩
  · obtain rfl := hF _ _ h2
    exact .inl ⟨rfl, .inr ⟨⟨some !want, t, by cases want <;> simp, h⟩, rfl⟩⟩
  · exact .inr ⟨t, .inl ⟨t, h, rfl⟩, h2⟩

theorem flag_means {W : World α σ} {k f s} {g : Option Nat} {c : α} {rest : List (Op α)} {R : Bool → σ → Option σ → Prop}
    (ho : ∀ b t, Means W k (marked f k b !b) rest (R b t) t) (hc : Means W k (marked f k false false) rest (fun o => o = some s) s) :
    Means W k f (.flag g k c :: rest) (Under (opened f g) (fun o => ((∃ t, W.test c s none t) ∧ o = none) ∨ ∃ b t, W.test c s (some b) t ∧ R b t o) s) s := by
  cases h : opened f g with
  | false =>
    have start : ∀ {o}, Op.Run W (.flag g k c :: rest) (s, f) o → Op.Run W rest (s, marked f k false false) o := fun {o} h' => by
      have h' : follow (Op.Ends W (.flag g k c) (s, f)) (fun y => Op.Run W rest y) o := h'
      rcases h' with ⟨rfl, h1⟩ | ⟨y, h1, h2⟩
      · simp only [Op.Ends, h] at h1
        cases h1
      · simp only [Op.Ends, h] at h1
        cases h1
        exact h2
    refine ⟨fun hW o h' => hc.sound hW _ (start h'), fun y h' => marked_agree.trans (hc.agree y (start h')), fun o h' => ?_⟩
    obtain ⟨x, hx, e⟩ := hc.complete o h'
    exact ⟨x, .inr ⟨(s, marked f k false false), by simp only [Op.Ends, h], hx⟩, e⟩
  | true =>
    have start : ∀ {o}, Op.Run W (.flag g k c :: rest) (s, f) o → ((∃ t, W.test c s none t) ∧ o = none) ∨ ∃ b t, W.test c s (some b) t ∧ Op.Run W rest (t, marked f k b !b) o := fun {o} h' => by
      have h' : follow (Op.Ends W (.flag g k c) (s, f)) (fun y => Op.Run W rest y) o := h'
      rcases h' with ⟨rfl, h1⟩ | ⟨y, h1, h2⟩
      · simp only [Op.Ends, h] at h1
        rcases h1 with ⟨h1, _⟩ | ⟨b, _, _, e⟩
        · exact .inl ⟨h1, rfl⟩
        · cases e
      · simp only [Op.Ends, h] at h1
        rcases h1 with ⟨_, e⟩ | ⟨b, t, hb, e⟩
        · cases e
        · cases e
          exact .inr ⟨b, t, hb, h2⟩
    refine ⟨fun hW o h' => ?_, fun y h' => ?_, fun o h' => ?_⟩
    · rcases start h' with ⟨h1, rfl⟩ | ⟨b, t, hb, h2⟩
      · exact .inl ⟨h1, rfl⟩
      · exact .inr ⟨b, t, hb, (ho b t).sound hW _ h2⟩
    · rcases start h' with ⟨_, e⟩ | ⟨b, t, _, h2⟩
      · cases e
      · exact marked_agree.trans ((ho b t).agree y h2)
    · rcases h' with ⟨h1, rfl⟩ | ⟨b, t, hb, hr⟩
      · exact ⟨none, .inl ⟨rfl, by simp only [Op.Ends, h]; exact .inl ⟨h1, trivial⟩⟩, rfl⟩
      · obtain ⟨x, hx, e⟩ := (ho b t).complete o hr
        exact ⟨x, .inr ⟨(t, marked f k b !b), by simp only [Op.Ends, h]; exact .inr ⟨b, t, hb, rfl⟩, hx⟩, e⟩

theorem run_unfilled {W : World α σ} : ∀ {ops : List (Op α)} {x y : σ × Flags}, Op.Run W.filled ops x (some y) → Op.Run W ops x (some y)
  | [], _, _, h => h
  | p :: ps, x, y, h => by
    rcases h with ⟨e, _⟩ | ⟨z, h1, h2⟩
    · cases e
    refine .inr ⟨z, ?_, run_unfilled h2⟩
    cases p with
    | run g a =>
      simp only [Op.Ends] at h1 ⊢
      split at h1
      · obtain ⟨t, ⟨o, ho, rfl⟩, e⟩ := h1
        cases o with
        | on t => exact ⟨some t, ⟨_, ho.resolve_right (fun h => nomatch h.2), rfl⟩, e⟩
        | fail t => cases e
      · exact h1
    | ask g c want =>
      simp only [Op.Ends] at h1 ⊢
      split at h1
      · rcases h1 with ⟨t, h1, e⟩ | ⟨_, e⟩
        · exact .inl ⟨t, h1.resolve_right (fun h => nomatch h.2.1), e⟩
        · cases e
      · exact h1
    | raise => exact h1
    | flag g k c =>
      simp only [Op.Ends] at h1 ⊢
      split at h1
      · rcases h1 with ⟨_, e⟩ | ⟨b, t, h1, e⟩
        · cases e
        · exact .inr ⟨b, t, h1.resolve_right (fun h => nomatch h.2.1), e⟩
      · exact h1
    | skip => exact h1

/-! ## The list has the outcomes of the script -/

theorem flat_means {W : World α σ} : ∀ (p : Flow α) {g : Option Nat} {k : Nat} {ops : List (Op α)} {n : Nat}, p.flat g k = .ok (ops, n) →
    (∀ i, g = some i → i < k) → k ≤ n ∧ ∀ s f, Means W k f ops (Under (opened f g) (Reach (p.Ends W s)) s) s
  | .done, g, k, ops, n, h, hg => by
    simp only [Flow.flat] at h
    cases h
    refine ⟨Nat.le_refl _, fun s f => Means.nil.congr fun o => ?_⟩
    cases opened f g with
    | false => exact Iff.rfl
    | true =>
      constructor
      · rintro rfl; exact ⟨.on s, rfl, rfl⟩
      · rintro ⟨x, rfl, rfl⟩; rfl
  | .stmt a r, g, k, ops, n, h, hg => by
    simp only [Flow.flat] at h
    obtain ⟨⟨b, m⟩, hb, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨hk, hm⟩ := flat_means r hb hg
    exact ⟨hk, fun s f => Means.andThen run_means hg hm⟩
  | .raise a r, g, k, ops, n, h, hg => by
    simp only [Flow.flat] at h
    obtain ⟨⟨b, m⟩, hb, h⟩ := bind_ok.1 h
    cases h
    obtain ⟨hk, hm⟩ := flat_means r hb hg
    refine ⟨hk, fun s f => (Means.andThen raise_means hg hm).congr (under_congr fun o => reach_congr fun o => ?_)⟩
    constructor
    · rintro (⟨t, rfl, h⟩ | ⟨t, h, _⟩)
      · exact h
      · cases h
    · intro h
      exact .inl ⟨s, h, rfl⟩
  | .ifs c y n' yes no r, g, k, ops, n, h, hg => by
    simp only [Flow.flat] at h
    split at h
    · rename_i hy
      obtain ⟨⟨b, m⟩, hb, h⟩ := bind_ok.1 h
      obtain ⟨⟨x, m'⟩, hx, h⟩ := bind_ok.1 h
      cases h
      obtain ⟨hk, hn⟩ := flat_means no hb hg
      obtain ⟨hk', hr⟩ := flat_means r hx fun i e => Nat.lt_of_lt_of_le (hg i e) hk
      refine ⟨Nat.le_trans hk hk', fun s f => Means.andThen (R := choice W c (yes.Ends W) (no.Ends W) s) ?_ hg fun t f' => (hr t f').mono hk⟩
      refine (Means.append (Q := fun t => Under (opened f g) (Reach (no.Ends W t)) t) ask_means fun t f' ha => .skip_left (by rw [← opened_agree ha hg]; exact hn t f')).change
        (fun hW o h => ?_) fun o h => ?_
      · exact under_mono (fun o h => reach_choice.2 (asked_follow (F := fun t => Reach (yes.Ends W t)) (fun _ => (reach_of_fails hW hy).2 rfl) h)) o (under_follow.1 h)
      · exact under_follow.2 (under_mono (fun o h => follow_asked (F := fun t => Reach (yes.Ends W t)) (fun _ _ => reach_fails hy) (reach_choice.1 h)) o h)
    · split at h
      · rename_i hf
        obtain ⟨⟨a, m⟩, ha, h⟩ := bind_ok.1 h
        obtain ⟨⟨x, m'⟩, hx, h⟩ := bind_ok.1 h
        cases h
        obtain ⟨hk, hm⟩ := flat_means yes ha hg
        obtain ⟨hk', hr⟩ := flat_means r hx fun i e => Nat.lt_of_lt_of_le (hg i e) hk
        refine ⟨Nat.le_trans hk hk', fun s f => Means.andThen (R := choice W c (yes.Ends W) (no.Ends W) s) ?_ hg fun t f' => (hr t f').mono hk⟩
        refine (Means.append (Q := fun t => Under (opened f g) (Reach (yes.Ends W t)) t) ask_means fun t f' ha => .skip_right (by rw [← opened_agree ha hg]; exact hm t f')).change
          (fun hW o h => ?_) fun o h => ?_
        · exact under_mono (fun o h => reach_choice.2 ((or_congr Iff.rfl Or.comm).1 (asked_follow (F := fun t => Reach (no.Ends W t)) (Q := fun t => Reach (yes.Ends W t)) (fun _ => (reach_of_fails hW hf).2 rfl) h))) o
            (under_follow.1 h)
        · exact under_follow.2 (under_mono (fun o h => follow_asked (F := fun t => Reach (no.Ends W t)) (Q := fun t => Reach (yes.Ends W t)) (fun _ _ => reach_fails hf) ((or_congr Iff.rfl Or.comm).1 (reach_choice.1 h))) o h)
      · obtain ⟨⟨a, m⟩, ha, h⟩ := bind_ok.1 h
        obtain ⟨⟨b, m'⟩, hb, h⟩ := bind_ok.1 h
        obtain ⟨⟨x, m''⟩, hx, h⟩ := bind_ok.1 h
        cases h
        obtain ⟨hk, hy⟩ := flat_means yes ha fun i e => by cases e; exact Nat.lt_add_of_pos_right (by decide)
        obtain ⟨hk', hn⟩ := flat_means (W := W) no hb fun i e => by cases e; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (k + 1)) hk
        have hkm : k ≤ m' := Nat.le_trans (Nat.le_trans (Nat.le_add_right k 2) hk) hk'
        obtain ⟨hk'', hr⟩ := flat_means r hx fun i e => Nat.lt_of_lt_of_le (hg i e) hkm
        refine ⟨Nat.le_trans hkm hk'', fun s f => Means.andThen (R := choice W c (yes.Ends W) (no.Ends W) s) ?_ hg fun t f' => (hr t f').mono hkm⟩
        -- both branches, whatever the flags are
        have both : ∀ (s : σ) (f1 : Flags), Means W k f1 (a ++ b)
            (follow (Under (f1 k) (Reach (yes.Ends W s)) s) fun t => Under (f1 (k + 1)) (Reach (no.Ends W t)) t) s := fun s f1 =>
          ((hy s f1).append fun t f' h => by
            have e : f' (k + 1) = f1 (k + 1) := h (k + 1) (by omega)
            have := (hn t f').mono hk
            simp only [opened, e] at this
            exact this).mono (Nat.le_add_right k 2)
        refine (flag_means (R := fun b t => cond b (Reach (yes.Ends W t)) (Reach (no.Ends W t))) (fun b t => ?_) ?_).congr (under_congr fun o => ?_)
        · refine (both _ _).congr fun o => ?_
          have e1 : marked f k b (!b) k = b := by simp [marked]
          have e2 : marked f k b (!b) (k + 1) = !b := by simp [marked]
          rw [e1, e2]
          exact under_either
        · refine (both _ _).congr fun o => ?_
          have e1 : marked f k false false k = false := by simp [marked]
          have e2 : marked f k false false (k + 1) = false := by simp [marked]
          rw [e1, e2]
          exact pure_follow
        · refine Iff.trans ?_ reach_choice.symm
          constructor
          · rintro (h | ⟨b, t, h⟩)
            · exact .inl h
            · cases b with
              | true => exact .inr (.inl ⟨t, h⟩)
              | false => exact .inr (.inr ⟨t, h⟩)
          · rintro (h | ⟨t, h⟩ | ⟨t, h⟩)
            · exact .inl h
            · exact .inr ⟨true, t, h⟩
            · exact .inr ⟨false, t, h⟩
  | .guarded b' h' hd r, g, k, ops, n, h, hg => by
    simp only [Flow.flat] at h
    split at h
    · rename_i hf
      obtain ⟨⟨a, m⟩, ha, h⟩ := bind_ok.1 h
      obtain ⟨⟨x, m'⟩, hx, h⟩ := bind_ok.1 h
      cases h
      obtain ⟨hk, hm⟩ := flat_means b' ha hg
      obtain ⟨hk', hr⟩ := flat_means r hx fun i e => Nat.lt_of_lt_of_le (hg i e) hk
      refine ⟨Nat.le_trans hk hk', fun s f => Means.andThen (R := caught (b'.Ends W s) fun t => hd.Ends W t) ?_ hg fun t f' => (hr t f').mono hk⟩
      exact .skip_right ((hm s f).change (fun hW o => under_mono (fun o => reach_of_caught hW hf) o) (under_mono fun o => reach_caught hf))
    · cases h

/-- **The list of statements has every outcome of the script.** The flags are those of the list; the script knows none. No statement and no condition has to have a result.

題名: 分岐とハンドラーのあるスクリプトが成功して終わる状態で、そこから作った文の並びも成功して終わり、スクリプトが失敗する場合に、並びも失敗する

変数:
* `W` — 文と条件がすること
* `p` — 分岐とハンドラーのあるスクリプト
* `ops` — 作った文の並び
* `n` — 次に使えるフラグの番号
* `s` — 始まりの状態
* `f` — 始まりのフラグの値 -/
theorem flat_permits {W : World α σ} {p : Flow α} {ops : List (Op α)} {n : Nat} (h : p.flat none 0 = .ok (ops, n)) (s : σ) (f : Flags) :
    (∀ t, p.Ends W s (.on t) → ∃ f', Op.Run W ops (s, f) (some (t, f'))) ∧ ((∃ t, p.Ends W s (.fail t)) → Op.Run W ops (s, f) none) := by
  have m : Means W 0 f ops (Reach (p.Ends W s)) s := (flat_means p h fun i e => by cases e).2 s f
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := m.complete (some t) ⟨_, ht, rfl⟩
    cases x with
    | none => cases e
    | some y => obtain ⟨u, f'⟩ := y; cases e; exact ⟨f', hx⟩
  · rintro ⟨t, ht⟩
    obtain ⟨x, hx, e⟩ := m.complete none ⟨_, ht, rfl⟩
    cases x with
    | none => exact hx
    | some y => cases e

/-- **Where every statement and condition has a result, the list has exactly the outcomes of the script.**

題名: 分岐とハンドラーのあるスクリプトと、そこから作った文の並びは、どの文と条件にもどの状態でも結果があるなら、同じ状態で成功して終わり、同じ場合に失敗する

変数:
* `W` — 文と条件がすること
* `p` — 分岐とハンドラーのあるスクリプト
* `ops` — 作った文の並び
* `n` — 次に使えるフラグの番号
* `s` — 始まりの状態
* `f` — 始まりのフラグの値 -/
theorem flat_ok {W : World α σ} (hW : W.Total) {p : Flow α} {ops : List (Op α)} {n : Nat} (h : p.flat none 0 = .ok (ops, n)) (s : σ) (f : Flags) :
    (∀ t, (∃ f', Op.Run W ops (s, f) (some (t, f'))) ↔ p.Ends W s (.on t)) ∧ (Op.Run W ops (s, f) none ↔ ∃ t, p.Ends W s (.fail t)) := by
  have m : Means W 0 f ops (Reach (p.Ends W s)) s := (flat_means p h fun i e => by cases e).2 s f
  obtain ⟨p1, p2⟩ := flat_permits (W := W) h s f
  refine ⟨fun t => ⟨?_, p1 t⟩, fun h => ?_, p2⟩
  · rintro ⟨f', h⟩
    obtain ⟨x, hx, e⟩ := m.sound hW _ h
    cases x with
    | on u => cases e; exact hx
    | fail u => cases e
  · obtain ⟨x, hx, e⟩ := m.sound hW _ h
    cases x with
    | on u => cases e
    | fail u => exact ⟨u, hx⟩

end Flowtract.GoogleSql.Tree.Control

import Flowtract.GoogleSql.Tree.Say.Raw
import Flowtract.GoogleSql.Tree.Say.Reads
import Flowtract.GoogleSql.Tree.Say.Anew

/-!
# An answer says one statement of a script

`RawStmt.Written` asks of the copy of a statement what `Stmt.Written` asks of a query: what the answer does not say of its expressions and queries is what the definitions of the reader make of the rest.
Then one answer says one copy (`raw_unique`), and it is the one that is read (`raw_as_written`, `raw_only`). As for a query, this is relative to the definitions of the reader that `Expr.Written` and `Scan.Written` name.

**Default values.** An answer says a default value by its copy. The meaning beside the copy is not in the answer; the relation takes it as a parameter: `D k d` says that the copy `k` means `d`. Where `D` gives
every copy one meaning, the statement is determined. The reader takes `DefaultRead`, a definition of its own; that it gives one copy one meaning is not proved. Default values occur in CREATE TABLE, CREATE EXTERNAL TABLE and ALTER only.
-/

namespace Flowtract.GoogleSql.Tree

open Proto (Msg Val)
open Say

/-! ## The parts a definition of the reader makes -/

/-- 意味: 読んだ式の中の問い合わせを、`Scan.finished` と同じように書き直したもの。 -/
def Expr.finished (vol : Option (Fn → Bool)) (t : Expr) : Expr := match vol with
  | none => t
  | some v => t.again v []

/-- 意味: 文の中の式 `e` が、答えの言う部分から、読み取りの定義どおりに作られていること。`vol` は、同じ引数に違う値を返しうる関数。 -/
def Expr.Said (vol : Option (Fn → Bool)) (e : Expr) : Prop := ∃ t, Expr.Written t ∧ e = t.finished vol

/-- 意味: 文の中の走査 `s` が、答えの言う部分から、読み取りの定義どおりに作られていること。 -/
def Scan.Said (vol : Option (Fn → Bool)) (s : Scan) : Prop := ∃ t, Scan.Written t ∧ s = t.finished vol

section
variable (vol : Option (Fn → Bool)) (D : Kept → Default → Prop)

/-- The value for a column: DEFAULT, or a written expression. -/
def RawValue.Said : RawValue → Prop
  | .inl _ => True
  | .inr e => e.Said vol

def RawClause.Said (c : RawClause) : Prop :=
  (∀ e, c.2.1 = some e → e.Said vol) ∧ (∀ r, c.2.2.2.2.1 = some r → ∀ v ∈ r, RawValue.Said vol v) ∧ ∀ i ∈ c.2.2.2.2.2, i.1.Said vol ∧ RawValue.Said vol i.2

/-- 意味: 列の宣言の既定の値が、その写しの表すもの（`D`）であること。 -/
def RawColumn.Said (c : RawColumn) : Prop := ∀ d, c.2.2.2.2.2 = some d → D d.1 d.2

def RawAction.Said : RawAction → Prop
  | .add _ c => RawColumn.Said D c
  | .setDefault _ _ d => D d.1 d.2
  | _ => True

def RawTable.Said (c : RawTable) : Prop :=
  (∀ d ∈ c.1.2.2.1, RawColumn.Said D d) ∧ match c with
  | (_, l, _, _, some (_, .inl u, q)) => l = (none, none) ∧ u = none ∧ q.Said vol
  | (c, l, p, k, some (_, .inr _, q)) => c.2.2.2 = (none, none, none, none) ∧ l = (none, none) ∧ p = [] ∧ k = [] ∧ q.Said vol
  | (_, l, _, _, none) => (∀ s, l.1 = some s → s.Said vol) ∧ ∀ s, l.2 = some s → s.Said vol

def RawFiles.Said (c : RawFiles) : Prop :=
  (∀ d ∈ c.2.2.1, RawColumn.Said D d) ∧ ∀ p, c.2.2.2.2.2.2.2 = some p → ∀ d ∈ p, RawColumn.Said D d

/-- 意味: スクリプトの文の写し `r` について、解析器の答えの言わない部分が、どれも、読み取りの定義がほかの部分から作るものであること。`vol` は、同じ引数に違う値を返しうる関数。`D k d` は、既定の値の写し `k` が
`d` を意味すること。既定の値の意味は、この答えには無いので、`D` として別に受け取る。 -/
def RawStmt.Written : RawStmt → Prop
  | .query s => s.Written vol
  | .insert t _ _ q _ rows _ => t.1.Written ∧ (∀ s, q = some s → s.Said vol) ∧ ∀ r ∈ rows, ∀ v ∈ r, RawValue.Said vol v
  | .update t _ c is f => t.1.Written ∧ c.Said vol ∧ (∀ i ∈ is, i.1.Said vol ∧ RawValue.Said vol i.2) ∧ ∀ s, f = some s → s.Said vol
  | .delete t _ c => t.1.Written ∧ c.Said vol
  | .merge t _ s c cs => t.1.Written ∧ s.Said vol ∧ c.Said vol ∧ ∀ c ∈ cs, RawClause.Said vol c
  | .truncate t => t.1.Written
  | .create c => RawTable.Said vol D c
  | .assert e _ => e.Said vol
  | .alter _ a | .aside (.alter _ a) => ∀ x ∈ a.2.1, RawAction.Said D x
  | .unstored (.files c) => RawFiles.Said D c
  | .unstored (.model c) => ∀ s, c.2.2.2.1 = some s → s.Said vol
  | .aside (.data c) => c.2.2.2.2.Said vol
  | _ => True

end

/-! ## What is read is written -/

section
variable {vol : Option (Fn → Bool)} {e : Rule Msg Expr} {s : Rule Msg Scan}

theorem againExpr_gives {r : Rule Msg Expr} (h : r.Gives Expr.Written) (vol) : (r.comp (againExprRule vol)).Gives (Expr.Said vol) :=
  comp_gives h fun t _ ht hp => ⟨t, ht, by cases vol <;> cases hp <;> rfl⟩
theorem againScan_gives {r : Rule Msg Scan} (h : r.Gives Scan.Written) (vol) : (r.comp (againScanRule vol)).Gives (Scan.Said vol) :=
  comp_gives h fun t _ ht hp => ⟨t, ht, by cases vol <;> cases hp <;> rfl⟩

theorem tableRule_gives : tableRule.Gives fun t => t.1.Written := fun a b h =>
  (message_gives (and_gives (fMsg_gives headRule_gives) (FRule.gives _)) a b h).1

theorem dmlValue_gives (he : e.Gives (Expr.Said vol)) : (dmlValue e).Gives (RawValue.Said vol) := message_gives (fMsg_gives fun m v h => by
  dsimp only [wordOr] at h
  split at h
  · obtain ⟨t, -, rfl⟩ := map_ok.1 h; trivial
  · obtain ⟨x, h1, rfl⟩ := map_ok.1 h; exact he _ _ h1)

theorem rowRule_gives (he : e.Gives (Expr.Said vol)) : (rowRule e).Gives fun r => ∀ v ∈ r, RawValue.Said vol v := message_gives (fMsgs_gives (dmlValue_gives he))

theorem updateItem_gives (he : e.Gives (Expr.Said vol)) : (updateItem e).Gives fun i => i.1.Said vol ∧ RawValue.Said vol i.2 :=
  message_gives (and_gives (fMsg_gives he) (fMsg_gives (dmlValue_gives he)))

theorem clauseRule_gives (he : e.Gives (Expr.Said vol)) : (clauseRule e).Gives (RawClause.Said vol) := fun a b h =>
  have h := message_gives (and_gives (FRule.gives _) (and_gives (fMsg?_gives he) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (fMsg?_gives (rowRule_gives he)) (fMsgs_gives (updateItem_gives he))))))) a b h
  ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- 意味: 既定の値の写し `k` が `d` を意味すること。読み取りの定義 `readDefault` が、写しがそうなる答えの部分から、`d` を作る。 -/
def DefaultRead (e : Rule Msg Expr) (k : Kept) (d : Default) : Prop := ∃ m, k = ⟨eraseMsg m⟩ ∧ d = readDefault e m

theorem defaultRule_gives : (defaultRule e).Gives fun d => DefaultRead e d.1 d.2 := fun m _ h => by cases h; exact ⟨m, rfl, rfl⟩

theorem columnRule_gives : (columnRule e).Gives (RawColumn.Said (DefaultRead e)) := fun a b h =>
  (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (fMsg?_gives defaultRule_gives)))))) a b h).2.2.2.2.2

theorem columnActionRule_gives : (columnActionRule e).Gives (RawAction.Said (DefaultRead e)) := choice_gives (nd := by decide) fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (and_gives (FRule.gives _) (fMsg_gives defaultRule_gives))) hp; exact hc.2
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial

theorem actionRule_gives : (actionRule e).Gives (RawAction.Said (DefaultRead e)) := choice_gives (nd := by decide) fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (and_gives (FRule.gives _) (fMsg_gives columnRule_gives))) hp; exact hc.2
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · exact columnActionRule_gives _ _ hp

theorem alterRule_gives : (alterRule e).Gives fun a => ∀ x ∈ a.2.1, RawAction.Said (DefaultRead e) x := fun a b h =>
  (message_gives (and_gives (FRule.gives _) (and_gives (fMsgs_gives actionRule_gives) (FRule.gives _))) a b h).2.1

theorem alterObject_gives : (alterObject e).Gives fun
    | .inl a => ∀ x ∈ a.2.2.1, RawAction.Said (DefaultRead e) x
    | .inr (.inl _) => True
    | .inr (.inr a) => ∀ x ∈ a.2.2.1, RawAction.Said (DefaultRead e) x := choice_gives (nd := by decide) fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (fMsg_gives alterRule_gives)) hp; exact hc
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (fMsg_gives alterRule_gives)) hp; exact hc
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  all_goals (obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (fMsg_gives alterRule_gives)) hp; exact hc)

theorem createRule_gives : (createRule e).Gives fun c => ∀ d ∈ c.2.2.1, RawColumn.Said (DefaultRead e) d := fun a b h =>
  (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (fMsgs_gives columnRule_gives) (FRule.gives _)))) a b h).2.2.1

theorem filesRule_gives : (filesRule e).Gives (RawFiles.Said (DefaultRead e)) := by
  refine comp_gives (message_gives (and_gives (fMsg_gives (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (fMsgs_gives columnRule_gives) (FRule.gives _))))))
    (fMsg?_gives (message_gives (fMsgs_gives columnRule_gives))))) fun ⟨⟨n, o, c, v, l, t, k⟩, p⟩ b hb h => ?_
  cases h; exact ⟨hb.1.2.2.1, hb.2⟩

theorem modelRule_gives (hs : s.Gives (Scan.Said vol)) : (modelRule s).Gives fun c => ∀ s, c.2.2.2.1 = some s → s.Said vol := by
  refine comp_gives (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (fMsg?_gives hs) (FRule.gives _))))))
    fun ⟨n, o, c, q, a, t, i, u, r, k⟩ b hb h => ?_
  cases h; exact hb.2.2.2.1

theorem createEmpty_gives (hs : s.Gives (Scan.Said vol)) : (createEmpty e s).Gives fun c => RawTable.Said vol (DefaultRead e) c.table := by
  refine comp_gives (message_gives (and_gives (fMsg_gives createRule_gives) (and_gives (fMsg?_gives hs) (and_gives (fMsg?_gives hs) (FRule.gives _))))) fun ⟨c, l, o, p, k⟩ b hb h => ?_
  cases h; exact ⟨hb.1, hb.2.1, hb.2.2.1⟩

theorem createAs_gives (hs : s.Gives (Scan.Said vol)) : (createStatement.createAs e s).Gives fun c => RawTable.Said vol (DefaultRead e) c.table := by
  refine message_gives (fMsg_gives (comp_gives (message_gives (and_gives (fMsg_gives createRule_gives) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (fMsg_gives hs))))))
    fun ⟨c, p, k, o, q⟩ b hb h => ?_))
  cases h; exact ⟨hb.1, rfl, rfl, hb.2.2.2.2⟩

theorem createTable_gives (hs : s.Gives (Scan.Said vol)) : (createStatement.createTable e s).Gives fun
    | .inl c => RawTable.Said vol (DefaultRead e) c.table
    | .inr c => RawFiles.Said (DefaultRead e) c := choice_gives (nd := by decide) fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · obtain ⟨c, rfl, hc⟩ := arm_gives (createEmpty_gives hs) hp; exact hc
  · obtain ⟨c, rfl, hc⟩ := arm_gives (oneArm_gives (nd := by decide) (createAs_gives hs)) hp; exact hc
  · obtain ⟨c, rfl, hc⟩ := arm_gives filesRule_gives hp; exact hc

theorem viewRule_gives (hs : s.Gives (Scan.Said vol)) : (viewRule e s).Gives fun v => RawTable.Said vol (DefaultRead e) v.table := by
  refine comp_gives (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (fMsg_gives hs) (and_gives (FRule.gives _)
    (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (fMsgs_gives columnRule_gives))))))))))) fun ⟨p, o, out, w, q, t, sec, vt, rc, c⟩ b hb h => ?_
  cases h; exact ⟨hb.2.2.2.2.2.2.2.2.2, rfl, rfl, rfl, rfl, hb.2.2.2.2.1⟩

theorem createStatement_gives (hs : s.Gives (Scan.Said vol)) : (createStatement e s).Gives fun
    | .inl (.inl c) => RawTable.Said vol (DefaultRead e) c
    | .inl (.inr o) => RawStmt.Written vol (DefaultRead e) (.unstored o)
    | .inr _ => True := choice_gives (nd := by decide) fun a ha x b hp _ => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, rfl, hc⟩ := arm_gives (createTable_gives hs) hp
    rcases c with c | c <;> exact hc
  · obtain ⟨c, rfl, hc⟩ := arm_gives (oneArm_gives (nd := by decide) (message_gives (fMsg_gives (viewRule_gives hs)))) hp; exact hc
  · obtain ⟨c, rfl, hc⟩ := arm_gives (modelRule_gives hs) hp; exact hc
  all_goals (obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial)

end

/-- 題名: 読んだスクリプトの文の写しでは、答えの言わない部分が、どれも、読み取りの定義がほかの部分から作るものである

変数:
* `env` — 読み取りが木の外に尋ねること -/
theorem rawRule_gives (env : Env) : (rawRule env).Gives (RawStmt.Written env.varies (DefaultRead ((rules env Proto.maxDepth).1.comp (againExprRule env.varies)))) := by
  have h := rules_give env Proto.maxDepth
  unfold rawRule
  generalize rules env Proto.maxDepth = r at h ⊢
  obtain ⟨e₀, s₀⟩ := r
  have he := againExpr_gives h.1 env.varies
  have hs := againScan_gives h.2 env.varies
  dsimp only at he hs ⊢
  generalize e₀.comp (againExprRule env.varies) = e at he ⊢
  generalize s₀.comp (againScanRule env.varies) = s at hs ⊢
  refine message_gives (fMsg_gives (choice_gives fun a ha x b hp _ => ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (fMsg_gives hs)))) hp; exact ⟨rfl, hc.2.2⟩
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (and_gives (fMsg_gives tableRule_gives) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (fMsg?_gives hs) (and_gives (FRule.gives _)
      (and_gives (fMsgs_gives (rowRule_gives he)) (FRule.gives _)))))))) hp; exact ⟨hc.1, hc.2.2.2.1, hc.2.2.2.2.2.1⟩
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (and_gives (fMsg_gives tableRule_gives) (and_gives (FRule.gives _) (and_gives (fMsg_gives he) (and_gives (fMsgs_gives (updateItem_gives he)) (fMsg?_gives hs)))))) hp
    exact ⟨hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (and_gives (fMsg_gives tableRule_gives) (and_gives (FRule.gives _) (fMsg_gives he)))) hp; exact ⟨hc.1, hc.2.2⟩
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (and_gives (fMsg_gives tableRule_gives) (and_gives (FRule.gives _) (and_gives (fMsg_gives hs) (and_gives (fMsg_gives he) (fMsgs_gives (clauseRule_gives he))))))) hp
    exact ⟨hc.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (fMsg_gives tableRule_gives)) hp; exact hc
  · obtain ⟨c, rfl, hc⟩ := arm_gives (createStatement_gives hs) hp
    rcases c with (c | c) | c | c | c <;> first | exact hc | trivial
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (and_gives (fMsg_gives he) (FRule.gives _))) hp; exact hc.1
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, hc⟩ := arm_gives alterObject_gives hp; rcases c with c | c | c <;> exact hc
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, hc⟩ := arm_gives (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (fMsg_gives hs)))))) hp; exact hc.2.2.2.2
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial
  · obtain ⟨c, rfl, -⟩ := arm_gives (Rule.gives _) hp; trivial

/-! ## The fields of the statements tell their values -/

namespace Say

def textsV : List String → Option (List Val)
  | [] => none
  | s :: ss => some (.str s :: ss.map .str)
def namesV : List String → Option (List Val)
  | [] => none
  | s :: ss => some (.enum s :: ss.map .enum)
def intsV : List Int → Option (List Val)
  | [] => none
  | s :: ss => some (.int s :: ss.map .int)
def flag?V (b : Option Bool) : Option (List Val) := b.map fun b => [.bool b]
def str?V (b : Option String) : Option (List Val) := b.map fun b => [.str b]
def name?V (b : Option String) : Option (List Val) := b.map fun b => [.enum b]
def idleV (v : Val) (b : Option Unit) : Option (List Val) := b.map fun _ => [v]

section
variable {f g : String} {r : List (String × List Val)}
theorem get_texts {x} : get g (texts f x ++ r) = if f = g then (textsV x).or (get g r) else get g r := by cases x <;> simp [texts, textsV, get_cons]
theorem get_names {x} : get g (names f x ++ r) = if f = g then (namesV x).or (get g r) else get g r := by cases x <;> simp [names, namesV, get_cons]
theorem get_ints {x} : get g (ints f x ++ r) = if f = g then (intsV x).or (get g r) else get g r := by cases x <;> simp [ints, intsV, get_cons]
theorem get_flag? {x} : get g (flag? f x ++ r) = if f = g then (flag?V x).or (get g r) else get g r := by cases x <;> simp [flag?, flag?V, get_cons]
theorem get_str? {x} : get g (str? f x ++ r) = if f = g then (str?V x).or (get g r) else get g r := by cases x <;> simp [str?, str?V, get_cons]
theorem get_name? {x} : get g (name? f x ++ r) = if f = g then (name?V x).or (get g r) else get g r := by cases x <;> simp [name?, name?V, get_cons]
theorem get_idle {v x} : get g (idle f v x ++ r) = if f = g then (idleV v x).or (get g r) else get g r := by cases x <;> simp [idle, idleV, get_cons]
end

theorem mapVal_inj {α : Type} {c : α → Val} (hc : ∀ a b, c a = c b → a = b) {a b : List α} : a.map c = b.map c ↔ a = b := ⟨fun h => (List.map_inj_right fun x y => hc x y).1 h, fun h => h ▸ rfl⟩
theorem textsV_inj {a b : List String} : textsV a = textsV b ↔ a = b := by
  cases a <;> cases b <;> simp [textsV, mapVal_inj (c := Val.str) fun _ _ h => Val.str.inj h]
theorem namesV_inj {a b : List String} : namesV a = namesV b ↔ a = b := by
  cases a <;> cases b <;> simp [namesV, mapVal_inj (c := Val.enum) fun _ _ h => Val.enum.inj h]
theorem intsV_inj {a b : List Int} : intsV a = intsV b ↔ a = b := by
  cases a <;> cases b <;> simp [intsV, mapVal_inj (c := Val.int) fun _ _ h => Val.int.inj h]
theorem flag?V_inj {a b : Option Bool} : flag?V a = flag?V b ↔ a = b := by cases a <;> cases b <;> simp [flag?V]
theorem str?V_inj {a b : Option String} : str?V a = str?V b ↔ a = b := by cases a <;> cases b <;> simp [str?V]
theorem name?V_inj {a b : Option String} : name?V a = name?V b ↔ a = b := by cases a <;> cases b <;> simp [name?V]
theorem idleV_inj {v : Val} {a b : Option Unit} : idleV v a = idleV v b ↔ a = b := by cases a <;> cases b <;> simp [idleV]

end Say

/-- `h` says that two messages of a statement are equal; the values of the named fields are. -/
local macro "part " h:term:max g:str : term => `(by
  have := node_get $h $g
  simpa only [List.append_assoc, get_nil, get_cons, get_one, get_str, get_int, get_name, get_opt, get_many, get_numbers, get_flag, get_text, get_number, get_texts, get_names, get_ints, get_flag?, get_str?, get_name?,
    get_idle, reduceIte, String.reduceEq, Option.or_none, optV_inj, manyV_inj, numbersV_inj, flagV_inj, textV_inj, numberV_inj, textsV_inj, namesV_inj, intsV_inj, flag?V_inj, str?V_inj, name?V_inj, idleV_inj,
    some_msg, some_str, some_int, some_enum] using this)

namespace Say

theorem option_inj : Inj option := fun ⟨a, n, v, i⟩ ⟨a', n', v', i'⟩ h => by
  rw [show a = a' from part h "qualifier", show n = n' from part h "name", kept_inj v v' (part h "value"), show i = i' from part h "assignment_op"]
theorem numbersOf_inj {n n' : TypeNumbers} (h : parameters n = parameters n') : n = n' := by
  rcases n with ⟨_ | n, _ | ⟨p, _ | s⟩⟩ <;> rcases n' with ⟨_ | n', _ | ⟨p', _ | s'⟩⟩ <;> simp_all [parameters, numbersOf, typeLength, typeDigits, one, int, node]
theorem parameters_inj : Inj parameters := fun _ _ h => numbersOf_inj h
theorem note_inj : Inj note := fun ⟨a, o, c, p⟩ ⟨a', o', c', p'⟩ h => by
  rw [show a = a' from part h "not_null", map_inj option_inj (show o.map option = o'.map option from part h "option_list"), map_inj kept_inj (show c.map Kept.msg = c'.map Kept.msg from part h "child_list"),
    omap_inj parameters_inj (show p.map parameters = p'.map parameters from part h "type_parameters")]
theorem like_inj : Inj like := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ h => by
  rw [show a = a' from part h "name", show b = b' from part h "serialization_id", show c = c' from part h "full_name"]
theorem primary_inj : Inj primary := fun ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h => by
  rw [show a = a' from part h "column_offset_list", map_inj option_inj (show b.map option = b'.map option from part h "option_list"), show c = c' from part h "unenforced", show d = d' from part h "constraint_name",
    show e = e' from part h "column_name_list"]
theorem keyOf_inj : Inj keyOf := fun a b h => by
  cases a <;> cases b <;> simp only [keyOf, any_inj, String.reduceEq, false_and, true_and] at h
  · cases primary_inj _ _ h; rfl
  · rename_i a b c d e f g i a' b' c' d' e' f' g' i'
    obtain ⟨e1, e2, e3⟩ := e; obtain ⟨e1', e2', e3'⟩ := e'
    rw [show a = a' from part h "constraint_name", show b = b' from part h "referencing_column_offset_list", like_inj c c' (part h "referenced_table"), show d = d' from part h "referenced_column_offset_list",
      show e1 = e1' from part h "match_mode", show e2 = e2' from part h "update_action", show e3 = e3' from part h "delete_action", show f = f' from part h "enforced",
      map_inj option_inj (show g.map option = g'.map option from part h "option_list"), show i = i' from part h "referencing_column_list"]
theorem grant_inj : Inj grant := fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h => by
  rw [show a = a' from map_inj (say := fun a => node "ResolvedPrivilegeProto" (str "action_type" a)) (fun x y h => part h "action_type") (part h "privilege_list"), show b = b' from part h "object_type_list",
    show c = c' from part h "name_path", map_inj kept_inj (show d.map Kept.msg = d'.map Kept.msg from part h "grantee_expr_list")]
theorem created_inj : Inj created := fun ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h => by
  rw [show a = a' from part h "parent", show b = b' from part h "name_path", show c = c' from part h "create_scope", show d = d' from part h "create_mode"]
theorem createFunction_inj : Inj createFunction := fun ⟨a, b, c, d, e, f, g, i, j, k, l, m, n, o⟩ ⟨a', b', c', d', e', f', g', i', j', k', l', m', n', o'⟩ h => by
  rw [created_inj a a' (part h "parent"), show b = b' from part h "has_explicit_return_type", ty_inj c c' (part h "return_type"), show d = d' from part h "argument_name_list", kept_inj e e' (part h "signature"),
    show f = f' from part h "is_aggregate", show g = g' from part h "language", show i = i' from part h "code", map_inj kept_inj (show j.map Kept.msg = j'.map Kept.msg from part h "aggregate_expression_list"),
    omap_inj kept_inj (show k.map Kept.msg = k'.map Kept.msg from part h "function_expression"), map_inj option_inj (show l.map option = l'.map option from part h "option_list"), show m = m' from part h "sql_security",
    show n = n' from part h "determinism_level", show o = o' from part h "is_remote"]
theorem createSchema_inj : Inj createSchema := fun ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h => by
  replace h := (any_inj.1 h).2
  have hp : node "ResolvedCreateSchemaStmtBaseProto" (one "parent" (created a) ++ many "option_list" (b.map option)) = node "ResolvedCreateSchemaStmtBaseProto" (one "parent" (created a') ++ many "option_list" (b'.map option)) :=
    part h "parent"
  rw [created_inj a a' (part hp "parent"), map_inj option_inj (show b.map option = b'.map option from part hp "option_list"), show c = c' from part h "collation_name"]
theorem outputs_inj : Inj fun o : String × Col => node "ResolvedOutputColumnProto" (str "name" o.1 ++ one "column" (col o.2)) := fun ⟨a, b⟩ ⟨a', b'⟩ h => by
  rw [show a = a' from part h "name", col_inj b b' (part h "column")]
theorem target_only {t t' : RawTarget} (w : t.1.Written) (w' : t'.1.Written) (h : target t = target t') : t = t' := by
  obtain ⟨a, b, c, d, ⟨⟩, ⟨⟩⟩ := t; obtain ⟨a', b', c', d', ⟨⟩, ⟨⟩⟩ := t'
  rw [show a = a' from headOf_inj w w' (part h "parent"), show b = b' from tableRef_inj (part h "table"), show c = c' from part h "column_index_list", show d = d' from part h "alias"]

end Say

/-! ## One statement -/

section
variable {R : List Rewrite} {vol : Option (Fn → Bool)} {D : Kept → Default → Prop}

theorem column_only (hD : ∀ k d d', D k d → D k d' → d = d') {c c' : RawColumn} (w : RawColumn.Said D c) (w' : RawColumn.Said D c') (h : Say.column c = Say.column c') : c = c' := by
  obtain ⟨a, b, c, d, e, f⟩ := c; obtain ⟨a', b', c', d', e', f'⟩ := c'
  rw [show a = a' from part h "name", ty_inj b b' (part h "type"), omap_inj note_inj (show c.map note = c'.map note from part h "annotations"), show d = d' from part h "is_hidden", col_inj e e' (part h "column"),
    show f = f' from opt_only (P := fun d => D d.1 d.2) (fun x hx y hy e => Prod.ext (kept_inj _ _ e) (hD x.1 _ _ (w x hx) (kept_inj _ _ e ▸ hy))) w' (part h "default_value")]

theorem ofColumn_inj {k t k' t' : String} {q q' : Option Bool} {c c' : String} {m m' : List (String × List Val)} (h : Say.ofColumn k t q c m = Say.ofColumn k' t' q' c' m') :
    k = k' ∧ q = q' ∧ c = c' ∧ node t (one "parent" (node "ResolvedAlterColumnActionProto" (flag? "is_if_exists" q ++ str "column" c)) ++ m) =
      node t' (one "parent" (node "ResolvedAlterColumnActionProto" (flag? "is_if_exists" q' ++ str "column" c')) ++ m') := by
  replace h := any_inj.1 h
  obtain ⟨rfl, h⟩ := h
  have hp : node "ResolvedAlterColumnActionProto" (flag? "is_if_exists" q ++ str "column" c) = node "ResolvedAlterColumnActionProto" (flag? "is_if_exists" q' ++ str "column" c') := part h "parent"
  exact ⟨rfl, part hp "is_if_exists", part hp "column", h⟩

theorem action_only (hD : ∀ k d d', D k d → D k d' → d = d') {a a' : RawAction} (w : RawAction.Said D a) (w' : RawAction.Said D a') (h : Say.action a = Say.action a') : a = a' := by
  have key : ∀ {a a' : RawAction}, RawAction.Said D a → RawAction.Said D a' → columnActionTag a ≠ "" → columnActionTag a' ≠ "" → Say.columnAction a = Say.columnAction a' → a = a' := by
    intro a a' w w' t t' h
    cases a <;> simp only [columnActionTag, ne_eq, not_true_eq_false] at t <;> cases a' <;> simp only [columnActionTag, ne_eq, not_true_eq_false] at t' <;>
      (have h0 := ofColumn_inj h; clear h t t'; obtain ⟨hk, rfl, rfl, h⟩ := h0) <;> simp only [String.reduceEq] at hk
    · rename_i os os'; rw [map_inj option_inj (show os.map option = os'.map option from part h "option_list")]
    · rename_i t p n t' p' n'
      rw [ty_inj t t' (part h "updated_type"), omap_inj parameters_inj (show p.map parameters = p'.map parameters from part h "updated_type_parameters"),
        show n = n' from omap_inj (say := fun n : Option Bool × Option RawParameters => node "ResolvedColumnAnnotationsProto" (flag? "not_null" n.1 ++ opt "type_parameters" (n.2.map parameters)))
          (fun ⟨a, b⟩ ⟨a', b'⟩ h => by rw [show a = a' from part h "not_null", omap_inj parameters_inj (show b.map parameters = b'.map parameters from part h "type_parameters")]) (part h "updated_annotations")]
    · rfl
    · rename_i d d'
      have e := kept_inj d.1 d'.1 (part h "default_value")
      rw [show d = d' from Prod.ext e (hD d.1 _ _ w (e ▸ w'))]
    · rfl
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ <;> rcases a' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _ | _⟩ <;>
    simp only [Say.action, any_inj, String.reduceEq, false_and, true_and] at h <;> try exact key w w' (by simp [columnActionTag]) (by simp [columnActionTag]) h
  · rename_i os os'; rw [map_inj option_inj (show os.map option = os'.map option from part h "option_list")]
  · rename_i q c q' c'; rw [show q = q' from part h "is_if_not_exists", column_only hD w w' (part h "column_definition")]
  · rename_i q c q' c'; rw [show q = q' from part h "is_if_exists", show c = c' from part h "name"]
  · rename_i q c n q' c' n'; rw [show q = q' from part h "is_if_exists", show c = c' from part h "name", show n = n' from part h "new_name"]
  · rename_i q c n q' c' n'; rw [show q = q' from part h "is_if_not_exists", keyOf_inj c c' (part h "constraint"), omap_inj like_inj (show n.map like = n'.map like from part h "table")]
  · rename_i q q'; rw [show q = q' from part h "is_if_exists"]
  · rename_i q n q' n'; rw [show q = q' from part h "is_if_exists", show n = n' from part h "name"]

theorem alter_only (hD : ∀ k d d', D k d → D k d' → d = d') {a a' : RawAlter} (w : ∀ x ∈ a.2.1, RawAction.Said D x) (w' : ∀ x ∈ a'.2.1, RawAction.Said D x) (h : Say.alter a = Say.alter a') : a = a' := by
  obtain ⟨a, b, c⟩ := a; obtain ⟨a', b', c'⟩ := a'
  rw [show a = a' from part h "name_path", show b = b' from map_only (P := RawAction.Said D) (fun x hx y hy => action_only hD (w x hx) hy) w' (part h "alter_action_list"), show c = c' from part h "is_if_exists"]

theorem tableBase_only (hD : ∀ k d d', D k d → D k d' → d = d') {c c' : RawCreate} (w : ∀ d ∈ c.2.2.1, RawColumn.Said D d) (w' : ∀ d ∈ c'.2.2.1, RawColumn.Said D d) (h : Say.tableBase c = Say.tableBase c') :
    c = c' := by
  obtain ⟨a, b, c, d, e, f, g⟩ := c; obtain ⟨a', b', c', d', e', f', g'⟩ := c'
  rw [created_inj a a' (part h "parent"), map_inj option_inj (show b.map option = b'.map option from part h "option_list"),
    show c = c' from map_only (P := RawColumn.Said D) (fun x hx y hy => column_only hD (w x hx) hy) w' (part h "column_definition_list"), omap_inj primary_inj (show d.map primary = d'.map primary from part h "primary_key"),
    show e = e' from part h "is_value_table", omap_inj like_inj (show f.map like = f'.map like from part h "like_table"), show g = g' from part h "collation_name"]

theorem columns_only (hD : ∀ k d d', D k d → D k d' → d = d') {c c' : List RawColumn} (w : ∀ d ∈ c, RawColumn.Said D d) (w' : ∀ d ∈ c', RawColumn.Said D d) (h : c.map Say.column = c'.map Say.column) : c = c' :=
  map_only (P := RawColumn.Said D) (fun x hx _ hy => column_only hD (w x hx) hy) w' h

theorem createFiles_only (hD : ∀ k d d', D k d → D k d' → d = d') {c c' : RawFiles} (w : RawFiles.Said D c) (w' : RawFiles.Said D c') (h : Say.createFiles c = Say.createFiles c') : c = c' := by
  obtain ⟨n, o, c, v, l, t, k, p⟩ := c; obtain ⟨n', o', c', v', l', t', k', p'⟩ := c'
  have hp : node "ResolvedCreateTableStmtBaseProto" (one "parent" (created n) ++ many "option_list" (o.map option) ++ many "column_definition_list" (c.map column) ++ Say.idle "is_value_table" (.bool false) v ++
      opt "like_table" (l.map like) ++ Say.idle "collation_name" (empty "AnyResolvedExprProto") t ++ opt "connection_list" (k.map Kept.msg)) =
    node "ResolvedCreateTableStmtBaseProto" (one "parent" (created n') ++ many "option_list" (o'.map option) ++ many "column_definition_list" (c'.map column) ++ Say.idle "is_value_table" (.bool false) v' ++
      opt "like_table" (l'.map like) ++ Say.idle "collation_name" (empty "AnyResolvedExprProto") t' ++ opt "connection_list" (k'.map Kept.msg)) := part h "parent"
  rw [created_inj n n' (part hp "parent"), map_inj option_inj (show o.map option = o'.map option from part hp "option_list"), show c = c' from columns_only hD w.1 w'.1 (part hp "column_definition_list"),
    show v = v' from part hp "is_value_table", omap_inj like_inj (show l.map like = l'.map like from part hp "like_table"), show t = t' from part hp "collation_name",
    omap_inj kept_inj (show k.map Kept.msg = k'.map Kept.msg from part hp "connection_list"),
    show p = p' from opt_only (say := fun cs => node "ResolvedWithPartitionColumnsProto" (many "column_definition_list" (cs.map column))) (P := fun p => ∀ d ∈ p, RawColumn.Said D d)
      (fun x hx _ hy e => columns_only hD (w.2 x hx) hy (part e "column_definition_list")) w'.2 (part h "with_partition_columns")]

variable (hR : ∀ r, r ∈ R)
include hR

theorem expr_said {a : Expr} (h : a.Said vol) : ∃ t, Expr.Written t ∧ Say.expr R a = Say.expr R t ∧ a = t.finished vol := by
  obtain ⟨t, ht, e⟩ := h
  refine ⟨t, ht, ?_, e⟩
  rw [e]
  cases vol with
  | none => rfl
  | some v => exact congrArg (·.1) (Expr.view_again hR t [])
theorem expr_only {a b : Expr} (ha : a.Said vol) (hb : b.Said vol) (h : Say.expr R a = Say.expr R b) : a = b := by
  obtain ⟨t, ht, e, ea⟩ := expr_said hR ha; obtain ⟨u, hu, e', eb⟩ := expr_said hR hb
  rw [ea, eb, expr_unique hR ht u hu (e.symm.trans (h.trans e'))]
theorem scan_only {a b : Scan} (ha : a.Said vol) (hb : b.Said vol) (h : Say.scan R a = Say.scan R b) : a = b := by
  obtain ⟨t, ht, rfl⟩ := ha; obtain ⟨u, hu, rfl⟩ := hb
  have key : ∀ t : Scan, Say.scan R (t.finished vol) = Say.scan R t := fun t => by
    cases vol with
    | none => rfl
    | some v => exact Scan.say_again hR t []
  rw [scan_unique hR ht u hu ((key t).symm.trans (h.trans (key u)))]

/-- No expression is said as the word DEFAULT is. -/
theorem expr_word {a : Expr} (ha : a.Said vol) (m : Msg) : Say.expr R a ≠ any "AnyResolvedExprProto" "resolved_dmldefault_node" m := by
  obtain ⟨t, ht, e, -⟩ := expr_said hR ha
  rw [e]; intro h
  cases ht with
  | call ht _ => rw [say_drawn hR _ _ _ ht] at h; simp [any_inj] at h
  | cast hc _ _ _ => rw [say_cast hR _ _ _ _ _ _ _ hc, cast_eq] at h; simp [any_inj] at h
  | json _ => rw [say_json hR] at h; simp [any_inj] at h
  | withExpr _ _ => rw [say_withExpr hR] at h; simp [any_inj] at h
  | _ => simp [Say.expr, any_inj] at h

theorem value_only {a b : RawValue} (ha : RawValue.Said vol a) (hb : RawValue.Said vol b) (h : Say.dmlValue R a = Say.dmlValue R b) : a = b := by
  cases a <;> cases b
  · rename_i t t'
    have h : any "AnyResolvedExprProto" "resolved_dmldefault_node" (node "ResolvedDMLDefaultProto" (one "parent" (exprOf t))) =
      any "AnyResolvedExprProto" "resolved_dmldefault_node" (node "ResolvedDMLDefaultProto" (one "parent" (exprOf t'))) := part h "value"
    have h : node "ResolvedDMLDefaultProto" (one "parent" (exprOf t)) = node "ResolvedDMLDefaultProto" (one "parent" (exprOf t')) := (any_inj.1 h).2
    have h : exprOf t = exprOf t' := part h "parent"
    rw [exprOf_inj t t' h]
  · exact absurd (Eq.symm (part h "value")) (expr_word hR hb _)
  · exact absurd (part h "value") (expr_word hR ha _)
  · rw [expr_only hR ha hb (part h "value")]
theorem newRow_only {a b : List RawValue} (ha : ∀ v ∈ a, RawValue.Said vol v) (hb : ∀ v ∈ b, RawValue.Said vol v) (h : Say.insertRow R a = Say.insertRow R b) : a = b :=
  map_only (P := RawValue.Said vol) (fun x hx y hy => value_only hR (ha x hx) hy) hb (part h "value_list")
theorem item_only {a b : Expr × RawValue} (ha : a.1.Said vol ∧ RawValue.Said vol a.2) (hb : b.1.Said vol ∧ RawValue.Said vol b.2) (h : Say.updateItem R a = Say.updateItem R b) : a = b :=
  Prod.ext (expr_only hR ha.1 hb.1 (part h "target")) (value_only hR ha.2 hb.2 (part h "set_value"))
theorem clause_only {a b : RawClause} (ha : RawClause.Said vol a) (hb : RawClause.Said vol b) (h : Say.clause R a = Say.clause R b) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  rw [show a1 = b1 from part h "match_type", show a2 = b2 from opt_only (P := Expr.Said vol) (fun x hx y hy => expr_only hR (ha.1 x hx) hy) hb.1 (part h "match_expr"), show a3 = b3 from part h "action_type",
    map_inj col_inj (show a4.map col = b4.map col from part h "insert_column_list"),
    show a5 = b5 from opt_only (P := fun r => ∀ v ∈ r, RawValue.Said vol v) (fun x hx y hy => newRow_only hR (ha.2.1 x hx) hy) hb.2.1 (part h "insert_row"),
    show a6 = b6 from map_only (P := fun i => i.1.Said vol ∧ RawValue.Said vol i.2) (fun x hx y hy => item_only hR (ha.2.2 x hx) hy) hb.2.2 (part h "update_item_list")]

omit hR in
/-- No CREATE of another kind is said as one of a table or a view is. -/
theorem createStored_ne {c : RawTable} {n : String} {m : Msg} (hv : n ≠ "resolved_create_view_base_node") (ht : n ≠ "resolved_create_table_stmt_base_node") :
    Say.createStored R c ≠ any "AnyResolvedCreateStatementProto" n m := by
  obtain ⟨a, l, p, k, _ | ⟨o, u | u, q⟩⟩ := c <;> intro h <;> first | exact ht (any_inj.1 h).1.symm | exact hv (any_inj.1 h).1.symm

omit hR in
theorem createStored_files {c : RawTable} {m : Msg} : Say.createStored R c ≠ any "AnyResolvedCreateStatementProto" "resolved_create_table_stmt_base_node"
    (any "AnyResolvedCreateTableStmtBaseProto" "resolved_create_external_table_stmt_node" m) := by
  obtain ⟨a, l, p, k, _ | ⟨o, u | u, q⟩⟩ := c <;> intro h <;> simp [Say.createStored, Say.createTable, any_inj] at h

theorem createModel_only {c c' : RawModel} (w : ∀ s, c.2.2.2.1 = some s → s.Said vol) (w' : ∀ s, c'.2.2.2.1 = some s → s.Said vol) (h : Say.createModel R c = Say.createModel R c') : c = c' := by
  obtain ⟨n, o, c, q, a, ⟨t1, t2, t3, t4⟩, r, k, i, u⟩ := c; obtain ⟨n', o', c', q', a', ⟨t1', t2', t3', t4'⟩, r', k', i', u'⟩ := c'
  rw [created_inj n n' (part h "parent"), map_inj option_inj (show o.map option = o'.map option from part h "option_list"), show c = c' from map_inj outputs_inj (part h "output_column_list"),
    show q = q' from opt_only (P := Scan.Said vol) (fun x hx y hy => scan_only hR (w x hx) hy) w' (part h "query"), map_inj kept_inj (show a.map Kept.msg = a'.map Kept.msg from part h "aliased_query_list"),
    map_inj kept_inj (show t1.map Kept.msg = t1'.map Kept.msg from part h "transform_input_column_list"), map_inj kept_inj (show t2.map Kept.msg = t2'.map Kept.msg from part h "transform_list"),
    map_inj kept_inj (show t3.map Kept.msg = t3'.map Kept.msg from part h "transform_output_column_list"),
    map_inj kept_inj (show t4.map Kept.msg = t4'.map Kept.msg from part h "transform_analytic_function_group_list"), show r = r' from part h "is_remote",
    omap_inj kept_inj (show k.map Kept.msg = k'.map Kept.msg from part h "connection_list"), map_inj kept_inj (show i.map Kept.msg = i'.map Kept.msg from part h "input_column_definition_list"),
    map_inj kept_inj (show u.map Kept.msg = u'.map Kept.msg from part h "output_column_definition_list")]

/-- The kind of a CREATE is said beside its parts: a table without a query, one of a query, or a view. -/
theorem createStored_only (hD : ∀ k d d', D k d → D k d' → d = d') {c c' : RawTable} (w : RawTable.Said vol D c) (w' : RawTable.Said vol D c') (h : Say.createStored R c = Say.createStored R c') : c = c' := by
  obtain ⟨a, l, p, k, q⟩ := c; obtain ⟨a', l', p', k', q'⟩ := c'
  rcases q with _ | ⟨o, u | u, q⟩ <;> rcases q' with _ | ⟨o', u' | u', q'⟩ <;> simp only [Say.createStored, Say.createTable, any_inj, String.reduceEq, false_and, true_and] at h
  · obtain ⟨l1, l2⟩ := l; obtain ⟨l1', l2'⟩ := l'
    rw [show a = a' from tableBase_only hD w.1 w'.1 (part h "parent"), show l1 = l1' from opt_only (P := Scan.Said vol) (fun x hx y hy => scan_only hR (w.2.1 x hx) hy) w'.2.1 (part h "clone_from"),
      show l2 = l2' from opt_only (P := Scan.Said vol) (fun x hx y hy => scan_only hR (w.2.2 x hx) hy) w'.2.2 (part h "copy_from"), map_inj kept_inj (show p.map Kept.msg = p'.map Kept.msg from part h "partition_by_list"),
      map_inj kept_inj (show k.map Kept.msg = k'.map Kept.msg from part h "cluster_by_list")]
  · obtain ⟨w1, e, eu, w2⟩ := w
    obtain ⟨w1', e', eu', w2'⟩ := w'
    have h := part h "parent"
    rw [e, e', eu, eu', show a = a' from tableBase_only hD w1 w1' (part h "parent"), map_inj kept_inj (show p.map Kept.msg = p'.map Kept.msg from part h "partition_by_list"),
      map_inj kept_inj (show k.map Kept.msg = k'.map Kept.msg from part h "cluster_by_list"), show o = o' from map_inj outputs_inj (part h "output_column_list"),
      show q = q' from scan_only hR w2 w2' (part h "query")]
  · obtain ⟨n, os, cs, r⟩ := a; obtain ⟨n', os', cs', r'⟩ := a'
    obtain ⟨w1, er, e, ep, ek, w2⟩ := w
    obtain ⟨w1', er', e', ep', ek', w2'⟩ := w'
    obtain ⟨x, t, sec, vt, rc⟩ := u; obtain ⟨x', t', sec', vt', rc'⟩ := u'
    have h : Say.createView R (n, os, cs, o, (x, t, sec, vt, rc), q) = Say.createView R (n', os', cs', o', (x', t', sec', vt', rc'), q') := part h "parent"
    rw [show r = r' from (show r = _ from er).trans (show r' = _ from er').symm, e, e', ep, ep', ek, ek', created_inj n n' (part h "parent"), map_inj option_inj (show os.map option = os'.map option from part h "option_list"),
      show cs = cs' from columns_only hD w1 w1' (part h "column_definition_list"), show o = o' from map_inj outputs_inj (part h "output_column_list"), show x = x' from part h "has_explicit_columns",
      show q = q' from scan_only hR w2 w2' (part h "query"), show t = t' from part h "sql", show sec = sec' from part h "sql_security", show vt = vt' from part h "is_value_table", show rc = rc' from part h "recursive"]

end

/-- 題名: 解析器の 1 つの答えは、スクリプトの文を 1 つだけ言う

**答えの言わない部分が、読み取りの定義の作るものなら、文の写しは答えから 1 つに決まる。** 例えば、`INSERT … SELECT ARRAY_AGG(a ORDER BY b)` の答えが言うのに、並べ替えの式が `c` を読む写しは無い。

変数:
* `D` — 既定の値の写しと、その意味の組。写しごとに意味を 1 つに決める
* `r`、`r'` — 同じ答えの言う 2 つの写し -/
theorem raw_unique {R : List Rewrite} (hR : ∀ r, r ∈ R) {vol : Option (Fn → Bool)} {D : Kept → Default → Prop} (hD : ∀ k d d', D k d → D k d' → d = d') {r r' : RawStmt} (w : r.Written vol D)
    (w' : r'.Written vol D) (h : Say.raw R r = Say.raw R r') : r = r' := by
  replace h := any_inj.1 (part h "resolved_statement")
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | _ | (_ | _ | _) | (_ | _) | (⟨_ | _ | _, _⟩ | _ | _ | _) <;>
    rcases r' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | _ | (_ | _ | _) | (_ | _) | (⟨_ | _ | _, _⟩ | _ | _ | _) <;>
    simp only [Say.rawNode, Say.alterAside, reduceIte, Bool.false_eq_true, any_inj, String.reduceEq, false_and, true_and] at h <;>
    try first
      | exact absurd h (createStored_ne (by decide) (by decide))
      | exact absurd h.symm (createStored_ne (by decide) (by decide))
      | exact absurd h createStored_files
      | exact absurd h.symm createStored_files
  · rename_i s s'
    refine congrArg _ ?_
    obtain ⟨o, q, _⟩ := s; obtain ⟨o', q', _⟩ := s'
    obtain ⟨rfl, w⟩ := w; obtain ⟨rfl, w'⟩ := w'
    rw [show o = o' from map_inj outputs_inj (part h "output_column_list"), show q = q' from scan_only hR w w' (part h "query")]
  · rename_i t m c q o r a t' m' c' q' o' r' a'
    rw [Say.target_only w.1 w'.1 (part h "table_scan"), show m = m' from part h "insert_mode", map_inj col_inj (show c.map col = c'.map col from part h "insert_column_list"),
      opt_only (P := Scan.Said vol) (fun x hx y hy => scan_only hR (w.2.1 x hx) hy) w'.2.1 (part h "query"), map_inj col_inj (show o.map col = o'.map col from part h "query_output_column_list"),
      map_only (P := fun r => ∀ v ∈ r, RawValue.Said vol v) (fun x hx y hy => newRow_only hR (w.2.2 x hx) hy) w'.2.2 (part h "row_list"), show a = a' from part h "column_access_list"]
  · rename_i t a c i f t' a' c' i' f'
    rw [Say.target_only w.1 w'.1 (part h "table_scan"), show a = a' from part h "column_access_list", expr_only hR w.2.1 w'.2.1 (part h "where_expr"),
      map_only (P := fun i => i.1.Said vol ∧ RawValue.Said vol i.2) (fun x hx y hy => item_only hR (w.2.2.1 x hx) hy) w'.2.2.1 (part h "update_item_list"),
      opt_only (P := Scan.Said vol) (fun x hx y hy => scan_only hR (w.2.2.2 x hx) hy) w'.2.2.2 (part h "from_scan")]
  · rename_i t a c t' a' c'
    rw [Say.target_only w.1 w'.1 (part h "table_scan"), show a = a' from part h "column_access_list", expr_only hR w.2 w'.2 (part h "where_expr")]
  · rename_i t a s o c t' a' s' o' c'
    rw [Say.target_only w.1 w'.1 (part h "table_scan"), show a = a' from part h "column_access_list", scan_only hR w.2.1 w'.2.1 (part h "from_scan"), expr_only hR w.2.2.1 w'.2.2.1 (part h "merge_expr"),
      map_only (P := RawClause.Said vol) (fun x hx y hy => clause_only hR (w.2.2.2 x hx) hy) w'.2.2.2 (part h "when_clause_list")]
  · rw [Say.target_only w w' (part h "table_scan")]
  · rw [createStored_only hR hD w w' h]
  · rw [createFunction_inj _ _ h]
  · rename_i o q p m o' q' p' m'
    rw [show o = o' from part h "object_type", show q = q' from part h "is_if_exists", show p = p' from part h "name_path", show m = m' from part h "drop_mode"]
  · rename_i e d e' d'
    rw [expr_only hR w w' (part h "expression"), show d = d' from part h "description"]
  · rename_i r g r' g'
    cases r <;> cases r' <;> simp only [reduceIte, Bool.false_eq_true, any_inj, String.reduceEq, false_and, true_and] at h <;> rw [grant_inj g g' (part h "parent")]
  · rw [alter_only hD w w' (part h "parent")]
  · rw [alter_only hD w w' (part h "parent")]
  · rename_i p o q p' o' q'
    rw [show p = p' from part h "name_path", map_inj option_inj (show o.map option = o'.map option from part h "option_list"), show q = q' from part h "is_if_exists"]
  · rw [kept_inj _ _ h]
  · rw [kept_inj _ _ h]
  · rw [kept_inj _ _ h]
  · rw [createFiles_only hD w w' h]
  · rw [createModel_only hR w w' h]
  · rw [alter_only hD w w' (part h "parent")]
  · rw [alter_only hD w w' (part h "parent")]
  · rw [alter_only hD w w' (part h "parent")]
  · rw [createSchema_inj _ _ h]
  · rename_i c c'
    obtain ⟨p, k, o⟩ := c; obtain ⟨p', k', o'⟩ := c'
    rw [show p = p' from part h "model_name_path", omap_inj kept_inj (show k.map Kept.msg = k'.map Kept.msg from part h "connection_list"), map_inj option_inj (show o.map option = o'.map option from part h "option_list")]
  · rename_i c c'
    obtain ⟨k, o, c, u, q⟩ := c; obtain ⟨k', o', c', u', q'⟩ := c'
    rw [omap_inj kept_inj (show k.map Kept.msg = k'.map Kept.msg from part h "connection_list"), map_inj option_inj (show o.map option = o'.map option from part h "option_list"),
      show c = c' from map_inj outputs_inj (part h "output_column_list"), show u = u' from part h "is_value_table", show q = q' from scan_only hR w w' (part h "query")]

/-- 題名: 読めたスクリプトの文の写しでは、答えの言わない部分が、どれも、読み取りの定義がほかの部分から作るものである

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ文
* `joined` — ソースの行に値を足す変数のテーブル -/
theorem raw_as_written {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r : RawStmt} {joined : List (Col × String)} (h : it.raw env s m = .ok (r, joined)) :
    r.Written (it.readAs env s m).varies (DefaultRead ((rules (it.readAs env s m) Proto.maxDepth).1.comp (againExprRule (it.readAs env s m).varies))) := by
  obtain ⟨r', h1, h2⟩ := map_ok.1 (withReasons_ok.1 h).2
  cases h2
  exact rawRule_gives _ _ _ h1

/-- 題名: スクリプトの文を読めたなら、答えの言う文の写しは、読んだもののほかに無い

**Default values.** They occur in CREATE TABLE, CREATE EXTERNAL TABLE and ALTER only; for every other statement `RawStmt.Written` does not mention `D`. The answer says the copy of a default value; what the copy means is said by `D`, and `w` and `w'` ask it of both.

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it` — 文
* `m` — 解析器の答え
* `r` — 読んだ文
* `joined` — ソースの行に値を足す変数のテーブル
* `D` — 既定の値の写しと、その意味の組。写しごとに意味を 1 つに決める
* `q` — 答えの言う文 -/
theorem raw_only {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {r q : RawStmt} {joined : List (Col × String)} {D : Kept → Default → Prop} (h : it.raw env s m = .ok (r, joined))
    (hD : ∀ k d d', D k d → D k d' → d = d') (w : r.Written (it.readAs env s m).varies D) (hq : eraseMsg (s.readable it.kind.assigns it.kind.takesFields (unplaced (s.placed it.sql m))).1 = Say.raw leftOut.rewrites q)
    (w' : q.Written (it.readAs env s m).varies D) : q = r :=
  raw_unique leftOut_rewrites hD w' w (hq.symm.trans (raw_says h))

end Flowtract.GoogleSql.Tree

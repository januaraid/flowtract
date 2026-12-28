import Flowtract.GoogleSql.Tree.Say.Unique
import Flowtract.GoogleSql.Tree.Say.Read

/-!
# Flowtract.GoogleSql.Tree.Say.Reads — every query that is read is one whose added parts are as defined

The other half of `Say.Unique`: `Stmt.Written` holds of what the reader reads. So the tree a query is read as is the only one of its kind that the answer says (`read_only`).
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)

/-- 意味: 規則が受け入れた入力の結果が、どれも `P` を満たすこと。 -/
def Rule.Gives {α β : Type} [Erase α] [Erase β] (r : Rule α β) (P : β → Prop) : Prop := ∀ a b, r.parse a = .ok b → P b

/-- 意味: 項目の規則についての、同じもの。 -/
def FRule.Gives {t : String} {β : Type} [Erase β] (f : FRule t β) (P : β → Prop) : Prop := ∀ fs b rest, f.parse fs = (.ok b, rest) → P b

section
variable {α β γ : Type} [Erase α] [Erase β] [Erase γ] {t : String} {P : β → Prop} {Q : γ → Prop}

theorem Rule.gives (r : Rule α β) : r.Gives fun _ => True := fun _ _ _ => trivial
theorem FRule.gives (f : FRule t β) : f.Gives fun _ => True := fun _ _ _ _ => trivial

/-- After a rule that puts parts together. -/
theorem comp_gives {f : Rule α β} {g : Rule β γ} (hf : f.Gives P) (h : ∀ b c, P b → g.parse b = .ok c → Q c) : (f.comp g).Gives Q := fun a c hp => by
  obtain ⟨b, h1, h2⟩ := bind_ok.mp hp
  exact h b c (hf a b h1) h2

theorem check_gives {f : Rule α β} {p : β → List ReadRefusal} (hf : f.Gives P) : (f.comp (Rule.check p)).Gives fun b => P b ∧ p b = [] :=
  comp_gives hf fun b c hb h => by obtain ⟨h1, h2⟩ := withReasons_ok.mp h; cases h2; exact ⟨hb, h1⟩

theorem and_gives {f : FRule t β} {g : FRule t γ} (hf : f.Gives P) (hg : g.Gives Q) : (f.and g).Gives fun p => P p.1 ∧ Q p.2 := fun fs p rest h => by
  simp only [FRule.and, Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h1, h2⟩ := both_ok.mp h
  exact ⟨hf fs p.1 _ (Prod.ext h1 rfl), hg _ p.2 _ (Prod.ext h2 rfl)⟩

theorem andThen_gives {f : FRule t β} {g : Rule β γ} (hg : g.Gives Q) : (f.andThen g).Gives Q := fun fs c rest h => by
  simp only [FRule.andThen, Prod.mk.injEq] at h
  obtain ⟨b, _, h2⟩ := bind_ok.mp h.1
  exact hg b c h2

theorem list_gives {f : Rule α β} (hf : f.Gives P) : (Rule.list f).Gives fun bs => ∀ b ∈ bs, P b := by
  intro as
  induction as with
  | nil => intro bs h; cases Except.ok.inj h; simp
  | cons a as ih =>
    intro bs h
    obtain ⟨⟨b, bs'⟩, hb, rfl⟩ := map_ok.mp h
    obtain ⟨h1, h2⟩ := both_ok.mp hb
    exact List.forall_mem_cons.2 ⟨hf a b h1, ih bs' h2⟩

theorem opt_gives {f : Rule α β} (hf : f.Gives P) : (Rule.opt f).Gives fun o => ∀ b, o = some b → P b := by
  intro o p h
  cases o with
  | none => cases Except.ok.inj h; nofun
  | some a =>
    obtain ⟨b, h1, rfl⟩ := map_ok.mp h
    rintro _ ⟨⟩
    exact hf a b h1

theorem message_gives {f : FRule t β} {hp : Analyzer.placed t f.names = true} (hf : f.Gives P) : (message t f hp).Gives P := by
  intro m b h
  simp only [message] at h
  split at h
  · cases h
  · obtain ⟨_, h⟩ := withReasons_ok.mp h
    split at h
    · cases h
    · rename_i b' rest hp
      obtain ⟨_, h⟩ := withReasons_ok.mp h
      cases Except.ok.inj h
      exact hf _ b rest hp

theorem inner_gives {f : String} {r : Rule Msg β} (hr : r.Gives P) : ((vMsg t f).comp r).Gives P := comp_gives (Rule.gives _) fun b c _ h => hr b c h
theorem fMsg_gives {f : String} {r : Rule Msg β} {nd} (hr : r.Gives P) : (fMsg t f r nd).Gives P := andThen_gives (inner_gives hr)
theorem fMsg?_gives {f : String} {r : Rule Msg β} {nd} (hr : r.Gives P) : (fMsg? t f r nd).Gives fun o => ∀ b, o = some b → P b := andThen_gives (opt_gives (inner_gives hr))
theorem fMsgs_gives {f : String} {r : Rule Msg β} {nd} (hr : r.Gives P) : (fMsgs t f r nd).Gives fun bs => ∀ b ∈ bs, P b := andThen_gives (list_gives (inner_gives hr))

/-- What a choice gives is given by the rule of one of its kinds, and is of that kind. -/
theorem choice_gives [Plain β] {arms : List (Arm β)} {tag : β → String} {inner : Msg → List ReadRefusal} {nd} (h : ∀ a ∈ arms, ∀ x b, a.rule.parse x = .ok b → tag b = a.name → P b) :
    (choice t arms tag inner nd).Gives P := by
  intro m b hp
  obtain ⟨⟨n, x⟩, _, hp⟩ := bind_ok.mp hp
  simp only at hp
  split at hp
  · cases hp
  · rename_i arm hf
    obtain ⟨b', hb, hp⟩ := bind_ok.mp hp
    split at hp
    · rename_i htag
      cases Except.ok.inj hp
      have hn : arm.name = n := by simpa using List.find?_some hf
      exact h arm (List.mem_of_find?_eq_some hf) x b hb (htag.trans hn.symm)
    · cases hp

theorem oneArm_gives [Plain β] {n : String} {r : Rule Msg β} {nd} (hr : r.Gives P) : (oneArm t n r nd).Gives P :=
  choice_gives fun a ha x b hp _ => by cases List.mem_singleton.1 ha; exact hr x b hp

theorem arm_gives [Plain β] [Plain γ] {n : String} {r : Rule Msg γ} {mk : γ → β} {un : β → Option γ} {hu} (hr : r.Gives Q) {x : Msg} {b : β}
    (h : (arm n r mk un hu).rule.parse x = .ok b) : ∃ c, b = mk c ∧ Q c := by
  obtain ⟨c, hc, rfl⟩ := map_ok.mp h
  exact ⟨c, rfl, hr x c hc⟩

theorem armIf_gives [Plain β] [Plain γ] {n : String} {r : Rule Msg γ} {mk : γ → V β} {un : β → Option γ} {hu} (hr : r.Gives Q) {x : Msg} {b : β}
    (h : (armIf n r mk un hu).rule.parse x = .ok b) : ∃ c, mk c = .ok b ∧ Q c := by
  obtain ⟨c, hc, hb⟩ := bind_ok.mp h
  exact ⟨c, hb, hr x c hc⟩
end

/-! ## Constants, heads, calls -/

theorem encodedFields_apart : ∀ f ∈ encodedFields.map (·.1), f ∉ Say.valueFields := by decide

mutual
/-- A value that fits its type is not kept as written where a kind of its own exists. -/
theorem lit_written : ∀ (t : Ty) (l : Lit), l.fits t = true → l.Written
  | .simple _, .encoded e, h => by
    simp only [Lit.fits, beq_iff_eq] at h
    simp only [Lit.Written]
    obtain ⟨a, b, he, _⟩ := List.lookup_eq_some_iff.1 h
    exact encodedFields_apart e.field (by rw [he]; simp)
  | .range t, .range a b, h => by
    simp only [Lit.fits, Bool.and_eq_true] at h
    simp only [Lit.Written]
    exact ⟨lit_written t a h.1, lit_written t b h.2⟩
  | .array t, .array ls, h => by simp only [Lit.fits] at h; simp only [Lit.Written]; exact all_written t ls h
  | .struct fs, .struct ls, h => by simp only [Lit.fits] at h; simp only [Lit.Written]; exact fields_written fs ls h
  | .array _, .encoded _, h | .struct _, .encoded _, h | .enum _ _, .encoded _, h | .range _, .encoded _, h => by simp [Lit.fits] at h
  | .simple _, .range _ _, h | .array _, .range _ _, h | .struct _, .range _ _, h | .enum _ _, .range _ _, h => by simp [Lit.fits] at h
  | .simple _, .array _, h | .struct _, .array _, h | .enum _ _, .array _, h | .range _, .array _, h => by simp [Lit.fits] at h
  | .simple _, .struct _, h | .array _, .struct _, h | .enum _ _, .struct _, h | .range _, .struct _, h => by simp [Lit.fits] at h
  | _, .null, _ | _, .int _, _ | _, .bool _, _ | _, .double _, _ | _, .string _, _ | _, .date _, _ | _, .json _, _ | _, .enum _, _ => by simp only [Lit.Written]
theorem all_written : ∀ (t : Ty) (ls : List Lit), Lit.allFit t ls = true → Say.LitsWritten ls
  | _, [], _ => trivial
  | t, l :: ls, h => by simp only [Lit.allFit, Bool.and_eq_true] at h; exact ⟨lit_written t l h.1, all_written t ls h.2⟩
theorem fields_written : ∀ (fs : List (String × Ty)) (ls : List Lit), Lit.fieldsFit fs ls = true → Say.LitsWritten ls
  | _, [], _ => trivial
  | [], _ :: _, h => by simp [Lit.fieldsFit] at h
  | (_, t) :: fs, l :: ls, h => by simp only [Lit.fieldsFit, Bool.and_eq_true] at h; exact ⟨lit_written t l h.1, fields_written fs ls h.2⟩
end

theorem literalRule_gives (env : Env) : (literalRule env).Gives fun d => d.2.1.Written := comp_gives (Rule.gives _) fun ⟨t, ⟨t', _, l⟩, e, f⟩ c _ h => by
  dsimp only [Rule.build] at h
  split at h
  · rename_i hc; cases h; exact lit_written _ _ hc.2
  · cases h

theorem headRule_gives : headRule.Gives Head.Written := comp_gives (Rule.gives _) fun ⟨c, o, s⟩ h _ hp => by
  dsimp only [Rule.build] at hp
  split at hp
  · cases hp; exact .inl rfl
  · rename_i hs
    split at hp
    · cases hp; exact .inr ⟨s, hs, rfl⟩
    · cases hp

section
variable {env : Env} {e : Rule Msg Expr} {s : Rule Msg Scan} (he : e.Gives Expr.Written) (hs : s.Gives Scan.Written)

theorem unpivotLabel_gives : (unpivotLabel env).Gives fun l => l.Written ∧ exprTag l = "resolved_literal_node" :=
  comp_gives (literalRule_gives env) fun ⟨t, l, x, f⟩ b hl h => by cases h; exact ⟨.lit hl, rfl⟩

theorem pivotValue_gives : (pivotValue env).Gives Expr.Written := oneArm_gives (comp_gives (literalRule_gives env) fun ⟨t, l, x, f⟩ b hl h => by cases h; exact .lit hl)

theorem computed_gives {β : Type} [Erase β] [Plain β] {type : β → Ty} {r : Rule Msg β} {P : β → Prop} (hr : r.Gives P) : (computed type r).Gives fun p => P p.2 :=
  comp_gives (message_gives (and_gives (FRule.gives _) (fMsg_gives hr))) fun b c hb h => by obtain ⟨_, h2⟩ := withReasons_ok.mp h; cases h2; exact hb.2

theorem computedCall_gives {β : Type} [Erase β] [Plain β] {type : β → Ty} {r : Rule Msg β} {P : β → Prop} (hr : r.Gives P) : (computedCall type r).Gives fun p => P p.2 :=
  oneArm_gives (oneArm_gives (computed_gives hr))

include he

theorem callBase_gives (k : CallKind) : (callBase env k e).Gives fun d => ∀ a ∈ d.2.2, a.Written :=
  comp_gives (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (fMsgs_gives he) (FRule.gives _))))) fun ⟨t, ⟨n, s⟩, as, m⟩ c hb h => by
    simp only [Rule.build, callOf] at h
    split at h
    · cases h
    · split at h
      · cases h; exact hb.2.2.1
      · split at h
        · cases h; exact hb.2.2.1
        · cases h

theorem nonScalarBase_gives (k : CallKind) : (nonScalarBase env k e).Gives fun d => ∀ a ∈ d.1.2.2, a.Written :=
  comp_gives (message_gives (and_gives (fMsg_gives (callBase_gives he k)) (FRule.gives _))) fun b c hb h => by obtain ⟨_, h2⟩ := withReasons_ok.mp h; cases h2; exact hb.1

omit he in
theorem values_written {f : Fn} {t : Ty} {as vs : List Expr} (h : Agg.values f t as = some vs) (ha : ∀ a ∈ as, a.Written) : ∀ a ∈ vs, a.Written := by
  have e := Agg.written_values h
  intro a m
  refine ha a ?_
  rw [← e]; unfold Agg.written; split
  · exact List.mem_append_left _ m
  · exact m

theorem aggRule_gives : (aggRule env e).Gives Agg.Written := by
  unfold aggRule nonScalar
  refine oneArm_gives (oneArm_gives (oneArm_gives (comp_gives (message_gives (and_gives (fMsg_gives (nonScalarBase_gives he .aggregate))
    (and_gives (fMsg?_gives (r := havingRule e) (message_gives (and_gives (FRule.gives _) (fMsg_gives he)))) (and_gives (FRule.gives _) (and_gives (fMsg?_gives he) (FRule.gives _)))))) ?_)))
  rintro ⟨⟨⟨f, t, as⟩, d, n⟩, h, o, l, _⟩ b ⟨ha, hh, _, hl, _⟩ hb
  dsimp only [Rule.build] at hb
  split at hb
  · rename_i vs hv
    have hw := values_written hv ha
    split at hb
    · rename_i g ws i hr
      cases hb
      unfold Agg.byRead at hr
      split at hr
      · rename_i k hk
        split at hr
        · rename_i x y
          split at hr
          · rename_i hs
            cases hr
            refine .extreme rfl hs ?_ (hw _ (.head _)) (hw _ (.tail _ (.head _))) hl
            dsimp only [byKind] at hk
            split at hk
            · cases hk; exact .inl rfl
            · split at hk
              · cases hk; exact .inr rfl
              · cases hk
          · cases hr
        · cases hr
      · rename_i hk
        split at hr
        · cases hr
        · rename_i hn
          cases hr
          exact .mk hk hn hw (fun y hy => (hh y hy).2) hl
    · cases hb
  · cases hb

theorem boundRule_gives : (boundRule e).Gives Bound.Written :=
  comp_gives (message_gives (and_gives (FRule.gives _) (fMsg?_gives he))) fun ⟨k, o⟩ b hb h => by cases h; exact .mk hb.2

theorem winRule_gives : (winRule env e).Gives Win.Written := by
  unfold winRule nonScalar
  refine oneArm_gives (oneArm_gives (oneArm_gives (comp_gives (message_gives (and_gives (fMsg_gives (nonScalarBase_gives he .window))
    (fMsg?_gives (message_gives (and_gives (FRule.gives _) (and_gives (fMsg_gives (boundRule_gives he)) (fMsg_gives (boundRule_gives he)))))))) ?_)))
  rintro ⟨⟨⟨f, t, as⟩, d, n⟩, w⟩ b ⟨ha, hw⟩ hb
  dsimp only [Rule.build] at hb
  split at hb
  · rename_i vs hv
    cases hb
    exact .mk (values_written hv ha) (fun x hx => (hw x hx).2.1) fun x hx => (hw x hx).2.2
  · cases hb

theorem groupRule_gives : (groupRule env e).Gives WinGroup.Written :=
  comp_gives (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (fMsgs_gives (computedCall_gives (winRule_gives he)))))) fun ⟨p, o, f⟩ b hb h => by cases h; exact .mk hb.2.2

include hs

theorem tvfArg_gives : (tvfArg e s).Gives TvfArg.Written :=
  comp_gives (message_gives (and_gives (fMsg?_gives he) (and_gives (fMsg?_gives hs) (FRule.gives _)))) fun d a hb h => by
    simp only [Rule.build] at h
    unfold tvfArgOf at h
    split at h
    · cases h; exact .scalar (hb.1 _ rfl)
    · cases h; exact .relation (hb.2.1 _ rfl)
    · cases h; exact .model
    · cases h

theorem exprArms_gives : ∀ a ∈ exprArms env e s, ∀ x b, a.rule.parse x = .ok b → exprTag b = a.name → b.Written := by
  unfold exprArms
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x b hp ht
  · obtain ⟨⟨t, l, x, f⟩, rfl, h⟩ := arm_gives (literalRule_gives env) hp; exact .lit h
  · obtain ⟨⟨c, o⟩, rfl, _⟩ := arm_gives (Rule.gives _) hp; exact .col
  · obtain ⟨⟨f, t, as⟩, rfl, h⟩ := arm_gives (Q := fun d => ∀ a ∈ d.2.2, a.Written) (oneArm_gives (comp_gives (message_gives (and_gives (fMsg_gives (callBase_gives he .scalar)) (FRule.gives _)))
      fun b c hb h => by cases h; exact hb.1)) hp
    exact .call ht h
  · obtain ⟨c, rfl, h⟩ := arm_gives (Q := Expr.Written) (comp_gives (message_gives (and_gives (FRule.gives _) (and_gives (fMsg_gives he) (and_gives (FRule.gives _)
      (and_gives (fMsg?_gives he) (and_gives (fMsg?_gives he) (FRule.gives _))))))) fun ⟨t, a, s, f, z, n⟩ c hb h => .cast h hb.2.1 hb.2.2.2.1 hb.2.2.2.2.1) hp
    exact h
  · obtain ⟨⟨t, a, n⟩, rfl, h⟩ := arm_gives (message_gives (and_gives (FRule.gives _) (and_gives (fMsg_gives he) (FRule.gives _)))) hp; exact .json h.2.1
  · obtain ⟨⟨t, as⟩, rfl, h⟩ := arm_gives (message_gives (and_gives (FRule.gives _) (fMsgs_gives he))) hp; exact .makeStruct h.2
  · obtain ⟨⟨t, a, i, _⟩, rfl, h⟩ := arm_gives (message_gives (and_gives (FRule.gives _) (and_gives (fMsg_gives he) (FRule.gives _)))) hp; exact .getField h.2.1
  · obtain ⟨⟨t, vs, a⟩, rfl, h⟩ := arm_gives (message_gives (and_gives (FRule.gives _) (and_gives (fMsgs_gives (computed_gives he)) (fMsg_gives he)))) hp; exact .withExpr h.2.1 h.2.2
  · obtain ⟨⟨t, k, ps, i, _, q⟩, rfl, h⟩ := arm_gives (message_gives (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (FRule.gives _) (and_gives (fMsg?_gives he)
      (and_gives (FRule.gives _) (fMsg_gives hs))))))) hp
    exact .subquery h.2.2.2.1 h.2.2.2.2.2

theorem scanArms_gives : ∀ a ∈ scanArms env e s, ∀ x b, a.rule.parse x = .ok b → b.Written := by
  have hd := @headRule_gives
  have h0 := fun {t β} [Erase β] (f : FRule t β) => FRule.gives f
  unfold scanArms
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x b hp
  · obtain ⟨h, rfl, hh⟩ := arm_gives (message_gives (fMsg_gives hd)) hp; exact .singleRow hh
  · obtain ⟨⟨h, n, v, is, a, _, _⟩, hb, hh, _, hv, _⟩ := armIf_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (h0 _) (and_gives (fMsg?_gives he) (h0 _))))) hp
    cases v with
    | none =>
      unfold timed at hb
      dsimp only at hb
      split at hb
      · cases hb
      rename_i hn
      split at hb <;> cases hb
      exact .table hh (Decidable.not_not.1 hn)
    | some v =>
      unfold timed at hb
      dsimp only at hb
      split at hb
      · cases hb
      rename_i hn
      split at hb <;> cases hb
      exact .version hh (Decidable.not_not.1 hn) (hv _ rfl)
  · obtain ⟨⟨h, i, p⟩, rfl, hh, hi, hp⟩ := arm_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (fMsg_gives hs) (fMsg_gives he)))) hp; exact .filter hh hi hp
  · obtain ⟨⟨h, c, i⟩, rfl, hh, hc, hi⟩ := arm_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (fMsgs_gives (computed_gives he)) (fMsg_gives hs)))) hp; exact .project hh hc hi
  · obtain ⟨⟨h, k, l, r, o, u, _⟩, rfl, hh, _, hl, hr, ho, _⟩ := arm_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (h0 _) (and_gives (fMsg_gives hs) (and_gives (fMsg_gives hs)
      (and_gives (fMsg?_gives he) (h0 _))))))) hp
    exact .join hh hl hr ho
  · obtain ⟨⟨h, i, k, a, g, c⟩, rfl, ⟨hh, hi, hk, ha, _⟩, hg⟩ := arm_gives (oneArm_gives (message_gives (fMsg_gives (check_gives (message_gives (and_gives (fMsg_gives hd)
      (and_gives (fMsg_gives hs) (and_gives (fMsgs_gives (computed_gives he)) (and_gives (fMsgs_gives (computedCall_gives (aggRule_gives he))) (h0 _)))))))))) hp
    dsimp only at hg ⊢
    split
    · rename_i e0
      simp only [Bool.and_eq_true, List.isEmpty_iff] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact .aggregate hh hg hi hk ha
    · rename_i e0
      exact .grouping hh (by simpa [List.isEmpty_iff] using e0) hg hi hk ha
  · obtain ⟨⟨h, i, g⟩, rfl, ⟨hh, hi, hg⟩, ha⟩ := arm_gives (check_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (fMsg_gives hs) (fMsgs_gives (groupRule_gives he)))))) hp
    exact .analytic hh (apartReasons_none ha) hi hg
  · obtain ⟨⟨h, k, is, m, p⟩, hb, _, _, hi, _⟩ := armIf_gives (message_gives (and_gives (h0 _) (and_gives (h0 _) (and_gives (fMsgs_gives (message_gives (and_gives (fMsg_gives hs) (h0 _))))
      (h0 _))))) hp
    unfold matched at hb
    dsimp only at hb
    split at hb
    · cases hb
    rename_i hn
    split at hb <;> cases hb
    rename_i ha; exact .setOp (Decidable.not_not.1 hn) (Bool.not_eq_false _ ▸ ha) fun i m => (hi i m).1
  · obtain ⟨⟨h, i, as, es, o, j, b⟩, rfl, hh, hi, ha, _, _, hj, _⟩ := arm_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (fMsg?_gives hs) (and_gives (fMsgs_gives he)
      (and_gives (h0 _) (and_gives (h0 _) (and_gives (fMsg?_gives he) (h0 _)))))))) hp
    exact .array hh hi ha hj
  · obtain ⟨⟨h, es, q, r⟩, hb, _, hq, hs, _⟩ := armIf_gives (message_gives (and_gives (h0 _) (and_gives (fMsgs_gives (message_gives (and_gives (h0 _) (fMsg_gives hs))))
      (and_gives (fMsg_gives hs) (h0 _))))) hp
    unfold withQueries at hb
    dsimp only at hb
    split at hb <;> cases hb
    rename_i hn; exact .withs (Decidable.not_not.1 hn) (fun x m => (hq x m).2) hs
  · obtain ⟨⟨h, n⟩, rfl, hh, _⟩ := arm_gives (message_gives (and_gives (fMsg_gives hd) (h0 _))) hp; exact .withRef hh
  · obtain ⟨⟨h, k, ⟨a, as⟩, ⟨c, cs⟩⟩, hb, hh, _, h1, h2⟩ := armIf_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (h0 _) (and_gives
      (fMsg_gives (message_gives (and_gives (fMsg_gives hs) (h0 _)))) (fMsg_gives (message_gives (and_gives (fMsg_gives hs) (h0 _)))))))) hp
    unfold recursiveOf at hb
    dsimp only at hb
    split at hb <;> cases hb
    exact .recursive hh h1.1 h2.1
  · obtain ⟨h, rfl, hh⟩ := arm_gives (message_gives (fMsg_gives hd)) hp; exact .recursiveRef hh
  · obtain ⟨⟨h, n, ⟨r, o, _⟩, as, is, a, g⟩, rfl, ⟨hh, _, _, ha, _⟩, _⟩ := arm_gives (check_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (h0 _) (and_gives (h0 _)
      (and_gives (fMsgs_gives (tvfArg_gives he hs)) (h0 _))))))) hp
    exact .tvf hh ha
  · obtain ⟨⟨h, i, k, a, t, vs, cs, _⟩, rfl, ⟨hh, hi, hk, ha, ht, hv, _⟩, hp⟩ := arm_gives (check_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (fMsg_gives hs)
      (and_gives (fMsgs_gives (computed_gives he)) (and_gives (fMsgs_gives (aggRule_gives he)) (and_gives (fMsg_gives he) (and_gives (fMsgs_gives pivotValue_gives) (h0 _))))))))) hp
    exact .pivot hh (apartReasons_none (List.append_eq_nil_iff.1 hp).2) hi hk ha ht hv
  · obtain ⟨⟨h, i, vs, c, ls, as, ps, n⟩, rfl, ⟨hh, hi, _, _, hl, _, hp, _⟩, _⟩ := arm_gives (check_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (fMsg_gives hs)
      (and_gives (h0 _) (and_gives (h0 _) (and_gives (fMsgs_gives unpivotLabel_gives) (and_gives (h0 _) (and_gives (fMsgs_gives (computed_gives he)) (h0 _)))))))))) hp
    exact .unpivot hh hi (fun l m => (hl l m).1) (fun l m => (hl l m).2) hp
  · obtain ⟨⟨h, i, m, z, u⟩, rfl, hh, hi, _, hz, _⟩ := arm_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (fMsg_gives hs) (and_gives (h0 _) (and_gives (fMsg_gives he) (h0 _)))))) hp
    exact .sample hh hi hz
  · obtain ⟨⟨h, i, o⟩, rfl, hh, hi, _⟩ := arm_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (fMsg_gives hs) (h0 _)))) hp; exact .orderBy hh hi
  · obtain ⟨⟨h, i, l, o⟩, rfl, hh, hi, hl, ho⟩ := arm_gives (message_gives (and_gives (fMsg_gives hd) (and_gives (fMsg_gives hs) (and_gives (fMsg?_gives he) (fMsg?_gives he))))) hp
    exact .limit hh hi hl ho
end

/-! ## Every depth -/

/-- 題名: 読んだ式と走査では、どの深さの入れ子でも、読み取りが付け加えた部分が、どれも定義どおりのものである

変数:
* `env` — 読み取りが木の外に尋ねること
* `n` — 入れ子の深さの残り -/
theorem rules_give (env : Env) (n : Nat) : (rules env n).1.Gives Expr.Written ∧ (rules env n).2.Gives Scan.Written := by
  induction n with
  | zero =>
    have h := rules_zero env
    generalize rules env 0 = r at h ⊢
    subst h
    exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | succ n ih =>
    have h := rules_succ env n
    generalize rules env (n + 1) = r at h ⊢
    subst h
    exact ⟨choice_gives (nd := by decide) (exprArms_gives ih.1 ih.2), choice_gives (nd := by decide) fun a m x b h _ => scanArms_gives ih.1 ih.2 a m x b h⟩

theorem answerRule_gives (env : Env) : (answerRule env).Gives (Stmt.Written env.varies) := by
  have hs := (rules_give env Proto.maxDepth).2
  unfold answerRule
  generalize rules env Proto.maxDepth = r at hs ⊢
  refine message_gives (fMsg_gives (choice_gives fun a ha x b hp _ => ?_))
  cases List.mem_singleton.1 ha
  refine comp_gives (P := fun d => ∃ t, Scan.Written t ∧ d.2.2 = t.finished env.varies) (message_gives fun fs d rest h => ?_) (fun ⟨o, u, q⟩ c hb h => ?_) x b hp
  · refine (and_gives (FRule.gives _) (and_gives (FRule.gives _) (fMsg_gives (P := fun q => ∃ t, Scan.Written t ∧ q = t.finished env.varies) (comp_gives hs fun t q ht h => ?_))) fs d rest h).2.2
    refine ⟨t, ht, ?_⟩
    revert h
    cases env.varies <;> intro h <;> cases h <;> rfl
  · cases h; exact ⟨rfl, hb⟩

/-- 題名: 読んだ問い合わせでは、読み取りが付け加えた部分が、どれも、定義がほかの部分から作るものである

**添えた本体、`ORDER BY` のキーの式、書式や桁の付いた `CAST` の内側の型は、答えの言う部分から定義どおりに作られていて、グループ化の走査は、どれも読み取りの検査を通っている。**

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木 -/
theorem read_as_written {env : Env} {sql : String} {m : Msg} {s : Stmt} (h : read env sql m = .ok s) : s.Written env.varies :=
  answerRule_gives env _ s (completed_ok.1 (withReasons_ok.1 h).2)

/-- 題名: 解析器の答えを問い合わせとして読めたなら、答えの言う問い合わせは、読んだ木のほかに無い

**どの部分も答えが言うか定義どおりに作られている問い合わせは、1 つの答えに 1 つしか無く、それが読んだ木である。**

変数:
* `env` — 読み取りが木の外に尋ねること
* `sql` — 解析した文
* `m` — 解析器の答え
* `s` — 読んだ木
* `q` — 答えの言う問い合わせ -/
theorem read_only {env : Env} {sql : String} {m : Msg} {s q : Stmt} (h : read env sql m = .ok s) (hq : Says leftOut m q) (w : q.Written env.varies) : q = s :=
  says_unique hq (read_says h) w (read_as_written h)

end Flowtract.GoogleSql.Tree

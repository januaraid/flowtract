import Flowtract.GoogleSql.Tree.Say.Tree

/-!
# Flowtract.GoogleSql.Tree.Say.Rules — what the parts of a reading rule say

`r.Says s`: whatever the rule `r` accepts is, up to the fields that hold their default, the message `s` makes of the result. The writer of the rule does not occur in this:
`s` is a function of `Tree.Say`, written without the rules. One lemma for every way of building a rule.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg Val)
open Say (node)

/-- 意味: 規則が受け入れた入力は、既定値の項目を除けば、結果から `say` が作るものである。 -/
def Rule.Says {α β : Type} [Erase α] [Erase β] (r : Rule α β) (say : β → α) : Prop :=
  ∀ a b, r.parse a = .ok b → erase a = say (erase b)

/-- 意味: 項目の規則についての、同じもの。読み残した項目は、そのまま後に続く。 -/
def FRule.Says {t : String} {β : Type} [Erase β] (f : FRule t β) (say : β → Fields) : Prop :=
  ∀ fs b rest, f.parse fs = (.ok b, rest) → eraseFields ("googlesql." ++ t) fs = say (erase b) ++ eraseFields ("googlesql." ++ t) rest

section
variable {α β γ : Type} [Erase α] [Erase β] [Erase γ] {t : String}

theorem Rule.Says.of {r : Rule α β} {s s' : β → α} (h : r.Says s) (e : ∀ b, s b = s' b) : r.Says s' :=
  fun a b hp => (h a b hp).trans (e _)

theorem FRule.Says.of {f : FRule t β} {s s' : β → Fields} (h : f.Says s) (e : ∀ b, s b = s' b) : f.Says s' :=
  fun fs b rest hp => (h fs b rest hp).trans (by rw [e])

theorem Rule.says_write (r : Rule α β) : r.Says r.write := r.sound
theorem FRule.says_write (f : FRule t β) : f.Says f.write := f.sound

theorem comp_says {f : Rule α β} {g : Rule β γ} {sf : β → α} {sg : γ → β} (hf : f.Says sf) (hg : g.Says sg) : (f.comp g).Says fun c => sf (sg c) := by
  intro a c h
  obtain ⟨b, h1, h2⟩ := bind_ok.mp h
  rw [hf a b h1, hg b c h2]

/-- After a check nothing else is said. -/
theorem check_says {f : Rule α β} {s : β → α} {p : β → List ReadRefusal} (hf : f.Says s) : (f.comp (Rule.check p)).Says s :=
  comp_says hf (Rule.check p).sound

/-- Parts that are put together say what the whole says. -/
theorem build_says [Plain β] [Plain γ] {f : Rule α β} {s : β → α} {s' : γ → α} {to : β → V γ} {back : γ → β} {hb : ∀ a b, to a = .ok b → back b = a}
    (hf : f.Says s) (h : ∀ b c, to b = .ok c → s b = s' c) : (f.comp (Rule.build to back hb)).Says s' := by
  intro a c hp
  obtain ⟨b, h1, h2⟩ := bind_ok.mp hp
  rw [hf a b h1, Plain.eq b, Plain.eq c, h b c h2]

theorem iso_says [Plain β] [Plain γ] {f : Rule α β} {s : β → α} {s' : γ → α} {to : β → γ} {back : γ → β} {hb : ∀ a, back (to a) = a}
    (hf : f.Says s) (h : ∀ b, s b = s' (to b)) : (f.comp (Rule.iso to back hb)).Says s' :=
  build_says hf fun b c e => by cases e; exact h b

theorem and_says {f : FRule t β} {g : FRule t γ} {sf : β → Fields} {sg : γ → Fields} (hf : f.Says sf) (hg : g.Says sg) :
    (f.and g).Says fun p => sf p.1 ++ sg p.2 := by
  intro fs p rest h
  simp only [FRule.and, Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h1, h2⟩ := both_ok.mp h
  rw [hf fs p.1 _ (Prod.ext h1 rfl), hg _ p.2 _ (Prod.ext h2 rfl), List.append_assoc]
  rfl

theorem andThen_says {f : FRule t β} {g : Rule β γ} {sf : β → Fields} {sg : γ → β} (hf : f.Says sf) (hg : g.Says sg) : (f.andThen g).Says fun c => sf (sg c) := by
  intro fs c rest h
  simp only [FRule.andThen, Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  obtain ⟨b, h1, h2⟩ := bind_ok.mp h
  rw [hf fs b _ (Prod.ext h1 rfl), hg b c h2]

theorem fcheck_says {f : FRule t β} {s : β → Fields} {p : β → List ReadRefusal} (hf : f.Says s) : (f.andThen (Rule.check p)).Says s :=
  andThen_says hf (Rule.check p).sound

theorem list_says {f : Rule α β} {s : β → α} (hf : f.Says s) : (Rule.list f).Says (List.map s) := by
  intro as
  induction as with
  | nil => intro bs h; cases Except.ok.inj h; rfl
  | cons a as ih =>
    intro bs h
    obtain ⟨⟨b, bs'⟩, hb, rfl⟩ := map_ok.mp h
    obtain ⟨h1, h2⟩ := both_ok.mp hb
    have e := ih bs' h2
    simp only [erase, List.map_cons] at e ⊢
    rw [e]
    exact congrArg (· :: _) (hf a b h1)

theorem opt_says {f : Rule α β} {s : β → α} (hf : f.Says s) : (Rule.opt f).Says (Option.map s) := by
  intro o p h
  cases o with
  | none => cases Except.ok.inj h; rfl
  | some a =>
    obtain ⟨b, h1, rfl⟩ := map_ok.mp h
    exact congrArg some (hf a b h1)

theorem tooDeep_says {s : β → Msg} : (tooDeep : Rule Msg β).Says s := by intro _ _ h; cases h

/-- **A message** says its type and what its fields say. -/
theorem message_says {f : FRule t β} {s : β → Fields} {hp : Analyzer.placed t f.names = true} (hf : f.Says s) : (message t f hp).Says fun b => node t (s b) := by
  intro m b h
  rw [(message t f hp).sound m b h]
  obtain ⟨t', fs⟩ := m
  simp only [message] at h ⊢
  split at h
  · cases h
  · obtain ⟨hu, h⟩ := withReasons_ok.mp h
    split at h
    · cases h
    · rename_i b' rest hp
      obtain ⟨hr, h⟩ := withReasons_ok.mp h
      cases Except.ok.inj h
      have hr := List.map_eq_nil_iff.mp hr
      subst hr
      have e := (f.sound _ b [] hp).symm.trans (hf _ b [] hp)
      simp only [eraseFields, List.append_nil] at e
      rw [e]; rfl

/-! ## Fields -/

section
variable {f : String} {r : Rule Msg β} {s : β → Msg}

theorem vMsg_says (hr : r.Says s) : ((vMsg t f).comp r).Says fun b => .msg (s b) := comp_says (vMsg t f).sound hr

theorem fMsg_says {nd} (hr : r.Says s) : (fMsg t f r nd).Says fun b => Say.one f (s b) :=
  (andThen_says (FRule.says_write _) (vMsg_says hr)).of fun _ => rfl

theorem fMsg?_says {nd} (hr : r.Says s) : (fMsg? t f r nd).Says fun b => Say.opt f (b.map s) :=
  (andThen_says (FRule.says_write _) (opt_says (vMsg_says hr))).of fun b => by cases b <;> rfl

theorem fMsgs_says {nd} (hr : r.Says s) : (fMsgs t f r nd).Says fun b => Say.many f (b.map s) :=
  (andThen_says (FRule.says_write _) (list_says (vMsg_says hr))).of fun b => by cases b <;> simp [fMany, Say.many]

theorem fStr_says {nd} : (fStr t f nd).Says (Say.str f) := (FRule.says_write _).of fun _ => rfl
theorem fInt_says {nd} : (fInt t f nd).Says (Say.int f) := (FRule.says_write _).of fun _ => rfl
theorem fNat_says {nd} : (fNat t f nd).Says fun n => Say.int f n := (FRule.says_write _).of fun _ => rfl
theorem fEnum_says {nd} : (fEnum t f nd).Says (Say.name f) := (FRule.says_write _).of fun _ => rfl
theorem fNats_says {nd} : (fNats t f nd).Says (Say.numbers f) :=
  (FRule.says_write _).of fun b => by cases b <;> simp [fNats, FRule.andThen, fMany, Rule.list, Rule.comp, vInt, iNat, Rule.build, Say.numbers]
theorem fBool_says {d} : (fBool t f d).Says (Say.flag f) :=
  (FRule.says_write _).of fun b => by cases b <;> simp [fBool, FRule.andThen, fDef, vBool, Say.flag]
theorem fText_says {d} : (fText t f d).Says (Say.text f) :=
  (FRule.says_write _).of fun b => by simp [fText, FRule.andThen, fDef, vStr, Say.text]
theorem fNum_says {d} : (fNum t f d).Says (Say.number f) :=
  (FRule.says_write _).of fun b => by simp [fNum, FRule.andThen, fDef, vInt, Say.number]
theorem fOnly_says {v d p} : (fOnly t f v d p).Says fun _ => [] :=
  (FRule.says_write _).of fun b => by simp [fOnly, FRule.andThen, fDef, vIs]
end

/-! ## Choices -/

/-- What a choice accepts is the node of one kind, read by the rule of that kind. -/
theorem choice_says [Plain β] {arms : List (Arm β)} {tag : β → String} {inner : Msg → List ReadRefusal} {nd} {say : β → Msg}
    (h : ∀ a ∈ arms, ∀ x b, a.rule.parse x = .ok b → tag b = a.name → say b = Say.any t a.name (erase x)) : (choice t arms tag inner nd).Says say := by
  intro m b hp
  obtain ⟨⟨n, x⟩, ha, hp⟩ := bind_ok.mp hp
  simp only at hp
  split at hp
  · cases hp
  · rename_i arm hf
    obtain ⟨b', hb, hp⟩ := bind_ok.mp hp
    split at hp
    · rename_i htag
      cases Except.ok.inj hp
      have hn : arm.name = n := by simpa using List.find?_some hf
      rw [Plain.eq b, h arm (List.mem_of_find?_eq_some hf) x b hb (htag.trans hn.symm), hn]
      have hd := defaultOf_without nd n
      unfold armOf at ha
      split at ha
      · split at ha
        · rename_i ht
          cases Except.ok.inj ha
          simp [erase, eraseMsg, eraseFields, eraseVals, eraseVal, hd, ht, Say.any, node]
        · cases ha
      · cases ha
    · cases hp

/-- One kind of a choice: enough is that the content says what the whole says. -/
theorem arm_says [Plain β] [Plain γ] {n : String} {r : Rule Msg γ} {mk : γ → β} {un : β → Option γ} {hu} {s : γ → Msg} (hr : r.Says s) {x : Msg} {b : β}
    (h : (arm n r mk un hu).rule.parse x = .ok b) : ∃ c, b = mk c ∧ erase x = s c := by
  obtain ⟨c, hc, rfl⟩ := map_ok.mp h
  exact ⟨c, rfl, by rw [hr x c hc, Plain.eq c]⟩

/-- The same, where the parts are put together before the kind is made. -/
theorem arm_build_says {δ : Type} [Erase δ] [Plain δ] [Plain β] [Plain γ] {n : String} {r : Rule Msg γ} {to : γ → V δ} {back : δ → γ} {hb}
    {mk : δ → β} {un : β → Option δ} {hu} {s : γ → Msg} (hr : r.Says s) {x : Msg} {b : β}
    (h : (arm n (r.comp (Rule.build to back hb)) mk un hu).rule.parse x = .ok b) : ∃ c d, to c = .ok d ∧ b = mk d ∧ erase x = s c := by
  obtain ⟨d, hd, rfl⟩ := map_ok.mp h
  obtain ⟨c, hc, ht⟩ := bind_ok.mp hd
  exact ⟨c, d, ht, rfl, by rw [hr x c hc, Plain.eq c]⟩

theorem armIf_says [Plain β] [Plain γ] {n : String} {r : Rule Msg γ} {mk : γ → V β} {un : β → Option γ} {hu} {s : γ → Msg} (hr : r.Says s) {x : Msg} {b : β}
    (h : (armIf n r mk un hu).rule.parse x = .ok b) : ∃ c, mk c = .ok b ∧ erase x = s c := by
  obtain ⟨c, hc, hb⟩ := bind_ok.mp h
  exact ⟨c, hb, by rw [hr x c hc, Plain.eq c]⟩

theorem oneArm_says [Plain β] {n : String} {r : Rule Msg β} {nd} {s : β → Msg} (hr : r.Says s) : (oneArm t n r nd).Says fun b => Say.any t n (s b) :=
  choice_says fun a ha x b hp _ => by
    cases List.mem_singleton.1 ha
    rw [hr x b hp, Plain.eq b]
end

end Flowtract.GoogleSql.Tree

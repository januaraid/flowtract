import Flowtract.GoogleSql.Tree.Say.Makes
import Flowtract.GoogleSql.Tree.Script.ReferenceAltered

/-!
# What ALTER TABLE on columns does, from the copy of the answer

What ADD, DROP, RENAME COLUMN and SET DATA TYPE do to the columns and to the rows is stated in `Script/ReferenceAlter.lean` (`Reference.Alters`, `Reference.Altered`), without the reader. Here it is said of the copy of a statement
(`RawStmt.alter`), beside `Does` and `Makes`: that the commands an item makes of it leave what the written statement can leave, and what the later statements of the script see of the table.

* `Reshaped`: a statement that adds, drops, renames or converts columns. The names and types after it are those the documents allow, whichever way BigQuery takes names that differ in the case of other letters than A to Z. A column that stays keeps
  its limits and its default value; what the documents do not say, the default value of a converted column, is not known afterwards (`Default.unknown`).
* `Noted`: a statement that changes only NOT NULL, default values and options of columns. It sends nothing, and the rows, the columns and all other limits stay.
* `item_alters`: so it is for an item of a script.

Shared with the reader, so that an error there is not noticed here: the reading of one written length, precision or rounding mode (`columnLimit`), how the parts of a name become one name (`pathName`), and in `Noted` that names of columns are
compared without the case of A to Z (`sameName`). What the statement changes of keys, partitions and options is not stated here.
-/

namespace Flowtract.GoogleSql.Tree.Change
open Flowtract Flowtract.GoogleSql Flowtract.GoogleSql.Core Flowtract.Proto
open Reference (Alters Altered Agrees writtenActions Column CoversBy)

/-- 意味: `n` 番目の列の制限。書かれていなければ、制限は無い。 -/
def limitAt (t : ScopeTable) (i : Nat) : Limit := (t.limits[i]?).getD {}

/-! ## NOT NULL, default values and options -/

/-- 意味: 操作が、名前が `n` の列の NOT NULL か既定の値を変えること。 -/
def marks (n : String) : RawAction → Bool
  | .dropRequired _ m | .setDefault _ m _ | .dropDefault _ m => sameName n m
  | _ => false

/-- 意味: 操作 1 つが、名前が `n` の列の制限と既定の値を、左から右に変えること。

* `required` — DROP NOT NULL は、NOT NULL の列から NOT NULL を外す。
* `sets` — SET DEFAULT は、既定の値を、書かれたものにする。
* `drops` — DROP DEFAULT は、既定の値を無くす。
* `other` — ほかの列への操作と、設定だけを変える操作では、どちらも変わらない。 -/
inductive NoteDoes (n : String) : RawAction → Limit × Default → Limit × Default → Prop
  | required {q m l d} : sameName n m = true → l.required = true → NoteDoes n (.dropRequired q m) (l, d) ({ l with required := false }, d)
  | sets {q m k x} : sameName n m = true → NoteDoes n (.setDefault q m k) x (x.1, k.2)
  | drops {q m x} : sameName n m = true → NoteDoes n (.dropDefault q m) x (x.1, .none)
  | other {a x} : marks n a = false → NoteDoes n a x x

/-- 意味: 書かれた順の操作が、名前が `n` の列の制限と既定の値を、左から右に変えること。 -/
def NotesDo (n : String) : List RawAction → Limit × Default → Limit × Default → Prop
  | [], x, y => y = x
  | a :: as, x, y => ∃ z, NoteDoes n a x z ∧ NotesDo n as z y

/-- 意味: 列の名前、型、値が同じで、操作 `a` が、制限と既定の値を変えること。 -/
def Marked (a : RawAction) (c d : AlteredColumn) : Prop := d.name = c.name ∧ d.type = c.type ∧ d.source = c.source ∧ NoteDoes c.name a (c.limit, c.initial) (d.limit, d.initial)

theorem each_refl {α : Type} {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) → Each R l l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self, each_refl fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- What an action on one column does, from what it does to that column. -/
theorem onColumn_marked {a : RawAction} {q : Option Bool} {n : String} {cs ds : List AlteredColumn} {f : AlteredColumn → V AlteredColumn} (h : onColumn q n cs f = .ok ds)
    (hm : ∀ m, marks m a = sameName m n ∨ marks m a = false) (hf : ∀ c d, sameName c.name n = true → f c = .ok d → Marked a c d) : Each (Marked a) cs ds := by
  have miss : ∀ c : AlteredColumn, sameName c.name n = false → Marked a c c := fun c hc => ⟨rfl, rfl, rfl, .other ((hm c.name).elim (·.trans hc) id)⟩
  rcases (Reference.onColumn_ok h).2 with ⟨-, h1⟩ | ⟨h1, -, rfl⟩
  · refine Each.mono (fun c d hc => ?_) h1
    split at hc
    · rename_i h2; exact hf c d h2 hc
    · rename_i h2; cases hc; exact miss c (Bool.eq_false_iff.2 h2)
  · exact each_refl fun c hc => miss c (Bool.eq_false_iff.2 (List.any_eq_false.1 h1 c hc))

theorem step_marked {even : Option Bool} {x y : List AlteredColumn × List String} {a : RawAction} (ha : a.annotates = true) (h : alterStep even x a = .ok y) : Each (Marked a) x.1 y.1 := by
  cases a with
  | columnOptions q n os =>
    obtain ⟨_, h⟩ := withReasons_ok.1 h
    obtain ⟨cs, h1, rfl⟩ := map_ok.1 h
    exact onColumn_marked h1 (fun _ => .inr rfl) fun c d _ hd => by cases hd; exact ⟨rfl, rfl, rfl, .other rfl⟩
  | dropRequired q n =>
    obtain ⟨cs, h1, rfl⟩ := map_ok.1 h
    refine onColumn_marked h1 (fun _ => .inl rfl) fun c d hn hd => ?_
    split at hd
    · rename_i hr; cases hd; exact ⟨rfl, rfl, rfl, .required hn hr⟩
    · cases hd
  | setDefault q n k =>
    obtain ⟨cs, h1, rfl⟩ := map_ok.1 h
    exact onColumn_marked h1 (fun _ => .inl rfl) fun c d hn hd => by cases hd; exact ⟨rfl, rfl, rfl, .sets (x := (c.limit, c.initial)) hn⟩
  | dropDefault q n =>
    obtain ⟨cs, h1, rfl⟩ := map_ok.1 h
    refine onColumn_marked h1 (fun _ => .inl rfl) fun c d hn hd => ?_
    split at hd
    · cases hd
    · cases hd; exact ⟨rfl, rfl, rfl, .drops (x := (c.limit, c.initial)) hn⟩
  | _ => cases ha

/-- 意味: 列の名前、型、値が同じで、操作の並びが、制限と既定の値を変えること。 -/
def AllMarked (as : List RawAction) (c d : AlteredColumn) : Prop := d.name = c.name ∧ d.type = c.type ∧ d.source = c.source ∧ NotesDo c.name as (c.limit, c.initial) (d.limit, d.initial)

theorem same_map {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} (h : ∀ a b, R a b → f a = g b) : ∀ {l : List α} {m : List β}, Each R l m → l.map f = m.map g
  | [], [], _ => rfl
  | a :: _, b :: _, ⟨h1, h2⟩ => by rw [List.map_cons, List.map_cons, h a b h1, same_map h h2]

theorem each_comp {α : Type} {R S T : α → α → Prop} (hT : ∀ a b c, R a b → S b c → T a c) : ∀ {l m k : List α}, Each R l m → Each S m k → Each T l k
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h, h' => ⟨hT _ _ _ h.1 h'.1, each_comp hT h.2 h'.2⟩

theorem steps_marked {even : Option Bool} : ∀ {as : List RawAction} {x y : List AlteredColumn × List String}, as.all (·.annotates) = true → as.foldlM (alterStep even) x = .ok y → Each (AllMarked as) x.1 y.1
  | [], x, y, _, h => by cases h; exact each_refl fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  | a :: as, x, y, ha, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨z, h1, h2⟩ := bind_ok.1 h
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 (List.all_cons ▸ ha)
    exact each_comp (fun c d e hd he => ⟨he.1.trans hd.1, he.2.1.trans hd.2.1, he.2.2.1.trans hd.2.2.1, _, hd.2.2.2, hd.1 ▸ he.2.2.2⟩) (step_marked h3 h1) (steps_marked h4 h2)

/-- 意味: NOT NULL、既定の値、列の設定だけを変える文 `as` の、前のテーブル `t` と、後のテーブル `t'`。列の並び、名前、型は変わらず、制限と既定の値は、書かれた順の操作が変えたとおりである。 -/
def Noted (as : List RawAction) (t t' : ScopeTable) : Prop :=
  t'.cols = t.cols ∧ ∀ i c, t.cols[i]? = some c → NotesDo c.1 as (limitAt t i, t.initial i) (limitAt t' i, t'.initial i)

/-! ## Adding, dropping, renaming and converting -/

/-- 意味: 文 `as` の後の列の、もとの制限と既定の値。前から在る `i` 番目の列では、文の前のもの。加えた列では、書かれた制限で、NOT NULL も既定の値も無い。 -/
def Before (t : ScopeTable) (as : List RawAction) (origin : Option Nat) (l : Limit) (d : Default) : Prop := match origin with
  | some i => l = limitAt t i ∧ d = t.initial i
  | none => (∃ q c, .add q c ∈ as ∧ columnLimit t.even c = .ok l) ∧ l.required = false ∧ d = .none

/-- 意味: 列を変える文 `as` の後の列の制限と既定の値が、もとのもの（`Before`）と同じであること。ただし、SET DATA TYPE は長さを変え、その列に既定の値があれば、それは分からないものになる。 -/
def Carried (t : ScopeTable) (as : List RawAction) (origin : Option Nat) (l : Limit) (d : Default) : Prop := ∃ l0 d0, Before t as origin l0 d0 ∧
  (∃ n, l = { l0 with length := n } ∧ (n = l0.length ∨ as.any (·.isRetype) = true)) ∧ (d = d0 ∨ as.any (·.isRetype) = true ∧ ∃ why, d = .unknown why)

/-- 意味: 列を加えるか、消すか、名前か型を変える文 `as` の、前のテーブル `t` と、後のテーブル `t'`。文書の許すどの成り行きでも、文は列のことでは失敗せず、後の列の並び、名前、型はこのとおりで、制限と既定の値は `Carried` のとおりである。 -/
def Reshaped (as : List RawAction) (t t' : ScopeTable) : Prop := ∀ r, Alters t.before (writtenActions t.even as) r →
  ∃ ds, r = some ds ∧ t'.cols = ds.map (fun d => (d.name, d.type)) ∧ ∀ i d, ds[i]? = some d → Carried t as d.origin (limitAt t' i) (t'.initial i)

def from? : ValueSource → Option Nat
  | .kept i | .cast i => some i
  | .fresh => none

def Carries (t : ScopeTable) (as : List RawAction) (c : AlteredColumn) : Prop := Carried t as (from? c.source) c.limit c.initial

theorem Carried.more {t : ScopeTable} {as bs : List RawAction} (hs : ∀ a ∈ as, a ∈ bs) {o l d} (h : Carried t as o l d) : Carried t bs o l d := by
  have any : as.any (·.isRetype) = true → bs.any (·.isRetype) = true := fun h => by
    obtain ⟨a, h1, h2⟩ := List.any_eq_true.1 h; exact List.any_eq_true.2 ⟨a, hs a h1, h2⟩
  obtain ⟨l0, d0, h0, ⟨n, h1, h2⟩, h3⟩ := h
  refine ⟨l0, d0, ?_, ⟨n, h1, h2.imp_right any⟩, h3.imp_right (And.imp_left any)⟩
  cases o with
  | none => obtain ⟨⟨q, c, h1, h2⟩, h3⟩ := h0; exact ⟨⟨q, c, hs _ h1, h2⟩, h3⟩
  | some i => exact h0

theorem columnLimit_required {even : Option Bool} {c : RawColumn} {l : Limit} (h : columnLimit even c = .ok l) : l.required = (c.2.2.1.any fun a => a.1.getD false) := by
  unfold columnLimit at h
  split at h
  · rename_i e; cases h; rw [e]; rfl
  rename_i e
  rw [e]
  split at h
  · split at h
    · cases h
    obtain ⟨x, -, h⟩ := bind_ok.1 h
    split at h
    · cases h; rfl
    split at h <;> cases h
    rfl
  · split at h
    · cases h; rfl
    · split at h <;> cases h; rfl
    · split at h <;> cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h

theorem retyped_carries {t : ScopeTable} {as : List RawAction} (ha : as.any (·.isRetype) = true) {c d : AlteredColumn} {u : Ty} {n : Option Nat} (h : c.retyped u n = .ok d) (hc : Carries t as c) : Carries t as d := by
  obtain ⟨l0, d0, h0, ⟨m, h1, h2⟩, h3⟩ := hc
  have initial : ∀ r : Default, r = (match c.initial with | .none => .none | _ => .unknown "the type of the column was changed") → r = d0 ∨ as.any (·.isRetype) = true ∧ ∃ why, r = .unknown why := by
    rintro r rfl
    split
    · rename_i e; rw [e] at h3; exact h3
    · exact .inr ⟨ha, _, rfl⟩
  unfold AlteredColumn.retyped at h
  dsimp only at h
  split at h
  · repeat' split at h
    all_goals first
    | (cases h; done)
    | (cases h
       refine ⟨l0, d0, h0, ?_, initial _ (by dsimp only; split <;> first | rfl | simp_all)⟩
       dsimp only
       rw [h1]
       exact ⟨_, rfl, .inr ha⟩)
  · split at h
    · rename_i i _ _ hs
      split at h
      · cases h
        rw [hs] at h0
        exact ⟨l0, d0, h0, ⟨m, h1, h2⟩, initial _ rfl⟩
      · cases h
    · cases h

theorem step_carries {t : ScopeTable} {all : List RawAction} {x y : List AlteredColumn × List String} {a : RawAction} (hm : a ∈ all) (ha : a.reshapes = true) (h : alterStep t.even x a = .ok y)
    (hx : ∀ c ∈ x.1, Carries t all c) : ∀ c ∈ y.1, Carries t all c := by
  have through : ∀ {q n f cs}, onColumn q n x.1 f = .ok cs → (∀ c d, Carries t all c → f c = .ok d → Carries t all d) → ∀ d ∈ cs, Carries t all d := by
    intro q n f cs h1 hf d hd
    rcases (Reference.onColumn_ok h1).2 with ⟨-, h2⟩ | ⟨-, -, rfl⟩
    · obtain ⟨c, hc, h3⟩ := Each.of_mem h2 d hd
      split at h3
      · exact hf c d (hx c hc) h3
      · rw [h3]; exact hx c hc
    · exact hx d hd
  cases a with
  | add q col =>
    obtain ⟨name, type, said, hidden, co, initial⟩ := col
    simp only [alterStep] at h
    repeat' split at h
    all_goals first
    | cases h; done
    | (cases h; exact hx)
    | skip
    rename_i h4 _
    obtain ⟨_, h5⟩ := withReasons_ok.1 h
    obtain ⟨l, h6, rfl⟩ := map_ok.1 h5
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hx c hc
    · cases List.mem_singleton.1 hc
      exact ⟨l, .none, ⟨⟨q, _, hm, h6⟩, (columnLimit_required h6).trans (Bool.eq_false_iff.2 h4), rfl⟩, ⟨_, rfl, .inl rfl⟩, .inl rfl⟩
  | drop q n =>
    obtain ⟨cs, h1, rfl⟩ := map_ok.1 h
    exact fun c hc => through h1 (fun c d hc hd => by cases hd; exact hc) c (List.mem_filter.1 hc).1
  | rename q n m =>
    simp only [alterStep] at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨cs, h1, rfl⟩ := map_ok.1 h
    exact through h1 fun c d hc hd => by cases hd; exact hc
  | retype q n u p said =>
    simp only [alterStep] at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨l, _, h⟩ := bind_ok.1 h
    obtain ⟨cs, h1, h⟩ := bind_ok.1 h
    cases h
    refine through h1 fun c d hc hd => ?_
    split at hd
    · cases hd
    split at hd
    · cases hd
    exact retyped_carries (List.any_eq_true.2 ⟨_, hm, rfl⟩) hd hc
  | _ => cases ha

theorem steps_carry {t : ScopeTable} {all : List RawAction} : ∀ {as : List RawAction} {x y : List AlteredColumn × List String}, (∀ a ∈ as, a ∈ all ∧ a.reshapes = true) → as.foldlM (alterStep t.even) x = .ok y →
    (∀ c ∈ x.1, Carries t all c) → ∀ c ∈ y.1, Carries t all c
  | [], x, y, _, h, hx => by cases h; exact hx
  | a :: as, x, y, ha, h, hx => by
    rw [List.foldlM_cons] at h
    obtain ⟨z, h1, h2⟩ := bind_ok.1 h
    exact steps_carry (fun b hb => ha b (List.mem_cons_of_mem _ hb)) h2 (step_carries (ha a List.mem_cons_self).1 (ha a List.mem_cons_self).2 h1 hx)

theorem altered_at {t : ScopeTable} {i : Nat} {c : AlteredColumn} (h : t.altered[i]? = some c) : ∃ k, t.cols[i]? = some k ∧ c = ⟨k.1, k.2, limitAt t i, t.initial i, .kept i⟩ := by
  simp only [ScopeTable.altered, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, h1, rfl⟩ := h
  exact ⟨k, h1, by simp [limitAt]⟩

theorem altered_cols {t : ScopeTable} : t.altered.map (fun c => (c.name, c.type)) = t.cols := by
  refine List.ext_getElem? fun i => ?_
  simp only [ScopeTable.altered, List.map_map, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases t.cols[i]? <;> rfl

theorem altered_sources {t : ScopeTable} : t.altered.map (·.source) = (List.range t.cols.length).map ValueSource.kept := by
  refine List.ext_getElem? fun i => ?_
  simp only [ScopeTable.altered, List.map_map, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  by_cases h : i < t.cols.length <;> simp [h]

theorem altered_table {t t' : ScopeTable} {cs : List AlteredColumn} (h : t' = { t with cols := cs.map fun c => (c.name, c.type), limits := cs.map (·.limit), defaults := cs.map (·.initial) }) {i : Nat} {c : AlteredColumn}
    (hc : cs[i]? = some c) : limitAt t' i = c.limit ∧ t'.initial i = c.initial := by
  subst h; constructor <;> simp [limitAt, ScopeTable.initial, hc]

/-- 意味: 列を変える ALTER TABLE の、前のテーブル `t` と後のテーブル `t'` と、文の代わりに送るコマンド `cs`。`S`、`E` は、前からあるものの内容と、テーブルが前からあるか。

* 列の並び、名前、型を変える文では、後の列は `Reshaped` のとおりで、コマンドは、書かれた文のすること（`Altered`）をするか、失敗しうる。書かれた文が失敗しうるなら、コマンドも失敗しうる。
* NOT NULL、既定の値、列の設定だけを変える文では、後の列は `Noted` のとおりで、コマンドは無い。 -/
def Alter (as : List RawAction) (t : ScopeTable) (cs : List Command) (t' : ScopeTable) : Prop :=
  (as.all (·.reshapes) = true ∧ Reshaped as t t' ∧ (cs = [] → t'.cols = t.cols) ∧ ∀ (S : Meaning → Tables) (E : String → Option Bool), t.meant = true → t'.meant = true →
    CoversBy S E (fun _ N st => cs = [] → ∀ e, ¬ st.tables (S N) t.name (.error e)) (fun M N st => Altered M (S N) t.name t.before (writtenActions t.even as) st) cs) ∨
  (as.all (·.annotates) = true ∧ Noted as t t' ∧ cs = [])

theorem kinds {as : List RawAction} (hc : combined as = true) (hk : as.all (·.only?.isSome) = false) : as.all (·.reshapes) = true ∨ as.all (·.annotates) = true := by
  obtain ⟨-, h⟩ := Bool.and_eq_true_iff.1 hc
  have ex : ∃ a ∈ as, a.only?.isSome = false := by simpa using hk
  simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ((((h | h) | h) | h) | h) | h
  · obtain ⟨a, ha, h1⟩ := ex
    have e := Reference.alone h ha
    subst e
    cases a <;> first | (cases h1; done) | exact .inl fun a ha => by cases List.mem_singleton.1 ha; rfl | exact .inr fun a ha => by cases List.mem_singleton.1 ha; rfl
  · exact .inl fun a ha => by have := h a ha; cases a <;> first | rfl | cases this
  · exact .inl fun a ha => by have := h a ha; cases a <;> first | rfl | cases this
  · exact .inl fun a ha => by have := h a ha; cases a <;> first | rfl | cases this
  · exact .inr h
  · obtain ⟨a, ha, h1⟩ := ex
    have := h a ha
    cases a <;> first | (cases h1; done) | (cases this; done)

theorem alterOf_does {s : Scope} {place : Option String} {name : String} {quiet : Bool} {t : ScopeTable} {as : List RawAction} {r : List Command × Scope} (ht : s.table? name = some t)
    (hk : as.all (·.only?.isSome) = false) (h : s.alterOf place name quiet as = .ok r) : ∃ t', r.2.table? name = some t' ∧ Alter as t r.1 t' := by
  have hn : t.name = name := by simpa using List.find?_some ht
  unfold Scope.alterOf at h
  rw [ht] at h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  rename_i hc
  have hc : combined as = true := by simpa using hc
  obtain ⟨y, h1, h⟩ := bind_ok.1 h
  dsimp only at h
  split at h
  · obtain ⟨_, h, -⟩ := bind_ok.1 h; cases h
  rename_i hy
  have hy : y.1.isEmpty = false := by simpa using hy
  cases h
  obtain ⟨t', ht'⟩ : ∃ t' : ScopeTable, { t with cols := y.1.map fun c => (c.name, c.type), limits := y.1.map (·.limit), defaults := y.1.map (·.initial) } = t' := ⟨_, rfl⟩
  refine ⟨t', ?_, ?_⟩
  · have : t'.name = name := by rw [← ht']; exact hn
    rw [← this, ← ht']
    exact table_with s _
  have hcs : ∀ temp, (if (decide ((y.1.map fun c => (c.name, c.type)) = t.cols) && decide (y.1.map (·.source) = (List.range t.cols.length).map ValueSource.kept)) = true then [] else [.create name .replace temp (t.remake y.1)]) = t.replaced temp y.1 := by
    intro temp; rw [ScopeTable.replaced, hn]; rfl
  dsimp only
  rw [hcs]
  have hat : ∀ {i c}, y.1[i]? = some c → limitAt t' i = c.limit ∧ t'.initial i = c.initial := altered_table ht'.symm
  rcases kinds hc hk with ha | ha
  · refine .inl ⟨ha, fun r hr => ?_, fun he => ?_, fun S E hm hm' => ?_⟩
    · obtain ⟨ds, rfl, h2⟩ := Reference.alters_read hc ha h1 hy hr
      refine ⟨ds, rfl, ?_, fun i d hd => ?_⟩
      · rw [← ht']
        exact same_map (fun c d h => by rw [h.1, h.2.1]) h2
      · obtain ⟨c, hc'⟩ : ∃ c, y.1[i]? = some c := by
          have := h2.length
          exact ⟨_, List.getElem?_eq_getElem (by rw [this]; exact (List.getElem?_eq_some_iff.1 hd).1)⟩
        obtain ⟨d', hd', h3⟩ := h2.get hc'
        cases hd.symm.trans hd'
        have h4 : Carries t as c := steps_carry (fun a h => ⟨h, List.all_eq_true.1 ha a h⟩) h1 (fun c hc => by
          obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
          obtain ⟨k, -, rfl⟩ := altered_at hj
          exact ⟨_, _, ⟨rfl, rfl⟩, ⟨_, rfl, .inl rfl⟩, .inl rfl⟩) c (List.mem_of_getElem? hc')
        rw [(hat hc').1, (hat hc').2]
        have h5 : d.origin = from? c.source := by
          have := h3.2.2.2
          cases e : c.source <;> rw [e] at this
          · exact this.2.1
          · exact this.2.1
          · exact this.1
        rw [h5]
        exact h4
    · rw [ScopeTable.replaced] at he
      split at he
      · rename_i e
        rw [← ht']
        exact of_decide_eq_true (Bool.and_eq_true_iff.1 e).1
      · cases he
    · have hk' : (y.1.all (·.type.sql?.isSome)) = true := by
        rw [← ht'] at hm'
        simpa [ScopeTable.meant, Function.comp_def] using hm'
      refine fun M N st hi => Reference.altered_read (S := S) (E := E) _ hm hc ha h1 hy hk' M N st fun e => hi ?_
      rw [ScopeTable.replaced, e]; rfl
  · have h2 := steps_marked ha h1
    have h3 : y.1.map (fun c => (c.name, c.type)) = t.cols := by
      refine Eq.trans ?_ altered_cols
      exact (same_map (fun c d h => by rw [h.1, h.2.1]) h2).symm
    refine .inr ⟨ha, ⟨by rw [← ht']; exact h3, fun i c hc' => ?_⟩, ?_⟩
    · obtain ⟨a, e, rfl⟩ : ∃ a, t.altered[i]? = some a ∧ a = ⟨c.1, c.2, limitAt t i, t.initial i, .kept i⟩ := by
        obtain ⟨a, ha⟩ : ∃ a, t.altered[i]? = some a := ⟨_, List.getElem?_eq_getElem (by simpa [ScopeTable.altered] using (List.getElem?_eq_some_iff.1 hc').1)⟩
        obtain ⟨k, h4, h5⟩ := altered_at ha
        cases hc'.symm.trans h4
        exact ⟨a, ha, h5⟩
      obtain ⟨d, h4, h5⟩ := h2.get e
      rw [(hat h4).1, (hat h4).2]
      exact h5.2.2.2
    · have h4 : y.1.map (·.source) = (List.range t.cols.length).map ValueSource.kept := by
        refine Eq.trans ?_ altered_sources
        exact (same_map (fun c d h => by rw [h.2.2.1]) h2).symm
      rw [ScopeTable.replaced, ScopeTable.sameAs, h3, h4]
      simp

/-- 意味: テーブル `t` が、後の文に `x` として見えること。列と制限は同じで、既定の値は、同じか、分からないものになっている（スクリプトがタイムゾーンを決めたとき、それによりうる値）。 -/
def SeenAs (t x : ScopeTable) : Prop := x.cols = t.cols ∧ x.limits = t.limits ∧ ∀ i, x.initial i = t.initial i ∨ ∃ why, x.initial i = .unknown why

theorem unzoned_seen {s : Scope} {n : String} {t : ScopeTable} (h : s.table? n = some t) : ∃ x, s.unzoned.table? n = some x ∧ SeenAs t x := by
  unfold Scope.unzoned
  split
  · exact ⟨t, h, rfl, rfl, fun _ => .inl rfl⟩
  · refine ⟨{ t with defaults := t.defaults.map Default.unzoned }, ?_, rfl, rfl, fun i => ?_⟩
    · unfold Scope.table? at h ⊢
      rw [List.find?_map]
      exact Option.map_eq_some_iff.2 ⟨t, h, rfl⟩
    · simp only [ScopeTable.initial, List.getElem?_map]
      cases t.defaults[i]? with
      | none => exact .inl rfl
      | some d =>
        simp only [Option.map_some, Option.getD_some]
        unfold Default.unzoned
        split
        · split
          · exact .inr ⟨_, rfl⟩
          · exact .inl rfl
        · exact .inl rfl

/-- 題名: 列を変える ALTER TABLE は、解析器の答えの言うとおりのことを、ちょうど 1 度し、後の文には、文書のとおりの列、制限、既定の値を持つテーブルが見える

**例えば、`ALTER TABLE t ALTER COLUMN a DROP NOT NULL` の後の文は、`a` が NULL を受け付けると知っていて、ほかの列の制限と既定の値は前のままだと知っている。**

列を加えるか、消すか、名前か型を変える文では、文書の許すどの成り行きでも、後の列はこのとおりで、送るコマンドは、書かれた文の残しうるどの内容も残しうる（`Alter`）。文書が述べないこと（列の型を変えた後の既定の値）は、分からないものとする。

述べていないこと: 対象のテーブルが、文の前に見えていないとき（IF EXISTS なら何もしない）。キー、分割、設定の変更。読み取りと共有する定義（長さと桁数を読む `columnLimit`、名前をつなぐ `pathName`、列の名前を比べる `sameName`）の誤り。

変数:
* `env` — 読み取りが木の外に尋ねること
* `s` — 文の前に見えるもの
* `it`、`ddl` — 文と、その種類
* `m` — 解析器の答え
* `y` — 文のコマンドの並びと、次の文の前に見えるもの
* `path`、`as`、`quiet` — 読んだ文の写しの、テーブルの名前、操作、IF EXISTS と書かれているか
* `vars` — 文が読むスクリプトの変数
* `t` — 文の前に見えるテーブル -/
theorem item_alters {env : Env} {s : Scope} {it : Script.Item} {m : Msg} {y : List Command × Scope} {path : List String} {as : List RawAction} {quiet : Option Bool} {vars : List (Col × String)} {ddl} {t : ScopeTable}
    (h : it.read env s m = .ok y) (hk : it.kind = .statement ddl) (hraw : it.raw env s m = .ok (.alter false (path, as, quiet), vars)) (ht : s.table? (pathName path) = some t) (ho : as.all (·.only?.isSome) = false) :
    (∀ D : Kept → Default → Prop, (∀ k d d', D k d → D k d' → d = d') → SaysCopy env s it m D (.alter false (path, as, quiet)) → ∀ q, SaysCopy env s it m D q → q = .alter false (path, as, quiet)) ∧
    SaysCopy env s it m (ownMeaning env s it m) (.alter false (path, as, quiet)) ∧
    ∃ tried made asked t', y.1 = (tried ++ made ++ asked).map (fun c => (gates s it).foldr .gated c) ∧ (∀ c ∈ tried, Asks c) ∧ (∀ c ∈ asked, Asks c) ∧
      Alter as t made t' ∧ ∃ x, y.2.table? (pathName path) = some x ∧ SeenAs t' x := by
  refine ⟨fun D hD w q hq => raw_only hraw hD w.2 hq.1 hq.2, ⟨raw_says hraw, raw_as_written hraw⟩, ?_⟩
  obtain ⟨os, ds, raw, ws, z, p, _, _, _, _, _, -, -, rfl⟩ := read_passed h
  have h1 := p.steps
  unfold Script.Item.steps at h1
  rw [hk] at h1
  dsimp only at h1
  obtain ⟨⟨r', vars'⟩, e, h1⟩ := bind_ok.1 h1
  cases hraw.symm.trans e
  obtain ⟨⟨cs, s'⟩, h3, h1⟩ := bind_ok.1 h1
  obtain ⟨ks, h4, h1⟩ := bind_ok.1 h1
  obtain ⟨hz1, hz2⟩ := Prod.ext_iff.1 (Except.ok.inj h1)
  dsimp only at hz1 hz2
  dsimp only [RawStmt.coded, RawStmt.told, RawStmt.commands] at h3 h4
  simp only [ho, Bool.false_eq_true, ↓reduceIte] at h3
  split at h3
  · cases h3
  obtain ⟨r, h5, h6⟩ := map_ok.1 h3
  obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
  dsimp only at h7 h8
  obtain ⟨t', h9, h10⟩ := alterOf_does ht ho h5
  refine ⟨ks, cs, s.keyChecks s' cs, t', behind_gated hk (hz1 ▸ p.behind), checks_asks h4, fun c hc => by obtain ⟨q, rfl⟩ := keyChecks_asks hc; trivial, h7 ▸ h10, ?_⟩
  subst hz2
  exact unzoned_seen (h8 ▸ h9)

end Flowtract.GoogleSql.Tree.Change

import Flowtract.Translate.Made
import Flowtract.Proto.Faithful

/-!
# Flowtract.Translate.MadeFound — no call of `VECTOR_SEARCH` in a readable answer is missed

`searchesIn` decodes only the answers whose bytes hold the name of the function. A name in a message is written as its UTF-8 bytes in every encoding of the message
(`Proto.decode_encodes`), so an answer without these bytes holds no call.
-/

namespace Flowtract.Translate

open Flowtract.Proto (Msg Val Descriptors MsgDesc FieldDesc Aligned EncodesN ValEnc Unpacked)
open Flowtract.Proto.Wire (WireVal IsBody IsBodies IsFields)
open Flowtract.GoogleSql (Tree.oneMsg)
open Flowtract.GoogleSql.Tree (Within callsOf callsOfF callsOfV)

/-! ## The bytes of a text stand in the encoding -/

private theorem aligned_mem {α β : Type} {R : α → β → Prop} {l : List α} {es : List β} (h : Aligned R l es) {a : α} (ha : a ∈ l) : ∃ e ∈ es, R a e := by
  induction h with
  | nil => cases ha
  | cons r _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨e, he, h⟩ := ih ha
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩

private theorem body_in {p : ByteArray} {l : List UInt8} (h : IsBody (.bytes p) l) : p.data.toList <:+: l := by
  cases h with
  | bytes _ => exact (List.suffix_append _ _).isInfix

private theorem bodies_in {p : ByteArray} {ws : List WireVal} {l : List UInt8} (h : IsBodies ws l) (hp : .bytes p ∈ ws) : p.data.toList <:+: l := by
  induction h with
  | nil => cases hp
  | cons hb _ ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact (body_in hb).trans (List.prefix_append _ _).isInfix
    · exact (ih hp).trans (List.suffix_append _ _).isInfix

private theorem fields_in {p : ByteArray} {k : Nat} {fs : List (Nat × WireVal)} {l : List UInt8} (h : IsFields fs l) (hp : (k, .bytes p) ∈ fs) : p.data.toList <:+: l := by
  induction h with
  | nil => cases hp
  | cons _ _ _ hb _ ih =>
    rcases List.mem_cons.1 hp with e | hp
    · cases e
      exact ((body_in hb).trans (List.prefix_append _ _).isInfix).trans (List.suffix_append _ _).isInfix
    · exact ((ih hp).trans (List.suffix_append _ _).isInfix).trans (List.suffix_append _ _).isInfix

private theorem unpacked_in {p : ByteArray} {wt : Nat} {ws es : List WireVal} (h : Unpacked wt ws es) (hp : .bytes p ∈ es) :
    ∃ q, .bytes q ∈ ws ∧ p.data.toList <:+: q.data.toList := by
  induction h with
  | nil => cases hp
  | single _ _ ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨p, List.mem_cons_self, List.infix_refl _⟩
    · obtain ⟨q, hq, h⟩ := ih hp
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
  | packed hb _ _ ih =>
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨_, List.mem_cons_self, bodies_in hb hp⟩
    · obtain ⟨q, hq, h⟩ := ih hp
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- A value of a field of a message, whose element on the wire is a run of bytes, stands in the encoding of the message. -/
private theorem value_in {ds : Descriptors} {n i : Nat} {m : Msg} {bs : List UInt8} (h : EncodesN ds (n + 1) i m bs) {f : String} {vs : List Val} {v : Val}
    (hf : (f, vs) ∈ m.fields) (hv : v ∈ vs) : ∃ fd e, ValEnc ds (EncodesN ds n) fd v e ∧ ∀ p, e = .bytes p → p.data.toList <:+: bs := by
  obtain ⟨md, fs, g, -, hfs, -, hall, rfl⟩ := h
  obtain ⟨j, fd, hj, -, -, rfl⟩ := Proto.listed_mem.1 hf
  obtain ⟨es, hes, ha⟩ := hall j fd hj
  obtain ⟨e, he, hr⟩ := aligned_mem ha hv
  refine ⟨fd, e, hr, ?_⟩
  rintro p rfl
  have key : ∃ q, .bytes q ∈ Proto.occurrences fs fd.number ∧ p.data.toList <:+: q.data.toList := by
    generalize md.shape fd.number = sh at hes
    cases sh with
    | packable wt => exact unpacked_in hes he
    | plain => cases hes; exact ⟨p, he, List.infix_refl _⟩
    | message _ => cases hes; exact ⟨p, he, List.infix_refl _⟩
  obtain ⟨q, hq, hpq⟩ := key
  obtain ⟨⟨k, w⟩, hx, hw⟩ := List.mem_filterMap.1 hq
  dsimp only at hw
  split at hw
  · cases hw; exact hpq.trans (fields_in hfs hx)
  · cases hw

private theorem text_in {ds : Descriptors} {n i : Nat} {m : Msg} {bs : List UInt8} (h : EncodesN ds n i m bs) {f t : String} {vs : List Val}
    (hf : (f, vs) ∈ m.fields) (hv : .str t ∈ vs) : t.toUTF8.data.toList <:+: bs := by
  cases n with
  | zero => exact h.elim
  | succ n =>
    obtain ⟨fd, e, hr, hp⟩ := value_in h hf hv
    unfold ValEnc at hr
    split at hr
    · rename_i s _
      cases s <;> first | (cases hr; done) | (cases hr; exact hp _ rfl)
    · obtain ⟨_, _, hr⟩ := hr; cases hr
    · obtain ⟨_, _, hr, _⟩ := hr; cases hr
    · exact hr.elim

private theorem within_in {ds : Descriptors} {x m : Msg} (hx : Within x m) : ∀ {n i : Nat} {bs : List UInt8}, EncodesN ds n i m bs → ∃ n' i' bs', EncodesN ds n' i' x bs' ∧ bs' <:+: bs := by
  induction hx with
  | self => exact fun h => ⟨_, _, _, h, List.infix_refl _⟩
  | field hf hv _ ih =>
    intro n i bs h
    cases n with
    | zero => exact h.elim
    | succ n =>
      obtain ⟨fd, e, hr, hp⟩ := value_in h hf hv
      unfold ValEnc at hr
      split at hr
      · rename_i s _
        cases s <;> cases hr
      · obtain ⟨_, _, hr⟩ := hr; cases hr
      · obtain ⟨sub, p, hs, he, hr⟩ := hr
        cases hs
        obtain ⟨n', i', bs', h1, h2⟩ := ih hr
        exact ⟨n', i', bs', h1, h2.trans (hp p he)⟩
      · exact hr.elim

/-! ## The filter -/

private theorem namesSearch_of {b : ByteArray} (h : vectorSearch.toUTF8.data.toList <:+: b.data.toList) : namesSearch b = true := by
  obtain ⟨x, y, h⟩ := h
  generalize hn : vectorSearch.toUTF8 = name at h
  have hpos : 0 < name.size := by subst hn; decide +kernel
  have hd : b.data = x.toArray ++ name.data ++ y.toArray := by
    apply Array.toList_inj.1; rw [Array.toList_append, Array.toList_append, ← h]
  have hs : b.size = x.length + name.size + y.length := by
    show b.data.toList.length = _; rw [← h, List.length_append, List.length_append]; rfl
  have h1 : b.extract x.length (x.length + name.size) = name := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    apply Array.toList_inj.1
    rw [Array.toList_extract, ← h, List.extract, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left]
    exact List.take_left' rfl
  have h2 : b.get! x.length = name.get! 0 := by
    show b.data[x.length]! = name.data[0]!
    rw [hd]
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_append]
    rw [ite_eq_left (by show x.length < x.length + name.size; omega), ite_eq_right (by show ¬ x.length < x.length; omega)]
    show (name.data[x.length - x.length]?).getD _ = _
    rw [Nat.sub_self]
  unfold namesSearch
  rw [hn]
  dsimp only
  suffices H : ∀ n (f : (i : Nat) → i < n → Bool), (∃ i h, f i h = true) → Nat.any n f = true by
    refine H _ _ ⟨x.length, by omega, ?_⟩
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using ⟨h2, h1⟩
  intro n
  induction n with
  | zero => rintro f ⟨i, h, -⟩; omega
  | succ n ih =>
    rintro f ⟨i, h, hf⟩
    rw [Nat.any_succ, Bool.or_eq_true]
    by_cases e : i = n
    · subst e; exact .inr hf
    · exact .inl (ih _ ⟨i, by omega, hf⟩)

/-! ## A call and its place -/

private theorem get_mem {m : Msg} {f : String} {vs : List Val} (h : m.get? f = some vs) : (f, vs) ∈ m.fields := by
  unfold Proto.Msg.get? at h
  generalize m.fields = l at h
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨k, w⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h; rw [beq_iff_eq] at e; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem oneMsg_mem {m x : Msg} {f : String} (h : Tree.oneMsg m f = some x) : (f, [.msg x]) ∈ m.fields := by
  unfold GoogleSql.Tree.oneMsg at h
  split at h
  · rename_i e; cases h; exact get_mem e
  · cases h

/-- What a shape is read off has the name of the function in the field `tvf`. -/
private theorem searchOf_names {c : Msg} {s : Searched} (h : searchOf c = some s) : ∃ t, Tree.oneMsg c "tvf" = some t ∧ t.get? "name" = some [.str vectorSearch] := by
  unfold searchOf at h
  cases ht : Tree.oneMsg c "tvf" with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h
    refine ⟨t, rfl, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i n hn
      split at h
      · cases h
      · rename_i e; rw [hn, Decidable.of_not_not e]
    · cases h

private theorem callsOfV_mem {x y : Msg} {vs : List Val} (h : .msg y ∈ vs) (hx : x ∈ callsOf y) : x ∈ callsOfV vs := by
  induction vs with
  | nil => cases h
  | cons v vs ih =>
    rcases List.mem_cons.1 h with rfl | h1
    · rw [callsOfV]; exact List.mem_append_left _ hx
    · clear h
      cases v with
      | msg m => rw [callsOfV]; exact List.mem_append_right _ (ih h1)
      | _ => exact ih h1

private theorem callsOfF_mem {x : Msg} {f : String} {vs : List Val} : ∀ {fs : List (String × List Val)}, (f, vs) ∈ fs → x ∈ callsOfV vs → x ∈ callsOfF fs
  | (g, ws) :: rest, h, hx => by
    rw [callsOfF]
    rcases List.mem_cons.1 h with h | h
    · cases h; exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (callsOfF_mem h hx)

private theorem callsOf_within {x m : Msg} (h : Within x m) (ht : x.type = "googlesql.ResolvedTVFScanProto") : x ∈ callsOf m := by
  induction h with
  | self =>
    obtain ⟨t, fs⟩ := x
    have ht : t = "googlesql.ResolvedTVFScanProto" := ht
    subst ht
    rw [callsOf, ite_eq_left (.inr rfl)]
    exact List.mem_append_left _ List.mem_cons_self
  | @field m _ _ _ hf hv _ ih =>
    obtain ⟨t, fs⟩ := m
    rw [callsOf]
    exact List.mem_append_right _ (callsOfF_mem hf (callsOfV_mem hv ih))

private theorem within_trans {x y m : Msg} (h : Within y m) (hx : Within x y) : Within x m := by
  induction h with
  | self => exact hx
  | field hf hv _ ih => exact .field hf hv ih

/-- A shape in an answer with its marks beside it comes from a message of the analysis itself, which has the name of the function in it. -/
private theorem named_in {m t c : Msg} {s : Searched} (hc : Within c (GoogleSql.Tree.withSyntax m t)) (ht : c.type = "googlesql.ResolvedTVFScanProto")
    (hs : searchOf c = some s) : ∃ x, Within x m ∧ x.get? "name" = some [.str vectorSearch] := by
  obtain ⟨x, hx, hn⟩ := searchOf_names hs
  have hx := oneMsg_mem hx
  have inside : ∀ {f vs}, (f, vs) ∈ (GoogleSql.Tree.withSyntax m t).fields → (f, vs) ∈ m.fields ∨ (f = GoogleSql.Tree.syntaxField ∧ vs = [.msg (GoogleSql.Tree.marksOf t).write]) := by
    intro f vs h
    rcases List.mem_append.1 h with h | h
    · exact .inl (List.mem_filter.1 h).1
    · cases List.mem_singleton.1 h; exact .inr ⟨rfl, rfl⟩
  cases hc with
  | self =>
    rcases inside hx with h | ⟨h, -⟩
    · exact ⟨x, .field h List.mem_cons_self .self, hn⟩
    · exact absurd h (by decide)
  | field hf hv hw =>
    rcases inside hf with h | ⟨-, rfl⟩
    · exact ⟨x, within_trans (.field h hv hw) (.field hx List.mem_cons_self .self), hn⟩
    · cases List.mem_singleton.1 hv
      rcases GoogleSql.Tree.write_types hw with h | h <;> rw [ht] at h <;> exact absurd h (by decide)

/-! ## The theorem -/

private theorem searchesAll_mem {ds : Descriptors} {p : ByteArray} : ∀ {ps : List ByteArray} {l : List Searched}, searchesAll ds ps = .ok l → p ∈ ps → ∃ a, searchesOf ds p = .ok a ∧ a ⊆ l
  | q :: ps, l, h, hp => by
    unfold searchesAll at h
    split at h
    · rename_i a b ha hb
      cases h
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨a, ha, List.subset_append_left _ _⟩
      · obtain ⟨x, hx, hs⟩ := searchesAll_mem hb hp
        exact ⟨x, hx, fun _ h => List.mem_append_right _ (hs h)⟩
    · cases h
    · cases h

/-- **No call is missed.** The bytes are looked through for the name of the function before anything is decoded; a call of it in an answer that can be read is found all the same.

題名: 解析器の答えのうち、読めるものの中の、どの深さにある VECTOR_SEARCH の呼び出しの形も、集めた形の中にある

答えのバイト列に関数の名前があるものだけを読むが、それで落ちる呼び出しは無い。

述べていないこと: 答えが文に書かれた呼び出しのすべてを持つこと。形を読めない呼び出し（`searchOf` が「なし」のもの）には、契約が作られず、変換が断る。

変数:
* `descriptor` — 記述子集合のバイト列
* `ps` — 答えのバイト列
* `l` — 集めた形
* `ds` — 記述子集合から読んだ型の表
* `p` — 答えの 1 つ
* `m` — それを読んだもの
* `c` — その中の、表関数の呼び出し
* `s` — その形 -/
theorem searchesIn_all {descriptor : ByteArray} {ps : List ByteArray} {l : List Searched} (h : searchesIn descriptor ps = .ok l)
    {ds : Descriptors} (hd : Proto.Descriptors.ofFileDescriptorSet descriptor = .ok ds) {p : ByteArray} (hp : p ∈ ps)
    {m : Msg} (hm : GoogleSql.Analyzer.Entry.analyze.decode ds p = .ok m) {c : Msg} (hc : Within c m) (ht : c.type = "googlesql.ResolvedTVFScanProto")
    {s : Searched} (hs : searchOf c = some s) : s ∈ l := by
  obtain ⟨a, b, m', t, hu, ha, -, rfl⟩ := GoogleSql.Analyzer.decode_paired hm
  have hn : namesSearch p = true := by
    obtain ⟨x, hx, hname⟩ := named_in hc ht hs
    obtain ⟨i, n, -, he⟩ := Proto.decode_encodes (Proto.Descriptors.ofFileDescriptorSet_wf hd) ha
    obtain ⟨n', i', bs', h1, h2⟩ := within_in hx he
    refine namesSearch_of (((text_in h1 (get_mem hname) List.mem_cons_self).trans h2).trans ?_)
    unfold GoogleSql.Analyzer.unpack at hu
    dsimp only at hu
    split at hu
    · cases hu
      rw [Array.toList_extract]
      exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix
    · cases hu
  have hin : p ∈ ps.filter namesSearch := List.mem_filter.2 ⟨hp, hn⟩
  unfold searchesIn at h
  split at h
  · rename_i e; rw [e] at hin; cases hin
  · rw [hd] at h
    dsimp only at h
    cases hall : searchesAll ds (ps.filter namesSearch) with
    | error e => rw [hall] at h; cases h
    | ok l' =>
      rw [hall] at h
      cases h
      obtain ⟨a', h1, h2⟩ := searchesAll_mem hall hin
      unfold searchesOf at h1
      rw [hu, hm] at h1
      cases h1
      refine List.mem_eraseDups.2 (h2 (List.mem_filterMap.2 ⟨c, List.mem_filter.2 ⟨callsOf_within hc ht, by simpa using ht⟩, hs⟩))

end Flowtract.Translate

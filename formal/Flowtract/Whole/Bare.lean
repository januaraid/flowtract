import Flowtract.Whole.OneTable
import Flowtract.Translate.Faithful

/-!
# Flowtract.Whole.Bare — a statement of a job that declares nothing

A job starts without variables and functions of its own, so its first statement means what the statement means by itself. The two sides are the same relation in both directions: an outcome is neither lost nor made up, and a statement
that permits nothing in the job permits nothing by itself.
-/

namespace Flowtract.Whole

open GoogleSql.Tree
open GoogleSql.Core (Value Err Table SqlType)
open Translate (contractsOf)

/-- 意味: 関数の意味 `M` が、変数を読むことを表す名前には何の意味も与えず、関数の中の別に計算される部分も持たないこと。 -/
structure NoReads (M : Meaning) : Prop where
  scalar : ∀ f ps t vs r, f.variable?.isSome = true → ¬ M.scalar f ps t vs r
  form : ∀ f ps rs r, f.variable?.isSome = true → ¬ M.form f ps rs r
  apart : ∀ f, f.variable?.isSome = true → ¬ M.apart f
  inside : ∀ f is, ¬ M.inside f is

theorem bare_definition (f : Fn) : definition [] f = none := by unfold definition; split <;> rfl

/-- What a memory without variables and functions adds to the functions: nothing. -/
theorem bare_wider {M : Meaning} (h : NoReads M) {m : Reference.Memory} (hv : m.vars = []) (hf : m.funs = []) : M.Wider (m.meaning M) ∧ (m.meaning M).Wider M := by
  have e : m.meaning M = M.reading ⟨fun _ => none, []⟩ := by
    unfold Reference.Memory.meaning Reference.Memory.values Reference.Memory.var?
    rw [hf, hv]; rfl
  have form : (M.reading ⟨fun _ => none, []⟩).form = M.form := by
    funext f ps rs r
    refine propext ⟨fun h => h.2.2, fun h1 => ⟨?_, bare_definition f, h1⟩⟩
    cases hx : f.variable? with
    | none => rfl
    | some => exact absurd h1 (h.form _ _ _ _ (by rw [hx]; rfl))
  have apart : (M.reading ⟨fun _ => none, []⟩).apart = M.apart := by
    funext f
    refine propext ⟨fun h => h.2.2, fun h1 => ⟨?_, bare_definition f, h1⟩⟩
    cases hx : f.variable? with
    | none => rfl
    | some => exact absurd h1 (h.apart _ (by rw [hx]; rfl))
  have scalar : ∀ f ps t vs r, (M.reading ⟨fun _ => none, []⟩).scalar f ps t vs r ↔ M.scalar f ps t vs r := by
    intro f ps t vs r
    simp only [Meaning.reading, bare_definition]
    cases hx : f.variable? with
    | none => exact Iff.rfl
    | some n =>
      refine ⟨?_, fun h1 => absurd h1 (h.scalar _ _ _ _ _ (by rw [hx]; rfl))⟩
      rintro (⟨-, _, h1, -⟩ | ⟨g, is, -, -, h1, -⟩)
      · cases h1
      · exact absurd h1 (h.inside _ _)
  have inside : ∀ f is, (M.reading ⟨fun _ => none, []⟩).inside f is ↔ M.inside f is := by
    intro f is; simp only [Meaning.reading, bare_definition]
  rw [e]
  exact ⟨⟨fun f ps t vs r => (scalar f ps t vs r).2, form, rfl, rfl, rfl, rfl, rfl, apart, fun f is => (inside f is).2⟩,
    ⟨fun f ps t vs r => (scalar f ps t vs r).1, form.symm, rfl, rfl, rfl, rfl, rfl, apart.symm, fun f is => (inside f is).1⟩⟩

theorem reads_unnamed {f : Fn} (h : f.variable?.isSome = true) : ∃ s, f.name = "Flowtract:" ++ s := by
  unfold Fn.variable? at h
  split at h
  · rename_i h1
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 h1
    refine ⟨"$variable:" ++ String.ofList t, String.toList_inj.1 ?_⟩
    rw [← ht, String.toList_append, String.toList_append, String.toList_ofList]; simp [variablePrefix]
  · cases h

theorem reads_none {f : Fn} (h : f.variable?.isSome = true) {l : List String} (hl : (l.all fun n => !variablePrefix.toList.isPrefixOf n.toList) = true) : f.name ∉ l := by
  intro hm
  have := List.all_eq_true.1 hl _ hm
  unfold Fn.variable? at h
  split at h
  · rename_i h1; rw [h1] at this; cases this
  · cases h

/-- 意味: 名前が、変数を読むことを表す名前の始まりを持たないこと。 -/
private def Away (n : String) : Prop := (['F', 'l', 'o', 'w', 't', 'r', 'a', 'c', 't', ':', '$', 'v', 'a', 'r'].isPrefixOf n.toList) = false

private theorem away_made (s : String) : Away ("GoogleSQL:" ++ s) := by unfold Away; rw [String.toList_append]; rfl

/-- For a name that is written out. Its characters are compared: that the kernel takes a text apart by itself is slow and needs much memory. -/
private theorem away_text {l : List Char} (h : ['F', 'l', 'o', 'w', 't', 'r', 'a', 'c', 't', ':', '$', 'v', 'a', 'r'].isPrefixOf l = false) : Away (String.ofList l) := by
  unfold Away; rw [String.toList_ofList]; exact h

private theorem ops_away : ∀ x ∈ ops, Away x.1.1 := by
  have made {α : Type} (l : List (String × α)) (f : String × α → Op) : ∀ x ∈ l.map (fun y => (("GoogleSQL:" ++ y.1, ([] : List Int)), f y)), Away x.1.1 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact away_made _
  have parts (l : List String) (ps : GoogleSql.Core.TimePart → Bool) (op : GoogleSql.Core.TimePart → Op) : ∀ x ∈ perPart l ps op, Away x.1.1 := by
    intro x hx
    obtain ⟨n, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact away_made _
  have h1 : ∀ x ∈ textOps, Away x.1.1 := by
    unfold textOps
    repeat refine List.forall_mem_cons.2 ⟨away_text rfl, ?_⟩
    exact List.forall_mem_nil _
  have h2 : ∀ x ∈ timeOps, Away x.1.1 := by
    unfold timeOps
    repeat refine List.forall_mem_append.2 ⟨?_, parts _ _ _⟩
    refine List.forall_mem_append.2 ⟨?_, made _ _⟩
    repeat refine List.forall_mem_append.2 ⟨?_, parts _ _ _⟩
    exact parts _ _ _
  have h3 : ∀ x ∈ numberOps, Away x.1.1 := by
    unfold numberOps
    repeat refine List.forall_mem_cons.2 ⟨away_text rfl, ?_⟩
    exact List.forall_mem_nil _
  have h4 : ∀ x ∈ arrOps ++ castOps, Away x.1.1 := by
    unfold arrOps castOps
    repeat refine List.forall_mem_cons.2 ⟨away_text rfl, ?_⟩
    exact List.forall_mem_nil _
  have h5 : ∀ x ∈ otherOps, Away x.1.1 := by
    unfold otherOps
    refine List.forall_mem_append.2 ⟨made _ _, ?_⟩
    repeat refine List.forall_mem_cons.2 ⟨away_text rfl, ?_⟩
    exact List.forall_mem_nil _
  unfold ops
  rw [List.append_assoc _ arrOps castOps]
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2
    ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, h1⟩, h2⟩, h3⟩, h4⟩, made _ _⟩, h5⟩, made _ _⟩, made _ _⟩, made _ _⟩
  repeat refine List.forall_mem_cons.2 ⟨away_text rfl, ?_⟩
  exact List.forall_mem_nil _

theorem reads_away {f : Fn} (h : f.variable?.isSome = true) (ha : Away f.name) : False := by
  unfold Fn.variable? at h
  split at h
  · rename_i h1
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 h1
    unfold Away at ha
    rw [← ht] at ha
    simp [variablePrefix] at ha
  · cases h

/-- 題名: 契約と解析器の関数から成る意味は、変数を読むことを表す名前に、何の意味も与えない

変数:
* `D` — 宣言
* `cs` — 契約の並び
* `w` — 環境と、外部の処理の答え
* `node` — 文の名前 -/
theorem meaning_noReads {D : Decls} {cs : List Translate.ContractDecl} (hD : D.externs = Translate.externs cs) (w : GoogleSql.Core.World) (node : String) : NoReads (meaning D w node) := by
  have ext : ∀ f : Fn, f.variable?.isSome = true → D.extern? f.name f.sig = none := by
    intro f hf
    obtain ⟨s, hs⟩ := reads_unnamed hf
    unfold Decls.extern?
    refine Option.map_eq_none_iff.2 (List.find?_eq_none.2 fun e he h => ?_)
    have h1 : e.name = f.name := (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1).1
    rw [hD] at he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 he
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
      exact Translate.answered_not_builtin hr (.tail _ (.head _)) s (h1.trans hs)
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 he
      have h2 := congrArg String.toList (h1.trans hs)
      simp only [Translate.ownExtern, Translate.ownAnswered, String.toList_append] at h2
      simp at h2
  have call : ∀ f : Fn, f.variable?.isSome = true → scalarCallee D f = none := by
    intro f hf; unfold scalarCallee; rw [ext f hf]; rfl
  have fresh : ∀ f : Fn, f.variable?.isSome = true → freshOf f.name = none := by
    intro f hf
    cases h : freshOf f.name with
    | none => rfl
    | some => exact absurd (lookup_mem (l := freshNames) h) (reads_none hf (by decide +kernel))
  have op : ∀ f : Fn, f.variable?.isSome = true → ∀ ps, opOf f.name ps = none := by
    intro f hf ps
    cases h : opOf f.name ps with
    | none => rfl
    | some =>
      have h1 := GoogleSql.Tree.lookup_mem.1 (show (ops.lookup (f.name, ps)).isSome = true by unfold opOf at h; rw [h]; rfl)
      obtain ⟨x, hx, e⟩ := List.mem_map.1 h1
      exact (reads_away hf (show Away f.name by rw [show f.name = x.1.1 by rw [e]]; exact ops_away x hx)).elim
  have typed : ∀ f : Fn, f.variable?.isSome = true → typedOf f = none := by
    intro f hf
    have hn := reads_none hf (l := ["GoogleSQL:$cast_format", "GoogleSQL:$type_length", "GoogleSQL:$type_digits", "GoogleSQL:$json_field", "GoogleSQL:$column_limits", "GoogleSQL:typeof", "GoogleSQL:error",
      "GoogleSQL:date", "GoogleSQL:to_json", "GoogleSQL:to_json_string", "GoogleSQL:json_array", "GoogleSQL:json_object", "GoogleSQL:json_set", "GoogleSQL:json_array_append", "GoogleSQL:json_array_insert",
      "GoogleSQL:format", "GoogleSQL:contains_substr", "GoogleSQL:regexp_extract_groups", "GoogleSQL:array_slice", "GoogleSQL:range_bucket"]) (by decide +kernel)
    cases h : typedOf f with
    | none => rfl
    | some g =>
      unfold typedOf at h
      obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ts, -, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      all_goals first | (rename_i e; exact absurd (by rw [e]; simp) hn) | cases h
  refine ⟨fun f ps t vs r hf h => ?_, fun f ps rs r hf h => ?_, fun f hf h => ?_, fun _ _ h => h⟩
  · simp only [meaning, call f hf, fresh f hf] at h
    obtain ⟨o, h, -⟩ := h
    simp only [calledFor, typed f hf, calledOp, op f hf, Option.bind_none] at h
    cases h
  · obtain ⟨-, -, -, o, h, -⟩ := h
    rw [op f hf] at h; cases h
  · have := h.2; rw [call f hf] at this; cases this

end Flowtract.Whole

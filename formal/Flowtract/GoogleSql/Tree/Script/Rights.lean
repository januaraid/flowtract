import Flowtract.GoogleSql.Tree.Script.Notes

/-!
# Flowtract.GoogleSql.Tree.Script.Rights — what a statement about rights or settings says, once it is passed over

GRANT and the ALTER of descriptions change neither rows nor columns, so that they give no command. What is said here is what the reading demands of them
before it passes them over: which right may be given on what, and which object the statement may name.
-/

namespace Flowtract.GoogleSql.Tree

open Flowtract.Proto (Msg)

/-- 意味: 役割 `role` を、種類 `kind` の対象に与えてよいこと。BigQuery が定めた役割の一覧（`roleTable`）にあり、文書がその役割を与える対象に、その種類が入るか、
組織かプロジェクトが自分で定義した役割である。

コンストラクタ:
* `predefined` — BigQuery が定めた役割。`kinds` は、それを与えられる対象の種類
* `own` — 組織かプロジェクトが定義した役割。例: `projects/my-project/roles/analyst` -/
inductive MayGrant (role kind : String) : Prop
  | predefined {kinds : List String} : (role, kinds) ∈ roleTable → kind ∈ kinds → MayGrant role kind
  | own : isOwnRole role = true → MayGrant role kind

theorem mem_of_lookup {α : Type} {l : List (String × α)} {k : String} {v : α} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      exact (beq_iff_eq.1 e) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- 題名: 断られない権限では、対象の種類は GRANT の文書が挙げるもので、どの役割も、その種類の対象に与えてよいものである

述べていないこと: 役割の一覧（`roleTable`）が、公式文書のとおりであること。組織かプロジェクトが定義した役割が、どの権限を含むか。後の方は、外部で確認する前提（`rolesNotes`）である。

変数:
* `kind` — 対象の種類。例: `TABLE`
* `roles` — 与える役割の一覧
* `r` — その中の 1 つ。例: `roles/bigquery.dataViewer` -/
theorem grantRefusal_allowed {kind : String} {roles : List String} (h : grantRefusal kind roles = none) :
    kind ∈ grantKinds ∧ ∀ r ∈ roles, MayGrant r kind := by
  unfold grantRefusal at h
  split at h
  · cases h
  · rename_i hk
    refine ⟨by simpa using hk, fun r hr => ?_⟩
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hf
        have h1 := List.find?_eq_none.1 hf r hr
        have h2 := List.findSome?_eq_none_iff.1 h r hr
        cases ho : isOwnRole r with
        | true => exact .own ho
        | false =>
          cases hl : roleTable.lookup r with
          | none =>
            refine absurd ?_ h1
            have : r ∉ plainRoles := fun hm => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
              exact absurd (List.lookup_eq_none_iff.1 hl x hx) (by simp)
            simp [this, ho]
          | some kinds =>
            rw [hl] at h2
            dsimp only at h2
            split at h2
            · rename_i hm
              exact .predefined (mem_of_lookup hl) (by simpa using hm)
            · cases h2

/-- 意味: 読み飛ばす文が、対象の名前 `name` と種類 `kind` を、文の前に見えるもの `s` のもとで、正しく呼んでいること。

* `there` — テーブルとビューのうち、このスクリプトが消したか、まだ作っていないと分かっているものは、IF EXISTS と書いた文（`quiet`）だけが名指す
* `whole` — テーブルとビューの名前は、見えているテーブルのものか、このスクリプトが消したか、まだ作っていないものか、プロジェクト、データセット、名前の
  3 つを持つものである。最後のものは、プロジェクトが作るものと比べられる
* `same` — 見えているテーブルを、ほかの種類として扱わない。ノード自身のテーブルの種類は、すべてのノードを読んだ後に比べる（`Translate.kindFault?`） -/
structure RightlyCalled (s : Scope) (name kind : String) (quiet : Bool) : Prop where
  there : kind ∈ tableKinds → quiet = false → s.lacks name = false
  whole : kind ∈ tableKinds → (s.table? name).isSome = true ∨ s.lacks name = true ∨ (Analyzer.nameParts? name).isSome = true
  same : (s.table? name).isSome = true → kind = "TABLE" ∨ name = s.target

/-- 意味: GRANT か、設定だけを変える ALTER の、対象の名前、文に書かれた種類、対象が無くてもよいか（IF EXISTS）。ほかの文では「なし」。 -/
def RawStmt.passing? : RawStmt → Option (String × String × Bool)
  | .access false (_, object, path, _) => some (pathName path, (" ".intercalate object).map Char.toUpper, false)
  | .alter view (path, actions, quiet) => if actions.all (·.only?.isSome) then some (pathName path, if view then "VIEW" else "TABLE", quiet.getD false) else none
  | .options path _ quiet => some (pathName path, "TABLE", quiet.getD false)
  | _ => none

theorem passOver_named {s : Scope} {what name : String} {notes : List String} {kind : String} {quiet : Bool} {r : List Command × Scope}
    (h : s.passOver what name notes kind quiet = .ok r) : RightlyCalled s name kind quiet := by
  unfold Scope.passOver at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        refine ⟨fun hk hq => ?_, fun hk => ?_, fun ht => ?_⟩
        · have hk : tableKinds.contains kind = true := by simpa using hk
          have h1 : ¬ s.lacks name = true := fun hl => h1 (by simp only [hk, hq, hl, Bool.not_false, Bool.and_self])
          exact Bool.eq_false_iff.2 h1
        · have hk : tableKinds.contains kind = true := by simpa using hk
          cases a : s.table? name with
          | some _ => exact .inl rfl
          | none =>
            cases b : s.lacks name with
            | true => exact .inr (.inl rfl)
            | false =>
              cases c : Analyzer.nameParts? name with
              | some _ => exact .inr (.inr rfl)
              | none => exact absurd (by rw [hk, a, b, c]; rfl) h2
        · refine Classical.byContradiction fun hn => h3 ?_
          have hn := not_or.1 hn
          simp [hn.1, hn.2, ht]

theorem demanding_isSome (s : Scope) (name m : String) (os : List RawOption) : ((s.demanding name os).table? m).isSome = (s.table? m).isSome := by
  unfold Scope.demanding Scope.table?
  rw [List.find?_map, Option.isSome_map]
  refine congrArg (fun p => (s.tables.find? p).isSome) (funext fun t => ?_)
  dsimp only [Function.comp]
  split <;> rfl

/-- That a statement has recorded the demand of a table changes neither which tables there are nor what they are called. -/
theorem RightlyCalled.undemanding {s : Scope} {name kind : String} {quiet : Bool} {os : List RawOption} (h : RightlyCalled (s.demanding name os) name kind quiet) :
    RightlyCalled s name kind quiet := by
  have e : (s.demanding name os).lacks name = s.lacks name := by
    unfold Scope.lacks
    rw [← Option.not_isSome, ← Option.not_isSome, demanding_isSome]; rfl
  obtain ⟨h1, h2, h3⟩ := h
  rw [e] at h1 h2
  rw [demanding_isSome] at h2 h3
  exact ⟨h1, h2, h3⟩

theorem setOptions_named {s : Scope} {place : Option String} {view : Bool} {name : String} {actions : List RawAction} {quiet : Bool} {r : List Command × Scope}
    (h : s.setOptions place view name actions quiet = .ok r) : RightlyCalled s name (if view then "VIEW" else "TABLE") quiet := by
  unfold Scope.setOptions at h
  dsimp only at h
  split at h
  · cases h
  · replace h := (withReasons_ok.1 h).2
    obtain ⟨_, -, h⟩ := bind_ok.1 h
    refine RightlyCalled.undemanding (os := actions.flatMap (·.only?.getD [])) ?_
    have := passOver_named h
    unfold Scope.fades at this
    split at this <;> exact ⟨this.1, this.2, this.3⟩

/-- 題名: 読めた GRANT は、文書が挙げる種類の対象に、与えてよい役割だけを、定数で書いた相手に与える。REVOKE は、どれも読めない

変数:
* `s`、`s'` — 文の前と後に見えるもの
* `place` — 文の場所
* `joined` — ソースの行に値を足す変数のテーブル
* `cs` — 残る文
* `revoke` — REVOKE であること
* `roles` — 役割の一覧
* `object` — 対象の種類の語。例: `external`、`table`
* `path` — 対象の名前の部分
* `who` — 相手 -/
theorem commands_granted {s s' : Scope} {place : Option String} {joined : List (Col × String)} {revoke : Bool} {roles object path : List String} {who : List Kept}
    {cs : List Command} (h : (RawStmt.access revoke (roles, object, path, who)).commands s place joined = .ok (cs, s')) :
    revoke = false ∧ (" ".intercalate object).map Char.toUpper ∈ grantKinds ∧ (∀ r ∈ roles, MayGrant r ((" ".intercalate object).map Char.toUpper)) ∧
      ∀ w ∈ who, w.isConstant = true := by
  cases revoke with
  | true => cases h
  | false =>
    unfold RawStmt.commands at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hg
      split at h
      · cases h
      · rename_i hw
        have hg := grantRefusal_allowed (Option.eq_none_iff_forall_ne_some.2 fun x hx => hg x hx)
        exact ⟨rfl, hg.1, hg.2, List.all_eq_true.1 (by simpa using hw)⟩

/-- 題名: 読めた GRANT と、設定だけを変える ALTER は、対象の名前と種類を、文の前に見えるもののとおりに呼んでいる

変数:
* `s`、`s'` — 文の前と後に見えるもの
* `place` — 文の場所
* `joined` — ソースの行に値を足す変数のテーブル
* `st` — 文。例: `GRANT … ON TABLE p.d.t`
* `cs` — 残る文
* `x` — 対象の名前、文に書かれた種類、IF EXISTS と書かれているか -/
theorem commands_named {s s' : Scope} {place : Option String} {joined : List (Col × String)} {st : RawStmt} {cs : List Command}
    (h : st.commands s place joined = .ok (cs, s')) {x : String × String × Bool} (hx : st.passing? = some x) : RightlyCalled s x.1 x.2.1 x.2.2 := by
  unfold RawStmt.commands at h
  split at h
  case h_12 =>
    cases hx
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact passOver_named h
  case h_13 view path actions quiet =>
    unfold RawStmt.passing? at hx
    dsimp only at hx
    split at hx
    · rename_i ha
      cases hx
      rw [ite_eq_left ha] at h
      exact setOptions_named h
    · cases hx
  case h_14 => cases hx; exact setOptions_named h
  all_goals cases hx

/-- 意味: 読み終えた文が、GRANT か、設定だけを変える ALTER なら、与える権限と対象が、次のとおりであること。

* `revoked` — REVOKE は無い
* `granted` — GRANT は、文書が挙げる種類の対象に、与えてよい役割だけを、定数で書いた相手に与える
* `named` — 対象の名前と種類は、文の前に見えるもの `s` のとおりである -/
structure RawStmt.RightsClear (s : Scope) (st : RawStmt) : Prop where
  revoked : ∀ g, st ≠ .access true g
  granted : ∀ roles object path who, st = .access false (roles, object, path, who) → (" ".intercalate object).map Char.toUpper ∈ grantKinds ∧
    (∀ r ∈ roles, MayGrant r ((" ".intercalate object).map Char.toUpper)) ∧ ∀ w ∈ who, w.isConstant = true
  named : ∀ name kind quiet, st.passing? = some (name, kind, quiet) → RightlyCalled s name kind quiet

theorem item_rights {env : Env} {s : Scope} {it : Script.Item} {ddl : Bool} {m : Msg} {r : List Command × Scope} {st : RawStmt} {joined : List (Col × String)}
    (h : it.read env s m = .ok r) (hk : it.kind = .statement ddl) (hr : it.raw env s m = .ok (st, joined)) : st.RightsClear s := by
  obtain ⟨y, h1, -, -⟩ := item_passes h
  unfold Script.Item.steps at h1
  simp only [hk] at h1
  obtain ⟨a, e1, h1⟩ := bind_ok.1 h1
  cases hr.symm.trans e1
  obtain ⟨⟨cs, s'⟩, e2, -⟩ := bind_ok.1 h1
  obtain ⟨cs, e2, -⟩ := told_commands e2
  dsimp only at e2
  have same (hs : ∀ f, st ≠ .function f) : st.commands s it.place joined = .ok (cs, s') := coded_same (env := env) (node := s.target) hs ▸ e2
  refine ⟨fun g e => ?_, fun roles object path who e => ?_, fun name kind quiet hx => commands_named (same fun f e => by subst e; cases hx) hx⟩
  · subst e; cases (commands_granted (same nofun)).1
  · subst e; exact (commands_granted (same nofun)).2

end Flowtract.GoogleSql.Tree

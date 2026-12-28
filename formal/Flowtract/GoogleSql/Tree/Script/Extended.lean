import Flowtract.GoogleSql.Tree.Script.Plan
import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Extended — what Flowtract may add to the statements of a script

The statements of a goal are those that were read, and between them there can be statements of Flowtract itself. `Adds` lists their kinds, and there is no other: `Extended` says that every statement that was
read is still there, once and in its order, and that everything beside them is of one of these kinds. `Due` says for which tables and keys: a loss only for an expiration of the table it is about, a copy only of a
table whose content is not the script's alone, a check only of a key that is known. The checks of keys and the copies for ROLLBACK that belong to a statement are part of what is read of that statement
(`Scope.keyChecks`), and are no addition in this sense. That the two functions that add statements (`Script.commands`, `operationCommands`) do nothing else: Translate/Added.lean.
-/

namespace Flowtract.GoogleSql.Tree

/-- **What there is to add for.**

意味: 文を加える理由になるもの。
* `expires` — テーブル `n` に、期限 `e` があること
* `outside` — 文が読むだけのテーブルの、消えうる行
* `copies` — テーブル `n` を変える文が、写しを変えること
* `keys` — テーブル `n` に、キー `k` が宣言されていること -/
structure Due where
  expires : String → Schema.Expiry → Prop
  outside : Fading → Prop
  copies : String → Prop
  keys : String → TableKey → Prop

/-- 意味: `f` が、テーブル `t` から、その期限のどれかで消えうる行であること。 -/
def Due.Gone (D : Due) (t : Target) (f : Fading) : Prop := ∃ e, D.expires t.name e ∧ t.fading e = some f

/-- 意味: 文 `c` の代わりに置いた文。期限で行が消えるテーブルを読む走査を、消えうる行が欠けていてもよいものに替えたか、ほかの者も書くテーブルの代わりに、直前に作った写しを変えるものに替えたもの。何も替えないものを含む。
* `same` — 文のまま
* `lossy` — 期限のあるテーブルの、消えうる行 `es` について、走査を替えたもの
* `copied` — テーブル `n` の代わりに、その写しを使うもの -/
inductive Reread (D : Due) (c : Command) : Command → Prop
  | same : Reread D c c
  | lossy {a : Command} {es : List Fading} : (∀ f ∈ es, D.outside f ∨ ∃ t, D.Gone t f) → Reread D c a → Reread D c (a.lossy es)
  | copied {a : Command} {n : String} : D.copies n → Reread D c a → Reread D c (a.rename (toCopy n))

/-- 意味: 読んだ文のほかに、Flowtract が加える文の種類。どれも、`D` にある理由によるもの。
* `loss` — テーブル `t` から、その期限で消えうる行 `f` のどれを消してもよい DELETE
* `copy` — ほかの者も書くテーブル `t` の、その時の行の写しを作る CREATE TABLE
* `check` — テーブル `t` の行が、宣言されたキー `k` を守ることを確かめる文
* `reread` — これらの文の、読むテーブルか変えるテーブルを、`Reread` のとおりに替えたもの -/
inductive Adds (D : Due) : Command → Prop
  | loss {t : Target} {f : Fading} : D.Gone t f → Adds D (t.loseRows f)
  | copy {t : Target} : D.copies t.name → Adds D (.create (copyName t.name) .replace true t.all)
  | check {s : Scope} {t : String} {cols : List (String × Option Ty)} {k : TableKey} {c : Command} : D.keys t k → s.checkOf t cols k = some c → Adds D c
  | reread {a c : Command} : Adds D a → Reread D a c → Adds D c

/-- 意味: 並び `all` が、文の並び `cs` のどれをも、その順に 1 回ずつ（`Reread` のとおりに替えて）含み、そのほかには、`Adds` の種類の文だけを含むこと。
* `nil` — どちらも空
* `kept` — `cs` の次の文が、`all` の次の文である
* `added` — `all` の次の文は、加えたものである -/
inductive Extended (D : Due) : List Command → List Command → Prop
  | nil : Extended D [] []
  | kept {c a : Command} {cs as : List Command} : Reread D c a → Extended D cs as → Extended D (c :: cs) (a :: as)
  | added {a : Command} {cs as : List Command} : Adds D a → Extended D cs as → Extended D cs (a :: as)

variable {D : Due}

theorem Extended.refl : ∀ cs : List Command, Extended D cs cs
  | [] => .nil
  | _ :: cs => .kept .same (Extended.refl cs)

theorem Extended.before {l cs as : List Command} (h : ∀ a ∈ l, Adds D a) (hs : Extended D cs as) : Extended D cs (l ++ as) := by
  induction l with
  | nil => exact hs
  | cons a l ih => exact .added (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem Extended.append {cs as ds bs : List Command} (h : Extended D cs as) (h' : Extended D ds bs) : Extended D (cs ++ ds) (as ++ bs) := by
  induction h with
  | nil => exact h'
  | kept h1 _ ih => exact .kept h1 ih
  | added h1 _ ih => exact .added h1 ih

theorem Extended.after {l cs as : List Command} (h : ∀ a ∈ l, Adds D a) (hs : Extended D cs as) : Extended D cs (as ++ l) := by
  have := hs.append (Extended.before h .nil)
  rwa [List.append_nil, List.append_nil] at this

theorem Extended.split {cs : List Command} : ∀ {as bs : List Command}, Extended D cs (as ++ bs) → ∃ c1 c2, cs = c1 ++ c2 ∧ Extended D c1 as ∧ Extended D c2 bs
  | [], _, h => ⟨[], cs, rfl, .nil, h⟩
  | _ :: _, _, h => by
    cases h with
    | kept h1 h2 =>
      obtain ⟨c1, c2, rfl, h3, h4⟩ := Extended.split h2
      exact ⟨_ :: c1, c2, rfl, .kept h1 h3, h4⟩
    | added h1 h2 =>
      obtain ⟨c1, c2, rfl, h3, h4⟩ := Extended.split h2
      exact ⟨c1, c2, rfl, .added h1 h3, h4⟩

theorem Extended.renamed {n : String} (hn : D.copies n) {cs as : List Command} (h : Extended D cs as) : Extended D cs (as.map (·.rename (toCopy n))) := by
  induction h with
  | nil => exact .nil
  | kept h1 _ ih => exact .kept (.copied hn h1) ih
  | added h1 _ ih => exact .added (.reread h1 (.copied hn .same)) ih

theorem Reread.lossyAll {c : Command} : ∀ {ess : List (List Fading)} {a : Command}, (∀ es ∈ ess, ∀ f ∈ es, D.outside f ∨ ∃ t, D.Gone t f) → Reread D c a → Reread D c (a.lossyAll ess)
  | [], _, _, h => h
  | es :: ess, a, hd, h => Reread.lossyAll (ess := ess) (a := a.lossy es) (fun x hx => hd x (.tail _ hx)) (.lossy (hd es (.head _)) h)

/-- What is known of a table is known under its own name. -/
theorem Command.leaves_named {n : String} {t : Option Target} (h : ∀ x, t = some x → x.name = n) : ∀ (c : Command), ∀ x, c.leaves n t = some x → x.name = n
  | .dml u _, x, hx => by
    unfold Command.leaves at hx
    split at hx
    · rename_i e; cases hx; exact e
    · exact h x hx
  | .create .., x, hx | .empty .., x, hx => by
    unfold Command.leaves at hx
    split at hx
    · split at hx
      · exact h x hx
      · cases hx; rfl
    · exact h x hx
  | .drop .., x, hx => by
    unfold Command.leaves at hx
    split at hx
    · cases hx
    · exact h x hx
  | .set .., x, hx | .assert _, x, hx | .query .., x, hx => h x hx
  | .gated _ c, x, hx => c.leaves_named h x hx

/-- **The losses that are written are those of the expirations of the tables they are about.** -/
theorem Extended.planOf {ws names : List String} {age : String → Schema.Expiry} {outs : List Fading} {cs as : List Command} (h : Extended D cs as)
    (ha : ∀ n ∈ names, ∀ t : Target, t.name = n → ∀ f, t.fading (age n) = some f → D.Gone t f) (ho : ∀ f ∈ outs, D.outside f) :
    ∀ k : Known, (∀ n x, k.table n = some x → x.name = n) → Extended D cs ((planOf ws names age outs k as).flatMap Frame.written) := by
  have within : ∀ k : Known, (∀ n x, k.table n = some x → x.name = n) → ∀ es ∈ [addedIn names age outs k], ∀ f ∈ es, D.outside f ∨ ∃ t, D.Gone t f := by
    intro k hk es he f hf
    cases List.mem_singleton.1 he
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨n, hn, hf⟩ := List.mem_flatMap.1 hf
      obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hf)
      exact .inr ⟨t, ha n hn t (hk n t h1) f h2⟩
    · exact .inl (ho f (List.mem_filter.1 hf).1)
  have after : ∀ (k : Known) (c : Command), (∀ n x, k.table n = some x → x.name = n) → ∀ a ∈ (addedAfter names age k c).map fun x => x.1.loseRows x.2, Adds D a := by
    intro k c hk a hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    unfold addedAfter at hx
    split at hx
    · cases hx
    · obtain ⟨n, hn, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hx)
      obtain ⟨f, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      exact .loss (ha n hn t (c.leaves_named (hk n) t h1) f h3)
  have next : ∀ (k : Known) (c : Command), (∀ n x, k.table n = some x → x.name = n) → ∀ n x, (k.after ws c).table n = some x → x.name = n :=
    fun k c hk n x hx => c.leaves_named (hk n) x hx
  induction h with
  | nil => exact fun _ _ => .nil
  | kept h1 _ ih => exact fun k hk => .kept (.lossyAll (within k hk) h1) (.before (after k _ hk) (ih _ (next k _ hk)))
  | added h1 _ ih => exact fun k hk => .added (.reread h1 (.lossyAll (within k hk) .same)) (.before (after k _ hk) (ih _ (next k _ hk)))

theorem Extended.onCopies {ws : List String} (hw : ∀ w ∈ ws, D.copies w) : ∀ {as part cs : List Command}, Extended D cs (part ++ as) → Extended D cs (onCopies ws part as)
  | [], _, _, h => by rwa [List.append_nil] at h
  | a :: as, part, cs, h => by
    have e : part ++ a :: as = (part ++ [a]) ++ as := by simp
    unfold GoogleSql.Tree.onCopies
    split
    · exact Extended.onCopies hw (e ▸ h)
    · obtain ⟨c1, c2, rfl, h1, h2⟩ := Extended.split (e ▸ h)
      split
      · rename_i t ht
        have := hw _ (List.contains_iff_mem.1 (Option.filter_eq_some_iff.1 ht).2)
        exact .added (.copy this) ((h1.renamed this).append (Extended.onCopies hw (part := []) h2))
      · rw [show ∀ l, part ++ a :: l = (part ++ [a]) ++ l from fun _ => by simp]
        exact h1.append (Extended.onCopies hw (part := []) h2)

end Flowtract.GoogleSql.Tree

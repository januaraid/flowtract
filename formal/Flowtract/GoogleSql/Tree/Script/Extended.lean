import Flowtract.GoogleSql.Tree.Script.Lossy
import Flowtract.GoogleSql.Tree.Script.Shared
import Flowtract.GoogleSql.Tree.Script.Read

/-!
# Flowtract.GoogleSql.Tree.Script.Extended — what Flowtract may add to the statements of a script

The statements of a goal are those that were read, and between them there can be statements of Flowtract itself. `Adds` lists their kinds, and there is no other: `Extended` says that every statement that was
read is still there, once and in its order, and that everything beside them is of one of these kinds. That the two functions that add statements (`Script.commands`, `operationCommands`) do nothing else: Translate/Added.lean.
-/

namespace Flowtract.GoogleSql.Tree

/-- 意味: 文 `c` の代わりに置いた文。期限で行が消えるテーブルを読む走査を、消えうる行が欠けていてもよいものに替えたか、ほかの者も書くテーブルの代わりに、直前に作った写しを変えるものに替えたもの。何も替えないものを含む。
* `same` — 文のまま
* `lossy` — 期限のあるテーブル `es` を読む走査を替えたもの
* `copied` — テーブル `n` の代わりに、その写しを使うもの -/
inductive Reread (c : Command) : Command → Prop
  | same : Reread c c
  | lossy {a : Command} (es : List Fading) : Reread c a → Reread c (a.lossy es)
  | copied {a : Command} (n : String) : Reread c a → Reread c (a.rename (toCopy n))

/-- 意味: 書かれた文のほかに、Flowtract が加える文の種類。
* `loss` — 期限で消えうる行のどれを消してもよい DELETE
* `copy` — ほかの者も書くテーブル `t` の、その時の行の写しを作る CREATE TABLE
* `check` — テーブル `t` の行が、キー `k` を守ることを確かめる文
* `reread` — これらの文の、読むテーブルか変えるテーブルを、`Reread` のとおりに替えたもの -/
inductive Adds : Command → Prop
  | loss {e : Schema.Expiry} {now : Option Target} {c : Command} : c ∈ lossNow e now → Adds c
  | copy (t : Target) : Adds (.create (copyName t.name) .replace true t.all)
  | check {s : Scope} {t : ScopeTable} {k : TableKey} {c : Command} : s.keyCheck t k = some c → Adds c
  | reread {a c : Command} : Adds a → Reread a c → Adds c

/-- 意味: 並び `all` が、文の並び `cs` のどれをも、その順に 1 回ずつ（`Reread` のとおりに替えて）含み、そのほかには、`Adds` の種類の文だけを含むこと。
* `nil` — どちらも空
* `kept` — `cs` の次の文が、`all` の次の文である
* `added` — `all` の次の文は、加えたものである -/
inductive Extended : List Command → List Command → Prop
  | nil : Extended [] []
  | kept {c a : Command} {cs as : List Command} : Reread c a → Extended cs as → Extended (c :: cs) (a :: as)
  | added {a : Command} {cs as : List Command} : Adds a → Extended cs as → Extended cs (a :: as)

theorem Extended.refl : ∀ cs : List Command, Extended cs cs
  | [] => .nil
  | _ :: cs => .kept .same (Extended.refl cs)

theorem Extended.before {l cs as : List Command} (h : ∀ a ∈ l, Adds a) (hs : Extended cs as) : Extended cs (l ++ as) := by
  induction l with
  | nil => exact hs
  | cons a l ih => exact .added (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem Extended.append {cs as ds bs : List Command} (h : Extended cs as) (h' : Extended ds bs) : Extended (cs ++ ds) (as ++ bs) := by
  induction h with
  | nil => exact h'
  | kept h1 _ ih => exact .kept h1 ih
  | added h1 _ ih => exact .added h1 ih

theorem Extended.after {l cs as : List Command} (h : ∀ a ∈ l, Adds a) (hs : Extended cs as) : Extended cs (as ++ l) := by
  have := hs.append (Extended.before h .nil)
  rwa [List.append_nil, List.append_nil] at this

theorem Extended.split {cs : List Command} : ∀ {as bs : List Command}, Extended cs (as ++ bs) → ∃ c1 c2, cs = c1 ++ c2 ∧ Extended c1 as ∧ Extended c2 bs
  | [], _, h => ⟨[], cs, rfl, .nil, h⟩
  | _ :: _, _, h => by
    cases h with
    | kept h1 h2 =>
      obtain ⟨c1, c2, rfl, h3, h4⟩ := Extended.split h2
      exact ⟨_ :: c1, c2, rfl, .kept h1 h3, h4⟩
    | added h1 h2 =>
      obtain ⟨c1, c2, rfl, h3, h4⟩ := Extended.split h2
      exact ⟨c1, c2, rfl, .added h1 h3, h4⟩

theorem Extended.renamed {n : String} {cs as : List Command} (h : Extended cs as) : Extended cs (as.map (·.rename (toCopy n))) := by
  induction h with
  | nil => exact .nil
  | kept h1 _ ih => exact .kept (.copied n h1) ih
  | added h1 _ ih => exact .added (.reread h1 (.copied n .same)) ih

theorem Extended.withLoss {es : List Fading} {e : Schema.Expiry} {n : String} {cs as : List Command} (h : Extended cs as) :
    ∀ now, Extended cs (withLoss es e n now as) := by
  induction h with
  | nil => exact fun _ => .nil
  | kept h1 _ ih =>
    refine fun now => .kept (.lossy _ h1) (.before (fun a ha => ?_) (ih _))
    split at ha
    · cases ha
    · exact .loss ha
  | added h1 _ ih =>
    refine fun now => .added (.reread h1 (.lossy _ .same)) (.before (fun a ha => ?_) (ih _))
    split at ha
    · cases ha
    · exact .loss ha

theorem Extended.onCopies {ws : List String} : ∀ {as part cs : List Command}, Extended cs (part ++ as) → Extended cs (onCopies ws part as)
  | [], _, _, h => by rwa [List.append_nil] at h
  | a :: as, part, cs, h => by
    have e : part ++ a :: as = (part ++ [a]) ++ as := by simp
    unfold GoogleSql.Tree.onCopies
    split
    · exact Extended.onCopies (e ▸ h)
    · obtain ⟨c1, c2, rfl, h1, h2⟩ := Extended.split (e ▸ h)
      split
      · exact .added (.copy _) (h1.renamed.append (Extended.onCopies (part := []) h2))
      · rw [show ∀ l, part ++ a :: l = (part ++ [a]) ++ l from fun _ => by simp]
        exact h1.append (Extended.onCopies (part := []) h2)

end Flowtract.GoogleSql.Tree

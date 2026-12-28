import Flowtract.Whole.Bare
import Flowtract.GoogleSql.Tree.Script.Moved
import Flowtract.GoogleSql.Tree.Script.Steps
import Flowtract.Verify.EndToEnd

/-!
# Flowtract.Whole.OneSql — the statement that makes a table, and the SQL a verification speaks about

A verification is about the trees of a delivered translation (`Verify.SqlRun`). A run is about the statement a job runs. For a pipeline of one node with one query both permit the same results, where the tables the statement names have
one content at the moment of the statement.
-/

namespace Flowtract.GoogleSql.Tree

/-! ## The names a scan has are those it mentions -/

section
variable {p : String → Bool}

mutual
theorem Expr.only_mentions : ∀ e : Expr, e.only p = true ↔ ∀ m ∈ e.mentions, p m = true
  | .lit .. | .col .. => by simp [Expr.only, Expr.mentions]
  | .call _ _ as | .makeStruct _ as => by simp only [Expr.only, Expr.mentions]; exact Expr.onlys_mentions as
  | .cast _ a _ | .getField _ a _ => by simp only [Expr.only, Expr.mentions]; exact a.only_mentions
  | .withExpr _ vs a b => by simp only [Expr.only, Expr.mentions, Bool.and_eq_true, List.forall_mem_append, Expr.columns_mentions vs, a.only_mentions, b.only_mentions]
  | .subquery _ _ _ none s => by simp only [Expr.only, Expr.mentions]; exact s.only_mentions
  | .subquery _ _ _ (some a) s => by simp only [Expr.only, Expr.mentions, Bool.and_eq_true, List.forall_mem_append, a.only_mentions, s.only_mentions]
theorem Expr.onlys_mentions : ∀ as : List Expr, Expr.onlys p as = true ↔ ∀ m ∈ Expr.allMentions as, p m = true
  | [] => by simp [Expr.onlys, Expr.allMentions]
  | a :: as => by simp only [Expr.onlys, Expr.allMentions, Bool.and_eq_true, List.forall_mem_append, a.only_mentions, Expr.onlys_mentions as]
theorem Expr.columns_mentions : ∀ cs : List (Col × Expr), Expr.columnsOnly p cs = true ↔ ∀ m ∈ Expr.columnMentions cs, p m = true
  | [] => by simp [Expr.columnsOnly, Expr.columnMentions]
  | (_, e) :: cs => by simp only [Expr.columnsOnly, Expr.columnMentions, Bool.and_eq_true, List.forall_mem_append, e.only_mentions, Expr.columns_mentions cs]
theorem Agg.only_mentions : ∀ a : Agg, a.only p = true ↔ ∀ m ∈ a.mentions, p m = true
  | .mk _ _ as _ _ _ _ _ => by simp only [Agg.only, Agg.mentions]; exact Expr.onlys_mentions as
theorem Agg.onlys_mentions : ∀ as : List Agg, Agg.onlys p as = true ↔ ∀ m ∈ Agg.allMentions as, p m = true
  | [] => by simp [Agg.onlys, Agg.allMentions]
  | a :: as => by simp only [Agg.onlys, Agg.allMentions, Bool.and_eq_true, List.forall_mem_append, a.only_mentions, Agg.onlys_mentions as]
theorem Agg.columns_mentions : ∀ cs : List (Col × Agg), Agg.columnsOnly p cs = true ↔ ∀ m ∈ Agg.columnMentions cs, p m = true
  | [] => by simp [Agg.columnsOnly, Agg.columnMentions]
  | (_, a) :: cs => by simp only [Agg.columnsOnly, Agg.columnMentions, Bool.and_eq_true, List.forall_mem_append, a.only_mentions, Agg.columns_mentions cs]
theorem Win.only_mentions : ∀ w : Win, w.only p = true ↔ ∀ m ∈ w.mentions, p m = true
  | .mk _ _ as _ _ _ => by simp only [Win.only, Win.mentions]; exact Expr.onlys_mentions as
theorem WinGroup.only_mentions : ∀ g : WinGroup, g.only p = true ↔ ∀ m ∈ g.mentions, p m = true
  | .mk _ _ fs => by simp only [WinGroup.only, WinGroup.mentions]; exact WinGroup.wins_mentions fs
theorem WinGroup.wins_mentions : ∀ ws : List (Col × Win), WinGroup.winsOnly p ws = true ↔ ∀ m ∈ WinGroup.winMentions ws, p m = true
  | [] => by simp [WinGroup.winsOnly, WinGroup.winMentions]
  | (_, w) :: ws => by simp only [WinGroup.winsOnly, WinGroup.winMentions, Bool.and_eq_true, List.forall_mem_append, w.only_mentions, WinGroup.wins_mentions ws]
theorem WinGroup.onlys_mentions : ∀ gs : List WinGroup, WinGroup.onlys p gs = true ↔ ∀ m ∈ WinGroup.allMentions gs, p m = true
  | [] => by simp [WinGroup.onlys, WinGroup.allMentions]
  | g :: gs => by simp only [WinGroup.onlys, WinGroup.allMentions, Bool.and_eq_true, List.forall_mem_append, g.only_mentions, WinGroup.onlys_mentions gs]
theorem TvfArg.onlys_mentions : ∀ as : List TvfArg, TvfArg.onlys p as = true ↔ ∀ m ∈ TvfArg.allMentions as, p m = true
  | [] => by simp [TvfArg.onlys, TvfArg.allMentions]
  | .scalar e :: as => by simp only [TvfArg.onlys, TvfArg.allMentions, Bool.and_eq_true, List.forall_mem_append, e.only_mentions, TvfArg.onlys_mentions as]
  | .relation s _ :: as => by simp only [TvfArg.onlys, TvfArg.allMentions, Bool.and_eq_true, List.forall_mem_append, s.only_mentions, TvfArg.onlys_mentions as]
  | .model _ _ :: as => by simp only [TvfArg.onlys, TvfArg.allMentions]; exact TvfArg.onlys_mentions as
theorem Scan.sides_mentions : ∀ is : List (Scan × List Col), Scan.sidesOnly p is = true ↔ ∀ m ∈ Scan.sideMentions is, p m = true
  | [] => by simp [Scan.sidesOnly, Scan.sideMentions]
  | (s, _) :: is => by simp only [Scan.sidesOnly, Scan.sideMentions, Bool.and_eq_true, List.forall_mem_append, s.only_mentions, Scan.sides_mentions is]
theorem Scan.entries_mentions : ∀ es : List (String × Scan), Scan.entriesOnly p es = true ↔ ∀ m ∈ Scan.entryMentions es, p m = true
  | [] => by simp [Scan.entriesOnly, Scan.entryMentions]
  | (_, s) :: es => by simp only [Scan.entriesOnly, Scan.entryMentions, Bool.and_eq_true, List.forall_mem_append, s.only_mentions, Scan.entries_mentions es]
/-- A scan reads only tables of a kind when it mentions only tables of that kind. -/
theorem Scan.only_mentions : ∀ s : Scan, s.only p = true ↔ ∀ m ∈ s.mentions, p m = true
  | .singleRow _ | .withRef .. | .recursiveRef _ => by simp [Scan.only, Scan.mentions]
  | .recursive _ b st => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, Scan.sides_mentions b, Scan.sides_mentions st]
  | .table _ n _ _ => by simp [Scan.only, Scan.mentions]
  | .filter _ i a => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, a.only_mentions]
  | .project _ cs i => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, Expr.columns_mentions cs]
  | .join _ _ l r none _ => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, l.only_mentions, r.only_mentions]
  | .join _ _ l r (some a) _ => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, l.only_mentions, r.only_mentions, a.only_mentions]
  | .aggregate _ i ks as => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, Expr.columns_mentions ks, Agg.columns_mentions as]
  | .grouping _ i ks as _ _ b => by
    simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, Expr.columns_mentions ks, Agg.columns_mentions as, b.only_mentions]
  | .keyed _ s b => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, s.only_mentions, b.only_mentions]
  | .analytic _ i gs => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, WinGroup.onlys_mentions gs]
  | .setOp _ _ is => by simp only [Scan.only, Scan.mentions]; exact Scan.sides_mentions is
  | .array _ none as _ _ none _ => by simp only [Scan.only, Scan.mentions]; exact Expr.onlys_mentions as
  | .array _ none as _ _ (some a) _ => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, Expr.onlys_mentions as, a.only_mentions]
  | .array _ (some i) as _ _ none _ => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, Expr.onlys_mentions as]
  | .array _ (some i) as _ _ (some a) _ => by
    simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, Expr.onlys_mentions as, a.only_mentions]
  | .withs _ es q => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, Scan.entries_mentions es, q.only_mentions]
  | .tvf _ _ _ _ _ as _ _ => by simp only [Scan.only, Scan.mentions]; exact TvfArg.onlys_mentions as
  | .orderBy _ i _ | .limit _ i _ _ => by simp only [Scan.only, Scan.mentions]; exact i.only_mentions
  | .pivot _ i ks as t vs _ => by
    simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, Expr.columns_mentions ks, Agg.onlys_mentions as, t.only_mentions, Expr.onlys_mentions vs]
  | .unpivot _ i _ _ ls _ ps _ => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, Expr.onlys_mentions ls, Expr.columns_mentions ps]
  | .sample _ i _ z _ => by simp only [Scan.only, Scan.mentions, Bool.and_eq_true, List.forall_mem_append, i.only_mentions, z.only_mentions]
end

end

/-! ## A statement that is read is one whose rows are stored -/

private theorem message_gives {β : Type} [Erase β] {t : String} {f : FRule t β} {P : β → Prop} (h : ∀ l b rest, f.parse l = (.ok b, rest) → P b) {m b} {hp : Analyzer.placed t f.names = true} (hb : (message t f hp).parse m = .ok b) : P b := by
  simp only [message] at hb
  split at hb
  · cases hb
  · have hb := (withReasons_ok.1 hb).2
    split at hb
    · cases hb
    · rename_i e
      cases (withReasons_ok.1 hb).2
      exact h _ _ _ e

/-- **The tree of an answer is that of a statement whose rows are stored**: only the model reads a view, and marks the statement of the reader itself. -/
theorem read_stored {env : Env} {sql : String} {m : Proto.Msg} {s : Stmt} (h : read env sql m = .ok s) : s.asRead = false := by
  have h := completed_ok.1 (withReasons_ok.1 h).2
  unfold answerRule at h
  refine message_gives (P := fun s => s.asRead = false) (fun l b rest e => ?_) h
  simp only [fMsg, FRule.andThen, Prod.mk.injEq] at e
  obtain ⟨_, -, e⟩ := bind_ok.1 e.1
  obtain ⟨_, -, e⟩ := bind_ok.1 e
  simp only [choice] at e
  obtain ⟨a, -, e⟩ := bind_ok.1 e
  split at e
  · cases e
  · rename_i arm harm
    obtain ⟨_, e1, e⟩ := bind_ok.1 e
    split at e
    · cases e
      obtain rfl := List.mem_singleton.1 (List.mem_of_find?_eq_some harm)
      obtain ⟨_, -, e1⟩ := bind_ok.1 e1
      cases e1; rfl
    · cases e

/-! ## One node that makes a table -/

theorem one_table {T : String → Tables} {M : String → Meaning} {n : String} {s : Stmt} (hs : s.asRead = false) {r : Except Core.Err (List (List Core.Value))} :
    Pipeline.EvAt T M [⟨n, false, s, none⟩] n r ↔ Put s.types (Stmt.Ev (M n) (T n) s) r := by
  constructor
  · intro h
    cases h with
    | content h hc =>
      cases h with
      | table h h' =>
        cases h'
        simp only [Content, ↓reduceIte] at hc
        subst hc
        exact (put_written hs).1 h
    | fail h =>
      cases h with
      | table _ h' => cases h'
      | fail h => exact (put_written hs).1 h
  · intro h
    have h := (put_written (T := T n) (its := []) hs).2 h
    cases r with
    | ok rows => exact .content (.table h .nil) (by simp [Content])
    | error e => exact .fail (.fail h)

end Flowtract.GoogleSql.Tree

namespace Flowtract.Whole

open GoogleSql.Core (Value Err Table RunWorld)
open GoogleSql.Tree (Stmt Meaning Tables Put)
open Translate Verify

variable {sha : ByteArray → String} {U : Type}

/-- **The SQL of a verification, for one table that one query makes.** `Tw` is what the statement found under each name; where every name it mentions had one content, those of `H`, the results it may have are those the goals speak about. -/
theorem sqlRun_one {si : StepInput} {d : Delivered} {T : String} {s : Stmt} (ht : d.trees = [(T, .single false s)]) (hn : d.target = T) (hs : s.asRead = false) {cs : List ContractDecl}
    (hc : contractsOf sha si = .ok cs) {c : Case} {E : RunWorld} {H : String → FullTables U} {M : Meaning} {Tw : Tables}
    (hM : M.Wider (GoogleSql.Tree.meaning (d.caseDecls cs c) (E.at T) T) ∧ (GoogleSql.Tree.meaning (d.caseDecls cs c) (E.at T) T).Wider M)
    (hT : ∀ m ∈ GoogleSql.Core.workName :: s.scan.mentions, ∀ r, Tw m r ↔ (H T).stored m r) {r : Except Err Table} : SqlRun sha si d c E H r ↔ Put s.types (Stmt.Ev M Tw s) r := by
  have hsame : GoogleSql.Tree.SameTables (fun m => (GoogleSql.Core.workName :: s.scan.mentions).contains m) id Tw (H T).stored :=
    ⟨fun m hm r => hT m (List.contains_iff_mem.1 hm) r, List.contains_iff_mem.2 (.head _), rfl⟩
  have honly : s.scan.only (fun m => (GoogleSql.Core.workName :: s.scan.mentions).contains m) = true :=
    (GoogleSql.Tree.Scan.only_mentions _).2 fun m hm => List.contains_iff_mem.2 (.tail _ hm)
  have ev : ∀ {M : Meaning} {res}, Stmt.Ev M Tw s res ↔ Stmt.Ev M (H T).stored s res := fun {M res} => by
    simpa only [GoogleSql.Tree.Readers.stmt_rename_id] using GoogleSql.Tree.Stmt.ev_rename (M := M) (τ := id) hsame (fun _ _ => rfl) honly
  have hnodes : d.trees.nodes c = [⟨T, false, s, none⟩] := by rw [ht]; rfl
  have hfinal : d.trees.final d.target = T := by rw [ht, hn]; rfl
  have key : SqlRun sha si d c E H r ↔ Put s.types (Stmt.Ev (GoogleSql.Tree.meaning (d.caseDecls cs c) (E.at T) T) (H T).stored s) r := by
    have h1 : SqlRun sha si d c E H r ↔ d.EvAt cs c E H r := by
      constructor
      · rintro ⟨cs', h1, h2⟩; cases hc.symm.trans h1; exact h2
      · exact fun h => ⟨cs, hc, h⟩
    rw [h1]
    unfold Delivered.EvAt
    rw [hnodes, hfinal]
    exact GoogleSql.Tree.one_table (n := T) (T := fun n => (H n).stored) (M := fun n => GoogleSql.Tree.meaning (d.caseDecls cs c) (E.at n) n) hs
  rw [key]
  exact ⟨GoogleSql.Tree.Put.mono fun _ h => ev.2 (h.wider hM.2 fun _ _ h => h), GoogleSql.Tree.Put.mono fun _ h => (ev.1 h).wider hM.1 fun _ _ h => h⟩

end Flowtract.Whole

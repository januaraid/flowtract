"""proof.py k s: a proof for the pipeline of measure.py. One lemma per node; every reference is treated once, with s + 1 parts."""
import sys
k,s=int(sys.argv[1]),int(sys.argv[2]); fixed=len(sys.argv)>3   # fixed: one of the cases that multiply, every reference sees the end of the maker
P='demo-shop.mart.'
def scan(n): return f'(.scan "{n}")'
order=['base','before']+[f'm{i}' for i in range(1,s+1)]
for r in range(1,k+1): order+=([] if fixed else [f'pick{r}'])+[f'seen{r}',f'r{r}']
order+=['final']
hand=[n for n in order if not n.startswith('pick')]
o=['''import Day.Goals
import Flowtract.Verify.Branches
import Flowtract.GoogleSql.Core.Several
import Flowtract.GoogleSql.Core.Merge.Forms
namespace Day
open Flowtract Flowtract.GoogleSql.Core Flowtract.Verify Day.Goals

abbrev asm : List AssumptionDef := [ordersHaveId, beforeHaveId]
theorem HasId.perm {t u : Table} (h : HasId t) (p : u.Perm t) : HasId u := fun r hr => h r (p.mem_iff.1 hr)

/-- A query that gives numbered rows wherever it does not fail. -/
abbrev Ids (w : World) (db : Database) (a : Rel) : Prop := ∀ {ch s}, (a.den w db ch s (Row.full [])).errs = [] → HasId (a.den w db ch s (Row.full [])).rows

theorem ids_scan {n : String} {w db} {t : Table} (h : db n = some t) (k : HasId t) : Ids w db (.scan n) := fun _ => k.perm (Rel.scan_rows h)
theorem ids_union {a b : Rel} {w db} (ha : Ids w db a) (hb : Ids w db b) : Ids w db (.union a b) := fun h => by
  obtain ⟨h1, h2, h3⟩ := Rel.union_rows (o := []) h
  intro r hr
  rw [h3, List.mem_append] at hr
  exact hr.elim (ha h1 r) (hb h2 r)
theorem ids_project {a : Rel} {w db} (ha : Ids w db a) : Ids w db (.project [.col 0, .col 1] a) := fun h => by
  obtain ⟨h1, h2⟩ := Rel.project_rows (o := []) h
  intro r hr
  rw [h2] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  obtain ⟨n, hn⟩ := ha h1 x hx
  match x, hn with
  | _ :: _, hn => exact ⟨n, hn⟩
theorem ids_filter {c : Expr} {a : Rel} {w db} (ha : Ids w db a) : Ids w db (.filter c a) := fun h => by
  obtain ⟨h1, h2⟩ := Rel.filter_rows (o := []) h
  intro r hr
  rw [h2] at hr
  exact ha h1 r (List.mem_filter.1 hr).1
theorem ids_none {es : List Expr} {a : Rel} {w db} : Ids w db (.project es (.filter (.conn false [.lit .bool (some (.bool false))]) a)) := fun h => by
  obtain ⟨h1, h2⟩ := Rel.project_rows (o := []) h
  obtain ⟨-, h3⟩ := Rel.filter_rows (o := []) h1
  intro r hr
  rw [h2, h3] at hr
  obtain ⟨x, hx, -⟩ := List.mem_map.1 hr
  exact absurd (List.mem_filter.1 hx).2 Bool.false_ne_true
theorem ids_join {c : Expr} {m n : Nat} {a b : Rel} {w db} (ha : Ids w db a) : Ids w db (.join .inner m n c a b) := fun h => by
  obtain ⟨h1, -, h2⟩ := Rel.join_rows (o := []) h
  intro r hr
  rw [h2] at hr
  obtain ⟨x, hx, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hr
  obtain ⟨n, hn⟩ := ha h1 x hx
  match x, hn with
  | _ :: _, hn => exact ⟨n, hn⟩
theorem ids_where {cs : List Expr} {a : Rel} {w db} (ha : Ids w db a) : Ids w db (Rel.where cs a) := by
  unfold Rel.where; split
  · exact ha
  · exact ids_filter ha
/-- One of the contents, kept where the drawn number is in its range. -/
theorem ids_part {n : String} {p on : Expr} {q : Rel} {w db} (ha : Ids w db (.scan n)) :
    Ids w db ((Rel.project [.col 0, .col 1] (.filter p (.join .inner 2 1 on (.scan n) q))).push []) := by
  simp only [Rel.push]
  exact ids_where (ids_project (ids_join (ids_where ha)))
''']
L=lambda xs:'['+', '.join(f'"{P}{x}"' for x in xs)+']'
o.append(f'abbrev hand : List String := {L(hand)}\nabbrev Good : RunWorld → Database → String → Table → Prop := fun _ _ _ t => HasId t\n')
def node(n,ids,quiet='Rel.quiet_risks _ (by decide) _ _ _'):
    i=order.index(n)
    o.append(f'''theorem n_{n} : program.NodeShown [] asm hand Good "{P}{n}" := by
  refine ⟨program.nodes.take {i}, _, program.nodes.drop {i+1}, rfl, fun b p E db₀ _ given D₁ db _ hb _ => Closure.Steps.stored (by rfl) ?_⟩
  refine Closure.Steps.table _ (hp := rfl) fun ch => ⟨{quiet}, fun he t ht => ?_⟩
  rintro o ho
  obtain rfl := List.mem_singleton.1 ho
  refine ⟨t, by rfl, HasId.perm ?_ ht.symm⟩
{ids}
''')
def nm(x): return P+x+('@after' if x=='before' else '')
def have(xs): return '\n'.join(f'  have k_{x} : Ids (E.at "{P}@@") db (.scan "{nm(x)}") := by obtain ⟨t, h, -, g⟩ := hb.made "{P}{x}" "{nm(x)}" _ rfl; exact ids_scan h (g (by decide))' for x in xs)+'\n'
def inp(t,a,j):
    return f'''  obtain ⟨t, h, -⟩ := inputsConform_iff.1 given.assumed.1.1 _ ({j})
  exact ids_scan ((hb.inputs _ _ rfl).trans h) (stateSatisfies_holds.1 (given.assumed.1.2 {a} (by simp)) t h) he'''
node('base',inp('orders','ordersHaveId','List.mem_cons_self'))
o.append('''/-- The node of the earlier contents: the rows of the table, or none where it is missing. -/
theorem n_before : program.NodeShown [] asm hand Good "demo-shop.mart.before" := by
  refine ⟨program.nodes.take 1, _, program.nodes.drop 2, rfl, fun b p E db₀ e given D₁ db _ hb own => Closure.Steps.stored (by rcases b with ⟨_ | _, _ | _⟩ <;> rfl) ?_⟩
  rcases b with ⟨_ | _, _ | _⟩
  case true.false =>
    refine Closure.Steps.table _ (hp := rfl) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
    rintro o ho
    obtain rfl := List.mem_singleton.1 ho
    refine ⟨t, by rfl, HasId.perm ?_ ht.symm⟩
    obtain ⟨old, h, -⟩ := inputsConform_iff.1 given.assumed.1.1 { table := "demo-shop.mart.before", columns := [{ name := "order_id", type := .int64 }, { name := "amount", type := .int64 }] }
      (by simp [Program.at, program, e])
    have k : Ids (E.at "demo-shop.mart.before@after") db (.scan "demo-shop.mart.before") := ids_scan ((own rfl).trans h) (stateSatisfies_holds.1 (given.assumed.1.2 beforeHaveId (by simp)) old h)
    exact ids_union k (ids_project (ids_filter k)) he
  all_goals
    refine Closure.Steps.table _ (hp := rfl) fun ch => ⟨Rel.quiet_risks _ (by decide) _ _ _, fun he t ht => ?_⟩
    rintro o ho
    obtain rfl := List.mem_singleton.1 ho
    refine ⟨t, by rfl, HasId.perm ?_ ht.symm⟩
    exact ids_none he
''')
def un(xs):
    u=xs[-1]
    for p in xs[-2::-1]: u=f'(ids_union {p} {u})'
    return u
def put(n,xs,ps,**k): node(n,have(xs).replace('@@',n)+f'  exact {un(ps)} he',**k)
for i in range(1,s+1):
    xs=['base'] if i==1 else [f'm{i-1}','base']
    put(f'm{i}',xs,[f'k_{x}' for x in xs])
for r in range(1,k+1):
    xs=['before']+[f'm{i}' for i in range(1,s+1)]
    if fixed: v='before' if r==1 else f'm{s}'; put(f'seen{r}',[v],[f'k_{v}'])
    else: put(f'seen{r}',xs,[f'(ids_part k_{x})' for x in xs],quiet='Rel.quiet_risks _ (by decide +kernel) _ _ _')
    put(f'r{r}',[f'seen{r}'],[f'k_seen{r}'])
xs=[f'r{r}' for r in range(1,k+1)]
put('final',xs,[f'k_{x}' for x in xs])
o.append('theorem goals : program.runGoal [] asm ∧ program.postGoal [] allHaveId asm := by\n  refine Program.goals_by_node hand Good (fun n hn => ?_) fun p E db₀ t _ h => h (by decide)\n  simp only [hand, List.mem_cons, List.not_mem_nil, or_false] at hn\n  rcases hn with '+' | '.join(['rfl']*len(hand))+'\n'+'\n'.join(f'  · exact n_{n}' for n in hand)+'\n')
o.append('''theorem id_post : Goals.«D-01.id».post := goals.2
theorem runs : Goals.normalExecution := goals.1
theorem premises_sat : program.satShown [] asm .empty := by
  refine ⟨fun _ => ⟨true, false⟩, fun _ _ => rfl, satShown_empty (by decide) nofun (by decide) fun a ha db empty => ?_⟩
  rcases List.mem_cons.1 ha with rfl | ha
  · intro t h; rw [empty _ t h]; exact nofun
  · obtain rfl := List.mem_singleton.1 ha
    intro t h; rw [empty _ t h]; exact nofun
def evidence : List Flowtract.Spec.Evidence :=
  [ { proposition := "D-01.id", proof := ``Day.id_post, used := [``ordersHaveId, ``beforeHaveId], witness := ``Day.premises_sat },
    { proposition := "flowtract:normal-execution", kind := .success, proof := ``Day.runs, used := [``ordersHaveId, ``beforeHaveId], witness := ``Day.premises_sat } ]
end Day''')
print('\n'.join(o))

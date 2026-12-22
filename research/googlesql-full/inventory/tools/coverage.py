"""Every share of chapter 8 and 9 of the study, from closures.tsv, projects.tsv and stages.json alone (no network, no module). A closure counts when all groups of its nodes are in the set,
as if every group in the set were supported completely. Shares give every project the same weight; the classes are by the number of final tables with a readable closure.
usage: coverage.py <data dir> [<out.json>]"""
import collections,csv,itertools,json,os,sys
D=sys.argv[1]; H=os.path.dirname(os.path.abspath(__file__)); rd=lambda n:list(csv.DictReader(open(D+'/'+n,encoding='utf-8'),delimiter='\t'))
B={'T01','Q01','Q02','U01'}; P={r['project']:r for r in rd('projects.tsv')}; C=[(r['project'],frozenset(r['groups'].split())-B,int(r['final_tables']),r['lower_bound']=='yes') for r in rd('closures.tsv')]
N={p:int(r['final_tables_with_readable_closure']) for p,r in P.items()}; ST=json.load(open(H+'/stages.json',encoding='utf-8')); G={s['id'].split()[0]:set(s['groups']) for s in ST}
CL={'all':(1,1e9),'1-3':(1,3),'4-9':(4,9),'10+':(10,1e9)}; at=lambda k:[p for p in P if CL[k][0]<=N[p]<=CL[k][1]]
def got(S,read=False):
    d=collections.Counter()
    for p,g,n,l in C:
        if g<=S and not(read and l): d[p]+=n
    return d
def exact(S,ps,read=False): d=got(S,read); return 100*sum(d[p]/N[p] for p in ps)/len(ps)
def share(S,ps,read=False): return round(exact(S,ps,read),1)
SEQ=list(G); acc={'today':set()}; S=set()
for s in SEQ: S=S|G[s]; acc[s]=S
def line(S):
    d=got(S); r={k:share(S,at(k)) for k in CL}
    r.update(only_fully_read={k:share(S,at(k),True) for k in CL},dbt=share(S,[p for p in P if P[p]['framework']=='dbt']),dataform=share(S,[p for p in P if P[p]['framework']=='dataform']),without_code_search=share(S,[p for p in P if P[p]['selected_by']=='topic']),
     final_tables=sum(d.values()),without_largest_project=sum(d.values())-d['1'],projects_with_one=sum(d[p]>0 for p in P),projects_half=sum(d[p]*2>=N[p] for p in P),with_one_10=sum(d[p]>0 for p in at('10+')),half_10=sum(d[p]*2>=N[p] for p in at('10+'))); return r
out=dict(projects={k:len(at(k)) for k in CL},stages={k:line(v) for k,v in acc.items()})
sens={}
for name,drop in {'pre and post operations (U10) not covered':{'U10'},'SQL functions and unknown names (H01) not covered':{'H01'},'ARRAY_AGG and the like (A02) not covered':{'A02'},'aggregates of FLOAT64 (A03) not covered':{'A03'},'JSON (T13, F11) not covered':{'T13','F11'},'U10 and H01 not covered':{'U10','H01'},'A03, U10 and H01 not covered':{'A03','U10','H01'}}.items(): sens[name]={k:{c:share(acc[k]-drop,at(c)) for c in('all','10+')} for k in('D4','D5','D6','D7','D8')}
out['sensitivity']=sens
def orders(ps):
    r=[]
    for o in itertools.permutations(['D3','D4','D5','D6','D7']):
        S=acc['D2']; v=0
        for k in o[:-1]: S=S|G[k]; v+=exact(S,ps)
        r.append((round(v,6),' '.join(o)))
    r.sort(key=lambda x:-x[0]); return dict(best=[(round(a,1),b) for a,b in r[:3]],rank_of_the_stages=1+sum(x[0]>y[0] for y in r if y[1]=='D3 D4 D5 D6 D7' for x in r),sum_of_the_stages=[round(x[0],1) for x in r if x[1]=='D3 D4 D5 D6 D7'][0])
out['orders']={**{k:orders(at(k)) for k in CL},'4+':orders(at('4-9')+at('10+'))}
M=[('1','E01 E03'),('2','U02'),('3','T02 T06 T17 E02 E04 F01 F04 F05 Q04 Q05 Q06 Q07 Q08 Q12 A01 U13'),('4','Q03 Q09 Q10 Q11 W01 W02 W03 W04 A02 A06 Q24 F16 T11 E06 F10 U08'),('5','U04 U05 U06 U07 U09 U10 U11 U12')]
later='T03 T04 T05 T07 T08 F02 F06 F07 F12 F15 E05 A03'.split(); named='T04 T05 T08 F07 A03'.split(); mo={}
for name,extra in(('only what the groups of its steps name',[]),('everything but the types it names as later',[x for x in later if x not in named])):
    S=set(); v={}
    for k,g in M:
        S=S|set(g.split())|(set(extra) if k=='3' else set()); v['step '+k]={c:share(S,at(c)) for c in('all','10+')}
    S=S|set(later); v['with the later types and functions']={c:share(S,at(c)) for c in('all','10+')}; mo[name]=v
out['order_of_the_model_study']=mo
# Covered closures in which the conservative rule about dropped rows can matter above an aggregate, a window or a subquery in an expression. WHERE is not recorded, so these are bounds and indications, not counts of affected tables.
AW={'A01','A02','A03','A06','W01','W02','W04','Q09','Q10'}; FA={'E02','T17'}; reach={}
for k in('D2','D3','D4','D5','D7','D8'):
    r={}
    for name,t in(('covered',lambda g:True),('with an aggregate, a window or a subquery in an expression',lambda g:g&AW),('and with arithmetic or a cast',lambda g:g&AW and g&FA)):
        d=collections.Counter()
        for p,g,n,l in C:
            if g<=acc[k] and t(g): d[p]+=n
        r[name]={c:round(100*sum(d[p]/N[p] for p in at(c))/len(at(c)),1) for c in CL}
    reach[k]=r
out['dropped_rows_above_aggregates']=reach
bl={}
for k,S in acc.items():
    a,b=collections.Counter(),collections.Counter()
    for p,g,n,l in C:
        if len(g-S)==1: x=next(iter(g-S)); a[x]+=n; b[x]+=100*n/N[p]/len(P)
    bl[k]=dict(final_tables=a.most_common(5),balanced=[(x,round(y,1)) for x,y in b.most_common(5)])
out['single_missing_group']=bl
for k,v in out['stages'].items(): print(k,{x:y for x,y in v.items() if x!='only_fully_read'},'read',v['only_fully_read'])
for k in('sensitivity','orders','order_of_the_model_study','dropped_rows_above_aggregates','single_missing_group'):
    print('--',k); [print('  ',a,b) for a,b in out[k].items()]
if len(sys.argv)>2: json.dump(out,open(sys.argv[2],'w',encoding='utf-8',newline='\n'),indent=1,ensure_ascii=False)

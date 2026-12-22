"""Replaces the names of the projects by numbers (order: number of final tables, then framework, then a random order that is not recorded) and writes what the repository keeps:
projects.tsv, closures.tsv (one row per distinct set of groups of a project, with its count) and practice.json (how often a group occurs).
usage: number_projects.py <usage.json> <closures.json> <projects with names .tsv> <data dir>   (the first three stay outside the repository)"""
import collections,csv,json,random,statistics,sys
import groups as G
U=json.load(open(sys.argv[1])); C=json.load(open(sys.argv[2])); N={r['repository']:r for r in csv.DictReader(open(sys.argv[3],encoding='utf-8'),delimiter='\t')}; D=sys.argv[4]
rd=[c for c in C if not c['unknown']]; np=collections.Counter(c['project'] for c in rd); al=collections.Counter(c['project'] for c in C); okm=[m for m in U['models'] if m['ok']]; nm=collections.Counter(m['project'] for m in U['models']); fw={m['project']:(m['framework'],m['group']) for m in U['models']}
ps=sorted(np,key=lambda p:(-np[p],fw[p][0],random.random())); no={p:i for i,p in enumerate(ps,1)}
def tsv(n,h,r):
    with open(D+'/'+n,'w',encoding='utf-8',newline='') as f: c=csv.writer(f,delimiter='\t',lineterminator='\n'); c.writerow(h); c.writerows(r)
tsv('projects.tsv',['project','framework','selected_by','licence_stated','models','final_tables','final_tables_with_readable_closure'],[[no[p],fw[p][0],fw[p][1],'no' if N[p.split(':')[0]]['licence_by_github'] in('none stated','NOASSERTION') else 'yes',nm[p],al[p],np[p]] for p in ps])
k=collections.Counter((no[c['project']],'yes' if c['lower'] else 'no',' '.join(sorted(c['groups']))) for c in rd)
tsv('closures.tsv',['project','lower_bound','groups','final_tables'],[[*a,n] for a,n in sorted(k.items())])
occ={}
for g in G.G:
    ms=[m for m in okm if g in m['groups']]; cs=[c for c in rd if g in c['groups']]
    occ[g]=dict(projects=len({m['project'] for m in ms}),models=len(ms),closures=len(cs),closure_balanced=round(sum(1/np[c['project']]/len(np) for c in cs),4))
s=[c['size'] for c in rd]
AW={'A01','A02','A03','A06','W01','W02','W04','Q09','Q10'}; FA={'E02','T17'}; aw=[m for m in okm if AW&set(m['groups'])]; af=[m for m in aw if FA&set(m['groups'])]; bal=lambda L:round(sum(sum(m['project']==p for m in L)/sum(m['project']==p for m in okm) for p in {m['project'] for m in okm})/len({m['project'] for m in okm}),4)
same=dict(projects=len({m['project'] for m in okm}),models=len(okm),with_aggregate_window_or_subquery=dict(models=len(aw),balanced=bal(aw)),and_with_arithmetic_or_cast=dict(models=len(af),balanced=bal(af)))
json.dump(dict(projects=len(np),projects_read=len({m['project'] for m in U['models']}),models_of_the_projects=sum(m['project'] in np for m in U['models']),final_tables_of_the_projects=sum(c['project'] in np for c in C),models=len(U['models']),models_readable=len(okm),final_tables=len(C),final_readable=len(rd),lower_bound=sum(c['lower'] for c in rd),closure_size=dict(median=statistics.median(s),p90=sorted(s)[int(len(s)*.9)],max=max(s)),
 kinds=dict(collections.Counter(m['kind'] for m in U['models']).most_common()),final_kinds=dict(collections.Counter(c['kind'] for c in C).most_common()),reach_of_dropped_rows_in_one_model=same,occurrence=occ,functions_by_models_and_projects=U['functions']),open(D+'/practice.json','w',encoding='utf-8',newline='\n'),indent=1,ensure_ascii=False)
print(len(ps),len(k),sum(k.values()))

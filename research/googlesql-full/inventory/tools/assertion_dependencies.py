"""Dataform: final tables whose closure has a table or view that declares an assertion as a dependency (Flowtract refuses such a closure today).
usage: assertion_dependencies.py <corpus dir> <closures.json>   (text of the .sqlx files only; nothing is executed)"""
import collections,json,os,re,subprocess,sys
H=os.path.dirname(os.path.abspath(__file__)); root,cl=sys.argv[1:3]
want=collections.Counter(c['project'] for c in json.load(open(cl)) if c['framework']=='dataform' and not c['unknown'])
fin=[]; named=set(); found=0; asserts=0; how=collections.Counter()
for p in sorted(want):
    repo,sub=p.split(':',1); d=root+'/'+repo.replace('/','__')
    if not os.path.isdir(d): continue
    found+=1
    M=json.loads(subprocess.run([sys.executable,H+'/render.py','dataform',d,sub],capture_output=True,text=True,encoding='utf-8',stdin=subprocess.DEVNULL).stdout)['models']
    A={m['name'] for m in M if m['config']['materialized']=='assertion'}; asserts+=len(A); T={m['name']:m for m in M if m['config']['materialized'] not in('assertion','declaration','test')}
    bad=set()
    for n,m in T.items():
        x=open(os.path.join(d,sub,m['path']),encoding='utf-8',errors='replace').read(); deps={y.split('.')[-1] for y in m['config']['dependencies']}|set(m['refs'])
        # an assertion with a file of its own; an automatic assertion of a table (name <schema>_<table>_assertions_...); the options that add the assertions of the dependencies
        r=[k for k,v in dict(own_file=deps&A,automatic=[y for y in deps if '_assertions_' in y],option=re.search(r'(dependOnDependencyAssertions|includeDependentAssertions)\s*:\s*true',x)).items() if v]
        if r: bad.add(n); how.update(r); r!=['option'] and named.add((p,n))
    ref={x for n,m in T.items() for x in set(m['refs'])|set(m['config']['dependencies']) if x!=n}
    for n in T:
        if n in ref or T[n]['config']['materialized']=='operations': continue
        seen=set(); st=[n]
        while st:
            y=st.pop()
            if y in seen or y not in T: continue
            seen.add(y); st+=list(T[y]['refs'])+list(T[y]['config']['dependencies'])
        fin.append((p,bool(seen&bad),any((p,y) in named for y in seen)))
k=collections.Counter(x[0] for x in fin); b=[x[0] for x in fin if x[1]]
print(dict(projects=len(want),projects_read=found,assertion_files=asserts,final_tables=len(fin),final_tables_affected=len(b),projects_affected=len(set(b)),balanced=round(sum(1/k[p] for p in b)/len(k),4),named_in_the_text=sum(x[2] for x in fin),projects_named=len({x[0] for x in fin if x[2]}),how=dict(how)))

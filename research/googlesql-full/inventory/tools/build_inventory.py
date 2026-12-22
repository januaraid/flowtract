"""Builds the machine-readable inventory from the lists of this directory. Ends with 1 when a documented function, a section of the
reference or a feature group has no place, so that nothing of the official lists is dropped silently.
usage: build_inventory.py <data dir>   (reads doc-functions.json, doc-syntax.json, analyzer-probe.json, probes.json, practice.json there; writes groups.json, groups.tsv, functions.tsv, differences.json)"""
import collections,csv,json,os,re,sys
import groups as G
sys.stdout.reconfigure(encoding='utf-8'); D=sys.argv[1]; H=os.path.dirname(os.path.abspath(__file__))
rd=lambda n:json.load(open(os.path.join(D,n),encoding='utf-8'))
F,S,A,P,U=rd('doc-functions.json'),rd('doc-syntax.json'),rd('analyzer-probe.json'),rd('probes.json'),rd('practice.json')
COL=['id','classes','class_reason','level_today','level_reachable','blocked_by','semantics','model_extension','effect_on_theorems','depends_on','specific_or_undocumented','runtime_errors','nondeterminism','outside_premises','proof','comparison','size','difficulty','maintenance']
E={}
for l in open(os.path.join(H,'evaluation.txt'),encoding='utf-8'):
    if l.startswith('#') or not l.strip(): continue
    v=l.rstrip('\n').split('|'); assert len(v)==len(COL),l; E[v[0]]=dict(zip(COL,v))
bad=[]; TODAY={'$add','$and','$equal','$less','$is_null','$not','$or','ABS'}
base=lambda n:re.sub(r'\s*\(.*','',n)
fam={}
for n,a in F['listed_anchor'].items(): fam[n]=a.split('#')[0]
for n,v in F['functions'].items(): fam.setdefault(n,v['family'])
fg=collections.defaultdict(list); rows=[]
for n,f in sorted(fam.items()):
    g=G.function_group(n,f)
    if g not in G.G: bad.append(('function',n,f)); continue
    fg[g].append(n); a=A['names'].get(base(n),{})
    rows.append([n,f,g,n in F['listed_anchor'],a.get('scalar','') if a.get('scalar')!='not found' else ('table function' if a.get('tvf')=='known' else 'not found'),base(n) in TODAY])
sg=collections.defaultdict(list); expl=0
for k,v in S.items():
    g=G.section_group(v['page'],v['title'],v['level'],v['parent'])
    if g=='-': expl+=1
    elif g in G.G: sg[g].append(k)
    else: bad.append(('section',k,v['title']))
for g in G.G:
    if g not in E: bad.append(('evaluation',g,''))
    elif not any(k.split('/')[0]==g for k in P['probes']) and g not in('U07','U08','U09','U10','U15'): bad.append(('probe',g,''))
if bad: print(*bad,sep='\n'); sys.exit(1)
out={}
for g,t in G.G.items():
    pr={k:v for k,v in P['probes'].items() if k.split('/')[0]==g}; o=U['occurrence'][g]
    out[g]=dict(title=t,functions=fg[g],reference_sections=len(sg[g]),analyzer=dict(probes=len(pr),accepted_with_product_settings=sum(v['product_settings']=='accepted' for v in pr.values()),accepted_with_all_statement_kinds=sum(v['all_statement_kinds']=='accepted' for v in pr.values()),accepted_with_keywords_reserved=sum(v['keywords_reserved']=='accepted' for v in pr.values()),scans_and_statements=sorted({n for v in pr.values() for n in v.get('nodes',[])})),practice=dict(projects=o['projects'],models=o['models'],closures=o['closures'],closure_balanced=o['closure_balanced']),**{k:v for k,v in E[g].items() if k!='id'})
w=lambda n,x:json.dump(x,open(os.path.join(D,n),'w',encoding='utf-8',newline='\n'),indent=1,ensure_ascii=False)
w('groups.json',out)
def tsv(n,h,r):
    with open(os.path.join(D,n),'w',encoding='utf-8',newline='') as f: c=csv.writer(f,delimiter='\t',lineterminator='\n'); c.writerow(h); c.writerows(r)
tsv('groups.tsv',['id','title','documented_functions','reference_sections','probes_accepted','practice_projects','practice_closure_share_balanced']+COL[1:],[[g,o['title'],len(o['functions']),o['reference_sections'],'%d/%d'%(o['analyzer']['accepted_with_product_settings'],o['analyzer']['probes']),o['practice']['projects'],o['practice']['closure_balanced']]+[o[c] for c in COL[1:]] for g,o in out.items()])
tsv('functions.tsv',['function','page','group','in_functions_all','analyzer','supported_by_flowtract'],rows)
doc={base(n).upper() for n in fam}
unk=sorted(n for n in doc if A['names'].get(n,{}).get('scalar')=='not found' and A['names'][n].get('tvf')!='known')
extra=sorted(n for n,v in A['names'].items() if n not in doc and (v['scalar']=='known' or v['tvf']=='known'))
k=P['resolved_node_kinds']
w('differences.json',dict(documented_function_rows=F['listed'],documented_functions_with_overload_names=len(fam),documented_not_known_to_the_analyzer=unk,known_to_the_analyzer_not_in_functions_all=extra,
 supported_by_flowtract=sorted(TODAY),node_kinds={x:dict(in_the_build=len(v),read_by_flowtract={'scans':['resolved_table_scan_node','resolved_filter_scan_node','resolved_project_scan_node'],'expressions':['resolved_literal_node','resolved_column_ref_node','resolved_function_call_base_node'],'statements':['resolved_query_stmt_node']}[x],all=v) for x,v in k.items()},
 language_features=P['language_features'],reference_sections=len(S),explanatory_sections=expl,ml_ai_pages=len(F['ml_ai_pages'])))
c=collections.Counter(x for o in out.values() for x in o['classes'].split())
print(len(out),'groups',len(fam),'functions',len(S),'sections',expl,'explanatory',dict(c)); print('unknown to analyzer',len(unk),unk); print('extra',len(extra),extra); print(collections.Counter(o['size'] for o in out.values()))

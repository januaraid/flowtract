"""Sections (h2 to h4) of the pages of the reference that are not function pages, with what the pinned analyzer answers for their SQL examples
(all statement kinds allowed; an empty catalog, so an example over a sample table is rejected for that reason alone).
usage: docs_syntax.py <pages dir> <out.json>"""
import json,re,sys,os
from bs4 import BeautifulSoup
import gsql as g
D,OUT=sys.argv[1:3]; F=json.load(open(os.path.dirname(OUT)+'/doc-functions.json'))
pages=[f[len('reference~standard-sql~'):-5] for f in sorted(os.listdir(D)) if f.startswith('reference~standard-sql~')]
pages=[p for p in pages if p not in F['function_pages'] and not p.startswith('bigqueryml') and p!='functions-all']
secs={}; cases={}
for p in pages:
    s=BeautifulSoup(open(f'{D}/reference~standard-sql~{p}.html',encoding='utf-8').read(),'html.parser'); a=s.find('article') or s
    cur=None; h2=h3=None
    for e in a.find_all(['h2','h3','h4','pre']):
        if e.name in('h2','h3','h4'):
            t=re.sub(r'\s+',' ',(e.get('data-text') or e.get_text()).strip())
            if e.name=='h2': h2=t; h3=None
            if e.name=='h3': h3=t
            cur=f"{p}#{e.get('id')}"; secs[cur]=dict(page=p,level=e.name,title=t,parent=h3 if e.name=='h4' and h3 else h2 if e.name!='h2' else None,examples=0,accepted=0,nodes=[])
        elif cur:
            x=re.sub(r'(?m)^\s*(/\*-{3,}.*?\*/)','',e.get_text(),flags=re.S)
            x=re.sub(r'/\*[-+=|].*?\*/','',x,flags=re.S).strip()
            if not re.match(r'(?is)^\s*(--[^\n]*\n\s*)*(select|with|from|insert|update|delete|merge|create|alter|drop|truncate|declare|begin|set|if|loop|grant|revoke|export|load|call|execute|assert|explain|graph)\b',x) or re.search(r'\[\s*,|\{\s|\.\.\.\s*\]|^\S*\s*=$',x): continue
            for part in [y for y in re.split(r';\s*(?:\n|$)',x) if y.strip()]:
                cases[f'{cur}|{len(cases)}']=part
r=g.analyze(cases,{},g.KINDS)
for k,v in r.items():
    c=secs[k.split('|')[0]]; c['examples']+=1
    if v[0]=='ok':
        c['accepted']+=1; s=dict(nodes=set(),functions=set()); g.walk(v[1],s)
        c['nodes']=sorted(set(c['nodes'])|{n[8:-5] for n in s['nodes'] if n.startswith('Resolved')and n.endswith('Proto')})
json.dump(secs,open(OUT,'w'),indent=1); print(len(pages),len(secs),len(cases),sum(c['accepted'] for c in secs.values()))

"""Functions documented by BigQuery: the list of `functions-all`, compared with the sections of every function page of the
navigation, and the ML/AI function pages. Keeps names, anchors, flags and counts; no text of the pages.
usage: docs_functions.py <dir with the saved pages> <out functions.json> <out examples.json (stays outside the repository)>"""
import json,re,sys,os
from bs4 import BeautifulSoup
D,OUT,EX=sys.argv[1:4]
SKIP=re.compile(r'^(function[_-]list|function_descriptions|.*_overview|see_also|note.*)$')
def page(p): return BeautifulSoup(open(f'{D}/reference~standard-sql~{p}.html',encoding='utf-8').read(),'html.parser')
def art(s): return s.find('article') or s
allp=page('functions-all'); rows=[]
for tr in art(allp).find('table').find_all('tr'):
    td=tr.find_all('td')
    if td: rows.append((td[0].get_text(strip=True), td[0].find('a')['href'].split('standard-sql/')[-1]))
upd=re.search(r'Last updated (\d{4}-\d\d-\d\d)',open(f'{D}/reference~standard-sql~functions-all.html',encoding='utf-8').read()).group(1)
fams=sorted({h.split('#')[0] for _,h in rows})
nav=[f[len('reference~standard-sql~'):-5] for f in os.listdir(D) if f.startswith('reference~standard-sql~')]
fpages=sorted(set(fams)|{p for p in nav if re.search(r'functions',p) and p not in('functions-all','functions-reference','window-functions')})
fun={}; ex={}; other=[]
def section(h):
    out=[]
    for s in h.next_siblings:
        if getattr(s,'name',None) in('h1','h2'): break
        if getattr(s,'name',None): out.append(s)
    return out
for p in fpages:
    a=art(page(p))
    for h in a.find_all('h2'):
        name=(h.get('data-text') or h.get_text()).strip(); i=h.get('id') or ''
        if not re.match(r'^[A-Z][A-Z0-9_.$]*( .*)?$',name) or SKIP.match(i): 
            other.append((p,name)); continue
        sec=section(h); txt=' '.join(x.get_text(' ') for x in sec)
        pres=[q for x in sec for q in ([x] if x.name=='pre' else x.find_all('pre'))]
        sql=[q.get_text() for q in pres]
        sig=[s for s in sql if not re.search(r'^\s*(SELECT|WITH|CREATE|DECLARE|--)',s)]
        exs=[s for s in sql if re.search(r'^\s*(--.*\n\s*)*(SELECT|WITH|FROM)\b',s)]
        rec=dict(family=p,anchor=i,overloads=len(sig[:1]) and len(re.findall(r'(?m)^%s\s*\('%re.escape(name),sig[0])),examples=len(exs))
        fun.setdefault(name,rec); 
        if exs: ex[name]=exs
listed={n:h for n,h in rows}
ml=[]
for p in nav:
    if p.startswith('bigqueryml-syntax'):
        a=art(page(p)); h=a.find('h1') or page(p).find('h1'); t=h.get_text(' ',strip=True) if h else ''
        ml.append(dict(page=p,title=re.sub(r'\s+',' ',t)[:90]))
json.dump(dict(functions_all_last_updated=upd,listed=len(rows),families=fams,function_pages=fpages,
  listed_without_section=sorted(set(listed)-set(fun)), sections_not_listed=sorted((n,fun[n]['family']) for n in set(fun)-set(listed)),
  listed_anchor=listed, functions=fun, ml_ai_pages=ml, other_headings=other),open(OUT,'w'),indent=1)
json.dump(ex,open(EX,'w'))
print(upd,len(rows),len(fams),len(fun),'examples',sum(map(len,ex.values())))
print('listed no section',sorted(set(listed)-set(fun))); print('extra',sorted((n,fun[n]['family']) for n in set(fun)-set(listed)))
print('extra pages',sorted(set(fpages)-set(fams)))

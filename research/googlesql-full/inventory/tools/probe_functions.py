"""For every documented function name and every name of the pinned source: does the pinned analyzer, with the product's settings, know it?
The analyzer distinguishes "Function not found" from "No matching signature". Also: how it ends for every example of the documentation.
usage: probe_functions.py <functions.json> <src_names.json> <examples.json> <out.json>"""
import json,re,sys
import gsql as g
F=json.load(open(sys.argv[1])); S=json.load(open(sys.argv[2])); EX=json.load(open(sys.argv[3]))
names=sorted({re.sub(r'\s*\(.*','',n) for n in list(F['listed_anchor'])+list(F['functions'])}|{n.upper() for n in S if not n.startswith('$')})
SPECIAL={'EXTRACT':'EXTRACT(YEAR FROM CURRENT_DATE())','CAST':'CAST(1 AS STRING)','SAFE_CAST':"SAFE_CAST('1' AS INT64)"}
def q(n): return '.'.join('`%s`'%p if p in('INTERVAL','RANGE','SET','COLLATE') else p for p in n.split('.'))
sc=g.analyze({n:'SELECT '+SPECIAL.get(n,q(n)+'()') for n in names},{})
tv=g.analyze({n:'SELECT * FROM %s()'%q(n) for n in names},{})
def cl(r):
    if r[0]=='ok': return 'known'
    m=r[1]
    if 'not found' in m and re.search(r'function not found',m,re.I): return 'not found'
    return 'known' if re.search(r'signature|argument|operand|not allowed|OVER|does not support|requires|must|Expected|Syntax',m,re.I) else 'other: '+m[:140]
res={n:dict(scalar=cl(sc[n]),tvf=cl(tv[n]),msg=(sc[n][1][:120] if sc[n][0]!='ok' else '')) for n in names}
ids={f'{n}#{i}':s for n,l in EX.items() for i,s in enumerate(l)}
er=g.analyze({k:s.strip().rstrip(';') for k,s in ids.items()},{},g.KINDS)
exs={}
for k,r in er.items():
    n=k.split('#')[0]; exs.setdefault(n,dict(accepted=0,rejected=0,messages=[]))
    exs[n]['accepted' if r[0]=='ok' else 'rejected']+=1
    if r[0]!='ok' and len(exs[n]['messages'])<3: exs[n]['messages'].append(r[1].split('\n')[0][:140])
json.dump(dict(names=res,examples=exs),open(sys.argv[4],'w'),indent=1)

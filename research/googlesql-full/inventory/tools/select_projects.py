"""Selects public projects by the stated rule (see README). Writes selection.json: every candidate looked at, in order, with the reason.
usage: select_projects.py <out.json> <per framework>   (uses `gh api`, read only)"""
import json,subprocess,sys,re,urllib.parse
def gh(p):
    r=subprocess.run(['gh','api',p],capture_output=True,text=True,encoding='utf-8',stdin=subprocess.DEVNULL)
    return json.loads(r.stdout) if r.returncode==0 else None
QUERIES={'dbt':['topic:dbt topic:bigquery fork:false'],
         'dataform':['topic:dataform fork:false','dataform bigquery in:name,description fork:false']}
MINFILES={'dbt':10,'dataform':5}
out=[]; want=int(sys.argv[2])
for fw,qs in QUERIES.items():
    cand={}
    for q in qs:
        for page in (1,2,3):
            d=gh('search/repositories?q=%s&sort=stars&order=desc&per_page=100&page=%d'%(urllib.parse.quote(q),page))
            for r in (d or {}).get('items',[]): cand[r['full_name']]=r
    cand=sorted(cand.values(),key=lambda r:(-r['stargazers_count'],r['full_name'].lower()))
    n=0
    for r in cand:
        if n>=want: break
        rec=dict(framework=fw,repo=r['full_name'],stars=r['stargazers_count'],licence=(r['license'] or {}).get('spdx_id'),pushed=r['pushed_at'][:10],size_kb=r['size'])
        t=gh('repos/%s/git/trees/%s?recursive=1'%(r['full_name'],r['default_branch']))
        if not t: rec['taken']=False; rec['reason']='tree not readable'; out.append(rec); continue
        rec['commit']=gh('repos/%s/commits/%s'%(r['full_name'],r['default_branch']))['sha']
        ps=[x['path'] for x in t['tree'] if x['type']=='blob']; low=[p.lower() for p in ps]
        rec['truncated']=t.get('truncated',False)
        if fw=='dbt':
            proj=[p for p in ps if re.search(r'(^|/)dbt_project\.ya?ml$',p) and 'dbt_packages/' not in p and 'integration_tests' not in p]
            files=[p for p in ps if p.endswith('.sql') and 'dbt_packages/' not in p and re.search(r'(^|/)models/',p)]
        else:
            proj=[p for p in ps if re.search(r'(^|/)(workflow_settings\.yaml|dataform\.json)$',p) and 'node_modules/' not in p]
            files=[p for p in ps if p.endswith('.sqlx') and 'node_modules/' not in p]
        rec.update(projects=len(proj),model_files=len(files))
        ok=bool(proj) and len(files)>=MINFILES[fw]
        rec['taken']=ok; rec['reason']='' if ok else ('no project file' if not proj else 'fewer than %d model files'%MINFILES[fw])
        n+=ok; out.append(rec); print(fw,n,rec['repo'],rec['stars'],rec['licence'],len(proj),len(files),rec['reason'],flush=True)
json.dump(out,open(sys.argv[1],'w'),indent=1)

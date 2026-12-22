"""Second group of dbt projects: repositories the GitHub code search returns for a marker only dbt-bigquery has (_dbt_max_partition)
or for BigQuery functions in model files; kept when not a fork and with at least 50 model files. usage: select_code.py <out.json> <n>"""
import json,subprocess,sys,time,re,urllib.parse
def gh(p):
    for k in range(3):
        r=subprocess.run(['gh','api',p],capture_output=True,text=True,encoding='utf-8',stdin=subprocess.DEVNULL)
        if r.returncode==0: return json.loads(r.stdout)
        if 'rate limit' in r.stderr.lower(): time.sleep(40); continue
        return None
QS=['_dbt_max_partition extension:sql','insert_overwrite partition_by safe_cast extension:sql path:models','timestamp_trunc unnest qualify config extension:sql path:models','generate_date_array config extension:sql path:models']
found={}; totals={}
for q in QS:
    for page in range(1,6):
        d=gh('search/code?q=%s&per_page=100&page=%d'%(urllib.parse.quote(q),page))
        if not d: break
        totals[q]=d['total_count']
        for i in d['items']: found.setdefault(i['repository']['full_name'],set()).add(q)
        if len(d['items'])<100: break
        time.sleep(7)
print(totals,len(found),flush=True)
recs=[]
for n in sorted(found):
    r=gh('repos/'+n)
    if not r or r['fork'] or r['stargazers_count']<1: continue
    t=gh('repos/%s/git/trees/%s?recursive=1'%(n,r['default_branch']))
    if not t: continue
    ps=[x['path'] for x in t['tree'] if x['type']=='blob' and 'dbt_packages/' not in x['path'] and 'dbt_modules/' not in x['path']]
    proj=[p for p in ps if re.search(r'(^|/)dbt_project\.ya?ml$',p) and 'integration_tests' not in p]
    files=[p for p in ps if p.endswith('.sql') and re.search(r'(^|/)models/',p)]
    ok=bool(proj) and len(files)>=50
    recs.append(dict(framework='dbt',group='code-search',repo=n,stars=r['stargazers_count'],licence=(r['license'] or {}).get('spdx_id'),pushed=r['pushed_at'][:10],size_kb=r['size'],
      projects=len(proj),model_files=len(files),queries=sorted(found[n]),taken=ok,reason='' if ok else ('no project file' if not proj else 'fewer than 50 model files'),default_branch=r['default_branch']))
recs.sort(key=lambda r:(not r['taken'],-r['stars'],r['repo'].lower()))
k=0
for r in recs:
    if r['taken']:
        k+=1
        if k>int(sys.argv[2]): r['taken']=False; r['reason']='after the first %s'%sys.argv[2]
        else: r['commit']=gh('repos/%s/commits/%s'%(r['repo'],r['default_branch']))['sha']; print(r['repo'],r['stars'],r['licence'],r['projects'],r['model_files'],flush=True)
json.dump(dict(totals=totals,repositories=len(found),candidates=recs),open(sys.argv[1],'w'),indent=1)

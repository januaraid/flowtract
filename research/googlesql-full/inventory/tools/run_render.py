"""Finds the projects of the selected repositories and renders each in a process of its own (time limit). Test, fixture and example projects of tools are left out by the rule below.
usage: run_render.py <selection.json> <selection-code.json> <corpus dir> <out.json> <file with the repositories that are tools, one per line>"""
import json,os,re,subprocess,sys
a=[dict(r,group='topic') for r in json.load(open(sys.argv[1])) if r['taken']]; b=[r for r in json.load(open(sys.argv[2]))['candidates'] if r['taken']]
seen={r['repo'] for r in a}; recs=a+[r for r in b if r['repo'] not in seen]
OUTRULE=re.compile(r'(^|/)(tests?|testdata|integration[_-]tests?\w*|fixtures?|examples?|test[-_]\w+|\w+[-_]tests?|dbt_packages|dbt_modules|node_modules|starter_project|template\w*|samples?|include|cookiecutter\w*)(/|$)',re.I)
TOOL=set(open(sys.argv[5],encoding='utf-8').read().split())
out=[]
for r in recs:
    root=sys.argv[3]+'/'+r['repo'].replace('/','__'); ps=[]
    for d,ds,fs in os.walk(root):
        ds[:]=[x for x in ds if x not in('.git','node_modules','dbt_packages','dbt_modules')]
        if any(f in fs for f in (('dbt_project.yml','dbt_project.yaml') if r['framework']=='dbt' else('workflow_settings.yaml','dataform.json'))): ps.append(os.path.relpath(d,root).replace('\\','/'))
    for p in sorted(ps):
        rec=dict(repo=r['repo'],framework=r['framework'],group=r['group'],project=p)
        if r['repo'] in TOOL: rec['left_out']='projects of a tool (tests)'
        elif re.search(r'(snowflake|postgres|redshift|databricks|duckdb)',p,re.I): rec['left_out']='named after another warehouse'
        elif OUTRULE.search(p): rec['left_out']='test, fixture, example or template directory'
        else:
            try:
                x=subprocess.run([sys.executable,os.path.dirname(os.path.abspath(__file__))+'/render.py',r['framework'],root,p],capture_output=True,text=True,encoding='utf-8',timeout=240,stdin=subprocess.DEVNULL)
                if x.returncode: rec['left_out']='renderer failed: '+x.stderr.strip().split('\n')[-1][:150]
                else: rec.update(json.loads(x.stdout))
            except subprocess.TimeoutExpired: rec['left_out']='renderer time limit'
        if not rec.get('left_out') and len(rec['models'])<5: rec['left_out']='fewer than 5 rendered model files'
        out.append(rec); print(r['repo'],p,rec.get('left_out') or (len(rec['models']),sum(1 for m in rec['models'] if m['error']),sum(1 for m in rec['models'] if m['opaque'])),flush=True)
json.dump(out,open(sys.argv[4],'w'))

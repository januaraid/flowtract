"""Shallow clones of the selected repositories at the recorded commit (outside our repository; text files only are read later)."""
import json,subprocess,sys,os
recs=[r for r in json.load(open(sys.argv[1])) if r['taken']] if 'code' not in sys.argv[1] else [r for r in json.load(open(sys.argv[1]))['candidates'] if r['taken']]
for r in recs:
    d=sys.argv[2]+'/'+r['repo'].replace('/','__')
    if os.path.isdir(d+'/.git') : continue
    os.makedirs(d,exist_ok=True); run=lambda *a: subprocess.run(['git','-c','core.longpaths=true','-c','core.hooksPath=/dev/null','-c','core.symlinks=false','-C',d,*a],stdin=subprocess.DEVNULL,capture_output=True,text=True)
    run('init','-q'); run('remote','add','origin','https://github.com/%s.git'%r['repo'])
    f=run('fetch','-q','--depth','1','--filter=blob:limit=1m','origin',r['commit']); 
    if f.returncode: print('FAIL',r['repo'],f.stderr[-200:]); continue
    run('sparse-checkout','set','--no-cone','*.sql','*.sqlx','*.yml','*.yaml','*.js','dataform.json','!node_modules/')
    c=run('checkout','-q','FETCH_HEAD'); print(r['repo'],c.returncode,c.stderr[-200:].strip(),flush=True)

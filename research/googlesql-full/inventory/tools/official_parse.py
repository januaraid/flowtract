"""Does the pinned official parser (ft_extract_table_names: syntax only) accept the rendered texts?  usage: official_parse.py <rendered.json> <out.json>"""
import json,os,subprocess,sys,shutil,collections
import gsql as g
C=g.cls("googlesql.local_service.ExtractTableNamesFromStatementRequest")
d=os.environ['INV_TMP']+'/op'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d+'/q'); ids=[]
for r in json.load(open(sys.argv[1])):
    if r.get('left_out'): continue
    for m in r['models']:
        for s in m['sql']:
            if not s.strip(): continue
            q=C(); q.sql_statement=s.strip().rstrip(';'); g.fill_language(q.options,g.KINDS); open('%s/q/%06d.request.pb'%(d,len(ids)),'wb').write(q.SerializeToString()); ids.append((r['repo']+':'+r['project'],m['name']))
p=subprocess.run(['node',os.path.dirname(os.path.abspath(g.__file__))+'/run_node.mjs',g.MOD+'/flowtract_analyzer.wasm',d+'/q',d+'/a','ft_extract_table_names'],stdin=subprocess.DEVNULL,capture_output=True,text=True); print(p.stdout,p.stderr[-500:])
bad=collections.Counter(); per=collections.defaultdict(lambda:[0,0]); msg=collections.Counter(); badm=[]
for f in os.listdir(d+'/a'):
    i=ids[int(f[:6])]; ok=f.endswith('response.pb'); per[i[0]][0 if ok else 1]+=1
    if not ok: badm.append(list(i)); msg[open(d+'/a/'+f,encoding='utf-8',errors='replace').read().split('[at')[0][:80]]+=1
json.dump(dict(per_project={k:v for k,v in per.items()},rejected=badm,messages=msg.most_common(30)),open(sys.argv[2],'w'),indent=0)
print(sum(v[0] for v in per.values()),sum(v[1] for v in per.values())); print(msg.most_common(12)); print(sorted(((v[1],v[0],k) for k,v in per.items()),reverse=True)[:12])
shutil.rmtree(d)

"""The same static features for the compiled SQL of our own fixture (testdata/shop, dbt, creation result). usage: fixtures.py <testdata/shop> <doc-functions.json> <out.json>"""
import glob,json,os,sys,tempfile
root,fj,o=sys.argv[1:4]; e=tempfile.mktemp(dir=os.environ.get('INV_TMP')); open(e,'w').write('[]'); sys.argv=['x',e,fj,'','']
import static_features as S
r={}
for f in sorted(glob.glob(root+'/artifacts/real/dbt/creation/compiled/shop/models/**/*.sql',recursive=True)):
    if 'schema.yml' in f: continue
    g,fn,ok,er=S.feats(open(f,encoding='utf-8').read()); r[os.path.basename(f)[:-4]]=dict(groups=sorted(g),functions=sorted(fn),read=ok)
json.dump(r,open(o,'w',encoding='utf-8',newline='\n'),indent=1,ensure_ascii=False); [print(k,v['groups']) for k,v in r.items()]
os.remove(e)

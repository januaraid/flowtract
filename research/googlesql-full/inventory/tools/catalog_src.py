"""Names of the built-in functions in the official source at the pinned tag: first string literal(s) of every Insert*Function call."""
import re,sys,glob,json
src=sys.argv[1]; names={}
for f in sorted(glob.glob(src+'/googlesql/common/builtin_function*.cc')):
    if f.endswith('_test.cc'): continue
    t=open(f,encoding='utf-8').read()
    for m in re.finditer(r'\bInsert(\w*?)Function(\w*)\(\s*(?:&?\w+,\s*){1,3}((?:"[\w$.]+"\s*,?\s*){1,2})',t):
        lits=re.findall(r'"([\w$.]+)"',m.group(3))
        n='.'.join(lits) if 'Namespace' in m.group(1) else lits[0]
        names.setdefault(n,f.replace('\\','/').split('/')[-1])
json.dump(names,open(sys.argv[2],'w'),indent=0,sort_keys=True); print(len(names))

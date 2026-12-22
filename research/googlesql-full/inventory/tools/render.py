"""Renders the model files of ONE project without running its framework: Jinja templates in a sandbox with stand-ins of our own, sqlx by text.
No code of the project is executed outside the Jinja sandbox; JavaScript is never executed. Output (JSON on stdout) stays outside the repository.
usage: render.py <dbt|dataform> <repository dir> <project dir relative>"""
import json,os,re,sys,glob
import yaml
from jinja2 import nodes, Undefined
from jinja2.sandbox import SandboxedEnvironment
fw,root,rel=sys.argv[1:4]; P=os.path.join(root,rel)
def rd(f):
    try: return open(f,encoding='utf-8-sig',errors='replace').read()
    except OSError: return ''
def files(base,ext):
    out=[]
    for d,ds,fs in os.walk(base):
        ds[:]=[x for x in ds if x not in('dbt_packages','dbt_modules','node_modules','target','.git')]
        out+=[os.path.join(d,f) for f in fs if f.endswith(ext)]
    return sorted(out)
class Stub(Undefined):
    __slots__=()
    def _s(self,*a,**k): return self
    __add__=__radd__=__sub__=__rsub__=__mul__=__call__=__getitem__=_s
    def __getattr__(self,n):
        if n[:2]=='__': raise AttributeError(n)
        return self
    def __str__(self): return '__undefined__'
    def __iter__(self): return iter(())
    def __bool__(self): return False
    def __int__(self): return 0
    def __lt__(self,o): return False
    __gt__=__le__=__ge__=__lt__
class Rel(str):
    @property
    def database(self): return 'p'
    schema=property(lambda s:'d'); dataset=schema; project=database; include=property(lambda s:(lambda **k:s)); render=property(lambda s:(lambda:s))
    identifier=property(lambda s:s.strip('`').split('.')[-1]); name=table=identifier; is_incremental=False; type='table'
UTIL={ # what the well-known package macros expand to on BigQuery, as far as the features go
 'generate_surrogate_key':"TO_HEX(MD5(CAST(CONCAT(COALESCE(CAST(k1 AS STRING), ''), '-', COALESCE(CAST(k2 AS STRING), '')) AS STRING)))",'surrogate_key':"TO_HEX(MD5(CAST(CONCAT(COALESCE(CAST(k1 AS STRING), '')) AS STRING)))",
 'star':'*','date_spine':'SELECT d AS date_day FROM UNNEST(GENERATE_DATE_ARRAY(DATE_1, DATE_2)) AS d','group_by':'GROUP BY 1','safe_divide':'SAFE_DIVIDE(a, b)','current_timestamp':'CURRENT_TIMESTAMP()',
 'type_string':'STRING','type_timestamp':'TIMESTAMP','type_int':'INT64','type_bigint':'INT64','type_float':'FLOAT64','type_numeric':'NUMERIC','type_boolean':'BOOL','dateadd':'DATETIME_ADD(CAST(a AS DATETIME), INTERVAL 1 DAY)','date_trunc':'TIMESTAMP_TRUNC(CAST(a AS TIMESTAMP), DAY)',
 'datediff':'DATETIME_DIFF(CAST(a AS DATETIME), CAST(b AS DATETIME), DAY)','safe_cast':'SAFE_CAST(a AS STRING)','split_part':"SPLIT(a, ',')[SAFE_OFFSET(0)]",'bool_or':'LOGICAL_OR(a)','listagg':"STRING_AGG(a, ',')",'hash':'TO_HEX(MD5(CAST(a AS STRING)))','cents_to_dollars':None}
opaque=set()
class Pkg:
    def __init__(s,n): s.n=n
    def __getattr__(s,m):
        if m[:2]=='__': raise AttributeError(m)
        def f(*a,**k):
            if UTIL.get(m) and s.n in('dbt','dbt_utils','dbt_date','fivetran_utils'): return UTIL[m]
            opaque.add(f'{s.n}.{m}'); return '__macro_%s__'%m
        return f
class Ret(Exception): pass
def dbt():
    cfg=yaml.safe_load(re.sub(r'\{\{.*?\}\}','x',rd(P+'/dbt_project.yml') or rd(P+'/dbt_project.yaml'))) or {}
    name=cfg.get('name'); mp=cfg.get('model-paths') or cfg.get('source-paths') or ['models']; vs={}
    def fv(v):
        for k,x in (v or {}).items():
            if isinstance(x,dict) and k==name: fv(x)
            vs[k]=x
    fv(cfg.get('vars'))
    tree=cfg.get('models') or {}
    def conf(path):
        c={}
        def walk(t,parts):
            if not isinstance(t,dict): return
            for k,v in t.items():
                if not isinstance(v,dict) or k.startswith('+'): c[k.lstrip('+')]=v
            if parts and isinstance(t.get(parts[0]),dict): walk(t[parts[0]],parts[1:])
        walk(tree,[]); walk(tree.get(name) or {},path); return c
    env=SandboxedEnvironment(extensions=['jinja2.ext.do','jinja2.ext.loopcontrols'],undefined=Stub)
    st={}
    def ref(*a,**k): st['refs'].add(str(a[-1])); return Rel('`p.d.%s`'%a[-1])
    def source(a,b): st['sources'].add('%s.%s'%(a,b)); return Rel('`src.%s.%s`'%(a,b))
    def config(*a,**k): 
        for d in a: 
            if isinstance(d,dict): k.update(d)
        st['config'].update({x:(y if isinstance(y,(str,int,float,bool,list,dict,type(None))) else str(y)) for x,y in k.items()}); return ''
    class C(dict):
        def __call__(s,*a,**k): return config(*a,**k)
        def get(s,k,d=None,**_): return st['config'].get(k,d)
        require=get
    def var(n,d=None,default=None): 
        v=vs.get(n,d if d is not None else default); return v if v is not None else '1'
    class Ex:
        def __getattr__(s,n): return lambda *a,**k: ''
    base=dict(ref=ref,source=source,var=var,env_var=lambda n,d='x':d,this=Rel('`p.d.__this__`'),target=dict(name='prod',schema='d',dataset='d',project='p',database='p',type='bigquery',profile_name='p'),execute=False,
      run_query=lambda *a:Stub(),load_result=lambda *a:Stub(),log=lambda *a,**k:'',print=lambda *a,**k:'',exceptions=Ex(),config=C(),invocation_id='x',run_started_at=Stub(),modules=Stub(),flags=Stub(),graph=Stub(),
      model=Stub(),builtins=Stub(),dbt=Pkg('dbt'),dbt_utils=Pkg('dbt_utils'),api=Stub(),tojson=lambda x,*a:json.dumps(x,default=str),fromjson=lambda x,*a:json.loads(x),fromyaml=lambda x,*a:yaml.safe_load(x),toyaml=lambda x,*a:yaml.dump(x),set=lambda x=():list(dict.fromkeys(x)),zip=lambda *a:list(zip(*a)),
      doc=lambda *a:'',statement=lambda *a,**k:'')
    pk=[]
    for f in('packages.yml','dependencies.yml'):
        try: pk+=[re.split(r'[/.]',str(x.get('package') or x.get('git') or x.get('local') or ''))[-1 if x.get('package') or x.get('local') else -2] for x in (yaml.safe_load(rd(P+'/'+f)) or {}).get('packages',[])]
        except Exception: pass
    for n in set(pk)|{'dbt_date','dbt_expectations','fivetran_utils','codegen','audit_helper','dbt_external_tables','elementary','dbt_artifacts'}: base.setdefault(n.replace('-','_'),Pkg(n))
    env.globals.update(base)
    env.filters.update({k:(lambda x:x) for k in('as_number','as_bool','as_native','as_text')})
    macros={}; bad=0
    for d in cfg.get('macro-paths') or ['macros']:
        for f in files(P+'/'+d,'.sql'):
            src=rd(f); src=re.sub(r'\{%-?\s*(test|materialization|snapshot)\b.*?\{%-?\s*end\1\s*-?%\}','',src,flags=re.S)
            for m in re.finditer(r'\{%-?\s*macro\s+(\w+)\s*\(.*?\{%-?\s*endmacro\s*-?%\}',src,re.S): macros[m.group(1)]=m.group(0)
    class Mac:
        depth=0
        def __init__(s,n): s.n=n; s.t=None
        def __call__(s,*a,**k):
            Mac.depth+=1
            try:
                if Mac.depth>25: return '__deep__'
                if s.t is None: s.t=env.from_string(re.sub(r'(macro\s+)'+s.n,r'\1m_'+s.n,macros[s.n],count=1))
                got=[]
                def ret(x=None): got.append(x); return ''
                mod=s.t.make_module(dict(**{'return':ret}))
                out=str(getattr(mod,'m_'+s.n)(*a,**k)); return got[0] if got else out
            finally: Mac.depth-=1
    class Adapter:
        def dispatch(s,n,macro_namespace=None,packages=None):
            n=str(n).split('.')[-1]
            for c in('bigquery__'+n,'default__'+n,n):
                if c in macros and (c!=n): return Mac(c)
            return getattr(Pkg(str(macro_namespace or 'dbt')),n)
        def quote(s,x): return '`%s`'%x
        def get_columns_in_relation(s,*a): opaque.add('adapter.get_columns_in_relation'); return []
        def __getattr__(s,n):
            if n[:2]=='__': raise AttributeError(n)
            opaque.add('adapter.'+n); return lambda *a,**k: Stub()
    env.globals['adapter']=Adapter()
    for m in macros: env.globals[m]=Mac(m)
    if name: 
        class Own:
            def __getattr__(s,n):
                if n in macros: return Mac(n)
                raise AttributeError(n)
        env.globals[name]=Own()
    out=[]
    for d in mp:
        for f in files(P+'/'+d,'.sql'):
            r=os.path.relpath(f,P+'/'+d).replace('\\','/').split('/'); src=rd(f); rec=dict(name=r[-1][:-4],path='/'.join([d]+r),sql=[],refs=[],sources=[],opaque=[],error=None)
            refs,srcs,cf=set(),set(),conf(r[:-1]+[r[-1][:-4]]); opaque.clear()
            for inc in(False,True):
                st.update(refs=set(),sources=set(),config=dict(cf)); env.globals['is_incremental']=lambda *a:inc
                try: q=env.from_string(src).render()
                except RecursionError: rec['error']='recursion'; break
                except Exception as e: rec['error']=type(e).__name__+': '+str(e)[:100]; break
                refs|=st['refs']; srcs|=st['sources']; rec['config']=st['config']
                if q not in rec['sql']: rec['sql'].append(q)
            rec.update(refs=sorted(refs),sources=sorted(srcs),opaque=sorted(opaque),lines=src.count('\n')+1,jinja=('{%' in src or '{{' in src)); out.append(rec)
    snap=sum(rd(f).count('{% snapshot') +rd(f).count('{%- snapshot') for d in cfg.get('snapshot-paths') or ['snapshots'] for f in files(P+'/'+d,'.sql'))
    py=sum(len(files(P+'/'+d,'.py')) for d in mp); seeds=[os.path.basename(f)[:-4] for d in cfg.get('seed-paths') or cfg.get('data-paths') or ['seeds','data'] for f in files(P+'/'+d,'.csv')]
    snaps=re.findall(r'\{%-?\s*snapshot\s+(\w+)',' '.join(rd(f) for d in cfg.get('snapshot-paths') or ['snapshots'] for f in files(P+'/'+d,'.sql')))
    return dict(models=out,snapshots=snaps,python=py,seeds=seeds,macros=len(macros),packages=sorted(set(pk)))
def block(s,i):
    """end of the brace block that starts at s[i]=='{' (strings and comments respected)"""
    d=0; q=None; k=i
    while k<len(s):
        c=s[k]
        if q:
            if c=='\\': k+=1
            elif c==q: q=None
        elif c in '\'"`': q=c
        elif s.startswith('//',k): k=s.find('\n',k); k=len(s) if k<0 else k
        elif c=='{': d+=1
        elif c=='}':
            d-=1
            if d==0: return k+1
        k+=1
    return len(s)
def dataform():
    out=[]
    for f in files(P,'.sqlx'):
        src=rd(f); s=src; cfgt=''; js=False; prep=False; blocks=[]
        while True:
            m=re.search(r'(?m)^[ \t]*(config|js|pre_operations|post_operations|input\s+"[^"]*"|inputs)\s*\{',s)
            if not m: break
            e=block(s,m.end()-1); b=s[m.end():e-1]; k=m.group(1).split()[0]
            if k=='config': cfgt=b
            elif k=='js': js=True
            elif 'operations' in k: prep=True; blocks.append(b)
            s=s[:m.start()]+s[e:]
        refs=set(); expr=0
        def sub(s,inc):
            nonlocal expr
            o=''; i=0
            while True:
                j=s.find('${',i)
                if j<0: return o+s[i:]
                e=block(s,j+1); x=s[j+2:e-1].strip(); o+=s[i:j]; i=e
                m=re.fullmatch(r'(?:ctx\.)?(?:ref|resolve)\(\s*(.*?)\s*\)',x,re.S)
                if m:
                    a=re.findall(r'["\'`]([^"\'`]+)["\'`]',m.group(1)); n=re.search(r'name\s*:\s*["\']([^"\']+)',m.group(1))
                    t=n.group(1) if n else (a[-1] if a else '__js__'); t=t.split('.')[-1]; x.startswith('ref') and refs.add(t); o+='`p.d.%s`'%t
                elif re.fullmatch(r'(?:ctx\.)?(self|name)\(\)',x): o+='`p.d.__this__`'
                elif (m:=re.match(r'(?:ctx\.)?when\(\s*(?:ctx\.)?incremental\(\)\s*,(.*)\)$',x,re.S)):
                    parts=re.findall(r'`((?:\$\{[^}]*\}|[^`])*)`|"([^"]*)"|\'([^\']*)\'',m.group(1)); parts=[a or b or c for a,b,c in parts]
                    o+=sub((parts[0] if inc else (parts[1] if len(parts)>1 else '')) if parts else '',inc)
                    if not parts: expr+=1
                else: expr+=1; o+='__js__'
        t=re.search(r'\btype\s*:\s*["\'](\w+)',cfgt); t=t.group(1) if t else 'operations'
        q=[]; 
        for inc in(False,True):
            y=sub(s,inc)
            if y not in q: q.append(y)
        nm=re.search(r'\bname\s*:\s*["\']([^"\']+)',cfgt)
        out.append(dict(name=(nm.group(1) if nm else os.path.basename(f)[:-5]).split('.')[-1],path=os.path.relpath(f,P).replace('\\','/'),sql=q,refs=sorted(refs),sources=[],opaque=['js']*bool(expr),error=None,
          config=dict(materialized=t,uniqueKey='uniqueKey' in cfgt,partitionBy='partitionBy' in cfgt,ops=prep,dependencies=re.findall(r'["\']([^"\']+)["\']',(re.search(r'dependencies\s*:\s*\[(.*?)\]',cfgt,re.S) or [0,''])[1]),
             mv='materialized' in re.findall(r'(\w+)\s*:',cfgt) and bool(re.search(r'materialized\s*:\s*true',cfgt))),lines=src.count('\n')+1,jinja=bool(expr)))
    jsd=sum(len(re.findall(r'\b(publish|declare|operate|assert)\s*\(',rd(f))) for f in files(P+'/definitions','.js'))
    return dict(models=out,js_actions=jsd,snapshots=[],seeds=[],python=0,packages=[])
sys.setrecursionlimit(3000); json.dump(dbt() if fw=='dbt' else dataform(),sys.stdout,default=str)

"""Feature groups each rendered model uses (sqlglot, BigQuery dialect; function names from the text), and the dependency closure of every final table.
A static reading: the types of columns of sources are not known, so the type groups are LOWER BOUNDS; models whose text could not be made or parsed are unknown.
usage: static_features.py <rendered.json> <doc-functions.json> <out usage.json> <out closures.json>"""
import collections,json,os,re,statistics,sys
import sqlglot
from sqlglot import exp
import logging; logging.getLogger('sqlglot').setLevel(logging.ERROR)
import groups as G
R=json.load(open(sys.argv[1])); F=json.load(open(sys.argv[2]))
DOC={}
for n,h in F['listed_anchor'].items(): DOC.setdefault(re.sub(r'\s*\(.*','',n),G.function_group(n,h.split('#')[0]))
DOC.update({'IF':'E03','IFNULL':'E03','COALESCE':'E03','NULLIF':'E03','STRING':'T17','DATE':'F06','EXTRACT':'F06'})
KW=set('IN AS ON AND OR NOT FROM SELECT WHERE BY OVER USING UNNEST VALUES EXISTS WHEN THEN ELSE CASE WITH ALL ANY SOME EXCEPT REPLACE STRUCT JOIN UNION INTERSECT HAVING LIMIT OFFSET SAFE_OFFSET ORDINAL SAFE_ORDINAL KEY PARTITION INTERVAL DISTINCT SETS ROLLUP CUBE IS LIKE BETWEEN INSERT INTO SET TABLE VIEW OPTIONS QUALIFY WINDOW RECURSIVE ROWS RANGE NUMERIC BIGNUMERIC DECIMAL BYTES PIVOT UNPIVOT FOR MATCHED CLUSTER END LEFT_ INNER ORDER GROUP CREATE FUNCTION RETURNS PERCENT TABLESAMPLE'.split())
def strip(s):
    return re.sub(r"--[^\n]*|#[^\n]*|/\*.*?\*/|\"\"\".*?\"\"\"|'''.*?'''|\"(?:\\.|[^\"\\\n])*\"|'(?:\\.|[^'\\\n])*'|`[^`]*`",lambda m:' ' if m.group(0)[0] in '-#/' else "''" if m.group(0)[0]!='`' else m.group(0).replace(' ',''),s,flags=re.S)
TY={'BOOLEAN':'T01','BIGINT':'T01','INT':'T01','TEXT':'T02','VARCHAR':'T02','BINARY':'T03','VARBINARY':'T03','DECIMAL':'T04','BIGDECIMAL':'T04','DOUBLE':'T05','FLOAT':'T05','DATE':'T06','DATETIME':'T07','TIMESTAMP':'T07','TIME':'T07','TIMESTAMPTZ':'T08','INTERVAL':'T09','ARRAY':'T11','STRUCT':'T12','JSON':'T13','GEOGRAPHY':'T14','TSTZRANGE':'T10','DATERANGE':'T10','TSRANGE':'T10'}
FT={'F01':['T02'],'F02':['T02'],'F03':['T02'],'E05':['T02'],'F06':['T06'],'F07':['T08'],'F10':['T11'],'F11':['T13'],'F12':['T03'],'F14':['T14'],'F05':['T05'],'A03':['T05'],'A02':[],'F08':['T02']}
def feats(sql):
    t=strip(sql); g=set(); fn=set()
    for m in re.finditer(r'(?<![\w.`@])((?:[A-Za-z_]\w*\s*\.\s*)*[A-Za-z_]\w*)\s*\(',t):
        n=re.sub(r'\s','',m.group(1)).upper()
        if n.startswith('SAFE.'): g.add('E04'); n=n[5:]
        if n in KW: continue
        if n in('LEFT','RIGHT') or n in DOC: fn.add(n); g.add(DOC[n]); g.update(FT.get(DOC[n],()))
        elif re.match(r'(ML|AI)\.',n): fn.add(n); g.add('F20')
        elif n.startswith('__MACRO') : pass
        elif n in('WEEK','ISOWEEK','YEAR','MONTH','DAY','QUARTER'): pass
        else:
            fn.add('?'+n); g.add('H01')
    for n in re.findall(r'\b(CURRENT_(?:DATE|DATETIME|TIME|TIMESTAMP))\b',t,re.I): g.add('F15'); fn.add(n.upper())
    u=t.upper()
    if '|>' in t: g.add('Q18')
    if re.search(r'_TABLE_SUFFIX|_PARTITION(TIME|DATE)|\*`',u): g.add('Q19')
    if 'SYSTEM_TIME' in u: g.add('Q20')
    if 'INFORMATION_SCHEMA' in u: g.add('Q21')
    if re.search(r'@@?\w',t): g.add('Q22')
    if re.search(r'\bCOLLATE\b',u): g.add('T18')
    if re.search(r'\bDECLARE\b|\bBEGIN\b|\bLOOP\b|\bEND IF\b',u): g.add('H06')
    if 'EXECUTE IMMEDIATE' in u: g.add('H07')
    try: trees=[x for x in sqlglot.parse(sql,read='bigquery') if x is not None]
    except Exception as e: return g,fn,False,type(e).__name__
    if not trees: return g,fn,False,'empty'
    for tr in trees:
        if isinstance(tr,exp.Command): return g,fn,False,'statement kept as text by the parser'
        for x in tr.walk():
            c=type(x)
            if c in(exp.With,): g.add('Q14' if x.args.get('recursive') else 'Q03')
            elif c is exp.Subquery:
                g.add('Q03' if isinstance(x.parent,(exp.From,exp.Join)) else 'Q09')
            elif c is exp.Join:
                side=(x.args.get('side') or '').upper(); un=isinstance(x.this,exp.Unnest) or (isinstance(x.this,exp.Table) and x.this.args.get('db') and not str(x.this.args['db']).startswith('`') and len(x.this.parts)==2 and not x.args.get('on') and not x.args.get('using'))
                g.add('Q11' if un else 'Q05' if side in('LEFT','RIGHT','FULL') else 'Q04')
            elif c is exp.Unnest: g.update(('Q11','T11'))
            elif c in(exp.Union,exp.Intersect,exp.Except): g.add('Q06')
            elif c is exp.Group:
                g.add('Q07')
                if any(x.args.get(k) for k in('cube','rollup','grouping_sets')): g.add('A06')
            elif c is exp.Having: g.add('Q07')
            elif c is exp.Distinct: g.add('Q08' if isinstance(x.parent,exp.Select) else 'A01')
            elif c is exp.Exists: g.add('Q10')
            elif c in(exp.Limit,exp.Offset): g.add('Q24')
            elif c is exp.Star: g.add('Q02')
            elif c is exp.Order:
                if isinstance(x.parent,(exp.Select,exp.Subquery,exp.Union)): g.add('Q12')
            elif c is exp.Pivot: g.add('Q13')
            elif c is exp.TableSample: g.add('Q15')
            elif c is exp.MatchRecognize: g.add('Q16')
            elif c is exp.Qualify: g.add('W03')
            elif c is exp.Window:
                f=x.this
                while isinstance(f,(exp.IgnoreNulls,exp.RespectNulls)): f=f.this
                if isinstance(f,(exp.PercentileCont,exp.PercentileDisc)): g.add('W04')
                elif isinstance(f,(exp.RowNumber,exp.Rank,exp.DenseRank,exp.Lag,exp.Lead,exp.FirstValue,exp.LastValue,exp.NthValue,exp.Ntile,exp.PercentRank,exp.CumeDist)): g.add('W01')
                else: g.add('W02')
            elif c in(exp.Case,exp.If,exp.Coalesce,exp.Nullif): g.add('E03')
            elif c in(exp.Cast,exp.TryCast): 
                g.add('T17')
                if c is exp.TryCast: g.add('E04')
            elif c in(exp.Like,exp.ILike): g.update(('E05','T02'))
            elif c in(exp.GT,exp.GTE,exp.LTE,exp.NEQ,exp.In,exp.Between,exp.Is,exp.EQ,exp.LT,exp.And,exp.Or,exp.Not,exp.NullSafeEQ,exp.NullSafeNEQ):
                if c in(exp.GT,exp.GTE,exp.LTE,exp.NEQ,exp.In,exp.Between,exp.NullSafeEQ,exp.NullSafeNEQ) : g.add('E01')
                if c is exp.In and x.args.get('query'): g.add('Q09')
            elif c in(exp.Sub,exp.Mul,exp.Neg,exp.Div): 
                g.add('E02')
                if c is exp.Div: g.add('T05')
            elif c in(exp.BitwiseAnd,exp.BitwiseOr,exp.BitwiseXor,exp.BitwiseLeftShift): g.add('E07')
            elif c in(exp.Bracket,exp.Dot): g.add('E06')
            elif c is exp.DataType: 
                k=TY.get(x.this.name if hasattr(x.this,'name') else str(x.this)); k and g.add(k)
            elif c is exp.Interval: g.add('F06')
            elif c is exp.Literal:
                g.add('T02' if x.is_string else ('T05' if re.search(r'[.eE]',x.this) else 'T01'))
            elif c in(exp.Array,): g.add('T11')
            elif c is exp.Struct: g.add('T12')
            elif c in(exp.Create,exp.Insert,exp.Update,exp.Delete,exp.Merge,exp.TruncateTable): g.add('U11' if c is not exp.Create else 'U12')
            elif c is exp.Select and x.args.get('kind'): g.update(('Q23','T12'))
    return g,fn,True,None
def mat(m,fw):
    c=m.get('config') or {}; k=str(c.get('materialized') or ('view' if fw=='dbt' else 'operations')); st=str(c.get('incremental_strategy') or '')
    if fw=='dbt':
        if k=='incremental':
            if st in('insert_overwrite',): return 'incremental:insert_overwrite',['U06']
            if st in('microbatch','delete+insert'): return 'incremental:'+st,['U07']
            return ('incremental:merge',['U05'] if not (c.get('incremental_predicates') or c.get('merge_update_columns') or c.get('merge_exclude_columns')) else ['U07']) if c.get('unique_key') else ('incremental:append',['U04'])
        r={'table':('table',[]),'view':('view',['U02']),'ephemeral':('ephemeral',['U08']),'materialized_view':('materialized view',['U03'])}.get(k,('materialization not readable',[]) if k=='x' else ('custom materialization',['U15']))
    else:
        if k=='incremental': return ('incremental:merge',['U05']) if c.get('uniqueKey') else ('incremental:append',['U04'])
        if c.get('mv'): return 'materialized view',['U03']
        r={'table':('table',[]),'view':('view',['U02']),'inline':('ephemeral',['U08'])}.get(k,(k,['U11'] if k=='operations' else []))
    return r
def main():
    usage=[]; clos=[]; fnuse=collections.Counter(); fnproj=collections.defaultdict(set); perr=collections.Counter(); unkfn=collections.Counter()
    for r in R:
        if r.get('left_out'): continue
        decl={m['name'] for m in r['models'] if r['framework']=='dataform' and mat(m,'dataform')[0]=='declaration'}; ms={}; pid=r['repo']+':'+r['project']
        for m in r['models']:
            k,mg=mat(m,r['framework'])
            if r['framework']=='dataform' and k in('assertion','declaration','test'): continue
            if r['framework']=='dbt' and (m.get('config') or {}).get('enabled') in(False,'false','False'): continue
            g=set(mg); fn=set(); ok=not m['error'] and bool(m['sql']); why='not rendered' if not ok else None; low=bool(m['opaque']) or k.startswith('materialization not')
            for s in m['sql']:
                a,b,o,e=feats(s); g|=a; fn|=b
                if '__undefined__' in s or '__deep__' in s: low=True
                if not o: ok=False; why='not parsed: '+e; perr[e]+=1
            c=m.get('config') or {}
            if c.get('pre_hook') or c.get('post_hook') or c.get('pre-hook') or c.get('post-hook') or c.get('ops'): g.add('U10')
            if c.get('partition_by') or c.get('partitionBy') or c.get('cluster_by'): g.add('U13')
            if c.get('on_schema_change') not in(None,'ignore'): g.add('U12')
            ms[m['name']]=dict(kind=k,g=g,ok=ok,why=why,low=low,refs=set(m['refs'])|set(c.get('dependencies') or []) if r['framework']=='dataform' else set(m['refs']),lines=m['lines'])
            for n in fn:
                if n[0]!='?': fnuse[n]+=1; fnproj[n].add(pid)
                else: unkfn[n]+=1
        refd={x for n,m in ms.items() for x in m['refs'] if x!=n}; known=set(ms)|set(r['seeds'])
        for n,m in ms.items(): usage.append(dict(project=pid,framework=r['framework'],group=r['group'],kind=m['kind'],ok=m['ok'],why=m['why'],low=m['low'],groups=sorted(m['g']),lines=m['lines'],final=n not in refd))
        for n,m in ms.items():
            if n in refd or m['kind'].startswith(('ephemeral','operations')): continue
            seen=set(); st=[n]; un=[]; snap=False
            while st:
                x=st.pop()
                if x in seen: continue
                if x in ms: seen.add(x); st+=ms[x]['refs']
                elif x in r['snapshots']: snap=True
                elif x in r['seeds'] or x in decl: pass
                else: un.append(x)
            g=set().union(*[ms[x]['g'] for x in seen]); 
            if snap: g.add('U09')
            clos.append(dict(project=pid,framework=r['framework'],group=r['group'],kind=m['kind'],size=len(seen),lines=sum(ms[x]['lines'] for x in seen),groups=sorted(g),unknown=[k for k,v in dict(unreadable=any(not ms[x]['ok'] for x in seen)).items() if v],lower=any(ms[x]['low'] for x in seen) or bool(un),unresolved_refs=len(un) if r['framework']=='dbt' else 0,own=len(ms[n]['g'])))
    json.dump(dict(models=usage,functions={k:[v,len(fnproj[k])] for k,v in fnuse.most_common()},functions_not_documented=unkfn.most_common(60),parse_errors=perr.most_common()),open(sys.argv[3],'w'))
    json.dump(clos,open(sys.argv[4],'w'))
    print(len(usage),sum(not u['ok'] for u in usage),len(clos),sum(bool(c['unknown']) for c in clos),sum(c['lower'] for c in clos)); print(perr); print(unkfn.most_common(40))
if __name__=='__main__': main()

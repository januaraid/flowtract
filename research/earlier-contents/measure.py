"""measure.py k s outdir [fixed]: k unordered references of one table whose maker sends s statements.
One node per reference that holds one of the contents 0..s (0: before the run), picked by one drawn number."""
import sys,json,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import mk
k,s=int(sys.argv[1]),int(sys.argv[2]); out=sys.argv[3]; fixed=len(sys.argv)>4; os.makedirs(out,exist_ok=True)
D=['raw.orders']
C='order_id, amount'
ts=[mk.table('mart.base',f'SELECT {C} FROM {{raw.orders}}',['raw.orders']),mk.inc('mart.before','SELECT CAST(NULL AS INT64) AS order_id, CAST(NULL AS INT64) AS amount FROM (SELECT 1) WHERE FALSE','SELECT order_id, amount FROM {mart.before} WHERE FALSE',[])]
prev='{raw.orders}'
for i in range(1,s+1):
    q=f'SELECT {C} FROM {{mart.base}}' if i==1 else f'SELECT {C} FROM {{mart.m{i-1}}} UNION ALL SELECT {C} FROM {{mart.base}}'
    ts.append(mk.table(f'mart.m{i}',q,['mart.base'] if i==1 else [f'mart.m{i-1}','mart.base']))
for r in range(1,k+1):
    if fixed:
        v='mart.before' if r==1 else f'mart.m{s}'
        ts.append(mk.table(f'mart.seen{r}',f'SELECT {C} FROM {{{v}}}',[v])); ts.append(mk.table(f'mart.r{r}',f'SELECT {C} FROM {{mart.seen{r}}}',[f'mart.seen{r}'])); continue
    ts.append(mk.table(f'mart.pick{r}','SELECT RAND() AS c',[]))
    parts=[]
    for i in range(0,s+1):
        t='mart.before' if i==0 else f'mart.m{i}'
        lo,hi=i/(s+1),(i+1)/(s+1)
        parts.append(f'SELECT t.order_id, t.amount FROM {{{t}}} AS t CROSS JOIN {{mart.pick{r}}} AS p WHERE p.c >= {lo} AND p.c < {hi}')
    ts.append(mk.table(f'mart.seen{r}',' UNION ALL '.join(parts),['mart.before',f'mart.pick{r}']+[f'mart.m{i}' for i in range(1,s+1)]))
    ts.append(mk.table(f'mart.r{r}',f'SELECT {C} FROM {{mart.seen{r}}}',[f'mart.seen{r}']))
ts.append(mk.table('mart.final',' UNION ALL '.join(f'SELECT {C} FROM {{mart.r{r}}}' for r in range(1,k+1)),[f'mart.r{r}' for r in range(1,k+1)]))
mk.write(os.path.join(out,'c.json'),ts,D)

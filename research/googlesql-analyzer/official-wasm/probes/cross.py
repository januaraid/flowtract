"""Cross-compare two results.json (verdict, error text, output columns). usage: cross.py <a> <b>"""
import json, sys
def load(p):
    d = json.load(open(p, encoding='utf-8')); out = {}
    for c in d['cases']:
        cols = c.get('output_columns')
        for s in c.get('statements', []):
            if s.get('output_columns') is not None: cols = s['output_columns']
        out[c['case']] = (c['verdict'], (c.get('error') or '').strip(), cols)
    return out
a, b = load(sys.argv[1]), load(sys.argv[2])
dv = [k for k in a if a[k][0] != b[k][0]]
de = [k for k in a if a[k][0] == b[k][0] and a[k][1] != b[k][1]]
dc = [k for k in a if a[k][0] == b[k][0] == 'accepted' and a[k][2] != b[k][2]]
print('cases', len(a), 'verdict differs', len(dv), 'error text differs', len(de), 'output columns differ', len(dc))
for k in dv: print('VERDICT', k, '|', a[k][0], a[k][1][:150], '|', b[k][0], b[k][1][:150])
for k in de: print('ERRTEXT', k, '|', a[k][1][:170], '|', b[k][1][:170])
for k in dc: print('COLUMNS', k, '|', a[k][2], '|', b[k][2])

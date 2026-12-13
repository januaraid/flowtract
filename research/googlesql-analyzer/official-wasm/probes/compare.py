"""Compare results.json of gsqldump with the corpus expectations (cases.json) and, if present,
with the BigQuery reference (bigquery/results.json). usage: compare.py <corpus dir> <results.json>"""
import json, sys, os
corpus, res = sys.argv[1], sys.argv[2]
cases = {os.path.basename(c['file'])[:-4]: c for c in json.load(open(os.path.join(corpus, 'cases.json'), encoding='utf-8'))}
r = json.load(open(res, encoding='utf-8'))
def klass(c):
    if c['verdict'] == 'accepted': return 'accept'
    e = c.get('error') or ''
    return 'syntax_error' if e.startswith('Syntax error') else 'semantic_error'
agree = 0; rows = []
for c in r['cases']:
    exp = cases[c['case']]
    got = klass(c)
    cols = c.get('output_columns')
    for s in c.get('statements', []):
        if s.get('output_columns') is not None: cols = s['output_columns']
    colmis = ''
    if got == 'accept' and exp['expected'] == 'accept' and exp.get('expected_columns'):
        ec = exp['expected_columns']
        if cols is None or len(cols) != len(ec) or any(a['name'] != b['name'] or (b['type'] is not None and a['type'] != b['type']) for a, b in zip(cols, ec)):
            colmis = 'COLUMNS got=%s expected=%s' % (cols, ec)
    if got == exp['expected'] and not colmis: agree += 1
    else: rows.append((c['case'], exp['expected'], got, (c.get('error') or '').replace('\n', ' ')[:260], colmis))
print('cases', len(r['cases']), 'agree with expectation', agree, 'differ', len(rows))
for x in rows: print(' | '.join(x))

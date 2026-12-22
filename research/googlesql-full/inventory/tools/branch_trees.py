"""Outline of the resolved trees for an aggregate, a window function and a subquery in the branch of IF that is not chosen, and for a three-operand AND.
usage: branch_trees.py <out.txt>   (pinned module, product settings, invented statements)"""
import sys
import gsql as g
C={'aggregate':'SELECT IF(COUNT(*) > 0, 0, SUM(DIV(1, d))) AS a FROM UNNEST([0]) AS d','window':'SELECT IF(d = 0, 0, SUM(DIV(1, d)) OVER ()) AS a FROM UNNEST([0]) AS d',
 'subquery':'SELECT IF(d = 0, 0, (SELECT DIV(1, d))) AS a FROM UNNEST([0]) AS d','three-operand AND':'SELECT d = 1 AND d = 2 AND d = 3 AS a FROM UNNEST([0]) AS d'}
def show(m,d,o):
    n=m.DESCRIPTOR.name; e=0
    if n.startswith('Resolved') and n.endswith('Proto') and not n.startswith('ResolvedColumnProto') and not any(f.message_type and f.name.endswith('_node') for f,_ in m.ListFields()):
        x=''
        for f,v in m.ListFields():
            if f.name=='column': x+=' -> column %d'%v.column_id
            if f.name=='column_id' : x+=' %s'%v
        p=m
        while p is not None:
            if 'function' in p.DESCRIPTOR.fields_by_name and p.HasField('function'): x+=' '+p.function.name
            p=p.parent if 'parent' in p.DESCRIPTOR.fields_by_name and p.HasField('parent') else None
        o.append('  '*d+n[8:-5]+x); e=1
    for f,v in m.ListFields():
        if f.message_type and f.name not in('column_list','signature','type','output_column_list','column'):
            for y in (v if hasattr(v,'__len__') and not hasattr(v,'ListFields') else [v]):
                if f.name=='parent':
                    # fields inherited from the parent message are read at the same level
                    for q,z in y.ListFields():
                        if q.message_type and q.name not in('column_list','type','parent','function','signature'):
                            for t in (z if hasattr(z,'__len__') and not hasattr(z,'ListFields') else [z]): 
                                if hasattr(t,'ListFields'): show(t,d+e,o)
                elif hasattr(y,'ListFields'): show(y,d+e,o)
o=[]
for k,v in g.analyze(C,{}).items():
    o.append('== %s: %s\n%s'%(k,C[k],v[0])); show(v[1],1,o) if v[0]=='ok' else o.append(v[1])
open(sys.argv[1],'w',encoding='utf-8',newline='\n').write('\n'.join(o)+'\n')

from cases import *
import cases
pa={'mart.a (before)':oc}
one='SELECT order_id, amount FROM {%s}'
A=table('mart.a',src,D); R=table('mart.r',one%'mart.a',[]); F=table('mart.final',one%'mart.r',['mart.r'])
key=lambda t: 'ALTER TABLE {%s} ADD PRIMARY KEY (order_id) NOT ENFORCED'%t
go('q_keyr',[A,R,F],[op('mart.k',[key('mart.r')],['mart.r'],False)],meta=pa)
go('q_keya',[A,R,F],[op('mart.k',[key('mart.a')],['mart.a'],False)],meta=pa)
fn='CREATE OR REPLACE FUNCTION {mart.f}(x INT64) AS (x + 1)'
go('q_fn',[A,table('mart.r','SELECT {mart.f}(order_id) AS order_id, amount FROM {mart.a}',['mart.f']),F],[op('mart.f',[fn],[],True)],meta=pa)
go('q_fnno',[A,table('mart.r','SELECT {mart.f}(order_id) AS order_id, amount FROM {mart.a}',['mart.f']),F],[op('mart.f',[fn],[],False)],meta=pa)

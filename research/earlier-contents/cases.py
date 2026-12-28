import json,copy
from mk import *
D=['raw.orders']
oc=[('order_id','INT64'),('amount','INT64')]
src='SELECT order_id, amount FROM {raw.orders}'
def go(n,t,o=[],meta=None):
    write(n+'.json',t,D,o); r=rows('raw.orders',oc)
    for k,c in (meta or {}).items(): r+=rows(k,c)
    json.dump(r,open(n+'.meta.json','w'))
A=table('mart.a',src,D)
B=table('mart.b','SELECT order_id, amount FROM {mart.a}',['mart.a'])
# read of an earlier node through the order, source named directly
go('trans',[A,B,table('mart.c','SELECT x.order_id, x.amount FROM {mart.a} x JOIN {raw.orders} y ON x.order_id = y.order_id',['mart.b'])])
# view maker looked through
V=table('mart.v','SELECT order_id, amount FROM {mart.a}',['mart.a'],type='view',enumType='VIEW')
go('view',[A,V,table('mart.w',src,['mart.v']),table('mart.c','SELECT order_id, amount FROM {mart.v}',['mart.w'])])
# cycle avoidance
P=table('mart.prev','SELECT order_id, amount FROM {mart.final}',[])
F=table('mart.final',src+' UNION ALL SELECT order_id, amount FROM {mart.prev}',D+['mart.prev'])
go('past0',[P,F]); go('past',[P,F],meta={'mart.final (before)':oc}); go('pastcols',[P,F],meta={'mart.final (before)':oc[:1]})
FI=inc('mart.final',src+' WHERE order_id NOT IN (SELECT order_id FROM {mart.prev})',src+' WHERE order_id NOT IN (SELECT order_id FROM {mart.prev})',D+['mart.prev'])
go('pastinc',[P,FI],meta={'mart.final (before)':oc})
# unordered
go('unord',[A,B,table('mart.x',src,D),table('mart.c','SELECT b.order_id, x.amount FROM {mart.b} b JOIN {mart.x} x ON x.order_id=b.order_id',['mart.b'])])
# idle create
mk='CREATE TABLE IF NOT EXISTS {mart.a} (order_id INT64, amount INT64)'
go('idle',[A,table('mart.c','SELECT order_id, amount FROM {mart.a}',['mart.a'],preOps=[mk])])
go('idlepart',[A,table('mart.c','SELECT order_id, amount FROM {mart.a}',['mart.a'],preOps=[mk+' PARTITION BY RANGE_BUCKET(order_id, GENERATE_ARRAY(0,100,10))'])])
go('idleview',[A,V,table('mart.c','SELECT order_id, amount FROM {mart.v}',['mart.v'],preOps=[mk.replace('mart.a','mart.v')])])
go('idleunord',[A,table('mart.c',src,D,preOps=[mk])])
# the safeguard of a first run
mkf='CREATE TABLE IF NOT EXISTS {mart.final} (order_id INT64, amount INT64)'
def prev(pre,q='SELECT order_id, amount FROM {mart.final}',**k): return table('mart.prev',q,[],preOps=pre,**k)
m={'mart.final (before)':oc}
go('begun',[prev([mkf]),F],meta=m)
go('beguninc',[prev([mkf]),FI],meta=m)
go('begunpart',[prev([mkf+' PARTITION BY RANGE_BUCKET(order_id, GENERATE_ARRAY(0,100,10))']),F],meta=m)
go('beguncols',[prev(['CREATE TABLE IF NOT EXISTS {mart.final} (order_id INT64, total INT64)']),F],meta=m)
go('begunnn',[prev(['CREATE TABLE IF NOT EXISTS {mart.final} (order_id INT64 NOT NULL, amount INT64)']),F],meta=m)
go('begunas',[prev(['CREATE TABLE IF NOT EXISTS {mart.final} AS SELECT 1 AS order_id, 2 AS amount']),F],meta=m)
go('begunif',[prev(['IF CURRENT_DATE() > DATE "2020-01-01" THEN '+mkf+'; END IF']),F],meta=m)
go('begunlate',[prev(['CREATE TEMP TABLE z AS SELECT order_id FROM {mart.final}',mkf]),F],meta=m)
P2=table('mart.p2','SELECT order_id, amount FROM {mart.final}',[])
FJ=table('mart.final',src+' UNION ALL SELECT order_id, amount FROM {mart.prev} UNION ALL SELECT order_id, amount FROM {mart.p2}',D+['mart.prev','mart.p2'])
go('begunhalf',[prev([mkf]),P2,FJ],meta=m)
P3=table('mart.p2','SELECT order_id, amount FROM {mart.final}',['mart.prev'])
go('beguntwo',[prev([mkf]),P3,FJ],meta=m)
FV=table('mart.final',src+' UNION ALL SELECT order_id, amount FROM {mart.prev}',D+['mart.prev'],type='view',enumType='VIEW')
go('begunview',[prev([mkf]),FV],meta=m)
# an idle CREATE with a query
def c3(pre): return table('mart.final','SELECT order_id, amount FROM {mart.a}',['mart.a'],preOps=pre)
go('idleas',[A,c3(['CREATE TABLE IF NOT EXISTS {mart.a} AS SELECT DIV(1,0) AS x'])])
go('idlelost',[A,c3(['CREATE TEMP TABLE z AS SELECT 1 AS x','DROP TABLE z','CREATE TABLE IF NOT EXISTS {mart.a} AS SELECT x FROM z'])])
go('idleself',[A,c3(['CREATE TABLE IF NOT EXISTS {mart.a} AS SELECT order_id FROM {mart.final}'])])
go('idlenone',[A,c3(['CREATE TABLE IF NOT EXISTS {mart.a} AS SELECT order_id FROM {mart.nowhere}'])])
# the order goes through mart.mid, which the closure of mart.prev lacks; an operation runs a procedure
PF=table('mart.prev','SELECT order_id, amount FROM {mart.final}',[])
MID=table('mart.mid',src,D+['mart.prev'])
FM=table('mart.final',src,D+['mart.mid'])
go('pastmid',[PF,MID,FM],[op('mart.runs',['CALL {mart.proc}()'],[],False)],meta=m)
S=src+' UNION ALL SELECT order_id, amount FROM {mart.prev}'
go('beguninc',[prev([mkf]),inc('mart.final',S,S,D+['mart.prev'])],meta=m)

from cases import *
import cases
cases.D=['raw.orders','raw.log']
ins=lambda v:'INSERT INTO {raw.log} (order_id, amount) VALUES (%d, 1)'%v
Fl=lambda **k: table('mart.final','SELECT order_id, amount FROM {raw.log}',['raw.log'],preOps=[ins(1)],**k)
Fr=table('mart.final','SELECT order_id, amount FROM {raw.log}',['raw.log'])
G=table('mart.g',src,D,postOps=[ins(2)])
Fd=table('mart.final',src,D,preOps=[ins(1)],postOps=['INSERT INTO {raw.log} (order_id, amount) SELECT order_id+1, amount FROM {raw.log} WHERE order_id=1'])
O=op('mart.w',[ins(2)],[],False)
m={'raw.log':oc}
go('l_own',[Fl()],meta=m); go('l_other',[Fr,G],meta=m); go('l_op',[Fr],[O],meta=m); go('l_both',[Fl(),G],meta=m); go('l_late',[Fd,G],meta=m)
go('l_pre',[table('mart.final',src,D,preOps=['INSERT INTO {raw.log} (order_id, amount) SELECT order_id+1, amount FROM {raw.log} WHERE order_id=1']),G],meta=m)
go('l_after',[Fr],[op('mart.w',[ins(2)],['mart.final'],False)],meta=m)
V=table('mart.final','SELECT order_id, amount FROM {raw.log}',['raw.log'],type='view',enumType='VIEW')
go('l_view',[V],[op('mart.w',[ins(2)],['mart.final'],False)],meta=m)
go('l_makes',[Fr],[op('mart.w',['CREATE OR REPLACE VIEW {raw.log} AS SELECT 1 AS order_id, 2 AS amount'],[],False)],meta=m)
go('l_free',[Fr],meta=m)
FI=inc('mart.final','SELECT order_id, amount FROM {raw.log}','SELECT order_id, amount FROM {raw.log}',['raw.log'])
go('l_state',[FI],[op('mart.w',['DELETE FROM {mart.final} WHERE order_id = 1'],[],False)],meta=m)
# a later entry that makes the name a view, an external table or a stored copy; `mart.a` holds rows of this run
def late(n,sql,deps=['mart.final']): go(n,[Fr,table('mart.a',src,D)],[op('mart.w',[sql],deps,False)],meta=m)
late('l_vlate','CREATE OR REPLACE VIEW {raw.log} AS SELECT order_id, amount FROM {mart.a}')
late('l_xlate',"CREATE OR REPLACE EXTERNAL TABLE {raw.log} OPTIONS (format = 'CSV', uris = ['gs://demo-bucket/a.csv'])")
late('l_clate','CREATE OR REPLACE TABLE {raw.log} CLONE {mart.a}')
# only the form with a list of columns leaves a table without rows
late('l_clone','CREATE TABLE IF NOT EXISTS {raw.log} CLONE {mart.a}',[])
late('l_copy','CREATE TABLE IF NOT EXISTS {raw.log} COPY {mart.a}',[])
late('l_as','CREATE TABLE IF NOT EXISTS {raw.log} AS SELECT order_id, amount FROM {mart.a}',[])
late('l_cols','CREATE TABLE IF NOT EXISTS {raw.log} (order_id INT64, amount INT64)',[])
# another entry makes the table of a node that keeps its content
def ahead(n,t,sql,deps=[]): go(n,[t],[op('mart.w',[sql],deps,False)],meta=m)
mk='CREATE TABLE IF NOT EXISTS {mart.final} '
ahead('l_mcols',FI,mk+'(order_id INT64, amount INT64)'); ahead('l_mas',FI,mk+'AS SELECT 1 AS order_id, 2 AS amount')
ahead('l_mlate',FI,mk+'(order_id INT64, amount INT64)',['mart.final']); ahead('l_mfull',Fr,mk+'(order_id INT64, amount INT64)')

import re
src=open('cases.py').read()
exec(src)
def lit(name,ref):
    t=table('mart.prev','SELECT order_id, amount FROM {mart.final}',[]); t['query']='SELECT order_id, amount FROM `'+ref+'`'
    go(name,[t,F],meta=m)
lit('casepast','demo-shop.MART.final'); lit('noproj','mart.final')
u=table('mart.u','SELECT order_id, amount FROM {raw.orders}',['raw.orders']); u2=table('mart.final',src and 'SELECT 1',[]) 
x=table('mart.final','SELECT 1 AS order_id, 2 AS amount',[]); x['query']='SELECT order_id, amount FROM `mart.u`'
go('noprojeither',[u,x]); y=dict(x); y['query']='SELECT order_id, amount FROM `demo-shop.raw.ORDERS`'; go('casesrc',[y])

from cases import *
import cases
cases.D=['raw.orders','raw.log']
one='SELECT order_id, amount FROM {%s}'
ins='INSERT INTO {raw.log} (order_id, amount) VALUES (2, 1)'
vw=lambda n,t,d: table(n,one%t,d,type='view',enumType='VIEW')
m={'raw.log':oc}; pa={'mart.a (before)':oc}
fin=lambda q,d,**k: table('mart.final',q,d,**k)
j='SELECT x.order_id, y.amount FROM {%s} x JOIN {%s} y ON y.order_id=x.order_id'
# the writer waits for the view; the target reads the view after it
go('w_late',[vw('mart.v','raw.log',['raw.log']),table('mart.e',src,['raw.orders','mart.v'],postOps=[ins]),fin(j%('mart.v','mart.e'),['mart.v','mart.e'])],meta=m)
# no order between the view and the writer, both listings
E=table('mart.e',src,['raw.orders'],postOps=[ins]); V=vw('mart.v','raw.log',['raw.log'])
go('w_ve',[V,E,fin(j%('mart.v','mart.e'),['mart.v','mart.e'])],meta=m)
go('w_ev',[E,V,fin(j%('mart.v','mart.e'),['mart.v','mart.e'])],meta=m)
# the reader of the view has no order with the writer
M=table('mart.m',one%'mart.v',['mart.v'])
go('w_mid',[E,V,M,fin(j%('mart.m','mart.e'),['mart.m','mart.e'])],meta=m)
go('w_mid2',[V,M,E,fin(j%('mart.m','mart.e'),['mart.m','mart.e'])],meta=m)
# the target writes itself what the view reads
go('w_self',[V,fin(one%'mart.v',['mart.v'],preOps=[ins])],meta=m)
go('w_declared',[E,vw('mart.v','raw.log',['raw.log','mart.e']),fin(j%('mart.v','mart.e'),['mart.v','mart.e'])],meta=m)
# a view of what earlier runs left; its reader before, without an order, after the maker
A=table('mart.a',src,D); P=vw('mart.v','mart.a',[])
go('w_past',[P,table('mart.r',one%'mart.v',['mart.v']),table('mart.a',src,D+['mart.r']),fin(one%'mart.r',['mart.r','mart.a'])],meta=pa)
go('w_pastno',[P,table('mart.r',one%'mart.v',['mart.v']),A,fin(one%'mart.r',['mart.r'])],meta=pa)
go('w_pastaft',[P,table('mart.a',src,D+['mart.v']),table('mart.r',one%'mart.v',['mart.v','mart.a']),fin(one%'mart.r',['mart.r'])],meta=pa)
# the maker begins the table and reads the view of its earlier contents
go('w_begin',[P,table('mart.a',one%'mart.v',['mart.v'],preOps=[mk]),fin(one%'mart.a',['mart.a'])],meta=pa)
# a reader without an order next to a script that writes another table a view shows
go('w_seen',[A,V,table('mart.r',one%'mart.a',[]),table('mart.e',src,['raw.orders','mart.v'],postOps=[ins]),fin(j%('mart.r','mart.e'),['mart.r','mart.e'])],meta={**m,**pa})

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

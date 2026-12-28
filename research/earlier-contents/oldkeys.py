from cases import *
pa={'mart.a (before)':oc}
pk='ALTER TABLE {mart.p} ADD PRIMARY KEY (order_id) NOT ENFORCED'
fk='ALTER TABLE {mart.a} ADD FOREIGN KEY (order_id) REFERENCES {mart.p}(order_id) NOT ENFORCED'
P_=inc('mart.p',src,src+' WHERE FALSE',D,postOps=[pk],incrementalPreOps=['DELETE FROM {mart.p} WHERE amount > 5'])
Pn=inc('mart.p',src,src+' WHERE FALSE',D,postOps=[pk])
j='SELECT x.order_id, x.amount FROM {mart.a} x JOIN {mart.p} y ON x.order_id = y.order_id'
R=table('mart.r',j,['mart.p'])
def A_(deps,post=[fk]): return table('mart.a','SELECT order_id, amount FROM {mart.p}',['mart.p']+deps,postOps=post)
F=lambda deps: table('mart.final','SELECT r.order_id, r.amount FROM {mart.r} r'+(' JOIN {mart.a} a ON a.order_id = r.order_id' if 'mart.a' in deps else ''),['mart.r']+deps)
go('kp_past',[P_,A_(['mart.r']),R,F(['mart.a'])],meta=pa)
go('kp_unord',[P_,A_([]),R,F([])],meta=pa)
go('kp_nokey',[P_,A_(['mart.r'],[]),R,F(['mart.a'])],meta=pa)
go('kp_noorder_ok',[P_,A_([]),table('mart.r',j,['mart.p','mart.a']),F([])],meta=pa)

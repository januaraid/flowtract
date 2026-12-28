"""mk(name, tables=[], decls=[], ops=[]) writes an invented Dataform compile result."""
import json,sys,os
P='demo-shop'
def tgt(n): s,t=n.split('.'); return {"schema":s,"name":t,"database":P}
def q(s):
    import re
    return re.sub(r'\{(\w+\.\w+)\}', lambda m:'`'+P+'.'+m[1]+'`', s)
def table(name,sql,deps,**k):
    t={"type":"table","target":tgt(name),"query":q(sql),"disabled":False,"fileName":"definitions/"+name+".sqlx","dependencyTargets":[tgt(d) for d in deps],"hermeticity":"NON_HERMETIC" if deps else "HERMETIC","canonicalTarget":tgt(name),"enumType":"TABLE"}
    for a in('incrementalQuery',):
        if a in k:k[a]=q(k[a])
    for a in('preOps','postOps','incrementalPreOps','incrementalPostOps'):
        if a in k:k[a]=[q(x) for x in k[a]]
    t.update(k); return t
def inc(name,sql,isql,deps,**k):
    return table(name,sql,deps,type="incremental",protected=False,enumType="INCREMENTAL",incrementalQuery=isql,onSchemaChange="IGNORE",incrementalStrategy="INCREMENTAL_STRATEGY_UNSPECIFIED",**k)
def op(name,sqls,deps,out=True): 
    return {"target":tgt(name),"queries":[q(s) for s in sqls],"fileName":"definitions/"+name+".sqlx","hasOutput":out,"dependencyTargets":[tgt(d) for d in deps],"hermeticity":"NON_HERMETIC","canonicalTarget":tgt(name)}
def decl(n): return {"target":tgt(n),"fileName":"definitions/"+n+".sqlx","canonicalTarget":tgt(n)}
def write(path,tables,decls,ops=[]):
    d={"tables":tables,"operations":ops,"assertions":[],"projectConfig":{"warehouse":"bigquery","defaultSchema":"staging","assertionSchema":"assertions","defaultDatabase":P,"defaultLocation":"US"},"graphErrors":{},"declarations":[decl(x) for x in decls],"dataformCoreVersion":"3.2.1","targets":[x["target"] for x in tables+ops]+[tgt(x) for x in decls],"jitData":{}}
    json.dump(d,open(path,'w',encoding='utf-8'),indent=1)
def rows(n,cols):
    s,t=n.split('.')
    return [{"table_catalog":P,"table_schema":s,"table_name":t,"column_name":c,"ordinal_position":i+1,"is_nullable":"YES","data_type":ty,"collation_name":None} for i,(c,ty) in enumerate(cols)]

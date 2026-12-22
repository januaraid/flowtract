import base64,gzip,hashlib,re,sys
src,wasm,shell,out,extra=sys.argv[1:6]
t=open(src,encoding='utf8').read(); s=open(shell,encoding='utf8').read()
i=t.rindex('<script>'); 
t=t[:i]+'<script type="application/gzip" id="viewer">'+base64.b64encode(gzip.compress(open(wasm,'rb').read(),9,mtime=0)).decode()+'</script>\n<script type="application/gzip" data-part="olddiff">'+base64.b64encode(gzip.compress(open(extra,'rb').read(),9,mtime=0)).decode()+'</script>\n<script>'+s+'</script></body></html>'
h="'sha256-"+base64.b64encode(hashlib.sha256(s.encode()).digest()).decode()+"' 'wasm-unsafe-eval'"
t=re.sub(r"script-src '[^']+'",lambda m:'script-src '+h,t,count=1)
open(out,'w',encoding='utf8',newline='').write(t); print(len(t))

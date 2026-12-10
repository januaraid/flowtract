"""Embed prototypes/diagrams/diagrams.json (written by Diagrams.lean) into the mockup.
Deterministic: the JSON is re-serialized with sorted keys; '<' is escaped."""
import json, re, sys
src, html = sys.argv[1], sys.argv[2]
d = json.load(open(src, encoding='utf-8'))
blob = json.dumps(d, ensure_ascii=False, sort_keys=True, separators=(',', ':')).replace('<', '\\u003c')
s = open(html, encoding='utf-8').read()
s, n = re.subn(r'(<script type="application/json" id="diagrams">).*?(</script>)', lambda m: m.group(1) + '\n' + blob + '\n' + m.group(2), s, flags=re.S)
assert n == 1
open(html, 'w', encoding='utf-8', newline='\n').write(s)
print('embedded', len(blob), 'bytes')

"""Assemble one HTML file that needs no server and no network.

    python make_page.py wasm <ui.js> <ui.wasm> <data file> <css file> <out .html>
    python make_page.py js <generated .js> <data file> <css file> <out .html>
"""
import base64
import gzip
import hashlib
import sys
from pathlib import Path

here = Path(__file__).resolve().parent.parent
kind, args = sys.argv[1], [Path(a) for a in sys.argv[2:]]


def pack(b):
    return base64.b64encode(gzip.compress(b, 9, mtime=0)).decode()


shell = (here / "shell" / "shell.js").read_text(encoding="utf-8")
unpack = """
async function part(id) {
  const b = Uint8Array.from(atob(document.getElementById(id).textContent), c => c.charCodeAt(0));
  return new Uint8Array(await new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
}
const store = { getItem(k) { try { return localStorage.getItem(k); } catch { return null; } }, setItem(k, v) { try { localStorage.setItem(k, v); } catch {} } };
"""
if kind == "wasm":
    loader, wasm, data, css, out = args
    script = loader.read_text(encoding="utf-8") + (here / "shell" / "core_wasm.js").read_text(encoding="utf-8") + shell + unpack + """
(async () => {
  const [code, data] = await Promise.all([part('code'), part('data')]);
  const M = await LeanUi({ wasmBinary: code });
  window.ui = runShell(window.core = wasmCore(M), new TextDecoder().decode(data), document.getElementById('app'), store);
  window.uiMemory = () => M.wasmMemory.buffer.byteLength;
  document.documentElement.dataset.ready = Math.round(performance.now());
})();
"""
    parts = f'<script type="application/octet-stream" id="code">{pack(wasm.read_bytes())}</script>\n'
    allow = " 'wasm-unsafe-eval'"
else:
    gen, data, css, out = args
    script = gen.read_text(encoding="utf-8") + shell + unpack + """
(async () => {
  const data = new TextDecoder().decode(await part('data'));
  window.ui = runShell(window.core = leanCore, data, document.getElementById('app'), store);
  document.documentElement.dataset.ready = Math.round(performance.now());
})();
"""
    parts, allow = "", ""
if "</script" in script.lower():
    sys.exit("the script contains an end tag")
style = css.read_text(encoding="utf-8")


def h(s):
    return "'sha256-" + base64.b64encode(hashlib.sha256(s.encode()).digest()).decode() + "'"


page = f"""<!doctype html>
<html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src {h(script)}{allow}; style-src {h(style)}; base-uri 'none'; form-action 'none'">
<title>UI の形式化の試作（研究用）</title><style>{style}</style></head><body><div id="app"></div>
{parts}<script type="application/octet-stream" id="data">{pack(data.read_bytes())}</script>
<script>{script}</script></body></html>
"""
out.write_text(page, encoding="utf-8", newline="")
print(f"{out}: {out.stat().st_size} bytes")

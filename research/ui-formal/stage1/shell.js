'use strict';
const T = {}, now = () => performance.now();
const el = p => document.querySelector('[data-part="' + p + '"]');
async function raw(e) {
  const bin = atob(e.textContent), n = bin.length, b = new Uint8Array(n); for (let i = 0; i < n; i++) b[i] = bin.charCodeAt(i);
  return new Uint8Array(await new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
}
let X; const enc = new TextEncoder(), dec = new TextDecoder();
function put(s) { const b = enc.encode(s + '\0'); const p = X.buffer(b.length); new Uint8Array(X.memory.buffer, p, b.length).set(b); return p; }
window.T = T; window.mem = () => X.memory.buffer.byteLength;
const NS = 'http://www.w3.org/1999/xhtml';
function make(n) {
  if (typeof n === 'string') return document.createTextNode(n);
  const e = document.createElement(n[0]), a = n[1]; for (let i = 0; i < a.length; i += 2) e.setAttribute(a[i], a[i + 1]);
  for (const k of n[2]) e.appendChild(make(k)); return e;
}
function patch(d, p) {
  if (p === null) return; if ('t' in p) { d.data = p.t; return; } if ('r' in p) { d.replaceWith(make(p.r)); return; }
  if (p.a) { const w = new Set(); for (let i = 0; i < p.a.length; i += 2) { w.add(p.a[i]); d.setAttribute(p.a[i], p.a[i + 1]); } for (const x of Array.from(d.attributes)) if (!w.has(x.name)) d.removeAttribute(x.name); }
  const c = d.childNodes, k = p.k, at = []; for (let i = 0; i < k.length; i += 2) at.push(c[k[i]]);
  for (let i = 0; i < k.length; i += 2) patch(at[i / 2], k[i + 1]);
  while (c.length > p.n) d.lastChild.remove(); if (p.m) for (const n of p.m) d.appendChild(make(n));
}
// one call: the time in the module, in reading the answer, in the page (style and layout included)
window.run = function (op, arg, bytes) {
  const t0 = now(); let r;
  const o = enc.encode(op + '\0' + (arg || '') + '\0');
  // op and arg travel in the same buffer in front of the bytes in this bench
  const p = X.buffer(o.length); new Uint8Array(X.memory.buffer, p, o.length).set(o); const s = X.strings(p, op.length + 1); if (!bytes) X.buffer(0);
  if (bytes) { const q = X.buffer(bytes.length); new Uint8Array(X.memory.buffer, q, bytes.length).set(bytes); }
  const t1 = now(), a = X.call(), t2 = now();
  r = JSON.parse(dec.decode(new Uint8Array(X.memory.buffer, a, X.length()))); const t3 = now();
  const root = document.getElementById('app'); if (r !== null && typeof r === 'object') patch(root.firstChild, r); const t4 = now(); document.body.offsetHeight; const t5 = now();
  return { op, lean: t2 - t1, answer: X.length(), parse: t3 - t2, dom: t4 - t3, layout: t5 - t4, total: t5 - t0, r: typeof r === 'string' ? r : undefined, mem: mem() / 1048576 };
};
window.part = p => raw(el(p));
(async () => {
  T.script = now(); const code = await raw(document.getElementById('viewer')); T.unpacked = now();
  X = (await WebAssembly.instantiate(code, {})).instance.exports; T.compiled = now();
  X._initialize(); if (X.start()) throw 1; T.started = now(); T.mem0 = mem();
  const root = document.getElementById('app'); root.textContent = ''; root.appendChild(document.createTextNode(''));
  const c = await part('projects/flowtract/catalog.json'); T.part = now(); T.cat = run('catalog', '', c); T.view = run('vcat'); T.ready = now();
  window.ready = 1;
})().catch(e => { window.failed = String(e && e.stack || e); });

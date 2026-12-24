/* Records what the shell of the catalog page tells the module and what the module answers, while the page is operated
 * (scripts/check_viewer_module.py puts this script before the shell of a copy of the page; it is no part of the product).
 * For every event it makes, it finds the way to the element by itself and compares it with what the shell sent; after
 * every operation it takes the page as the browser holds it, so that it can be compared with the page the same Lean
 * definitions make in native code. ONLY: the projects to visit; STEPS: operations in each. */
(function () {
  'use strict';
  var LOG = [], res = { log: LOG, seen: { wired: 0, inert: 0 }, kinds: {}, mismatches: [] }, dec = new TextDecoder(), enc = new TextEncoder(), hostile = 0;
  var table = new Int32Array(256); for (var i = 0; i < 256; i++) { var c = i; for (var k = 0; k < 8; k++) c = c & 1 ? c >>> 1 ^ 0xEDB88320 : c >>> 1; table[i] = c; }
  function crc(b) { var c = -1; for (var i = 0; i < b.length; i++) c = table[(c ^ b[i]) & 255] ^ c >>> 8; return (c ^ -1) >>> 0; }

  /* The module as the shell gets it, with every message and answer noted. */
  var real = WebAssembly.instantiate.bind(WebAssembly);
  WebAssembly.instantiate = async function (b, imports) {
    var got = await real(b, imports), x = got.instance.exports, at = 0, n = 0, own = Object.assign({}, x);
    if (WebAssembly.Module.imports(got.module).length) res.mismatches.push('the module imports something');
    own.buffer = function (which, len) { var p = x.buffer(which, len); if (which === 0) { at = p; n = len; } return p; };
    own.step = function () {
      var m = dec.decode(new Uint8Array(x.memory.buffer, at, n)), out = x.step(), a = new Uint8Array(x.memory.buffer, out, x.length());
      LOG.push({ m: m, a: [a.length, crc(a)] }); return out;
    };
    return { module: got.module, instance: { exports: own } };
  };

  function $$(s, r) { return Array.prototype.slice.call((r || document).querySelectorAll(s)); }
  function wait(ms) { return new Promise(function (r) { setTimeout(r, ms); }); }
  function miss(what) { if (res.mismatches.length < 40) res.mismatches.push(what); }
  function root() { return document.getElementById('app'); }
  var SHORT = { '\n': '\\n', '\r': '\\r', '\t': '\\t' }; // as Adapter.Json.quoteChar writes them
  function quote(s) { return '"' + s.replace(/["\\\u0000-\u001f]/g, function (c) { return c === '"' || c === '\\' ? '\\' + c : SHORT[c] || '\\u' + c.charCodeAt(0).toString(16).padStart(4, '0'); }) + '"'; }
  /* The page as the browser holds it, written as `canon` of formal/ViewerMain.lean writes it. */
  function canon(n) {
    if (n.nodeType === 3) return quote(n.data);
    if (n.nodeType === 8) return '0';
    var as = Array.from(n.attributes).map(function (a) { return [a.name, a.value]; }).sort(function (a, b) { return a[0] < b[0] ? -1 : 1; });
    return '["' + (n.namespaceURI === 'http:' + '//www.w3.org/1998/Math/MathML' ? 'm:' : '') + n.localName + '",[' + as.map(function (a) { return quote(a[0]) + ',' + quote(a[1]); }).join(',')
      + '],[' + Array.from(n.childNodes).map(canon).join(',') + ']]';
  }
  /* The way to an element, not as the shell finds it: down from the application, by the child that contains it. */
  function way(e) {
    var p = [], n = root(); if (!n.contains(e)) return p;
    while (n !== e) { var i = 0, k = n.firstChild; while (!(k === e || k.contains(e))) { k = k.nextSibling; i++; } p.push(i); n = k; }
    return p;
  }
  function fire(e, ev, want) {
    var n = LOG.length, at = JSON.stringify(way(e)), kind = want.e; e.dispatchEvent(ev);
    var got = LOG.slice(n).map(function (x) { return JSON.parse(x.m); }).filter(function (m) { return m.e === kind; })[0];
    res.kinds[kind] = (res.kinds[kind] || 0) + 1; res.seen.wired++;
    if (!got) return miss('no message ' + kind + ' for an event on ' + e.localName + '.' + e.className);
    if ('at' in want || ['click', 'key', 'look', 'press', 'toggle'].indexOf(kind) >= 0) if (JSON.stringify(got.at) !== at) miss(kind + ' on ' + at + ' was sent as ' + JSON.stringify(got.at));
    Object.keys(want).forEach(function (k) { if (got[k] !== want[k]) miss(kind + ': ' + k + ' was sent as ' + got[k] + ' and is ' + want[k]); });
  }
  function shown(e) { return e.checkVisibility({ checkVisibilityCSS: true }) && e.getBoundingClientRect().width > 1; }
  /* What is in the page: no element that runs, loads or sends, no attribute that does, no address outside. */
  var ALLOWED = ['class', 'id', 'href', 'title', 'role', 'lang', 'type', 'tabindex', 'hidden', 'open', 'scope', 'rowspan', 'colspan'];
  function inert() {
    $$('*', root()).forEach(function (e) {
      res.seen.inert++;
      if (/^(script|style|iframe|frame|object|embed|img|image|svg|video|audio|source|link|form|input|textarea|select|meta|base|template|portal)$/.test(e.localName)) miss('an element ' + e.localName);
      Array.from(e.attributes).forEach(function (a) { if (ALLOWED.indexOf(a.name) < 0 && !/^(aria|data)-[a-z]+$/.test(a.name)) miss('an attribute ' + a.name);
        if (a.name === 'href' && a.value.slice(0, 2) !== '#/') miss('an address ' + a.value.slice(0, 80)); });
    });
    if (root().textContent.indexOf('<img src=x onerror=') >= 0) hostile++;
  }
  var pending = 0;
  async function settled() {
    // nothing is asked for that has not come: the messages rest for a moment
    for (var n = -1, i = 0; i < 200 && (n !== LOG.length || i < 3); i++) { n = LOG.length; await wait(12); }
    await wait(170);
  }
  function take(whole) { var last = LOG[LOG.length - 1]; if (!last) return; var b = enc.encode(canon(root())); last.d = [b.length, crc(b)]; if (whole) inert(); }
  var seed = 20261222; function dice(n) { seed = Math.imul(seed, 1103515245) + 12345 >>> 0; return (seed >>> 8) % n; }
  var KEYS = ['ArrowRight', 'ArrowLeft', 'ArrowDown', 'ArrowUp', 'Home', 'End', 'Enter', ' ', 'Escape', 'Tab', 'a'];
  async function operate() {
    var all = $$('button, summary, a[href], .sg, [data-p], [data-r], [data-c]', root()).filter(shown); if (!all.length) return;
    var e = all[dice(all.length)], what = dice(10);
    if (e.matches('a') && dice(3)) e = $$('summary, button', root()).filter(shown)[dice(3)] || e;
    if (what < 6) fire(e, new MouseEvent('click', { bubbles: true, cancelable: true }), { e: 'click' });
    else if (what === 6) { fire(e, new MouseEvent('mouseover', { bubbles: true }), { e: 'look' }); if (dice(2)) fire(e, new MouseEvent('mouseout', { bubbles: true }), { e: 'away' }); }
    else if (what === 9 && dice(2)) {
      var g = document.getElementById('grip'), x = Math.round(g.getBoundingClientRect().left), to = x + dice(200) - 100;
      fire(g, new PointerEvent('pointerdown', { bubbles: true, cancelable: true, clientX: x, buttons: 1 }), { e: 'press', x: x });
      fire(g, new PointerEvent('pointermove', { bubbles: true, clientX: to, buttons: 1 }), { e: 'move', x: to });
      fire(g, new PointerEvent('pointerup', { bubbles: true }), { e: 'release' });
    } else {
      var t = $$('[tabindex]', root()).filter(shown); t = dice(3) && t.length ? t[dice(t.length)] : e; t.focus({ preventScroll: true });
      var k = KEYS[dice(KEYS.length)], ctrl = !dice(8); fire(t, new KeyboardEvent('keydown', { key: k, bubbles: true, cancelable: true, ctrlKey: ctrl }), { e: 'key', key: k, plain: !ctrl });
    }
  }
  async function run() {
    // The clock of this browser is virtual: it runs ahead while the module is still compiled on another thread. Turns that
    // take no time on that clock let the real work go on; a page that is not drawn is a failure and is not operated.
    var turn = new MessageChannel(), next = null; turn.port1.onmessage = function () { next(); };
    for (var i = 0; i < 4000 && !$$('#main a').length; i++) { for (var j = 0; j < 2000; j++) await new Promise(function (r) { next = r; turn.port2.postMessage(0); }); await wait(25); }
    turn.port1.close();
    if (!$$('#main a').length) return miss('the first page was not drawn');
    await settled(); take(true);
    for (var id of ONLY) {
      location.hash = '#/p/' + id; await settled(); take(true);
      var back = 0;
      for (var s = 0; s < STEPS; s++) {
        if (s % 25 === 24) { // another page, so that every kind is seen
          var as = $$('#side a[href]').map(function (a) { return a.getAttribute('href'); }); if (as.length) location.hash = as[s % 50 === 49 ? dice(Math.min(as.length, 4)) : dice(as.length)];
        } else if (s % 40 === 39 && back < 5) { back++; history.back(); }
        else await operate();
        await settled(); take(s % 5 === 0);
      }
    }
    // the page shows the marks of the hostile text as text
    if (HOSTILE && !hostile) miss('the text with markup was not seen as text');
    if (window.HARM) miss('a text of the data was run');
  }
  document.addEventListener('DOMContentLoaded', function () {
    var out = document.createElement('pre'); out.id = 'replay'; out.textContent = 'running'; out.style.display = 'none'; document.body.appendChild(out);
    run().catch(function (e) { res.error = String(e && e.stack || e); }).then(function () { out.textContent = JSON.stringify(res); });
  });
})();

/* The shell of the catalog page. It starts the WebAssembly module made from the Lean definitions (formal/Flowtract/Viewer),
 * sends it every event with the way to its element, puts its answer into the page and carries out its commands. What is
 * shown, what can be chosen and what a choice does is decided there. One thing is decided here, because only the browser knows
 * the places of the elements: which one counts as the place being read when the page is laid out anew (line). Text of the data
 * enters the page as text nodes and attribute values only. */
(function () {
  'use strict';
  var MATH = 'http://www.w3.org/1998/Math/MathML', enc = new TextEncoder(), dec = new TextDecoder();
  var root = document.getElementById('app'), parts = new Map(), X, held = null, pointer = null, timer = 0, busy = false, due = [], drawn = false;
  document.querySelectorAll('script[data-part]').forEach(function (e) { parts.set(e.getAttribute('data-part'), e); });

  /* ----- the parts of the page ----- */
  async function expand(e) {
    var b;
    if (Uint8Array.fromBase64) b = Uint8Array.fromBase64(e.textContent);
    else { var s = atob(e.textContent), n = s.length; b = new Uint8Array(n); for (var i = 0; i < n; i++) b[i] = s.charCodeAt(i); }
    return new Uint8Array(await new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
  }
  /* A part is a whole JSON text in UTF-8, or it is not read at all. */
  async function whole(e) { var b = await expand(e); JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(b)); return b; }
  function load(path) {
    whole(parts.get(path)).then(function (b) { send({ e: 'part', path: path }, b); }, function () { send({ e: 'fail', path: path }); });
  }

  /* ----- the page ----- */
  function make(n) {
    if (typeof n === 'string') return document.createTextNode(n);
    if (n === 0) return document.createComment('');
    var t = n[0], e = t.startsWith('m:') ? document.createElementNS(MATH, t.slice(2)) : document.createElement(t), a = n[1];
    for (var i = 0; i < a.length; i += 2) e.setAttribute(a[i], a[i + 1]);
    n[2].forEach(function (k) { e.appendChild(make(k)); });
    return e;
  }
  function patch(d, p) {
    if (p === null) return;
    if ('t' in p) { d.data = p.t; return; }
    if ('r' in p) { d.replaceWith(make(p.r)); return; }
    var i;
    if (p.a) {
      var names = new Set();
      for (i = 0; i < p.a.length; i += 2) { names.add(p.a[i]); if (d.getAttribute(p.a[i]) !== p.a[i + 1]) d.setAttribute(p.a[i], p.a[i + 1]); }
      Array.from(d.attributes).forEach(function (x) { if (!names.has(x.name)) d.removeAttribute(x.name); });
    }
    var at = [];
    for (i = 0; i < p.k.length; i += 2) at.push(d.childNodes[p.k[i]]);
    at.forEach(function (c, j) { patch(c, p.k[2 * j + 1]); });
    while (d.childNodes.length > p.n) d.lastChild.remove();
    if (p.m) p.m.forEach(function (n) { d.appendChild(make(n)); });
  }
  /* The way to an element, by the places of the children, and back. */
  function way(e) {
    var p = [];
    if (!root.contains(e)) return p;
    for (; e !== root; e = e.parentNode) p.push(Array.prototype.indexOf.call(e.parentNode.childNodes, e));
    return p.reverse();
  }
  function node(p) { return p.reduce(function (e, i) { return e && e.childNodes[i]; }, root); }
  function top(e) { return e && e.isConnected ? e.getBoundingClientRect().top : null; }
  /* The first block of the text that begins in sight, below the header and the table of contents; where none does, the
     innermost one that the upper edge of the reading area meets. */
  function line(e) {
    var y = Math.max.apply(null, Array.prototype.map.call(document.querySelectorAll('.top, nav.toc'), function (c) { return c.getBoundingClientRect().bottom; }));
    var k = e && Array.prototype.find.call(e.querySelectorAll('*'), function (c) { var b = c.getBoundingClientRect(); return b.height && b.top >= y && getComputedStyle(c).display !== 'inline'; });
    if (k && top(k) < window.innerHeight) return k;
    while (e && (k = Array.prototype.find.call(e.children, function (c) { return c.getBoundingClientRect().bottom > y; }))) e = k;
    return e;
  }

  /* ----- the commands ----- */
  function keep(tab, k, v) { try { (tab ? sessionStorage : localStorage).setItem(k, v); } catch (e) { /* the browser keeps nothing */ } }
  function kept() {
    var out = [];
    ['sessionStorage', 'localStorage'].forEach(function (s) {
      try { for (var i = 0; i < window[s].length; i++) { var k = window[s].key(i); if (k.startsWith('flowtract.')) out.push([k, window[s].getItem(k)]); } } catch (e) { /* nothing is kept */ }
    });
    return out;
  }
  function later() { if (!timer) timer = setTimeout(function () { timer = 0; send({ e: 'rest' }); }, 150); }
  var DO = {
    load: load,
    again: function () { setTimeout(function () { send({ e: 'again' }); }, 20); },
    later: later,
    scroll: function (y) { window.scrollTo(0, y); },
    shift: function (dy) { window.scrollBy(0, dy); },
    into: function (p, center) { var e = node(p); if (e) e.scrollIntoView({ block: center ? 'center' : 'start' }); },
    focus: function (p) { var e = node(p); if (e) e.focus({ preventScroll: true }); },
    refocus: function () { if (held && held.isConnected) held.focus({ preventScroll: true }); held = null; },
    top: function (p) { var e = node(p); if (e) e.scrollTop = 0; },
    remember: function (h, o) { try { history.replaceState({ h: h, y: Math.round(window.scrollY), o: o }, ''); } catch (e) { /* the browser refuses for a while */ } },
    store: keep,
    capture: function () { if (pointer) try { pointer.target.setPointerCapture(pointer.pointerId); } catch (e) { /* no such pointer any more */ } }
  };

  /* An error in the module, or while its answer is put into the page: what is on the screen may be wrong, and the state of the
   * module is lost. Nothing of the page stays, and the module is not used again. Loading the page again starts the same file
   * in the same browser: it can only help where the page had been shown. */
  function stop(e) {
    X = null; due = []; held = null; clearTimeout(timer);
    document.body.className = ''; document.title = 'Flowtract';
    var p = document.createElement('p');
    p.className = 'warn'; p.setAttribute('role', 'alert');
    p.textContent = 'エラーのため、このページの表示を終了した。' + (drawn ? 'ページを読み込み直すと、もう一度表示できることがある。' : 'このページは一度も表示できていない。ファイルが壊れているか、このブラウザでは動かせない可能性がある。') + '（' + String(e && e.message || e) + '）';
    root.replaceChildren(p);
  }
  /* One message to the module, and its answer. */
  function put(which, b) { var at = X.buffer(which, b.length); new Uint8Array(X.memory.buffer, at, b.length).set(b); }
  function turn(m, bytes, event) {
    put(0, enc.encode(JSON.stringify(m))); if (bytes) put(1, bytes);
    var at = X.step(), r = JSON.parse(dec.decode(new Uint8Array(X.memory.buffer, at, X.length()))), q = r.q, y = null, l = null, ly;
    if (q.d && event) event.preventDefault();
    if (q.h) held = node(q.h);
    if (q.m) y = top(held);
    if (q.r) { l = line(node(q.r)); ly = top(l); }
    patch(root, r.p);
    if (document.body.className !== q.b) document.body.className = q.b;
    document.documentElement.style.setProperty('--side', q.w + 'px');
    if (document.title !== q.t) document.title = q.t;
    if (y !== null && held.isConnected) {
      var b = held.getBoundingClientRect(), s = document.getElementById('panel');
      turn({ e: 'held', before: Math.round(y), top: Math.round(b.top), bottom: Math.round(b.bottom), sheet: getComputedStyle(s).position === 'fixed' ? Math.round(s.getBoundingClientRect().top) : null });
    }
    if (l && l.isConnected) turn({ e: 'moved', before: Math.round(ly), top: Math.round(top(l)) });
    q.c.forEach(function (c) { DO[c[0]].apply(null, c.slice(1)); });
  }
  /* An event during a turn (the browser reports the loss of the keyboard while an element is removed) waits for its end; the way
   * to its element is looked up when its turn comes. */
  function send(m, bytes, event) {
    if (!X) return;
    due.push([m, bytes, event]);
    if (busy) return;
    busy = true;
    try { while (due.length) { var n = due.shift(); if (n[0].on) { n[0].at = way(n[0].on); delete n[0].on; } turn(n[0], n[1], n[2]); drawn = true; } } catch (e) { stop(e); }
    busy = false;
  }

  /* ----- the events ----- */
  function listen() {
    function hear(what, name, f, where) { (where || document).addEventListener(name, f, { capture: true, passive: what === 'passive' }); }
    hear('', 'click', function (ev) { send({ e: 'click', on: ev.target }, null, ev); });
    hear('', 'toggle', function (ev) { send({ e: 'toggle', on: ev.target, open: ev.target.open }); });
    hear('', 'keydown', function (ev) { send({ e: 'key', on: ev.target, key: ev.key, plain: !ev.altKey && !ev.ctrlKey && !ev.metaKey }, null, ev); });
    hear('passive', 'mouseover', function (ev) { send({ e: 'look', on: ev.target }); });
    hear('passive', 'mouseout', function (ev) { if (!ev.relatedTarget) send({ e: 'away' }); });
    hear('passive', 'focusin', function (ev) { send({ e: 'look', on: ev.target }); });
    hear('passive', 'focusout', function (ev) { if (!ev.relatedTarget) send({ e: 'away' }); });
    hear('', 'pointerdown', function (ev) { pointer = ev; send({ e: 'press', on: ev.target, x: Math.round(ev.clientX) }, null, ev); });
    hear('passive', 'pointermove', function (ev) { if (ev.buttons) send({ e: 'move', x: Math.round(ev.clientX) }); });
    ['pointerup', 'pointercancel'].forEach(function (n) { hear('passive', n, function () { send({ e: 'release' }); }); });
    ['wheel', 'touchmove'].forEach(function (n) { hear('passive', n, function () { send({ e: 'hand' }); }, window); });
    hear('passive', 'scroll', later, window);
    hear('passive', 'resize', function () { send({ e: 'resize', window: window.innerWidth }); }, window);
    hear('passive', 'hashchange', function () { clearTimeout(timer); timer = 0; send({ e: 'address', hash: location.hash, state: history.state, y: Math.round(window.scrollY) }); }, window);
  }

  (async function () {
    history.scrollRestoration = 'manual';
    if (typeof DecompressionStream !== 'function') { root.textContent = 'このブラウザには、圧縮されたデータを展開する機能（DecompressionStream）がありません。新しい版のブラウザで開いてください。'; return; }
    X = (await WebAssembly.instantiate(await expand(document.getElementById('viewer')), {})).instance.exports;
    X._initialize();
    if (X.start()) throw new Error('the module does not start');
    root.textContent = '';
    send({ e: 'start', parts: Array.from(parts.keys()), hash: location.hash, state: history.state, window: window.innerWidth, kept: kept() });
    listen();
  })().catch(stop);
})();

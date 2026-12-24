/* The page when something goes wrong, and when it is loaded again (scripts/check_viewer.py puts this script into a copy of the
 * page, before the page's own script; it is no part of the product). MODE says what is made to fail; P is one project of
 * WANT, the list check_viewer.py computes from the catalog data. No proof reaches what happens here: the definitions say
 * what the page is when they are run to their end. */
(function () {
  'use strict';
  var out = document.createElement('pre'), res = { seen: 0, mismatches: [] }, NAME = '読み込み中';
  out.id = 'broken'; out.textContent = 'running'; out.style.display = 'none';
  function $(s) { return document.querySelector(s); }
  function $$(s) { return Array.prototype.slice.call(document.querySelectorAll(s)); }
  function ok(c, what) { res.seen++; if (!c) res.mismatches.push(MODE + ': ' + what); return c; }
  function wait(ms) { return new Promise(function (r) { setTimeout(r, ms); }); }
  // the browser's clock is a virtual one that runs ahead of its own threads (expanding the data, compiling the module): many short waits
  async function until(f, what) { for (var i = 0; i < 12000; i++) { var v = f(); if (v) return v; await wait(25); } throw new Error('waited in vain for ' + what); }
  async function go(hash) { location.hash = hash; await wait(300); }
  function home() { return '#/p/' + P.id; }
  function page(i) { return home() + '/r/' + P.reqs[i].n; }
  function title(i) { return function () { return $('#main h1') && $('#main h1').textContent.indexOf(P.reqs[i].title.replace(/`/g, '')) >= 0; }; }
  // the module between this script and the page's own: `step` can be made to fail, and every call from inside a patch is counted
  var fail = false, nested = 0, steps = 0, inside = 0;
  if (MODE !== 'bare') {
    var made = WebAssembly.instantiate;
    WebAssembly.instantiate = async function (b, i) {
      var r = await made.call(WebAssembly, b, i), e = r.instance.exports, x = Object.assign({}, e);
      x.step = function () {
        steps++; if (inside) nested++;
        if (fail || MODE === 'start') throw new WebAssembly.RuntimeError('unreachable');
        inside++; try { return e.step(); } finally { inside--; }
      };
      return { instance: { exports: x } };
    };
  }
  /* Whatever changes the page belongs to a turn: an event of the page that comes in the middle of it must wait. */
  ['replaceWith', 'remove'].forEach(function (n) {
    [Element.prototype, CharacterData.prototype].forEach(function (o) {
      var f = o[n]; o[n] = function () { inside++; try { return f.apply(this, arguments); } finally { inside--; } };
    });
  });
  function gone(what) {
    var root = $('#app'), t = root.textContent;
    ok(/^エラーのため、このページの表示を終了した。/.test(t) && root.children.length === 1 && root.firstChild.getAttribute('role') === 'alert', what + ': the page says ' + t.slice(0, 80));
    ok(root.checkVisibility() && root.getBoundingClientRect().height > 8, what + ': the message is not in sight');
    ok(!$$('[data-st], [data-fact], .st, .ic, summary, button, a').length, what + ': something of the former page is left');
  }
  var DOES = {
    /* An error in the module, at a change of the address. */
    step: async function () {
      await go(page(0)); await until(title(0), 'the first requirement'); ok($$('#main .cond').length > 0, 'no condition is drawn');
      fail = true; await go(page(1)); gone('an error in a step'); ok($('#app').textContent.indexOf('読み込み直す') >= 0, 'the way to show the page again is not said'); fail = false; var n = steps;
      await go(page(2)); gone('another address after the error'); document.body.click(); await wait(200); gone('a click after the error');
      ok(steps === n, 'the module is used again after an error');
    },
    /* An error while the answer is put into the page: a part of it is already changed. */
    patch: async function () {
      await go(page(0)); await until(title(0), 'the first requirement');
      // refused is the second change to what is in the page, of whatever kind it is: this depends on no size of a change
      var refused = 0, changes = 0, undo = [];
      function second(node) { if (!refused && $('#app').contains(node) && changes++ === 1) { refused = 1; throw new Error('refused'); } }
      function refuse(o, n) { var f = o[n]; o[n] = function () { second(this); return f.apply(this, arguments); }; undo.push(function () { o[n] = f; }); }
      [[Node, 'appendChild'], [Element, 'replaceWith'], [Element, 'remove'], [Element, 'setAttribute'], [Element, 'removeAttribute'], [CharacterData, 'replaceWith'], [CharacterData, 'remove']].forEach(function (x) { refuse(x[0].prototype, x[1]); });
      var data = Object.getOwnPropertyDescriptor(CharacterData.prototype, 'data');
      Object.defineProperty(CharacterData.prototype, 'data', { configurable: true, enumerable: data.enumerable, get: data.get, set: function (v) { second(this); data.set.call(this, v); } });
      undo.push(function () { Object.defineProperty(CharacterData.prototype, 'data', data); });
      await go(page(1)); undo.forEach(function (f) { f(); }); ok(refused, 'nothing was made to fail'); gone('an error in the middle of a change');
      await go(page(2)); gone('another address after it');
    },
    start: async function () { await until(function () { return $('#app [role=alert]'); }, 'a message'); gone('an error at the start'); ok($('#app').textContent.indexOf('読み込み直す') < 0, 'loading again is promised where nothing was ever shown'); },
    /* A part of the data that cannot be read: its place says so, and does not wait for ever. */
    part: async function () {
      await go(home() + '/d/' + encodeURIComponent(P.formal[0]));
      await until(function () { return $('#main') && $('#main').textContent.indexOf('データの部品を展開できません') >= 0; }, 'a reason');
      ok($('#main').textContent.indexOf(NAME) < 0 && !$$('#main .wait, #main .loading').length, 'the page goes on to say that it is loading');
    },
    /* A browser without the function that expands the data. */
    bare: async function () { await wait(800); ok(/DecompressionStream/.test($('#app').textContent) && /新しい版のブラウザ/.test($('#app').textContent), 'the page says ' + $('#app').textContent.slice(0, 80)); },
    /* An element that has the keyboard is taken away by its own operation: the browser reports the loss in the middle of the change. */
    nested: async function () {
      var name = P.anyReading[0]; if (!name) return ok(false, 'no reading to look at');
      await go(home() + '/d/' + encodeURIComponent(name)); await until(function () { return $('#main .rd .t'); }, 'a reading');
      for (var i = 0; i < 12; i++) {
        var t = $$('#main .rd .t').filter(function (e) { return e.checkVisibility(); }); t[i % t.length].click(); await wait(120);
        var b = $$('#panel button, #panel .t').filter(function (e) { return e.checkVisibility(); }); if (!b.length) continue;
        var e = b[i % b.length]; e.focus(); e.click(); await wait(120); if (document.activeElement && document.activeElement !== document.body) document.activeElement.blur();
      }
      ok(!nested, nested + ' calls into the module from inside a turn'); ok($('#main') && $('#side') && $('#panel') && !$('#app > p.warn'), 'the page is gone');
    },
    /* The page loaded again in the same tab: the purpose tree stands as it was. */
    reload: async function () {
      function open() { return $$('#main .tn[open], #main details.tn').filter(function (e) { return e.open; }).map(function (e) { return e.querySelector('summary').textContent; }).join('\n'); }
      var had = sessionStorage.getItem('check.open');
      if (had === null) {
        await go(home()); await until(function () { return $('#main details.tn'); }, 'the tree');
        $$('#main button').filter(function (b) { return b.textContent === '手段まで'; })[0].click(); await wait(200);
        var one = $$('#main details.tn').filter(function (e) { return e.open; }).pop(); one.querySelector('summary').click(); await wait(300);
        sessionStorage.setItem('check.open', open()); location.reload(); await new Promise(function () { /* the next page goes on */ });
      }
      await until(function () { return $('#main details.tn'); }, 'the tree after the page is loaded again'); await wait(200);
      ok(had.split('\n').length > 1, 'too little was open to tell'); ok(open() === had, 'the tree is not as it was: ' + open().split('\n').length + ' rows open, before ' + had.split('\n').length);
    }
  };
  if (MODE === 'bare') delete window.DecompressionStream;
  if (MODE === 'part') {
    var parse = JSON.parse; JSON.parse = function (t) { if (typeof t === 'string' && t.length > 2 && t.indexOf('"' + P.formal[0] + '"') >= 0 && t[0] === '[') throw new SyntaxError('damaged'); return parse.apply(this, arguments); };
  }
  document.addEventListener('DOMContentLoaded', function () {
    document.body.appendChild(out);
    (async function () { if (['bare', 'start'].indexOf(MODE) < 0) await until(function () { return $('#main') && $('#main').children.length; }, 'the first page'); await DOES[MODE](); })()
      .catch(function (e) { res.error = String(e && e.stack || e); }).then(function () { out.textContent = JSON.stringify(res); });
  });
})();

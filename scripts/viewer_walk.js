/* Walks the assembled catalog page as a reader does (scripts/check_viewer.py puts this script into a copy of the page; it
 * is no part of the product). It knows the page only from outside: what is drawn, and links, buttons and keys. What must
 * be found comes from WANT, which check_viewer.py computes from the catalog data without the page. Each check says how
 * many things it looked at, so that one that found nothing to look at is not taken for one that passed. */
(function () {
  'use strict';
  var out = document.createElement('pre'), res = { width: 0, seen: {}, mismatches: [] }, at = '';
  out.id = 'walk'; out.textContent = 'running'; out.style.display = 'none';
  function $(s, r) { return (r || document).querySelector(s); }
  function $$(s, r) { return Array.prototype.slice.call((r || document).querySelectorAll(s)); }
  function norm(t) { return String(t).replace(/[\s`\u3000]+/g, ''); }
  function has(e, t) { return !!e && norm(e.textContent).indexOf(norm(t)) >= 0; }
  function shown(e) {
    if (!e || !e.checkVisibility({ checkOpacity: true, checkVisibilityCSS: true })) return false;
    var b = e.getBoundingClientRect(); return b.width > 1 && b.height > 1;
  }
  function rgb(c) { var m = (c.match(/[\d.]+/g) || []).map(Number); return m.length < 4 ? m.concat(1) : m; }
  function light(c) { var v = c.slice(0, 3).map(function (x) { x /= 255; return x <= 0.03928 ? x / 12.92 : Math.pow((x + 0.055) / 1.055, 2.4); }); return 0.2126 * v[0] + 0.7152 * v[1] + 0.0722 * v[2]; }
  /* Why the text of an element cannot be read where it stands, or null: not drawn, tiny, transparent, moved or cut away,
   * hardly different from its background, or covered. Every piece of its text is looked at, at one point. */
  /* `part`: what the page itself has folded away (a hidden row, a closed block) is left out, as `said` leaves it out. */
  function folded1(p) { var d = p.closest('details:not([open])'); return !!p.closest('[hidden]') || !!d && !(p.closest('summary') && p.closest('summary').parentNode === d && !d.parentNode.closest('details:not([open])')); }
  function unread(e, part) {
    if (!shown(e)) return 'not drawn';
    var tw = document.createTreeWalker(e, NodeFilter.SHOW_TEXT), n, any = false;
    while ((n = tw.nextNode())) {
      if (!n.data.trim()) continue; any = true;
      if (part && folded1(n.parentElement)) continue;
      var p = n.parentElement, cs = getComputedStyle(p), g = document.createRange(), o = 1, back = null, q;
      if (!shown(p)) return 'a part is not drawn';
      if (parseFloat(cs.fontSize) < 8) return 'the letters are tiny';
      for (q = p; q; q = q.parentElement) { var s = getComputedStyle(q); if (s.filter !== 'none') return 'a filter lies on it'; o *= Number(s.opacity); if (!back && rgb(s.backgroundColor)[3] > 0.5) back = rgb(s.backgroundColor); }
      var ink = rgb(cs.color), a = light(ink), b = light(back || [255, 255, 255]);
      if (o * ink[3] < 0.5) return 'it is transparent';
      if ((Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05) < 2) return 'it has the colour of its background';
      g.selectNodeContents(n); var box = g.getClientRects()[0]; if (!box || box.width < 1 || box.height < 4) return 'it has no size';
      if (box.top < 90 || box.bottom > window.innerHeight - 40) { p.scrollIntoView({ block: 'center' }); box = g.getClientRects()[0];
        /* the first line of a paragraph taller than the window is outside when its middle is centred */
        if (box.top < 0 || box.bottom > window.innerHeight) { window.scrollBy(0, box.top - window.innerHeight / 2); box = g.getClientRects()[0]; } }
      // a wide table stands in a box of its own that a person can scroll sideways
      for (q = p; q && q !== document.body; q = q.parentElement) {
        var side = q.getBoundingClientRect(), mid = box.left + Math.min(box.width / 2, 40);
        if ((mid < side.left || mid > side.right) && /auto|scroll/.test(getComputedStyle(q).overflowX) && q.scrollWidth > q.clientWidth) { q.scrollLeft += box.left - side.left - 20; box = g.getClientRects()[0]; }
      }
      var x = box.left + Math.min(box.width / 2, 40), y = box.top + box.height / 2, top = document.elementFromPoint(x, y);
      if (!top) return 'it is outside the window';
      if (!(top === p || p.contains(top) || top.contains(p))) return 'it is covered';
      // what an ancestor paints over its own content (::before, ::after) is hit as the ancestor
      for (q = p; q && q !== document.body; q = q.parentElement) if (['::before', '::after'].some(function (w) {
        var f = getComputedStyle(q, w); return f.content !== 'none' && /absolute|fixed/.test(f.position) && rgb(f.backgroundColor)[3] > 0.5 && parseFloat(f.width) > box.width / 2 && parseFloat(f.height) > box.height / 2;
      })) return 'it is covered by a decoration';
      for (q = p; q && q !== document.body; q = q.parentElement) {
        var v = getComputedStyle(q), r = q.getBoundingClientRect();
        if ((v.overflow !== 'visible' || v.clipPath !== 'none') && v.display !== 'inline' && (x < r.left || x > r.right || y < r.top || y > r.bottom)) return 'it is cut away';
      }
    }
    return any ? null : 'there is no text';
  }
  function readable(name, e, what, part) { var w = e ? unread(e, part) : 'not there'; return ok(name, !w, what + ' cannot be read: ' + w); }
  function ok(name, c, what) { res.seen[name] = (res.seen[name] || 0) + 1; if (!c) res.mismatches.push(name + ': ' + at + what); return c; }
  function wait(ms) { return new Promise(function (r) { setTimeout(r, ms); }); }
  // The first page comes when the module is compiled, on other threads and in real time; the time of a page under test is
  // virtual and does not wait for them. So every step does some work of its own; the error says what the page showed.
  async function firstPage(f) {
    for (var i = 0; i < 1500; i++) { var v = f(); if (v) return v; for (var k = 0, x = i; k < 5e6; k++) x = (x * 31 + k) | 0; window.spent = x; await wait(10); }
    throw new Error('waited in vain for the first page; it shows: ' + (($('#app') || document.body).textContent || '').trim().slice(0, 200));
  }
  async function until(f, what) { for (var i = 0; i < 400; i++) { var v = f(); if (v) return v; await wait(25); } throw new Error(at + 'waited in vain for ' + what); }
  function settled() { return $('#main') && $('#main').children.length && !$('#main .wait') && !$('#main .loading') && !$$('#main .pt').some(function (e) { return e.textContent === '…'; }); }
  async function go(hash) {
    if (location.hash !== hash) location.hash = hash; await wait(30); await until(settled, 'the page ' + hash); await wait(60);
    var P = WANT.filter(function (P) { return hash === home(P) || hash.indexOf(home(P) + '/') === 0; })[0], t = document.title;
    ok('title', P ? t.indexOf(P.title) === 0 && /Flowtract/.test(t) : /Flowtract/.test(t), 'the title of the window at ' + hash + ' is ' + t);
  }
  function button(text, r) { return $$('button', r).filter(function (b) { return norm(b.textContent) === norm(text) && shown(b); })[0]; }
  function link(href, r) { return $$('a', r).filter(function (a) { return a.getAttribute('href') === href && shown(a); })[0]; }
  function home(P) { return '#/p/' + P.id; }
  function page(P, r) { return home(P) + '/r/' + r.n; }
  var signs = {};
  /* The sign of every state, here and not from the page: a sign that is wrong everywhere would agree with itself. */
  var SIGN = { '証明済み': '✓', '未証明': '？', '反例あり': '✗', '未形式化': '−', '形式化済み': '●', '証明済み・未形式化あり': '✓−',
    '証明済み（外部契約が前提）': '✓＊', '証明済み（外部契約が前提）・未形式化あり': '✓＊−' };
  /* The sign of a state and its word: written beside it, said by the sign, or given by the legend of the same page. */
  function sign(e) {
    var w = e && (e.matches('.stv') ? e : $('.stv', e)), m = w && /^\s*(\S+)\s+(\S.*?)\s*$/.exec(w.textContent); if (m) return { word: m[2], sign: m[1] };
    var i = e && (e.matches('.ic') ? e : $('.ic', e)); if (!i) return null;
    var s = i.textContent.trim(), l = $$('.legend > span').filter(function (x) { return $('.ic', x) && $('.ic', x).textContent.trim() === s && shown(x); })[0];
    return { word: i.getAttribute('aria-label') || i.title || (l ? l.textContent.replace(s, '').trim() : 'without a word'), sign: s };
  }
  function state(name, e, want, what) {
    var s = sign(e);
    if (!ok(name, s && shown(e), what + ': no state is seen')) return;
    readable('seen', e, 'the state of ' + what);
    ok(name, s.word === want, what + ': the state is ' + s.word + ', the data gives ' + want);
    note(s, what);
  }
  function note(s, what) { var w = s.word.replace('保存時の記録: ', ''); ok('signs', s.sign && SIGN[w] === s.sign, what + ': the sign ' + s.sign + ' stands for ' + w); signs[w] = s.sign; }
  function tally(words) { var m = {}; words.forEach(function (w) { m[w] = (m[w] || 0) + 1; }); return m; }
  function counted(name, e, words, what) {
    var m = tally(words), c = $('.cnts', e), n = Object.keys(m).length;
    if (!n) return ok(name, !c, what + ': a count without conditions');
    if (!ok(name, c && shown(c), what + ': no count is seen')) return;
    var parts = $$('.cnt', c).map(function (x) { var s = sign(x); note(s, what); return s.word + ' ' + x.textContent.replace(s.sign, '').trim(); }).sort().join(', ');
    var want = Object.keys(m).map(function (w) { return w + ' ' + m[w]; }).sort().join(', ');
    ok(name, parts === want, what + ': counts ' + parts + ', the conditions below are ' + want);
  }

  /* ----- what the data says has to be there, with its place (scripts/viewer_facts.py) ----- */
  /* The text of an element as it is read: a sign by its label where it has one, else left out with the other signs. */
  function said(e) {
    var t = '';
    (function walk(n) {
      if (n.nodeType === 3) { t += n.data; return; }
      if (n.nodeType !== 1) return;
      if (n.matches('[role="img"][aria-label]')) { t += n.getAttribute('aria-label'); return; }
      if (n.matches('[hidden], .fd')) return;
      if (n.matches('details:not([open])')) { var s = $('summary', n); if (s) walk(s); return; }
      n.childNodes.forEach(walk);
    })(e);
    return bare(t);
  }
  function bare(t) { return norm(t).replace(/✓＊|[✓✗？−●⚠]/g, ''); }
  function number(t) { var n = 7; t = norm(t); for (var i = 0; i < t.length; i++) n = (Math.imul(n, 31) + t.charCodeAt(i)) >>> 0; return n; }
  var HEAD = 'h1, h2, h3, h4, h5, summary, dt';
  /* What stands below a heading: up to the next heading of its rank, the block a summary opens, the entries of a term. */
  function below(scope, step) {
    if (step[0] === '@') {
      var m = /^@(.*)\|(\d+)$/.exec(step), all = []; scope.forEach(function (e) { if (e.matches(m[1])) all.push(e); all = all.concat($$(m[1], e)); });
      return all[m[2]] ? [all[m[2]]] : null;
    }
    var want = bare(step), hs = []; scope.forEach(function (e) { if (e.matches(HEAD)) hs.push(e); hs = hs.concat($$(HEAD, e)); });
    var h = hs.filter(function (x) { return shown(x) && said(x).indexOf(want) === 0; })[0]; if (!h) return null;
    if (h.tagName === 'SUMMARY') { if (!h.parentNode.open) h.click(); return Array.prototype.slice.call(h.parentNode.children, 1); }
    var out = [], e = h.nextElementSibling;
    for (; e; e = e.nextElementSibling) { if (h.tagName === 'DT' ? e.tagName === 'DT' : /^H\d$/.test(e.tagName) && e.tagName <= h.tagName) break; out.push(e); }
    return out;
  }
  function follows(text, row) { var i = 0; return row.every(function (w) { var k = text.indexOf(bare(w), i); i = k + bare(w).length; return k >= 0; }); }
  async function facts(name, list, where) {
    for (var f of list) {
      var scope = [$('#main')], lost = null;
      for (var step of f.at) { var n = below(scope, step); if (!n) { lost = step; break; } var blocks = n.some(function (e) { return e.tagName === 'DETAILS'; }); scope = n; if (blocks || step[0] !== '@') await wait(5); }
      var w = where + ' › ' + f.at.join(' › ');
      if (f.none) { ok(name, lost != null || !scope.some(shown), w + ' is there, the data gives nothing for it'); continue; }
      if (!ok(name, lost == null, w + ': there is no ' + lost)) continue;
      var es = []; scope.forEach(function (e) { if (e.matches(f.of)) es.push(e); es = es.concat($$(f.of, e)); });
      es = es.filter(shown); var outer = es.filter(function (e) { return !es.some(function (x) { return x !== e && x.contains(e); }); });
      if (f.count) ok(name, outer.length === f.rows.length, w + ': ' + outer.length + ' entries, the data has ' + f.rows.length);
      var left = (f.count ? outer : es).map(function (e) { return { e: e, t: said(e) }; });
      f.rows.forEach(function (row, n) {
        var fit = left.filter(function (x) { return f.eq ? x.t === bare(row.join('')) : follows(x.t, row); }).sort(function (a, b) { return a.t.length - b.t.length; })[0];
        if (!ok(name, fit, w + ': not said: ' + row.join(' … ').slice(0, 160))) return;
        if (f.signs && f.signs[n]) { var ic = $('.ic', fit.e); ok('signs', ic && shown(ic) && ic.textContent.trim() === f.signs[n], w + ': ' + row.join(' ').slice(0, 60) + ': the sign is ' + (ic && ic.textContent) + ', not ' + f.signs[n]); }
        left.splice(left.indexOf(fit), 1); readable('seen', fit.e, w + ': ' + row.join(' ').slice(0, 60), true);
      });
    }
  }
  function openAll(root) { $$('details', root).filter(function (d) { return !d.open && !d.closest('.gt') && shown($('summary', d)); }).forEach(function (d) { $('summary', d).click(); }); }
  async function screens(P) {
    for (var s of P.screens) {
      await go(home(P) + s[0]); if (!s[0] || s[0] === '/diff') for (var i = 0; i < 3; i++) { openAll($('#main')); await wait(40); }
      if (/diff$/.test(s[0])) { openAll($('#main')); await until(settled, 'the difference'); await wait(80); }
      await wait(60); await facts('facts', s[1], s[0] || 'the overview');
    }
    P.sideMarks.forEach(function (m) { var a = link(page(P, P.reqs[m[0]]), $('#side')), e = a && $('.dm', a.closest('li')); if (window.innerWidth > 860) ok('marks', e && shown(e) && e.title === m[1], P.reqs[m[0]].id + ' has another mark in the list beside the page than ' + m[1]); });
  }
  /* The sentence that says that a source text may be another one than the compiled one, or that there is none: on the page of a declaration. */
  async function sources(P) {
    for (var x of P.sources) {
      await go(home(P) + '/d/' + encodeURIComponent(x[0])); openAll($('#main')); await wait(60); beside(x[1], $('#main'), x[0]);
    }
  }
  function beside(want, root, what) {
    var e = $$('.warn', root).filter(function (e) { return want && has(e, want) && shown(e); })[0];
    if (want) { if (ok('sources', e, what + ': not said beside the source: ' + want)) readable('seen', e, 'the warning beside the source of ' + what); }
    else ok('sources', !$$('.warn', root).some(function (e) { return /原文/.test(e.textContent) && shown(e); }), what + ': a warning about the source the data does not give');
  }

  async function tree(P) {
    if (!P.goals.length) return;
    await go(home(P));
    var gt = $('.gt'), levels = [['目標まで', '.lv-goal', '.lv-means,.lv-req'], ['手段まで', '.lv-means', '.lv-req'], ['要件まで', '.lv-req', '.lv-cond'], ['条件まで', '.lv-cond', '.tprops'], ['形式命題まで', '.tprops li', null]];
    if (!ok('tree', gt && shown(gt), 'no purpose tree')) return;
    function some(sel) { return $$(sel, gt).some(shown); }
    for (var i = 0; i < levels.length; i++) {
      var L = levels[i], b = button(L[0]);
      if (!ok('levels', b, 'no button ' + L[0])) continue;
      b.click(); await wait(80);
      var exists = i === 0 ? P.goals.some(function (g) { return g.kind === 'goal'; }) : i === 1 ? P.goals.some(function (g) { return g.kind === 'means'; }) : i === 4 ? P.anyFormal : true;
      ok('levels', !exists || some(L[1]), L[0] + ' shows no such row');
      ok('levels', !L[2] || !exists || i < 2 && P.flat || !some(L[2]), L[0] + ' shows rows below that level');
    }
    var all = button('すべて閉じる'); if (ok('levels', all, 'no button to close all')) { all.click(); await wait(50); ok('levels', !some('.lv-goal,.lv-means,.lv-req,.lv-cond'), 'closing all leaves rows open'); }
    // every row is opened by its own summary, not by the buttons
    for (var n = 0; n < 12; n++) { var shut = $$('details', gt).filter(function (d) { return !d.open && shown($('summary', d)); }); if (!shut.length) break; shut.forEach(function (d) { $('summary', d).click(); }); await wait(60); }
    await until(settled, 'the titles of the tree');
    var below = {};
    function node(id) { return $$('details', gt).filter(function (d) { return d.getAttribute('data-k') === 'g:' + id; })[0]; }
    P.goals.forEach(function (g) {
      var d = node(g.id); if (!ok('tree', d && shown(d) && has($('summary', d), g.title), 'the row of ' + g.id + ' is missing')) return;
      ok('tree', !g.parent || node(g.parent) && node(g.parent).contains(d), g.id + ' does not stand below ' + g.parent);
      var rows = $$(':scope > .lv-req', d);
      ok('tree', rows.length === g.reqs.length, g.id + ': ' + rows.length + ' requirements, the data has ' + g.reqs.length);
      g.reqs.forEach(function (k, j) {
        var r = P.reqs[k], e = rows[j], w = g.id + ' › ' + r.id;
        if (!ok('tree', e && shown(e) && has($('summary', e), r.id + r.title) && link(page(P, r), $('summary', e)), w + ': the requirement is missing')) return;
        var cs = $$(':scope > .lv-cond', e);
        ok('tree', cs.length === r.conds.length, w + ': ' + cs.length + ' conditions, the data has ' + r.conds.length);
        var words = r.conds.map(function (c, i) {
          var row = cs[i], head = row && ($('summary', row) || row), x = w + ' condition ' + (i + 1);
          if (!ok('tree', row && shown(head) && has(head, c.title), x + ' is missing: ' + c.title)) return null;
          readable('seen', head, 'the row of ' + x);
          state('tree', $('.ic', head), c.mark, x);
          var ps = $$('.tprops > li', row).filter(shown); if (c.formal) ok('tree', ps.length === c.formal, x + ': not every proposition is listed');
          ps.forEach(function (li, j) { if (c.props) state('states', $('.ic', li), c.props[j], x + ' proposition ' + (j + 1)); else ok('states', !sign(li), x + ': a state of a proposition is drawn that the data does not give'); });
          var s = sign(head); return s && s.word;
        }).filter(Boolean);
        counted('tree', $('summary', e), words, w);
        for (var up = g; up; up = P.goals.filter(function (q) { return q.id === up.parent; })[0]) { below[up.id] = below[up.id] || {}; below[up.id][k] = words; }
      });
    });
    P.goals.forEach(function (g) { var d = node(g.id), m = below[g.id] || {}; if (d) counted('tree', $('summary', d), [].concat.apply([], Object.keys(m).map(function (k) { return m[k]; })), 'the count of ' + g.id); });
    // one branch, closed and opened; the way to a requirement and back
    var br = $$('.lv-req', gt).filter(function (e) { return e.matches('details'); })[0], kid = br && $('.lv-cond', br);
    if (br) {
      $('summary', br).click(); await wait(50); ok('branch', !shown(kid), 'a closed branch still shows its conditions');
      var open = function () { return $$('.gt details').filter(function (d) { return d.open && shown(d); }).map(function (d) { return d.getAttribute('data-k'); }).join(); };
      var a = $$('.lv-req summary a', gt).filter(shown).pop(); a.scrollIntoView({ block: 'center' }); await wait(300);
      var was = open(), y = window.scrollY, h = location.hash; a.click(); await wait(40); await until(function () { return location.hash !== h && settled(); }, 'the requirement'); await wait(250);
      history.back(); await until(function () { return location.hash === h && $('.gt') && settled(); }, 'the way back to the tree'); await wait(250);
      ok('branch', open() === was, 'the open branches are not those from before: ' + was.split(',').filter(function (k) { return open().split(',').indexOf(k) < 0; }).slice(0, 4) + ' | ' + open().split(',').filter(function (k) { return was.split(',').indexOf(k) < 0; }).slice(0, 4)); ok('branch', Math.abs(window.scrollY - y) <= 2, 'back in the tree at ' + window.scrollY + ', it was ' + y);
    }
  }

  async function lists(P) {
    await go(home(P) + '/reqs');
    P.reqs.forEach(function (r) {
      var row = $$('#main table.reqs tr').filter(function (t) { return link(page(P, r), t); })[0], w = 'the list, ' + r.id;
      if (!ok('list', row && has(row, r.title), w + ' is missing')) return;
      counted('list', row, r.conds.map(function (c) { return c.mark; }), w);
    });
    P.reqs.forEach(function (r) {
      var a = link(page(P, r), $('#side')), li = a && a.closest('li'); if (!ok('states', li, 'no row beside the page for ' + r.id)) return;
      if (r.state) state('states', $('.ic', li), r.state, 'the side list, ' + r.id);
      else ok('states', !$('.ic', li) && (!r.old || $('.stale', li) && $('.stale', li).getAttribute('aria-label') === r.old), 'the side list, ' + r.id + ': a state is drawn that the data does not give, or the old result is not marked');
    });
    var stops = [home(P), home(P) + '/reqs', home(P) + '/ref'].concat(P.compared ? [home(P) + '/diff'] : []), first = P.reqs[0];
    for (var s of stops.concat(page(P, first), page(P, P.reqs[P.reqs.length - 1]))) {
      await go(s); var side = $('#side');
      stops.forEach(function (t) { ok('side', link(t, side), s + ' has no link to ' + t); });
      P.reqs.forEach(function (r) { var a = link(page(P, r), side); ok('side', a && has(a, r.title), s + ' has no link to ' + r.id); });
      if (LIST.length > 1) ok('projects', link('#/', $('header')), s + ' has no way to the list of projects');
    }
    for (var t of stops) { var a = link(t, $('#side')); if (!a) continue; a.click(); await wait(40); await until(settled, t); ok('side', location.hash === t && $('#main h1'), 'the link to ' + t + ' does not lead there'); }
    var b = link(page(P, first), $('#side')); if (b) { b.click(); await wait(40); await until(settled, 'a requirement'); ok('side', has($('#main h1'), first.title) && has($('#side a.cur'), first.title), 'the link to ' + first.id + ' does not lead there, or it is not marked'); }
  }

  var await0 = [];
  async function pages(P) {
    for (var r of P.reqs) {
      await go(page(P, r)); var secs = $$('#main section.cond'), w = r.id;
      ok('page', has($('#main h1'), r.title), w + ': the title is missing');
      ok('page', secs.length === r.conds.length, w + ': ' + secs.length + ' conditions, the data has ' + r.conds.length);
      r.conds.forEach(function (c, i) {
        var e = secs[i], h = e && $('h2', e), x = w + ' condition ' + (i + 1);
        if (!ok('page', h && shown(h) && has(h, c.title), x + ' is missing: ' + c.title)) return;
        readable('seen', h, 'the title of ' + x);
        if (c.state) state('page', $('.stv', h), c.state, x);
        else ok('page', !sign(h), x + ': a state is drawn that the data does not give');
      });
      if (r.conds.length > 3) {
        var d = $('details', secs[0]); ok('disclosure', d && !d.open, w + ': condition 1 is open at first');
        if (d) { $('summary', d).click(); await wait(60); ok('disclosure', d.open, w + ': condition 1 does not open'); }
        var b = button('すべて開く', $('#main')); if (ok('folded', b, w + ': no button to open all')) { b.click(); await wait(60); ok('folded', $$('details.cbody', $('#main')).every(function (d) { return d.open; }), w + ': not every condition opens'); }
      }
      // the word beside every proposition that stands on its own
      if (r.conds.some(function (c) { return c.formal > 1; })) { await until(settled, 'the propositions of ' + w); await wait(80); }
      r.conds.forEach(function (c, i) {
        var es = secs[i] ? $$('details.pw > summary', secs[i]) : []; if (!es.length && secs[i] && c.formal > 1) es = $$('.prop .ph', secs[i]).filter(shown);
        if (c.formal > 1) ok('states', es.length === c.formal, w + ' condition ' + (i + 1) + ': ' + es.length + ' propositions, the data has ' + c.formal);
        es.forEach(function (e, j) { var x = w + ' condition ' + (i + 1) + ' proposition ' + (j + 1); if (c.props) state('states', $('.stv', e), c.props[j], x); else ok('states', !sign(e), x + ': a state is drawn that the data does not give'); });
      });
      // every premise of every proposition, where the proposition is open
      for (var i = 0; i < r.conds.length; i++) if (r.conds[i].premises.length && secs[i]) {
        $$('details', secs[i]).filter(function (d) { return !d.open && d.matches('.cbody, .pw'); }).forEach(function (d) { d.open = true; }); await wait(300);
        var x1 = w + ' condition ' + (i + 1), ls = $$('.pprem .premlist > li', secs[i]).filter(shown);
        ok('page', ls.length === r.conds[i].premises.length, x1 + ': ' + ls.length + ' premises, the data has ' + r.conds[i].premises.length);
        r.conds[i].premises.forEach(function (t, j) { if (ok('page', ls[j] && has(ls[j], t), x1 + ': a premise is missing: ' + t)) readable('seen', $('button', ls[j]), 'the premise ' + t); });
      }
      // the title over the statement it belongs to, and beside the source of that statement what the data says of it
      $$('#main section.cond details').filter(function (d) { return !d.open && d.matches('.cbody, .pw'); }).forEach(function (d) { d.open = true; }); await wait(60); await until(settled, 'the propositions'); await wait(40);
      r.said.forEach(function (ps, i) {
        var bs = secs[i] ? $$('.prop', secs[i]) : []; ok('pairs', bs.length === ps.length, w + ' condition ' + (i + 1) + ': ' + bs.length + ' propositions open, the data has ' + ps.length);
        ps.forEach(function (p, j) {
          var b = bs[j], x = w + ' condition ' + (i + 1) + ' proposition ' + (j + 1); if (!p || !b) return;
          var t = $('.pt', b.closest('.pw') || b), rd = $$('.rd', b).filter(function (e) { return !e.closest('.pprem'); })[0];
          ok('pairs', t && shown(t) && norm(t.textContent).indexOf(norm(p[0])) === 0, x + ': the title is ' + (t && t.textContent) + ', the data has ' + p[0]);
          if (p[1] != null) ok('pairs', rd && shown(rd) && number($$('.rl', rd).map(function (l) { return l.textContent; }).join('')) === p[1], x + ': the reading is not the one of ' + p[0]);
          var li = $$('.plist > li', secs[i])[j]; if (li) ok('pairs', norm(li.textContent) === norm(p[0]), x + ': another title in the list of propositions');
          var want = r.unsure[i][j]; if (want || !i && !j) { var d = $$('details', b).filter(function (d) { return norm($('summary', d).textContent) === 'Leanの原文'; })[0]; if (d) { d.open = true; await0.push([want, d, x]); } }
        });
      });
      if (await0.length) { await wait(60); await0.splice(0).forEach(function (a) { beside(a[0], a[1], a[2]); }); }
      // a result that is not about the present object: said as such, and its states only as a record
      if (r.old) {
        var past = $('#main .past'); if (ok('states', past && has($('.warn', past), r.old), w + ': the old result is not said to be one')) readable('seen', $('.warn', past), 'what is wrong with the result of ' + w);
        if (past && r.record.length) {
          $('summary', past).click(); await wait(60); var rows = $$('table.st tr', past).slice(1);
          r.record.forEach(function (word, i) { if (ok('states', rows[i], w + ': no record of condition ' + (i + 1))) state('states', $('.stv', rows[i]), '保存時の記録: ' + word, 'the record of ' + w + ' condition ' + (i + 1)); });
        }
      }
      $$('#main .cond details.fold').forEach(function (d) { if (!d.closest('.prop') && !d.open && shown($('summary', d))) $('summary', d).click(); }); await wait(60);
      r.conds.forEach(function (c, i) {
        if (secs[i]) c.texts.forEach(function (t) {
          var x = w + ' condition ' + (i + 1) + ': ' + t.slice(0, 40), e = $$('dd, p, li, h5', secs[i]).filter(function (e) { return has(e, t); }).pop();
          if (ok('page', e, x + ' is not there when opened')) readable('seen', e, x);
        });
      });
      $$('#main .cxb details').forEach(function (d) { d.open = true; }); await wait(30); await facts('facts', r.facts, w);
    }
  }

  /* A requirement with several conditions, one of them with a proposition: what opens, the way back, the address. */
  async function reading(P) {
    var r = P.reqs.filter(function (r) { return r.conds.length > 3 && r.conds.some(function (c) { return c.formal; }); })[0]; if (!r) return;
    var k = r.conds.findIndex(function (c) { return c.formal; }) + 1, i;
    function body() { return $('#c' + k + ' details'); }
    await go(home(P) + '/reqs'); await go(home(P) + '/req/' + encodeURIComponent(r.id) + '/' + k); await until(function () { return has($('#main h1'), r.title); }, 'the address of ' + r.id); await wait(200);
    ok('address', $('#c' + k) && has($('#c' + k + ' h2'), r.conds[k - 1].title) && body() && body().open, 'the address of condition ' + k + ' of ' + r.id + ' does not open it');
    var box = $('#c' + k).getBoundingClientRect(); ok('address', box.top < window.innerHeight && box.bottom > 0, 'the condition of the address is not in the window');
    // the address leads to the condition itself: its top is at the top of the window, as far as the page is long enough, and the keyboard is there
    ok('address', document.activeElement === $('#c' + k), 'the keyboard is not at condition ' + k + ' of ' + r.id + ' but at ' + document.activeElement.tagName);
    ok('address', box.top >= -2 && box.top < window.innerHeight / 3 || window.scrollY >= document.documentElement.scrollHeight - window.innerHeight - 2, 'condition ' + k + ' of ' + r.id + ' is at ' + box.top);
    var pr = await until(function () { return $('#c' + k + ' .prop'); }, 'a proposition'); await until(settled, 'its reading');
    ok('disclosure', shown($('.rd', pr)) || shown($('.warn', pr)), 'no reading and no reason');
    for (var name of ['構造の表', '数式', 'Lean の原文', '関連する定義と技術的な詳細']) {
      var d = $$('details', pr).filter(function (d) { return norm($('summary', d).textContent) === norm(name); })[0];
      if (!ok('disclosure', d && !d.open && shown($('summary', d)), 'nothing to open: ' + name)) continue;
      $('summary', d).click(); await wait(120); ok('disclosure', d.children.length > 1 && shown(d.children[1]), name + ' opens to nothing');
    }
    // one part of the proposition, in every display that is open
    // (one that the table has too: the table leaves out what stands above its rows)
    var there1 = $$('[data-disp="table"] .sg[data-p]', pr).filter(shown).map(function (e) { return e.getAttribute('data-p'); });
    var part = $$('.rd .sg[data-p]', pr).filter(function (e) { return shown(e) && e.getAttribute('data-p').length > 1 && there1.indexOf(e.getAttribute('data-p')) >= 0 && e.getAttribute('data-p')[0] !== '='; })[0];
    if (part) {
      part.click(); await wait(120);
      ok('linked', $$('[data-disp]', pr).filter(shown).length > 2, 'fewer than three displays are open');
      ['reading', 'table', 'formula', 'lean'].forEach(function (kind) {
        var ds = $$('[data-disp="' + kind + '"]', pr).filter(shown); if (!ds.length) return;
        ok('linked', ds.some(function (d) { return $$('.hl', d).some(function (m) {
          var b = m.getBoundingClientRect(), s = getComputedStyle(m), q = getComputedStyle(m.parentElement); return b.width > 0 && (s.backgroundColor !== q.backgroundColor || s.boxShadow !== q.boxShadow);
        }); }), 'choosing a part marks nothing in the display ' + kind);
      });
      document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Escape', bubbles: true })); await wait(40);
    }
    // back: the same open blocks, at every depth, at the same place
    await go(page(P, r)); for (i of [k, k === 1 ? 3 : 1]) { $('#c' + i + ' details summary').click(); await wait(40); }
    await until(function () { return $('#c' + k + ' .prop details'); }, 'the proposition'); await until(settled, 'the open conditions');
    $$('#c' + k + ' .prop details').slice(0, 3).forEach(function (d) { if (!d.open) $('summary', d).click(); });
    var line = $$('#c' + k + ' .rd .fd').filter(shown)[0]; if (line) { var n = $$('.rl', line.closest('.rd')).filter(shown).length; line.click(); await wait(40); ok('folded', $$('.rl', line.closest('.rd')).filter(shown).length < n, 'a line of the reading folds nothing away'); line.click(); await wait(40); ok('folded', $$('.rl', line.closest('.rd')).filter(shown).length === n, 'a folded line does not open again'); line.click(); await wait(40); }
    await wait(100); await there($('#c' + (k === 1 ? 3 : 1)));
    // the list of definitions
    await go(home(P) + '/ref/mod'); var m = $$('#main details').filter(shown); if (m.length > 1) { $('summary', m[1]).click(); await until(function () { return m[1].children.length > 1; }, 'the definitions'); await wait(60); await there(m[1]); }
    // from the requirement to its branch of the tree
    await go(page(P, r)); var g = $$('.gpath a').filter(shown).pop();
    if (g) { var name = g.textContent; g.click(); await wait(40); await until(function () { return $('.gt') && settled(); }, 'the tree'); await wait(150); var e = $$('.gt summary').filter(function (s) { return shown(s) && has(s, name); }).pop(), b = e && e.getBoundingClientRect(); ok('branch', b && b.top >= 0 && b.bottom <= window.innerHeight, 'the way to the branch of the requirement does not show it'); }
  }
  /* Leaves the page from a place on it and comes back. */
  async function there(e) {
    e.scrollIntoView({ block: 'center' }); await wait(300);
    // a block is told by what it shows and whether it is open; what stands inside a closed one is not seen
    function open() { return $$('#main details, #main button[aria-expanded]').filter(shown).map(function (d) { return norm(d.matches('details') ? $('summary', d).textContent : d.className) + (d.matches('details') ? d.open : d.getAttribute('aria-expanded')); }); }
    var was = open(), y = window.scrollY, h = location.hash; link('#/p/' + h.split('/')[2] + '/reqs', $('#side')).click(); await until(function () { return location.hash !== h && settled(); }, 'the list'); await wait(100);
    history.back(); await until(function () { return location.hash === h && settled(); }, 'the way back'); await wait(600);
    var now = open(), at0 = was.findIndex(function (x, i) { return x !== now[i]; });
    ok('back', was.length > 1 && was.length === now.length && at0 < 0, h + ': another block is open: ' + was[at0] + ' is now ' + now[at0] + ' (' + was.length + ', ' + now.length + ')');
    ok('back', Math.abs(window.scrollY - y) <= 2, h + ': the place was ' + y + ', it is ' + window.scrollY);
  }
  /* The reader who scrolls right after coming back keeps the page: nothing pulls it back; also where a block was left open inside a closed one. */
  async function takeover(P) {
    var r = P.reqs.filter(function (r) { return r.conds.length > 3 && r.conds.some(function (c) { return c.formal; }); })[0]; if (!r) return;
    await go(page(P, r)); var d = $$('#main details.cbody').filter(function (d) { return $('.prop, .pw', d); })[0]; if (!d) return;
    $('summary', d).click(); await until(function () { return $('.prop details', d); }, 'a proposition'); $('summary', $('.prop details', d)).click(); await wait(60);
    $('summary', d).click(); await wait(250); var h = location.hash; link(home(P) + '/reqs', $('#side')).click(); await until(function () { return location.hash !== h && settled(); }, 'the list'); await wait(100);
    history.back(); await until(function () { return location.hash === h && $('#main h1') && settled(); }, 'the way back');
    window.dispatchEvent(new WheelEvent('wheel', { deltaY: 120, bubbles: true })); window.scrollTo(0, 300); await wait(400);
    ok('takeover', window.scrollY === Math.min(300, document.documentElement.scrollHeight - window.innerHeight), h + ': after coming back the page does not stay where the reader scrolled: ' + window.scrollY);
    await wait(300); ok('takeover', history.state && history.state.y === window.scrollY, h + ': the place the reader scrolled to is not kept');
  }
  /* The keyboard alone: into a reading, on to its parts, the explanation, further in it and back, and out again. */
  async function keyboard(P) {
    for (var name of P.anyReading) {
      await go(home(P) + '/d/' + encodeURIComponent(name)); var rd = await until(function () { return $('#main .rd'); }, 'a reading'); await wait(60);
      function press(k) { document.activeElement.dispatchEvent(new KeyboardEvent('keydown', { key: k, bubbles: true, cancelable: true })); }
      var stops = $$('[tabindex="0"]', rd); ok('keyboard', stops.length === 1, name + ': ' + stops.length + ' stops for the tab key'); if (!stops.length) continue;
      stops[0].focus(); var a = document.activeElement; press('ArrowRight'); var b = document.activeElement; ok('keyboard', b !== a && rd.contains(b), name + ': the arrow to the right does not move on'); press('ArrowLeft'); ok('keyboard', document.activeElement === a, name + ': the arrow to the left does not move back');
      press('End'); ok('keyboard', document.activeElement !== a && rd.contains(document.activeElement), name + ': the end key'); press('Home');
      // down to the first part of the next line that has one, and up again
      var line = function () { return document.activeElement.closest('[data-l]'); }, from = line(), later = $$('[data-l]', rd).filter(function (l) { return !l.hidden && $('[tabindex]', l); }), next = later[later.indexOf(from) + 1];
      if (from && next) { press('ArrowDown'); ok('keyboard', line() === next && $('[tabindex]', next) === document.activeElement, name + ': the arrow down does not lead to the next line');
        press('ArrowUp'); ok('keyboard', line() === from && $('[tabindex]', from) === document.activeElement, name + ': the arrow up does not lead back'); press('Home'); }
      for (var i = 0; i < 60 && !document.activeElement.matches('.t'); i++) press('ArrowRight');
      var term = document.activeElement; press('Enter'); await wait(200); var p = $('#panel'); if (!ok('keyboard', shown(p), name + ': Enter on a term opens nothing')) continue;
      document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Escape', bubbles: true })); await wait(40); ok('keyboard', !shown(p) && document.activeElement === term, name + ': Escape does not return to the term');
    }
  }

  /* From one explanation to the next inside the panel, and back: the first word of a reading whose explanation leads on. */
  async function further(P) {
    for (var name of P.anyReading) {
      await go(home(P) + '/d/' + encodeURIComponent(name)); await until(function () { return $('#main .rd'); }, 'a reading'); await wait(60); var p = $('#panel');
      function titled() { var x = $('h2', p).textContent; return shown(p) && x !== '…' && x; }
      for (var e of $$('#main .rd .t').filter(shown).slice(0, 20)) {
        e.click(); var first = await until(titled, 'an explanation'); await wait(40);
        $$('.pbody details', p).filter(function (d) { return !d.open; }).forEach(function (d) { $('summary', d).click(); }); await wait(100);
        var on = $$('.pbody button.tl', p).filter(shown).filter(function (b) { return norm(b.textContent) !== norm(first); })[0];
        if (on) {
          on.click(); await wait(60); await until(titled, 'the next explanation'); var back = button('← 戻る', p);
          if (ok('further', back, name + ': no way back inside the explanation')) { back.click(); await wait(200); ok('further', titled() === first, name + ': back inside the explanation shows ' + titled()); }
        }
        document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Escape', bubbles: true })); await wait(30);
        if (on) return;
      }
    }
  }

  /* Variables and terms, on the propositions that WANT names (two variables with one name; any reading). */
  async function terms(P, narrow) {
    for (var name of narrow ? P.anyReading : P.twins.concat(P.anyReading)) {
      await go(home(P) + '/d/' + encodeURIComponent(name)); var rd = await until(function () { return $('#main .rd'); }, 'a reading of ' + name); at = P.id + ' ' + name + ': ';
      var vs = $$('[data-vr]', rd).filter(shown), byText = {};
      vs.forEach(function (e) { (byText[e.textContent] = byText[e.textContent] || {})[e.getAttribute('data-vr')] = e; });
      for (var t of Object.keys(byText)) {
        var ids = Object.keys(byText[t]); if (P.twins.indexOf(name) >= 0 && ids.length < 2) continue;
        var e = byText[t][ids[0]]; e.scrollIntoView({ block: 'center' }); await wait(40); var y0 = e.getBoundingClientRect().top, plain = getComputedStyle(e).backgroundColor; e.click(); await wait(150);
        var on = $$('.vsel', rd), same = $$('[data-vr]', rd).filter(function (x) { return x.getAttribute('data-vr') === ids[0]; });
        ok('variables', on.length === same.length && same.every(function (x) { return on.indexOf(x) >= 0; }), 'choosing ' + t + ' marks ' + on.length + ' places, ' + same.length + ' belong to it');
        ok('variables', getComputedStyle(e).backgroundColor !== plain, 'the mark of ' + t + ' is not seen');
        var p = $('#panel'); ok('terms', shown(p) && norm($('.pbody', p).textContent).length > 1, 'no explanation opens for ' + t);
        if (!narrow || y0 > 60 && y0 < p.getBoundingClientRect().top - 40) ok('terms', Math.abs(e.getBoundingClientRect().top - y0) <= 2, 'the place read moved from ' + y0 + ' to ' + e.getBoundingClientRect().top + ', page at ' + window.scrollY);
        var b = p.getBoundingClientRect(); ok('terms', narrow ? b.bottom >= window.innerHeight - 1 && b.width >= window.innerWidth - 40 : b.left > e.getBoundingClientRect().right, 'the explanation is at another place');
        document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Escape', bubbles: true })); await wait(40); ok('terms', !shown(p), 'Escape does not close it');
        e.click(); await wait(80); document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Escape', bubbles: true })); await wait(40);
        break;
      }
    }
    if (narrow) return;
    for (var x of [['', P.phrases], ['/sym', P.symbols], ['/mod', P.modules]]) {
      await go(home(P) + '/ref'); var a = link(home(P) + '/ref' + x[0], $('#main')); if (!ok('reference', a, 'no way to the list ' + x[0])) continue;
      a.click(); await wait(60); await until(settled, 'a list'); var text = norm($('#main').textContent), lost = x[1].filter(function (n) { return text.indexOf(norm(n)) < 0; });
      ok('reference', x[1].length && !lost.length, lost.length + ' of ' + x[1].length + ' entries are not in the list ' + x[0] + ': ' + lost.slice(0, 3).join(', '));
    }
    await go(home(P) + '/ref'); var ofFunctions = function () { return $$('#main details').filter(function (d) { return norm(d.firstElementChild.textContent).indexOf(norm('使える SQL の関数')) >= 0; })[0]; }, fd = ofFunctions();
    if (ok('reference', !!fd === !!P.functions.rows.length, 'the table of the functions is ' + (fd ? 'there without data' : 'not there')) && fd) {
      ok('reference', !fd.open, 'the table of the functions is open at first');
      fd.firstElementChild.click(); await wait(150); fd = ofFunctions();
      var drawn = $$('table.fns tr', fd).slice(1).map(function (r) { return [r.cells[0].textContent, r.cells[1].textContent].concat([].map.call(r.cells[2].children, function (c) { return c.textContent; })); });
      ok('reference', shown($('table.fns', fd)) && JSON.stringify(drawn) === JSON.stringify(P.functions.rows), 'the table of the functions differs from the data');
      ok('reference', shown($('p', fd)) && $('p', fd).textContent === P.functions.note, 'the note about what the table leaves out differs from the data');
    }
    await go(home(P) + '/ref'); var tb = $$('#main table.voc button').filter(shown)[0]; if (tb) { tb.click(); await wait(150); ok('reference', shown($('#panel')) && norm($('#panel .pbody').textContent).length > 1, 'a word of the list opens nothing'); }
  }

  /* What is drawn folded: the lines that only name the table and its columns, and a table with rows put together. */
  async function folded(P) {
    for (var name of P.anyReading.concat(P.formal)) {
      await go(home(P) + '/d/' + encodeURIComponent(name)); await wait(40);
      var b = $$('#main .techb').filter(shown)[0]; if (!b) continue;
      var n = $$('#main .rl').filter(shown).length; b.click(); await wait(40); ok('folded', $$('#main .rl').filter(shown).length > n, name + ': the line of the table and its columns opens nothing'); break;
    }
    for (var t of P.tables) {
      await go(home(P) + '/d/' + encodeURIComponent(t[0])); var f = await until(function () { return $$('#main details').filter(function (d) { return norm($('summary', d).textContent).indexOf('表（すべての入力') === 0; })[0]; }, 'the table of ' + t[0]);
      if (!f.open) $('summary', f).click(); await wait(80); var all = button('全 ' + t[1] + ' 行を表示', f); if (!ok('folded', all, t[0] + ': no button for all rows')) continue;
      all.click(); await wait(40); ok('folded', $$('tr', f).filter(shown).length === t[1] + 1, t[0] + ': not all rows are shown'); ok('folded', button('まとめた表に戻す', f), t[0] + ': no way back to the folded table');
      var h = location.hash; f.scrollIntoView(); await wait(250); link(home(P) + '/reqs', $('#side')).click(); await until(function () { return location.hash !== h && settled(); }, 'the list'); await wait(60);
      history.back(); await until(function () { return location.hash === h && $('#main table.dt') && settled(); }, 'the way back'); await wait(400); ok('folded', button('まとめた表に戻す'), t[0] + ': the table is folded again after coming back');
    }
  }
  /* What was opened on the overview outside the tree is open again on a later visit; how to read the page is said on every screen. */
  async function overview(P) {
    await go(home(P)); var d = $$('#main details').filter(function (d) { return !d.closest('.gt') && !d.open && shown($('summary', d)) && ['検証の記録', '保存された検証の記録', '検証が信頼しているもの（一般）'].indexOf(norm($('summary', d).textContent)) >= 0; })[0];
    if (d) { var name = norm($('summary', d).textContent); $('summary', d).click(); await wait(60); link(home(P) + '/reqs', $('#side')).click(); await wait(40); await until(settled, 'the list'); link(home(P), $('#side')).click(); await wait(40); await until(settled, 'the overview'); await wait(60); ok('overview', $$('#main details').some(function (x) { return x.open && norm($('summary', x).textContent) === name; }), name + ' is closed again'); }
    for (var s of [home(P), home(P) + '/reqs', home(P) + '/ref', page(P, P.reqs[0])]) {
      await go(s); var b = button('このページについて'); if (!ok('help', b, s + ': no button for how to read the page')) continue;
      b.click(); await wait(80); ok('help', shown($('#panel')) && norm($('#panel .pbody').textContent).length > 200, s + ': how to read the page is not said'); document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Escape', bubbles: true })); await wait(30);
    }
  }

  /* The rows both texts have: every one is in the table or counted by a row that opens them, and opened they are all there. */
  async function unchanged(P, name) {
    var want = P.unchanged[name], all = await until(function () { return $('#main .dfile table'); }, 'the difference of ' + name).catch(function () { return null; }); if (!ok('unchanged', all, name + ': no difference')) return;
    function same() { return $$('#main .dfile tr').filter(function (r) { return shown(r) && r.cells.length > 2 && !r.matches('.r, .a') && !$('td.r, td.a', r); }).length; }
    function folds() { return $$('#main .dfile button').filter(function (b) { return /^変更のない \d+ 行を表示$/.test(b.textContent) && shown(b); }); }
    function count(b) { return Number(b.textContent.match(/\d+/)[0]); }
    var n = same(), f = folds();
    ok('unchanged', n + f.reduce(function (s, b) { return s + count(b); }, 0) === want[0], name + ': ' + n + ' unchanged rows and ' + f.map(count).join('+') + ' folded, the data has ' + want[0]);
    ok('unchanged', want[1] <= 20 || f.length > 0, name + ': ' + want[1] + ' unchanged rows in a run, and none is folded');
    if (f.length) { var k = count(f[0]); f[0].click(); await wait(80); ok('unchanged', same() === n + k && folds().length === f.length - 1, name + ': opening ' + k + ' rows shows ' + (same() - n)); }
  }

  async function difference(P) {
    if (!P.changedText.length) return;
    for (var name of P.changedText) {
      await go(home(P) + '/d/' + encodeURIComponent(name)); var ways = [];
      await unchanged(P, name);
      for (var mode of ['左右に並べる', '1 列にまとめる']) {
        var b = await until(function () { return button(mode, $('#main')) || !$('#main .dbar') && null; }, 'the button ' + mode + ' at ' + name).catch(function () { return null; });
        if (!ok('source', b, name + ': no button ' + mode)) continue;
        b.click(); await wait(60); var t = $('#main .dfile table'); ways.push(t.rows.length);
        ok('source', shown(t) && $$('td.r, td.a, tr.r, tr.a', t).some(shown), name + ': no line is marked as different, ' + mode);
        // which side is the older one: said in the heading, and the texts stand on that side
        var head = said($('#main .dfile .fh')), split = mode === '左右に並べる', pair = P.changedLines[name];
        ok('source', split ? /^左:比較対象（旧）右:現在（新）$/.test(head) : /^比較対象（旧）[＋+]現在（新）$/.test(head), name + ': the heading of the sides is ' + head);
        [['td.r', 'tr.r'], ['td.a', 'tr.a']].forEach(function (sel, k) {
          if (pair[k] != null) ok('source', $$(split ? sel[0] : sel[1], t).some(function (e) { return norm(split ? e.textContent : e.lastChild.textContent) === norm(pair[k]) && (split ? e.cellIndex === 1 + 2 * k : e.cells[2].textContent === '−＋'[k]); }), name + ': the ' + (k ? 'present' : 'older') + ' text does not stand on its side, ' + mode);
        });
        if (P.changedWords.indexOf(name) >= 0) ok('source', $$('del, ins', t).some(shown), name + ': no part of a line is marked, ' + mode);
      }
      // from change to change: every one in turn, round to the first again, and back; which rows begin a change is read off the rows
      for (mode of P.changedRuns[name] > 1 ? ['左右に並べる', '1 列にまとめる'] : []) {
        button(mode, $('#main')).click(); await wait(80);
        var differs = function (r) { return !!r && r.matches('tr') && (r.matches('.r, .a') || !!$('td.r, td.a', r)); };
        var runs = $$('#main .dfile table tr').filter(function (r) { return differs(r) && !differs(r.previousElementSibling); }), n = P.changedRuns[name];
        if (!ok('changes', runs.length === n, name + ': ' + runs.length + ' runs of changed rows are drawn, the data has ' + n + ', ' + mode)) continue;
        var inView = function (r) { var x = r.getBoundingClientRect(), far = Math.abs((x.top + x.bottom) / 2 - window.innerHeight / 2), max = document.documentElement.scrollHeight - window.innerHeight;
          return far <= 60 || (window.scrollY <= 1 || window.scrollY >= max - 1) && x.top >= 0 && x.bottom <= window.innerHeight; };
        var step = async function (word, want) {
          var b = button(word, $('#main')); if (!ok('changes', b, name + ': no button ' + word + ', ' + mode)) return;
          b.click(); await wait(60);
          ok('changes', inView(runs[want]), name + ': ' + word + ' does not lead to change ' + (want + 1) + ' of ' + n + ', ' + mode);
        };
        // the page remembers the change last gone to, also in the other form
        var at0 = P.at1 && P.at1[name] || 0, m = Math.min(n, 12);
        if (!P.at1) P.at1 = {};
        for (var j = 0; j < m; j++) await step('次の変更', (at0 + j) % n);
        for (j = m - 2; j >= 0; j--) await step('前の変更', (at0 + j) % n);
        P.at1[name] = (at0 + 1) % n;
        if (n <= 12) { for (j = 1; j < n; j++) await step('次の変更', (at0 + j) % n); await step('次の変更', at0); P.at1[name] = (at0 + 1) % n; }
      }
      if (P.changedWords.indexOf(name) >= 0) ok('source', ways[0] < ways[1], name + ': a changed line does not stand beside its old form: ' + ways.join(' and ') + ' rows');
    }
    // every requirement that differs carries a mark with words in the list
    await go(home(P) + '/reqs'); P.changed.forEach(function (n) { var row = $$('#main table.reqs tr').filter(function (t) { return link(page(P, P.reqs[n]), t); })[0]; ok('marks', row && $$('.kind', row).some(function (e) { return shown(e) && norm(e.textContent); }), P.reqs[n].id + ' differs and has no mark'); });
  }

  /* In a narrow window every screen fits, and the drawer leads on. */
  async function narrowScreens(P) {
    var stops = [home(P), home(P) + '/reqs', home(P) + '/ref', page(P, P.reqs[0])].concat(P.compared ? [home(P) + '/diff'] : []);
    for (var s of stops) {
      await go(s); ok('narrow', document.documentElement.scrollWidth <= window.innerWidth, s + ' is ' + document.documentElement.scrollWidth + ' wide'); ok('narrow', !shown($('#side')), s + ': the list covers the text');
      var b = button('☰ 一覧'); if (!ok('narrow', b, s + ': no button for the list')) continue;
      b.click(); await wait(40); var r = P.reqs[P.reqs.length - 1], a = link(page(P, r), $('#side'));
      if (ok('narrow', a, s + ': the list does not open')) { a.click(); await wait(40); await until(settled, 'a requirement'); ok('narrow', has($('#main h1'), r.title) && !shown($('#side')), s + ': choosing in the list does not lead on'); }
    }
  }

  // a browser that only prints the document paints no frames, so what the page leaves for the next frame would never run
  window.requestAnimationFrame = function (f) { return setTimeout(f, 16); };
  var LIST = WANT;
  async function run() {
    res.width = window.innerWidth; await firstPage(function () { return $('#main') && $('#main').children.length; });
    var narrow = window.innerWidth <= 860;
    await go('#/');
    LIST.forEach(function (P) { ok('projects', link(home(P), $('#main')) && has($('#main'), P.title), P.id + ' is not in the list of projects'); });
    var jobs = narrow ? [narrowScreens, function (P) { return terms(P, true); }, pages, screens, sources] : [tree, lists, pages, reading, takeover, terms, keyboard, further, folded, overview, difference, screens, sources];
    for (var P of LIST) for (var j of jobs) {
      at = P.id + ': ';
      try { await j(P); } catch (e) { res.mismatches.push('stopped: ' + String(e && e.stack || e).slice(0, 400)); }
    }
    at = ''; var g = Object.keys(signs).map(function (k) { return signs[k]; });
    if (!narrow) ok('signs', new Set(g).size === g.length, 'two states have one sign: ' + JSON.stringify(signs));
  }
  document.body.appendChild(out);
  run().catch(function (e) { res.error = String(e && e.stack || e); }).then(function () { out.textContent = JSON.stringify(res); });
})();

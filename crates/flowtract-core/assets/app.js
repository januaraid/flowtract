/* Flowtract catalog viewer.
 *
 * Shows catalog data; decides nothing. No proof, no judgement of meaning, no traversal of
 * dependencies and no judgement of differences happens here: all of that arrives as data.
 * Data is untrusted: every text reaches the page through textContent, and every address
 * is built here from encoded segments. Nothing is loaded from outside the catalog. */
(function () {
  'use strict';

  /* ---------- DOM ---------- */
  function h(tag, attrs) {
    var e = document.createElement(tag), i, k;
    if (attrs) for (k in attrs) {
      if (!Object.prototype.hasOwnProperty.call(attrs, k) || attrs[k] == null || attrs[k] === false) continue;
      if (k === 'class') e.className = attrs[k];
      else if (k === 'onclick') e.addEventListener('click', attrs[k]);
      else if (k === 'open') e.open = true;
      else e.setAttribute(k, attrs[k]);
    }
    for (i = 2; i < arguments.length; i++) add(e, arguments[i]);
    return e;
  }
  function add(e, c) {
    if (c == null || c === false) return;
    if (Array.isArray(c)) { c.forEach(function (x) { add(e, x); }); return; }
    e.appendChild(c instanceof Node ? c : document.createTextNode(String(c)));
  }
  function route() { return '#/' + Array.prototype.map.call(arguments, encodeURIComponent).join('/'); }
  function link(href, cls) {
    var a = h('a', { href: href, class: cls || null });
    for (var i = 2; i < arguments.length; i++) add(a, arguments[i]);
    return a;
  }
  function none(t) { return h('span', { class: 'none' }, t || '書かれていない'); }
  function short(n) { var p = String(n).split('.'); return p[p.length - 1]; }

  /* ---------- data access: the only part that differs between the two outputs ---------- */
  var embedded = null;
  (function () {
    var els = document.querySelectorAll('script[type="application/json"]'), i, p;
    for (i = 0; i < els.length; i++) {
      p = els[i].getAttribute('data-part');
      if (p) { embedded = embedded || Object.create(null); embedded[p] = els[i]; }
    }
  })();
  var cache = Object.create(null);
  function load(path) {
    if (cache[path]) return cache[path];
    var p;
    if (embedded) {
      p = new Promise(function (ok, no) {
        var el = embedded[path];
        if (!el) { no(new Error('部品がありません: ' + path)); return; }
        try { ok(JSON.parse(el.textContent)); } catch (e) { no(e); }
      });
    } else {
      p = fetch(path, { credentials: 'omit', cache: 'no-cache' }).then(function (r) {
        if (!r.ok) throw new Error('読み込めません: ' + path + ' (' + r.status + ')');
        return r.json();
      });
    }
    cache[path] = p;
    p.catch(function () { delete cache[path]; });
    return p;
  }

  /* ---------- a project ---------- */
  var projects = Object.create(null);
  function openProject(id) {
    if (projects[id]) return projects[id];
    var base = 'projects/' + id + '/';
    var p = load(base + 'catalog.json').then(function (cat) {
      var P = { id: id, base: base, cat: cat, index: new Map(), names: [], parts: Object.create(null), diff: null };
      cat.index.forEach(function (e, i) { P.names.push(e[0]); if (!P.index.has(e[0])) P.index.set(e[0], e); });
      P.items = cat.requirements;
      P.byKey = new Map();
      P.items.forEach(function (r) { P.byKey.set(keyOf(r.item), r); });
      P.goals = new Map(); cat.goals.forEach(function (g) { P.goals.set(g.id, g); });
      P.goalItems = new Map(); cat.goalItems.forEach(function (x) { P.goalItems.set(x[0], x[1]); });
      P.groupTitle = new Map(cat.project.groups);
      P.mark = new Map();
      if (!cat.project.compared) return P;
      return load(base + 'diff.json').then(function (d) {
        P.diff = d;
        var df = d.diff;
        df.added.forEach(function (x) { P.mark.set(keyOf(x.item), 'added'); });
        df.changed.forEach(function (x) { P.mark.set(keyOf(x.new.item), 'changed'); });
        df.affected.forEach(function (x) { P.mark.set(x.key.join('\u0000'), 'affected'); });
        df.unconfirmed.forEach(function (k) { P.mark.set(k.join('\u0000'), 'unconfirmed'); });
        P.oldDecl = new Map(); df.oldDecls.forEach(function (o) { P.oldDecl.set(o.name, o); });
        P.declKinds = new Map(d.declKinds);
        P.declMark = new Map();
        d.declChanges.added.forEach(function (n) { P.declMark.set(n, 'added'); });
        d.declChanges.changed.forEach(function (n) { P.declMark.set(n, 'changed'); });
        d.declChanges.removed.forEach(function (n) { P.declMark.set(n, 'removed'); });
        P.textChange = new Map(); d.textChanges.forEach(function (t) { P.textChange.set(t.name, t); });
        return P;
      });
    });
    projects[id] = p;
    p.catch(function () { delete projects[id]; });
    return p;
  }
  function keyOf(item) { return [item.group, item.target, item.id].join('\u0000'); }
  function reqRoute(P, k) { return route('p', P.id, 'req', k[0], k[1] === '' ? '~' : k[1], k[2]); }
  function itemRoute(P, item) { return reqRoute(P, [item.group, item.target, item.id]); }
  function declRoute(P, name) { return route('p', P.id, 'decl', name); }

  function partOf(P, e) { return e[2] === 2 ? 'external.json' : (e[2] === 1 ? 'full/' : 'decl/') + e[1] + '.json'; }
  /* The declaration of a name; null if the catalog does not have it. */
  function decl(P, name) {
    var e = P.index.get(name);
    if (!e) return Promise.resolve(null);
    var path = partOf(P, e);
    if (!P.parts[path]) {
      P.parts[path] = load(P.base + path).then(function (data) {
        var m = new Map();
        (Array.isArray(data) ? data : data.generated).forEach(function (d) { if (!m.has(d.name)) m.set(d.name, d); });
        return m;
      });
    }
    return P.parts[path].then(function (m) { return m.get(name) || null; });
  }
  function forms(P, name) {
    var e = P.index.get(name);
    if (!e || e[2] !== 0) return Promise.resolve(null);
    return load(P.base + 'full/' + e[1] + '.json').then(function (f) { return f.forms[name] || null; });
  }
  /* The words an author wrote for a field or a value: its documentation comment. */
  function label(P, name) {
    return decl(P, name).then(function (d) {
      var t = d && d.doc ? d.doc.split('\n')[0].trim() : '';
      return t || short(name);
    });
  }

  /* ---------- pieces ---------- */
  var KIND = { theorem: '定理', definition: '定義', inductive: '型（帰納型）', structure: '型（構造体）', constructor: '構成子',
    axiom: '公理', opaque: '不透明な定義', recursor: '再帰子', quotient: '商', instance: 'インスタンス', abbreviation: '略記' };
  function kindWord(k) { return KIND[k] || k; }

  function segs(P, s, self) {
    var out = [];
    (s || []).forEach(function (x) {
      if (typeof x === 'string') out.push(x);
      else if (x[0] !== self && P.index.has(x[0])) out.push(link(declRoute(P, x[0]), null, x[1]));
      else out.push(x[1]);
    });
    return out;
  }

  /* Documentation comments: paragraphs, lists, headings, code. Shown as text. */
  function md(P, text) {
    var box = h('div', { class: 'md' }), lines = String(text).split('\n'), i = 0, para = [], list = null;
    function inline(e, t) {
      var parts = t.split('`'), j;
      for (j = 0; j < parts.length; j++) {
        if (j % 2 === 0 || j === parts.length - 1 && parts.length % 2 === 0) { add(e, (j % 2 ? '`' : '') + parts[j]); continue; }
        if (P && P.index.has(parts[j])) add(e, h('code', null, link(declRoute(P, parts[j]), null, parts[j])));
        else add(e, h('code', null, parts[j]));
      }
    }
    function flush() { if (para.length) { var p = h('p'); inline(p, para.join('\n')); box.appendChild(p); para = []; } list = null; }
    for (; i < lines.length; i++) {
      var l = lines[i], t = l.trim(), m;
      if (t.indexOf('```') === 0) {
        flush(); var code = [];
        for (i++; i < lines.length && lines[i].trim().indexOf('```') !== 0; i++) code.push(lines[i]);
        box.appendChild(h('pre', null, code.join('\n'))); continue;
      }
      if (t === '') { flush(); continue; }
      if ((m = /^#{1,6}\s+(.*)$/.exec(t))) { flush(); var hd = h('h4'); inline(hd, m[1]); box.appendChild(hd); continue; }
      if ((m = /^[*-]\s+(.*)$/.exec(t))) {
        if (para.length) flush();
        if (!list) { list = h('ul', { class: 'plain' }); box.appendChild(list); }
        var li = h('li'); inline(li, m[1]); list.appendChild(li); continue;
      }
      if (list && /^\s+\S/.test(l) && list.lastChild) { add(list.lastChild, ' '); inline(list.lastChild, t); continue; }
      list = null; para.push(l);
    }
    flush();
    return box;
  }

  var BK = ['', '{}', '⦃⦄', '[]'];
  function binderText(b) { return b[1] === 1 ? '{' + b[0] + '}' : b[1] === 2 ? '⦃' + b[0] + '⦄' : b[1] === 3 ? '[' + b[0] + ']' : b[0]; }

  /* A proposition as variables, premises and conclusion, in Lean's notation. */
  function propBox(P, d, opt) {
    opt = opt || {};
    var box = h('div', { class: 'prop' });
    box.appendChild(h('div', { class: 'hd' }, h('span', null, kindWord(d.kind)), h('code', null, link(declRoute(P, d.name), null, d.name)),
      P.declMark && P.declMark.get(d.name) ? h('span', { class: 'chg' }, MARK[P.declMark.get(d.name)]) : null));
    var st = d.pp && d.pp.statement;
    if (!st) {
      box.appendChild(h('div', { class: 'row' }, h('b', null, '原文'), h('div', null, d.source || '（表示できない）')));
    } else {
      var vars = st.binders.filter(function (b) { return !(b[2] && !b[3]); });
      var hyps = st.binders.filter(function (b) { return b[2] && !b[3]; });
      if (vars.length) {
        var v = h('div');
        vars.forEach(function (b, i) { if (i) add(v, '\n'); add(v, binderText(b) + ' : '); add(v, segs(P, b[4], d.name)); });
        box.appendChild(h('div', { class: 'row' }, h('b', null, 'すべての'), v));
      }
      if (hyps.length) {
        var hy = h('div');
        hyps.forEach(function (b, i) { if (i) add(hy, h('span', { class: 'and' }, 'かつ')); add(hy, segs(P, b[4], d.name)); });
        box.appendChild(h('div', { class: 'row' }, h('b', null, '前提'), hy));
      }
      var c = h('div');
      st.conclusion.forEach(function (s, i) { if (i) add(c, h('span', { class: 'and' }, 'かつ')); add(c, segs(P, s, d.name)); });
      box.appendChild(h('div', { class: 'row' }, h('b', null, hyps.length || vars.length ? 'ならば' : '命題'), c));
    }
    if (!opt.bare) {
      var v2 = d.views;
      if (v2 && v2.tree) box.appendChild(lazyView('条件の構造', function () { return treeView(P, v2.tree, d.name); }));
      // tables and data structures of the definitions the statement itself refers to
      var seen = {};
      (d.references || []).forEach(function (r) {
        var e = P.index.get(r[0]);
        if (!e || e[2] !== 0 || seen[r[0]] || !(e[4] & 6)) return;
        seen[r[0]] = 1;
        box.appendChild(lazyView((e[4] & 2 ? '表: ' : 'データ構造: ') + r[0], function () {
          return decl(P, r[0]).then(function (x) {
            var w = h('div');
            if (x.doc) w.appendChild(md(P, x.doc.split('\n\n')[0]));
            if (x.views.table && !x.views.table.none) w.appendChild(tableView(P, x));
            if (x.views.fields) w.appendChild(fieldsView(P, x));
            return w;
          });
        }));
      });
      box.appendChild(h('div', { class: 'ft' }, link(declRoute(P, d.name), null, '原文・完全な形・依存を開く')));
    }
    return box;
  }
  function lazyView(title, make) {
    var d = h('details', { class: 'view' }, h('summary', null, title)), done = false;
    d.addEventListener('toggle', function () {
      if (!d.open || done) return;
      done = true;
      Promise.resolve().then(make).then(function (n) { d.appendChild(n); }, function (e) { d.appendChild(h('p', { class: 'state w' }, String(e.message || e))); });
    });
    return d;
  }

  /* Condition structure. A conjunction is a list of conditions: no order, no steps. */
  function treeView(P, t, self) {
    var w = h('div', { class: 'ct' });
    if (t.of === 'body' && t.params && t.params.length) {
      var pr = h('p', { class: 'vnote' }, '引数: ');
      t.params.forEach(function (p, i) { if (i) add(pr, '、'); add(pr, h('code', null, binderText(p) + ' : ', segs(P, p[2], self))); });
      w.appendChild(pr);
    }
    w.appendChild(h('ul', null, node(t.tree)));
    w.appendChild(h('p', { class: 'vnote' }, '「かつ」「または」は条件の組合せで、順序や手順を表さない。葉は Lean の表記のまま。' +
      (t.agrees === true ? ' 形は形式仕様の構造（Catalog.ofTm）の輪郭と一致することを生成時に照合済み。' : t.agrees === false ? ' 形式仕様の構造との照合は一致しなかった（命題そのものを参照）。' : '')));
    return w;
    function op(text) { return h('span', { class: 'opn' }, text); }
    function kids(xs) { return h('ul', null, xs.map(node)); }
    function node(n) {
      var li = h('li'), xs, cur;
      switch (n.k) {
        case 'all':
          xs = []; cur = n;
          while (cur.k === 'all') { xs.push(cur); cur = cur.c[0]; }
          add(li, op('すべての'));
          xs.forEach(function (a, i) { add(li, i ? '、' : ' '); add(li, h('code', null, binderText([a.var, a.bk]) + ' : ', segs(P, a.type, self))); });
          add(li, ' について'); li.appendChild(kids([cur])); break;
        case 'ex':
          add(li, op('ある')); add(li, ' '); add(li, h('code', null, n.var + ' : ', segs(P, n.type, self))); add(li, ' が存在して');
          li.appendChild(kids(n.c)); break;
        case 'imp':
          xs = []; cur = n;
          while (cur.k === 'imp') { xs.push(cur.c[0]); cur = cur.c[1]; }
          add(li, op('前提')); add(li, xs.length > 1 ? '（すべて）' : ''); li.appendChild(kids(xs));
          add(li, op('ならば')); li.appendChild(kids([cur])); break;
        case 'and': case 'or':
          xs = []; cur = n;
          while (cur.k === n.k) { xs.push(cur.c[0]); cur = cur.c[1]; }
          xs.push(cur);
          add(li, op(n.k === 'and' ? 'すべて成り立つ（かつ）' : 'どれかが成り立つ（または）')); li.appendChild(kids(xs)); break;
        case 'not': add(li, op('成り立たない（否定）')); li.appendChild(kids(n.c)); break;
        case 'iff': add(li, op('一方が成り立つのは、他方が成り立つとき、そのときに限る')); li.appendChild(kids(n.c)); break;
        default:
          add(li, h('code', null, segs(P, n.text, self)));
          var e = n.head && P.index.get(n.head);
          if (e && e[2] === 0 && (e[4] & 1) && e[3] !== 'theorem' && n.head !== self) {
            var holder = h('div'), btn = h('button', { class: 'lk', type: 'button' }, ' 定義を開く');
            btn.addEventListener('click', function () {
              if (holder.firstChild) { holder.textContent = ''; btn.textContent = ' 定義を開く'; return; }
              btn.textContent = ' 定義を閉じる';
              decl(P, n.head).then(function (x) {
                if (!x || !x.views || !x.views.tree) return;
                holder.appendChild(h('div', { class: 'sub' }, h('div', { class: 'vnote' }, link(declRoute(P, x.name), null, x.name)), treeView(P, x.views.tree, x.name)));
              });
            });
            add(li, btn); li.appendChild(holder);
          }
      }
      return li;
    }
  }

  var NOTABLE = { 'not-finite': '引数の型が有限の型ではない', 'too-many': '入力の組合せが上限を超える', 'no-value': '結果を値として評価できない',
    internal: '検査に通らなかった' };
  function tableView(P, d) {
    var t = d.views.table, w = h('div', { class: 'dg' }), full = !t.folded;
    var one = t.columns.length === 1;
    w.appendChild(h('div', { class: 'dh' }, (one ? '対応表 ' : '決定表 '), h('code', null, link(declRoute(P, d.name), null, d.name))));
    var body = h('div', { class: 'db' }), foot = h('div', { class: 'df' });
    w.appendChild(body); w.appendChild(foot);
    function draw() {
      body.textContent = '';
      var rows = full ? t.rows : t.folded, n = t.columns.length;
      var tb = h('table', { class: 'dt' }, h('tr', null, t.columns.map(function (c) { return h('th', null, c); }), h('th', { class: 'res' }, t.result)));
      rows.forEach(function (r) {
        var tr = h('tr');
        for (var i = 0; i < n; i++) tr.appendChild(r[i] === null ? h('td', { class: 'any' }, 'どれでも') : h('td', null, r[i] === '' ? '—' : r[i]));
        tr.appendChild(h('td', { class: 'res' }, r[n]));
        tb.appendChild(tr);
      });
      body.appendChild(tb);
      foot.textContent = '';
      add(foot, '入力 ' + t.inputs + ' 通りのすべてについて、Lean の定義を評価した値。入力に漏れが無いことと各行の値は、生成時に Lean のカーネルが検査した。');
      if (t.folded) {
        add(foot, full ? ' 全行を表示中。' : ' 結果が変わらない列を「どれでも」にまとめた ' + t.folded.length + ' 行（全行と同じ判定になることを検査済み）。');
        var b = h('button', { class: 'lk', type: 'button' }, full ? 'まとめた表に戻す' : '全 ' + t.inputs + ' 行を表示');
        b.addEventListener('click', function () { full = !full; draw(); });
        add(foot, ' '); foot.appendChild(b);
      }
      add(foot, ' 「—」はその入力に無い項目。');
    }
    draw();
    return w;
  }
  function fieldsView(P, d) {
    var f = d.views.fields, w = h('div', { class: 'dg' });
    w.appendChild(h('div', { class: 'dh' }, f.structure ? 'データ構造（項目） ' : 'データ構造（とりうる形） ', h('code', null, link(declRoute(P, d.name), null, d.name))));
    var tb = h('table', { class: 'dt' });
    if (f.structure) {
      tb.appendChild(h('tr', null, h('th', null, '項目'), h('th', null, '型')));
      f.constructors[0].fields.forEach(function (x) { tb.appendChild(h('tr', null, h('td', null, x[0]), h('td', null, segs(P, x[1], d.name)))); });
    } else {
      tb.appendChild(h('tr', null, h('th', null, '形'), h('th', null, '持つ値')));
      f.constructors.forEach(function (c) {
        var td = h('td');
        if (!c.fields.length) add(td, h('span', { class: 'none' }, 'なし'));
        c.fields.forEach(function (x, i) { if (i) add(td, '、 '); add(td, x[0] + ' : '); add(td, segs(P, x[1], d.name)); });
        tb.appendChild(h('tr', null, h('td', null, c.short), td));
      });
    }
    w.appendChild(h('div', { class: 'db' }, tb));
    w.appendChild(h('div', { class: 'df' }, '型の定義から取り出した項目。矢印や流れは描かない。'));
    return w;
  }

  /* ---------- text difference ---------- */
  var diffMode = 'split';
  function diffTable(rows, oldText, newText) {
    var a = String(oldText).split('\n'), b = String(newText).split('\n'), w = h('div');
    var bar = h('div', { class: 'dbar' }), holder = h('div', { class: 'dfile' });
    var changes = [];
    function pieces(td, ps, tag) { ps.forEach(function (p) { add(td, p[0] ? h(tag, null, p[1]) : p[1]); }); }
    function draw() {
      bar.textContent = ''; holder.textContent = ''; changes = [];
      ['split', 'unified'].forEach(function (m) {
        var bt = h('button', { type: 'button', class: diffMode === m ? 'on' : null }, m === 'split' ? '左右に並べる' : '1 列にまとめる');
        bt.addEventListener('click', function () { diffMode = m; draw(); });
        bar.appendChild(bt);
      });
      var prev = h('button', { type: 'button' }, '前の変更'), next = h('button', { type: 'button' }, '次の変更'), at = -1;
      function go(dv) { if (!changes.length) return; at = (at + dv + changes.length) % changes.length; changes[at].scrollIntoView({ block: 'center' }); }
      prev.addEventListener('click', function () { go(-1); }); next.addEventListener('click', function () { go(1); });
      bar.appendChild(prev); bar.appendChild(next);
      var tb = h('table', { class: 'd' }), i = 0, lastChanged = false;
      function tr(cls) { var r = h('tr', { class: cls || null }); tb.appendChild(r); return r; }
      function mark(r, changed) { if (changed && !lastChanged) changes.push(r); lastChanged = changed; }
      function same(r0) {
        var r = tr(); mark(r, false);
        if (diffMode === 'split') { add(r, [h('td', { class: 'ln' }, r0[1]), h('td', null, a[r0[1] - 1]), h('td', { class: 'ln' }, r0[2]), h('td', null, b[r0[2] - 1])]); }
        else add(r, [h('td', { class: 'ln' }, r0[1]), h('td', { class: 'ln' }, r0[2]), h('td', { class: 'sg' }, ''), h('td', null, b[r0[2] - 1])]);
      }
      while (i < rows.length) {
        var r0 = rows[i];
        if (r0[0] === '=') {
          var j = i; while (j < rows.length && rows[j][0] === '=') j++;
          var run = rows.slice(i, j), keepHead = i === 0 ? 0 : 3, keepTail = j === rows.length ? 0 : 3;
          if (run.length > keepHead + keepTail + 2) {
            run.slice(0, keepHead).forEach(same);
            (function (hidden) {
              var f = tr('fold'), td = h('td', { colspan: 4 }, '変更のない ' + hidden.length + ' 行を表示');
              f.appendChild(td); lastChanged = false;
              f.addEventListener('click', function () {
                var frag = [], save = tb; tb = { appendChild: function (x) { frag.push(x); } };
                hidden.forEach(same); tb = save;
                frag.forEach(function (x) { tb.insertBefore(x, f); }); tb.removeChild(f);
              });
            })(run.slice(keepHead, run.length - keepTail));
            run.slice(run.length - keepTail).forEach(same);
          } else run.forEach(same);
          i = j; continue;
        }
        var r;
        if (diffMode === 'split') {
          r = tr(); mark(r, true);
          if (r0[0] === '-') add(r, [h('td', { class: 'ln' }, r0[1]), h('td', { class: 'r' }, a[r0[1] - 1]), h('td', { class: 'ln' }, ''), h('td', { class: 'e' }, '')]);
          else if (r0[0] === '+') add(r, [h('td', { class: 'ln' }, ''), h('td', { class: 'e' }, ''), h('td', { class: 'ln' }, r0[2]), h('td', { class: 'a' }, b[r0[2] - 1])]);
          else { var o = h('td', { class: 'r' }), n = h('td', { class: 'a' }); pieces(o, r0[3], 'del'); pieces(n, r0[4], 'ins');
            add(r, [h('td', { class: 'ln' }, r0[1]), o, h('td', { class: 'ln' }, r0[2]), n]); }
        } else {
          if (r0[0] !== '+') { r = tr('r'); mark(r, true); var o2 = h('td'); if (r0[0] === '~') pieces(o2, r0[3], 'del'); else add(o2, a[r0[1] - 1]);
            add(r, [h('td', { class: 'ln' }, r0[1]), h('td', { class: 'ln' }, ''), h('td', { class: 'sg' }, '−'), o2]); }
          if (r0[0] !== '-') { r = tr('a'); mark(r, true); var n2 = h('td'); if (r0[0] === '~') pieces(n2, r0[4], 'ins'); else add(n2, b[r0[2] - 1]);
            add(r, [h('td', { class: 'ln' }, ''), h('td', { class: 'ln' }, r0[2]), h('td', { class: 'sg' }, '＋'), n2]); }
        }
        i++;
      }
      holder.appendChild(h('div', { class: 'fh' }, diffMode === 'split' ? '左: 比較対象（旧）　右: 現在（新）' : '− 比較対象（旧）　＋ 現在（新）'));
      holder.appendChild(tb);
    }
    draw();
    w.appendChild(bar); w.appendChild(holder);
    return w;
  }

  var MARK = { added: '追加', removed: '削除', changed: '変更', affected: '影響の可能性', unconfirmed: '影響未確認' };
  var MARKCLS = { added: 'ad', removed: 'rm', changed: 'ch', affected: 'af', unconfirmed: 'af' };
  var ITEMKIND = { title: '題名', category: '区分', texts: '目的・対象の文', attributes: '属性', notes: '適用範囲・制約などの文', guarantees: '満たすべき条件の構成', statements: '挙げている命題' };
  var DECLKIND = { kind: '宣言の種類', body: '本体の有無', signature: '型', variables: '変数', premises: '前提', conclusion: '結論',
    'conclusion-unconfirmed': '結論（比較未確認: 変数の対応を確定できない）', arrangement: '変数と前提の並び', members: '構成子' };
  function markSpan(m) { return m ? h('span', { class: 'kind ' + MARKCLS[m] }, MARK[m]) : null; }

  /* ---------- frame ---------- */
  var app = document.getElementById('app');
  function frame(P, here, page, wide) {
    document.title = (P ? P.cat.project.title + ' — ' : '') + 'Flowtract';
    var top = h('div', { class: 'top' }, link(route(), 'name', 'Flowtract'));
    if (P) top.appendChild(h('div', { class: 'proj' }, h('b', null, P.cat.project.title), link(route(), null, 'プロジェクト一覧')));
    var fr = h('div', { class: 'frame' });
    if (P) fr.appendChild(side(P, here));
    var main = h('div', { class: 'main' }, h('div', { class: 'page' + (wide ? ' wide' : '') }, page));
    fr.appendChild(main);
    app.textContent = ''; app.appendChild(top); app.appendChild(fr);
    main.scrollTop = 0;
  }
  function side(P, here) {
    var s = h('nav', { class: 'side' });
    function item(r, text, key, n) { var a = link(r, here === key ? 'on' : null, text); if (n != null) a.appendChild(h('span', { class: 'n' }, n)); return a; }
    s.appendChild(item(route('p', P.id), '概要', 'home'));
    if (P.cat.goals.length) {
      s.appendChild(item(route('p', P.id, 'goals'), '目的と目標', 'goals'));
      var roots = P.cat.goals.filter(function (g) { return g.parent === ''; }), sub = h('div', { class: 'sub' });
      P.cat.goals.filter(function (g) { return roots.some(function (r) { return r.id === g.parent; }); }).forEach(function (g) {
        sub.appendChild(item(route('p', P.id, 'goal', g.id), g.title, 'goal:' + g.id));
      });
      s.appendChild(sub);
    }
    s.appendChild(item(route('p', P.id, 'reqs'), '要件', 'reqs', P.items.length));
    var sub2 = h('div', { class: 'sub' });
    P.cat.project.groups.forEach(function (g) {
      var n = P.items.filter(function (r) { return r.item.group === g[0]; }).length;
      sub2.appendChild(item(route('p', P.id, 'reqs', g[0]), g[1], 'reqs:' + g[0], n));
    });
    s.appendChild(sub2);
    if (P.cat.targets.length) s.appendChild(item(route('p', P.id, 'targets'), '検証対象', 'targets', P.cat.targets.length));
    if (P.diff) {
      s.appendChild(h('hr'));
      s.appendChild(item(route('p', P.id, 'diff'), '比較対象との差分', 'diff'));
    }
    s.appendChild(h('hr'));
    s.appendChild(item(route('p', P.id, 'ref'), '定義と定理（技術資料）', 'ref'));
    s.appendChild(item(route('p', P.id, 'about'), 'このカタログの読み方', 'about'));
    return s;
  }
  function crumb(P) {
    var c = h('div', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title));
    for (var i = 1; i < arguments.length; i++) { add(c, ' › '); add(c, arguments[i]); }
    return c;
  }

  /* ---------- views ---------- */
  function vProjects() {
    return load('projects.json').then(function (pl) {
      var page = [h('h1', null, '要件カタログ'), h('p', { class: 'lead' }, '形式仕様（Lean）に書かれた要件を、目的から命題・定義までたどって読むためのカタログ。ここに表示されるのは仕様に書かれた内容であり、要件の妥当性や網羅性の判断は読む人が行う。')];
      var list = h('div', { class: 'plist' });
      pl.projects.forEach(function (p) {
        var a = link(route('p', p.id), 'prow');
        a.appendChild(h('div', null, h('h3', null, p.title || p.id), h('div', null, p.about || none())));
        a.appendChild(h('dl', null, h('dt', null, '要件'), h('dd', null, p.requirements + ' 件'),
          h('dt', null, '目的・目標'), h('dd', null, p.goals ? p.goals + ' 件' : '書かれていない'),
          h('dt', null, '検証対象'), h('dd', null, p.targets ? p.targets + ' 件' : 'なし'),
          h('dt', null, '比較対象'), h('dd', null, p.compared ? 'あり（差分を表示）' : 'なし')));
        list.appendChild(a);
      });
      page.push(list);
      frame(null, null, page);
    });
  }

  function reqRow(P, r) {
    var it = r.item, a = link(itemRoute(P, it), 'rq');
    add(a, [h('small', null, it.id), h('span', null, it.title || none('題名なし')), h('span', { class: 'st' }, markSpan(P.mark.get(keyOf(it))))]);
    return a;
  }
  function goalChildren(P, id) { return P.cat.goals.filter(function (g) { return g.parent === id; }); }
  function goalReqs(P, id) { return (P.goalItems.get(id) || []).map(function (k) { return P.byKey.get(k.join('\u0000')); }).filter(Boolean); }
  function reqCountUnder(P, id) {
    var seen = {}, n = 0;
    (function walk(g) { goalReqs(P, g).forEach(function (r) { var k = keyOf(r.item); if (!seen[k]) { seen[k] = 1; n++; } }); goalChildren(P, g).forEach(function (c) { walk(c.id); }); })(id);
    return n;
  }
  function goalGrid(P, parent, on) {
    var g = h('div', { class: 'goals' });
    goalChildren(P, parent).forEach(function (x) {
      g.appendChild(link(route('p', P.id, 'goal', x.id), x.id === on ? 'on' : null,
        h('div', { class: 'k' }, x.id), h('div', { class: 'tt' }, x.title), h('div', { class: 'c' }, '要件 ' + reqCountUnder(P, x.id) + ' 件')));
    });
    return g;
  }
  var PROBLEM = { 'duplicate-item': '同じ識別子の要件が複数ある', 'duplicate-target': '同じ名前の検証対象が複数ある', 'duplicate-goal': '同じ識別子の目標が複数ある',
    'missing-parent': '親の目標が無い', 'not-rooted': '根までたどれない（循環の可能性）', 'missing-requirement': '目標が挙げる要件が無い',
    'ambiguous-requirement': '目標が挙げる要件が一意に決まらない', 'unknown-target': '目標が挙げる検証対象が無い' };
  function structureNotes(P) {
    var out = [], c = P.cat;
    if (c.outline.length) {
      out.push(h('h3', null, '構造上の問題'));
      out.push(h('ul', { class: 'plain' }, c.outline.map(function (p) {
        return h('li', null, (PROBLEM[p.kind] || p.kind) + ': ' + [p.goal, p.parent, p.target, p.id, p.ref && p.ref.join(' ')].filter(Boolean).join(' / '));
      })));
    }
    var reqs = c.unlinked.filter(function (k) { return k[0] === (c.project.groups[0] || [''])[0]; });
    var other = c.unlinked.length - reqs.length;
    if (c.goals.length) {
      out.push(h('h3', null, '目的に結びついていない要件'));
      if (!c.unlinked.length) out.push(h('p', null, none('なし')));
      else {
        out.push(h('div', null, reqs.map(function (k) { var r = P.byKey.get(k.join('\u0000')); return r ? reqRow(P, r) : null; })));
        if (other) out.push(h('p', { class: 'meta' }, 'ほかに、' + c.project.groups.slice(1).map(function (g) { return g[1]; }).join('、') + ' の ' + other + ' 件は、どの目標からも挙げられていない。'));
      }
      out.push(h('h3', null, '要件が挙がっていない目標'));
      out.push(c.bareGoals.length ? h('ul', { class: 'plain' }, c.bareGoals.map(function (id) { var g = P.goals.get(id); return h('li', null, link(route('p', P.id, 'goal', g.parent || id), null, id + ' ' + (g ? g.title : ''))); })) : h('p', null, none('なし')));
    }
    return out;
  }
  function vHome(P) {
    var c = P.cat, page = [h('h1', null, c.project.title), h('p', { class: 'lead' }, c.project.about || none())];
    var roots = c.goals.filter(function (g) { return g.parent === ''; });
    if (!roots.length) page.push(h('p', { class: 'note' }, 'このプロジェクトには、目的と目標が書かれていない。'));
    roots.forEach(function (r) {
      page.push(h('div', { class: 'purpose' }, h('div', { class: 'meta' }, '目的'), h('div', { class: 't' }, r.title), r.about ? h('p', null, r.about) : null));
      page.push(goalGrid(P, r.id));
    });
    page.push(h('div', { class: 'facts' },
      c.project.groups.map(function (g) { return h('div', null, h('b', null, P.items.filter(function (r) { return r.item.group === g[0]; }).length), h('span', null, g[1])); }),
      c.targets.length ? h('div', null, h('b', null, c.targets.length), h('span', null, '検証対象')) : null));
    page.push(h('p', { class: 'note' }, '件数は、書かれている要件の数である。目標に要件が挙がっていること、命題が証明されていることは、目標の達成も、要件に不足が無いことも意味しない。それは読む人が判断する。'));
    if (P.diff) page.push(h('p', null, link(route('p', P.id, 'diff'), null, '比較対象との差分を見る')));
    page = page.concat(structureNotes(P));
    if (c.diagnostics.length) {
      page.push(h('h3', null, '表示できなかったもの・確認できなかったもの'));
      page.push(h('ul', { class: 'plain' }, c.diagnostics.map(function (d) { return h('li', null, [d.kind, d.what, d.subject, d.name, d.detail].filter(Boolean).join(' / ')); })));
    }
    frame(P, 'home', page);
  }
  function vGoals(P, gid) {
    var top = gid ? P.goals.get(gid) : null;
    if (gid && !top) return vError(P, '目標 ' + gid + ' はこのプロジェクトに無い。');
    var page = [];
    if (!top) {
      page.push(crumb(P, '目的と目標'), h('h1', null, '目的と目標'));
      page.push(h('p', { class: 'lead' }, '目的から目標、要件へとたどる。「〜のために」の関係であり、定義の依存関係やデータの流れではない。'));
      P.cat.goals.filter(function (g) { return g.parent === ''; }).forEach(function (r) {
        page.push(h('div', { class: 'purpose' }, h('div', { class: 't' }, r.title), r.about ? h('p', null, r.about) : null));
        page.push(goalGrid(P, r.id));
      });
      page = page.concat(structureNotes(P));
      return frame(P, 'goals', page);
    }
    var parent = P.goals.get(top.parent);
    page.push(crumb(P, link(route('p', P.id, 'goals'), null, '目的と目標'), parent && parent.parent !== '' ? link(route('p', P.id, 'goal', parent.id), null, parent.id) : null, top.id));
    page.push(h('h1', null, top.title));
    if (top.about) page.push(h('p', { class: 'lead' }, top.about));
    var means = h('div', { class: 'means' });
    function block(g, title) {
      var rs = goalReqs(P, g.id), m = h('div', { class: 'mean' + (rs.length ? '' : ' empty') });
      m.appendChild(h('div', { class: 'mt' }, title, g.about && g !== top ? h('div', { class: 'meta' }, g.about) : null));
      m.appendChild(h('div', null, rs.length ? rs.map(function (r) { return reqRow(P, r); }) : none('この目標には要件が挙がっていない')));
      return m;
    }
    if (goalReqs(P, top.id).length || !goalChildren(P, top.id).length) means.appendChild(block(top, 'この目標に直接挙がっている要件'));
    goalChildren(P, top.id).forEach(function (g) {
      means.appendChild(block(g, [h('small', { class: 'meta' }, g.id + ' '), goalChildren(P, g.id).length ? link(route('p', P.id, 'goal', g.id), null, g.title) : g.title]));
    });
    page.push(means);
    page.push(h('p', { class: 'note' }, '要件が挙がっていることは、この目標が達成されていることを意味しない。足りない要件が無いかは、読む人が判断する。'));
    frame(P, 'goal:' + (parent && parent.parent === '' ? top.id : (parent ? parent.id : top.id)), page);
  }
  function attrCells(P, it) {
    return Promise.all(it.attributes.map(function (a) { return Promise.all([label(P, a[0]), label(P, a[1])]); }));
  }
  function vReqs(P, group, onlyChanged) {
    var groups = P.cat.project.groups.filter(function (g) { return !group || g[0] === group; });
    if (group && !groups.length) return vError(P, '要件の区分 ' + group + ' はこのプロジェクトに無い。');
    var page = [crumb(P, '要件'), h('h1', null, group ? groups[0][1] : '要件')];
    if (P.diff) {
      var base = group ? ['p', P.id, 'reqs', group] : ['p', P.id, 'reqs', '*'];
      page.push(h('div', { class: 'dbar' }, link(route.apply(null, base), null, onlyChanged ? 'すべて表示' : null),
        link(route.apply(null, base.concat(['changed'])), null, onlyChanged ? null : '差分のあるものだけ表示')));
    }
    var names = [];
    P.items.forEach(function (r) { r.item.attributes.forEach(function (a) { if (names.indexOf(a[0]) < 0) names.push(a[0]); }); });
    return Promise.all(names.map(function (n) { return label(P, n); })).then(function (heads) {
      var vals = [];
      P.items.forEach(function (r) { r.item.attributes.forEach(function (a) { if (vals.indexOf(a[1]) < 0) vals.push(a[1]); }); });
      return Promise.all(vals.map(function (n) { return label(P, n); })).then(function (vl) {
        var vmap = {}; vals.forEach(function (v, i) { vmap[v] = vl[i]; });
        groups.forEach(function (g) {
          var rows = P.items.filter(function (r) { return r.item.group === g[0] && (!onlyChanged || P.mark.get(keyOf(r.item))); });
          if (!group) page.push(h('h2', null, g[1]));
          if (!rows.length) { page.push(h('p', null, none(onlyChanged ? '差分のある要件はない' : 'なし'))); return; }
          var tb = h('table', { class: 't' }, h('tr', null, h('th', null, '識別子'), h('th', null, '要件'), heads.map(function (x) { return h('th', null, x); }), P.diff ? h('th', null, '差分') : null));
          var lastT = null, lastC = null;
          rows.forEach(function (r) {
            var it = r.item;
            if (it.target !== lastT && it.target !== '') { lastT = it.target; lastC = null; tb.appendChild(h('tr', { class: 'catrow' }, h('td', { colspan: 3 + heads.length }, '検証対象 ' + it.target))); }
            if (it.category !== lastC && it.category !== '') { lastC = it.category; tb.appendChild(h('tr', { class: 'catrow' }, h('td', { colspan: 3 + heads.length }, it.category))); }
            tb.appendChild(h('tr', null, h('td', { class: 'id' }, link(itemRoute(P, it), null, it.id)), h('td', null, link(itemRoute(P, it), null, it.title || '（題名なし）')),
              names.map(function (n) { var a = it.attributes.filter(function (x) { return x[0] === n; })[0]; return h('td', { class: 'meta' }, a ? vmap[a[1]] : ''); }),
              P.diff ? h('td', null, markSpan(P.mark.get(keyOf(it)))) : null));
          });
          page.push(tb);
        });
        frame(P, group ? 'reqs:' + group : 'reqs', page, true);
      });
    });
  }
  function vTargets(P) {
    var page = [crumb(P, '検証対象'), h('h1', null, '検証対象'), h('p', { class: 'lead' }, '要件が何についてのものか。最終的なテーブルやビューごとに要件を並べる。')];
    P.cat.targets.forEach(function (t) {
      page.push(h('h2', null, t.title || t.name));
      page.push(h('p', { class: 'meta' }, h('code', null, t.name), t.described ? '' : '（説明は書かれていない）'));
      if (t.about) page.push(h('p', null, t.about));
      var rs = P.items.filter(function (r) { return r.item.target === t.name; });
      page.push(h('div', null, rs.length ? rs.map(function (r) { return reqRow(P, r); }) : none('要件なし')));
    });
    var gen = P.items.filter(function (r) { return r.item.target === ''; });
    if (gen.length) { page.push(h('h2', null, '特定の対象を持たない要件')); page.push(h('div', null, gen.map(function (r) { return reqRow(P, r); }))); }
    if (P.cat.duplicateTargets.length) page.push(h('p', { class: 'note' }, '同じ名前の検証対象が複数ある: ' + P.cat.duplicateTargets.join('、')));
    frame(P, 'targets', page);
  }

  function goalPath(P, id) { var out = []; for (var g = P.goals.get(id), n = 0; g && n < 50; g = P.goals.get(g.parent), n++) out.unshift(g); return out; }
  function vReq(P, group, target, id, mode) {
    var k = [group, target === '~' ? '' : target, id], r = P.byKey.get(k.join('\u0000'));
    if (!r) return vError(P, '要件 ' + id + ' はこのプロジェクトに無い。');
    var it = r.item, mark = P.mark.get(keyOf(it));
    var stmtName = {}; r.statements.forEach(function (s) { stmtName[s.digest] = s; });
    var all = r.statements.filter(function (s) { return s.name; }).map(function (s) { return s.name; });
    return Promise.all([Promise.all(all.map(function (n) { return decl(P, n); })), attrCells(P, it),
      Promise.all(it.notes.map(function (n) { return label(P, n[0]); }))]).then(function (res) {
      var decls = {}; res[0].forEach(function (d) { if (d) decls[d.name] = d; });
      var page = [crumb(P, link(route('p', P.id, 'reqs', it.group), null, P.groupTitle.get(it.group) || it.group), it.category || null, it.id)];
      page.push(h('h1', null, h('span', { class: 'meta' }, it.id + '　'), it.title || none('題名が書かれていない')));
      if (mark) {
        page.push(h('div', { class: 'tabs' }, link(itemRoute(P, it), mode ? null : 'on', '要件'), link(itemRoute(P, it) + '/diff', mode ? 'on' : null, '差分（' + MARK[mark] + '）')));
        if (mode) { page.push(reqDiff(P, r, decls)); return frame(P, 'reqs:' + it.group, page, true); }
      }
      var toc = h('div', { class: 'toc' }, h('b', null, 'このページ'));
      function sec(n, title) { var e = h('h2', { id: 's' + n }, title); toc.appendChild(h('a', { href: '#', onclick: function (ev) { ev.preventDefault(); e.scrollIntoView(); } }, title)); return e; }
      var body = h('div');
      body.appendChild(sec(2, '目的'));
      body.appendChild(it.purpose ? h('p', { class: 'lead' }, it.purpose) : h('p', null, none()));
      body.appendChild(sec(3, '対象'));
      body.appendChild(it.subject ? h('p', null, it.subject) : h('p', null, none()));
      if (it.target) body.appendChild(h('p', null, '検証対象: ', h('code', null, it.target)));
      body.appendChild(sec(4, '満たすべき条件'));
      body.appendChild(h('p', { class: 'meta' }, '要件として述べられている条件と、それを表す Lean の命題。条件が書かれていることは、それが成り立つと確かめられたことではない（→ 検証結果）。説明文は著者が書いたもので、命題と同じ意味かどうかは機械的には確かめていない。'));
      var direct = {};
      if (!it.parts.length) body.appendChild(h('p', { class: 'note' }, 'この要件は、要件を直接述べる命題と補助的な定理とを区別して書かれていない。挙げられている命題は「技術的詳細」にある。'));
      it.parts.forEach(function (p, i) {
        var g = h('div', { class: 'g' }, h('div', { class: 'no' }, i + 1), h('h3', null, p.title), p.about ? h('p', { class: 'say' }, p.about) : null);
        p.statements.forEach(function (dg) {
          var s = stmtName[dg];
          direct[dg] = 1;
          if (s && s.name && decls[s.name]) g.appendChild(propBox(P, decls[s.name]));
          else g.appendChild(h('p', { class: 'state w' }, '命題を表示できない（カタログに無い）: ' + (s && s.name || dg)));
        });
        body.appendChild(g);
      });
      body.appendChild(sec(5, '適用範囲と制約'));
      if (!it.notes.length) body.appendChild(h('p', null, none()));
      it.notes.forEach(function (n, i) {
        body.appendChild(h('h3', null, res[2][i]));
        body.appendChild(n[1].length ? h('ul', { class: 'plain' }, n[1].map(function (t) { return h('li', null, t); })) : h('p', null, none()));
      });
      body.appendChild(sec(6, '関連する目的・目標'));
      var gs = P.cat.goals.filter(function (g) { return (P.goalItems.get(g.id) || []).some(function (x) { return x.join('\u0000') === keyOf(it); }); });
      if (!P.cat.goals.length) body.appendChild(h('p', null, none('このプロジェクトには目的と目標が書かれていない')));
      else if (!gs.length) body.appendChild(h('p', { class: 'state w' }, 'この要件は、どの目標からも挙げられていない。'));
      gs.forEach(function (g) {
        var p = h('p');
        goalPath(P, g.id).forEach(function (x, i) { if (i) add(p, ' › '); add(p, x.parent === '' ? x.title : link(route('p', P.id, 'goal', x.id), null, x.id + ' ' + x.title)); });
        body.appendChild(p);
      });
      body.appendChild(sec(7, '検証結果'));
      var thm = all.filter(function (n) { return decls[n] && decls[n].kind === 'theorem'; }).length;
      body.appendChild(h('ul', { class: 'plain' },
        h('li', null, 'この要件が挙げる命題 ' + all.length + ' 件のうち ' + thm + ' 件は、Lean の環境にある定理である（コンパイルの際に Lean が証明を検査している）。' + (all.length - thm ? '残り ' + (all.length - thm) + ' 件は定理ではない。' : '')),
        h('li', null, '保管された検証報告（実装に対する証明結果、データ検査の結果）: このカタログには読み込まれていない（未実施として扱う）。'),
        r.statements.some(function (s) { return !s.available; }) ? h('li', { class: 'state w' }, '一部の命題はカタログに無く、表示できない。') : null));
      body.appendChild(h('p', { class: 'meta' }, '定理であることは、その命題が形式仕様の定義から導かれることを意味する。命題が要件を正しく表していること、要件が妥当であることは意味しない。'));
      body.appendChild(sec(8, '技術的詳細'));
      var sup = r.statements.filter(function (s) { return !direct[s.digest]; });
      var d1 = h('details', { class: 'tech' }, h('summary', null, (it.parts.length ? '補助的な定理・関連する定理 ' : '挙げられている命題 ') + sup.length + ' 件'));
      sup.forEach(function (s) {
        if (s.name && decls[s.name]) d1.appendChild(propBox(P, decls[s.name], { bare: false }));
        else d1.appendChild(h('p', { class: 'state w' }, '表示できない: ' + (s.name || s.digest)));
      });
      body.appendChild(d1);
      var d2 = h('details', { class: 'tech' }, h('summary', null, '属性と識別子'));
      var kv = h('dl', { class: 'kv' });
      res[1].forEach(function (a) { add(kv, [h('dt', null, a[0]), h('dd', null, a[1])]); });
      r.statements.forEach(function (s) { add(kv, [h('dt', null, s.name ? short(s.name) : '命題'), h('dd', null, h('code', null, s.digest))]); });
      d2.appendChild(kv); body.appendChild(d2);
      var d3 = h('details', { class: 'tech' }, h('summary', null, '命題が依存する定義・定理（推移的）')), filled = false;
      d3.addEventListener('toggle', function () {
        if (!d3.open || filled) return; filled = true;
        load(P.base + 'closure.json').then(function (cl) {
          r.statements.forEach(function (s) {
            var c = cl[s.digest];
            d3.appendChild(h('h3', null, s.name || s.digest));
            if (!c) { d3.appendChild(h('p', { class: 'state w' }, '依存の情報が無い（依存なしではない）。')); return; }
            var own = c.filter(function (x) { return typeof x === 'number' && P.cat.index[x][2] === 0; });
            d3.appendChild(h('p', { class: 'meta' }, '全 ' + c.length + ' 件。うち、このプロジェクトで人が書いた宣言 ' + own.length + ' 件:'));
            d3.appendChild(h('ul', { class: 'names' }, own.map(function (x) { var n = P.cat.index[x][0]; return h('li', null, link(declRoute(P, n), null, n)); })));
          });
        });
      });
      body.appendChild(d3);
      page.push(h('div', { class: 'two' }, body, toc));
      frame(P, 'reqs:' + it.group, page, true);
    });
  }

  function causeList(P, causes) {
    return h('ul', { class: 'plain' }, causes.map(function (c) {
      var li = h('li', null, markSpan(c.change), ' ', h('code', null, P.index.has(c.name) ? link(declRoute(P, c.name), null, c.name) : c.name));
      if (c.path.length > 1) li.appendChild(h('div', { class: 'path' }, '参照の経路: ' + c.path.join(' → ')));
      else if (!c.path.length) li.appendChild(h('div', { class: 'meta' }, '参照の経路は確認できなかった。'));
      return li;
    }));
  }
  function declDiff(P, name) {
    var w = h('div'), o = P.oldDecl.get(name), kinds = P.declKinds.get(name), tc = P.textChange.get(name), m = P.declMark.get(name);
    if (kinds) w.appendChild(h('p', null, '構造の違い: ' + (kinds.length ? kinds.map(function (k) { return DECLKIND[k] || k; }).join('、') : '挙げられる違いは無い（内容の識別子は異なる）')));
    if (tc && !m) w.appendChild(h('p', { class: 'meta' }, '内容（型と本体）は同じで、' + (tc.spaceOnly ? '空白だけが違う。' : (tc.source ? '原文' : '') + (tc.source && tc.doc ? 'と' : '') + (tc.doc ? '説明文' : '') + 'が違う。')));
    return decl(P, name).then(function (n) {
      var rows = P.diff.text[name];
      if (rows && o && n && o.source != null && n.source != null) w.appendChild(diffTable(rows, o.source, n.source));
      else if (o && n && o.source === n.source) w.appendChild(h('p', { class: 'meta' }, '原文は同じである（参照している定義の内容が違う）。'));
      else if (o && o.source != null && !n) w.appendChild(h('pre', { class: 'src' }, o.source));
      else w.appendChild(h('p', { class: 'meta' }, '原文の差分は表示できない。'));
      return w;
    });
  }
  function reqDiff(P, r, decls) {
    var it = r.item, k = keyOf(it), df = P.diff.diff, w = h('div');
    w.appendChild(h('p', { class: 'note' }, 'ここに示すのは、書かれたものと構造の違いである。意味が変わったかどうか、同じままかどうかは、ここからは言えない。'));
    var ch = df.changed.filter(function (x) { return keyOf(x.new.item) === k; })[0];
    if (df.added.some(function (x) { return keyOf(x.item) === k; })) w.appendChild(h('p', null, markSpan('added'), ' この要件は比較対象には無い。'));
    if (ch) {
      w.appendChild(h('h2', null, '要件の記述の違い'));
      w.appendChild(h('p', null, '違いのある項目: ' + ch.kinds.map(function (x) { return ITEMKIND[x] || x; }).join('、')));
      var o = ch.old.item, n = ch.new.item;
      function pair(title, a, b) {
        if (a === b) return;
        w.appendChild(h('h3', null, title));
        w.appendChild(h('div', { class: 'twoside' }, h('div', { class: 'o' }, h('b', null, '比較対象（旧）'), a || none('なし')), h('div', { class: 'nw' }, h('b', null, '現在（新）'), b || none('なし'))));
      }
      pair('題名', o.title, n.title); pair('区分', o.category, n.category); pair('目的', o.purpose, n.purpose); pair('対象', o.subject, n.subject);
      function parts(x) { return x.parts.map(function (p, i) { return (i + 1) + '. ' + p.title + (p.about ? '\n   ' + p.about : ''); }).join('\n'); }
      if (parts(o) !== parts(n)) pair('満たすべき条件', parts(o), parts(n));
      function notes(x) { return x.notes.map(function (m) { return short(m[0]) + ':\n' + m[1].map(function (t) { return '  ・' + t; }).join('\n'); }).join('\n'); }
      if (notes(o) !== notes(n)) pair('適用範囲・制約など', notes(o), notes(n));
      var gone = ch.old.names.filter(function (x) { return ch.new.names.indexOf(x) < 0; }), came = ch.new.names.filter(function (x) { return ch.old.names.indexOf(x) < 0; });
      if (gone.length || came.length) {
        w.appendChild(h('h3', null, '挙げている命題'));
        w.appendChild(h('ul', { class: 'plain' }, gone.map(function (x) { return h('li', null, markSpan('removed'), ' ', h('code', null, x)); }), came.map(function (x) { return h('li', null, markSpan('added'), ' ', h('code', null, link(declRoute(P, x), null, x))); })));
      }
    }
    var own = r.statements.filter(function (s) { return s.name && (P.declMark.get(s.name) || P.textChange.get(s.name)); });
    if (own.length) {
      w.appendChild(h('h2', null, 'この要件の命題そのものの違い'));
      own.forEach(function (s) {
        w.appendChild(h('h3', null, markSpan(P.declMark.get(s.name) || 'changed'), ' ', h('code', null, link(declRoute(P, s.name), null, s.name))));
        var holder = h('div'); w.appendChild(holder);
        if (P.declMark.get(s.name) === 'added') holder.appendChild(h('p', { class: 'meta' }, '比較対象には無い命題。'));
        else declDiff(P, s.name).then(function (x) { holder.appendChild(x); });
      });
    }
    var af = df.affected.filter(function (x) { return x.key.join('\u0000') === k; })[0];
    if (af) {
      w.appendChild(h('h2', null, '影響の可能性: 参照している定義の違い'));
      w.appendChild(h('p', { class: 'meta' }, 'この要件の命題がたどって参照する宣言のうち、違いのあるもの。参照していることを示すだけで、この要件の意味が変わったことを示すものではない。'));
      w.appendChild(causeList(P, af.causes));
    }
    if (df.unconfirmed.some(function (x) { return x.join('\u0000') === k; })) w.appendChild(h('p', { class: 'state w' }, '依存の情報が得られないため、影響の有無を確認できない（影響なしではない）。'));
    return w;
  }
  function vDiff(P) {
    if (!P.diff) return vError(P, 'このプロジェクトのカタログは、比較対象を指定せずに作られている。');
    var df = P.diff.diff, dc = P.diff.declChanges;
    var page = [crumb(P, '比較対象との差分'), h('h1', null, '比較対象との差分')];
    page.push(h('p', { class: 'lead' }, 'カタログを作るときに指定された比較対象と、現在の仕様との違い。'));
    page.push(h('p', { class: 'note' }, '示すのは、書かれたものと構造の違い、そして参照関係から見て影響しうる範囲である。違いがあることは意味が変わったことの証明ではなく、違いが見つからないことは意味が同じことの証明ではない。差分検証・等価性検証（証明による保存の確認）とは別のものである。'));
    function reqs(title, m, xs, extra) {
      page.push(h('h2', null, title + ' ' + xs.length + ' 件'));
      if (!xs.length) { page.push(h('p', null, none('なし'))); return; }
      xs.forEach(function (x) {
        var it = x.item, cur = P.byKey.get(keyOf(it));
        var row = h('div', { class: 'rq' }, h('small', null, it.id), cur && m !== 'removed' ? link(itemRoute(P, it) + (m === 'added' ? '' : '/diff'), null, it.title) : h('span', null, it.title), h('span', { class: 'st' }, extra ? extra(x) : ''));
        page.push(row);
      });
    }
    reqs('追加された要件', 'added', df.added);
    reqs('削除された要件', 'removed', df.removed);
    if (df.removed.length) page.push(h('p', { class: 'meta' }, '削除が正しいかどうかは、ここでは判断しない。'));
    reqs('記述または命題が変更された要件', 'changed', df.changed.map(function (c) { return { item: c.new.item, kinds: c.kinds }; }), function (x) { return x.kinds.map(function (q) { return ITEMKIND[q] || q; }).join('、'); });
    reqs('影響の可能性がある要件（自身は同じで、参照する定義が違う）', 'affected', df.affected.map(function (a) { var r = P.byKey.get(a.key.join('\u0000')); return { item: r ? r.item : { id: a.key[2], title: '', group: a.key[0], target: a.key[1] }, causes: a.causes }; }),
      function (x) { return '違いのある宣言 ' + x.causes.length + ' 件'; });
    reqs('影響を確認できない要件', 'unconfirmed', df.unconfirmed.map(function (k) { var r = P.byKey.get(k.join('\u0000')); return { item: r ? r.item : { id: k[2], title: '', group: k[0], target: k[1] } }; }));
    if (df.goalsAdded.length || df.goalsRemoved.length || df.links.length || df.targetsAdded.length || df.targetsRemoved.length) {
      page.push(h('h2', null, '目的・目標・検証対象の違い'));
      var ul = h('ul', { class: 'plain' });
      df.goalsAdded.forEach(function (g) { ul.appendChild(h('li', null, markSpan('added'), ' 目標 ' + g.id + ' ' + g.title)); });
      df.goalsRemoved.forEach(function (g) { ul.appendChild(h('li', null, markSpan('removed'), ' 目標 ' + g.id + ' ' + g.title)); });
      df.targetsAdded.forEach(function (t) { ul.appendChild(h('li', null, markSpan('added'), ' 検証対象 ' + t.name)); });
      df.targetsRemoved.forEach(function (t) { ul.appendChild(h('li', null, markSpan('removed'), ' 検証対象 ' + t.name)); });
      df.links.forEach(function (l) { ul.appendChild(h('li', null, markSpan('changed'), ' ' + l.key[2] + ' を挙げる目標: ' + (l.old.join('、') || 'なし') + ' → ' + (l.new.join('、') || 'なし'))); });
      page.push(ul);
    }
    page.push(h('h2', null, '定義・定理の違い'));
    function own(n) { var e = P.index.get(n); return e ? e[2] === 0 : (P.oldDecl.has(n) && !/\._|\.match_|\.eq_|\.rec$|\.casesOn$/.test(n)); }
    function declList(title, m, names) {
      var mine = names.filter(own), gen = names.length - mine.length;
      page.push(h('h3', null, title + ' ' + mine.length + ' 件'));
      if (mine.length) page.push(h('ul', { class: 'names' }, mine.map(function (n) { return h('li', null, P.index.has(n) ? link(declRoute(P, n), null, n) : n); })));
      if (gen) page.push(h('p', { class: 'meta' }, 'ほかに、これらから Lean が自動で作る宣言とライブラリの宣言 ' + gen + ' 件（各宣言のページの「生成された宣言」にある）。'));
    }
    declList('変更', 'changed', dc.changed); declList('追加', 'added', dc.added); declList('削除', 'removed', dc.removed);
    var textOnly = P.diff.textChanges.filter(function (t) { return !P.declMark.get(t.name); });
    if (textOnly.length) {
      page.push(h('h3', null, '内容は同じで、原文や説明文だけが違う宣言 ' + textOnly.length + ' 件'));
      page.push(h('ul', { class: 'names' }, textOnly.map(function (t) { return h('li', null, link(declRoute(P, t.name), null, t.name), t.spaceOnly ? '（空白のみ）' : ''); })));
    }
    frame(P, 'diff', page, true);
  }

  function vDecl(P, name) {
    return decl(P, name).then(function (d) {
      if (!d) {
        if (P.oldDecl && P.oldDecl.has(name)) {
          var o = P.oldDecl.get(name);
          return frame(P, 'ref', [crumb(P, '定義と定理'), h('h1', null, h('code', null, name)), h('p', null, markSpan('removed'), ' 比較対象にあり、現在は無い宣言。'), h('pre', { class: 'src' }, o.source || '')], true);
        }
        return vError(P, '宣言 ' + name + ' はこのカタログに無い。');
      }
      var e = P.index.get(name), mi = e[1], mod = mi >= 0 ? P.cat.modules[mi] : null;
      var page = [crumb(P, link(route('p', P.id, 'ref'), null, '定義と定理'), mod ? link(route('p', P.id, 'mod', String(mi)), null, mod.name) : 'ライブラリ', short(name))];
      page.push(h('h1', null, h('code', null, name)));
      page.push(h('p', { class: 'meta' }, kindWord(d.kind) + (d.external ? '・ライブラリの宣言' : '') + (d.parent ? '・Lean が自動で作った宣言（元: ' : ''), d.parent ? link(declRoute(P, d.parent), null, d.parent) : null, d.parent ? '）' : '',
        mod && d.lines ? '　' + mod.file + ' ' + d.lines[0] + '–' + d.lines[1] + ' 行' : ''));
      var m = P.declMark && (P.declMark.get(name) || (P.textChange.get(name) ? 'changed' : null));
      if (d.doc) { page.push(h('h2', null, '説明（著者が書いた文）')); page.push(md(P, d.doc)); }
      else if (!d.parent && !d.external) page.push(h('p', null, none('説明は書かれていない')));
      page.push(h('h2', null, d.kind === 'theorem' ? '命題' : '型'));
      if (d.pp && d.pp.signature) page.push(h('div', { class: 'sig' }, segs(P, d.pp.signature, name)));
      else page.push(h('p', { class: 'meta' }, '簡潔な表記は無い（原文と完全な形を参照）。'));
      if (d.kind === 'theorem' && d.pp && d.pp.statement) page.push(propBox(P, d, { bare: true }));
      var v = d.views;
      if (v && (v.tree || v.fields || v.table)) {
        page.push(h('h2', null, '図表（この宣言から機械的に取り出したもの）'));
        if (v.tree) { page.push(h('h3', null, v.tree.of === 'body' ? '条件の構造（定義の本体）' : '条件の構造')); page.push(treeView(P, v.tree, name)); }
        if (v.table && !v.table.none) page.push(tableView(P, d));
        if (v.table && v.table.none) page.push(h('p', { class: 'meta' }, '表は作っていない: ' + (NOTABLE[v.table.none] || v.table.none) + (v.table.detail ? '（' + v.table.detail + '）' : '') + '。'));
        if (v.fields) page.push(fieldsView(P, d));
      }
      if (m && m !== 'added') {
        page.push(h('h2', null, '比較対象との違い'));
        var holder = h('div'); page.push(holder);
        declDiff(P, name).then(function (x) { holder.appendChild(x); });
      } else if (m === 'added') page.push(h('p', null, markSpan('added'), ' 比較対象には無い宣言。'));
      page.push(h('h2', null, '原文'));
      page.push(d.source != null ? h('pre', { class: 'src' }, d.source) : h('p', null, none('原文は無い（自動で作られた宣言、またはライブラリ）')));
      page.push(h('h2', null, '技術的詳細'));
      var kv = h('dl', { class: 'kv' }, h('dt', null, '内容の識別子'), h('dd', null, h('code', null, d.digest)),
        h('dt', null, '依存する公理'), h('dd', null, d.axioms.length ? d.axioms.join('、') : 'なし'));
      if (d.attributes.length) add(kv, [h('dt', null, '属性'), h('dd', null, d.attributes.map(function (a) { return a.join(' '); }).join('、'))]);
      page.push(kv);
      function names(title, xs, note) {
        var dd = h('details', { class: 'tech' }, h('summary', null, title + ' ' + xs.length + ' 件'));
        if (note) dd.appendChild(h('p', { class: 'meta' }, note));
        dd.appendChild(h('ul', { class: 'names' }, xs.map(function (n) { return h('li', null, P.index.has(n) ? link(declRoute(P, n), null, n) : n); })));
        page.push(dd);
      }
      names('直接参照している宣言', d.references.map(function (r) { return r[0]; }), d.dependenciesAvailable ? null : '依存の情報が得られていない（依存なしではない）。');
      names('この宣言を参照している宣言', d.usedBy);
      if (d.members.length) names('構成子', d.members);
      if (d.generated.length) names('この宣言から Lean が自動で作った宣言', d.generated);
      var cf = h('details', { class: 'tech' }, h('summary', null, '完全な形（省略のない項）')), got = false;
      cf.addEventListener('toggle', function () {
        if (!cf.open || got) return; got = true;
        var show = function (f) {
          if (!f) { cf.appendChild(h('p', { class: 'meta' }, '完全な形は無い。')); return; }
          cf.appendChild(h('p', { class: 'meta' }, '型:')); cf.appendChild(h('pre', { class: 'src form' }, f[0]));
          if (f[1] != null) { cf.appendChild(h('p', { class: 'meta' }, '本体:')); cf.appendChild(h('pre', { class: 'src form' }, f[1])); }
        };
        if (d.typeForm !== undefined) show([d.typeForm, d.valueForm]); else forms(P, name).then(show);
      });
      page.push(cf);
      frame(P, 'ref', page, true);
    });
  }
  function vRef(P) {
    var page = [crumb(P, '定義と定理'), h('h1', null, '定義と定理（技術資料）'), h('p', { class: 'lead' }, '要件の命題が使っている定義と、補助的な定理。要件を読むときは、命題の中の名前から必要なものだけを開けばよい。')];
    var tb = h('table', { class: 't' }, h('tr', null, h('th', null, 'モジュール'), h('th', null, '人が書いた宣言'), h('th', null, '自動で作られた宣言')));
    P.cat.modules.forEach(function (m, i) {
      tb.appendChild(h('tr', null, h('td', null, link(route('p', P.id, 'mod', String(i)), null, m.name)), h('td', null, m.written), h('td', { class: 'meta' }, m.generated)));
    });
    page.push(tb);
    page.push(h('p', { class: 'meta' }, 'ライブラリ（Lean 本体など）の宣言は、参照されたものだけを収録している。'));
    frame(P, 'ref', page, true);
  }
  function vMod(P, n) {
    var mi = Number(n), m = P.cat.modules[mi];
    if (!m || String(mi) !== n) return vError(P, 'モジュール ' + n + ' はこのカタログに無い。');
    return load(P.base + 'decl/' + mi + '.json').then(function (ds) {
      var page = [crumb(P, link(route('p', P.id, 'ref'), null, '定義と定理'), m.name), h('h1', null, h('code', null, m.name))];
      page.push(h('p', { class: 'meta' }, (m.file || '') + '　参照するモジュール: ' + (m.imports.filter(function (x, i, a) { return a.indexOf(x) === i; }).join('、') || 'なし')));
      m.docs.forEach(function (t) { page.push(md(P, t)); });
      var tb = h('table', { class: 't' }, h('tr', null, h('th', null, '種類'), h('th', null, '名前'), h('th', null, '説明の冒頭'), P.diff ? h('th', null, '差分') : null));
      ds.forEach(function (d) {
        tb.appendChild(h('tr', null, h('td', { class: 'meta' }, kindWord(d.kind)), h('td', null, h('code', null, link(declRoute(P, d.name), null, d.name))),
          h('td', null, d.doc ? d.doc.split('\n\n')[0].slice(0, 160) : none('—')), P.diff ? h('td', null, markSpan(P.declMark.get(d.name))) : null));
      });
      page.push(tb);
      frame(P, 'ref', page, true);
    });
  }
  function vAbout(P) {
    var c = P.cat.project, page = [crumb(P, 'このカタログの読み方'), h('h1', null, 'このカタログの読み方')];
    function sec(t, ps) { page.push(h('h2', null, t)); ps.forEach(function (p) { page.push(h('p', null, p)); }); }
    sec('何が表示されているか', ['要件の正本は Lean の形式仕様だけである。このカタログは、その仕様に書かれていることを、推測を加えずに並べ直して表示する。題名・目的・対象・適用範囲などの文は仕様の著者が Lean の中に書いたもので、命題と同じ意味であることは機械的には確かめていない。書かれていない項目は「書かれていない」と表示する。']);
    sec('読む人が判断すること', ['要件が業務の目的に合っているか。足りない要件、不要な要件、互いに矛盾する要件が無いか。命題が意図を表しているか。前提と適用範囲が妥当か。これらは証明では決まらず、このカタログも判定しない。']);
    sec('言葉の使い分け', ['「満たすべき条件」は、要件として述べられている条件である。述べられていることと、成り立つと確かめられたことは別で、後者は「検証結果」にだけ書く。定理であることは、命題が形式仕様の定義から導かれることを意味し、要件が妥当であることは意味しない。']);
    sec('図表', ['条件の構造・表・データ構造は、Lean の宣言から機械的に取り出した表示で、仕様の代わりではない。条件の「かつ」「または」は組合せであり、順序や手順を表さない。表は、有限個の入力すべてについて Lean の定義を評価したもので、入力の網羅と各行の値は生成時に Lean のカーネルが検査している。表にできない定義は、その理由を宣言のページに示す。']);
    sec('差分', ['比較対象が指定されている場合だけ表示する。書かれたものと構造の違い、参照関係から見た影響の可能性を示す。意味が変わったか、同じままかは示さない。']);
    page.push(h('h2', null, 'このデータについて'));
    var kv = h('dl', { class: 'kv' }, h('dt', null, 'Lean'), h('dd', null, c.lean), h('dt', null, '対象のモジュール'), h('dd', null, c.roots.join('、')));
    c.made.forEach(function (m) { add(kv, [h('dt', null, m[0]), h('dd', null, m[1])]); });
    add(kv, [h('dt', null, '表示の形'), h('dd', null, embedded ? '単一の HTML ファイル（データを内蔵）' : '静的サイト（データを必要に応じて読み込む）')]);
    page.push(kv);
    frame(P, 'about', page);
  }
  function vError(P, msg) {
    frame(P, null, h('div', { class: 'err' }, h('h1', null, '表示できません'), h('p', null, msg), h('p', null, P ? link(route('p', P.id), null, P.cat.project.title + ' の概要へ') : link(route(), null, 'プロジェクト一覧へ'))));
  }

  /* ---------- routing ---------- */
  var turn = 0;
  function show() {
    var my = ++turn, raw = location.hash.replace(/^#\/?/, ''), seg;
    try { seg = raw === '' ? [] : raw.split('/').map(decodeURIComponent); } catch (e) { seg = ['?']; }
    var done;
    if (!embedded && location.protocol === 'file:') {
      // a browser does not let a page opened as a file read the data files next to it
      frame(null, null, h('div', { class: 'err' }, h('h1', null, 'このページは、ファイルとして直接は開けません'),
        h('p', null, 'これは静的サイト形式のカタログで、Web サーバー（社内の静的ホスティングなど）に置いて開く形式です。ブラウザは、ファイルとして開いたページが隣のデータファイルを読むことを許可しないため、内容を表示できません。'),
        h('p', null, 'サーバーなしで見るには、同じフォルダにある単一ファイル版を開いてください: ', h('a', { href: 'flowtract-catalog.html' }, 'flowtract-catalog.html')),
        h('p', { class: 'meta' }, '単一ファイル版は、同じ内容をすべて 1 つの HTML に収めたものです。')));
      return;
    }
    if (!seg.length) done = vProjects();
    else if (seg[0] !== 'p' || !seg[1] || !/^[a-z0-9-]+$/.test(seg[1])) done = Promise.resolve(vError(null, 'このアドレスに当たるページは無い。'));
    else {
      app.firstChild || app.appendChild(h('p', { class: 'wait' }, '読み込み中…'));
      done = openProject(seg[1]).then(function (P) {
        if (my !== turn) return;
        var v = seg[2], n = seg.length;
        if (n === 2) return vHome(P);
        if (v === 'goals' && n === 3) return vGoals(P, null);
        if (v === 'goal' && n === 4) return vGoals(P, seg[3]);
        if (v === 'reqs' && n <= 5) return vReqs(P, seg[3] && seg[3] !== '*' ? seg[3] : null, seg[4] === 'changed');
        if (v === 'targets' && n === 3) return vTargets(P);
        if (v === 'req' && (n === 6 || n === 7 && seg[6] === 'diff')) return vReq(P, seg[3], seg[4], seg[5], n === 7);
        if (v === 'diff' && n === 3) return vDiff(P);
        if (v === 'decl' && n === 4) return vDecl(P, seg[3]);
        if (v === 'ref' && n === 3) return vRef(P);
        if (v === 'mod' && n === 4) return vMod(P, seg[3]);
        if (v === 'about' && n === 3) return vAbout(P);
        return vError(P, 'このアドレスに当たるページは無い。');
      }, function () { if (my === turn) vError(null, 'プロジェクト ' + seg[1] + ' を読み込めない。プロジェクト一覧から選び直してください。'); });
    }
    Promise.resolve(done).catch(function (e) { if (my === turn) vError(null, '表示中に問題が起きた: ' + (e && e.message || e)); });
  }
  window.addEventListener('hashchange', show);
  show();
})();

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
  /* A general explanation behind an information mark: closed until asked for. Problems of
   * the item itself are never put here; they are shown where they are. */
  function info(body) {
    var box = h('div', { class: 'inote', hidden: 'hidden' }, body);
    var btn = h('button', { class: 'ib', type: 'button', 'aria-expanded': 'false', 'aria-label': '説明を表示する', title: '説明' }, 'i');
    btn.addEventListener('click', function (ev) {
      ev.preventDefault(); ev.stopPropagation();
      var on = box.hasAttribute('hidden');
      if (on) box.removeAttribute('hidden'); else box.setAttribute('hidden', 'hidden');
      btn.setAttribute('aria-expanded', on ? 'true' : 'false');
    });
    return { btn: btn, box: box };
  }
  function headI(tag, attrs, title, body) { var i = info(body); var e = h(tag, attrs, h('span', null, title), ' ', i.btn); return [e, i.box]; }
  function ps() { return Array.prototype.map.call(arguments, function (t) { return h('p', null, t); }); }
  function none(t) { return h('span', { class: 'none' }, t || '書かれていない'); }
  function short(n) { var p = String(n).split('.'); return p[p.length - 1]; }

  /* ---------- data access: the parts of the data are elements of this page, compressed ---------- */
  var embedded = Object.create(null);
  (function () {
    var els = document.querySelectorAll('script[type="application/gzip"]'), i, p;
    for (i = 0; i < els.length; i++) {
      p = els[i].getAttribute('data-part');
      if (p) embedded[p] = els[i];
    }
  })();
  // expanded parts are kept while they are among the most recently used; the lists of a
  // project (catalog.json) and the list of projects are always kept
  var cache = Object.create(null), recent = [], KEEP = 12, byName = new WeakMap();
  function expand(path) {
    var el = embedded[path];
    if (!el) return Promise.reject(new Error('データの部品がありません: ' + path));
    if (typeof DecompressionStream !== 'function') return Promise.reject(new Error('このブラウザには、圧縮されたデータを展開する機能（DecompressionStream）がありません。新しい版のブラウザで開いてください。'));
    return new Promise(function (ok) {
      var bin = atob(el.textContent), n = bin.length, bytes = new Uint8Array(n), i;
      for (i = 0; i < n; i++) bytes[i] = bin.charCodeAt(i);
      ok(new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).text());
    }).then(function (t) { return JSON.parse(t); }, function () {
      throw new Error('データの部品を展開できません（壊れている可能性があります）: ' + path);
    });
  }
  function load(path) {
    var i = recent.indexOf(path);
    if (i >= 0) recent.splice(i, 1);
    if (!/(^|\/)(catalog|projects)\.json$/.test(path)) {
      recent.push(path);
      while (recent.length > KEEP) delete cache[recent.shift()];
    }
    if (cache[path]) return cache[path];
    var p = expand(path);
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
      P.reqs = P.items;
      P.sym = new Map(); (cat.symbols || []).forEach(function (r) { P.sym.set(r.id, r); });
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
        P.sameSource = new Set(df.sameSource);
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
    return load(P.base + path).then(function (data) {
      // the table of names is kept with the part, and goes when the part goes
      if (!byName.has(data)) {
        var m = new Map();
        (Array.isArray(data) ? data : data.generated).forEach(function (d) { if (!m.has(d.name)) m.set(d.name, d); });
        byName.set(data, m);
      }
      return byName.get(data).get(name) || null;
    });
  }
  function forms(P, name) {
    var e = P.index.get(name);
    if (!e || e[2] !== 0) return Promise.resolve(null);
    return load(P.base + 'full/' + e[1] + '.json').then(function (f) { return f.forms[name] || null; });
  }
  /* The words an author wrote for a field or a value: its documentation comment. */
  function label(P, name) {
    var w = (P.cat.words || []).filter(function (x) { return x[0] === name; })[0];
    if (w) return Promise.resolve(w[1]);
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
      refViews(P, d).forEach(function (x) { box.appendChild(x); });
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
    var used = {}, order = ['all', 'ex', 'imp', 'and', 'or', 'not', 'iff'];
    (function walk(n) { used[n.k] = 1; (n.c || []).forEach(walk); })(t.tree);
    var how = t.agrees === true ? (t.by === 'spec' ? '形は、形式仕様の構造（Catalog.ofTm）の輪郭と一致することを生成時に照合している。' : '形は、元の項を組み立て直す照合に通った数式の表示モデルの輪郭と一致することを生成時に照合している。')
      : t.agrees === false ? '形の照合は一致しなかった（命題そのものを参照）。' : '形の照合は行っていない（確認済みではない）。';
    var ti = info(ps('「かつ」「または」は条件の組合せで、順序や手順を表さない。葉は Lean の表記のままである。', how));
    w.appendChild(h('div', { class: 'mh' }, h('span', null, '条件の構造'), ti.btn, t.agrees === true ? null : h('span', { class: 'state w' }, how)));
    w.appendChild(ti.box);
    add(w, symTable(P, order.filter(function (k) { return used[k]; }), 'この図に出てくる論理の記号'));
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
    if (t.args) {
      var aid = h('details', { class: 'view' }, h('summary', null, 'この表の読み方（列・値・「どれでも」の意味）'));
      var at = h('table', { class: 'dt' }, h('tr', null, h('th', null, '引数'), h('th', null, '型'), h('th', null, '表の列')));
      t.args.forEach(function (a, i) {
        at.appendChild(h('tr', null, h('td', { class: 'sym' }, a[0]), h('td', null, h('code', null, a[1])),
          h('td', null, t.columns.filter(function (c, j) { return t.cols[j] === i; }).join('、'))));
      });
      aid.appendChild(h('p', { class: 'vnote' }, '列は、定義 ', h('code', null, d.name), ' の引数である。引数の型が項目を持つときは、項目ごとに列になる（列名は「引数.項目」。名前の無い項目は #番号）。右端の列が結果で、型は ', h('code', null, t.result), '。'));
      aid.appendChild(at);
      aid.appendChild(h('p', { class: 'vnote' }, '「どれでも」: その列の値が何であっても、同じ行の他の列がその値なら結果は同じ、という意味。まとめる前の全行と同じ結果になることを検査している。「—」: その入力には無い項目。'));
      var tn = t.args.map(function (a) { return a[2]; }).concat([t.resultName]).filter(function (n, i, xs) { return n && xs.indexOf(n) === i; });
      add(aid, defList(P, tn, d.name, '値の型と結果の型の定義'));
      w.appendChild(aid);
    }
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

  /* ---------- mathematical notation ----------
   * Draws the display model the generator made. Which rule applies, what a symbol means
   * and what is left in Lean's notation are decided there; here it is only drawn. */
  var MML = 'http://www.w3.org/1998/Math/MathML';
  function madd(e, c) {
    if (c == null || c === false) return;
    if (Array.isArray(c)) { c.forEach(function (x) { madd(e, x); }); return; }
    e.appendChild(c instanceof Node ? c : document.createTextNode(String(c)));
  }
  function mm(tag, cls) {
    var e = document.createElementNS(MML, tag), i;
    if (cls) e.setAttribute('class', cls);
    for (i = 2; i < arguments.length; i++) madd(e, arguments[i]);
    return e;
  }
  function mo(t) { return mm('mo', null, t); }
  function segText(s) { return (s || []).map(function (x) { return typeof x === 'string' ? x : x[1]; }).join(''); }
  var BINDER = { all: 1, ex: 1, lam: 1 };

  function formula(P, m, self) {
    var vars = m.vars, R = P.sym;
    function rule(id) { return R.get(id) || { prec: 9, sym: id, form: 'call' }; }
    function prec(n) {
      if (n.k === 'op') return rule(n.r).prec;
      if (BINDER[n.k] || n.k === 'app' && n.r === 'ite') return 0;
      // a part kept in Lean's notation that is more than one word is not a closed unit
      if (n.k === 'lean' && /\s/.test(segText(n.t))) return 0;
      return 9;
    }
    // variables of the same name are different variables: each gets its number
    var total = {}, nth = [];
    vars.forEach(function (x) { total[x.n] = (total[x.n] || 0) + 1; nth.push(total[x.n]); });
    function ruled(e, id) { e.setAttribute('data-r', id); return e; }
    function item(n) { return par(n, prec(n) === 0); }
    function size(n) {
      var t = 0;
      if (n.k === 'lean') return segText(n.t).length;
      if (n.k === 'var') return vars[n.v] ? vars[n.v].n.length : 1;
      if (typeof n.t === 'string') t += n.t.length;
      if (BINDER[n.k]) t += 5 + vars[n.v].n.length + segText(vars[n.v].ty).length;
      if (n.k === 'proj') t += n.f.length + 1; else if (n.f) t += size(n.f);
      (n.c || []).forEach(function (c) { t += size(c) + 3; });
      return t;
    }
    function v(id) {
      var x = vars[id], e = mm('mi', 'mv', x ? x.n : '?');
      if (x && total[x.n] > 1) e = mm('msub', null, e, mm('mn', null, String(nth[id])));
      e.setAttribute('data-v', String(id)); return e;
    }
    function cst(text, name) { var e = mm('mi', 'mc', text); e.setAttribute('data-c', name); return e; }
    function par(n, need) { var r = inl(n); return need ? mm('mrow', null, mo('('), r, mo(')')) : r; }
    function inl(n) {
      var r, ru, p, a, b;
      switch (n.k) {
        case 'var': return n.v == null || !vars[n.v] ? mm('mi', null, '?') : v(n.v);
        case 'const': return cst(n.t, n.n);
        case 'num': return mm('mn', null, n.t);
        case 'str': return mm('mtext', 'str', JSON.stringify(n.t));
        case 'lean': return mm('mtext', 'lean', segText(n.t));
        case 'proj': return mm('mrow', null, par(n.c[0], prec(n.c[0]) < 9), mo('.'), cst(n.f, n.n));
        case 'all': case 'ex':
          return mm('mrow', null, ruled(mo(rule(n.k).sym), n.k), v(n.v), mo(':'), mm('mtext', 'lean', segText(vars[n.v].ty)), mo(','), inl(n.c[0]));
        case 'lam':
          return mm('mrow', null, v(n.v), mo(':'), mm('mtext', 'lean', segText(vars[n.v].ty)), ruled(mo('↦'), 'lam'), inl(n.c[0]));
        case 'app':
          if (n.r === 'ite') return mm('mrow', null, mm('mtext', 'kw', 'if '), item(n.c[0]), mm('mtext', 'kw', ' then '), item(n.c[1]), mm('mtext', 'kw', ' else '), item(n.c[2]));
          r = mm('mrow', null, par(n.f, prec(n.f) < 9));
          if (n.c.length) { madd(r, mo('(')); n.c.forEach(function (c, i) { if (i) madd(r, mo(',')); madd(r, item(c)); }); madd(r, mo(')')); }
          return r;
        case 'op':
          ru = rule(n.r); p = ru.prec;
          if (ru.form === 'infix' || ru.form === 'infixrev') {
            a = n.c[ru.form === 'infix' ? 0 : 1]; b = n.c[ru.form === 'infix' ? 1 : 0];
            return mm('mrow', null, par(a, prec(a) <= p), ruled(mo(ru.sym), n.r), par(b, prec(b) <= p));
          }
          if (ru.form === 'prefix') return mm('mrow', null, ruled(mo(ru.sym), n.r), par(n.c[0], prec(n.c[0]) < 9));
          if (ru.form === 'abs') return mm('mrow', null, ruled(mo('|'), n.r), item(n.c[0]), mo('|'));
          r = mm('mrow', null, mo(ru.form === 'list' ? '[' : '('));
          n.c.forEach(function (c, i) { if (i) madd(r, mo(',')); madd(r, item(c)); });
          madd(r, mo(ru.form === 'list' ? ']' : ')'));
          return r;
      }
      return mm('mtext', 'lean', '?');
    }
    function line(x) { return h('div', { class: 'fl' }, mm('math', null, x)); }
    /* Long formulas are laid out in rows. A bracket at the left of a row stands for a pair
     * of parentheses around that row. */
    function blk(n, top) {
      var box, cur, rows, ru, x;
      if (BINDER[n.k]) {
        box = h('div', { class: 'fq' }); cur = n;
        while (BINDER[cur.k]) {
          x = vars[cur.v];
          if (cur.k === 'lam') box.appendChild(h('div', { class: 'fb' }, top && m.of === 'body' ? h('span', { class: 'fw' }, '引数 ') : null, mm('math', null, v(cur.v)), ' : ', h('code', null, segs(P, x.ty, self)), top && m.of === 'body' ? null : ' ↦'));
          else box.appendChild(h('div', { class: 'fb' }, mm('math', null, ruled(mo(rule(cur.k).sym), cur.k), v(cur.v)), ' : ', h('code', null, segs(P, x.ty, self)), ' ,'));
          cur = cur.c[0];
          if (top && m.of === 'body' && cur.k !== 'lam') top = false;
        }
        box.appendChild(blk(cur));
        return box;
      }
      if (n.k === 'op' && (n.r === 'imp' || n.r === 'and' || n.r === 'or' || n.r === 'iff') && size(n) > 60) {
        ru = rule(n.r); rows = []; cur = n;
        if (n.r === 'iff') { rows.push(n.c[0]); cur = n.c[1]; }
        else while (cur.k === 'op' && cur.r === n.r) { rows.push(cur.c[0]); cur = cur.c[1]; }
        rows.push(cur);
        box = h('div', { class: 'fr' });
        rows.forEach(function (r, i) {
          box.appendChild(h('div', { class: 'frow' }, i ? ruled(h('span', { class: 'fs' }, ru.sym), n.r) : h('span', { class: 'fs' }, ''), h('div', { class: prec(r) <= ru.prec ? 'fg' : null }, blk(r))));
        });
        return box;
      }
      return line(inl(n));
    }
    return h('div', { class: 'fm' }, blk(m.m, true));
  }

  function symTable(P, ids, title) {
    var rs = ids.map(function (i) { return P.sym.get(i); }).filter(Boolean);
    if (!rs.length) return null;
    var lean = rs.some(function (r) { return r.lean; });
    var tb = h('table', { class: 'dt sy' }, h('tr', null, h('th', null, '記号'), h('th', null, '読み方'), h('th', null, '意味'), lean ? h('th', null, 'Lean の表記') : null));
    var bySym = {};
    rs.forEach(function (r) { bySym[r.sym] = (bySym[r.sym] || 0) + 1; });
    rs.forEach(function (r) {
      var tr = h('tr', null, h('td', { class: 'sym' }, r.sym), h('td', null, r.read, bySym[r.sym] > 1 ? h('div', { class: 'state w' }, 'この式には同じ記号の別の規則もある（' + r.group + '）。行に触れると、この規則の記号に印が付く') : null), h('td', null, r.mean), lean ? h('td', null, r.lean ? h('code', null, r.lean) : '') : null);
      tr.setAttribute('data-r', r.id);
      tb.appendChild(tr);
    });
    return h('div', { class: 'ref' }, headI('h4', null, title || 'この式に出てくる記号', ps('記号の説明は、変換の規則ごとに決まっている固定の文である（人が書いたもので、式ごとに作ってはいない）。同じ記号でも、型によって規則と説明が分かれる。説明文が適切かどうかは、機械的には確かめていない。')), h('div', { class: 'scroll' }, tb),
      h('p', { class: 'more' }, link(route('p', P.id, 'symbols'), null, 'すべての記号を見る')));
  }
  var BYWORD = { all: '∀（すべての）', ex: '∃（存在する）', lam: '↦（関数の引数）' };
  /* What the author wrote about the type of a variable: the first definition of this
   * project named in the type that has a written meaning. Nothing is derived from names. */
  function typeAbout(P, ty) {
    var names = [];
    (ty || []).forEach(function (x) { if (typeof x !== 'string' && names.indexOf(x[0]) < 0) { var e = P.index.get(x[0]); if (e && e[2] === 0) names.push(x[0]); } });
    return names.reduce(function (acc, n) {
      return acc.then(function (found) { return found || decl(P, n).then(function (x) { return x && x.about && x.about.mean ? { name: n, about: x.about } : null; }); });
    }, Promise.resolve(null));
  }
  function varTable(P, m, d) {
    if (!m.vars.length) return null;
    var self = d.name, written = Object.create(null), seen = {}, dup = {};
    m.vars.forEach(function (x) { dup[x.n] = (dup[x.n] || 0) + 1; });
    ((d.about && d.about.vars) || []).forEach(function (v) { if (!(v[0] in written)) written[v[0]] = v; });
    var tb = h('table', { class: 'dt vt' }, h('tr', null, h('th', null, '変数'), h('th', null, '意味'), h('th', null, '具体例'), h('th', null, '型')));
    var tech = h('table', { class: 'dt' }, h('tr', null, h('th', null, '変数'), h('th', null, '導入'), h('th', null, '備考')));
    m.vars.forEach(function (x) {
      seen[x.n] = (seen[x.n] || 0) + 1;
      var w = written[seen[x.n] > 1 ? x.n + '#' + seen[x.n] : x.n];
      var mean = h('td'), ex = h('td');
      if (w) { add(mean, w[1]); add(ex, w[2] != null ? w[2] : none('書かれていない')); }
      else if (x.p) { add(mean, h('span', { class: 'meta' }, '前提（この型の命題が成り立つという仮定。型の欄を参照）')); add(ex, h('span', { class: 'meta' }, '—')); }
      else {
        add(mean, none('この命題での役割は書かれていない')); add(ex, none('書かれていない'));
        typeAbout(P, x.ty).then(function (t) {
          if (!t) return;
          mean.appendChild(h('div', { class: 'tyab' }, h('span', { class: 'meta' }, '型 ' + short(t.name) + ' の説明: '), t.about.mean));
          if (t.about.ex) { ex.textContent = ''; ex.appendChild(h('div', { class: 'tyab' }, h('span', { class: 'meta' }, '型 ' + short(t.name) + ' の例: '), t.about.ex)); }
        });
      }
      var tr = h('tr', null, h('td', { class: 'sym' }, x.n, dup[x.n] > 1 ? h('sub', null, String(seen[x.n])) : null), mean, ex, h('td', null, h('code', null, segs(P, x.ty, self))));
      tr.setAttribute('data-v', String(x.v));
      tb.appendChild(tr);
      var notes = [];
      if (seen[x.n] > 1) notes.push('同じ名前の ' + seen[x.n] + ' つ目（別の変数。範囲が違う）');
      if (x.bk === 1 || x.bk === 2) notes.push('Lean では暗黙の引数（使うときに書かなくてよい）');
      if (x.bk === 3) notes.push('型についての前提（インスタンス）');
      if (x.p) notes.push('命題（その証明を表す変数）');
      if (!x.used) notes.push('後ろで使われていない');
      var tr2 = h('tr', null, h('td', { class: 'sym' }, x.n, dup[x.n] > 1 ? h('sub', null, String(seen[x.n])) : null), h('td', null, m.of === 'body' && x.by === 'lam' ? '定義の引数または関数の引数' : BYWORD[x.by]), h('td', { class: 'meta' }, notes.join('。')));
      tr2.setAttribute('data-v', String(x.v));
      tech.appendChild(tr2);
    });
    return h('div', { class: 'ref' }, headI('h4', null, '変数', ps(
      '意味と具体例は、著者が Lean の説明文に書いたものをそのまま表示している。名前や型から推測したものではない。書かれていなければ「書かれていない」と表示し、変数の型に説明があればそれを添える。',
      '具体例は理解のための例である。命題が当てはまる範囲を限るものではなく、証明やテストの代わりでもない。',
      '変数が使えるのは、それを導入した記号の後ろ、式の終わりか括弧（行の左の線）が閉じるまでである。行に触れると、式の中のその変数に印が付く。同じ名前で範囲の違う変数は、別の変数として番号を付けている。')),
      h('div', { class: 'scroll' }, tb),
      h('details', { class: 'view sm' }, h('summary', null, '量化・暗黙の引数・範囲（技術的な情報）'), h('div', { class: 'scroll' }, tech)));
  }
  /* A referred definition, opened in place. */
  function defBox(P, name, self) {
    var e = P.index.get(name);
    var gist = h('span', { class: 'gist' });
    var d = h('details', { class: 'def' }, h('summary', null, h('span', { class: 'meta' }, kindWord(e[3]) + ' '), h('code', null, name), gist)), done = false;
    d.setAttribute('data-c', name);
    decl(P, name).then(function (x) { if (x && x.about && x.about.mean) gist.textContent = ' — ' + x.about.mean; }, function () {});
    d.addEventListener('toggle', function () {
      if (!d.open || done) return; done = true;
      decl(P, name).then(function (x) {
        if (!x) { d.appendChild(h('p', { class: 'meta' }, '表示できない。')); return; }
        var ab = x.about;
        if (ab && (ab.mean || ab.ex)) {
          d.appendChild(h('dl', { class: 'kv ab' }, h('dt', null, '意味'), h('dd', null, ab.mean || none('書かれていない')), h('dt', null, '具体例'), h('dd', null, ab.ex || none('書かれていない'))));
          if (x.doc) d.appendChild(lazyView('著者が書いた説明文の全体', function () { return md(P, x.doc); }));
        } else {
          d.appendChild(h('p', { class: 'state w' }, 'この定義が何を表すか（意味・具体例）は書かれていない。'));
          if (x.doc) d.appendChild(md(P, x.doc));
        }
        if (x.pp && x.pp.signature) { d.appendChild(h('div', { class: 'meta' }, x.kind === 'theorem' ? '命題（Lean の表記）' : '引数と結果の型（Lean の表記）')); d.appendChild(h('div', { class: 'sig' }, segs(P, x.pp.signature, name))); }
        var v = x.views || {};
        if (v.math && !v.math.none) d.appendChild(lazyView(v.math.of === 'body' ? '定義の内容を数式で見る' : '数式で見る', function () { return mathView(P, x); }));
        if (v.table && !v.table.none) d.appendChild(tableView(P, x));
        if (v.fields) d.appendChild(fieldsView(P, x));
        if (x.kind === 'constructor' && x.parent == null) {
          var owner = name.split('.').slice(0, -1).join('.');
          if (P.index.has(owner)) d.appendChild(h('p', { class: 'meta' }, 'これは型 ', h('code', null, owner), ' の値の形の 1 つである。'));
        }
        d.appendChild(h('p', { class: 'meta' }, link(declRoute(P, name), null, '原文・完全な形・依存（宣言のページ）')));
      });
    });
    return d;
  }
  function defList(P, names, self, title) {
    var own = [], other = [];
    names.forEach(function (n) {
      var e = P.index.get(n);
      if (n === self || !e) return;
      if (e[2] === 0) own.push(n); else other.push(n);
    });
    if (!own.length && !other.length) return null;
    var w = h('div', { class: 'ref' }, h('h4', null, title || '参照している定義'));
    if (own.length) w.appendChild(h('div', { class: 'defs' }, own.map(function (n) { return defBox(P, n, self); })));
    if (other.length) w.appendChild(h('p', { class: 'vnote' }, 'ライブラリ（Lean 本体など）と自動生成の宣言: ', other.map(function (n, i) { return [i ? '、' : '', h('code', null, link(declRoute(P, n), null, n))]; })));
    return w;
  }
  function mathView(P, d) {
    var m = d.views && d.views.math, w = h('div', { class: 'mth' });
    if (!m) return null;
    if (m.none) {
      w.appendChild(h('p', { class: 'state w' }, '数学記法では表示していない（表示モデルから元の項を組み立て直す照合に通らなかった）。Lean の形式命題を参照。'));
      return w;
    }
    var lean = m.rules.indexOf('lean') >= 0;
    var gen = info(ps(
      'この数式は、Lean の項から、決まった規則の一覧で作った表示である。規則は項の定数・型・インスタンスで決まり、文字の置き換えや推測では作っていない。規則の無い部分は、Lean の表記のまま（等幅の文字）で残す。',
      '生成のたびに、表示のもとになるモデルから元の項を組み立て直し、元の項と一致することを確かめている。一致しなければ数式は表示しない。',
      'この照合が確かめるのはモデルまでである。記号の説明文が適切か、括弧や改行を含む画面の描画が正しいかは、照合の対象ではない。',
      'Lean が自動で補う引数（型の引数、型についての前提）は表示していない。省略のない形は、宣言のページの「完全な形」にある。'));
    w.appendChild(h('div', { class: 'mh' }, h('span', null, m.of === 'body' ? '定義の内容' : '命題'), gen.btn,
      lean ? h('span', { class: 'meta' }, '等幅の部分は Lean の表記のまま') : null,
      m.hidden ? h('span', { class: 'meta' }, '自動で補われる引数 ' + m.hidden + ' 個は非表示') : null));
    w.appendChild(gen.box);
    w.appendChild(formula(P, m, d.name));
    add(w, symTable(P, m.rules));
    add(w, varTable(P, m, d));
    add(w, defList(P, m.consts, d.name));
    function mark(attr, id, on) {
      Array.prototype.forEach.call(w.querySelectorAll('[' + attr + ']'), function (e) { if (e.getAttribute(attr) === id && !(e.closest('details.def') && w.contains(e.closest('details.def')))) e.classList.toggle('hl', on); });
    }
    function over(on) {
      return function (ev) {
        var t = ev.target.closest ? ev.target.closest('[data-v],[data-r]') : null;
        if (!t || !w.contains(t) || t.closest('details.def') && w.contains(t.closest('details.def'))) return;
        if (t.hasAttribute('data-v')) mark('data-v', t.getAttribute('data-v'), on); else mark('data-r', t.getAttribute('data-r'), on);
      };
    }
    w.addEventListener('mouseover', over(true));
    w.addEventListener('mouseout', over(false));
    w.addEventListener('click', function (ev) {
      var t = ev.target.closest ? ev.target.closest('[data-c]') : null;
      if (!t || t.tagName.toLowerCase() === 'details' || !w.contains(t)) return;
      var name = t.getAttribute('data-c');
      Array.prototype.some.call(w.querySelectorAll('details.def'), function (x) {
        if (x.getAttribute('data-c') !== name) return false;
        x.open = true; x.scrollIntoView({ block: 'nearest' }); return true;
      });
    });
    return w;
  }
  /* Tables and data structures of the definitions a declaration itself refers to. */
  function refViews(P, d) {
    var out = [], seen = {};
    (d.references || []).forEach(function (r) {
      var e = P.index.get(r[0]);
      if (!e || e[2] !== 0 || seen[r[0]] || !(e[4] & 6)) return;
      seen[r[0]] = 1;
      out.push(lazyView((e[4] & 2 ? '表: ' : 'データ構造: ') + r[0], function () {
        return decl(P, r[0]).then(function (x) {
          var w = h('div');
          if (x.doc) w.appendChild(md(P, x.doc.split('\n\n')[0]));
          if (x.views.table && !x.views.table.none) w.appendChild(tableView(P, x));
          if (x.views.fields) w.appendChild(fieldsView(P, x));
          return w;
        });
      }));
    });
    return out;
  }
  /* A formal proposition under a condition: closed at first; formula, references, figures
   * and Lean's notation inside. */
  function stmtBox(P, d) {
    var box = h('details', { class: 'stmt' }, h('summary', null, h('span', { class: 'meta' }, '形式命題（' + kindWord(d.kind) + '） '), h('code', null, d.name),
      P.declMark && P.declMark.get(d.name) ? h('span', { class: 'chg' }, MARK[P.declMark.get(d.name)]) : null)), done = false;
    box.addEventListener('toggle', function () {
      if (!box.open || done) return; done = true;
      var mv = mathView(P, d);
      box.appendChild(h('h4', { class: 'sh' }, '数式'));
      box.appendChild(mv || h('p', { class: 'meta' }, 'この宣言には数式の表示が無い（命題ではない）。'));
      var figs = [];
      if (d.views && d.views.tree) figs.push(lazyView('条件の構造', function () { return treeView(P, d.views.tree, d.name); }));
      figs = figs.concat(refViews(P, d));
      if (figs.length) { box.appendChild(h('h4', { class: 'sh' }, '図表')); figs.forEach(function (f) { box.appendChild(f); }); }
      box.appendChild(h('h4', { class: 'sh' }, 'Lean の形式命題'));
      box.appendChild(propBox(P, d, { bare: true }));
      box.appendChild(h('p', { class: 'meta' }, link(declRoute(P, d.name), null, '原文・証明・完全な形・依存関係（宣言のページ）')));
    });
    return box;
  }
  /* What the catalog data says about a requirement; nothing is rated. */
  function factsOf(P, r) {
    var it = r.item, direct = {}, f = { conds: it.parts.length, withStmt: 0, without: [], direct: 0, thm: 0, all: 0 };
    it.parts.forEach(function (p, i) { if (p.statements.length) f.withStmt++; else f.without.push(i + 1); p.statements.forEach(function (s) { direct[s] = 1; }); });
    r.statements.forEach(function (s) {
      f.all++;
      if (direct[s.digest]) f.direct++;
      var e = s.name && P.index.get(s.name);
      if (e && e[3] === 'theorem') f.thm++;
    });
    f.support = f.all - f.direct;
    return f;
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
  var ITEMKIND = { title: '題名', category: '区分', purpose: '目的の文', subject: '対象の文', attributes: '属性', notes: '適用範囲・制約などの文', guarantees: '満たすべき条件の構成', statements: '挙げている命題', description: '役割ごとに分けた説明' };
  var DECLKIND = { kind: '宣言の種類', body: '本体の有無', signature: '型', variables: '変数', premises: '前提', conclusion: '結論',
    'conclusion-unconfirmed': '結論（比較未確認: 変数の対応を確定できない）', arrangement: '変数と前提の並び', members: '構成子' };
  function markSpan(m) { return m ? h('span', { class: 'kind ' + MARKCLS[m] }, MARK[m]) : null; }
  /* The difference of the conditions of a requirement. Which condition is which, and what
     differs, is decided in Lean (Catalog.conditionDelta); here it is only drawn. */
  var CONDKIND = { about: '説明文', statements: '挙げている形式命題', formalized: '形式命題が付いた', unformalized: '形式命題が無くなった' };
  var CONDRULE = '条件は題名だけで対応づけている。題名が書き換えられた条件は、削除と追加として示す（どれがどれを引き継いだかは推測しない）。両方に同じ内容である条件は示さない。';
  function formalSpan(c) { var n = c.statements.length; return h('span', { class: n ? 'state' : 'state w' }, n ? '形式命題あり（' + n + ' 件）' : '形式命題なし（未形式化）'); }
  function bareCount(cs) { return cs.filter(function (c) { return !c.statements.length; }).length; }
  function condLine(m, c) { return h('div', { class: 'ct' }, markSpan(m), h('div', null, h('span', { class: 'cn' }, c.title), '　', formalSpan(c))); }
  /* Conditions of a requirement that is added or removed as a whole. */
  function condList(m, cs) {
    return h('div', { class: 'cds' }, cs.map(function (c) { return h('div', { class: 'cd' }, condLine(m, c), c.about ? h('p', { class: 'say' }, c.about) : null); }));
  }
  function condDiff(P, cd, full) {
    var w = h('div', { class: 'cds' });
    function names(xs, cur) { return xs.map(function (x) { return h('code', null, cur && P.index.has(x) ? link(declRoute(P, x), null, x) : x); }); }
    function one(m, c, cur) {
      var d = h('div', { class: 'cd' }, condLine(m, c), c.about ? h('p', { class: 'say' }, c.about) : null);
      if (full && c.statements.length) d.appendChild(h('ul', { class: 'plain' }, names(c.statements, cur).map(function (x) { return h('li', null, x); })));
      w.appendChild(d);
    }
    cd.added.forEach(function (c) { one('added', c, true); });
    cd.removed.forEach(function (c) { one('removed', c, false); });
    cd.changed.forEach(function (x) {
      var d = h('div', { class: 'cd' }, h('div', { class: 'ct' }, markSpan('changed'), h('div', null, h('span', { class: 'cn' }, x.new.title))),
        h('p', { class: 'meta' }, '違い: ' + x.kinds.map(function (k) { return CONDKIND[k] || k; }).join('、')),
        h('p', { class: 'meta' }, '比較対象（旧）: ', formalSpan(x.old), '　現在（新）: ', formalSpan(x.new)));
      if (full) {
        if (x.kinds.indexOf('about') >= 0) d.appendChild(h('div', { class: 'twoside' }, h('div', { class: 'o' }, h('b', null, '比較対象（旧）の説明文'), x.old.about || none('なし')), h('div', { class: 'nw' }, h('b', null, '現在（新）の説明文'), x.new.about || none('なし'))));
        if (x.statementsRemoved.length || x.statementsAdded.length) d.appendChild(h('ul', { class: 'plain' },
          names(x.statementsRemoved, false).map(function (n) { return h('li', null, markSpan('removed'), ' ', n); }),
          names(x.statementsAdded, true).map(function (n) { return h('li', null, markSpan('added'), ' ', n); })));
      }
      w.appendChild(d);
    });
    return w;
  }
  function condCount(cd) { return cd.added.length + cd.removed.length + cd.changed.length; }
  function condWord(cd) {
    var nb = bareCount(cd.added) + bareCount(cd.removed) + cd.changed.filter(function (x) { return !x.old.statements.length || !x.new.statements.length; }).length;
    return '条件の違い: 追加 ' + cd.added.length + ' 件、削除 ' + cd.removed.length + ' 件、変更 ' + cd.changed.length + ' 件' + (nb ? '。このうち、形式命題の無い条件に関わるもの ' + nb + ' 件' : '');
  }

  /* ---------- frame ---------- */
  var app = document.getElementById('app');
  var MINW = 200, MAXW = 520, sideW = 272, sideOff = false, drawer = false;
  function keep(k, v) { try { if (v === undefined) return window.localStorage.getItem(k); window.localStorage.setItem(k, v); } catch (e) { /* no storage: the setting lasts for this page only */ } return null; }
  (function () {
    var w = parseInt(keep('flowtract.side.width'), 10);
    if (w >= MINW && w <= MAXW) sideW = w;
    sideOff = keep('flowtract.side.closed') === '1';
  })();
  function frame(P, here, page, wide) {
    document.title = (P ? P.cat.project.title + ' — ' : '') + 'Flowtract';
    drawer = false;
    var top = h('div', { class: 'top' });
    var fr = h('div', { class: 'frame' });
    function apply() {
      fr.style.setProperty('--sw', sideW + 'px');
      fr.classList.toggle('off', sideOff);
      fr.classList.toggle('drawer', drawer);
      if (menu) { menu.setAttribute('aria-expanded', sideOff ? 'false' : 'true'); }
    }
    var menu = null;
    if (P) {
      menu = h('button', { class: 'menu', type: 'button', 'aria-label': 'ナビゲーションを開閉する', title: 'ナビゲーションを開閉する' }, '☰');
      menu.addEventListener('click', function () {
        // on a narrow screen the navigation is a drawer over the page; otherwise a column
        if (window.matchMedia && window.matchMedia('(max-width: 860px)').matches) drawer = !drawer;
        else { sideOff = !sideOff; keep('flowtract.side.closed', sideOff ? '1' : '0'); }
        apply();
      });
      top.appendChild(menu);
    }
    top.appendChild(link(route(), 'name', 'Flowtract'));
    if (P) top.appendChild(h('div', { class: 'proj' }, h('b', null, P.cat.project.title), link(route(), null, 'プロジェクト一覧')));
    if (P) {
      var nav = side(P, here), grip = h('div', { class: 'grip', role: 'separator', 'aria-orientation': 'vertical', 'aria-label': 'ナビゲーションの幅を変える', tabindex: '0', title: 'ドラッグで幅を変える' });
      grip.addEventListener('pointerdown', function (ev) {
        ev.preventDefault();
        var x0 = ev.clientX, w0 = sideW;
        function move(e) { sideW = Math.max(MINW, Math.min(MAXW, w0 + e.clientX - x0)); apply(); }
        function up() { window.removeEventListener('pointermove', move); window.removeEventListener('pointerup', up); fr.classList.remove('drag'); keep('flowtract.side.width', String(sideW)); }
        fr.classList.add('drag');
        window.addEventListener('pointermove', move); window.addEventListener('pointerup', up);
      });
      grip.addEventListener('keydown', function (ev) {
        if (ev.key !== 'ArrowLeft' && ev.key !== 'ArrowRight') return;
        ev.preventDefault();
        sideW = Math.max(MINW, Math.min(MAXW, sideW + (ev.key === 'ArrowLeft' ? -16 : 16))); apply(); keep('flowtract.side.width', String(sideW));
      });
      nav.addEventListener('click', function (ev) { if (ev.target.closest && ev.target.closest('a')) { drawer = false; apply(); } });
      fr.appendChild(nav); fr.appendChild(grip);
      fr.appendChild(h('div', { class: 'shade', onclick: function () { drawer = false; apply(); } }));
    }
    var pg = h('div', { class: 'page' + (wide ? ' wide' : '') }, page);
    var main = h('div', { class: 'main' }, pg);
    fr.appendChild(main);
    // the sections of the page: a column at the right edge, or folded above the page when narrow
    var heads = Array.prototype.slice.call(pg.querySelectorAll('h2'));
    var where = null;
    if (heads.length >= 2) {
      var mk = function () {
        return heads.map(function (e) {
          var t = e.firstChild ? e.firstChild.textContent : e.textContent;
          return h('a', { href: '#', onclick: function (ev) { ev.preventDefault(); e.scrollIntoView(); } }, t);
        });
      };
      var links = mk(), toc = h('nav', { class: 'toc', 'aria-label': 'このページの目次' }, h('b', null, 'このページ'), links);
      fr.appendChild(toc);
      var first = pg.querySelector('h1');
      var fold = h('details', { class: 'tocn' }, h('summary', null, 'このページの目次'), mk());
      if (first && first.parentNode === pg) pg.insertBefore(fold, first.nextSibling); else pg.insertBefore(fold, pg.firstChild);
      var at = -1;
      where = function () {
        var top0 = main.getBoundingClientRect().top + 90, cur = 0;
        heads.forEach(function (e, i) { if (e.getBoundingClientRect().top <= top0) cur = i; });
        if (cur !== at) { at = cur; links.forEach(function (a, i) { a.classList.toggle('on', i === cur); }); }
      };
      main.addEventListener('scroll', where, { passive: true });
    }
    apply();
    app.textContent = ''; app.appendChild(top); app.appendChild(fr);
    main.scrollTop = 0;
    if (where) where();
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
    s.appendChild(item(route('p', P.id, 'reqs'), '要件', 'reqs', P.reqs.length));
    var sub2 = h('div', { class: 'sub' }), prim = P.cat.project.groups;
    if (prim.length > 1) prim.forEach(function (g) {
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
    s.appendChild(item(route('p', P.id, 'symbols'), '記号の読み方', 'symbols'));
    s.appendChild(item(route('p', P.id, 'ref'), '定義と定理（技術資料）', 'ref'));
    s.appendChild(item(route('p', P.id, 'about'), 'このカタログの読み方', 'about'));
    s.appendChild(revLine(P, 'rev foot'));
    return s;
  }
  function crumb(P) {
    var c = h('div', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title));
    for (var i = 1; i < arguments.length; i++) { if (arguments[i] == null) continue; add(c, ' › '); add(c, arguments[i]); }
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
          h('dt', null, '比較対象'), h('dd', null, p.compared ? 'あり（差分を表示）' : 'なし'),
          h('dt', null, '版'), h('dd', null, p.revision ? h('code', null, p.revision.slice(0, 12)) : none('指定なし'))));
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
  var PROBLEM = { 'duplicate-item': '同じ識別子の要件が複数ある', 'duplicate-target': '同じ名前の検証対象が複数ある', 'duplicate-goal': '同じ識別子の項目（目的・目標・手段）が複数ある',
    'missing-parent': '親の項目が無い', 'not-rooted': '根までたどれない（循環の可能性）', 'missing-requirement': '項目（目的・目標・手段）が挙げる要件が無い',
    'ambiguous-requirement': '項目（目的・目標・手段）が挙げる要件が一意に決まらない', 'unknown-target': '項目（目的・目標・手段）が挙げる検証対象が無い' };
  function structureNotes(P) {
    var out = [], c = P.cat;
    if (c.outline.length) {
      out.push(h('h3', null, '構造上の問題'));
      out.push(h('ul', { class: 'plain' }, c.outline.map(function (p) {
        return h('li', null, (PROBLEM[p.kind] || p.kind) + ': ' + [p.goal, p.parent, p.target, p.id, p.ref && p.ref.join(' ')].filter(Boolean).join(' / '));
      })));
    }
    var reqs = c.unlinked;
    if (c.goals.length) {
      out.push(h('h3', null, '目的に結びついていない要件 ' + reqs.length + ' 件'));
      if (!reqs.length) out.push(h('p', null, none('なし')));
      else out.push(h('div', null, reqs.map(function (k) { var r = P.byKey.get(k.join('\u0000')); return r ? reqRow(P, r) : null; })));
      out.push(h('h3', null, '要件が挙がっていない目標・手段 ' + c.bareGoals.length + ' 件'));
      out.push(c.bareGoals.length ? h('ul', { class: 'plain' }, c.bareGoals.map(function (id) { var g = P.goals.get(id); return h('li', { class: 'state w' }, link(route('p', P.id, 'goal', g.parent || id), null, id + ' ' + (g ? g.title : ''))); })) : h('p', null, none('なし')));
    }
    return out;
  }
  var DIAG = { 'source-unconfirmed': '表示している原文が、コンパイルされたものと同じであることを確認できなかった（原文を編集した後に再コンパイルしていない場合など）。命題・型・定義の内容はコンパイル済みの環境から取り出しているので変わらないが、このモジュールの「原文」と説明文の表示は、環境と食い違っている可能性がある',
    'source-missing': '原文のファイルが無い。原文は表示できない' };
  // the labels given when the catalog was made; shown as given
  function revLine(P, cls) {
    var c = P.cat.project, d = h('div', { class: cls });
    d.appendChild(h('div', null, h('span', null, 'この版: '), c.revision ? h('code', { title: c.revision }, c.revision) : none('指定されていない')));
    if (c.compared) d.appendChild(h('div', null, h('span', null, '比較対象: '), c.baselineRevision ? h('code', { title: c.baselineRevision }, c.baselineRevision) : none('版の指定なし')));
    return d;
  }
  function vHome(P) {
    var c = P.cat, page = [h('h1', null, c.project.title), h('p', { class: 'lead' }, c.project.about || none()), revLine(P, 'rev'), h('p', { class: 'meta' }, '版の識別子は、カタログを作った人が指定した文字列（たとえばコミットの識別子）で、指定されたとおりに表示している。')];
    var roots = c.goals.filter(function (g) { return g.parent === ''; });
    if (!roots.length) page.push(h('p', { class: 'note' }, 'このプロジェクトには、目的と目標が書かれていない。'));
    roots.forEach(function (r) {
      page.push(h('div', { class: 'purpose' }, h('div', { class: 'meta' }, '目的'), h('div', { class: 't' }, r.title), r.about ? h('p', null, r.about) : null));
      page.push(goalGrid(P, r.id));
    });
    page.push(h('div', { class: 'facts' },
      h('div', null, h('b', null, P.reqs.length), h('span', null, '要件')),
      c.goals.length ? h('div', null, h('b', null, c.bareGoals.length), h('span', null, '要件が挙がっていない目標・手段')) : null,
      c.goals.length ? h('div', null, h('b', null, c.unlinked.length), h('span', null, '目的に結びついていない要件')) : null,
      c.targets.length ? h('div', null, h('b', null, c.targets.length), h('span', null, '検証対象')) : null));
    page.push(h('p', { class: 'note' }, '件数は、書かれているものの数である。目標に要件が挙がっていること、命題が証明されていることは、目標の達成も、要件に不足が無いことも意味しない。それは読む人が判断する。'));
    if (c.goals.length) page.push(h('p', null, link(route('p', P.id, 'goals'), null, '目的から要件までの全体を見る')));
    if (P.diff) page.push(h('p', null, link(route('p', P.id, 'diff'), null, '比較対象との差分を見る')));
    page = page.concat(structureNotes(P));
    if (c.descriptionProblems && c.descriptionProblems.length) {
      page.push(h('h3', null, '説明の書き方の問題'), h('p', { class: 'meta' }, '説明文の構造についてのもので、表示の品質の問題である。命題や証明の成否とは関係が無い。'));
      page.push(h('ul', { class: 'plain' }, c.descriptionProblems.map(function (d) { return h('li', null, h('b', null, d.subject.filter(Boolean).join(' / ') || c.project.title), h('div', { class: 'meta' }, d.text)); })));
    }
    if (c.diagnostics.length) {
      page.push(h('h3', null, '表示できなかったもの・確認できなかったもの'));
      page.push(h('ul', { class: 'plain' }, c.diagnostics.map(function (d) { var w = DIAG[d.what] || DIAG[d.kind]; return h('li', null, w ? [h('b', null, d.subject || d.name || ''), ' ' + w + '。', h('div', { class: 'meta' }, [d.what, d.detail].filter(Boolean).join(' / '))] : [d.kind, d.what, d.subject, d.name, d.detail].filter(Boolean).join(' / ')); })));
    }
    frame(P, 'home', page);
  }
  var GKIND = { purpose: '目的', goal: '目標', means: '手段' };
  var GOALKIND = { kind: '種別', title: '題名', about: '説明文', parent: '親の項目', requirements: '挙げている要件', targets: '関わる検証対象' };
  function vGoals(P, gid) {
    var top = gid ? P.goals.get(gid) : null;
    if (gid && !top) return vError(P, '目的・目標・手段の項目 ' + gid + ' はこのプロジェクトに無い。');
    var page = [];
    if (!top) {
      page.push(crumb(P, '目的と目標'), h('h1', null, '目的から要件まで'));
      page.push(h('p', { class: 'lead' }, '目的（なぜ実現したいのか）→ 目標（どのような状態を実現したいのか）→ 手段（どうやってその状態を実現するのか）→ 要件（その手段を成り立たせるために何が必要か）の全体。各要件の「目的と条件」を開くと、なぜ必要か（著者が書いた目的）と、満たすべき条件が読める。「〜のために」の関係であり、定義の依存関係やデータの流れではない。'));
      page.push(h('p', { class: 'note' }, '題名・目的・つながりは著者が Lean に書いたもので、このカタログは作っていない。つながりが適切かどうかは機械的には確かめられず、読む人が判断する。要件が挙がっていることは、目標が達成されていることも、要件が足りていることも意味しない。ここでは達成の度合いを計算しない。'));
      var refs = {};
      P.cat.goals.forEach(function (g) { (P.goalItems.get(g.id) || []).forEach(function (k) { var q = k.join('\u0000'); (refs[q] = refs[q] || []).push(g.id); }); });
      var holder = h('div', { class: 'gt' });
      var bar = h('div', { class: 'dbar' });
      [['すべて開く', true, 'details.gn'], ['すべて閉じる', false, 'details'], ['要件の目的と条件も開く', true, 'details']].forEach(function (b) {
        var bt = h('button', { type: 'button' }, b[0]);
        bt.addEventListener('click', function () { Array.prototype.forEach.call(holder.querySelectorAll(b[2]), function (d) { d.open = b[1]; }); });
        bar.appendChild(bt);
      });
      page.push(bar);
      var gnode = function (g, depth) {
        var kids = goalChildren(P, g.id), rs = goalReqs(P, g.id), bare = !kids.length && !rs.length;
        var d = h('details', { class: 'gn' + (bare ? ' bare' : ''), open: depth < 2 },
          h('summary', null, h('span', { class: 'gk' }, GKIND[g.kind] || '（種別なし）'), h('span', { class: 'gi' }, g.id), h('span', { class: 'gtt' }, g.title),
            bare ? h('span', { class: 'state w' }, '要件が挙がっていない') : h('span', { class: 'meta' }, '要件 ' + reqCountUnder(P, g.id) + ' 件')));
        if (g.about) d.appendChild(h('p', { class: 'meta' }, g.about));
        rs.forEach(function (r) {
          d.appendChild(reqRow(P, r));
          var w = h('details', { class: 'why' }, h('summary', null, '目的と条件'));
          w.appendChild(h('p', null, r.item.purpose || none('目的は書かれていない')));
          if (r.item.parts.length) w.appendChild(h('ul', null, r.item.parts.map(function (q) { return h('li', null, q.title); })));
          else w.appendChild(h('p', { class: 'state w' }, '条件が挙げられていない'));
          d.appendChild(w);
          var o = (refs[keyOf(r.item)] || []).filter(function (x) { return x !== g.id; });
          if (o.length) d.appendChild(h('div', { class: 'meta also' }, 'この要件は ' + o.join('、') + ' にも挙がっている'));
        });
        kids.forEach(function (k) { d.appendChild(gnode(k, depth + 1)); });
        return d;
      };
      P.cat.goals.filter(function (g) { return g.parent === ''; }).forEach(function (r) { holder.appendChild(gnode(r, 0)); });
      page.push(holder);
      page = page.concat(structureNotes(P));
      return frame(P, 'goals', page, true);
    }
    var parent = P.goals.get(top.parent);
    page.push(crumb(P, link(route('p', P.id, 'goals'), null, '目的と目標'), parent && parent.parent !== '' ? link(route('p', P.id, 'goal', parent.id), null, parent.id) : null, top.id));
    page.push(h('h1', null, top.title));
    if (top.about) page.push(h('p', { class: 'lead' }, top.about));
    var means = h('div', { class: 'means' });
    function block(g, title) {
      var rs = goalReqs(P, g.id), m = h('div', { class: 'mean' + (rs.length ? '' : ' empty') });
      m.appendChild(h('div', { class: 'mt' }, title, g.about && g !== top ? h('div', { class: 'meta' }, g.about) : null));
      m.appendChild(h('div', null, rs.length ? rs.map(function (r) { return reqRow(P, r); }) : none('この' + (GKIND[g.kind] || '項目') + 'には要件が挙がっていない')));
      return m;
    }
    if (goalReqs(P, top.id).length || !goalChildren(P, top.id).length) means.appendChild(block(top, 'この' + (GKIND[top.kind] || '項目') + 'に直接挙がっている要件'));
    goalChildren(P, top.id).forEach(function (g) {
      means.appendChild(block(g, [h('small', { class: 'meta' }, g.id + ' '), goalChildren(P, g.id).length ? link(route('p', P.id, 'goal', g.id), null, g.title) : g.title]));
    });
    page.push(means);
    page.push(h('p', { class: 'note' }, '要件が挙がっていることは、この' + (GKIND[top.kind] || '項目') + 'が達成されていることを意味しない。足りない要件が無いかは、読む人が判断する。'));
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
    groups.forEach(function (g) {
      var rows = P.items.filter(function (r) { return r.item.group === g[0] && (!onlyChanged || P.mark.get(keyOf(r.item))); });
      if (!group && groups.length > 1) page.push(h('h2', null, g[1]));
      if (!rows.length) { page.push(h('p', null, none(onlyChanged ? '差分のある要件はない' : 'なし'))); return; }
      var tb = h('table', { class: 't' }, h('tr', null, h('th', null, '識別子'), h('th', null, '要件'), h('th', null, '条件'), h('th', null, '形式命題のある条件'), h('th', null, '形式命題（直接／補助・関連）'), P.diff ? h('th', null, '差分') : null));
      var lastT = null, lastC = null;
      rows.forEach(function (r) {
        var it = r.item, f = factsOf(P, r);
        if (it.target !== lastT && it.target !== '') { lastT = it.target; lastC = null; tb.appendChild(h('tr', { class: 'catrow' }, h('td', { colspan: 6 }, '検証対象 ' + it.target))); }
        if (it.category !== lastC && it.category !== '') { lastC = it.category; tb.appendChild(h('tr', { class: 'catrow' }, h('td', { colspan: 6 }, it.category))); }
        tb.appendChild(h('tr', null, h('td', { class: 'id' }, link(itemRoute(P, it), null, it.id)), h('td', null, link(itemRoute(P, it), null, it.title || '（題名なし）')),
          h('td', { class: f.conds ? 'meta' : 'state w' }, f.conds ? f.conds + ' 件' : '書かれていない'),
          h('td', { class: f.without.length ? 'state w' : 'meta' }, f.conds ? f.withStmt + ' 件' + (f.without.length ? '（無い条件 ' + f.without.length + '）' : '') : '—'),
          h('td', { class: 'meta' }, f.direct + ' ／ ' + f.support),
          P.diff ? h('td', null, markSpan(P.mark.get(keyOf(it)))) : null));
      });
      page.push(tb);
    });
    page.push(h('p', { class: 'meta' }, '列は書かれているものの数で、評価ではない。「形式命題のある条件」は、条件に直接対応する命題が挙げられている条件の数。命題が挙げられていることは、それが条件を正しく表していることを意味しない。'));
    frame(P, group ? 'reqs:' + group : 'reqs', page, true);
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
      function sec(n, title, note) { return note ? headI('h2', { id: 's' + n }, title, note) : h('h2', { id: 's' + n }, title); }
      var body = h('div');
      add(body, sec(2, '目的'));
      body.appendChild(it.purpose ? h('p', { class: 'lead' }, it.purpose) : h('p', null, none()));
      add(body, sec(3, '対象'));
      body.appendChild(it.subject ? h('p', null, it.subject) : h('p', null, none()));
      if (it.target) body.appendChild(h('p', null, '検証対象: ', h('code', null, it.target)));
      if (it.descriptionText) body.appendChild(h('p', { class: 'say' }, it.descriptionText));
      add(body, sec(4, '満たすべき条件', ps(
        'まず、文で書かれた条件を読む。各条件の下の「形式命題」を開くと、数式、記号の読み方、変数と定義、図表、Lean の表記を、このページの中で確認できる。',
        '文は著者が書いたもので、形式命題と同じ意味であることは機械的には確かめていない。条件が書かれていることは、それが成り立つと確かめられたことではない（→ 検証結果）。')));
      var direct = {};
      if (!it.parts.length) body.appendChild(h('p', { class: 'state w' }, '満たすべき条件は書かれていない（要件を直接述べる命題と補助的な定理とを区別して書かれていない）。挙げられている命題は「技術的詳細」にある。'));
      it.parts.forEach(function (p, i) {
        var g = h('div', { class: 'g' }, h('div', { class: 'no' }, i + 1), h('h3', null, p.title), p.about ? h('p', { class: 'say' }, p.about) : null);
        if (!p.statements.length) g.appendChild(h('p', { class: 'state w' }, 'この条件に直接対応する形式命題は挙げられていない（形式化されていない、または対応が書かれていない）。'));
        p.statements.forEach(function (dg) {
          var s = stmtName[dg];
          direct[dg] = 1;
          if (s && s.name && decls[s.name]) g.appendChild(stmtBox(P, decls[s.name]));
          else g.appendChild(h('p', { class: 'state w' }, '命題を表示できない（カタログに無い）: ' + (s && s.name || dg)));
        });
        body.appendChild(g);
      });
      add(body, sec(5, '適用範囲と制約'));
      if (!it.notes.length) body.appendChild(h('p', null, none()));
      it.notes.forEach(function (n, i) {
        body.appendChild(h('h3', null, res[2][i]));
        body.appendChild(n[1].length ? h('ul', { class: 'plain' }, n[1].map(function (t) { return h('li', null, t); })) : h('p', null, none()));
      });
      add(body, sec(6, '関連する目的・目標'));
      var gs = P.cat.goals.filter(function (g) { return (P.goalItems.get(g.id) || []).some(function (x) { return x.join('\u0000') === keyOf(it); }); });
      if (!P.cat.goals.length) body.appendChild(h('p', null, none('このプロジェクトには目的と目標が書かれていない')));
      else if (!gs.length) body.appendChild(h('p', { class: 'state w' }, 'この要件は、どの目的・目標・手段からも挙げられていない。'));
      gs.forEach(function (g) {
        var p = h('p');
        goalPath(P, g.id).forEach(function (x, i) { if (i) add(p, ' › '); add(p, x.parent === '' ? x.title : link(route('p', P.id, 'goal', x.id), null, x.id + ' ' + x.title)); });
        body.appendChild(p);
      });
      add(body, sec(7, '検証結果', ps(
        'ここにあるのは、形式仕様とこのカタログのデータから確かめられる事実だけである。定理であることは、その命題が形式仕様の定義から導かれることを意味する。命題が要件を正しく表していること、要件が妥当であること、形式化が十分であることは意味せず、ここでは採点しない。',
        '「形式仕様の中で証明された定理」は、仕様の定義どうしの関係についての証明である。「製品の実装についての形式証明」は、検証の対象（SQL とパイプライン）がその命題を満たすことの証明で、別のものである。',
        '「検証結果未提供」は、このカタログに検証報告が与えられていないことを示す。検証が行われていないことを示すものではない。')));
      var f = factsOf(P, r), ax = [];
      all.forEach(function (n) { if (decls[n]) decls[n].axioms.forEach(function (a) { if (ax.indexOf(a) < 0) ax.push(a); }); });
      var yes = function (x) { return x ? '書かれている' : '書かれていない'; };
      var fk = h('dl', { class: 'kv facts2' });
      add(fk, [h('dt', null, '要件の記述'), h('dd', null, '題名: ' + yes(it.title) + '　目的: ' + yes(it.purpose) + '　対象: ' + yes(it.subject))]);
      add(fk, [h('dt', null, '満たすべき条件'), h('dd', null, f.conds ? f.conds + ' 件が書かれている' : '書かれていない')]);
      add(fk, [h('dt', null, '条件に直接対応する形式命題'), h('dd', { class: f.without.length ? 'state w' : null }, f.conds ? f.withStmt + ' 件の条件に挙げられている（命題 ' + f.direct + ' 件）' + (f.without.length ? '。挙げられていない条件: ' + f.without.join('、') + ' 番' : '') : '—')]);
      add(fk, [h('dt', null, '補助的な定理・関連する定理'), h('dd', null, f.support + ' 件が挙げられている')]);
      add(fk, [h('dt', null, '形式仕様の中で証明された定理'), h('dd', null, '挙げられている命題 ' + f.all + ' 件のうち ' + f.thm + ' 件は定理で、コンパイルの際に Lean が証明を検査している' + (f.all - f.thm ? '。残り ' + (f.all - f.thm) + ' 件は定理ではない' : '') + '。依存する公理: ' + (ax.length ? ax.join('、') : 'なし'))]);
      add(fk, [h('dt', null, '製品の実装についての形式証明'), h('dd', { class: 'state w' }, '検証結果未提供')]);
      body.appendChild(fk);
      if (r.statements.some(function (s) { return !s.available; })) body.appendChild(h('p', { class: 'state w' }, '一部の命題はカタログに無く、表示できない。'));
      add(body, sec(8, '技術的詳細'));
      var sup = r.statements.filter(function (s) { return !direct[s.digest]; });
      var d1 = h('details', { class: 'tech' }, h('summary', null, (it.parts.length ? '補助的な定理・関連する定理 ' : '挙げられている命題 ') + sup.length + ' 件'));
      sup.forEach(function (s) {
        if (s.name && decls[s.name]) d1.appendChild(stmtBox(P, decls[s.name]));
        else d1.appendChild(h('p', { class: 'state w' }, '表示できない: ' + (s.name || s.digest)));
      });
      body.appendChild(d1);
      var d2 = h('details', { class: 'tech' }, h('summary', null, '著者が付けた属性と、命題の識別子'));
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
      page.push(body);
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
      else if (P.sameSource.has(name)) w.appendChild(h('p', { class: 'meta' }, '原文（書かれた文字列）は、比較対象と現在とで同じである。違うのは、その原文から Lean が組み立てた内容（型や本体）である。'));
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
      /* What differs is named by Lean (ch.kinds, Catalog.itemChanges); a pair is drawn for a named kind. */
      function has(kind) { return ch.kinds.indexOf(kind) >= 0; }
      function pair(title, a, b) {
        w.appendChild(h('h3', null, title));
        w.appendChild(h('div', { class: 'twoside' }, h('div', { class: 'o' }, h('b', null, '比較対象（旧）'), a || none('なし')), h('div', { class: 'nw' }, h('b', null, '現在（新）'), b || none('なし'))));
      }
      if (has('title')) pair('題名', o.title, n.title);
      if (has('category')) pair('区分', o.category, n.category);
      if (has('purpose')) pair('目的', o.purpose, n.purpose);
      if (has('subject')) pair('対象', o.subject, n.subject);
      if (condCount(ch.conditions) || ch.conditionsRearranged) {
        w.appendChild(h('h3', null, '満たすべき条件'));
        w.appendChild(h('p', { class: 'meta' }, CONDRULE + ' 命題は内容で比べるので、名前が同じで内容が違う命題は、削除と追加の両方に出る。'));
        if (condCount(ch.conditions)) { w.appendChild(h('p', null, condWord(ch.conditions))); w.appendChild(condDiff(P, ch.conditions, true)); }
        if (ch.conditionsRearranged) w.appendChild(h('p', null, '追加・削除・変更された条件は無い。新旧は同じ条件を持ち、違うのは条件の並び順、または同じ内容の条件の数である。'));
      }
      function notes(x) { return x.notes.map(function (m) { return short(m[0]) + ':\n' + m[1].map(function (t) { return '  ・' + t; }).join('\n'); }).join('\n'); }
      if (has('notes')) pair('適用範囲・制約など', notes(o), notes(n));
      /* Which statements it no longer has and which it has newly: Catalog.change, by content identity. */
      var gone = ch.statementsRemoved, came = ch.statementsAdded;
      if (gone.length || came.length) {
        w.appendChild(h('h3', null, '挙げている命題'));
        w.appendChild(h('p', { class: 'meta' }, '命題は内容で比べる。名前が同じで内容が違う命題は、削除と追加の両方に出る。'));
        w.appendChild(h('ul', { class: 'plain' }, gone.map(function (x) { return h('li', null, markSpan('removed'), ' ', h('code', null, x)); }), came.map(function (x) { return h('li', null, markSpan('added'), ' ', h('code', null, P.index.has(x) ? link(declRoute(P, x), null, x) : x)); })));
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
    page.push(revLine(P, 'rev'));
    page.push(h('p', { class: 'note' }, '示すのは、書かれたものと構造の違い、そして参照関係から見て影響しうる範囲である。差分はレビューの補助であり、検証ではない。違いがあることは意味が変わったことの証明ではなく、違いが見つからないことは意味が同じことの証明ではない。'));
    function reqs(title, m, xs, extra) {
      page.push(h('h2', null, title + ' ' + xs.length + ' 件'));
      if (!xs.length) { page.push(h('p', null, none('なし'))); return; }
      xs.forEach(function (x) {
        var it = x.item, cur = P.byKey.get(keyOf(it));
        var row = h('div', { class: 'rq' }, h('small', null, it.id), cur && m !== 'removed' ? link(itemRoute(P, it) + (m === 'added' ? '' : '/diff'), null, it.title) : h('span', null, it.title), h('span', { class: 'st' }, extra ? extra(x) : ''));
        page.push(row);
        if (m === 'changed' && condCount(x.conditions)) page.push(h('details', { class: 'view cdf' }, h('summary', null, condWord(x.conditions)), condDiff(P, x.conditions, false)));
        if ((m === 'added' || m === 'removed') && it.parts && it.parts.length) page.push(h('details', { class: 'view cdf' },
          h('summary', null, (m === 'added' ? '追加された要件の条件 ' : '削除された要件の条件 ') + it.parts.length + ' 件' + (bareCount(it.parts) ? '（うち形式命題なし ' + bareCount(it.parts) + ' 件）' : '')), condList(m, it.parts)));
      });
    }
    page.push(h('p', { class: 'meta' }, '要件ごとに、追加・削除・変更された条件を示す（形式命題の無い条件も含む）。' + CONDRULE));
    reqs('追加された要件', 'added', df.added);
    reqs('削除された要件', 'removed', df.removed);
    if (df.removed.length) page.push(h('p', { class: 'meta' }, '削除が正しいかどうかは、ここでは判断しない。'));
    reqs('記述または命題が変更された要件', 'changed', df.changed.map(function (c) { return { item: c.new.item, kinds: c.kinds, conditions: c.conditions }; }), function (x) { return x.kinds.map(function (q) { return ITEMKIND[q] || q; }).join('、'); });
    reqs('影響の可能性がある要件（自身は同じで、参照する定義が違う）', 'affected', df.affected.map(function (a) { var r = P.byKey.get(a.key.join('\u0000')); return { item: r ? r.item : { id: a.key[2], title: '', group: a.key[0], target: a.key[1] }, causes: a.causes }; }),
      function (x) { return '違いのある宣言 ' + x.causes.length + ' 件'; });
    reqs('影響を確認できない要件', 'unconfirmed', df.unconfirmed.map(function (k) { var r = P.byKey.get(k.join('\u0000')); return { item: r ? r.item : { id: k[2], title: '', group: k[0], target: k[1] } }; }));
    var gd = df.goals;
    if (gd.added.length || gd.removed.length || gd.changed.length || df.links.length || df.targetsAdded.length || df.targetsRemoved.length) {
      page.push(h('h2', null, '目的・目標・手段・検証対象の違い'));
      page.push(h('p', { class: 'meta' }, '目的・目標・手段は識別子だけで対応づけている。種別は作成者が書いたとおりに示す。両方に同じ内容である項目は示さない。'));
      var ul = h('ul', { class: 'plain' });
      /* Which entry is which, and what differs, is decided in Lean (Catalog.goalDelta); here it is only drawn. */
      var gword = function (g) { return (GKIND[g.kind] || (g.kind ? g.kind : '（種別なし）')) + ' ' + g.id + ' ' + g.title; };
      var refWord = function (r) { return (r[0] ? r[0] + ' / ' : '') + r[1]; };
      gd.added.forEach(function (g) { ul.appendChild(h('li', null, markSpan('added'), ' ' + gword(g))); });
      gd.removed.forEach(function (g) { ul.appendChild(h('li', null, markSpan('removed'), ' ' + gword(g))); });
      gd.changed.forEach(function (x) {
        var li = h('li', null, markSpan('changed'), ' ' + gword(x.new), h('div', { class: 'meta' }, '違い: ' + x.kinds.map(function (k) { return GOALKIND[k] || k; }).join('、')));
        var two = function (title, a, b) { li.appendChild(h('div', { class: 'gch' }, h('div', { class: 'meta' }, title), h('div', { class: 'twoside' }, h('div', { class: 'o' }, h('b', null, '比較対象（旧）'), a || none('なし')), h('div', { class: 'nw' }, h('b', null, '現在（新）'), b || none('なし'))))); };
        x.kinds.forEach(function (k) {
          if (k === 'kind') two('種別', GKIND[x.old.kind] || x.old.kind, GKIND[x.new.kind] || x.new.kind);
          else if (k === 'title') two('題名', x.old.title, x.new.title);
          else if (k === 'about') two('説明文', x.old.about, x.new.about);
          else if (k === 'parent') two('親の項目', x.old.parent, x.new.parent);
          else if (k === 'targets') two('関わる検証対象', x.old.targets.join('、'), x.new.targets.join('、'));
          else if (k === 'requirements') li.appendChild(h('div', { class: 'gch' }, h('div', { class: 'meta' }, '挙げている要件'),
            x.requirementsRemoved.length || x.requirementsAdded.length ? h('ul', { class: 'plain' },
              x.requirementsRemoved.map(function (r) { return h('li', null, markSpan('removed'), ' ' + refWord(r)); }),
              x.requirementsAdded.map(function (r) { return h('li', null, markSpan('added'), ' ' + refWord(r)); })) : null,
            h('div', { class: 'meta' }, '比較対象（旧）: ' + (x.old.requirements.map(refWord).join('、') || 'なし')), h('div', { class: 'meta' }, '現在（新）: ' + (x.new.requirements.map(refWord).join('、') || 'なし'))));
        });
        ul.appendChild(li);
      });
      df.targetsAdded.forEach(function (t) { ul.appendChild(h('li', null, markSpan('added'), ' 検証対象 ' + t.name)); });
      df.targetsRemoved.forEach(function (t) { ul.appendChild(h('li', null, markSpan('removed'), ' 検証対象 ' + t.name)); });
      df.links.forEach(function (l) { ul.appendChild(h('li', null, markSpan('changed'), ' ' + l.key[2] + ' を挙げる項目: ' + (l.old.join('、') || 'なし') + ' → ' + (l.new.join('、') || 'なし'))); });
      page.push(ul);
    }
    page.push(h('h2', null, '定義・定理の違い'));
    /* Written by a person in a module of its set: the catalog data says it of the current set (index), the generator of the compared set (oldDecls). */
    function own(n) { var e = P.index.get(n), o = P.oldDecl.get(n); return e ? e[2] === 0 : !!(o && o.written); }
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
      if (v && v.math) { page.push(h('h2', null, v.math.of === 'body' ? '数式（定義の内容）' : '数式')); page.push(mathView(P, d)); }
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
      if (mod && P.cat.diagnostics.some(function (x) { return x.what === 'source-unconfirmed' && x.subject === mod.name; }))
        page.push(h('p', { class: 'state w' }, 'このモジュールの原文は、コンパイルされたものと同じであることを確認できていない。下の原文と説明文は、上の命題・型（コンパイル済みの環境から取り出したもの）と食い違っている可能性がある。'));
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
    sec('要件から証明まで', ['目的（何のために）、目標（どういう状態にしたいか）、手段（どう実現するか）、要件（何を求めるか）、条件（具体的に何が成り立たなければならないか）、形式命題（条件を厳密に書いたもの）、証明（実装が形式命題を満たす証拠）の順にたどる。目的・目標・要件・条件が妥当かは人が判断する。条件を形式命題に書き直す作業は AI が行える。その書き直しが忠実かは、作成者とは別の AI のレビューと人の確認によるもので、数学的に保証されるものではない。実装が形式命題を満たすことは、機械による証明で確かめる。']);
    sec('数式と記号', ['形式命題は、Lean の項から決まった規則で数学記法にして表示する。規則が無い部分は Lean の表記のまま（等幅の文字）で残し、似た記号に置き換えたり省いたりしない。数式の下に、その式に出てくる記号の読み方と意味、変数の型と範囲、参照している定義がある。定義はその場で開ける。', '生成時に、表示のもとになるモデルから元の項を組み立て直して、一致することを確かめている。この照合は、記号の説明文が適切であること、ブラウザが正しく描画することまでは確かめない。']);
    sec('図表', ['条件の構造・表・データ構造は、Lean の宣言から機械的に取り出した表示で、仕様の代わりではない。条件の「かつ」「または」は組合せであり、順序や手順を表さない。表は、有限個の入力すべてについて Lean の定義を評価したもので、入力の網羅と各行の値は生成時に Lean のカーネルが検査している。表にできない定義は、その理由を宣言のページに示す。']);
    sec('数式の作り方と、確かめている範囲', ['数式は、Lean の項から決まった規則の一覧で作る。規則は項の定数・型・インスタンスで決まり、同じ記号でも型が違えば別の規則になる。規則の無い部分は Lean の表記のまま残し、推測で数式にはしない。', '生成のたびに、表示のもとになるモデルから元の項を組み立て直して一致を確かめ、一致しない数式は表示しない。この照合の対象はモデルまでで、記号の説明文が適切か、括弧・改行を含む画面の描画が正しいかは対象ではない。', 'Lean が自動で補う引数（型の引数、型についての前提）は表示しない。省略のない形は宣言のページにある。', '括弧: 結びつきがあいまいになりうるところには必ず括弧を付ける。行に分けて表示するときは、行の左の線が 1 組の括弧を表す。']);
    sec('記号・変数・定義の説明', ['記号の説明は、変換の規則 1 つにつき 1 つの固定の文で、人が書いたものである。', '変数の意味と具体例、定義が何を表すかは、著者が Lean の説明文に書いたものをそのまま表示する。名前や型から推測はしない。書かれていなければ「書かれていない」と表示する。具体例は理解のための例で、命題の当てはまる範囲を限るものでも、証明やテストの代わりでもない。', '変数が使えるのは、それを導入した記号の後ろ、式の終わりか括弧が閉じるまでである。同じ名前で範囲の違う変数は別の変数として区別する。']);
    sec('形式仕様の中の証明と、実装についての証明', ['定理であることは、その命題が形式仕様の定義から導かれることを Lean が検査した、という意味である。検証の対象（SQL とパイプライン）がその命題を満たすことの証明は別のもので、検証報告が与えられたときにだけ表示する。与えられていなければ「検証結果未提供」と表示する（検証が行われていないという意味ではない）。']);
    sec('差分', ['比較対象が指定されている場合だけ表示する。書かれたものと構造の違い、参照関係から見た影響の可能性を示す。意味が変わったか、同じままかは示さない。']);
    page.push(h('h2', null, 'このデータについて'));
    var kv = h('dl', { class: 'kv' }, h('dt', null, 'Lean'), h('dd', null, c.lean), h('dt', null, '対象のモジュール'), h('dd', null, c.roots.join('、')));
    c.made.forEach(function (m) { add(kv, [h('dt', null, m[0]), h('dd', null, m[1])]); });
    add(kv, [h('dt', null, '表示の形'), h('dd', null, '単一の HTML ファイル（データを圧縮して内蔵し、必要になった部分だけを展開する）')]);
    page.push(kv);
    frame(P, 'about', page);
  }
  function vSymbols(P) {
    var page = [crumb(P, '記号の読み方'), h('h1', null, '記号の読み方'), h('p', { class: 'lead' }, 'このカタログの数式に出てくる記号の一覧。同じ記号でも、型が違えば意味が違う。'), h('p', null, link(route('p', P.id, 'about'), null, '数式の作り方と、括弧・改行の読み方'))];
    var groups = [];
    P.sym.forEach(function (r) { if (groups.indexOf(r.group) < 0) groups.push(r.group); });
    if (!groups.length) page.push(h('p', null, none('このカタログには記号の一覧が無い')));
    groups.forEach(function (g) {
      page.push(h('h2', null, g));
      var tb = h('table', { class: 'dt sy' }, h('tr', null, h('th', null, '記号'), h('th', null, '読み方'), h('th', null, '意味'), h('th', null, 'Lean の表記')));
      P.sym.forEach(function (r) { if (r.group === g) tb.appendChild(h('tr', null, h('td', { class: 'sym' }, r.sym), h('td', null, r.read), h('td', null, r.mean), h('td', null, r.lean ? h('code', null, r.lean) : ''))); });
      page.push(tb);
    });

    frame(P, 'symbols', page, true);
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
        if (v === 'symbols' && n === 3) return vSymbols(P);
        return vError(P, 'このアドレスに当たるページは無い。');
      }, function () { if (my === turn) vError(null, 'プロジェクト ' + seg[1] + ' を読み込めない。プロジェクト一覧から選び直してください。'); });
    }
    Promise.resolve(done).catch(function (e) { if (my === turn) vError(null, '表示中に問題が起きた: ' + (e && e.message || e)); });
  }
  window.addEventListener('hashchange', show);
  show();
})();

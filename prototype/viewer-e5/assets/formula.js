/* Viewer prototype of E5-B — formulas from the display model of the catalog (REAL data), display aliases and
 * the specification-style table (derived by the prototype), readings with mutual highlighting. */
'use strict';
function symbolRules(symbols) { var m = {}; symbols.forEach(function (s) { m[s.id] = s; }); return m; }
function segText(s) { return (s || []).map(function (x) { return typeof x === 'string' ? x : x[1]; }).join(''); }
var BINDER = { all: 1, ex: 1, lam: 1 };

/* formulaView(math, rules, {aliases: [{name, paths}]}) -> element; every sub-term carries data-path. */
function formulaView(math, R, opts) {
  opts = opts || {};
  var vars = math.vars || [], alias = {}, total = {}, nth = [];
  (opts.aliases || []).forEach(function (a) { a.paths.forEach(function (p) { alias[p] = a.name; }); });
  vars.forEach(function (x) { total[x.n] = (total[x.n] || 0) + 1; nth.push(total[x.n]); });
  function rule(id) { return R[id] || { prec: 9, sym: id, form: 'call' }; }
  function prec(n) {
    if (n.k === 'op') return rule(n.r).prec;
    if (BINDER[n.k] || (n.k === 'app' && n.r === 'ite')) return 0;
    if (n.k === 'lean' && /\s/.test(segText(n.t))) return 0;
    return 9;
  }
  function sp(cls, path) { var e = h('span', { class: cls }); if (path) e.setAttribute('data-path', path); for (var i = 2; i < arguments.length; i++) add(e, arguments[i]); return e; }
  function mo(t, r) { var e = h('span', { class: 'fo' }, t); if (r) e.setAttribute('data-rule', r); return e; }
  function v(id) {
    var x = vars[id], e = h('span', { class: 'fv' }, x ? x.n : '?');
    if (x && total[x.n] > 1) e.appendChild(h('sub', null, String(nth[id])));
    return e;
  }
  function par(n, p, need) { var r = inl(n, p); return need ? sp('fp', null, mo('('), r, mo(')')) : r; }
  function item(n, p) { return par(n, p, prec(n) === 0); }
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
  function inl(n, p) {
    var r, ru, a, b, ia, ib;
    if (alias[p]) return sp('fa', p, alias[p]);
    switch (n.k) {
      case 'var': return sp('ft', p, n.v == null || !vars[n.v] ? '?' : v(n.v));
      case 'const': r = sp('fc', p, n.t); r.setAttribute('data-const', n.n); return r;
      case 'num': return sp('fn', p, n.t);
      case 'str': return sp('fs', p, JSON.stringify(n.t));
      case 'lean': return sp('fl', p, segText(n.t));
      case 'proj': r = sp('ft', p, par(n.c[0], p + '.0', prec(n.c[0]) < 9), mo('.'), h('span', { class: 'fc' }, n.f)); return r;
      case 'all': case 'ex':
        return sp('ft', p, mo(rule(n.k).sym, n.k), v(n.v), mo(' : '), h('span', { class: 'fl' }, segText(vars[n.v].ty)), mo(', '), inl(n.c[0], p + '.0'));
      case 'lam':
        return sp('ft', p, v(n.v), mo(' : '), h('span', { class: 'fl' }, segText(vars[n.v].ty)), mo(' ↦ ', 'lam'), inl(n.c[0], p + '.0'));
      case 'app':
        if (n.r === 'ite') return sp('ft', p, h('span', { class: 'fk' }, 'if '), item(n.c[0], p + '.0'), h('span', { class: 'fk' }, ' then '), item(n.c[1], p + '.1'), h('span', { class: 'fk' }, ' else '), item(n.c[2], p + '.2'));
        r = sp('ft', p, par(n.f, p + '.f', prec(n.f) < 9));
        if (n.c.length) { add(r, mo('(')); n.c.forEach(function (c, i) { if (i) add(r, mo(', ')); add(r, item(c, p + '.' + i)); }); add(r, mo(')')); }
        return r;
      case 'op':
        ru = rule(n.r);
        if (ru.form === 'infix' || ru.form === 'infixrev') {
          ia = ru.form === 'infix' ? 0 : 1; ib = 1 - ia; a = n.c[ia]; b = n.c[ib];
          return sp('ft', p, par(a, p + '.' + ia, prec(a) <= ru.prec), mo(' ' + ru.sym + ' ', n.r), par(b, p + '.' + ib, prec(b) <= ru.prec));
        }
        if (ru.form === 'prefix') return sp('ft', p, mo(ru.sym, n.r), par(n.c[0], p + '.0', prec(n.c[0]) < 9));
        if (ru.form === 'abs') return sp('ft', p, mo('|', n.r), item(n.c[0], p + '.0'), mo('|'));
        if (ru.form === 'word') return sp('fk', p, ru.sym);
        r = sp('ft', p, mo(ru.form === 'list' ? '[' : '('));
        (n.c || []).forEach(function (c, i) { if (i) add(r, mo(', ')); add(r, item(c, p + '.' + i)); });
        add(r, mo(ru.form === 'list' ? ']' : ')'));
        return r;
    }
    return sp('fl', p, '?');
  }
  /* Long formulas are laid out in rows; a rule at the left of a row stands for parentheses around it. */
  function blk(n, p) {
    var box, cur, cp, rows, ru;
    if (alias[p]) return h('div', { class: 'f-line' }, inl(n, p));
    if (BINDER[n.k]) {
      box = h('div', { class: 'f-q' }); box.setAttribute('data-path', p); cur = n; cp = p;
      while (BINDER[cur.k] && !alias[cp]) {
        box.appendChild(h('div', { class: 'f-b' }, cur.k === 'lam' ? null : mo(rule(cur.k).sym, cur.k), v(cur.v), ' : ', h('span', { class: 'fl' }, segText(vars[cur.v].ty)), cur.k === 'lam' ? ' ↦' : ' ,'));
        cur = cur.c[0]; cp += '.0';
      }
      box.appendChild(blk(cur, cp));
      return box;
    }
    if (n.k === 'op' && (n.r === 'imp' || n.r === 'and' || n.r === 'or' || n.r === 'iff') && size(n) > 56) {
      ru = rule(n.r); rows = []; cur = n; cp = p;
      if (n.r === 'iff') { rows.push([n.c[0], p + '.0']); cur = n.c[1]; cp = p + '.1'; }
      else while (cur.k === 'op' && cur.r === n.r && !alias[cp]) { rows.push([cur.c[0], cp + '.0']); cur = cur.c[1]; cp += '.1'; }
      rows.push([cur, cp]);
      box = h('div', { class: 'f-rows' }); box.setAttribute('data-path', p);
      rows.forEach(function (r, i) {
        box.appendChild(h('div', { class: 'f-row' }, h('span', { class: 'f-sym' }, i ? ru.sym : ''), h('div', { class: prec(r[0]) <= ru.prec ? 'f-grp' : null }, blk(r[0], r[1]))));
      });
      return box;
    }
    return h('div', { class: 'f-line' }, inl(n, p));
  }
  return h('div', { class: 'formula', lang: 'en' }, blk(math.m, 'r'));
}

/* The term at a path of the model (for showing what an alias stands for). */
function termAt(m, path) {
  var n = m, parts = path.split('.').slice(1), i;
  for (i = 0; i < parts.length; i++) n = parts[i] === 'f' ? n.f : n.c[Number(parts[i])];
  return n;
}

/* Specification-style table (issue #4): only for "∀ …, e1 = v1 ∧ e2 = v2 ∧ …". Anything else is not a table. */
function specRows(math) {
  var n = math.m, p = 'r', binders = [], rows = [], cur, cp;
  while (n.k === 'all') { binders.push(n.v); n = n.c[0]; p += '.0'; }
  cur = n; cp = p;
  while (cur.k === 'op' && cur.r === 'and') { rows.push([cur.c[0], cp + '.0']); cur = cur.c[1]; cp += '.1'; }
  rows.push([cur, cp]);
  if (rows.length < 2 || !rows.every(function (r) { return r[0].k === 'op' && r[0].r === 'eq'; })) return null;
  return { binders: binders, rows: rows };
}
function specTable(math, R, aliases) {
  var s = specRows(math);
  if (!s) return null;
  function one(n, p) { return formulaView({ m: n, vars: math.vars }, R, { aliases: rebase(aliases, p) }); }
  /* paths of the aliases are absolute; a sub-term rendered alone starts at 'r' again */
  function rebase(as, p) {
    return (as || []).map(function (a) {
      return { name: a.name, paths: a.paths.filter(function (x) { return x === p || x.indexOf(p + '.') === 0; }).map(function (x) { return 'r' + x.slice(p.length); }) };
    });
  }
  var t = h('table', { class: 'spec' }, h('thead', null, h('tr', null, h('th', null, '項目'), h('th', null, '等しくなければならない値'))));
  var body = h('tbody');
  s.rows.forEach(function (r) {
    var tr = h('tr', null, h('td', null, one(r[0].c[0], r[1] + '.0')), h('td', null, one(r[0].c[1], r[1] + '.1')));
    tr.setAttribute('data-path', r[1]);
    body.appendChild(tr);
  });
  t.appendChild(body);
  var names = s.binders.map(function (id) { return math.vars[id].n; }).join('、');
  return h('div', { class: 'spec-wrap' },
    h('p', { class: 'spec-lead' }, names ? 'どの ' + names + ' についても、' : '', '次の ', h('strong', null, String(s.rows.length) + ' 行すべて'), ' が成り立つ（行の順序に意味は無い）。'),
    t);
}

/* A reading: a tree of phrases. Each phrase says who wrote it (rule of the viewer, author, original notation). */
function readingView(tree) {
  function phrase(parts) {
    var e = h('span', { class: 'rd-text' });
    (parts || []).forEach(function (x) {
      e.appendChild(h('span', { class: 'rd-' + (x.by || 'mechanical'), title: x.by === 'author' ? '著者が Lean に書いた説明から取った語' : x.by === 'raw' ? '読み下しの規則が無い部分（元の表記）' : null }, x.t));
    });
    return e;
  }
  function node(n) {
    var li = h('li', { class: 'rd-node rd-k-' + n.k, tabindex: '0' }, phrase(n.text));
    if (n.pos) li.setAttribute('data-pos', n.pos.join(' '));
    if (n.note) li.appendChild(h('span', { class: 'rd-note' }, n.note));
    if (n.c && n.c.length) { var ul = h('ul', { class: 'rd-list' }); n.c.forEach(function (c) { ul.appendChild(node(c)); }); li.appendChild(ul); }
    return li;
  }
  var box = h('div', { class: 'reading' }, h('ul', { class: 'rd-list rd-root' }, node(tree)));
  if (tree.where) box.appendChild(h('p', { class: 'rd-where' }, phrase(tree.where)));
  return box;
}

/* Mutual highlighting inside one container: a phrase of the reading <-> the sub-terms it reads. */
function linkHighlight(container) {
  function clear() { Array.prototype.forEach.call(container.querySelectorAll('.hl'), function (e) { e.classList.remove('hl'); }); }
  function under(path, pos) { return path === pos || path.indexOf(pos + '.') === 0; }
  function fromReading(li) {
    clear();
    var pos = (li.getAttribute('data-pos') || '').split(' ');
    li.classList.add('hl');
    Array.prototype.forEach.call(container.querySelectorAll('[data-path]'), function (e) {
      var p = e.getAttribute('data-path');
      if (pos.some(function (x) { return x === p; })) e.classList.add('hl');
    });
    Array.prototype.forEach.call(container.querySelectorAll('[data-tok]'), function (e) {
      if (pos.indexOf(e.getAttribute('data-tok')) >= 0) e.classList.add('hl');
    });
  }
  function fromFormula(el) {
    clear();
    var p = el.getAttribute('data-path') || el.getAttribute('data-tok'), best = null, bestLen = -1;
    Array.prototype.forEach.call(container.querySelectorAll('.rd-node[data-pos]'), function (li) {
      li.getAttribute('data-pos').split(' ').forEach(function (x) {
        if (under(p, x) && x.length > bestLen) { best = li; bestLen = x.length; }
      });
    });
    if (best) { best.classList.add('hl'); el.classList.add('hl'); }
  }
  container.addEventListener('mouseover', function (ev) {
    var t = ev.target, li = t.closest ? t.closest('.rd-node[data-pos]') : null, f;
    if (li && container.contains(li)) { fromReading(li); return; }
    f = t.closest ? t.closest('[data-path],[data-tok]') : null;
    if (f && container.contains(f)) fromFormula(f);
  });
  container.addEventListener('focusin', function (ev) { var li = ev.target.closest('.rd-node[data-pos]'); if (li) fromReading(li); });
  container.addEventListener('mouseleave', clear);
}
function tokenLine(tokens) {
  var e = h('div', { class: 'formula f-line', lang: 'en' });
  tokens.forEach(function (t) { var s = h('span', { class: 'ft' }, t.t); s.setAttribute('data-tok', t.id); e.appendChild(s); });
  return e;
}

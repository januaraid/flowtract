/* Viewer prototype of E5-B — formulas from the display model (the JSON of the catalog formula), and the
 * readings of the read-back research prototype rendered segment by segment as they were given: no word of a
 * reading is written, changed or reordered here. Paths are those of the research output: '' is the root,
 * '/0', '/1' the children, '/f' the function of an application. */
'use strict';
function symbolRules(symbols) { var m = Object.create(null); symbols.forEach(function (s) { m[s.id] = s; }); return m; }
function segText(s) { return (s || []).map(function (x) { return typeof x === 'string' ? x : x[1]; }).join(''); }
var BINDER = M({ all: 1, ex: 1, lam: 1 });

/* formulaView(math, rules, {aliases: {path: label}}) -> element; every sub-term carries data-path. */
function formulaView(math, R, opts) {
  opts = opts || {};
  var vars = math.vars || [], alias, total = Object.create(null), nth = [];
  alias = opts.aliases || {};
  vars.forEach(function (x) { total[x.n] = (total[x.n] || 0) + 1; nth.push(total[x.n]); });
  function rule(id) { return R[id] || { prec: 9, sym: id, form: 'call' }; }
  function prec(n) {
    if (n.k === 'op') return rule(n.r).prec;
    if (BINDER[n.k] || (n.k === 'app' && n.r === 'ite')) return 0;
    if (n.k === 'lean' && /\s/.test(segText(n.t))) return 0;
    return 9;
  }
  function sp(cls, path) { var e = h('span', { class: cls }); if (path != null) e.setAttribute('data-path', path); for (var i = 2; i < arguments.length; i++) add(e, arguments[i]); return e; }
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
      case 'proj': r = sp('ft', p, par(n.c[0], p + '/0', prec(n.c[0]) < 9), mo('.'), h('span', { class: 'fc' }, n.f)); return r;
      case 'all': case 'ex':
        return sp('ft', p, mo(rule(n.k).sym, n.k), v(n.v), mo(' : '), h('span', { class: 'fl' }, segText(vars[n.v].ty)), mo(', '), inl(n.c[0], p + '/0'));
      case 'lam':
        return sp('ft', p, v(n.v), mo(' : '), h('span', { class: 'fl' }, segText(vars[n.v].ty)), mo(' ↦ ', 'lam'), inl(n.c[0], p + '/0'));
      case 'app':
        if (n.r === 'ite') return sp('ft', p, h('span', { class: 'fk' }, 'if '), item(n.c[0], p + '/0'), h('span', { class: 'fk' }, ' then '), item(n.c[1], p + '/1'), h('span', { class: 'fk' }, ' else '), item(n.c[2], p + '/2'));
        r = sp('ft', p, par(n.f, p + '/f', prec(n.f) < 9));
        if (n.c.length) { add(r, mo('(')); n.c.forEach(function (c, i) { if (i) add(r, mo(', ')); add(r, item(c, p + '/' + i)); }); add(r, mo(')')); }
        return r;
      case 'op':
        ru = rule(n.r);
        if (ru.form === 'infix' || ru.form === 'infixrev') {
          ia = ru.form === 'infix' ? 0 : 1; ib = 1 - ia; a = n.c[ia]; b = n.c[ib];
          return sp('ft', p, par(a, p + '/' + ia, prec(a) <= ru.prec), mo(' ' + ru.sym + ' ', n.r), par(b, p + '/' + ib, prec(b) <= ru.prec));
        }
        if (ru.form === 'prefix') return sp('ft', p, mo(ru.sym, n.r), par(n.c[0], p + '/0', prec(n.c[0]) < 9));
        if (ru.form === 'abs') return sp('ft', p, mo('|', n.r), item(n.c[0], p + '/0'), mo('|'));
        if (ru.form === 'word') return sp('fk', p, ru.sym);
        r = sp('ft', p, mo(ru.form === 'list' ? '[' : '('));
        (n.c || []).forEach(function (c, i) { if (i) add(r, mo(', ')); add(r, item(c, p + '/' + i)); });
        add(r, mo(ru.form === 'list' ? ']' : ')'));
        return r;
    }
    return sp('fl', p, '?');
  }
  /* Long formulas are laid out in rows; a rule at the left of a row stands for parentheses around it. */
  function blk(n, p) {
    var box, cur, cp, rows, ru, line;
    if (alias[p]) return h('div', { class: 'f-line' }, inl(n, p));
    if (BINDER[n.k]) {
      box = h('div', { class: 'f-q' }); cur = n; cp = p;
      while (BINDER[cur.k] && !alias[cp]) {
        line = h('div', { class: 'f-b' }, cur.k === 'lam' ? null : mo(rule(cur.k).sym, cur.k), v(cur.v), ' : ', h('span', { class: 'fl' }, segText(vars[cur.v].ty)), cur.k === 'lam' ? ' ↦' : ' ,');
        line.setAttribute('data-path', cp); box.appendChild(line);
        cur = cur.c[0]; cp += '/0';
      }
      box.appendChild(blk(cur, cp));
      return box;
    }
    if (n.k === 'op' && (n.r === 'imp' || n.r === 'and' || n.r === 'or' || n.r === 'iff') && size(n) > 56) {
      ru = rule(n.r); rows = []; cur = n; cp = p;
      if (n.r === 'iff') { rows.push([n.c[0], p + '/0']); cur = n.c[1]; cp = p + '/1'; }
      else while (cur.k === 'op' && cur.r === n.r && !alias[cp]) { rows.push([cur.c[0], cp + '/0']); cur = cur.c[1]; cp += '/1'; }
      rows.push([cur, cp]);
      box = h('div', { class: 'f-rows' }); box.setAttribute('data-path', p);
      rows.forEach(function (r, i) {
        box.appendChild(h('div', { class: 'f-row' }, h('span', { class: 'f-sym' }, i ? ru.sym : ''), h('div', { class: prec(r[0]) <= ru.prec ? 'f-grp' : null }, blk(r[0], r[1]))));
      });
      return box;
    }
    return h('div', { class: 'f-line' }, inl(n, p));
  }
  return h('div', { class: 'formula', lang: 'en' }, blk(math.m, ''));
}


/* ---- readings of the read-back research prototype -------------------------------------------------- */
var RB_CLASS = M({
  A: 'A: 固定の言い回しだけで読めた',
  B1: 'B1: 仕様の定義を名前で呼んでいる。呼んだ定義はどれも、著者の「意味」の記述を持つ',
  B2: 'B2: 仕様の定義を名前で呼んでいる。「意味」の記述の無い定義が含まれる',
  C: 'C: 一部が Lean の表記のまま残っている',
  D: 'D: 読み下し無し'
});
var RD_C = M({ named: 'rd-sub rd-c-named', 'var': 'rd-sub rd-c-var', fixed: 'rd-sub rd-c-fixed', lit: 'rd-sub rd-c-lit', lean: 'rd-sub rd-c-lean', benign: 'rd-sub rd-c-benign' });
var RD_K = M({ forall: 'rd-line rd-k-forall', atom: 'rd-line rd-k-atom', or: 'rd-line rd-k-or', exists: 'rd-line rd-k-exists', iff: 'rd-line rd-k-iff', and: 'rd-line rd-k-and', tele: 'rd-line rd-k-tele',
  'forall-step': 'rd-line rd-k-forall-step', premises: 'rd-line rd-k-premises', conclusion: 'rd-line rd-k-conclusion', not: 'rd-line rd-k-not', 'premise-named': 'rd-line rd-k-premise-named', term: 'rd-line rd-k-term' });
function rbUnknown(what, v) { return h('span', { class: 'rd-why' }, '〔不明な種類（' + what + '）: ', h('code', null, typeof v === 'string' ? v : JSON.stringify(v)), '。この試作は描画の規則を持たないので、そのまま出す〕'); }
/* the path of the main formula a reading path belongs to (inside an unfolded definition: the unfolded term) */
function rbFormulaPath(p) { var i = p.indexOf('!'); return i < 0 ? p : p.slice(0, i).replace(/\/$/, ''); }
function rbAliasPaths(rec) {
  var out = Object.create(null), labels = Object.create(null);
  (rec.aliases || []).forEach(function (a) { labels[a.id] = a.label; });
  function segs(ss) { (ss || []).forEach(function (s) {
    if (s.t === 'sub') segs(s.segs);
    else if (s.t === 'alias') { if (s.inner && s.inner.path != null && s.inner.path.indexOf('!') < 0) out[s.inner.path] = labels[s.id] || ('【式' + s.id + '】'); }
  }); }
  function node(n) { segs(n.head); (n.items || []).forEach(node); }
  if (rec.reading) node(rec.reading);
  return out;
}
/* segments, exactly in the given order */
function rbSegs(parent, segs, ctx) {
  (segs || []).forEach(function (s) {
    var e;
    switch (s.t) {
      case 'fixed': textInto(parent, s.s); break;
      case 'var': parent.appendChild(h('span', { class: 'rd-var' }, s.s)); break;
      case 'const': parent.appendChild(h('span', { class: 'rd-const', title: s.n }, s.s)); break;
      case 'lit': parent.appendChild(h('span', { class: 'rd-lit' }, s.s)); break;
      case 'type': parent.appendChild(h('span', { class: 'rd-type' }, s.s)); break;
      case 'lean':
        parent.appendChild(h('span', { class: 'rd-raw', lang: 'en' }, s.s));
        parent.appendChild(h('span', { class: 'rd-why' }, '〔この部分は Lean の表記のまま。理由のコード: ', h('code', null, s.why), '〕'));
        break;
      case 'sub':
        e = h('span', { class: pick(RD_C, s.cls, 'rd-sub') });
        if (!ctx.noPath) e.setAttribute('data-rp', s.path);
        rbSegs(e, s.segs, ctx); parent.appendChild(e); break;
      case 'alias':
        if (ctx.unalias) { rbSegs(parent, [s.inner], ctx); break; }
        e = h('span', { class: 'fa' }, ctx.labels[s.id] || ('【式' + s.id + '】'));
        if (!ctx.noPath && s.inner && s.inner.path != null) e.setAttribute('data-rp', s.inner.path);
        parent.appendChild(e); break;
      default: parent.appendChild(rbUnknown('句', s && s.t)); parent.appendChild(h('span', { class: 'rd-raw' }, JSON.stringify(s)));
    }
  });
}
/* a node as a block: its line, its nested lines, and (folded by default) the unfolded definition */
function rbBlock(n, ctx) {
  var out = [], line, ul, d;
  if (!n || typeof n !== 'object') return [h('div', { class: 'rd-line' }, rbUnknown('節', n))];
  if (!has(RD_K, n.kind)) out.push(h('div', { class: 'rd-line' }, rbUnknown('節', n.kind)));
  if (n.kind === 'tele' || !(n.head && n.head.length)) {
    (n.items || []).forEach(function (c) { out = out.concat(rbBlock(c, ctx)); });
    return out;
  }
  line = h('div', { class: pick(RD_K, n.kind, 'rd-line') });
  if (!ctx.noPath) line.setAttribute('data-rp', n.path);
  rbSegs(line, n.head, ctx);
  out.push(line);
  if (n.items && n.items.length) {
    ul = h('ul', { class: 'rd-items' });
    n.items.forEach(function (c) {
      var li = h('li');
      if (!(c.head && c.head.length)) { li.appendChild(h('div', { class: 'rd-line' }, ctx.phrases.nested)); li.appendChild(h('div', { class: 'rd-in' }, rbBlock(c, ctx))); }
      else add(li, rbBlock(c, ctx));
      ul.appendChild(li);
    });
    out.push(ul);
  }
  if (n.expand) {
    d = h('details', { class: 'rd-expand' }, h('summary', null, h('span', { class: 'rd-const' }, n.expand.definition), ctx.phrases.unfold));
    d.appendChild(h('div', { class: 'rd-in' }, rbBlock(n.expand.reading, ctx)));
    d.appendChild(h('details', { class: 'orig' }, h('summary', null, '展開した定義の Lean の表記'), h('pre', { class: 'lean', lang: 'en' }, n.expand.lean)));
    if (ctx.openAll) d.open = true;
    out.push(d);
  }
  return out;
}
function rbIndex(rec) {   /* pre-order numbering of the reading, the same walk as build.py (_number) */
  var arr = [];
  function walk(n) { arr.push(n); (n.items || []).forEach(walk); if (n.expand) walk(n.expand.reading); }
  if (rec.reading) walk(rec.reading);
  return arr;
}
var RB_Q = M({ parameter: '引数', all: 'すべての', 'all-in': '…に現れるすべての' });
function rbTable(rec, ctx) {
  var t = rec.table, idx = rbIndex(rec), box = h('div', { class: 'rb-table' });
  function nodes(list) {
    var ol = h('ol', { class: 'rd-items rd-num' });
    (list || []).forEach(function (n) { if (n.ref != null) n = idx[n.ref]; ol.appendChild(h('li', null, rbBlock(n, ctx))); });
    return ol;
  }
  if (t.things && t.things.length) {
    var tb = h('tbody');
    t.things.forEach(function (x) {
      var range = h('span'); if (x.range) rbSegs(range, [x.range], ctx);
      tb.appendChild(h('tr', null, h('td', null, has(RB_Q, x.quantifier) ? RB_Q[x.quantifier] : String(x.quantifier)), h('td', null, h('span', { class: 'rd-var' }, x.name)), h('td', null, h('span', { class: 'rd-type' }, x.type)),
        h('td', null, x.range ? range : h('span', { class: 'dim' }, '—')),
        h('td', { class: 'by-author' }, x.author && x.author.role ? inline(h('span'), x.author.role) : h('span', { class: 'dim' }, '書かれていない'), x.author && x.author.ex ? h('div', { class: 'dim' }, '例: ', inline(h('span'), x.author.ex)) : null),
        h('td', { class: 'by-author' }, x.typeAuthor && x.typeAuthor.mean ? longText(x.typeAuthor.mean, 90) : h('span', { class: 'dim' }, '書かれていない'))));
    });
    box.appendChild(h('div', { class: 'part-k' }, '対象'));
    box.appendChild(h('div', { class: 'scroll-x' }, h('table', { class: 'plain' }, h('thead', null, h('tr', null, h('th', null, '種類'), h('th', null, '名前'), h('th', null, '型'), h('th', null, '範囲'),
      h('th', { class: 'by-author' }, '役割（著者の記述）'), h('th', { class: 'by-author' }, '型の意味（著者の記述）'))), tb)));
  }
  if (t.premises && t.premises.length) { box.appendChild(h('div', { class: 'part-k' }, '前提')); box.appendChild(nodes(t.premises)); }
  if (t.equations && t.equations.length) {
    var eb = h('tbody');
    t.equations.forEach(function (r) {
      var a = h('td'), b = h('td'), tr = h('tr', null, a, b);
      rbSegs(a, [r.item], ctx); rbSegs(b, [r.expected], ctx); tr.setAttribute('data-rp', r.path); eb.appendChild(tr);
    });
    box.appendChild(h('div', { class: 'part-k' }, '結論（すべての行が成り立つ）'));
    box.appendChild(h('div', { class: 'scroll-x' }, h('table', { class: 'spec' }, h('thead', null, h('tr', null, h('th', null, '項目'), h('th', null, '期待値'))), eb)));
  } else if (t.conclusions && t.conclusions.length) {
    box.appendChild(h('div', { class: 'part-k' }, '結論' + (t.conclusionIsConjunction ? '（すべてが成り立つ）' : '')));
    box.appendChild(nodes(t.conclusions));
  }
  return box;
}
/* The whole panel of one record: checks, reading (folded / unfolded, aliases on / off), table form, other
 * forms, and the formula of the same display model with mutual highlighting. */
function rbPanel(rec, R, opts) {
  opts = opts || {};
  var st = { openAll: false, unalias: false }, labels = Object.create(null), box = h('div', { class: 'rb' }), body = h('div');
  (rec.aliases || []).forEach(function (a) { labels[a.id] = a.label; });
  var hasExpand = (rec.stats || {}).unfolded > 0, hasAlias = (rec.aliases || []).length > 0;
  function ctx(extra) { var c = { labels: labels, phrases: D.readings.phrases, openAll: st.openAll, unalias: st.unalias }; if (extra) c.noPath = true; return c; }
  function draw() {
    body.textContent = '';
    var read = h('div', { class: 'reading' });
    if (rec.frame) read.appendChild(h('p', { class: 'rd-frame' }, rec.frame));
    if (rec.parameterLine) read.appendChild(h('div', { class: 'rd-line' }, rec.parameterLine));
    add(read, rbBlock(rec.reading, ctx()));
    if (hasAlias && !st.unalias) {
      var lg = h('div', { class: 'rd-legend' }, h('div', null, 'ここで、次の別名を使う（表示上の略記であり、命題の一部ではない）。'));
      rec.aliases.forEach(function (a) { var l = h('div', null, h('span', { class: 'fa' }, a.label), ' ＝ '); rbSegs(l, [a.reading], ctx(true)); lg.appendChild(l); });
      read.appendChild(lg);
    }
    body.appendChild(read);
    body.appendChild(rbNames(rec));
    var eq = rec.table && rec.table.equations && rec.table.equations.length;
    var td = h('details', { class: 'rb-more' }, h('summary', null, '表形式（対象・前提・結論）'), rbTable(rec, ctx()));
    if (eq) td.open = true;
    body.appendChild(td);
    if (!opts.noFormula && rec.formula && rec.formula.m) {
      var fd = h('details', { class: 'rb-more' }, h('summary', null, '数式（同じ表示モデル。読み下しの句と相互に強調される）'), formulaView(rec.formula, R, { aliases: st.unalias ? {} : rbAliasPaths(rec) }));
      if (state.level >= 2 || opts.openFormula) fd.open = true;
      body.appendChild(fd);
    }
    body.appendChild(h('details', { class: 'rb-more' }, h('summary', null, 'ほかの形（逐語の形、テキスト）'),
      h('div', { class: 'part-k' }, '逐語の形（調査の出力 linearText そのまま。引数の行があればその行、逐語の読み下しの 1 行、使っている別名の定義の行、名前の一覧の行）'), h('p', { class: 'rd-linear' }, longText(rec.linearText || '', 600)),
      h('div', { class: 'part-k' }, 'テキスト（定義を展開しない）'), h('pre', { class: 'rd-plain' }, rec.text || ''),
      h('div', { class: 'part-k' }, 'テキスト（定義をすべて展開）'), h('pre', { class: 'rd-plain' }, rec.textUnfolded || ''),
      h('div', { class: 'part-k' }, 'Lean が表示する文'), h('pre', { class: 'lean', lang: 'en' }, rec.lean || '')));
  }
  var cls = (rec.stats || {}).class || 'D', reasons = Object.keys((rec.stats || {}).reasons || {}), without = rec.constantsWithoutAuthorMeaning || [], dist = rec.distributionConstantsWithoutPhrase || [];
  var ck = rec.checks || {};
  /* a fact about the reading, not a verdict of a verification: never in the colours of a verdict */
  function flag(ok, label) { return h('span', { class: ok ? 'st st-plain' : 'st st-warn' }, label + (ok ? ': 一致' : ': 不一致')); }
  box.appendChild(h('div', { class: 'rb-head' }, h('strong', null, '機械的に導出した読み下し'), h('span', { class: 'dim' }, '（調査用の試作の出力。製品機能ではない）'), prov('readback')));
  box.appendChild(h('div', { class: 'rb-checks' },
    flag(ck.displayModelReadBack === true, '読み戻しの照合: 表示モデル'), flag(ck.readingModelReadBack === true, '読み戻しの照合: 読み下しモデル'),
    h('span', { class: 'st st-plain' }, has(RB_CLASS, cls) ? RB_CLASS[cls] : '不明な区分: ' + String(cls)),
    reasons.length ? h('span', { class: 'st st-warn' }, h('span', { class: 'st-m' }, '!'), 'Lean の表記のまま残った部分の理由: ' + reasons.map(function (k) { return k + ' ×' + rec.stats.reasons[k]; }).join('、')) : null,
    h('details', { class: 'orig' }, h('summary', null, '照合が示すこと・示さないこと'), h('p', null, '照合は、読み下しの構造が元の項に戻ることを確かめる。言い回しの表の文面、著者の記述と命題の一致、読み下しが意図どおりに読めることは、照合の対象ではない。'),
      dist.length ? h('p', null, '言い回しが無く、名前のまま出している Lean 標準の定義（' + dist.length + '。調査の出力による）: ', h('span', { lang: 'en' }, longText(dist.join('、'), 300))) : null,
      without.length ? h('p', null, '「意味」の記述の無い定義（' + without.length + '）: ', h('span', { lang: 'en' }, longText(without.join('、'), 300))) : null,
      rec.measure ? h('p', null, '大きさ: 展開しない形で ' + rec.measure.lines + ' 行（最も長い行は ' + rec.measure.longest + ' 文字）、すべて展開すると ' + rec.measure.linesUnfolded + ' 行。') : null)));
  var bar = h('div', { class: 'variant' });
  if (hasExpand) bar.appendChild(h('button', { type: 'button', class: 'chip', 'aria-pressed': 'false', onclick: function (ev) { st.openAll = !st.openAll; ev.target.classList.toggle('on', st.openAll); ev.target.setAttribute('aria-pressed', String(st.openAll)); draw(); } }, '定義の展開をすべて開く（' + rec.stats.unfolded + '）'));
  if (hasAlias) bar.appendChild(h('button', { type: 'button', class: 'chip', 'aria-pressed': 'false', onclick: function (ev) { st.unalias = !st.unalias; ev.target.classList.toggle('on', st.unalias); ev.target.setAttribute('aria-pressed', String(st.unalias)); draw(); } }, '別名を使わずに表示'));
  if (hasExpand || hasAlias) box.appendChild(bar);
  box.appendChild(body);
  draw();
  rbHighlight(box);
  return box;
}
/* The names of a reading: the list of the research output (`names`: the name shown and the full name), always
 * visible, because two readings can differ in nothing but the full name of a constant. Below it, what the page
 * itself picked from the segments: constants and constants inside types whose full name is not in that list. */
function rbNames(rec) {
  var names = rec.names || [], listed = Object.create(null), extra = Object.create(null), keys;
  names.forEach(function (n) { listed[n.full] = 1; });
  (function walk(o) {
    if (!o || typeof o !== 'object') return;
    if (Array.isArray(o)) { o.forEach(walk); return; }
    if (o.t === 'const' && typeof o.n === 'string' && !listed[o.n] && o.n !== o.s) extra[o.n] = String(o.s);
    if (o.t === 'type') (o.parts || []).forEach(function (p) { if (Array.isArray(p) && typeof p[0] === 'string' && !listed[p[0]] && p[0] !== p[1]) extra[p[0]] = String(p[1]); });
    Object.keys(o).forEach(function (k) { walk(o[k]); });
  })([rec.reading, rec.aliases]);
  keys = Object.keys(extra).sort();
  var d = h('details', { class: 'rb-names' }, h('summary', null, String(D.readings.phrases.names || 'この読み下しに出る名前： ').replace(/[：:]\s*$/, '') + ' — ' + names.length + ' 件'));
  d.open = true;
  if (!names.length) d.appendChild(h('p', { class: 'dim' }, '調査の出力の名前の一覧は空である（短い名前で出している定数が無い）。'));
  else {
    var ul = h('ul', { class: 'rb-namelist', lang: 'en' });
    names.forEach(function (n) { ul.appendChild(h('li', null, h('span', { class: 'rd-const' }, String(n.short)), ' ＝ ', h('code', null, String(n.full)))); });
    d.appendChild(ul);
    d.appendChild(h('p', { class: 'dim' }, '調査の出力の一覧（そのまま）。読み下しの文が同じに見える 2 つの命題は、ここで見分ける。読み下しの中の短い名前が同じでも、完全な名前が違えば別の定義である。'));
  }
  var ln = rec.leanNames || [];
  if (ln.length) {
    var ul3 = h('ul', { class: 'rb-namelist', lang: 'en' });
    ln.forEach(function (n) { ul3.appendChild(h('li', null, h('code', null, String(n)))); });
    d.appendChild(h('p', { class: 'rb-nameshead' }, String(D.readings.phrases['lean-names'] || 'Lean 記法の部分に出る名前（完全な名前）： ').replace(/[：:]\s*$/, '') + ' — ' + ln.length + ' 件'));
    d.appendChild(ul3);
    d.appendChild(h('p', { class: 'dim' }, '調査の出力の一覧（leanNames。そのまま）。Lean の表記のまま出した部分や型の中の定数で、完全な名前が文に出ていないもの。'));
  }
  if (typeof rec.said === 'number' || Array.isArray(rec.notationSteps)) d.appendChild(h('p', { class: 'dim' }, '調査の出力による数: 書かれていないのに読み下しが言っている箇所（said） ' + (typeof rec.said === 'number' ? rec.said : '記載なし') + '。Lean の表記の部分のうち、Lean の普通の印字では読み戻せず、途中の段階の印字で読み戻せたもの・すべてを明示した印字でだけ読み戻せたもの（notationSteps） ' + (Array.isArray(rec.notationSteps) ? rec.notationSteps.map(String).join('・') : '記載なし') + '。'));
  if (keys.length) {
    var ul2 = h('ul', { class: 'rb-namelist', lang: 'en' });
    keys.forEach(function (k) { ul2.appendChild(h('li', null, h('span', { class: 'rd-type' }, extra[k]), ' ＝ ', h('code', null, k))); });
    d.appendChild(h('details', { class: 'orig' }, h('summary', null, '上の一覧に無い完全な名前（' + keys.length + '。この試作のページが、句のデータから拾ったもの。型の表記の中の定数など）'), ul2));
  }
  return d;
}
/* A record of the research output that has no reading (`reading: null` with the reason `none`): shown with the reason
   and the part the research output names, never as an empty panel. The reason words are fixed, by allow-list. */
var RB_NONE = M({ 'notation-does-not-read-back': 'Lean の表記のまま出すはずの部分が、どの明示の段階でも元の項に読み戻せなかった', 'reading-not-checked': '読み下しが言わないで済ませる箇所の復元の検査が最後まで走らなかった。または（part がある場合）、その形の文が、検査が「言う」と決めた箇所をそのとおりに載せていなかった', 'names-not-unique': '印字した文の中で、1 つの名前が 2 つのものに使われていた' });
function rbNoReading(rec) {
  var code = String(rec.none == null ? '' : rec.none);
  return h('div', { class: 'rb rb-none' }, h('strong', null, '読み下し無し'), ' — 調査の出力は、この命題に読み下しを与えていない。理由（調査の出力のコード）: ', h('code', null, visible(code) || '記載なし'),
    has(RB_NONE, code) ? '（' + RB_NONE[code] + '。この説明の文は試作のページのもの）' : '（この試作は、このコードの説明を持たない）',
    rec.part != null ? h('div', null, '調査の出力が挙げる部分（part）: ', h('code', { lang: 'en' }, visible(String(rec.part)))) : null,
    h('div', { class: 'dim' }, '読み下しが無いので、この命題は Lean の文そのもので確かめる。'));
}
function rbMissing(name, why) {
  return h('div', { class: 'rb rb-none' }, h('strong', null, '読み下し無し'), ' — ', why || 'この命題の記録は、この試作に埋め込んだ調査の出力に無い。', name ? h('code', null, name) : null);
}
/* Mutual highlighting inside one panel: a phrase of the reading <-> the sub-term of the formula at the same path. */
function rbHighlight(box) {
  function clear() { Array.prototype.forEach.call(box.querySelectorAll('.hl'), function (e) { e.classList.remove('hl'); }); }
  function all(sel) { return Array.prototype.slice.call(box.querySelectorAll(sel)); }
  function nearest(els, attr, path, map) {   /* elements at the path, else at the nearest enclosing path that has any */
    var p = path, hit;
    for (;;) {
      hit = els.filter(function (e) { return map(e.getAttribute(attr)) === p; });
      if (hit.length || p === '') return hit;
      p = p.slice(0, p.lastIndexOf('/'));
    }
  }
  function id(x) { return x; }
  box.addEventListener('mouseover', function (ev) {
    var t = ev.target.closest ? ev.target.closest('[data-rp],[data-path]') : null;
    if (!t || !box.contains(t)) return;
    clear();
    if (t.hasAttribute('data-rp')) {
      t.classList.add('hl');
      nearest(all('[data-path]'), 'data-path', rbFormulaPath(t.getAttribute('data-rp')), id).forEach(function (e) { e.classList.add('hl'); });
    } else {
      t.classList.add('hl');
      nearest(all('[data-rp]').filter(function (e) { return e.getAttribute('data-rp').indexOf('!') < 0; }), 'data-rp', t.getAttribute('data-path'), id).forEach(function (e) { e.classList.add('hl'); });
    }
  });
  box.addEventListener('mouseleave', clear);
}

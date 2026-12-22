/* Flowtract catalog viewer.
 *
 * Draws catalog data; decides nothing. No proof, no judgement of meaning, no aggregation of
 * results, no traversal of dependencies and no judgement of differences happens here: all of
 * that arrives as data from Lean (formal/Generator, formal/Flowtract). Every sentence of a
 * reading arrives as data (`lines` of reading/<n>.json) and is drawn character for character.
 * Data is untrusted: every text reaches the page through textContent, every address is built
 * here from encoded segments, nothing is loaded from outside the page. No branch depends on
 * the name of a requirement or of a declaration. */
(function () {
  'use strict';
  var MML = 'http://www.w3.org/1998/Math/MathML';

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
  function link(href, cls) { var a = h('a', { href: href, class: cls || null }); for (var i = 2; i < arguments.length; i++) add(a, arguments[i]); return a; }
  function none(t) { return h('span', { class: 'none' }, t || '書かれていない'); }
  function short(n) { var p = String(n).split('.'); return p[p.length - 1]; }
  function fold(title, make, cls, open) {
    var d = h('details', { class: 'fold' + (cls ? ' ' + cls : '') }, h('summary', null, title)), done = false;
    function fill() {
      if (done) return; done = true;
      Promise.resolve().then(make).then(function (n) { add(d, n); }, function (e) { d.appendChild(h('p', { class: 'warn' }, String(e && e.message || e))); });
    }
    d.addEventListener('toggle', function () { if (d.open) fill(); });
    if (open) { d.open = true; fill(); }
    return d;
  }
  function keyOf(item) { return [item.group, item.target, item.id].join('\u0000'); }
  function stKey(item) { return [item.target, item.id].join('\u0000'); }
  function same(a, b) { return a.length === b.length && a.every(function (x, i) { return x === b[i]; }); }

  /* ---------- data: the parts are elements of this page, compressed ---------- */
  var embedded = Object.create(null);
  Array.prototype.forEach.call(document.querySelectorAll('script[type="application/gzip"]'), function (el) {
    var p = el.getAttribute('data-part'); if (p) embedded[p] = el;
  });
  // expanded parts are kept while they are among the most recently used; the lists of a project are always kept
  var cache = Object.create(null), recent = [], KEEP = 24;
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
  function has(path) { return !!embedded[path]; }
  function load(path, keep) {
    var i = recent.indexOf(path);
    if (i >= 0) recent.splice(i, 1);
    if (!keep) { recent.push(path); while (recent.length > KEEP) delete cache[recent.shift()]; }
    if (cache[path]) return cache[path];
    var p = expand(path); cache[path] = p; p.catch(function () { delete cache[path]; });
    return p;
  }

  /* ---------- a project ---------- */
  var LIST = null, projects = Object.create(null);
  function openProject(id) {
    if (projects[id]) return projects[id];
    var base = 'projects/' + id + '/';
    var p = load(base + 'catalog.json', true).then(function (cat) {
      var P = { id: id, base: base, cat: cat, index: new Map(), diff: null, rd: null, results: [], mark: new Map() };
      cat.index.forEach(function (e) { if (!P.index.has(e[0])) P.index.set(e[0], e); });
      P.byKey = new Map(); cat.requirements.forEach(function (r, i) { r.n = i; P.byKey.set(keyOf(r.item), r); });
      P.goals = new Map(); cat.goals.forEach(function (g) { P.goals.set(g.id, g); });
      P.goalItems = new Map(); cat.goalItems.forEach(function (x) { P.goalItems.set(x[0], x[1]); });
      P.sym = new Map(); (cat.symbols || []).forEach(function (r) { P.sym.set(r.id, r); });
      P.words = new Map(); (cat.words || []).forEach(function (w) { P.words.set(w[0], w[1]); });
      P.say = new Map(); P.labels = new Map(); P.phrasesByHead = new Map();
      P.status = cat.status || null;
      P.reqStatus = new Map(); P.goalStatus = new Map(); P.recStatus = new Map();
      P.formalGoals = new Map(); cat.conditionCounts.goals.forEach(function (x) { P.formalGoals.set(x[0], x[1]); });
      P.premises = new Map(); P.premiseWhy = new Map(); (cat.premises || []).forEach(function (x) { P.premises.set(x[0], x[1]); if (x[2]) P.premiseWhy.set(x[0], x[2]); });
      P.runs = new Map(); (cat.runs || []).forEach(function (x) { P.runs.set(x[0], x[1]); });
      P.schemas = new Map(); (cat.schemas || []).forEach(function (x) { P.schemas.set(x[0], x[2]); });
      P.targetStatus = new Map();
      if (P.status) {
        // computed in Lean (Flowtract.Verify.Status); a requirement is named by its target and identifier
        // a state is shown as present only when its saved result corresponds to the present object; the states of a
        // saved result that does not are a record of the object it was saved for, shown only beside its provenance
        // (Lean fills `requirements` only for a corresponding result and puts the states of any other in `recorded`;
        // the page keeps the two apart as well)
        (P.status.targets || []).forEach(function (t) {
          P.targetStatus.set(t.target, t);
          if (t.correspondence === 'corresponds') (t.requirements || []).forEach(function (s) { P.reqStatus.set(s.key.join('\u0000'), s); });
          ((t.recorded && t.recorded.requirements) || []).forEach(function (s) { P.recStatus.set(s.key.join('\u0000'), s); });
        });
        // conditions below a goal, each once, with the states of corresponding results only (theorems of Flowtract.Verify.Status)
        (P.status.goals || []).forEach(function (s) { P.goalStatus.set(s.id, s); });
      }
      var jobs = [];
      if (has(base + 'readings.json')) jobs.push(load(base + 'readings.json', true).then(function (rd) {
        P.rd = rd;
        if (!rd) return;
        rd.words.forEach(function (w) { P.say.set(w[0], w); });
        rd.labels.forEach(function (l) { P.labels.set(l[0], l[1]); });
        rd.phrases.forEach(function (x, i) { var k = x[4]; if (!P.phrasesByHead.has(k)) P.phrasesByHead.set(k, []); P.phrasesByHead.get(k).push(i); });
      }));
      if (cat.savedResults) jobs.push(load(base + cat.savedResults, true).then(function (rs) { P.results = Array.isArray(rs) ? rs : [rs]; }));
      if (cat.project.compared) jobs.push(load(base + 'diff.json', true).then(function (d) {
        P.diff = d;
        var df = d.diff;
        df.added.forEach(function (x) { P.mark.set(keyOf(x.item), 'added'); });
        // every requirement of both sets with a difference has one group (Lean: Catalog.reviewList)
        df.review.forEach(function (x) { P.mark.set(x.key.join('\u0000'), GROUPMARK[x.group]); });
        P.impact = new Map(); df.impacts.forEach(function (x) { P.impact.set(x.key.join('\u0000'), x); });
        P.review = new Map(); df.review.forEach(function (x) { P.review.set(x.key.join('\u0000'), x); });
        P.change = new Map(); df.changed.forEach(function (x) { P.change.set(keyOf(x.new.item), x); });
        P.oldDecl = new Map(); df.oldDecls.forEach(function (o) { P.oldDecl.set(o.name, o); });
        P.declKinds = new Map(d.declKinds);
        P.declMark = new Map();
        d.declChanges.added.forEach(function (n) { P.declMark.set(n, 'added'); });
        d.declChanges.changed.forEach(function (n) { P.declMark.set(n, 'changed'); });
        d.declChanges.removed.forEach(function (n) { P.declMark.set(n, 'removed'); });
        P.textChange = new Map(); d.textChanges.forEach(function (t) { P.textChange.set(t.name, t); });
        P.sameSource = new Set(df.sameSource);
      }));
      return Promise.all(jobs).then(function () { return P; });
    });
    projects[id] = p; p.catch(function () { delete projects[id]; });
    return p;
  }
  function reqRoute(P, r) { return route('p', P.id, 'r', String(r.n)); }
  function declRoute(P, name) { return route('p', P.id, 'd', name); }
  function label(P, id, dflt) { return P.labels.get(id) || dflt; }
  function partOf(e) { return e[2] === 2 ? 'external.json' : (e[2] === 1 ? 'full/' : 'decl/') + e[1] + '.json'; }
  /* The declaration of a name: hand-written (decl/<n>.json), from a library (external.json), or
   * generated by Lean (in full/<n>.json). */
  var byName = new WeakMap();
  function declOf(P, name) {
    var e = P.index.get(name);
    if (!e) return Promise.resolve({ isMissing: true, name: name });
    return load(P.base + partOf(e)).then(function (data) {
      if (!byName.has(data)) {
        var m = new Map();
        (Array.isArray(data) ? data : data.generated).forEach(function (d) { if (!m.has(d.name)) m.set(d.name, d); });
        byName.set(data, m);
      }
      return byName.get(data).get(name) || { isMissing: true, name: name };
    });
  }
  function forms(P, name) {
    var e = P.index.get(name);
    if (!e || e[2] !== 0) return Promise.resolve(null);
    return load(P.base + 'full/' + e[1] + '.json').then(function (f) { return f.forms[name] || null; });
  }
  function readingOf(P, name) {
    var e = P.index.get(name);
    if (!e || e[2] === 1 || !P.rd) return Promise.resolve(null);
    return load(P.base + 'reading/' + (e[2] === 2 ? 'external' : e[1]) + '.json').then(function (m) { return m && Object.prototype.hasOwnProperty.call(m, name) ? m[name] : null; });
  }
  /* The title an author gave a declaration (`title` of the declaration's data), shown as the heading;
   * the Lean name is shown beside it. Without a title the Lean name is the heading, marked as such. */
  function titleOf(d) { return d && typeof d.title === 'string' && d.title !== '' ? d.title : null; }

  /* What a reader has to know of the source text of a declaration where it is shown: it is read from the file, everything
   * else from the compiled modules, and the generator could not confirm for this module that the two belong together
   * (diagnostics of the catalog, per module); or that there is no file. */
  function sourceNote(P, name) {
    var e = P.index.get(name), m = e && e[2] !== 2 ? P.cat.modules[e[1]] : null;
    function told(what) { return !!m && P.cat.diagnostics.some(function (x) { return x.what === what && x.subject === m.name; }); }
    return told('source-unconfirmed') ? h('p', { class: 'warn srcwarn' }, 'この原文は、命題・型・読み下しのもとになったものと違う可能性があります。原文がコンパイルされたものと同じかどうかを確認できませんでした（書き換えた後にコンパイルし直していない場合など）。命題・型・読み下しは、コンパイルされたものから作っています。')
      : told('source-missing') ? h('p', { class: 'warn srcwarn' }, '原文のファイルが見つからないため、原文を示せません。') : null;
  }
  /* A list of references that is empty because it could not be read is not a list without references. */
  function refsNote(d) { return d.dependenciesAvailable === false ? h('p', { class: 'warn' }, '参照している宣言を読み取れませんでした（参照が無いという意味ではありません）。') : null; }

  /* Problems of the author's description (catalog.json descriptionProblems): shown where the item
   * is shown. They concern the display only, never a proof. */
  function problemsOf(P, key, about) {
    var xs = (P.cat.descriptionProblems || []).filter(function (d) {
      var sj = d.subject || [];
      return same(sj, key) && (about === undefined || d.about == null || d.about === about);
    });
    if (!xs.length) return null;
    return h('div', { class: 'dprob' }, h('p', null, '説明の書き方の問題（表示の品質の問題で、命題や証明の成否とは関係が無い）'),
      h('ul', null, xs.map(function (d) { return h('li', null, d.about != null && about === undefined ? h('span', { class: 'meta' }, '（' + d.about + '）') : null, h('span', { lang: 'en', class: 'diag' }, d.text || d.fault)); })));
  }

  /* ---------- words of the page ---------- */
  var KIND = { theorem: '定理', definition: '定義', inductive: '型（帰納型）', structure: '型（構造体）', constructor: '構成子',
    axiom: '公理', opaque: '不透明な定義', recursor: '再帰子', quotient: '商', instance: 'インスタンス', abbreviation: '略記' };
  function kindWord(k) { return KIND[k] || k; }
  var PLACED = { all: '「すべての…について」で導入された変数', allIn: '「…に含まれるすべての…について」で導入された変数',
    exists: '「…が存在する」で導入された変数', branch: '場合分けの形の中で導入された変数', alias: '読み下しが付けた呼び名（式の一部に付けた名前）',
    introduced: '値があることを述べる文の中で、その値に付けた名前', 'function': '関数の引数', let: '「…と置く」で導入された値' };
  var PROPKIND = { post: '事後条件（実行が成功したときの出力についての条件）', success: '成功の保証' };
  var GKIND = { purpose: '目的', goal: '目標', means: '手段' };
  /* The marks of the states that arrive as data: an icon, never colour alone, and its word. Which state applies and
   * every count is decided in Lean. */
  var MARKS = ['proved', 'notProved', 'counterexample', 'unformalized', 'formalized'];
  var WORD = { proved: '証明済み', notProved: '未証明', counterexample: '反例あり', unformalized: '未形式化', formalized: '形式化済み', provedWithUnformalized: '証明済み・未形式化あり' };
  var ICON = { proved: '✓', notProved: '？', counterexample: '✗', unformalized: '−', formalized: '●', provedWithUnformalized: '✓−' };
  var STCLS = { proved: 'ok', provedWithUnformalized: 'pu', notProved: 'ng', counterexample: 'ng', unformalized: 'un', formalized: 'fo' };
  function icon(s) { return h('span', { class: 'ic ' + (STCLS[s] || ''), 'aria-hidden': 'true' }, ICON[s] || s); }
  /* Every state drawn on the page says what it is about (data-of), which state (data-st) and, for the record of a saved
   * result that is not about the present object, data-rec; every count says what it counts (data-cnt). The self-check
   * compares them with the data Lean computed. */
  function ofReq(it) { return ['r', it.target, it.id].join('|'); }
  function ofCond(it, i) { return ['c', it.target, it.id, i + 1].join('|'); }
  function ofProp(it, i, j) { return ['p', it.target, it.id, i + 1, j + 1].join('|'); }
  function tagSt(e, of, st, rec) { e.setAttribute('data-of', of); e.setAttribute('data-st', st); if (rec) e.setAttribute('data-rec', '1'); return e; }
  /* a state by its icon alone (tree, lists, side bar): the word is its label and its title */
  function stIcon(s, of) { return s == null ? null : tagSt(h('span', { class: 'ic gl ' + (STCLS[s] || ''), role: 'img', title: WORD[s] || s, 'aria-label': WORD[s] || s }, ICON[s] || s), of, s); }
  /* a state with its word (requirement page); a record says that it is one */
  function stWord(s, of, rec) { return s == null ? null : tagSt(h('span', { class: 'stv ' + (rec ? 'rec' : STCLS[s] || '') }, ICON[s], ' ', rec ? '保存時の記録: ' : null, WORD[s] || s), of, s, rec); }
  function factMark(words) { return h('span', { class: 'stv un', 'data-fact': 'formalization' }, icon('unformalized'), words ? ' 未形式化' : null); }
  function counts(b, of) {
    var xs = b ? MARKS.filter(function (k) { return b[k]; }) : [];
    if (!xs.length) return null;
    return h('span', { class: 'cnts', role: 'img', 'data-cnt': of, 'aria-label': '条件: ' + xs.map(function (k) { return WORD[k] + ' ' + b[k] + ' 件'; }).join('、'), title: xs.map(function (k) { return WORD[k] + ' ' + b[k]; }).join('、') },
      xs.map(function (k) { return h('span', { class: 'cnt' }, icon(k), String(b[k])); }));
  }
  function goalCounts(P, id) { var s = P.goalStatus.get(id); return s ? s.breakdown : P.formalGoals.get(id); }
  function reqCounts(P, r) { var s = P.reqStatus.get(stKey(r.item)); return s ? s.breakdown : P.cat.conditionCounts.requirements[r.n]; }
  /* what the icons of a list mean: the marks that occur in it */
  function legend(bs) {
    var xs = MARKS.filter(function (k) { return bs.some(function (b) { return b && b[k]; }); });
    return xs.length ? h('p', { class: 'legend' }, xs.map(function (k) { return h('span', null, icon(k), ' ', WORD[k]); }), h('span', { class: 'meta' }, '数は条件の件数')) : null;
  }
  function isCommon(it) { return (it.attributes || []).some(function (a) { return a[0] === 'addedBy'; }); }
  function commonMark(it) { return isCommon(it) ? h('span', { class: 'added' }, 'Flowtract が自動で加えた要件') : null; }
  /* A saved result that is not about the present object: a mark that leads to the overview, never its states. */
  function staleMark(P, item) {
    var ts = P.targetStatus.get(item.target); if (!ts || ts.correspondence === 'corresponds') return null;
    return h('span', { class: 'gl stale', role: 'img', title: ts.headlineJa, 'aria-label': ts.headlineJa }, '⚠');
  }

  /* ---------- the term panel: at the side on wide screens, at the bottom on narrow ones ---------- */
  var panel = null, main = null;
  function Panel() {
    var self = this;
    this.stack = []; this.opener = null;
    this.back = h('button', { type: 'button', class: 'pbtn', 'aria-label': '前の項目に戻る' }, '← 戻る');
    this.close = h('button', { type: 'button', class: 'pbtn', 'aria-label': '閉じる（Escape）' }, '閉じる');
    this.title = h('h2', { tabindex: '-1' });
    this.body = h('div', { class: 'pbody' });
    this.el = h('aside', { id: 'panel', hidden: 'hidden', 'aria-label': '用語の説明' },
      h('div', { class: 'phead' }, this.back, this.title, this.close), this.body);
    this.back.addEventListener('click', function () { self.pop(); });
    this.close.addEventListener('click', function () { self.hide(); });
  }
  Panel.prototype.open = function (P, term, opener, nested) {
    var fresh = !nested || !this.stack.length || this.el.hasAttribute('hidden');
    if (fresh) { this.stack = []; this.opener = opener || document.activeElement; }
    var o = fresh && this.opener && main.contains(this.opener) ? this.opener : null, y0 = o ? o.getBoundingClientRect().top : 0, el = this.el;
    this.stack.push({ P: P, term: term });
    this.draw();
    /* the term chosen stays where it was: the side column narrows the text, the sheet at the bottom covers it */
    if (o) requestAnimationFrame(function () {
      var r = o.getBoundingClientRect(), sheet = getComputedStyle(el).position === 'fixed';
      if (!sheet) { if (Math.abs(r.top - y0) > 1) window.scrollBy(0, r.top - y0); return; }
      var top = el.getBoundingClientRect().top;
      if (r.bottom > top - 12 || r.top < 56) window.scrollBy(0, r.top - Math.max(64, (top - r.height) / 3));
    });
  };
  Panel.prototype.pop = function () { if (this.stack.length > 1) { this.stack.pop(); this.draw(); } };
  Panel.prototype.draw = function () {
    var top = this.stack[this.stack.length - 1], self = this;
    this.el.removeAttribute('hidden'); document.body.classList.add('with-panel');
    this.back.hidden = this.stack.length < 2;
    this.title.textContent = '…'; this.body.textContent = '';
    var shown = top;
    termView(top.P, top.term).then(function (v) {
      if (self.stack[self.stack.length - 1] !== shown) return;
      self.title.textContent = v.title; add(self.body, v.body);
      self.body.scrollTop = 0; self.title.focus({ preventScroll: true });
    }, function (e) { self.title.textContent = '表示できない'; add(self.body, h('p', { class: 'warn' }, String(e && e.message || e))); });
  };
  Panel.prototype.hide = function () {
    if (this.el.hasAttribute('hidden')) return;
    var o = this.opener; this.stack = []; this.opener = null;
    var y0 = o && document.contains(o) ? o.getBoundingClientRect().top : null;
    this.el.setAttribute('hidden', 'hidden'); document.body.classList.remove('with-panel');
    if (y0 != null) { var dy = o.getBoundingClientRect().top - y0; if (Math.abs(dy) > 1) window.scrollBy(0, dy); }
    if (o && document.contains(o) && o.focus) o.focus({ preventScroll: true });
  };
  Panel.prototype.isOpen = function () { return !this.el.hasAttribute('hidden'); };
  /* A button that opens a term in the panel; inside the panel it follows without losing the way back. */
  function termBtn(P, term, text, cls) {
    return h('button', { type: 'button', class: 'tl' + (cls ? ' ' + cls : ''), onclick: function (ev) {
      var inPanel = panel.el.contains(ev.currentTarget);
      panel.open(P, term, inPanel ? null : ev.currentTarget, inPanel);
    } }, text);
  }
  function leanSegs(P, segs) {
    return (segs || []).map(function (x) {
      if (typeof x === 'string') return x;
      return P.index.has(x[0]) ? termBtn(P, { k: 'decl', name: x[0] }, x[1], 'code') : x[1];
    });
  }

  function termView(P, t) {
    if (t.k === 'help') return Promise.resolve({ title: 'このページについて', body: helpBody() });
    if (t.k === 'word') {
      var w = P.say.get(t.id) || [t.id, '', ''];
      return Promise.resolve({ title: '論理の言い方', body: [
        h('p', { class: 'tmpl' }, w[1]),
        w[2] ? h('p', null, w[2]) : h('p', { class: 'meta' }, 'この言い方の説明は書かれていない。'),
        h('p', { class: 'meta' }, '{…} は、そこに部品（文、語句、名前）が入ることを表す。この言い方は、Lean の論理の記号ごとに決まっている（識別子 ', h('code', null, w[0]), '）。')] });
    }
    if (t.k === 'sym') {
      var r = P.sym.get(t.id);
      return Promise.resolve({ title: '記号 ' + (r ? r.sym : t.id), body: r ? [h('dl', { class: 'kv' }, h('dt', null, '読み方'), h('dd', null, r.read), h('dt', null, '意味'), h('dd', null, r.mean),
        r.lean ? [h('dt', null, 'Lean の表記'), h('dd', null, h('code', null, r.lean))] : null, h('dt', null, '分類'), h('dd', null, r.group)),
        h('p', { class: 'meta' }, '記号の説明は、変換の規則 1 つにつき 1 つの固定の文で、人が書いたもの。同じ記号でも型が違えば別の規則になる。')] : [h('p', { class: 'meta' }, 'この記号の説明は無い。')] });
    }
    if (t.k === 'phrase') {
      var x = P.rd.phrases[t.ref];
      var e = P.index.get(x[4]), own = e && e[2] === 0;
      return (own ? declView(P, x[4], true) : Promise.resolve(null)).then(function (d) {
        return { title: '語句', body: [
          h('p', { class: 'tmpl' }, x[1]),
          x[2] ? h('p', null, x[2]) : null,
          h('dl', { class: 'kv' },
            h('dt', null, '対応する Lean の項'), h('dd', null, h('code', { class: 'lean' }, leanSegs(P, x[3]))),
            h('dt', null, '言葉を書いた宣言'), h('dd', null, P.index.has(x[0]) ? termBtn(P, { k: 'decl', name: x[0] }, x[0], 'code') : h('code', null, x[0])),
            h('dt', null, '書いたのは'), h('dd', null, x[5] ? 'この仕様の作者（利用者側の言葉）' : 'Flowtract に付属の言葉')),
          h('p', { class: 'meta' }, '{…} には、読み下しの中で、その引数の文や名前が入る。この言葉が定義の意味を正しく述べているかは、読み戻しの照合では確かめられない。'),
          h('h3', null, '先頭の定義'),
          d ? d.body : h('p', null, P.index.has(x[4]) ? termBtn(P, { k: 'decl', name: x[4] }, x[4], 'code') : h('code', null, x[4]), h('span', { class: 'meta' }, '（ライブラリまたは自動生成の宣言）'))] };
      });
    }
    if (t.k === 'name') return Promise.resolve(nameView(P, t));
    if (t.k === 'fvar') return Promise.resolve(fvarView(P, t));
    if (t.k === 'col') {
      var cl = t.R.columns[t.ref];
      return Promise.resolve({ title: cl[0], body: h('dl', { class: 'kv' }, h('dt', null, 'テーブル'), h('dd', null, h('code', null, cl[1])), h('dt', null, 'カラム'), h('dd', null, h('code', null, cl[0])), h('dt', null, '位置'), h('dd', null, cl[2] + '（先頭が 0）')) });
    }
    if (t.k === 'decl') return declView(P, t.name, true);
    return Promise.resolve({ title: '?', body: [] });
  }

  /* A variable or an alias of a reading: its names, how it is placed, its type, and what the
   * author wrote about it. */
  function nameView(P, t) {
    var R = t.R, n = R.names[t.ref], body = [];
    var lineNo = lineOfNode(R, n[4]);
    body.push(h('dl', { class: 'kv' },
      h('dt', null, '読み下しでの名前'), h('dd', null, n[0]),
      h('dt', null, 'Lean での名前'), h('dd', null, n[1] ? h('code', null, n[1]) : none('無い（読み下しが付けた呼び名で、Lean の命題には名前が無い）')),
      h('dt', null, '置かれ方'), h('dd', null, PLACED[n[2]] || n[2] || none('記録されていない')),
      h('dt', null, '型'), h('dd', null, n[3] || none('記録されていない'))));
    var v = t.decl && t.decl.about && n[1] ? (t.decl.about.vars || []).filter(function (x) { return x[0] === n[1]; })[0] : null;
    if (v) body.push(h('h3', null, '著者が書いた変数の説明'), h('dl', { class: 'kv' }, h('dt', null, '意味'), h('dd', null, v[1] || none()), h('dt', null, '例'), h('dd', null, v[2] || none())), problemsOf(P, [t.decl.name], n[1]));
    else if (n[2] !== 'alias') body.push(h('p', { class: 'meta' }, 'この変数の意味は、著者が書いていない。'));
    if (lineNo >= 0) {
      body.push(h('h3', null, n[2] === 'alias' ? '呼び名を決めている行' : '導入している行'));
      body.push(h('div', { class: 'quote' }, lineText(R, lineNo)));
    }
    var place = R.nodes[n[4]] ? R.nodes[n[4]][2] : null;
    if (n[2] === 'alias' && place != null && R.lean) {
      var first = -1, last = -1;
      R.lean.forEach(function (s, i) { if (place !== '' && s[1] != null && s[1].indexOf(place) === 0) { if (first < 0) first = i; last = i; } });
      body.push(h('h3', null, '呼び名が指す Lean の式'));
      body.push(first >= 0 ? h('pre', { class: 'lean small' }, R.lean.slice(first, last + 1).map(function (s) { return s[0]; }).join('')) : none('この場所の Lean の表記は渡されていない'));
    }
    var occ = 0; R.nodes.forEach(function (x) { if ((x[1] === 'var' || x[1] === 'name') && x[3] === t.ref) occ++; });
    body.push(h('p', { class: 'meta' }, '読み下しの中で、この' + (n[2] === 'alias' ? '呼び名' : '変数') + 'は ' + occ + ' か所に出てくる（読み下しでは印が付いている）。印は、読み下しの生成器が記録した変数の対応（どの束縛の変数か）によるもので、文字の一致によるものではない。同じ名前でも束縛の違う変数には付かない。'));
    body.push(h('p', { class: 'meta' }, '人向けの名前の付け違いは、読み戻しの照合では見つからない。Lean での名前と型で確かめる。'));
    return { title: n[0], body: body };
  }
  /* A variable of a formula: its name, how it is bound, its type. */
  function fvarView(P, t) {
    var x = t.m.vars[t.v];
    var BY = { all: '∀（すべての）で導入', ex: '∃（存在する）で導入', lam: '関数の引数' };
    var w = (t.d && t.d.about && t.d.about.vars || []).filter(function (y) { return y[0] === x.n; })[0];
    return { title: x.n, body: [h('dl', { class: 'kv' },
      h('dt', null, '名前'), h('dd', null, h('code', null, x.n)),
      h('dt', null, '置かれ方'), h('dd', null, BY[x.by] || x.by || '—'),
      h('dt', null, '型'), h('dd', null, h('code', null, leanSegs(P, x.ty))),
      w ? [h('dt', null, '意味（著者）'), h('dd', null, w[1] || none()), h('dt', null, '例（著者）'), h('dd', null, w[2] || none())] : [h('dt', null, '意味'), h('dd', null, none('著者は書いていない'))]),
      h('p', { class: 'meta' }, '数式の中で同じ変数（同じ束縛）が使われている所に印が付く。同じ名前でも束縛が違えば別の変数で、番号を付けて区別している。')] };
  }

  function declView(P, name, inPanel) {
    return Promise.all([declOf(P, name), readingOf(P, name)]).then(function (xs) {
      var d = xs[0], r = xs[1], body = [], human = (P.phrasesByHead.get(name) || []).map(function (i) { return P.rd.phrases[i][1]; });
      if (d.isMissing) return { title: short(name), body: [h('p', null, h('code', null, name)), h('p', { class: 'meta' }, 'このカタログの索引に無い名前。説明を表示できない。')] };
      var tt = titleOf(d);
      body.push(h('dl', { class: 'kv' },
        tt ? [h('dt', null, '題名（著者）'), h('dd', null, tt)] : null,
        h('dt', null, '識別子'), h('dd', null, h('code', null, name)),
        h('dt', null, '種類'), h('dd', null, kindWord(d.kind) + (d.external ? '（ライブラリ ' + (d.module || '') + '）' : '') + (d.parent ? '（Lean が自動で作った宣言）' : '')),
        human.length === 1 ? [h('dt', null, '読み下しでの言葉'), h('dd', null, h('span', { class: 'tmpl' }, human[0]))] : null));
      if (human.length > 1) body.push(fold('この定義を先頭に持つ語句（' + human.length + ' 件）', function () { return h('ul', null, human.map(function (x) { return h('li', { class: 'tmpl' }, x); })); }));
      var ab = d.about;
      if (ab && (ab.mean || ab.ex)) {
        body.push(h('h3', null, '意味（著者が書いたもの）'), h('p', null, ab.mean || none()));
        if (ab.ex) body.push(h('h3', null, '例（著者が書いたもの）'), h('p', null, ab.ex));
      } else if (d.doc) body.push(h('h3', null, '説明文（著者が書いたもの）'), h('p', { class: 'pre' }, d.doc));
      else body.push(h('p', { class: 'meta' }, 'この宣言が何を表すかは、書かれていない。'));
      if (d.pp && d.pp.signature) body.push(h('h3', null, d.kind === 'theorem' ? '命題（Lean の表記）' : '型（Lean の表記）'), h('pre', { class: 'lean small' }, leanSegs(P, d.pp.signature)));
      if (r && r.lines && !r.same) {
        body.push(h('h3', null, r.of === 'definition' ? '定義の読み下し' : '読み下し'));
        body.push(readingView(P, r, d, null));
        if (r.unread && r.unread.length) body.push(unreadList(P, r));
      } else if (r && r.extent === 'none') body.push(h('p', { class: 'meta' }, label(P, 'none', '読み下しは示さない。'), ' ', h('span', { lang: 'en', class: 'diag' }, r.why || '')));
      var v = d.views || {};
      if (v.table && NOTABLE[v.table.none]) body.push(h('p', { class: 'meta' }, '入力ごとの値の表は作れなかった: ' + NOTABLE[v.table.none] + '。'));
      if (v.table && !v.table.none) body.push(fold('表（すべての入力について評価した値）', function () { return tableDecl(P, d); }));
      if (v.fields) body.push(fold('データ構造', function () { return fieldsDecl(P, d); }));
      if (v.math && !v.math.none && !(r && r.lines)) body.push(fold(v.math.of === 'body' ? '定義の内容を数式で見る' : '数式で見る', function () { return formulaView(P, d); }));
      if (d.source) body.push(fold('ファイルに書かれた原文', function () { return [sourceNote(P, name), h('pre', { class: 'lean small' }, d.source)]; }));
      else body.push(sourceNote(P, name));
      body.push(refsNote(d));
      var refs = (d.references || []).map(function (x) { return x[0]; }).filter(function (x) { return x !== name; });
      if (refs.length) body.push(h('h3', null, '参照している宣言'), h('ul', { class: 'refs' }, refs.map(function (x) { return h('li', null, termBtn(P, { k: 'decl', name: x }, x, 'code')); })));
      if (inPanel) body.push(h('p', { class: 'meta' }, link(declRoute(P, name), null, '宣言のページを開く（原文・完全な形・依存）')));
      return { title: tt || short(name), body: body, decl: d, reading: r };
    });
  }

  /* ---------- readings ---------- */
  function lineOfNode(R, k) {
    for (var i = 0; i < (R.lines || []).length; i++) for (var j = 1; j < R.lines[i].length; j++) if (R.lines[i][j][1] === k) return i;
    return -1;
  }
  function lineOfSubtree(R, top) {
    for (var i = 0; i < (R.lines || []).length; i++) for (var j = 1; j < R.lines[i].length; j++) if (within(R, R.lines[i][j][1], top)) return i;
    return -1;
  }
  function within(R, k, top) { while (k != null && k >= 0) { if (k === top) return true; k = R.nodes[k][0]; } return false; }
  /* The term a segment stands for: the node itself, or the nearest enclosing node that is a term. */
  function termOf(P, R, k) {
    for (var n = k; n != null && n >= 0; n = R.nodes[n][0]) {
      var nd = R.nodes[n], kind = nd[1];
      if (kind === 'phrase') return { k: 'phrase', ref: nd[3] };
      if (kind === 'const') return { k: 'decl', name: nd[3] };
      if ((kind === 'var' || kind === 'name') && R.names && R.names[nd[3]]) return { k: 'name', ref: nd[3], R: R };
      if (kind === 'column' && R.columns && R.columns[nd[3]]) return { k: 'col', ref: nd[3], R: R };
      if (kind === 'field' && nd[3]) return { k: 'decl', name: nd[3] };
      if (P.say.has(kind) && P.say.get(kind)[2]) return { k: 'word', id: kind };
      if (n !== k) return null;
    }
    return null;
  }
  function bareSet(R) { if (!R._bare) R._bare = new Set(R.bare || []); return R._bare; }
  function segEl(R, s, interactive) {
    var nd = R.nodes[s[1]] || [-1, '', ''], cls = 'sg k-' + nd[1];
    if (nd[1] === 'const' || nd[1] === 'lean') cls += ' code';
    if (nd[1] === 'field' && bareSet(R).has(nd[3] || '')) cls += ' code';
    var isName = (nd[1] === 'var' || nd[1] === 'name') && R.names && R.names[nd[3]];
    if (isName) {
      var nm = R.names[nd[3]];
      if (nm[0] === nm[1]) cls += ' code';
      else if (nm[1] && /^[A-Za-z_][A-Za-z0-9_']*$/.test(nm[0])) cls += ' made';
      cls += nm[2] === 'alias' ? ' al' : ' vv';
    }
    var e = h('span', { class: cls, 'data-n': String(s[1]) }, s[0]);
    if (nd[2] !== '') e.setAttribute('data-p', nd[2]);
    for (var k = s[1]; k != null && k >= 0; k = R.nodes[k][0]) if (R.nodes[k][1] === 'alias') { e.setAttribute('data-a', R.nodes[k][2]); break; }
    // the variable a part names, by the generator's record of binders (`names`), never by its text
    if (isName) e.setAttribute('data-vr', String(nd[3]));
    if (isName && R.names[nd[3]][2] === 'alias') e.setAttribute('data-al', String(nd[3]));
    if (interactive) e.tabIndex = -1;
    return e;
  }
  function lineText(R, i) {
    var ln = R.lines[i];
    return [h('span', { class: 'rh' }, ln[0]), h('span', { class: 'rb' }, ln.slice(1).map(function (s) { return segEl(R, s, false); }))];
  }
  function headEl(text) {
    var e = h('span', { class: 'rh' });
    Array.prototype.forEach.call(text, function (ch) { e.appendChild(ch === '\u3000' ? h('span', { class: 'ind' }, ch) : ch === '・' ? h('span', { class: 'bul' }, ch) : document.createTextNode(ch)); });
    return e;
  }
  function folds(R) {
    var out = [];
    function lines(x, acc) { acc.push(x.l); (x.parts || []).forEach(function (p) { lines(p, acc); }); if (x.rest) lines(x.rest, acc); return acc; }
    (function walk(x) {
      if (!x) return;
      if (x.parts && x.parts.length) {
        var acc = []; x.parts.forEach(function (p) { lines(p, acc); });
        acc = acc.filter(function (l) { return l !== x.l; });
        if (acc.length) out.push({ l: x.l, lines: acc });
      }
      (x.parts || []).forEach(walk); walk(x.rest);
    })(R.logic);
    return out;
  }
  /* The lines that only identify what the proposition is about (the table, the types of its columns): Lean says which. */
  function technicalLines(R) {
    var out = [];
    ((R.fields && R.fields.rows) || []).forEach(function (r) { if (['identification', 'columnTypes', 'scope', 'noAbsence'].indexOf(r[4]) >= 0) for (var l = r[2]; l <= r[3]; l++) out.push(l); });
    return out;
  }
  /* A table of columns: name, type and, where it is known, whether NULL may occur; the order is the order of the table. */
  var NULLS = { NULLABLE: 'あり得る', REQUIRED: 'なし', REPEATED: '配列' };
  function columnsTable(cols, caption) {
    var modes = cols.some(function (c) { return c[2]; });
    return h('div', { class: 'scroll' }, h('table', { class: 'dt small cols' }, caption ? h('caption', null, h('code', null, caption)) : null,
      h('tr', null, h('th', null, '順'), h('th', null, 'カラム'), h('th', null, '型'), modes ? h('th', null, 'NULL') : null),
      cols.map(function (c, i) { return h('tr', null, h('td', null, String(i + 1)), h('td', null, h('code', null, c[0])), h('td', null, c[1]), modes ? h('td', null, NULLS[c[2]] || c[2] || '') : null); })));
  }
  /* Marks every part of one display that names the same variable (same binder). */
  function markVar(box, attr, id, on) {
    Array.prototype.forEach.call(box.querySelectorAll('[' + attr + ']'), function (e) { e.classList.toggle('vsel', on && e.getAttribute(attr) === id); });
  }
  /* A reading, drawn from `lines`: one element per line, one per segment. */
  function readingView(P, R, decl, onTerm) {
    var box = h('div', { class: 'rd', 'data-disp': 'reading', role: 'group', 'aria-label': '読み下し（矢印キーで部分を移る。Enter で用語の説明）' });
    var rows = R.lines.map(function (ln, i) {
      var row = h('div', { class: 'rl', 'data-l': String(i) }, headEl(ln[0]),
        h('span', { class: 'rb' }, ln.slice(1).map(function (s) { return segEl(R, s, true); })));
      box.appendChild(row); return row;
    });
    Array.prototype.forEach.call(box.querySelectorAll('.sg'), function (s) { if (termOf(P, R, Number(s.getAttribute('data-n')))) s.classList.add('t'); });
    var fs = folds(R), closed = new Set(), tech = technicalLines(R), techOpen = !tech.length;
    if (tech.length) {
      // what only identifies the table and its columns is behind a button; every constraint stays (the kinds are Lean's)
      var sc = R.fields.rows.filter(function (r) { return r[4] === 'scope'; })[0], scopeNames = sc && sc[5];
      var tb = h('button', { type: 'button', class: 'techb', 'aria-expanded': 'false' }, scopeNames ? '前提が読むテーブル: ' + scopeNames.join('、') : '対象テーブルと出力の列' + (R.target && !R.target.columns ? '（列の一覧を読み取れない）' : R.target && R.target.columns.length ? '（' + R.target.columns.length + '）: ' + R.target.columns.map(function (c) { return c[0] == null ? '位置 ' + c[2] : c[0]; }).join('、') : ''));
      tb.addEventListener('click', function () { techOpen = !techOpen; tb.setAttribute('aria-expanded', techOpen ? 'true' : 'false'); apply(); });
      var cols = R.target && R.target.columns ? columnsTable(R.target.columns.map(function (c) { return [c[0], c[1]]; }), R.target.table) : null;
      box.insertBefore(h('div', { class: 'tech' }, tb, cols), rows[tech[0]]);
    }
    function apply() {
      var hide = new Set();
      if (!techOpen) tech.forEach(function (l) { hide.add(l); });
      if (cols) cols.hidden = !techOpen;
      fs.forEach(function (f) { if (closed.has(f.l)) f.lines.forEach(function (l) { hide.add(l); }); });
      rows.forEach(function (r, i) { if (hide.has(i)) r.setAttribute('hidden', 'hidden'); else r.removeAttribute('hidden'); });
      fs.forEach(function (f) {
        var b = rows[f.l].querySelector('.fd'), c = closed.has(f.l);
        b.setAttribute('aria-expanded', c ? 'false' : 'true');
        if (c) rows[f.l].setAttribute('data-folded', ''); else rows[f.l].removeAttribute('data-folded');
        b.title = (c ? '開く' : '畳む') + '（下の ' + f.lines.length + ' 行）';
      });
    }
    fs.forEach(function (f) {
      var b = h('button', { type: 'button', class: 'fd', 'aria-expanded': 'true', 'aria-label': 'この行の下の入れ子（' + f.lines.length + ' 行）を畳む・開く', tabindex: '-1' });
      function span(on) { [f.l].concat(f.lines).forEach(function (l) { rows[l].classList.toggle('span', on); }); rows[f.l].classList.toggle('spanhead', on); }
      b.addEventListener('mouseenter', function () { span(true); }); b.addEventListener('mouseleave', function () { span(false); });
      b.addEventListener('focus', function () { span(true); }); b.addEventListener('blur', function () { span(false); });
      b.addEventListener('click', function (ev) { ev.stopPropagation(); if (closed.has(f.l)) closed.delete(f.l); else closed.add(f.l); apply(); });
      rows[f.l].insertBefore(b, rows[f.l].firstChild);
    });
    apply();
    if (R.target && R.target.why) box.insertBefore(h('p', { class: 'meta' }, R.target.why), box.firstChild);
    var chosen = null;
    box.addEventListener('click', function (ev) {
      var s = ev.target.closest && ev.target.closest('.sg');
      if (!s || !box.contains(s)) return;
      var vr = s.getAttribute('data-vr');
      if (vr != null) { chosen = chosen === vr ? null : vr; markVar(box, 'data-vr', vr, chosen != null); }
      var t = termOf(P, R, Number(s.getAttribute('data-n')));
      if (t && t.k === 'name') t.decl = decl;
      if (t) (onTerm || function (x, o) { panel.open(P, x, o, panel.el.contains(box)); })(t, s);
    });
    rove(box, '.sg, .fd', true);
    return box;
  }
  function unreadList(P, R) {
    return h('div', { class: 'unread' }, h('p', null, label(P, 'unread', 'Lean の原文のまま示した部分がある。')),
      h('ul', null, R.unread.map(function (u) {
        return h('li', { 'data-p': u[0] }, h('code', { class: 'lean' }, u[1]), ' ', h('span', { class: 'meta' }, '理由: '), h('span', { lang: 'en', class: 'diag' }, u[2]));
      })));
  }

  /* ---------- keyboard: one tab stop per display, arrows move inside it ---------- */
  function rove(box, sel, byLine) {
    function items() { return Array.prototype.filter.call(box.querySelectorAll(sel), function (e) { return !e.closest('[hidden]'); }); }
    var first = true;
    box.addEventListener('focusin', function (ev) {
      if (ev.target === box) { var xs = items(); if (xs.length) { xs[0].setAttribute('tabindex', '0'); xs[0].focus(); } }
    });
    setTimeout(function () { var xs = items(); if (xs.length && first) { xs[0].setAttribute('tabindex', '0'); first = false; } }, 0);
    box.addEventListener('keydown', function (ev) {
      var xs = items(), cur = ev.target.closest ? ev.target.closest(sel) : null, i = xs.indexOf(cur), j = -1;
      if (i < 0) return;
      if (ev.key === 'ArrowRight') j = i + 1;
      else if (ev.key === 'ArrowLeft') j = i - 1;
      else if (ev.key === 'Home') j = 0;
      else if (ev.key === 'End') j = xs.length - 1;
      else if (ev.key === 'ArrowDown' || ev.key === 'ArrowUp') {
        if (!byLine) j = ev.key === 'ArrowDown' ? i + 1 : i - 1;
        else {
          var row = cur.closest('.rl'), dir = ev.key === 'ArrowDown' ? 1 : -1, k = i;
          while (k + dir >= 0 && k + dir < xs.length && xs[k + dir].closest('.rl') === row) k += dir;
          k += dir;
          if (k >= 0 && k < xs.length && dir < 0) { var r2 = xs[k].closest('.rl'); while (k - 1 >= 0 && xs[k - 1].closest('.rl') === r2) k--; }
          j = k;
        }
      } else if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); cur.dispatchEvent(new MouseEvent('click', { bubbles: true })); return; }
      else return;
      ev.preventDefault();
      if (j < 0 || j >= xs.length) return;
      xs.forEach(function (x) { x.setAttribute('tabindex', '-1'); });
      xs[j].setAttribute('tabindex', '0'); xs[j].focus();
    });
  }

  /* ---------- highlighting by place: reading, table, formula and printed Lean of one proposition ---------- */
  function linker(root) {
    var sticky = null;
    function mark(place, al) {
      Array.prototype.forEach.call(root.querySelectorAll('.hl'), function (e) { e.classList.remove('hl'); });
      if (place == null) return;
      if (al != null) {
        var ps0 = []; Array.prototype.forEach.call(root.querySelectorAll('[data-disp="reading"] [data-al="' + al + '"]'), function (e) { var q = e.getAttribute('data-p'); if (q != null && ps0.indexOf(q) < 0) ps0.push(q); });
        ps0.forEach(function (q) { mark1(q); }); return;
      }
      mark1(place);
    }
    function mark1(place) {
      Array.prototype.forEach.call(root.querySelectorAll('[data-disp]'), function (disp) {
        var kind = disp.getAttribute('data-disp');
        if (place.charAt(0) === '=' && (kind === 'formula' || kind === 'lean')) return;
        var els = Array.prototype.slice.call(disp.querySelectorAll('[data-p]')).filter(function (e) { var a = e.getAttribute('data-a'); return a == null || place.indexOf(a) === 0; });
        var hit = els.filter(function (e) { return e.getAttribute('data-p').indexOf(place) === 0; });
        if (!hit.length) {
          var best = null;
          els.forEach(function (e) { var p = e.getAttribute('data-p'); if (p && place.indexOf(p) === 0 && (best == null || p.length > best.length)) best = p; });
          if (best != null) hit = els.filter(function (e) { return e.getAttribute('data-p') === best; });
        }
        hit.forEach(function (e) { e.classList.add('hl'); });
      });
    }
    function placeOf(t) { var e = t && t.closest ? t.closest('[data-p]') : null; return e && root.contains(e) && e.closest('[data-disp]') ? e.getAttribute('data-p') : null; }
    function alOf(t) { var e = t && t.closest ? t.closest('[data-p]') : null; return e ? e.getAttribute('data-al') : null; }
    root.addEventListener('mouseover', function (ev) { var p = placeOf(ev.target); if (p != null) mark(p, alOf(ev.target)); });
    root.addEventListener('mouseout', function (ev) { if (placeOf(ev.target) != null) mark(sticky && sticky[0], sticky && sticky[1]); });
    root.addEventListener('focusin', function (ev) { var p = placeOf(ev.target); if (p != null) mark(p, alOf(ev.target)); });
    root.addEventListener('focusout', function () { mark(sticky && sticky[0], sticky && sticky[1]); });
    root.addEventListener('click', function (ev) {
      var p = placeOf(ev.target);
      if (p == null) return;
      sticky = sticky && sticky[0] === p ? null : [p, alOf(ev.target)]; mark(p, alOf(ev.target));
    });
  }

  /* ---------- the structure table of a reading ---------- */
  function cellView(R, c) {
    var out = [];
    if (c.length === 3) {
      var ln = R.lines[c[0]];
      out.push(h('div', { class: 'tc' }, ln.slice(1).filter(function (s) { return within(R, s[1], c[2]); }).map(function (s) { return segEl(R, s, true); })));
    } else for (var i = c[0]; i <= c[1]; i++) {
      var l = R.lines[i];
      out.push(h('div', { class: 'tc' }, headEl(l[0]), h('span', { class: 'rb' }, l.slice(1).map(function (s) { return segEl(R, s, true); }))));
    }
    return out;
  }
  function onTermIn(P, box, R, decl) {
    box.addEventListener('click', function (ev) {
      var s = ev.target.closest && ev.target.closest('.sg');
      if (!s || !box.contains(s)) return;
      var t = termOf(P, R, Number(s.getAttribute('data-n')));
      if (t && t.k === 'name') t.decl = decl;
      if (t) panel.open(P, t, s, false);
    });
  }
  function structTable(P, R, decl) {
    var w = h('div', { class: 'tables' });
    if (R.table) {
      var tb = h('table', { class: 'st', 'data-disp': 'table' });
      R.table.forEach(function (row) {
        row[1].forEach(function (c, i) {
          tb.appendChild(h('tr', null, i === 0 ? h('th', { scope: 'row', rowspan: String(row[1].length) }, label(P, row[0], row[0])) : null, h('td', null, cellView(R, c))));
        });
      });
      rove(tb, '.sg', false); onTermIn(P, tb, R, decl);
      w.appendChild(h('div', { class: 'scroll' }, tb));
    }
    if (R.fields) {
      var at = lineOfSubtree(R, R.fields.subject), subj = at < 0 ? [] : R.lines[at].slice(1).filter(function (s) { return within(R, s[1], R.fields.subject); });
      var ft = h('table', { class: 'st', 'data-disp': 'table' }, subj.length ? h('caption', null, subj.map(function (s) { return segEl(R, s, true); })) : null, h('tr', null, h('th', null, label(P, 'item', '項目')), h('th', null, label(P, 'content', '内容'))));
      R.fields.rows.forEach(function (r) {
        ft.appendChild(h('tr', null, h('th', { scope: 'row' }, r[0], r[0] !== short(r[1]) ? [h('br'), h('code', { class: 'small' }, short(r[1]))] : null), h('td', null, cellView(R, [r[2], r[3]]))));
      });
      rove(ft, '.sg', false); onTermIn(P, ft, R, decl);
      w.appendChild(h('div', { class: 'scroll' }, ft));
    }
    return w;
  }

  /* ---------- the formula: the display model the generator made, drawn as MathML ---------- */
  function madd(e, c) { if (c == null || c === false) return; if (Array.isArray(c)) { c.forEach(function (x) { madd(e, x); }); return; } e.appendChild(c instanceof Node ? c : document.createTextNode(String(c))); }
  function mm(tag, cls) { var e = document.createElementNS(MML, tag), i; if (cls) e.setAttribute('class', cls); for (i = 2; i < arguments.length; i++) madd(e, arguments[i]); return e; }
  function mo(t) { return mm('mo', null, t); }
  function segText(s) { return (s || []).map(function (x) { return typeof x === 'string' ? x : x[1]; }).join(''); }
  var BINDER = { all: 1, ex: 1, lam: 1 };
  function formula(P, m, d) {
    var vars = m.vars, R = P.sym;
    function rule(id) { return R.get(id) || { prec: 9, sym: id, form: 'call' }; }
    function prec(n) {
      if (n.k === 'op') return rule(n.r).prec;
      if (BINDER[n.k] || n.k === 'app' && n.r === 'ite') return 0;
      if (n.k === 'lean' && /\s/.test(segText(n.t))) return 0;
      return 9;
    }
    var total = {}, nth = [];
    vars.forEach(function (x) { total[x.n] = (total[x.n] || 0) + 1; nth.push(total[x.n]); });
    function placed(e, n) { if (n && n.p != null && n.p !== '') { e.setAttribute('data-p', n.p); e.setAttribute('tabindex', '-1'); } return e; }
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
    // a variable keeps the number of its binder (`v`): the same number is the same variable
    function v(id) {
      var x = vars[id], e = mm('mi', 'mv', x ? x.n : '?');
      if (x && total[x.n] > 1) e = mm('msub', null, e, mm('mn', null, String(nth[id])));
      e.setAttribute('data-v', String(id));
      return e;
    }
    function cst(text, name) { var e = mm('mi', 'mc', text); if (name) e.setAttribute('data-c', name); return e; }
    function par(n, need) { var r = inl(n); return need ? mm('mrow', null, mo('('), r, mo(')')) : r; }
    function inl(n) { return placed(inl0(n), n); }
    function inl0(n) {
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
    function blk(n, top) {
      var box, cur, rows, ru, x;
      if (BINDER[n.k]) {
        box = h('div', { class: 'fq' }); cur = n;
        while (BINDER[cur.k]) {
          x = vars[cur.v];
          var mth = mm('math', null, cur.k === 'lam' ? v(cur.v) : mm('mrow', null, ruled(mo(rule(cur.k).sym), cur.k), v(cur.v)));
          placed(mth, cur);
          box.appendChild(h('div', { class: 'fb' }, top && m.of === 'body' && cur.k === 'lam' ? h('span', { class: 'fw' }, '引数 ') : null, mth, ' : ', h('code', null, segText(x.ty)), top && m.of === 'body' && cur.k === 'lam' ? null : cur.k === 'lam' ? ' ↦' : ' ,'));
          cur = cur.c[0];
          if (top && m.of === 'body' && cur.k !== 'lam') top = false;
        }
        box.appendChild(blk(cur));
        return box;
      }
      if (n.k === 'op' && (n.r === 'imp' || n.r === 'and' || n.r === 'or' || n.r === 'iff') && size(n) > 60) {
        ru = rule(n.r); rows = []; cur = n;
        var ops = [];
        if (n.r === 'iff') { rows.push(n.c[0]); ops.push(n); cur = n.c[1]; }
        else while (cur.k === 'op' && cur.r === n.r) { rows.push(cur.c[0]); ops.push(cur); cur = cur.c[1]; }
        rows.push(cur);
        box = h('div', { class: 'fr' });
        rows.forEach(function (r, i) {
          var sym = h('span', { class: 'fs' }, i ? ru.sym : '');
          if (i) { placed(sym, ops[i - 1]); ruled(sym, n.r); }
          box.appendChild(h('div', { class: 'frow' }, sym, h('div', { class: prec(r) <= ru.prec ? 'fg' : null }, blk(r))));
        });
        return box;
      }
      return line(inl(n));
    }
    var out = h('div', { class: 'fm', 'data-disp': 'formula' }, blk(m.m, true));
    rove(out, '[data-p]', false);
    var chosen = null;
    out.addEventListener('click', function (ev) {
      var t = ev.target.closest ? ev.target.closest('[data-v],[data-c],[data-r]') : null;
      if (!t || !out.contains(t)) return;
      if (t.hasAttribute('data-v')) {
        var id = t.getAttribute('data-v');
        chosen = chosen === id ? null : id; markVar(out, 'data-v', id, chosen != null);
        panel.open(P, { k: 'fvar', m: m, v: Number(id), d: d }, t, false);
      } else if (t.hasAttribute('data-c') && P.index.has(t.getAttribute('data-c'))) panel.open(P, { k: 'decl', name: t.getAttribute('data-c') }, t, false);
      else if (t.hasAttribute('data-r') && P.sym.has(t.getAttribute('data-r'))) panel.open(P, { k: 'sym', id: t.getAttribute('data-r') }, t, false);
    });
    return out;
  }
  function formulaView(P, d) {
    var m = d && d.views && d.views.math;
    if (!m) return h('p', { class: 'meta' }, 'この宣言には数式の表示が無い。');
    if (m.none) return h('p', { class: 'meta' }, '数式では表示していない（表示モデルから元の項を組み立て直す照合に通らなかった）。Lean の表記を見る。');
    var syms = m.rules.map(function (id) { return P.sym.get(id); }).filter(Boolean);
    return h('div', null, formula(P, m, d),
      m.hidden ? h('p', { class: 'meta' }, 'Lean が自動で補う引数 ' + m.hidden + ' 個は数式に出していない。') : null,
      syms.length ? h('p', { class: 'meta syms' }, 'この式の記号: ', syms.map(function (r, i) { return [i ? '　' : '', termBtn(P, { k: 'sym', id: r.id }, r.sym + ' ' + r.read)]; })) : null,
      h('p', { class: 'meta' }, '変数・定義の名前・記号を選ぶと説明が開く。変数を選ぶと、同じ変数（同じ束縛）の所に印が付く。'));
  }
  /* The printed Lean of the proposition, the form the places refer to; each piece keeps its place. */
  function leanView(P, R) {
    var pre = h('pre', { class: 'lean', 'data-disp': 'lean' });
    R.lean.forEach(function (s) {
      var e;
      if (s[1] == null || s[1] === '') e = document.createTextNode(s[0]);
      else {
        e = h('span', { 'data-p': s[1], tabindex: '-1' }, s[0]);
        if (s[2]) { e.classList.add('lc'); e.setAttribute('data-c', s[2]); }
      }
      pre.appendChild(e);
    });
    pre.addEventListener('click', function (ev) {
      var c = ev.target.closest && ev.target.closest('[data-c]');
      if (c && pre.contains(c) && P.index.has(c.getAttribute('data-c'))) panel.open(P, { k: 'decl', name: c.getAttribute('data-c') }, c, false);
    });
    rove(pre, '[data-p]', false);
    return pre;
  }
  /* Tables and data structures of definitions (decided and checked by the generator). */
  // why a definition whose arguments are all finite has no table; where they are not, no table is to be expected
  var NOTABLE = { 'too-many': '入力の組合せが上限を超える', 'no-value': '結果を値として評価できない', 'too-much': '評価の計算の量が上限に達した', 'too-long': '値が大きすぎて、書き出せない', internal: '検査に通らなかった' };
  function tableDecl(P, d) {
    var t = d.views.table, w = h('div', { class: 'dg' }), full = !t.folded;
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
      body.appendChild(h('div', { class: 'scroll' }, tb));
      foot.textContent = '';
      add(foot, '入力 ' + t.inputs + ' 通りのすべてについて、Lean の定義を評価した値。入力に漏れが無いことと各行の値は、生成時に Lean のカーネルが検査した。');
      if (t.folded) {
        add(foot, full ? ' 全行を表示中。' : ' 結果が変わらない列を「どれでも」にまとめた ' + t.folded.length + ' 行（全行と同じ判定になることを検査済み）。');
        var b = h('button', { class: 'pbtn allrows', type: 'button', 'aria-expanded': String(full) }, full ? 'まとめた表に戻す' : '全 ' + t.inputs + ' 行を表示');
        b.addEventListener('click', function () { full = !full; draw(); });
        add(foot, ' '); foot.appendChild(b);
      }
    }
    draw();
    return w;
  }
  function fieldsDecl(P, d) {
    var f = d.views.fields, tb = h('table', { class: 'dt' });
    if (f.structure) {
      tb.appendChild(h('tr', null, h('th', null, '項目'), h('th', null, '型')));
      f.constructors[0].fields.forEach(function (x) { tb.appendChild(h('tr', null, h('td', null, x[0]), h('td', null, leanSegs(P, x[1])))); });
    } else {
      tb.appendChild(h('tr', null, h('th', null, '形'), h('th', null, '持つ値')));
      f.constructors.forEach(function (c) {
        var td = h('td');
        if (!c.fields.length) add(td, none('なし'));
        c.fields.forEach(function (x, i) { if (i) add(td, '、 '); add(td, x[0] + ' : '); add(td, leanSegs(P, x[1])); });
        tb.appendChild(h('tr', null, h('td', null, c.short), td));
      });
    }
    return h('div', null, h('div', { class: 'scroll' }, tb), h('p', { class: 'meta' }, '型の定義から取り出した項目。矢印や流れは描かない。'));
  }

  /* ---------- descriptions written by the author ---------- */
  /* a text of the author: a name between back quotes is drawn as code */
  function tx(t) { return typeof t !== 'string' || t.indexOf('`') < 0 ? t : t.split(/`([^`]+)`/).map(function (x, i) { return i % 2 ? h('code', null, x) : x; }); }
  function blocks(bs) {
    return (bs || []).map(function (b) {
      if (b[0] === 'h') return h('h5', null, tx(b[1]));
      if (b[0] === 'ul') return h('ul', null, b[1].map(function (x) { return h('li', null, tx(x)); }));
      return h('p', null, tx(b[1]));
    });
  }
  function section(P, s) {
    var title = P.words.get(s.role) || s.role, body;
    if (s.role === 'scene') body = h('dl', { class: 'scene' },
      h('dt', null, P.words.get('who') || '誰が'), h('dd', null, tx(s.who) || none()),
      h('dt', null, P.words.get('situation') || '状況'), h('dd', null, tx(s.situation) || none()),
      h('dt', null, P.words.get('wants') || 'したいこと'), h('dd', null, tx(s.wants) || none()));
    else if (s.checks) body = h('ul', null, s.checks.map(function (c) { return h('li', null, tx(c.what), c.how ? h('div', { class: 'meta' }, (P.words.get('how') || '確かめ方の例') + ': ' + c.how) : null); }));
    else body = blocks(s.blocks);
    return h('section', { class: 'ds ds-' + s.role }, h('h4', null, title), body);
  }

  /* ---------- verification results: saved results as the catalog carries them ----------
   * A saved result is a document `verify --save-result` wrote and `docs --results` compared with the
   * present object (Flowtract.Verify.Saved.shownJson). Whether it is about the present object, its first sentence and
   * every state arrive as data. */
  function resultFor(P, target) { return P.results.filter(function (r) { return r.target === target; })[0] || null; }
  /* Its content is a present result only of a run that ended normally and is about the present object. */
  function isPresent(ts) { return !!ts && ts.correspondence === 'corresponds' && ts.run === 'normal' && !ts.incomplete; }
  var SAME = { equal: '一致する', different: '一致しない', missing: '比べられない' };
  function recordView(P, ts, sr) {
    var x = resOf(sr), tb = h('table', { class: 'dt small cmp' }, h('tr', null, h('th', null, '比べたもの'), h('th', null, '結果'), h('th', null, '保存された値'), h('th', null, '現在の値')));
    (sr.comparisons || []).forEach(function (c) {
      tb.appendChild(h('tr', { class: c.result === 'equal' ? null : 'cdiff' }, h('td', null, c.aboutJa || c.about || c.identification), h('td', null, SAME[c.result] || c.result),
        h('td', null, c.saved != null ? h('code', { class: 'small', title: String(c.saved) }, idShort(c.saved)) : none('なし')),
        h('td', null, c.current != null ? h('code', { class: 'small', title: String(c.current) }, idShort(c.current)) : [none('なし'), c.whyNotAvailable ? h('div', { class: 'meta', lang: 'en' }, c.whyNotAvailable) : null])));
    });
    return [h('p', null, ts.provenanceTextJa), ts.provenanceDetailJa ? h('p', null, ts.provenanceDetailJa) : null,
      ts.changes && ts.changes.length ? h('div', null, h('p', null, '保存した後に、属する条件が変わった命題'), h('ul', null, ts.changes.map(function (m) {
        return h('li', null, h('code', null, m.id), ': ' + m.textJa + (m.recorded !== m.present ? '（' + m.recorded + ' → ' + m.present + '）' : ''));
      }))) : null,
      ts.run !== 'normal' ? h('p', null, ts.runTextJa) : null,
      h('div', { class: 'scroll' }, tb),
      h('dl', { class: 'kv' }, h('dt', null, '保存した実行の終了コード'), h('dd', null, String(x.exit) + (x.reason && x.reason.code ? '（' + x.reason.code + '）' : '')),
        h('dt', null, '保存したファイル'), h('dd', null, h('code', null, sr.file || '')),
        P.cat.project.revision ? [h('dt', null, 'カタログの版'), h('dd', null, h('code', null, P.cat.project.revision))] : null),
      x.message ? [h('p', { class: 'meta' }, '保存した実行が表示したメッセージ' + (ts.correspondence === 'corresponds' ? '' : '（現在の検証対象についての結果ではありません）')), h('p', { lang: 'en', class: 'msg' }, x.message)] : null];
  }
  /* a hash is shortened (the whole value is its title); any other identification (the framework, dialect and engine) in full */
  function idShort(v) { var t = String(v); return /^(sha256:)?[0-9a-f]{24,}$/.test(t) ? t.slice(0, 16) + '…' : t; }
  /* The Japanese of a fixed English text of a saved report, as Lean paired it with exactly that text (`textsJa`,
   * Flowtract.Verify.ReportJa); a text without one is shown in English. The English original stays at hand. */
  function jaMap(sr) {
    if (!sr) return new Map();
    if (!sr._ja) sr._ja = new Map((sr.textsJa || []).map(function (x) { return [x[0], x[1]]; }));
    return sr._ja;
  }
  function jaText(sr, text, cls) {
    if (text == null || text === '') return null;
    var j = jaMap(sr).get(text);
    return j ? h('p', { class: cls || null }, j) : h('p', { class: cls || null, lang: 'en' }, text);
  }
  /* The English originals of texts shown in Japanese, together and on demand. */
  function originals(sr, texts) {
    var xs = texts.filter(function (t) { return t && jaMap(sr).has(t); });
    return xs.length ? fold('英語の原文', function () { return xs.map(function (t) { return h('p', { class: 'meta', lang: 'en' }, t); }); }, 'sm') : null;
  }
  /* a short text inline: the Japanese if Lean paired one, else the English */
  function jaInline(sr, text) { var j = jaMap(sr).get(text); return j ? h('span', { title: text }, j) : h('span', { lang: 'en' }, text); }
  function resOf(sr) { return sr && sr.result || {}; }
  function cxFor(sr, pid) { return (resOf(sr).counterexamples || []).filter(function (c) { return c.proposition === pid; }); }

  /* A table of rows of the value model; rows equal to a row the confirmed cause names are marked. */
  function valText(v) {
    if (v == null) return 'NULL';
    if (typeof v === 'object' && !Array.isArray(v)) { if ('value' in v) return v.value == null ? 'NULL' : String(v.value); return JSON.stringify(v); }
    return String(v);
  }
  function rowKey(r) { return (r || []).map(valText).join('\u0000'); }
  function rowsTable(cols, types, rows, markRow) {
    var tb = h('table', { class: 'dt cx' }, h('tr', null, h('th', { class: 'meta' }, '行番号'), cols.map(function (c, j) { return h('th', null, c, types && types[j] ? h('div', { class: 'meta' }, types[j]) : null); })));
    (rows || []).forEach(function (r, i) {
      var hit = markRow && rowKey(r) === markRow;
      tb.appendChild(h('tr', { class: hit ? 'cxrow' : null }, h('td', { class: 'meta' }, String(i + 1) + (hit ? ' ◀' : '')), (r || []).map(function (v) { return h('td', null, valText(v)); })));
    });
    if (!(rows || []).length) tb.appendChild(h('tr', null, h('td', { colspan: String(cols.length + 1), class: 'meta' }, '行なし（空のテーブル）')));
    return h('div', { class: 'scroll' }, tb);
  }
  /* The functions of the registry that are SQL operators, written as the SQL writes them; the recorded name stays beside. */
  var SQLOP = { '$add': '+', '$equal': '=', '$less': '<', '$and': 'AND', '$or': 'OR' };
  function callText(call) {
    var args = (call.arguments || []).map(valText), op = SQLOP[call.function];
    if (op && args.length === 2 && !call.safe) return args[0] + ' ' + op + ' ' + args[1];
    if (call.function === '$not' && args.length === 1) return 'NOT ' + args[0];
    if (call.function === '$is_null' && args.length === 1) return args[0] + ' IS NULL';
    return (call.safe ? 'SAFE.' : '') + call.function + '(' + args.join(', ') + ')';
  }
  /* A confirmed counterexample (a member of `counterexamples` of the saved report): what is violated, the input, the
   * output or the run-time error, what was confirmed about it; then, on demand, why the input is admissible, the step and
   * values, the proof. What the kernel confirmed is kept apart from the evaluator's auxiliary output; nothing is inferred. */
  function cxView(P, c, sr) {
    var w = h('div', { class: 'cxb' }), ct = c.content || {}, out = ct.outcome || {}, cause = out.cause || null, known = cause && cause.confirmedByKernel;
    // the declared columns the data leave out, per input table, as Lean listed them (Saved.leftOutJson)
    var ci = (resOf(sr).counterexamples || []).indexOf(c), lo = ci >= 0 && sr.leftOut ? sr.leftOut[ci] || [] : [];
    var r = P.cat.requirements.filter(function (q) { return q.item.target === sr.target && q.item.id === c.requirement; })[0], k = Number(String(c.conditionLabel || '').split('#').pop());
    function head(t) { w.appendChild(h('h5', null, t)); }
    w.appendChild(h('p', { class: 'cxh' }, h('b', null, '反例'), '　形式モデル上の反例で、本番のデータではありません。'));
    head('違反した条件');
    w.appendChild(h('p', null, r && r.item.parts[k - 1] ? r.item.parts[k - 1].title : c.condition || ''));
    var markRow = known ? rowKey(cause.row) : null;
    head('入力データ');
    (ct.inputs || []).forEach(function (t) {
      w.appendChild(h('div', { class: 'meta' }, h('code', null, t.table || '')));
      w.appendChild(rowsTable(t.columns || [], t.columnTypes, t.rows, cause && cause.sourceTable === t.table ? markRow : null));
    });
    if (out.kind === 'success') {
      head('出力データ'); w.appendChild(h('div', { class: 'meta' }, h('code', null, out.table || '')));
      var cd = sqlDifferences(sr);
      if (cd.length) { w.appendChild(h('p', null, '列の名前は仕様のものです。SQL の出力の列は、次の位置で仕様と違います。')); w.appendChild(columnDifferenceTable(cd, ['仕様', 'SQL'])); }
      w.appendChild(rowsTable(out.columns || [], out.columnTypes, out.rows, null));
    } else { head('実行時エラー'); w.appendChild(h('p', null, known && cause.error ? jaInline(sr, cause.error.text) : out.kind === 'failure' ? '実行は失敗し、結果は書かれません。' : jaInline(sr, out.text || out.kind || ''))); }
    head(known ? '確認された原因' : '確認された違反');
    if (known) w.appendChild(h('p', null, '印（◀）の行から ', stepText(cause), cause.call ? [' を計算するとき、', h('code', { class: 'cxval' }, callText(cause.call)), ' がこのエラーになります。'] : ' を計算するときに、このエラーになります。'));
    else if (out.kind === 'success') w.appendChild(h('p', null, 'この入力に対して、上の出力は許される結果で、条件を満たしません。どの行が違反したか、SQL のどの処理が原因かは、この検証では特定できません。'));
    else w.appendChild(h('p', null, 'この入力に対して、実行が失敗し得ます。失敗する箇所は特定していません。'));
    add(w, sqlView(P, sr, known ? cause.node : null));
    var texts = [];
    function ja(t) { if (t) texts.push(t); return jaText(sr, t); }
    w.appendChild(fold('この入力が許される理由（スキーマと前提）', function () {
      var pr = c.premisesThatHold || {}, as = pr.statedAssumptions || [];
      return [(ct.inputs || []).map(function (t) {
        var left = (lo.filter(function (x) { return x.table === t.table; })[0] || {}).leftOut || [], sc = P.schemas.get(t.table);
        return [sc ? columnsTable(sc, t.table) : h('p', null, h('code', null, t.table)),
          left.length ? h('p', { class: 'meta' }, '値を示していないカラム（形式モデルは値を扱わない）: ', left.map(function (n, i) { return [i ? '、' : '', h('code', null, n)]; })) : null];
      }), h('p', null, '入力は、このスキーマに合うことを確認済みです（型、NULL の無いカラムに NULL が無いこと）。'),
        as.length ? [h('p', null, '入力は、次の前提をすべて満たすことを確認済みです。'), h('ul', null, as.map(function (a) { return h('li', null, premiseTitle(P, textOf(a))); }))] : h('p', null, 'この条件に明示された前提はありません。')];
    }, 'sm'));
    w.appendChild(fold(cause ? '値と処理の詳細' : '実行の詳細', function () {
      return [cause ? h('dl', { class: 'kv' },
        h('dt', null, 'ノード'), h('dd', null, h('code', null, cause.node || '')),
        h('dt', null, '処理'), h('dd', null, stepText(cause)),
        h('dt', null, '行'), h('dd', null, rowsTable(cause.rowColumns || [], cause.rowColumnTypes, [cause.row], null)),
        cause.call ? [h('dt', null, '計算'), h('dd', null, h('code', null, callText(cause.call)), h('span', { class: 'meta' }, '（' + cause.call.function + (cause.call.argumentTypes ? '、引数の型 ' + cause.call.argumentTypes.join('、') : '') + '）'))] : null,
        cause.error ? [h('dt', null, 'エラー'), h('dd', null, jaInline(sr, cause.error.text), ' ', h('code', null, cause.error.code))] : null) : null,
        cause && !known ? h('p', null, 'この原因は作成者が述べたもので、確認されていません。') : null,
        cause ? ja(cause.text) : ja(out.causeText), cause && cause.call ? ja(cause.call.text) : null,
        c.executionContext ? ja(c.executionContext.text) : null,
        out.auxiliary ? h('div', { class: 'aux' }, h('b', null, '補助の情報（確認されていない計算結果）'), ja(out.auxiliary.computedNote), (out.auxiliary.computedDetail || []).map(function (d) { return h('div', null, h('code', null, d.node), ' ', jaInline(sr, d.error)); })) : null,
        ct.authorNote && ct.authorNote.text ? h('p', null, h('span', { class: 'meta' }, '反例の作成者の覚え書き: '), ct.authorNote.text) : null];
    }, 'sm'));
    w.appendChild(fold('確認の根拠', function () {
      return [c.confirmed ? h('dl', { class: 'kv' }, h('dt', null, '確認した定理'), h('dd', null, h('code', null, c.confirmed.theorem || '')), h('dt', null, '示したこと'), h('dd', null, h('code', null, c.confirmed.proves || '')), h('dt', null, '確認'), h('dd', null, jaInline(sr, c.confirmed.by || ''))) : null,
        ja(c.scopeText), c.realizability ? ja(c.realizability.text) : null, [c.reason, c.expected, c.premisesThatHold && c.premisesThatHold.text].map(ja), originals(sr, texts)];
    }, 'sm'));
    return w;
  }
  /* The compiled SQL of the nodes the saved result is about, the final one first: what a person compares the input and the
   * output with. Where the check determined the node of an error, that one is open instead. */
  var SQLLINES = 20;
  function sqlView(P, sr, node) {
    var im = resOf(sr).implementation || {}, cl = (im.closure || []).filter(function (n) { return (n.sql || []).length; }), first = node && cl.some(function (n) { return n.node === node; }) ? node : im.target;
    if (!cl.length) return [h('h5', null, '処理（SQL）'), h('p', null, 'この検証結果には SQL が記録されていません。')];
    cl = cl.filter(function (n) { return n.node === first; }).concat(cl.filter(function (n) { return n.node !== first; }).reverse());
    return [h('h5', null, '処理（SQL）'), cl.map(function (n) {
      var ls = n.sql.slice(), f;
      while (ls.length && !ls[0].trim()) ls.shift();
      while (ls.length && !ls[ls.length - 1].trim()) ls.pop();
      f = fold([h('code', null, n.node), n.node === im.target ? '（最終テーブル）' : ''], function () { return h('pre', { class: 'lean src sql' }, ls.join('\n')); }, 'sm', n.node === first && ls.length <= SQLLINES);
      f.setAttribute('data-sql', n.node); return f;
    })];
  }
  /* the step of the SQL a cause names */
  function stepText(cause) {
    var q = cause.part;
    if (q && q.kind === 'select') return ['SELECT の列 ', h('code', null, q.columnName || String(q.column))];
    return q && (q.kind === 'filter' || q.kind === 'filterNotBool') ? 'WHERE の条件' : cause.partText || (q && q.kind) || '';
  }
  function textOf(x) { return typeof x === 'string' ? x : x && (x.text || x.name || x.id) || JSON.stringify(x); }
  /* A premise by its title; its Lean name where it has none. */
  function premiseTitle(P, name) {
    var b = termBtn(P, { k: 'decl', name: name }, short(name));
    declOf(P, name).then(function (d) { var tt = titleOf(d); if (tt) { b.textContent = ''; add(b, tx(tt)); } else b.classList.add('code'); }, function () {});
    return b;
  }
  /* A proposition by its identifier, with the title of its statement where the catalog has it: two may share a statement. */
  function propName(P, statement, id) { return [h('code', null, id), statement && P.index.has(statement) ? ['（', premiseTitle(P, statement), '）'] : null]; }
  /* What a saved result says about one proposition, when Lean attached a state of that result to it. */
  function propResultView(P, sr, prop) {
    var x = resOf(sr), w = h('div', { class: 'pres' });
    (x.propositions || []).concat(x.normalExecution || []).filter(function (q) { return q.id === prop.id; }).forEach(function (q) {
      if (q.reasons && q.reasons.length) w.appendChild(h('div', null, '証明されていない理由', h('ul', null, q.reasons.map(function (t) { return h('li', null, jaInline(sr, textOf(t))); }))));
      cxFor(sr, q.id).forEach(function (c) { w.appendChild(cxView(P, c, sr)); });
    });
    return w;
  }

  /* ---------- a requirement page ---------- */
  function charsOf(s) { return (s.blocks || []).reduce(function (n, b) { return n + (Array.isArray(b[1]) ? b[1].join('') : String(b[1])).length; }, 0); }
  /* What the author wrote about a requirement as a whole. Its scope, what it does not cover and its limits are named in
   * view: a short one is read in place, a long one opens under its name; trust boundary and the like are one fold. */
  var BOUNDS = ['scope', 'outOfScope', 'limits', 'confirm'], SHORT = 160;
  function boundPart(P, s) {
    var e = s.role === 'confirm' || charsOf(s) <= SHORT ? section(P, s) : fold(P.words.get(s.role) || s.role, function () { return h('div', { class: 'ds' }, blocks(s.blocks)); }, 'sm');
    e.setAttribute('data-role', s.role); return e;
  }
  function itemText(P, it) {
    var desc = it.description || [], w = h('div', { class: 'bounds' }), rest = desc.filter(function (s) { return !GIST[s.role] && BOUNDS.indexOf(s.role) < 0; });
    desc.filter(function (s) { return GIST[s.role]; }).forEach(function (s) { w.appendChild(h('div', { class: 'summary', 'data-role': s.role }, blocks(s.blocks))); });
    BOUNDS.forEach(function (role) {
      desc.filter(function (s) { return s.role === role; }).forEach(function (s) {
        w.appendChild(boundPart(P, s));
      });
    });
    if (rest.length) { var f = fold('要件の技術的な説明', function () { return rest.map(function (s) { return section(P, s); }); }, 'sm'); f.setAttribute('data-role', rest.map(function (s) { return s.role; }).join(' ')); w.appendChild(f); }
    return w.childNodes.length ? w : null;
  }
  var GIST = { summary: 1, unstructured: 1 };
  var INPLACE = { notFormal: 1, outOfScope: 1, limits: 1, confirm: 1 };
  /* A proposition: title first (the author's title, else the Lean name, marked), the reading, then on demand the rest.
   * The proposition of normal execution (`ctx.run`: its final table) is read as the statement about this pipeline, which
   * Lean made (`runs` of the catalog); the definition of the notion, the same for every pipeline, opens below it. */
  function propBlock(P, name, prop, ctx) {
    var root = h('div', { class: 'prop', 'data-prop': name });
    var slot = h('div', { class: 'loading' }, h('p', { class: 'meta' }, '読み込み中…'));
    root.appendChild(slot);
    var run = ctx && ctx.run != null ? P.runs.get(ctx.run) : null;
    /* a statement that could not be read is said with its reason; a catalog without one says so */
    if (ctx && ctx.run != null && !run) run = { extent: 'none', why: 'the catalog has no statement for this table' };
    if (run) root.setAttribute('data-run', ctx.run);
    root.ready = Promise.all([declOf(P, name), readingOf(P, name)]).then(function (xs) {
      var d = xs[0], R = run || xs[1], out = [], st = ctx && ctx.state;
      if (!ctx || !ctx.titled) out.push(h('div', { class: 'ph' }, propTitle(P, name, d), st && !ctx.only ? stWord(st.status, st.of) : null, P.declMark && P.declMark.get(name) ? markSpan(P.declMark.get(name)) : null));
      out.push(problemsOf(P, [name]));
      if (R && R.lines) {
        out.push(readingView(P, R, d, null));
        if (R.unread && R.unread.length) out.push(unreadList(P, R));
      } else if (R && R.extent === 'none') {
        out.push(h('p', { class: 'warn' }, label(P, 'none', '読み下しは示さない。'), ' ', h('span', { lang: 'en', class: 'diag' }, R.why || '')));
      } else out.push(h('p', { class: 'warn' }, 'この命題には読み下しがありません。Lean の原文を見てください。'));
      out.push(premisesOf(P, prop, ctx && ctx.common, st));
      if (st) out.push(propResultView(P, ctx.result, prop));
      if (R && (R.table || R.fields)) out.push(fold('構造の表', function () { return structTable(P, R, d); }));
      if (d.views && d.views.math && !run) out.push(fold('数式', function () { return formulaView(P, d); }));
      out.push(fold('Lean の原文', function () {
        var w = h('div');
        if (R && R.lean) w.appendChild(h('div', null, h('h5', null, 'Lean の標準の表記'), leanView(P, R)));
        else if (d.pp && d.pp.signature) w.appendChild(h('div', null, h('h5', null, 'Lean の標準の表記'), h('pre', { class: 'lean' }, leanSegs(P, d.pp.signature))));
        if (!run) { add(w, d.source ? h('div', null, h('h5', null, 'ファイルに書かれた原文'), sourceNote(P, name), h('pre', { class: 'lean src' }, d.source)) : sourceNote(P, name)); }
        return w;
      }));
      if (run) out.push(fold('正常実行の定義（どのパイプラインにも共通）', function () {
        return [xs[1] && xs[1].lines ? readingView(P, xs[1], d, null) : null,
          d.views && d.views.math ? h('div', null, h('h5', null, '数式'), formulaView(P, d)) : null,
          d.source ? h('div', null, h('h5', null, 'ファイルに書かれた原文'), sourceNote(P, name), h('pre', { class: 'lean src' }, d.source)) : sourceNote(P, name)];
      }));
      out.push(fold('関連する定義と技術的な詳細', function () { return techView(P, d, R, prop); }));
      slot.textContent = ''; slot.className = ''; add(slot, out);
      return d;
    }, function (e) { slot.textContent = ''; slot.className = ''; slot.appendChild(h('p', { class: 'warn' }, String(e && e.message || e))); });
    linker(root);
    return root;
  }
  /* The premises a proposition of a requirement system is stated under (the common assumptions of its system and its own),
   * each by its title and its reading. On inputs where one does not hold the proposition says nothing. How the saved run
   * classed each is attached by Lean to the state of the proposition, in the same order (Status.premisesUse). */
  var USE = { needingOutsideConfirmation: '外部で確認する前提', unusedInThisRun: 'この検証の証明では使われていない', undetermined: '証明に使われたかどうかを確定できない' };
  function premisesOf(P, prop, common, state) {
    if (!prop) return null;
    var own = prop.assumptions || [], all = (common || []).map(function (a) { return [a, true]; }).concat(own.map(function (a) { return [a, false]; }));
    if (!all.length) return null;
    return h('div', { class: 'pprem' }, h('h5', null, '前提'), h('p', { class: 'meta' }, 'この命題は、次の前提がすべて成り立つ入力についてだけ述べています。'),
      h('ul', { class: 'premlist' }, all.map(function (x, k) {
        var name = String(x[0]), u = state && state.uses[k], li = h('li', null, premiseTitle(P, name), x[1] ? h('span', { class: 'meta' }, '　（全命題に共通）') : null,
          u && u.name === name && u.use ? h('span', { class: 'meta' }, '　' + (USE[u.use] || u.use)) : null);
        Promise.all([declOf(P, name), readingOf(P, name)]).then(function (xs) { if (xs[1] && xs[1].lines) li.appendChild(h('div', { class: 'premrd' }, readingView(P, xs[1], xs[0], null))); }, function () {});
        return li;
      })));
  }
  function propTitle(P, name, d) {
    var tt = titleOf(d);
    return tt ? h('span', { class: 'pt' }, tx(tt)) : h('span', { class: 'pt untitled' }, h('code', null, short(name)), '（題名なし）');
  }
  function techView(P, d, R, prop) {
    var w = h('div', { class: 'tech' });
    var refs = (d.references || []).map(function (x) { return x[0]; }).filter(function (x) { return x !== d.name; });
    add(w, refsNote(d));
    if (refs.length) w.appendChild(h('div', null, h('h5', null, '直接参照している宣言'), h('ul', { class: 'refs' }, refs.map(function (x) { return h('li', null, termBtn(P, { k: 'decl', name: x }, x, 'code')); }))));
    var vars = d.about && d.about.vars || [];
    if (vars.length) w.appendChild(h('div', null, h('h5', null, '著者が書いた変数の説明'), h('div', { class: 'scroll' }, h('table', { class: 'dt small' },
      h('tr', null, h('th', null, 'Lean での名前'), h('th', null, '意味'), h('th', null, '例')),
      vars.map(function (v) { return h('tr', null, h('td', { class: 'code' }, v[0]), h('td', null, v[1] || none(), problemsOf(P, [d.name], v[0])), h('td', null, v[2] || none())); })))));
    w.appendChild(h('dl', { class: 'kv' },
      h('dt', null, 'Lean の名前'), h('dd', null, termBtn(P, { k: 'decl', name: d.name }, d.name, 'code')),
      prop ? [h('dt', null, '命題の識別子'), h('dd', null, h('code', null, prop.id)), h('dt', null, '命題の種類'), h('dd', null, PROPKIND[prop.kind] || prop.kind)] : null,
      h('dt', null, '宣言の種類'), h('dd', null, kindWord(d.kind) || '—'),
      h('dt', null, '使っている公理'), h('dd', null, d.axioms && d.axioms.length ? d.axioms.join('、') : '無い'),
      h('dt', null, '識別値'), h('dd', null, h('code', { class: 'small' }, d.digest || '—')),
      null));
    w.appendChild(h('p', { class: 'meta' }, link(declRoute(P, d.name), null, '宣言のページ（原文・完全な形・依存）')));
    return w;
  }
  function goalPath(P, id) { var out = []; for (var g = P.goals.get(id), n = 0; g && n < 50; g = P.goals.get(g.parent), n++) out.unshift(g); return out; }
  function goalsOf(P, r) { return P.cat.goals.filter(function (g) { return (P.goalItems.get(g.id) || []).some(function (x) { return x.join('\u0000') === keyOf(r.item); }); }); }
  /* The statement lists of a requirement: per condition the entries in the requirement's own list. */
  function condStatements(r, c) {
    var byDigest = new Map(); r.statements.forEach(function (s) { byDigest.set(s.digest, s); });
    return c.statements.map(function (dg) { return { dg: dg, s: byDigest.get(dg) }; });
  }
  /* The state of a condition, by its position in the requirement: Lean gives the position (`index`, from 1), and the
   * catalog lists the conditions of a requirement system in the same order (Status.requirementState_conditions,
   * Describe.Check.systemItems_conditions); nothing is matched by name here. */
  function condStatus(P, r, i, rec) {
    var s = (rec ? P.recStatus : P.reqStatus).get(stKey(r.item));
    if (!s || !s.conditions) return null;
    return s.conditions.filter(function (c) { return c.index === i + 1; })[0] || null;
  }
  /* The proposition of the catalog at position j of condition i (the same order as its statements), if the catalog has it. */
  function propOf(c, j) { return c.propositions && c.propositions.length === c.statements.length ? c.propositions[j] : null; }
  /* The state of one proposition, as Lean computed it for the saved result: by its position in the condition
   * (`position`, from 1); a state whose identifier is not the one of the catalog's proposition there is not shown. */
  function propStatus(P, r, i, j, rec) {
    var c = condStatus(P, r, i, rec), prop = propOf(r.item.parts[i], j);
    if (!c || !c.propositions || !prop) return null;
    var x = c.propositions.filter(function (p) { return p.position === j + 1; })[0];
    return x && x.id === prop.id ? x : null;
  }
  /* What an old saved result recorded about a requirement: never drawn as a present state, folded under what is wrong with it. */
  function pastView(P, r, ts, sr) {
    var it = r.item, rec = P.recStatus.get(stKey(it));
    return h('section', { class: 'past' }, h('p', { class: 'warn' }, ts.headlineJa),
      rec ? fold('過去の検証結果の記録', function () {
        return [h('p', null, '保存した時点の検証対象についての記録です。現在の証明状況ではありません。'),
          h('table', { class: 'st' }, h('tr', null, h('th', null, '条件'), h('th', null, '保存時の記録')), (rec.conditions || []).map(function (c) {
            var ps = c.propositions || [];
            return h('tr', null, h('td', null, c.text || c.condition), h('td', null, stWord(c.status, ofCond(it, c.index - 1), true),
              ps.length > 1 ? h('ul', { class: 'plain' }, ps.map(function (q) { return h('li', null, h('code', null, q.id), ' ', stWord(q.status, ofProp(it, c.index - 1, q.position - 1), true)); })) : null));
          })),
          (resOf(sr).counterexamples || []).filter(function (c) { return c.requirement === it.id; }).map(function (c) { return cxView(P, c, sr); })];
      }, 'sm') : null);
  }
  /* With more conditions than this, a requirement page is first the list of its conditions: each one opens in its place. */
  var MANY = 3;
  function reqPage(P, r, cond, kept) {
    var it = r.item, ready = [], mk = P.mark.get(keyOf(it));
    var tgt = (P.cat.targets || []).filter(function (t) { return t.name === it.target; })[0];
    var sr = it.target ? resultFor(P, it.target) : null, ts = it.target ? P.targetStatus.get(it.target) : null;
    // the assumptions every proposition of the requirement system is stated under (a note of a requirement system)
    var COMMON = 'Flowtract.Spec.System.commonAssumptions', common = ((it.notes || []).filter(function (n) { return n[0] === COMMON; })[0] || [null, []])[1];
    var notes = (it.notes || []).filter(function (n) { return n[0] !== COMMON; });
    var foldOne = it.parts.length > MANY, wasOpen = function (id) { return !!kept && kept.indexOf(id) >= 0; };
    var page = h('article', { class: 'req' },
      h('p', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title || P.id), ' › ', link(route('p', P.id, 'reqs'), null, '要件一覧'), it.target ? [' › ', tgt && tgt.title ? tgt.title + ' ' : null, h('code', null, it.target)] : null, it.category ? ' › ' + it.category : null),
      h('h1', null, isCommon(it) ? null : h('span', { class: 'rid' }, it.id), tx(it.title) || none('題名が書かれていない'), commonMark(it)),
      mk ? h('p', null, markSpan(mk), ' ', link(reqRoute(P, r) + '/diff', null, '比較対象との違いを見る')) : null,
      it.purpose ? h('p', { class: 'purpose' }, it.purpose) : null,
      it.subject ? h('p', { class: 'meta' }, '対象: ', it.subject) : null,
      problemsOf(P, [it.group, it.target, it.id]));
    var gs = goalsOf(P, r);
    if (gs.length) page.appendChild(h('div', { class: 'gpath' }, gs.map(function (g) {
      return h('div', null, goalPath(P, g.id).map(function (x, i) { return [i ? ' › ' : '', h('span', { class: 'gk' }, GKIND[x.kind] || ''), ' ', link(route('p', P.id) + '?g=' + encodeURIComponent(x.id), null, x.title)]; }));
    })));
    var bounds = itemText(P, it); add(page, bounds);
    if (ts && ts.correspondence !== 'corresponds') page.appendChild(pastView(P, r, ts, sr));
    else if (ts && !isPresent(ts)) page.appendChild(h('p', { class: 'warn' }, link(route('p', P.id) + '?t=' + encodeURIComponent(it.target), null, ts.headlineJa)));
    else if (ts && ts.normalExecution !== 'proved' && r !== normalOf(P, it.target) && reqCounts(P, r).proved) page.appendChild(normalNote(P, it.target));
    /* the conditions: a few with an index before them, many as a list whose entries open; what narrows a condition
     * (its own premises, what it leaves out, its limits) stays visible while it is closed */
    if (foldOne) {
      if (common.length) page.appendChild(h('p', { class: 'narrow' }, 'どの条件も、次の前提がすべて成り立つ入力についてだけ述べています: ', common.map(function (n, i) { return [i ? '、' : '', premiseTitle(P, String(n))]; })));
      page.appendChild(h('div', { class: 'clhead' }, h('p', { class: 'meta' }, '条件（' + it.parts.length + ' 件）'),
        h('button', { type: 'button', class: 'pbtn', onclick: function () { Array.prototype.forEach.call(page.querySelectorAll('details.cbody'), function (d) { d.open = true; }); } }, 'すべて開く')));
    } else if (it.parts.length > 1) page.appendChild(h('nav', { class: 'cindex', 'aria-label': '条件の一覧' }, h('p', { class: 'meta' }, '条件（' + it.parts.length + ' 件）'),
      h('ol', null, it.parts.map(function (c, i) {
        var cs = condStatus(P, r, i);
        return h('li', null, h('a', { href: reqRoute(P, r) + '/' + (i + 1) }, tx(c.title)), ' ', c.statements.length ? (cs ? stIcon(cs.status, ofCond(it, i)) : null) : factMark(true));
      }))));
    if (!it.parts.length) page.appendChild(h('p', { class: 'warn' }, '条件は書かれていません。'));
    it.parts.forEach(function (c, i) {
      var desc = c.description || [], sec = h('section', { class: 'cond' + (foldOne ? ' cl' : ''), id: 'c' + (i + 1), tabindex: '-1' }), cs = condStatus(P, r, i), formal = c.statements.length > 0;
      // `body` is what opens: the whole section where there are few conditions
      var body = sec, did = 'c' + (i + 1) + 'd', opened = foldOne && (cond === i + 1 || wasOpen(did));
      function roles(p) { desc.filter(p).forEach(function (s) { body.appendChild(section(P, s)); }); }
      var num = '条件 ' + (i + 1), head = h('h2', null, h('span', { class: 'cn' }, foldOne ? link(reqRoute(P, r) + '/' + (i + 1), null, num) : num, ' ', formal ? (cs ? stWord(cs.status, ofCond(it, i)) : null) : factMark(true)), tx(c.title));
      if (foldOne) { body = h('details', { class: 'cbody', id: did, open: opened }, h('summary', null, head)); sec.appendChild(body); } else sec.appendChild(head);
      add(sec, problemsOf(P, [it.group, it.target, it.id, String(i + 1)]));
      // proved as it was, and perhaps read under other words: a person looks at it again
      var ch = cs && ts ? (ts.changes || []).filter(function (m) { return m.change !== 'position' && (c.propositions || []).some(function (q) { return q.id === m.id; }); })[0] : null;
      if (ch) add(sec, h('p', { class: 'warn' }, ch.change === 'words' ? '検証結果を保存した後に、この条件の文が変わりました。形式命題は同じです。保存時の文: ' : ch.change === 'unread' ? '検証結果を保存した後に、この条件の位置が変わりました。条件の文を読めないので、同じ条件かどうかは分かりません。保存時の文: ' : '検証結果を保存したとき、この形式命題は別の条件に属していました。保存時の条件の文: ', ch.recordedText || none('記録なし')));
      if (desc.length) desc.filter(function (s) { return GIST[s.role]; }).forEach(function (s) { add(body, h('div', { class: 'summary' }, blocks(s.blocks))); });
      else if (c.about) body.appendChild(h('p', { class: 'summary pre' }, c.about));
      roles(function (s) { return s.role === 'scene'; });
      if (c.missing) sec.appendChild(h('p', { class: 'warn' }, '挙げられた形式命題の宣言が見つかりません: ', c.missing.map(function (n, j) { return [j ? '、' : null, h('code', null, n)]; }), '。名前を確かめてください。'));
      if (!formal) {
        if (it.target) body.appendChild(h('p', null, '形式命題がないため、この条件は検証では保証されません。'));
        roles(function (s) { return s.role === 'notFormal'; });
        roles(function (s) { return s.role === 'confirm'; });
      }
      var items = condStatements(r, c), many = items.length > 2, list = many ? h('ol', { class: 'plist' }) : null, blocksOf = [];
      if (many) body.appendChild(h('div', { class: 'pindex' }, h('p', { class: 'meta' }, '形式命題（' + items.length + ' 件）'), list,
        h('button', { type: 'button', class: 'pbtn', onclick: function () { blocksOf.forEach(function (d) { d.open = true; }); } }, 'すべて開く')));
      items.forEach(function (x, j) {
        var s = x.s, prop = propOf(c, j);
        if (!s || !s.available) { body.appendChild(h('p', { class: 'warn' }, '命題 ', h('code', null, s ? s.name : x.dg), ' の宣言がカタログにありません。')); return; }
        var ps0 = propStatus(P, r, i, j);
        // the state of the only proposition of a condition is the state beside the condition
        var pctx = { only: items.length === 1, result: sr, state: ps0 ? { status: ps0.status, of: ofProp(it, i, j), uses: ps0.assumptions || [] } : null, common: common, run: isCommon(it) ? it.target : null };
        if (!many && !foldOne) { var pb = propBlock(P, s.name, prop, pctx); ready.push(pb.ready); body.appendChild(pb); return; }
        // many propositions: each is a block that opens and closes, its title in the summary and in the list
        var ttl = h('span', { class: 'pt' }, '…'), lt = h('span', null, '…'), li = h('li', null, h('a', { href: '#' }, lt));
        var made = null, id = 'c' + (i + 1) + 'p' + (j + 1);
        var w = h('details', { class: 'pw', id: id }, h('summary', null, ttl, ' ', ps0 ? stWord(ps0.status, ofProp(it, i, j)) : null));
        function make() { if (made) return made; pctx.titled = true; made = propBlock(P, s.name, prop, pctx); w.appendChild(made); return made; }
        w.addEventListener('toggle', function () { if (w.open) make(); });
        declOf(P, s.name).then(function (d) { ttl.textContent = ''; add(ttl, propTitle(P, s.name, d)); lt.textContent = ''; add(lt, propTitle(P, s.name, d)); });
        li.firstChild.addEventListener('click', function (ev) { ev.preventDefault(); w.open = true; w.scrollIntoView(); });
        if (list) list.appendChild(li);
        blocksOf.push(w); body.appendChild(w);
        // the first proposition of an open condition is open; a page come back to has open what was open
        if (kept ? wasOpen(id) && (!foldOne || opened) : j === 0 && (!foldOne || opened)) { w.open = true; ready.push(make().ready); }
      });
      if (foldOne) {
        body.addEventListener('toggle', function () { if (body.open && !opened) { opened = true; if (blocksOf[0]) blocksOf[0].open = true; } });
        var own = []; (c.propositions || []).forEach(function (q) { (q.assumptions || []).forEach(function (a) { if (own.indexOf(String(a)) < 0) own.push(String(a)); }); });
        if (own.length) sec.appendChild(h('p', { class: 'narrow own' }, '前提: ', own.map(function (n, k) { return [k ? '、' : '', premiseTitle(P, n)]; })));
      }
      desc.filter(function (s) { return INPLACE[s.role] && s.role !== 'notFormal' && (formal || s.role !== 'confirm'); }).forEach(function (s) { sec.appendChild(foldOne ? boundPart(P, s) : section(P, s)); });
      var rest = desc.filter(function (s) { return !INPLACE[s.role] && s.role !== 'scene' && !GIST[s.role]; });
      if (rest.length) body.appendChild(fold('技術的な説明', function () { return rest.map(function (s) { return section(P, s); }); }));
      page.appendChild(sec);
    });
    var direct = {};
    it.parts.forEach(function (c) { c.statements.forEach(function (dg) { direct[dg] = 1; }); });
    var sup = r.statements.filter(function (x) { return !direct[x.digest]; });
    if (sup.length) {
      var sb = h('details', { class: 'fold sup' }, h('summary', null, (it.parts.length ? '補助的な定理（' : '要件が挙げる命題（') + sup.length + ' 件）'));
      var inner = h('div'); sb.appendChild(inner);
      sup.forEach(function (x, j) {
        if (!x.available || !x.name) { inner.appendChild(h('p', { class: 'warn' }, '表示できません: ', h('code', null, x.name || x.digest))); return; }
        var ttl = h('span', { class: 'pt' }, '…'), made = false, d = h('details', { class: 'pw', id: 's' + (j + 1) }, h('summary', null, ttl));
        declOf(P, x.name).then(function (dd) { ttl.textContent = ''; add(ttl, propTitle(P, x.name, dd)); });
        d.addEventListener('toggle', function () { if (d.open && !made) { made = true; d.appendChild(propBlock(P, x.name, null, { titled: true })); } });
        inner.appendChild(d);
      });
      page.appendChild(sb);
    }
    function note(n) { return h('section', { class: 'ds' }, h('h4', null, noteName(n)), h('ul', null, n[1].map(function (x) { return h('li', null, tx(x)); }))); }
    function noteName(n) { return P.words.get(n[0]) || P.words.get(short(n[0])) || short(n[0]); }
    var far = notes.filter(function (n) { return BOUNDS.indexOf(short(n[0])) < 0; });
    if (far.length) page.appendChild(fold('要件全体の補足', function () { return far.map(note); }));
    var near = notes.filter(function (n) { return BOUNDS.indexOf(short(n[0])) >= 0; });
    if (near.length) page.insertBefore(h('div', { class: 'bounds' }, near.map(note)), bounds || page.querySelector('.clhead, .cindex, .cond, .narrow'));
    if (it.attributes && it.attributes.length && !isCommon(it)) page.appendChild(fold('作成者が付けた属性', function () {
      return h('ul', null, it.attributes.map(function (a) { return h('li', null, h('code', null, short(a[0])), '：', h('code', null, short(a[1]))); }));
    }));
    page.ready = Promise.all(ready);
    if (cond) page.ready.then(function () { var e = document.getElementById('c' + cond); if (e && document.contains(e)) { e.scrollIntoView(); e.focus({ preventScroll: true }); } });
    return page;
  }
  /* A proof about the output speaks of runs that succeed: said wherever such proofs are shown and normal execution is not proved. */
  function normalOf(P, target) { var ts = P.targetStatus.get(target); return P.cat.requirements.filter(function (q) { return !!ts && q.item.target === target && q.item.id === ts.normalExecutionOf; })[0]; }
  function normalNote(P, target) {
    var ts = P.targetStatus.get(target), q = normalOf(P, target); if (!ts || !ts.normalExecution || !q) return null;
    return h('p', { class: 'warn' }, link(reqRoute(P, q), null, '正常実行'), ' は ', stWord(ts.normalExecution, ofReq(q.item)), ' です。「証明済み」の条件は、形式モデルで成功する実行の出力についての保証です。');
  }
  /* The propositions a saved report gives the reason of conflicting evidence, with the evidence it lists for them. */
  var ROLE = { proof: '証明', counterexampleCandidate: '反例の候補' };
  function conflictsView(P, sr, w) {
    var x = resOf(sr), rows = (x.propositions || []).concat(x.normalExecution ? [x.normalExecution] : []).filter(function (q) {
      return (q.reasons || []).some(function (r) { return r && r.code === 'conflictingEvidence'; });
    });
    if (!rows.length) return;
    w.appendChild(h('div', { class: 'conf' }, h('h3', null, '食い違った証拠（検証の仕組みの異常。要件についての結果ではない）'),
      h('ul', null, rows.map(function (q) {
        return h('li', null, h('code', null, q.id || ''), ' ', (q.reasons || []).filter(function (r) { return r && r.code === 'conflictingEvidence'; }).map(function (r) { return h('span', { class: 'meta' }, jaInline(sr, r.text || r.code)); }),
          h('ul', null, (q.evidence || []).map(function (e) {
            var cx = e.counterexample;
            return h('li', null, (ROLE[e.role] || e.role || '証拠') + ': ', h('code', null, e.proof || ''),
              e.accepted === true ? '（受理された）' : e.accepted === false ? '（受理されなかった）' : '',
              cx ? (cx.confirmed ? '（反例として確認された）' : '（反例として確認されなかった）') : '');
          })));
      }))));
  }
  /* The places a premise is about, from the formal model (catalog `premises`): table and columns, as far as they could be
   * determined; otherwise the tables the author declared for it. */
  function placesOf(P, p) {
    var e = P.premises.get(textOf(p)), whole = 'テーブル全体', why = P.premiseWhy.get(textOf(p));
    if (why) whole = [whole, h('div', { class: 'meta' }, why + '。')];
    if (!e) return (p.tables && p.tables.length ? p.tables : ['特定できない']).map(function (t) { return [t, whole]; });
    return e.map(function (x) { return [x[0], !x[1] || !x[1].length ? whole : x[1].map(function (c, i) { return [i ? '、' : '', c[0] != null ? h('code', null, c[0]) : '位置 ' + c[1] + '（先頭が 0）']; })]; });
  }
  function premiseTable(P, rows) {
    return h('div', { class: 'scroll' }, h('table', { class: 'st prem' }, h('tr', null, h('th', null, '対象テーブル'), h('th', null, '対象カラム'), h('th', null, '確認内容')), rows.map(function (r) {
      return r[0].map(function (x, i) { return h('tr', null, h('td', null, x[0] === '特定できない' ? x[0] : h('code', null, x[0])), h('td', null, x[1]), i === 0 ? h('td', { rowspan: String(r[0].length) }, r[1]) : null); });
    })));
  }
  /* The premises of the present results, by what is to be done with them: confirm outside, or look at again. */
  function premiseRows(P) {
    var out = { confirm: [], unused: [] };
    P.results.forEach(function (sr) {
      if (!isPresent(P.targetStatus.get(sr.target))) return;
      var x = resOf(sr), a = x.assumptions || {};
      (x.outsidePremises || []).forEach(function (p) {
        if (p.kind === 'inputSchema') out.confirm.push([[[p.table, 'テーブル全体']], ['宣言したスキーマと一致する', fold('期待するカラム（' + (p.columns || []).length + '）', function () { return columnsTable((p.columns || []).map(function (c) { return [c.name, c.type && c.type.kind || textOf(c.type), c.mode]; })); }, 'sm')], sr.target]);
      });
      function row(p, note) { return [placesOf(P, p), [premiseTitle(P, textOf(p)), note ? h('span', { class: 'meta' }, '　' + note) : null], sr.target]; }
      // the declared schemas are the rows above
      function stated(xs) { return (xs || []).filter(function (p) { return p.scope !== 'declaredSchema'; }); }
      stated(a.needingOutsideConfirmation).forEach(function (p) { out.confirm.push(row(p)); });
      stated(a.undetermined).forEach(function (p) { out.confirm.push(row(p, '証明に使われたかどうかを確定できない')); });
      stated(a.unusedInThisRun).forEach(function (p) { out.unused.push(row(p)); });
    });
    return out;
  }
  /* What has to be confirmed of the real environment, each fact once (Lean put the entries of the report together,
   * Flowtract.Verify.ModelConditions); the entries themselves on demand. */
  function modelView(P, ts, sr) {
    var ms = ts.modelConditions || [];
    return [h('ul', { class: 'mc' }, ms.map(function (m) {
      return h('li', { 'data-mc': m.name }, h('b', null, m.name), '　', m.known ? m.textJa : jaInline(sr, m.textJa),
        m.tables.length ? h('div', { class: 'meta' }, '対象: ', m.tables.map(function (t, i) { return [i ? '、' : '', h('code', null, t)]; })) : null,
        m.candidates.length ? fold('検証対象に含まれない処理 ' + m.candidates.length + ' 件（SQL は解析していない）', function () { return h('ul', null, m.candidates.map(function (c) { return h('li', null, h('code', null, c)); })); }, 'sm') : null);
    })), fold('検証の報告の文', function () { return textList(sr, ms.reduce(function (a, m) { return a.concat(m.sources); }, [])); }, 'sm')];
  }
  /* long entries by their first sentence; the rest on demand */
  function headList(sr, xs) {
    var ts = xs.map(textOf);
    return [h('ul', { class: 'tb' }, ts.map(function (t) {
      var j = jaMap(sr).get(t), cut = j && j.length > SHORT ? j.indexOf('。') : -1;
      return h('li', null, cut > 0 && cut < j.length - 1 ? fold(j.slice(0, cut + 1), function () { return h('p', null, j.slice(cut + 1)); }, 'sm') : jaInline(sr, t));
    })), originals(sr, ts)];
  }
  function textList(sr, xs) { var ts = xs.map(textOf); return [h('ul', { class: 'tb' }, ts.map(function (t) { return h('li', null, jaInline(sr, t)); })), originals(sr, ts)]; }

  /* ---------- difference marks ---------- */
  var MARK = { added: '追加', removed: '削除', changed: '変更', affected: '影響の可能性', unconfirmed: '影響未確認', text: '表示の文だけ' };
  var MARKCLS = { added: 'ad', removed: 'rm', changed: 'ch', affected: 'af', unconfirmed: 'af', text: 'af' };
  var GROUPMARK = { guarantee: 'changed', target: 'changed', unconfirmed: 'unconfirmed', affected: 'affected', text: 'text' };
  /* the compact marks of the side bar, one glyph per kind (the word is in the title) */
  var DMARK = { added: '＋', removed: '－', changed: '△', affected: '◇', unconfirmed: '？' };
  function markSpan(m) { return m ? h('span', { class: 'kind ' + MARKCLS[m] }, MARK[m]) : null; }
  var ITEMKIND = { title: '題名', category: '区分', purpose: '目的の文', subject: '対象の文', attributes: '属性', notes: '適用範囲・制約などの文', guarantees: '満たすべき条件の構成', statements: '挙げている命題', premises: '前提', premisePlacement: '前提の書き方（並び順や置き場所。どの命題の前提も同じ）', unread: '読み取れなかった宣言', description: '役割ごとに分けた説明' };
  var DECLKIND = { kind: '宣言の種類', body: '本体の有無', signature: '型', variables: '変数', premises: '前提', conclusion: '結論',
    'conclusion-unconfirmed': '結論（比較未確認: 変数の対応を確定できない）', arrangement: '変数と前提の並び', members: '構成子', title: '題名（著者）' };
  var CONDKIND = { about: '説明文', statements: '挙げている形式命題', formalized: '形式命題が付いた', unformalized: '形式命題が無くなった' };
  var CONDRULE = '条件は題名だけで対応づけている。題名が書き換えられた条件は、削除と追加として示す（どれがどれを引き継いだかは推測しない）。両方に同じ内容である条件は示さない。';
  /* Whether a change is of what is proved or of display data only is decided by Lean: a declaration whose
   * content differs is in declChanges; one whose content is the same and whose source, comment or title
   * differs is only in textChanges. */
  function changeScope(P, name) {
    if (P.declMark && P.declMark.get(name)) return '形式仕様（証明の対象）の変更';
    var t = P.textChange && P.textChange.get(name);
    if (t) return '表示だけの変更（内容は同じ。' + [t.title ? '題名' : '', t.doc ? '説明文' : '', t.source ? '原文' : ''].filter(Boolean).join('・') + (t.spaceOnly ? '、空白のみ' : '') + '）';
    return null;
  }

  /* ---------- text difference ---------- */
  var diffMode = 'split';
  function diffTable(rows, oldText, newText) {
    var a = String(oldText).split('\n'), b = String(newText).split('\n'), w = h('div');
    var bar = h('div', { class: 'dbar' }), holder = h('div', { class: 'dfile' });
    function pieces(td, xs, tag) { xs.forEach(function (p) { add(td, p[0] ? h(tag, null, p[1]) : p[1]); }); }
    function draw() {
      bar.textContent = ''; holder.textContent = '';
      ['split', 'unified'].forEach(function (m) {
        var bt = h('button', { type: 'button', class: diffMode === m ? 'on' : null }, m === 'split' ? '左右に並べる' : '1 列にまとめる');
        bt.addEventListener('click', function () { diffMode = m; draw(); });
        bar.appendChild(bt);
      });
      var tb = h('table', { class: 'd' });
      function tr(cls) { var r = h('tr', { class: cls || null }); tb.appendChild(r); return r; }
      rows.forEach(function (r0) {
        var r;
        if (r0[0] === '=') {
          r = tr();
          if (diffMode === 'split') add(r, [h('td', { class: 'ln' }, r0[1]), h('td', null, a[r0[1] - 1]), h('td', { class: 'ln' }, r0[2]), h('td', null, b[r0[2] - 1])]);
          else add(r, [h('td', { class: 'ln' }, r0[1]), h('td', { class: 'ln' }, r0[2]), h('td', { class: 'sg' }, ''), h('td', null, b[r0[2] - 1])]);
          return;
        }
        if (diffMode === 'split') {
          r = tr();
          if (r0[0] === '-') add(r, [h('td', { class: 'ln' }, r0[1]), h('td', { class: 'r' }, a[r0[1] - 1]), h('td', { class: 'ln' }, ''), h('td', { class: 'e' }, '')]);
          else if (r0[0] === '+') add(r, [h('td', { class: 'ln' }, ''), h('td', { class: 'e' }, ''), h('td', { class: 'ln' }, r0[2]), h('td', { class: 'a' }, b[r0[2] - 1])]);
          else { var o = h('td', { class: 'r' }), n = h('td', { class: 'a' }); pieces(o, r0[3], 'del'); pieces(n, r0[4], 'ins'); add(r, [h('td', { class: 'ln' }, r0[1]), o, h('td', { class: 'ln' }, r0[2]), n]); }
        } else {
          if (r0[0] !== '+') { r = tr('r'); var o2 = h('td'); if (r0[0] === '~') pieces(o2, r0[3], 'del'); else add(o2, a[r0[1] - 1]); add(r, [h('td', { class: 'ln' }, r0[1]), h('td', { class: 'ln' }, ''), h('td', { class: 'sg' }, '−'), o2]); }
          if (r0[0] !== '-') { r = tr('a'); var n2 = h('td'); if (r0[0] === '~') pieces(n2, r0[4], 'ins'); else add(n2, b[r0[2] - 1]); add(r, [h('td', { class: 'ln' }, ''), h('td', { class: 'ln' }, r0[2]), h('td', { class: 'sg' }, '＋'), n2]); }
        }
      });
      holder.appendChild(h('div', { class: 'fh' }, diffMode === 'split' ? '左: 比較対象（旧）　右: 現在（新）' : '− 比較対象（旧）　＋ 現在（新）'));
      holder.appendChild(h('div', { class: 'scroll' }, tb));
    }
    draw();
    w.appendChild(bar); w.appendChild(holder);
    return w;
  }
  function twoside(title, a, b) {
    if (!a !== !b) return [h('h4', null, title), h('div', { class: 'oneside' }, h('b', null, a ? '削除された文' : '追加された文'), a || b)];
    return [h('h4', null, title), h('div', { class: 'twoside' }, h('div', { class: 'o' }, h('b', null, '比較対象（旧）'), a || none('なし')), h('div', { class: 'nw' }, h('b', null, '現在（新）'), b || none('なし')))];
  }
  function formalSpan(c) { return c.statements.length ? h('span', { class: 'stv fo', 'data-fact': 'formalization' }, icon('formalized'), ' 形式化済み') : factMark(true); }
  /* The parts of a description that differ, each by its name (Lean: Describe.roleChanges). */
  var ROLECH = { added: 'の追加', removed: 'の削除', changed: 'の変更' };
  function roleWords(rs) { return (rs || []).map(function (x) { return x[0] + (ROLECH[x[1]] || ''); }); }
  function uniq(xs) { return xs.filter(function (x, i) { return xs.indexOf(x) === i; }); }
  /* Statements no longer named and newly named; one named on both sides is the same name with another content. */
  function stmtMarks(P, rm, ad) {
    var both = rm.filter(function (n) { return ad.indexOf(n) >= 0; });
    function li(m, n) {
      var o = P.oldDecl.get(n);
      return h('li', null, markSpan(m), ' ', m === 'removed' && o && o.title ? tx(o.title) : P.index.has(n) ? [premiseTitle(P, n), P.declMark.get(n) === 'changed' ? ['　', link(declRoute(P, n), null, '違いを見る')] : null] : h('code', null, n));
    }
    return h('ul', { class: 'plain' }, both.map(function (n) { return li('changed', n); }), rm.filter(function (n) { return both.indexOf(n) < 0; }).map(function (n) { return li('removed', n); }), ad.filter(function (n) { return both.indexOf(n) < 0; }).map(function (n) { return li('added', n); }));
  }
  function condKinds(x) { return [].concat.apply([], x.kinds.map(function (k) { return k === 'about' && (x.roles || []).length ? roleWords(x.roles) : [CONDKIND[k] || k]; })); }
  /* The kinds of the change of a requirement that concern only what is written for people (Lean: ItemChange.ofText). A
   * difference of the conditions is told with them; where nothing matters for the guarantee, the statements differ in order only. */
  function textKinds(P, ch) {
    return [].concat.apply([], ch.textKinds.map(function (k) { return k === 'description' && (ch.roles || []).length ? roleWords(ch.roles).map(function (t) { return '要件の' + t; }) : k === 'guarantees' ? [] : [ITEMKIND[k] || k]; }))
      .concat(uniq([].concat.apply([], textConds(ch).map(function (x) { return x.roles.length ? roleWords(x.roles) : ['説明文の変更']; }))).map(function (t) { return '条件の' + t; }))
      .concat(ch.conditionsRearranged || (!ownSubstance(P, ch).length && ch.kinds.indexOf('statements') >= 0) ? ['条件や定理の並び順'] : []);
  }
  function textConds(ch) { return ch.conditions.changed.filter(function (x) { return x.kinds.indexOf('about') >= 0; }); }
  function condOf(ch, k) { return ch.conditions.changed.filter(function (x) { return x.kinds.indexOf(k) >= 0; }); }
  /* What matters for the guarantee in a changed requirement (Lean: Catalog.substance, losses first), each kind with a mark
   * and the conditions or premises it is about. */
  var SUBSTANCE = {
    conditionRemoved: ['rm', '削除された条件', function (P, ch) { return ch.conditions.removed.map(condName); }],
    unformalized: ['rm', '形式命題が無くなった条件', function (P, ch) { return condOf(ch, 'unformalized').map(function (x) { return tx(x.new.title); }); }],
    propositions: ['ch', '形式命題が変わった条件', function (P, ch) { return condOf(ch, 'statements').map(function (x) { return tx(x.new.title); }); }],
    premises: ['ch', '前提の変更', function (P, ch) { return premisesOfChange(ch).map(function (x) { return P.index.has(x) ? premiseTitle(P, x) : h('code', null, x); }); }],
    unread: ['rm', '読み取れない宣言の違い', function (P, ch) { return ch.new.item.missing ? ch.new.item.missing.map(function (x) { return h('code', null, x); }) : []; }],
    conditionAdded: ['ad', '追加された条件', function (P, ch) { return ch.conditions.added.map(condName); }],
    formalized: ['ad', '形式命題が付いた条件', function (P, ch) { return condOf(ch, 'formalized').map(function (x) { return tx(x.new.title); }); }],
    supporting: ['ch', '補助的な定理の違い', function () { return []; }],
    // what changed of its target, not of its text (Lean: Catalog.targetChanges)
    outputColumns: ['ch', '出力の列の変更', function () { return []; }, true],
    outputColumnsUnread: ['rm', '出力の列を比べられない', function () { return []; }, true],
    inputSchemas: ['ch', '前提にしている入力テーブルの宣言の変更', function (P) { return P.diff.diff.premiseTables.map(function (t) { return h('code', null, t); }); }, true],
    inputSchemasUnread: ['rm', '入力テーブルの宣言を読み取れず、比べられない', function () { return []; }, true] };
  // what the comparison of two specifications cannot know of a verification target
  function diffLimit() { return h('p', { class: 'meta' }, 'SQL と、検証対象がテーブルかビューかは、ここでは比べていません。新しく宣言された入力テーブルを検証対象が読むかどうかは、SQL で決まります。'); }
  function columnsUnread(t) { return h('div', { class: 'warn' }, h('p', null, '出力の列の一覧に問題があり、比べられません。'), h('ul', { class: 'plain' }, t.old.map(function (x) { return h('li', null, '比較対象: ' + x); }), t.new.map(function (x) { return h('li', null, '現在: ' + x); }))); }
  function substanceOf(P, k) { var e = P.review.get(k); return e ? e.substance : []; }
  function ownSubstance(P, ch) { return substanceOf(P, keyOf(ch.new.item)).filter(function (s) { return !(SUBSTANCE[s] || [])[3]; }); }
  function condName(c) { return [tx(c.title), c.statements.length ? null : h('span', { class: 'meta' }, '（形式命題なし）')]; }
  function premisesOfChange(ch) {
    var xs = ch.premisesRemoved.concat(ch.premisesAdded); ch.premiseMoves.forEach(function (m) { xs = xs.concat(m.removed, m.added); });
    return uniq(xs);
  }
  var MANYNAMES = 5;
  function substanceView(P, ch, kinds) {
    return h('ul', { class: 'subst' }, kinds.map(function (k) {
      var d = SUBSTANCE[k] || ['ch', k, function () { return []; }], xs = d[2](P, ch), most = d[0] === 'rm' ? xs.length : MANYNAMES;
      return h('li', { 'data-sub': k }, h('span', { class: 'kind ' + d[0] }, d[1] + (xs.length > 1 ? ' ' + xs.length + ' 件' : '')), xs.length === 1 ? [': ', xs[0]] : xs.length ? h('ul', null, xs.slice(0, most).map(function (x) { return h('li', null, x); }), xs.length > most ? h('li', { class: 'meta' }, 'ほか ' + (xs.length - most) + ' 件') : null) : null);
    }));
  }
  function condDiff(P, cd) {
    var w = h('div', { class: 'cds' });
    function one(m, c) { w.appendChild(h('div', { class: 'cd' }, h('div', null, markSpan(m), ' ', h('b', null, tx(c.title)), '　', formalSpan(c)), c.about ? (c.about.length > SHORT ? fold('説明', function () { return h('p', { class: 'say' }, c.about); }, 'sm') : h('p', { class: 'say' }, c.about)) : null)); }
    cd.removed.forEach(function (c) { one('removed', c); });
    cd.changed.filter(function (x) { return !x.text; }).sort(function (a, b) { return (b.kinds.indexOf('unformalized') >= 0) - (a.kinds.indexOf('unformalized') >= 0); }).forEach(function (x) {
      var d = h('div', { class: 'cd' }, h('div', null, markSpan('changed'), ' ', h('b', null, tx(x.new.title)), '　', formalSpan(x.new)));
      if (x.kinds.indexOf('unformalized') >= 0) d.appendChild(h('p', { class: 'warn' }, 'この条件は形式命題を持たなくなった。この条件について、形式的には何も述べられなくなった。'));
      if (x.kinds.indexOf('formalized') >= 0) d.appendChild(h('p', { class: 'meta' }, '形式命題が付いた。'));
      if (x.statementsRemoved.length || x.statementsAdded.length) d.appendChild(stmtMarks(P, x.statementsRemoved, x.statementsAdded));
      w.appendChild(d);
    });
    cd.added.forEach(function (c) { one('added', c); });
    return w;
  }
  /* Said once per page, at its head: that premises changed and what that may mean. Which did is Lean's. */
  function premiseWarning(names) {
    return h('div', { class: 'warn pwarn' }, h('p', null, h('b', null, '前提が変わっています。'), '前提が増えたり強くなったりした場合、保証される入力の範囲が狭くなっている可能性があります。狭くなったかどうかは証明されていないため、内容を確認してください。'),
      names && names.length ? h('ul', { class: 'plain' }, names) : null);
  }
  /* Whether the difference tells a changed premise of a requirement: its own, or one something below it makes. */
  function premiseOf(P, k, ch) {
    var im = P.impact.get(k);
    return substanceOf(P, k).indexOf('inputSchemas') >= 0 || !!(ch && ch.kinds.indexOf('premises') >= 0) || !!(im && im.causes.some(function (c) { return c.premise; }));
  }
  /* One premise that differs: its title, with the way to its difference. */
  function premiseLine(P, name, mark) {
    var known = P.index.has(name);
    return h('li', null, markSpan(mark), ' ', known ? premiseTitle(P, name) : h('code', null, name), known && P.declMark.get(name) ? ['　', link(declRoute(P, name), null, '違いを見る')] : null);
  }
  function declDiff(P, name) {
    var w = h('div'), o = P.oldDecl.get(name), kinds = P.declKinds.get(name), tc = P.textChange.get(name);
    var scope = changeScope(P, name);
    if (scope) w.appendChild(h('p', { class: 'meta' }, scope));
    var out = P.index.get(name) && P.index.get(name)[2] === 2;
    if (out) w.appendChild(h('p', null, 'この宣言は、カタログに載せるモジュールの外にあるため、違いの内容は表示できません。原文で確認してください。'));
    else if (kinds) w.appendChild(h('p', null, '構造の違い: ' + (kinds.length ? kinds.map(function (k) { return DECLKIND[k] || k; }).join('、') : '挙げられる違いは無い（内容の識別子は異なる）')));
    if ((kinds && kinds.indexOf('premises') >= 0) || (P.diff.diff.premiseDeclarations || []).indexOf(name) >= 0) w.appendChild(premiseWarning());
    return declOf(P, name).then(function (n) {
      if ((tc && tc.title) || (kinds && kinds.indexOf('title') >= 0)) add(w, twoside('題名（著者）', o && o.title, titleOf(n)));
      var rows = P.diff.text[name];
      if (n && !n.isMissing) add(w, sourceNote(P, name));
      if (rows && o && n && o.source != null && n.source != null) w.appendChild(diffTable(rows, o.source, n.source));
      else if (P.sameSource.has(name)) w.appendChild(h('p', { class: 'meta' }, '原文（書かれた文字列）は、比較対象と現在とで同じである。違うのは、その原文から Lean が組み立てた内容（型や本体）である。'));
      else if (o && o.source != null && n.isMissing) w.appendChild(h('pre', { class: 'lean src' }, o.source));
      return Promise.resolve(n && !n.isMissing ? readingOf(P, name) : null).then(function (R) {
        if (R && R.lines) {
          var box = h('div', { class: 'prop' }, h('h4', null, '現在（新）の読み下し'), readingView(P, R, n, null));
          w.appendChild(box);
          w.appendChild(h('p', { class: 'meta' }, '比較対象（旧）の読み下しは、このデータに含まれていない（旧の原文は上の差分にある）。'));
        }
        return w;
      });
    });
  }
  /* The difference of one requirement: first what matters for the guarantee, then what differs below it, last, in one
   * fold, what is written for people. */
  function reqDiff(P, r) {
    var it = r.item, k = keyOf(it), df = P.diff.diff, w = h('div'), ch = P.change.get(k);
    if (it.target) w.appendChild(diffLimit());
    if (premiseOf(P, k, ch)) w.appendChild(premiseWarning());
    if (df.added.some(function (x) { return keyOf(x.item) === k; })) { w.appendChild(h('p', null, markSpan('added'), ' この要件は比較対象には無い。')); return w; }
    function dname(n) { var t = h('span'); declOf(P, n).then(function (d) { add(t, propTitle(P, n, d)); }); return t; }
    var own0 = ch ? ownSubstance(P, ch) : [], tgt = substanceOf(P, k).filter(function (s) { return (SUBSTANCE[s] || [])[3]; });
    if (own0.length || tgt.length) w.appendChild(h('h2', null, '保証に関わる変更'));
    if (tgt.length) {
      add(w, [substanceView(P, ch, tgt), df.outputColumnsUnread.filter(function (t) { return t.target === it.target; }).map(columnsUnread), df.outputColumns.filter(function (t) { return t.target === it.target; }).map(function (t) { return columnDifferenceTable(t.differences.map(function (d) { return [d.position, d.old, d.new]; }), ['比較対象', '現在']); }),
        tgt.some(function (s) { return s.indexOf('inputSchemas') === 0; }) ? h('p', { class: 'meta' }, '入力テーブルの宣言は、検証対象を持つすべての要件の前提です。', link(route('p', P.id, 'diff'), null, '違いを見る')) : null]);
    }
    if (own0.length) {
      if (own0.indexOf('unread') >= 0) w.appendChild(substanceView(P, ch, ['unread']));
      var cc = ch.conditions, told = new Set(), o = ch.old.item, n = ch.new.item;
      if (cc.added.length + cc.removed.length + cc.changed.filter(function (x) { return !x.text; }).length) {
        w.appendChild(h('h3', null, '満たすべき条件'));
        if (cc.added.length && cc.removed.length) w.appendChild(h('p', { class: 'meta' }, CONDRULE));
        w.appendChild(condDiff(P, cc));
      }
      cc.added.concat(cc.removed).forEach(function (c) { c.statements.forEach(function (x) { told.add(x); }); });
      cc.changed.forEach(function (x) { x.statementsRemoved.concat(x.statementsAdded).forEach(function (y) { told.add(y); }); });
      if (own0.indexOf('premises') >= 0) {
        // each premise once: under the propositions whose premises changed; here those whose content changed, and any told nowhere else
        var both = ch.premisesAdded.filter(function (x) { return ch.premisesRemoved.indexOf(x) >= 0; }), ptold = new Set(both), by = new Map();
        ch.premiseMoves.forEach(function (m) {
          m.removed.concat(m.added).forEach(function (x) { ptold.add(x); });
          var g = JSON.stringify([m.removed, m.added]); if (!by.has(g)) by.set(g, []); by.get(g).push(m);
        });
        ch.propositionsRemoved.concat(ch.propositionsAdded).forEach(function (p) { p.premises.forEach(function (x) { ptold.add(x); }); });
        var rest = function (x) { return !ptold.has(x); };
        var lines = both.map(function (x) { return premiseLine(P, x, 'changed'); }).concat(ch.premisesRemoved.filter(rest).map(function (x) { return premiseLine(P, x, 'removed'); }), ch.premisesAdded.filter(rest).map(function (x) { return premiseLine(P, x, 'added'); }));
        // a premise that came with a proposition of another identifier is told with the propositions below
        if (lines.length || by.size) w.appendChild(h('h3', null, '前提'));
        if (lines.length) w.appendChild(h('ul', { class: 'plain' }, lines));
        by.forEach(function (ms) {
          add(w, [h('p', null, '命題 ', ms.map(function (m, i) { return [i ? '、' : '', propName(P, m.statement, m.proposition)]; }), 'の前提'), h('ul', { class: 'plain' }, ms[0].removed.map(function (x) { return premiseLine(P, x, 'removed'); }), ms[0].added.map(function (x) { return premiseLine(P, x, 'added'); }))]);
        });
      }
      if (ch.propositionsRemoved.length || ch.propositionsAdded.length) {
        var plist = function (m, ps) { return ps.map(function (p) { return h('li', null, markSpan(m), ' ', propName(P, p.statement, p.id), h('div', { class: 'meta' }, '前提: ', p.premises.length ? p.premises.map(function (x, i) { return [i ? '、' : '', P.index.has(x) ? premiseTitle(P, x) : h('code', null, x)]; }) : 'なし')); }); };
        add(w, [h('h3', null, '命題の追加と削除'), ch.propositionsRemoved.length && ch.propositionsAdded.length ? h('p', { class: 'meta' }, '命題は識別子で対応づけています。識別子が変わった命題は、削除と追加として示します。') : null,
          h('ul', { class: 'plain' }, plist('removed', ch.propositionsRemoved), plist('added', ch.propositionsAdded))]);
      }
      var supR = ch.statementsRemoved.filter(function (x) { return !told.has(x); }), supA = ch.statementsAdded.filter(function (x) { return !told.has(x); });
      if (supR.length || supA.length) add(w, fold('補助的な定理の違い（' + uniq(supR.concat(supA)).length + ' 件）', function () { return stmtMarks(P, supR, supA); }, 'sm'));
    } else if (P.review.has(k) && P.review.get(k).group === 'text') w.appendChild(h('p', null, it.target ? '条件、形式命題、明示された前提、出力の列、以前から宣言されている入力テーブルは、比較対象と同じです。' : '条件、形式命題、前提は、比較対象と同じです。'));
    var own = r.statements.filter(function (s) { return s.name && P.declMark.get(s.name) === 'changed'; });
    if (own.length) add(w, [h('h2', null, '形式命題そのものの違い'), own.map(function (s) {
      return fold(dname(s.name), function () { var b = h('div'); declDiff(P, s.name).then(function (x) { b.appendChild(x); }); return b; }, 'sm', own.length === 1);
    })]);
    var af = P.impact.get(k);
    if (af && af.causes.length) {
      w.appendChild(h('h2', null, '参照している宣言の違い（' + af.causes.length + ' 件）'));
      w.appendChild(h('p', { class: 'meta' }, 'この要件の命題と前提がたどって参照する宣言のうち、違いのあるもの。この要件の意味が変わったことを示すものではない。'));
      var causes = function () { return h('ul', { class: 'plain' }, af.causes.map(function (c) {
        return h('li', null, markSpan(c.change), ' ', P.index.has(c.name) ? termBtn(P, { k: 'decl', name: c.name }, c.name, 'code') : h('code', null, c.name),
          c.path.length > 1 ? h('div', { class: 'meta' }, '参照の経路: ' + c.path.join(' → ')) : !c.path.length ? h('div', { class: 'meta' }, '参照の経路は確認できなかった。') : null);
      })); };
      w.appendChild(af.causes.length > LONG ? fold('一覧を開く', causes, 'sm') : causes());
    }
    if (af && af.impact === 'unconfirmed') w.appendChild(h('p', { class: 'warn' }, unconfirmedWhy(af) + ' 変わっていないとは言えません。'));
    // the texts for people: one fold
    var titles = r.statements.filter(function (s) { return s.name && P.declMark.get(s.name) !== 'changed' && P.textChange.get(s.name); }), tk = ch ? textKinds(P, ch) : [];
    if (titles.length) tk = tk.concat(['命題の題名や説明文']);
    if (tk.length) w.appendChild(fold('表示の文の変更: ' + tk.join('、'), function () {
      var out = [], o = ch && ch.old.item, n = ch && ch.new.item;
      function hasK(kind) { return ch && ch.textKinds.indexOf(kind) >= 0; }
      function notes(x) { return x.notes.map(function (m) { return (P.words.get(short(m[0])) || P.words.get(m[0]) || short(m[0])) + ':\n' + m[1].map(function (t) { return '  ・' + t; }).join('\n'); }).join('\n'); }
      if (hasK('title')) out.push(twoside('題名', o.title, n.title));
      if (hasK('category')) out.push(twoside('区分', o.category, n.category));
      if (hasK('purpose')) out.push(twoside('目的', o.purpose, n.purpose));
      if (hasK('subject')) out.push(twoside('対象', o.subject, n.subject));
      if (hasK('description')) out.push(twoside('要件の説明', o.descriptionText, n.descriptionText));
      if (hasK('notes')) out.push(twoside('適用範囲・制約など', notes(o), notes(n)));
      if (ch) textConds(ch).forEach(function (x) { out.push(twoside(['条件「', x.new.title, '」の説明'], x.old.about, x.new.about)); });
      if (titles.length) out.push(h('h4', null, '命題の題名や説明文'), titles.map(function (s) { return fold(dname(s.name), function () { var b = h('div'); declDiff(P, s.name).then(function (x) { b.appendChild(x); }); return b; }, 'sm'); }));
      return out;
    }));
    return w;
  }

  /* ---------- the frame ---------- */
  var side, drawerBtn, projBox;
  /* The width of the navigation: the reader drags its edge or moves it with the arrow keys. It holds for every screen,
   * because the frame is drawn once, and for the next visit where the browser keeps it. The style limits it to a part of
   * the window; on a narrow screen the navigation is a drawer and has no edge to move. */
  var grip = null, SIDE = { key: 'flowtract.side.width', least: 200, most: 640, usual: 280, step: 16 };
  function sideMost() { return Math.max(SIDE.least, Math.min(SIDE.most, Math.floor(window.innerWidth * (panel.isOpen() && window.innerWidth >= 1180 ? 0.3 : 0.4)))); }
  function setSide(w, keep) {
    w = Math.round(Math.max(SIDE.least, Math.min(sideMost(), w)));
    document.documentElement.style.setProperty('--side', w + 'px');
    sayWidth();
    if (keep) try { window.localStorage.setItem(SIDE.key, String(w)); } catch (e) { /* the width lasts for this visit only */ }
  }
  function sayWidth() { grip.setAttribute('aria-valuemax', sideMost()); grip.setAttribute('aria-valuenow', Math.round(side.getBoundingClientRect().width) || SIDE.usual); }
  function restoreSide() {
    var s = null;
    try { s = window.localStorage.getItem(SIDE.key); } catch (e) { s = null; }
    var w = /^[0-9]{3}$/.test(s || '') ? Number(s) : SIDE.usual;
    // not limited to this window: a width chosen in a wide window is there again when the window is wide again
    document.documentElement.style.setProperty('--side', Math.max(SIDE.least, Math.min(SIDE.most, w)) + 'px');
    sayWidth();
  }
  function gripEl() {
    var g = h('div', { id: 'grip', role: 'separator', tabindex: '0', 'aria-orientation': 'vertical', 'aria-controls': 'side', 'aria-label': '横の一覧の幅', 'aria-valuemin': SIDE.least, title: 'ドラッグか、左右の矢印キーで、一覧の幅を変える' });
    var from = null;
    g.addEventListener('pointerdown', function (ev) {
      if (ev.button !== 0) return;
      ev.preventDefault(); g.focus({ preventScroll: true });
      from = { x: ev.clientX, w: side.getBoundingClientRect().width, moved: false }; g.classList.add('on');
      try { g.setPointerCapture(ev.pointerId); } catch (e) { /* the edge follows while the pointer is on it */ }
    });
    g.addEventListener('pointermove', function (ev) { if (from && (from.moved || ev.clientX !== from.x)) { from.moved = true; setSide(from.w + ev.clientX - from.x, false); } });
    // an edge that was only pressed keeps the chosen width, which a small window may show narrower than it is
    function end() { if (!from) return; var moved = from.moved; from = null; g.classList.remove('on'); if (moved) setSide(side.getBoundingClientRect().width, true); }
    g.addEventListener('pointerup', end); g.addEventListener('pointercancel', end); g.addEventListener('lostpointercapture', end);
    g.addEventListener('keydown', function (ev) {
      if (ev.key !== 'ArrowLeft' && ev.key !== 'ArrowRight' || ev.altKey || ev.ctrlKey || ev.metaKey) return;
      ev.preventDefault(); setSide(side.getBoundingClientRect().width + (ev.key === 'ArrowLeft' ? -SIDE.step : SIDE.step), true);
    });
    window.addEventListener('resize', sayWidth); g.addEventListener('focus', sayWidth);
    return g;
  }
  function frame() {
    var app = document.getElementById('app'); app.textContent = '';
    drawerBtn = h('button', { type: 'button', class: 'menu', 'aria-expanded': 'false', 'aria-controls': 'side' }, '☰ 一覧');
    var help = h('button', { type: 'button', class: 'help' }, 'このページについて');
    help.addEventListener('click', function (ev) { panel.open(null, { k: 'help' }, ev.currentTarget, false); });
    drawerBtn.addEventListener('click', function () { var on = !document.body.classList.contains('drawer'); document.body.classList.toggle('drawer', on); drawerBtn.setAttribute('aria-expanded', on ? 'true' : 'false'); });
    projBox = h('span', { class: 'proj' });
    app.appendChild(h('header', { class: 'top' }, drawerBtn, link('#/', 'brand', 'Flowtract'), projBox, h('span', { class: 'sp' }), help));
    side = h('nav', { id: 'side', 'aria-label': 'ナビゲーション' });
    main = h('main', { id: 'main', tabindex: '-1' });
    panel = new Panel();
    grip = gripEl();
    app.appendChild(h('div', { class: 'body' }, side, grip, main, panel.el));
    restoreSide();
    side.addEventListener('click', function (ev) { if (ev.target.closest && ev.target.closest('a')) { document.body.classList.remove('drawer'); drawerBtn.setAttribute('aria-expanded', 'false'); } });
    document.addEventListener('keydown', function (ev) {
      if (ev.key === 'Escape') {
        if (panel.isOpen()) { ev.preventDefault(); panel.hide(); }
        else if (document.body.classList.contains('drawer')) { document.body.classList.remove('drawer'); drawerBtn.focus(); }
      }
    });
  }
  /* What the signs beside the requirements mean: those that stand there, once, below the list. */
  function sideLegend(P) {
    var st = new Set(), dm = new Set(), stale = false;
    P.cat.requirements.forEach(function (r) { var s = P.reqStatus.get(stKey(r.item)), m = P.mark.get(keyOf(r.item)); if (s) st.add(s.status); else if (staleMark(P, r.item)) stale = true; if (DMARK[m]) dm.add(m); });
    var xs = []; st.forEach(function (x) { xs.push([icon(x), ' ' + WORD[x]]); }); if (stale) xs.push('⚠ 検証結果が現在の対象と一致しない');
    Object.keys(DMARK).forEach(function (m) { if (dm.has(m)) xs.push([h('span', { class: 'dm' }, DMARK[m]), ' ' + (m === 'changed' ? '保証に関わる変更' : MARK[m])]); });
    if (xs.length) side.appendChild(h('div', { class: 'slegend' }, xs.map(function (x) { return h('div', null, x); })));
  }
  function sideFor(P, here, cur) {
    side.textContent = ''; projBox.textContent = '';
    if (!P) {
      side.appendChild(h('div', { class: 'sn' }, LIST.projects.map(function (p) { return link(route('p', p.id), null, p.title || p.id); })));
      return;
    }
    add(projBox, h('b', null, P.cat.project.title || P.id));
    if (LIST.projects.length > 1) add(projBox, link('#/', 'other', 'プロジェクト一覧'));
    function item(href, text, key, n) { var a = link(href, here === key ? 'on' : null, text); if (n != null) a.appendChild(h('span', { class: 'n' }, n)); return a; }
    side.appendChild(h('div', { class: 'sn' },
      item(route('p', P.id), P.cat.goals.length ? '概要と目的ツリー' : '概要', 'home'),
      item(route('p', P.id, 'reqs'), '要件一覧', 'reqs', P.cat.requirements.length),
      P.diff ? item(route('p', P.id, 'diff'), '比較対象との差分', 'diff') : null,
      item(route('p', P.id, 'ref'), 'リファレンス', 'ref')));
    var groups = new Map();
    P.cat.requirements.forEach(function (r) { var t = r.item.target || ''; if (!groups.has(t)) groups.set(t, []); groups.get(t).push(r); });
    groups.forEach(function (xs, t) {
      var tgt = (P.cat.targets || []).filter(function (x) { return x.name === t; })[0];
      if (t || groups.size > 1) side.appendChild(h('h4', null, t ? (tgt && tgt.title ? tgt.title : t) : '対象を持たない要件'));
      side.appendChild(h('ul', { class: 'rq' }, xs.map(function (r) {
        var st = P.reqStatus.get(stKey(r.item));
        return h('li', null, link(reqRoute(P, r), r.n === cur ? 'cur' : null, h('span', { class: 'rid' }, isCommon(r.item) ? '共通' : r.item.id), h('span', { class: 'rt' }, tx(r.item.title) || '（題名なし）'),
          st ? stIcon(st.status, ofReq(r.item)) : staleMark(P, r.item),
          DMARK[P.mark.get(keyOf(r.item))] ? h('span', { class: 'dm', title: MARK[P.mark.get(keyOf(r.item))] }, DMARK[P.mark.get(keyOf(r.item))]) : null));
      })));
    });
    sideLegend(P);
  }

  /* ---------- pages ---------- */
  function homePage() {
    var samples = LIST.projects.filter(function (p) { return p.displaySample; });
    var w = h('article', { class: 'home' }, samples.length ? h('p', { class: 'warn banner' }, '【表示確認用の人工データ】このページの ' + samples.length + ' 件のプロジェクトは、画面の確認のために手で書き換えたデータで、実際の検証結果ではない。') : null,
      h('h1', null, '要件カタログ'),
      h('p', { class: 'lead' }, '形式仕様に書かれた要件を、目的から条件、形式命題、検証結果までたどって読みます。'));
    w.appendChild(h('ul', { class: 'projects' }, LIST.projects.map(function (p) {
      return h('li', null, link(route('p', p.id), null, p.title || p.id), h('div', { class: 'meta' }, p.about || ''), h('div', { class: 'meta' }, '要件 ' + p.requirements + ' 件' + (p.goals ? '・目的と目標 ' + p.goals + ' 件' : '') + (p.compared ? '・比較対象あり' : '') + (p.revision ? '・版 ' + p.revision.slice(0, 12) : '')));
    })));
    return w;
  }

  /* The purpose tree. Its levels: purpose › goal › means › requirement › condition › proposition.
   * The open nodes and the scroll position are kept per project, so that coming back restores them. */
  var treeState = Object.create(null);
  function stateOf(P) {
    if (!treeState[P.id]) {
      var s = null;
      try { s = JSON.parse(window.sessionStorage.getItem('flowtract.tree.' + P.id) || 'null'); } catch (e) { s = null; }
      treeState[P.id] = { open: new Set(s && s.open || []), y: s && s.y || 0, init: !!s };
    }
    return treeState[P.id];
  }
  function saveState(P) {
    var s = stateOf(P);
    try { window.sessionStorage.setItem('flowtract.tree.' + P.id, JSON.stringify({ open: Array.from(s.open), y: s.y })); } catch (e) { /* the state lasts for this page only */ }
  }
  var LEVELS = [['goal', '目標まで'], ['means', '手段まで'], ['req', '要件まで'], ['cond', '条件まで'], ['prop', '形式命題まで']];
  function treeView(P) {
    var S = stateOf(P), holder = h('div', { class: 'gt', role: 'tree' }), nodes = [];
    function node(id, level, summary, fill, depth) {
      var d = h('details', { class: 'tn lv-' + level, 'data-k': id });
      d.appendChild(h('summary', null, summary));
      var done = false;
      function open() { if (done) return; done = true; add(d, fill()); }
      d.addEventListener('toggle', function () { if (d.open) { open(); S.open.add(id); } else S.open.delete(id); saveState(P); });
      if (S.open.has(id)) { d.open = true; open(); }
      nodes.push({ d: d, level: level, open: open, depth: depth });
      return d;
    }
    function goalNode(g, depth) {
      var kids = P.cat.goals.filter(function (x) { return x.parent === g.id; }), rs = (P.goalItems.get(g.id) || []).map(function (k) { return P.byKey.get(k.join('\u0000')); }).filter(Boolean);
      var gs = P.goalStatus.get(g.id), lv = g.kind === 'means' ? 'means' : g.kind === 'goal' ? 'goal' : 'purpose';
      var sum = [GKIND[g.kind] ? h('span', { class: 'gk' }, GKIND[g.kind]) : null, h('span', { class: 'gtt', title: g.id }, tx(g.title)), counts(goalCounts(P, g.id), 'g|' + g.id)];
      if (gs && gs.notCounted) sum.push(h('span', { class: 'meta' }, '（数に入れていない要件 ' + gs.notCounted + '）'));
      if (!kids.length && !rs.length) sum.push(h('span', { class: 'warn-i' }, '要件が挙がっていない'));
      return node('g:' + g.id, lv, sum, function () {
        var out = [];
        if ((g.description || []).length) out.push(h('div', { class: 'meta gab' }, g.description.map(function (s) { return s.role === 'summary' ? blocks(s.blocks) : section(P, s); })));
        else if (g.about) out.push(h('p', { class: 'meta gab' }, g.about));
        rs.forEach(function (r) { out.push(reqNode(r, g.id, depth + 1)); });
        kids.forEach(function (k) { out.push(goalNode(k, depth + 1)); });
        return out;
      }, depth);
    }
    function reqNode(r, gid, depth) {
      var it = r.item;
      var sum = [h('span', { class: 'gk' }, '要件'), link(reqRoute(P, r), 'gtt', h('span', { class: 'rid' }, it.id), ' ', tx(it.title) || '（題名なし）'),
        counts(reqCounts(P, r), 'q|' + r.n), staleMark(P, it), markSpan(P.mark.get(keyOf(it)))];
      return node('r:' + gid + ':' + it.id + ':' + it.target, 'req', sum, function () {
        return it.parts.map(function (c, i) {
          var cs = condStatus(P, r, i), items = condStatements(r, c);
          var csum = [h('span', { class: 'gk' }, '条件'), link(reqRoute(P, r) + '/' + (i + 1), 'gtt', tx(c.title)), c.statements.length ? (cs ? stIcon(cs.status, ofCond(it, i)) : h('span', { class: 'ic fo', 'data-fact': 'formalization', role: 'img', title: WORD.formalized, 'aria-label': WORD.formalized }, ICON.formalized)) : factMark(false)];
          if (!items.length) return h('div', { class: 'tn leaf lv-cond' }, h('div', { class: 'leafs' }, csum));
          return node('c:' + gid + ':' + it.id + ':' + it.target + ':' + i, 'cond', csum, function () {
            return h('ul', { class: 'tprops' }, items.map(function (x, j) {
              var ps0 = propStatus(P, r, i, j);
              var t = h('span', { class: 'pt' }, '…'), li = h('li', null, h('span', { class: 'gk' }, '命題'), link(reqRoute(P, r) + '/' + (i + 1), null, t), ps0 ? stIcon(ps0.status, ofProp(it, i, j)) : null);
              if (x.s && x.s.available) declOf(P, x.s.name).then(function (d) { t.textContent = ''; add(t, propTitle(P, x.s.name, d)); });
              return li;
            }));
          }, depth + 1);
        });
      }, depth);
    }
    var roots = P.cat.goals.filter(function (g) { return g.parent === ''; });
    roots.forEach(function (g) { holder.appendChild(goalNode(g, 0)); });
    // the first time: purposes open, so that the goals are seen
    if (!S.init) { S.init = true; nodes.forEach(function (n) { if (n.depth === 0) { n.d.open = true; n.open(); } }); }
    var bar = h('div', { class: 'tbar' }, h('span', { class: 'meta' }, '段ごとに開く: '));
    LEVELS.forEach(function (lv, li) {
      var b = h('button', { type: 'button', class: 'pbtn' }, lv[1]);
      b.addEventListener('click', function () {
        // open every level above the chosen one and close the chosen one's children; repeat while new nodes appear
        var order = ['purpose', 'goal', 'means', 'req', 'cond', 'prop'], upto = order.indexOf(lv[0]);
        var seen = 0;
        while (seen !== nodes.length) {
          seen = nodes.length;
          nodes.slice().forEach(function (n) { var k = order.indexOf(n.level); var want = k < upto; if (n.d.open !== want) n.d.open = want; if (want) n.open(); });
        }
      });
      bar.appendChild(b);
    });
    var closeAll = h('button', { type: 'button', class: 'pbtn' }, 'すべて閉じる');
    closeAll.addEventListener('click', function () { nodes.forEach(function (n) { n.d.open = false; }); });
    bar.appendChild(closeAll);
    return [bar, holder];
  }
  /* One verification target on the overview: what is guaranteed, what is not, what is to be confirmed. The first sentence
   * and the counts are Lean's (Status.headline, Status.countMarks). */
  var GOOD = { allProved: 'proved', notProved: 'notProved', counterexample: 'counterexample', nothingFormalized: 'unformalized' };
  /* The output columns the specification states for a target: there with and without a result. */
  function outputColumnsView(P, name) {
    var t = (P.cat.targets || []).filter(function (x) { return x.name === name; })[0], cs = t && t.columns;
    var bad = t && t.columnProblems && t.columnProblems.length ? h('ul', { class: 'warn' }, t.columnProblems.map(function (x) { return h('li', null, x); })) : null;
    return cs && cs.length ? [bad, kfold(P, 'cols|' + name, '出力の列（' + cs.length + '）: ' + cs.map(function (c) { return c[0]; }).join('、'), function () { return columnsTable(cs, name); })] : bad;
  }
  /* Where two lists of output columns differ, by position. */
  function columnDifferenceTable(ds, heads) {
    function side(c) { return h('td', null, c ? [h('code', null, c[0]), ' ', c[1], c[2] ? h('div', { class: 'meta' }, c[2]) : null] : none('なし')); }
    return h('div', { class: 'scroll' }, h('table', { class: 'dt small', 'data-disp': 'output-columns' }, h('tr', null, h('th', null, '順'), heads.map(function (x) { return h('th', null, x); })), ds.map(function (d) {
      return h('tr', null, h('td', null, String(d[0] + 1)), side(d[1]), side(d[2]));
    })));
  }
  /* a fold of the overview that is open again when the reader comes back (the position is kept, so its height must be too) */
  function kfold(P, key, title, make) {
    var S = stateOf(P), k = 'f:' + key, f = fold(title, make, 'sm', S.open.has(k));
    f.addEventListener('toggle', function () { if (f.open) S.open.add(k); else S.open.delete(k); saveState(P); });
    return f;
  }
  /* Where the output columns of the SQL differ from the stated ones, as the result records it. */
  function sqlDifferences(sr) {
    // characters of a name that cannot be seen or told from others, as Lean lists them (Columns.unusualCharacters)
    function odd(c) { return c.characters ? c.characters.replace(/character (\d+): /g, '$1 文字目: ').replace(/, /g, '、') : null; }
    return ((resOf(sr).outputColumns || {}).differences || []).map(function (d) { return [d.position, d.stated && [d.stated.name, d.stated.type, odd(d.stated)], d.sql && [d.sql.name, d.sql.type, odd(d.sql)]]; });
  }
  function targetBlock(P, name, title, prem) {
    var sr = resultFor(P, name), ts = P.targetStatus.get(name), w = h('section', { class: 'otr', 'data-t': name }, h('h2', null, title || null, title ? ' ' : null, h('code', null, name)));
    w.appendChild(tagSt(h('p', { class: 'hline ' + (STCLS[GOOD[ts.headline]] || 'ng') }, GOOD[ts.headline] ? icon(GOOD[ts.headline]) : h('span', { class: 'ic', 'aria-hidden': 'true' }, '⚠'), ' ', ts.headlineJa), 'e|' + name, ts.headline));
    var oc = resOf(sr).outputColumns || {}, diffs = sqlDifferences(sr);
    if (ts.correspondence === 'corresponds' && diffs.length) w.appendChild(columnDifferenceTable(diffs, ['仕様', 'SQL']));
    add(w, outputColumnsView(P, name));
    if (isPresent(ts)) {
      var b = ts.breakdown, ne = ts.normalExecution, cq = normalOf(P, name), nl = cq ? link(reqRoute(P, cq), null, '正常実行') : '正常実行';
      var say = function (s) {
        var out = [];
        P.cat.requirements.forEach(function (r) { if (r.item.target !== name || r === cq) return; r.item.parts.forEach(function (c, i) { var cs = condStatus(P, r, i); if (cs && cs.status === s) out.push(link(reqRoute(P, r) + '/' + (i + 1), null, isCommon(r.item) ? r.item.title : r.item.id + ' 条件 ' + (i + 1))); }); });
        return out.map(function (x, i) { return [i ? '、' : '', x]; });
      };
      var not = [], ms = ts.modelConditions || [], mid = 'mc' + P.results.indexOf(sr), mine = prem.confirm.filter(function (q) { return q[2] === name; }).length;
      if (b.counterexample) not.push(h('li', null, icon('counterexample'), ' 反例あり: ', say('counterexample')));
      if (ne !== 'proved') not.push(h('li', null, icon(ne), ' ', nl, ': ' + (WORD[ne] || '結果なし') + '。' + (b.proved ? '証明済みの条件は、形式モデルで成功する実行の出力についての保証です。' : '')));
      if (b.notProved) not.push(h('li', null, icon('notProved'), ' 未証明: ', say('notProved')));
      if (b.unformalized) not.push(h('li', null, icon('unformalized'), ' ', link('#unf', 'here', '形式化していない条件 ' + b.unformalized + ' 件')));
      var mf = ms.length ? kfold(P, 'model|' + name, '実行環境について確認すること（' + ms.length + ' 件）: ' + ms.map(function (m) { return m.name; }).join('、'), function () { return modelView(P, ts, sr); }) : null; if (mf) mf.id = mid;
      w.appendChild(h('dl', { class: 'kv sum' },
        h('dt', null, '保証されていること'), h('dd', null, b.proved || ne === 'proved' ? [b.proved ? ['証明済みの条件 ', h('span', { 'data-cnt': 't|' + name }, String(b.proved)), ' 件'] : null, ne === 'proved' ? [b.proved ? 'と、' : null, nl] : null, oc.agree === true ? 'と、出力の列の名前・型・順序' : null] : 'なし'),
        not.length ? [h('dt', null, '保証されていないこと'), h('dd', null, h('ul', { class: 'plain' }, not))] : null,
        mine || ms.length ? [h('dt', null, '別途確認すること'), h('dd', null, h('ul', { class: 'plain' },
          mine ? h('li', null, link('#prem', 'here', '外部で確認する前提 ' + mine + ' 件')) : null,
          mf ? h('li', null, mf) : null))] : null));
      var x = resOf(sr);
      if (x.trustBoundary) w.appendChild(kfold(P, 'trust|' + name, '検証が信頼しているもの（一般）', function () { return headList(sr, x.trustBoundary); }));
    } else conflictsView(P, sr, w);
    w.appendChild(kfold(P, 'rec|' + name, isPresent(ts) ? '検証の記録' : '保存された検証の記録', function () { return recordView(P, ts, sr); }));
    return w;
  }
  var LONG = 10;
  /* The conditions without a proposition, each once: why, and, where a result is there that does not speak of it, what the
   * author asks to confirm (never made up here). */
  function unformalizedView(P, un) {
    function desc(c, role) { return (c.description || []).filter(function (s) { return s.role === role; })[0]; }
    function checks(x) { var s = isPresent(P.targetStatus.get(x[0].item.target)) && desc(x[2], 'confirm'); return s && s.checks || []; }
    var why = un.some(function (x) { return desc(x[2], 'notFormal'); }), conf = un.some(function (x) { return checks(x).length; });
    var t = h('div', { class: 'scroll' }, h('table', { class: 'st unf' }, h('tr', null, h('th', null, '要件'), h('th', null, '条件'), why ? h('th', null, '形式化していない理由') : null, conf ? h('th', null, '確認すること') : null), un.map(function (x, k) {
      var s = desc(x[2], 'notFormal'), n = 1;
      if (k && un[k - 1][0] === x[0]) n = 0; else while (un[k + n] && un[k + n][0] === x[0]) n++;
      return h('tr', null, n ? h('td', { rowspan: String(n) }, link(reqRoute(P, x[0]), null, h('span', { class: 'rid' }, x[0].item.id)), ' ', tx(x[0].item.title)) : null, h('td', null, link(reqRoute(P, x[0]) + '/' + (x[1] + 1), null, tx(x[2].title))), why ? h('td', null, s ? blocks(s.blocks) : none()) : null,
        conf ? h('td', null, checks(x).length ? checks(x).map(function (c) { return h('div', null, tx(c.what), c.how ? h('div', { class: 'meta' }, '確認方法: ', tx(c.how)) : null); }) : none()) : null);
    })));
    return un.length > LONG ? kfold(P, 'unf', '一覧を開く', function () { return t; }) : t;
  }
  /* What the premises are for: said of the result as a whole only where everything formalized is proved. */
  function premiseSay(P, rows) {
    var ts = rows.map(function (q) { return P.targetStatus.get(q[2]); }).filter(Boolean), AND = '以下の前提と、検証対象ごとに示す「実行環境について確認すること」が、すべて満たされていることを確認してください。';
    if (ts.length && ts.every(function (t) { return t.headline === 'allProved'; })) return '検証結果全体を保証として利用するには、' + AND;
    if (ts.some(function (t) { return t.breakdown && t.breakdown.proved && isPresent(t); })) return '「証明済み」の条件を保証として利用するには、' + AND;
    return '検証では確かめていない前提です。';
  }
  function projectPage(P) {
    var c = P.cat, w = h('article', { class: 'over' }), un = [], prem = premiseRows(P);
    c.requirements.forEach(function (r) { r.item.parts.forEach(function (p, i) { if (!p.statements.length) un.push([r, i, p]); }); });
    w.appendChild(h('h1', null, c.project.title || P.id));
    if (c.project.about) {
      var cut = c.project.about.length > SHORT ? c.project.about.indexOf('。') : -1, head = cut > 0 && cut < c.project.about.length - 1 ? c.project.about.slice(0, cut + 1) : c.project.about;
      w.appendChild(h('p', { class: 'lead' }, head));
      if (head.length < c.project.about.length) w.appendChild(fold('説明の続き', function () { return h('p', { class: 'meta' }, c.project.about.slice(head.length)); }, 'sm'));
    }
    // only in a catalog made from compiled modules that are not known to be those of the present sources
    var old = c.project.notCurrent || [];
    if (old.indexOf('project') >= 0) w.appendChild(h('p', { class: 'warn' }, 'このカタログの内容は、現在の Lean のソースより古い可能性があります。'));
    if (old.indexOf('baseline') >= 0) w.appendChild(h('p', { class: 'warn' }, '比較元の内容は、比較元の現在の Lean のソースと違う可能性があります。'));
    var names = c.targets.map(function (t) { return [t.name, t.title]; });
    var lost = P.status && P.status.unusable || [];
    P.results.concat(lost).forEach(function (sr) { if (sr.target && !names.some(function (n) { return n[0] === sr.target; })) names.push([sr.target, '']); });
    function hasResult(n) { return !!resultFor(P, n[0]) && P.targetStatus.has(n[0]); }
    names.filter(hasResult).forEach(function (n) { w.appendChild(targetBlock(P, n[0], n[1], prem)); });
    if (lost.length) w.appendChild(h('section', { class: 'otr' }, h('h2', null, '使えない検証結果のファイル'), h('ul', null, lost.map(function (u) {
      return h('li', null, h('code', null, u.file), u.target ? ['（', h('code', null, u.target), '）'] : null, ': ', u.textJa, fold('英語の原文', function () { return h('p', { class: 'meta', lang: 'en' }, u.text); }, 'sm'));
    }))));
    var bare = names.filter(function (n) { return !hasResult(n) && !lost.some(function (u) { return u.target === n[0]; }); });
    if (bare.length) w.appendChild(h('section', { class: 'otr' }, h('h2', null, '検証結果のない検証対象'), h('ul', { class: 'plain' }, bare.map(function (n) { return h('li', null, n[1] ? n[1] + ' ' : null, h('code', null, n[0]), outputColumnsView(P, n[0])); }))));
    if (prem.confirm.length) add(w, [h('h2', { id: 'prem' }, '外部で確認する前提'), h('p', null, premiseSay(P, prem.confirm)), premiseTable(P, prem.confirm)]);
    if (prem.unused.length) add(w, [h('h2', null, '証明に使用されなかった前提'), h('p', null, 'この前提が必要か、関連する要件に不足がないかを確認してください。'), premiseTable(P, prem.unused)]);
    // the tree, the main entrance of a review
    if (c.goals.length) {
      w.appendChild(h('h2', { id: 'tree' }, '目的ツリー'));
      w.appendChild(legend(c.goals.map(function (g) { return goalCounts(P, g.id); })) || h('p'));
      // the states below the goals could not be counted (the text is Lean's, Flowtract.Verify.Status.goalsSection)
      if (P.status && P.status.goalsUnread) w.appendChild(h('p', { class: 'warn' }, P.status.goalsUnread.textJa));
      (P.status && P.status.targets || []).forEach(function (t) { if (isPresent(t) && t.normalExecution !== 'proved') w.appendChild(normalNote(P, t.target)); });
      add(w, treeView(P));
    }
    if (un.length) add(w, [h('h2', { id: 'unf' }, '形式化していない条件（' + un.length + ' 件）'), unformalizedView(P, un)]);
    w.addEventListener('click', function (ev) {
      var a = ev.target.closest && ev.target.closest('a.here'); if (!a) return;
      ev.preventDefault(); var e = w.querySelector(a.getAttribute('href')); if (e) { if (e.tagName === 'DETAILS') e.open = true; e.scrollIntoView(); }
    });
    return w;
  }
  function reqsPage(P) {
    var w = h('article', null, h('p', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title || P.id), ' › 要件一覧'), h('h1', null, '要件一覧'));
    add(w, legend(P.cat.requirements.map(function (r) { return reqCounts(P, r); })));
    var goals = P.cat.goals.length > 0, tb = h('table', { class: 'st reqs' }, h('tr', null, h('th', null, '要件'), h('th', null, '題名'), goals ? h('th', null, '関連する目的・目標・手段') : null, h('th', null, '条件'), P.diff ? h('th', null, '差分') : null));
    var lastT = null;
    P.cat.requirements.forEach(function (r) {
      var it = r.item, gs = goalsOf(P, r);
      if (it.target !== lastT) { lastT = it.target; if (it.target) tb.appendChild(h('tr', { class: 'catrow' }, h('td', { colspan: '5' }, '検証対象 ', h('code', null, it.target), ' ', staleMark(P, it)))); }
      tb.appendChild(h('tr', null, h('td', { class: 'rid' }, isCommon(it) ? '共通' : link(reqRoute(P, r), null, it.id)), h('td', null, link(reqRoute(P, r), null, tx(it.title) || '（題名なし）'), commonMark(it)),
        goals ? h('td', { class: 'meta glist' }, gs.length ? gs.map(function (g) { return h('div', { title: g.id }, h('span', { class: 'gk' }, GKIND[g.kind] || ''), ' ', link(route('p', P.id) + '?g=' + encodeURIComponent(g.id), null, g.title || g.id)); }) : '—') : null,
        h('td', null, counts(reqCounts(P, r), 'q|' + r.n) || none('なし')),
        P.diff ? h('td', null, markSpan(P.mark.get(keyOf(it)))) : null));
    });
    w.appendChild(h('div', { class: 'scroll' }, tb));
    return w;
  }
  function unconfirmedWhy(x) {
    return x.missing.length ? '読み取れなかった文または前提があり、比べられませんでした: ' + x.missing.join('、') : '参照している定義の一部を読み取れず、比べられませんでした。';
  }
  /* The declared input schemas, once: which requirement reads which table is not known to the catalog. */
  function schemaDiff(P, s) {
    if (!s || (s.compared && !s.tables.length)) return null;
    var head = h('h2', null, s.compared ? '入力テーブルのスキーマの違い' : '入力テーブルのスキーマ');
    if (!s.compared) return [head, h('p', { class: 'warn' }, '宣言した入力テーブルのスキーマを読み取れず、比べられませんでした。この前提が変わったかどうかは、確認できていません。' + [s.oldWhy ? '比較対象: ' + s.oldWhy : '', s.newWhy ? '現在: ' + s.newWhy : ''].filter(Boolean).join('　'))];
    function col(c) { return c.type + (c.mode === 'NULLABLE' ? '' : ' ' + c.mode); }
    return [head, s.tables.some(function (t) { return t.positionsMoved; }) ? h('p', { class: 'warn' }, '列の位置が変わったテーブルがあります。命題は列を位置で指すため、書き換えていない命題でも、指す列が変わっていることがあります。') : null,
      h('p', null, '宣言したスキーマは検証の前提です。どの最終テーブルがこれらを読むかは、ここでは分かりません。' + (s.premiseChanged ? 'そのため、前からあった宣言の変更は、検証対象を持つすべての要件に挙げています。' : '該当するテーブルを読む要件を確認してください。')),
      h('ul', { class: 'plain' }, s.tables.map(function (t) {
        return h('li', null, markSpan(t.change), ' ', h('code', null, t.table), t.premises.length ? h('div', { class: 'meta' }, 'このテーブルについての前提: ', t.premises.map(function (x, i) { return [i ? '、' : '', P.index.has(x) ? premiseTitle(P, x) : h('code', null, x)]; })) : null, t.columns.length ? h('ul', { class: 'plain' }, t.columns.map(function (c) {
          var a = c.old.map(col).join('、'), b = c.new.map(col).join('、');
          return h('li', null, markSpan(c.change), ' 列 ', h('code', null, c.name), '　', a && b ? a + ' → ' + b : a || b);
        })) : t.change === 'changed' ? h('span', { class: 'meta' }, '　列の並び順が違う') : null);
      })), s.undetermined.length ? h('p', { class: 'meta' }, '対象のテーブルを読み取れなかった前提: ', h('code', null, s.undetermined.join('、'))) : null];
  }
  function diffPage(P) {
    var df = P.diff.diff, dc = P.diff.declChanges, w = h('article');
    w.appendChild(h('p', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title || P.id), ' › 差分'));
    w.appendChild(h('h1', null, '比較対象との差分'));
    w.appendChild(h('p', { class: 'meta' }, '比較対象: ', P.cat.project.baselineRevision ? h('code', null, P.cat.project.baselineRevision) : none('版の指定なし'), '　現在: ', P.cat.project.revision ? h('code', null, P.cat.project.revision) : none('指定なし')));
    if (P.cat.requirements.some(function (r) { return r.item.target; })) w.appendChild(diffLimit());
    // a changed premise once, at the head, with how many requirements it reaches
    var pd = df.premiseDeclarations || [], byPremise = df.review.filter(function (x) { var k = x.key.join('\u0000'); return premiseOf(P, k, P.change.get(k)); }).length;
    // schemas that could only not be compared are no changed premise: their section, next, says that it is not known
    var sch = df.schemas, schOpen = !!(sch && sch.premiseChanged), schWarn = schOpen && sch.compared;
    if (pd.length || byPremise || schWarn) {
      w.appendChild(premiseWarning(pd.map(function (n) { return premiseLine(P, n, P.declMark.get(n) || 'changed'); })));
      if (schWarn) w.lastChild.appendChild(h('p', null, pd.length ? '宣言した入力テーブルのスキーマも変わっています（下に示します）。' : '変わったのは、宣言した入力テーブルのスキーマです（下に示します）。'));
      if (byPremise) w.lastChild.appendChild(h('p', null, '関係する要件: ' + byPremise + ' 件'));
    }
    if (df.outputColumns.length + df.outputColumnsUnread.length) add(w, [h('h2', null, '出力の列の違い'), df.outputColumnsUnread.map(function (t) { return [h('p', null, h('code', null, t.target)), columnsUnread(t)]; }), df.outputColumns.map(function (t) {
      return [h('p', null, h('code', null, t.target)), columnDifferenceTable(t.differences.map(function (d) { return [d.position, d.old, d.new]; }), ['比較対象', '現在'])];
    })]);
    var sc = schemaDiff(P, df.schemas); if (sc) add(w, sc);
    w.appendChild(h('p', { class: 'meta' }, '書かれたものと構造の違いです。意味が変わったかどうかは、内容を読んで判断してください。'));
    // a requirement is named by its verification target and its identifier: the same identifier under another target is
    // another requirement, so the lists are grouped by target and every line names its target
    function tgtWord(t) { var x = (P.cat.targets || []).filter(function (y) { return y.name === t; })[0]; return t ? (x && x.title ? x.title + '（' + t + '）' : t) : '対象を持たない要件'; }
    function reqs(title, m, xs, extra) {
      if (!xs.length) return;
      var out = [title ? h('h2', null, title + ' ' + xs.length + ' 件') : null], by = new Map();
      xs.forEach(function (x) { var t = x.item.target || ''; if (!by.has(t)) by.set(t, []); by.get(t).push(x); });
      by.forEach(function (ys, t) {
        if (by.size > 1 || t) out.push(h('h4', { class: 'dtg' }, '検証対象: ', tgtWord(t)));
        out.push(h('ul', { class: 'dl' }, ys.map(function (x) {
          var it = x.item, cur = P.byKey.get(keyOf(it));
          return h('li', { 'data-rq': m + '|' + keyOf(it) }, h('span', { class: 'rid' }, isCommon(it) ? '共通' : it.id), ' ', cur && m !== 'removed' ? link(reqRoute(P, cur) + (m === 'added' ? '' : '/diff'), null, tx(it.title) || '（題名なし）') : it.title, extra ? extra(x) : null);
        })));
      });
      return out;
    }
    // the groups and what each requirement is listed for are Lean's (Catalog.reviewList, Catalog.substance)
    function group(g) { return df.review.filter(function (x) { return x.group === g; }).map(function (x) { var k = x.key.join('\u0000'), q = P.byKey.get(k); return { item: q ? q.item : { id: x.key[2], title: '', group: x.key[0], target: x.key[1] }, su: x.substance, ch: P.change.get(k), im: P.impact.get(k), n: q ? q.n : Infinity }; }).sort(function (x, y) { return x.n === y.n ? 0 : x.n - y.n; }); }
    function below(im) { return im && im.causes.length ? '参照する宣言の違い ' + im.causes.length + ' 件' + (im.causes.some(function (c) { return c.premise; }) ? '（前提の違いを含む）' : '') : ''; }
    function meta() { var t = Array.prototype.slice.call(arguments).filter(Boolean).join('。'); return t ? h('div', { class: 'meta' }, t) : null; }
    // of a proposition: what it takes as given is also a premise
    function within(x) { var cur = P.byKey.get(keyOf(x.item)); return x.ch && x.su.indexOf('premises') < 0 && cur && cur.statements.some(function (s) { var k = s.name && P.declKinds.get(s.name); return !!k && k.indexOf('premises') >= 0; }) ? h('div', null, h('span', { class: 'warn-i' }, '形式命題の中の前提の変更')) : null; }
    var main0 = [reqs('削除された要件', 'removed', df.removed),
      reqs('保証に関わる変更がある要件', 'changed', group('guarantee').sort(function (a, b) { return (b.su.indexOf('unformalized') >= 0) - (a.su.indexOf('unformalized') >= 0); }), function (x) { return [substanceView(P, x.ch, x.su), within(x), meta(below(x.im), x.im && x.im.impact === 'unconfirmed' ? unconfirmedWhy(x.im) : '')]; }),
      reqs('条件・命題・前提の書かれ方は同じで、出力の列か入力テーブルの宣言が違うか、比べられない要件', 'changed', group('target'), function (x) { return [substanceView(P, x.ch, x.su), within(x), meta(below(x.im), x.im && x.im.impact === 'unconfirmed' ? unconfirmedWhy(x.im) : '')]; }),
      reqs('追加された要件', 'added', df.added),
      reqs('影響を確認できない要件', 'unconfirmed', group('unconfirmed'), function (x) { return meta(unconfirmedWhy(x.im), below(x.im)); }),
      reqs('影響の可能性がある要件（参照する宣言が違う）', 'affected', group('affected'), function (x) { return meta(below(x.im) || 'Lean の配布物にある宣言だけが違う'); })];
    if (main0.some(Boolean)) add(w, main0);
    else w.appendChild(h('p', null, schOpen ? '要件の条件、形式命題、前提の書かれ方に違いはありません。' : '要件の条件、形式命題、前提、それらが参照する宣言に違いはありません。'));
    var gd = df.goals;
    function goalWords(g) { return (GKIND[g.kind] || g.kind || '（種別なし）') + ' ' + g.id + ' ' + g.title; }
    function goalChanged(x) { return h('li', null, markSpan('changed'), ' ' + goalWords(x.new), h('div', { class: 'meta' }, '違い: ' + x.kinds.map(function (k) { return GOALKIND[k] || k; }).join('、')), x.kinds.indexOf('title') >= 0 ? twoside('題名', x.old.title, x.new.title) : null, x.kinds.indexOf('about') >= 0 ? twoside('説明文', x.old.about, x.new.about) : null); }
    var GOALKIND = { kind: '種別', title: '題名', about: '説明文', parent: '親の項目', requirements: '挙げている要件', targets: '関わる検証対象' };
    var gtext = gd.changed.filter(function (x) { return x.text; }), gmore = gd.changed.filter(function (x) { return !x.text; });
    if (gd.added.length || gd.removed.length || gmore.length || df.links.length) {
      w.appendChild(h('h2', null, '目的・目標・手段の違い'));
      w.appendChild(h('ul', { class: 'dl' },
        gd.added.map(function (g) { return h('li', null, markSpan('added'), ' ' + goalWords(g)); }),
        gd.removed.map(function (g) { return h('li', null, markSpan('removed'), ' ' + goalWords(g)); }),
        gmore.map(goalChanged),
        df.links.map(function (l) { return h('li', null, markSpan('changed'), ' ' + l.key[2] + ' を挙げる項目: ' + (l.old.join('、') || 'なし') + ' → ' + (l.new.join('、') || 'なし')); })));
    }
    var defs = h('h2', null, '定義・定理の違い'); w.appendChild(defs);
    function own(n) { var e = P.index.get(n), o = P.oldDecl.get(n); return e ? e[2] === 0 : !!(o && o.written); }
    // display vocabulary (words of readings; Lean decides which declarations are such) is listed apart from the specification
    var disp = new Set((dc.display || []).concat(dc.requirementTexts || []));
    function list(title, names, note) {
      var mine = names.filter(function (n) { return own(n) && !disp.has(n); });
      if (!mine.length) return;
      w.appendChild(h('h3', null, title + ' ' + mine.length + ' 件'));
      if (note && mine.some(function (n) { return P.declKinds.get(n) && P.declKinds.get(n).indexOf('premises') >= 0; })) w.appendChild(h('p', { class: 'meta' }, note));
      var ul = h('ul', { class: 'names' }, mine.map(function (n) { return h('li', null, P.index.has(n) ? link(declRoute(P, n), null, n) : n, P.declKinds.get(n) && P.declKinds.get(n).indexOf('premises') >= 0 ? h('span', { class: 'warn-i' }, ' 前提の変更') : null); }));
      w.appendChild(mine.length > LONG ? fold('一覧を開く', function () { return ul; }, 'sm') : ul);
    }
    list('内容（証明の対象）が変更された宣言', dc.changed, '前提が変わった宣言には印を付ける。前提の追加・変更は、保証される範囲が狭くなっている可能性がある（証明されていないので断定しない）。');
    list('追加された宣言', dc.added); list('削除された宣言', dc.removed);
    if (!defs.nextSibling) defs.remove();
    // what is written for people only, in one fold
    var dv = (dc.display || []).filter(own), textOnly = P.diff.textChanges.filter(function (t) { return !P.declMark.get(t.name); });
    var tset = new Set(textOnly.map(function (t) { return t.name; })), tr = group('text');
    // a requirement that is the same and lists a proposition whose title or explanation differs
    P.cat.requirements.forEach(function (r) { if (!P.mark.has(keyOf(r.item)) && r.statements.some(function (x) { return x.name && tset.has(x.name); })) tr.push({ item: r.item, ch: null }); });
    var parts = [tr.length ? '要件 ' + tr.length + ' 件' : '', gtext.length ? '目的・目標・手段 ' + gtext.length + ' 件' : '', textOnly.length ? '宣言 ' + textOnly.length + ' 件' : '', dv.length ? '読み下しの言葉 ' + dv.length + ' 件' : ''].filter(Boolean);
    if (parts.length) {
      var tf = fold('表示の文だけの変更（' + parts.join('、') + '）', function () {
        return [tr.length ? h('h3', null, '要件') : null, reqs('', 'text', tr, function (x) { return meta(x.ch ? textKinds(P, x.ch).join('、') : '命題の題名や説明文'); }),
          gtext.length ? [h('h3', null, '目的・目標・手段'), h('ul', { class: 'dl' }, gtext.map(goalChanged))] : null,
          textOnly.length ? [h('h3', null, '宣言（内容は同じ）'), h('ul', { class: 'names' }, textOnly.map(function (t) { return h('li', null, link(declRoute(P, t.name), null, t.name), h('span', { class: 'meta' }, ' ' + [t.title ? '題名' : '', t.doc ? '説明文' : '', t.source ? '原文' : ''].filter(Boolean).join('・') + (t.spaceOnly ? '（空白のみ）' : ''))); }))] : null,
          dv.length ? [h('h3', null, '読み下しの言葉'), h('ul', { class: 'names' }, dv.map(function (n) { return h('li', null, P.index.has(n) ? link(declRoute(P, n), null, n) : n, ' ', markSpan(dc.added.indexOf(n) >= 0 ? 'added' : dc.removed.indexOf(n) >= 0 ? 'removed' : 'changed')); }))] : null];
      }); tf.setAttribute('data-texts', ''); w.appendChild(tf);
    }
    return w;
  }
  function declPage(P, name) {
    return declView(P, name, false).then(function (v) {
      var a = h('article', { class: 'decl' }, h('p', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title || P.id), ' › ', link(route('p', P.id, 'ref'), null, 'リファレンス'), ' › 宣言'),
        h('h1', null, v.title, v.decl && titleOf(v.decl) ? h('code', { class: 'ln block' }, name) : null), v.body);
      var d = v.decl;
      if (d && !d.isMissing) {
        if (P.diff && (P.declMark.get(name) || P.textChange.get(name))) { var hd = h('div'); a.appendChild(h('h2', null, '比較対象との違い')); a.appendChild(hd); declDiff(P, name).then(function (x) { hd.appendChild(x); }); }
        if (v.reading && v.reading.lean) a.appendChild(fold('Lean の標準の表記', function () { return leanView(P, v.reading); }));
        if (d.views && d.views.math && !d.views.math.none && v.reading && v.reading.lines) a.appendChild(fold('数式', function () { return formulaView(P, d); }));
        a.appendChild(fold('技術的な詳細（識別子・公理・依存・完全な形）', function () {
          var w = h('div', { class: 'tech' }, h('dl', { class: 'kv' }, h('dt', null, '内容の識別子'), h('dd', null, h('code', { class: 'small' }, d.digest || '—')),
            h('dt', null, '依存する公理'), h('dd', null, d.axioms && d.axioms.length ? d.axioms.join('、') : 'なし')));
          if (d.usedBy && d.usedBy.length) w.appendChild(h('div', null, h('h5', null, 'この宣言を参照している宣言（' + d.usedBy.length + '）'), h('ul', { class: 'refs' }, d.usedBy.map(function (x) { return h('li', null, termBtn(P, { k: 'decl', name: x }, x, 'code')); }))));
          var cf = fold('完全な形（省略のない項）', function () { return (d.typeForm !== undefined ? Promise.resolve([d.typeForm, d.valueForm]) : forms(P, name)).then(function (f) { return f ? [h('pre', { class: 'lean small' }, f[0]), f[1] != null ? h('pre', { class: 'lean small' }, f[1]) : null] : h('p', { class: 'meta' }, '完全な形は無い。'); }); }, 'sm');
          w.appendChild(cf);
          return w;
        }));
      }
      linker(a);
      return a;
    });
  }
  /* What the author of the specification has to mend of what is shown: at the end of the reference, not on the overview. */
  function authorProblems(P, w) {
    var c = P.cat, probs = [];
    if (c.outline.length) probs.push(h('h3', null, '目的ツリーの構造の問題'), h('ul', null, c.outline.map(function (p) { return h('li', null, [p.kind, p.goal, p.parent, p.target, p.id].filter(Boolean).join(' / ')); })));
    if (c.unlinked && c.unlinked.length && c.goals.length) probs.push(h('h3', null, '目的に結びついていない要件'), h('ul', null, c.unlinked.map(function (k) { var r = P.byKey.get(k.join('\u0000')); return h('li', null, r ? link(reqRoute(P, r), null, r.item.id + ' ' + r.item.title) : k.join(' / ')); })));
    if ((c.descriptionProblems || []).length) probs.push(h('h3', null, '説明の書き方の問題'), h('ul', null, c.descriptionProblems.map(function (d) { return h('li', null, h('code', null, (d.subject || []).filter(Boolean).join(' / ')), ' ', h('span', { lang: 'en', class: 'diag' }, d.text || d.fault)); })));
    if (c.diagnostics.length) probs.push(h('h3', null, '表示できなかったもの'), h('ul', null, c.diagnostics.map(function (d) { return h('li', null, h('span', { lang: 'en', class: 'diag' }, [d.kind, d.what, d.subject, d.name, d.detail].filter(Boolean).join(' / '))); })));
    if (probs.length) w.appendChild(fold('仕様の作成者向け: 表示の問題（' + probs.filter(function (x) { return x.tagName === 'UL'; }).reduce(function (a, u) { return a + u.childNodes.length; }, 0) + ' 件）', function () { return probs; }));
  }
  /* The reference: the vocabulary (with every place it is defined), the symbols, the modules. */
  function refPage(P, sub) {
    var w = h('article', null, h('p', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title || P.id), ' › リファレンス'), h('h1', null, 'リファレンス'),
      h('p', { class: 'meta' }, '読み下し・表・数式の中の言葉や名前は、その場で選べば説明が開く。ここは一覧である。'),
      h('div', { class: 'tabs' }, link(route('p', P.id, 'ref'), !sub ? 'on' : null, '言葉（語彙）'), link(route('p', P.id, 'ref', 'sym'), sub === 'sym' ? 'on' : null, '記号'), link(route('p', P.id, 'ref', 'mod'), sub === 'mod' ? 'on' : null, '定義と定理（モジュール）')));
    if (!sub) {
      if (!P.rd) { w.appendChild(h('p', null, none('このカタログには読み下しの言葉が無い'))); return w; }
      // a word may read the same for several types (an array and a list, an integer and a natural number): each row names
      // its own entry of the vocabulary and its note, so that rows with the same words can be told apart
      var seenWords = {};
      P.rd.phrases.forEach(function (x) { var k = x[1] + '\u0000' + x[4]; seenWords[k] = (seenWords[k] || 0) + 1; });
      var tb = h('table', { class: 'st voc' }, h('tr', null, h('th', null, '言葉'), h('th', null, '言葉の定義'), h('th', null, '先頭の定義'), h('th', null, '書いたのは')));
      P.rd.phrases.forEach(function (x, i) {
        var twin = seenWords[x[1] + '\u0000' + x[4]] > 1;
        tb.appendChild(h('tr', null, h('td', null, termBtn(P, { k: 'phrase', ref: i }, x[1]), x[2] ? h('div', { class: 'meta' }, x[2]) : (twin ? h('div', { class: 'meta' }, '同じ言葉の別の定義がある（型が違う）') : null)),
          h('td', null, h('code', { class: 'small' }, short(x[0]))),
          h('td', null, P.index.has(x[4]) ? termBtn(P, { k: 'decl', name: x[4] }, short(x[4]), 'code') : h('code', null, x[4])), h('td', { class: 'meta' }, x[5] && P.index.has(x[0]) && P.index.get(x[0])[2] !== 2 ? '仕様の作者' : /^Flowtract\./.test(x[0]) || !x[5] ? 'Flowtract' : '依存するパッケージ')));
      });
      w.appendChild(h('h2', null, '言葉（' + P.rd.phrases.length + '）'));
      w.appendChild(h('div', { class: 'scroll' }, tb));
      var wt = h('table', { class: 'st' }, h('tr', null, h('th', null, '論理の言い方'), h('th', null, '説明')));
      P.rd.words.forEach(function (x) { wt.appendChild(h('tr', null, h('td', { class: 'tmpl' }, x[1]), h('td', null, x[2] || none()))); });
      w.appendChild(h('h2', null, '論理の言い方（' + P.rd.words.length + '）'));
      w.appendChild(h('div', { class: 'scroll' }, wt));
      authorProblems(P, w);
      if (P.rd.problems && P.rd.problems.length) w.appendChild(fold('言葉の問題（' + P.rd.problems.length + '）', function () { return h('ul', null, P.rd.problems.map(function (p) { return h('li', null, h('code', null, p[0]), ' ', h('span', { lang: 'en', class: 'diag' }, p[1]), p[2] ? '' : h('span', { class: 'meta' }, '（使われていない）')); })); }));
    } else if (sub === 'sym') {
      var groups = [];
      P.sym.forEach(function (r) { if (groups.indexOf(r.group) < 0) groups.push(r.group); });
      groups.forEach(function (g) {
        w.appendChild(h('h2', null, g));
        var t = h('table', { class: 'st' }, h('tr', null, h('th', null, '記号'), h('th', null, '読み方'), h('th', null, '意味'), h('th', null, 'Lean の表記')));
        P.sym.forEach(function (r) { if (r.group === g) t.appendChild(h('tr', null, h('td', { class: 'sym' }, r.sym), h('td', null, r.read), h('td', null, r.mean), h('td', null, r.lean ? h('code', null, r.lean) : ''))); });
        w.appendChild(h('div', { class: 'scroll' }, t));
      });
    } else {
      P.cat.modules.forEach(function (m, i) {
        w.appendChild(fold(h('span', null, h('code', null, m.name), h('span', { class: 'meta' }, '　宣言 ' + m.written)), function () {
          return load(P.base + 'decl/' + i + '.json').then(function (ds) {
            return h('ul', { class: 'mods' }, ds.map(function (d) { var tt = titleOf(d); return h('li', null, h('span', { class: 'meta' }, kindWord(d.kind) + ' '), link(declRoute(P, d.name), null, tt || d.name), tt ? h('code', { class: 'ln' }, ' ' + short(d.name)) : null, d.about && d.about.mean ? h('div', { class: 'meta' }, d.about.mean) : null); }));
          });
        }, 'sm'));
      });
    }
    return w;
  }
  function helpBody() {
    return [
      h('h3', null, '何が載っているか'),
      h('p', null, '仕様の Lean のコードから Flowtract が機械的に作ったデータを表示する。要件と条件、著者が書いた説明と題名、形式命題の読み下し、構造の表、数式、Lean の表記、そして与えられていれば保存された検証結果。AI は使っていない。'),
      h('h3', null, '読み下しとは'),
      h('p', null, '形式命題から、決まった規則と語彙で作った日本語の文である。生成のたびに、画面に出す文字列と文法だけから論理の構造を読み戻し（その文字列になる構造がちょうど 1 つであることは定理で裏づけられている）、読み戻した構造と語彙の辞書から Lean の項を組み立て直して元の命題と比べる（生成器のプログラムによる照合）。どちらかに通らなければ、その部分は Lean の表記のまま示す。'),
      h('p', null, '照合で分かるのは、どの定義のどの引数の話か、論理がどう入れ子になっているかを取り違えていないことである。語句の日本語や題名が正しいか、人がどう理解するかは、照合では確かめられない。正本は Lean の命題である。'),
      h('h3', null, '著者が書いたもの'),
      h('p', null, '題名、要約、利用シーン、対象外、外部で確認すること、変数と定義の意味と例は、仕様の作者が書いた文である。命題と一致しているかは、機械的には保証されない。題名や説明は検証の判定に影響しない。'),
      h('h3', null, '検証結果'),
      h('p', null, '検証結果は、verify --save-result で保存され、docs --results で渡されたときだけ表示する。カタログを作ったときに現在の検証対象と照合し、一致するときだけ、現在の証明状況として示す。照合は検証のやり直しではない。反例は形式モデルの上で確認されたもので、BigQuery で観測されたデータではない。'),
      h('p', null, '目的ツリーと要件一覧の数は、条件の件数である。条件がすべて証明済みでも、目的や目標が達成されたことは意味しない。「形式化済み」は形式命題があることだけを表し、現在の検証対象についての検証結果は無い。'),
      h('h3', null, '見方と操作'),
      h('ul', null,
        h('li', null, '目的ツリーは、段ごと（「目標まで」など）にも、枝ごとにも開閉できる。要件のページから戻ると、開いた状態と位置が戻る。'),
        h('li', null, '行頭の字下げは論理の入れ子を表す。行の左の三角で、その行の下の入れ子を畳める。'),
        h('li', null, '変数は色と太さで示す。変数を選ぶと、同じ変数（生成器が記録した同じ束縛）の所すべてに印が付き、型と意味が開く。同じ名前でも束縛の違う変数には付かない。'),
        h('li', null, '斜体で下線の英字の名前（x2 など）は、同じ名前の変数を区別するために生成器が作った名前である。'),
        h('li', null, '読み下し、構造の表、数式、Lean の表記は、命題の同じ部分に同じ場所を持つ。どれかに触れると、ほかの表示の同じ部分に印が付く。'),
        h('li', null, '語句・名前・記号を選ぶと、説明が開く（広い画面では右、狭い画面では下）。説明の中から別の定義へ進め、「戻る」で戻れる。Escape で閉じると、元の場所に戻る。'),
        h('li', null, 'キーボード: Tab で表示ごとに移り、矢印キーで部分を移る。Enter で説明を開く。')),
      h('h3', null, 'データ'),
      h('p', null, LIST.projects.map(function (p, i) { return [i ? '、' : '', (p.title || p.id) + (p.revision ? '（版 ' + p.revision + '）' : '')]; })),
      h('p', { class: 'meta' }, 'このページは 1 つの HTML ファイルで、データを圧縮して内蔵し、外部に接続しない。ページに入れたものは、折りたたんだ詳細も含めて、ページを取得できる人がすべて取り出せる。')
    ];
  }

  /* ---------- routing ---------- */
  var turn = 0, lastRoute = null;
  /* The reading position of every page, and what the reader opened on it, are kept in its own history entry, so that Back
   * returns to them (also on a page reached by an address with a condition, whose anchor would otherwise win). Only a
   * drawn page records them. A block is named by its place in the page, counted from the nearest element with an id: the
   * page is built in the same order every time. */
  var drawn = null, scrollTimer = null;
  function blocksOfPage() { return Array.prototype.slice.call(main.querySelectorAll('details, .techb, .fd, .allrows')); }
  /* a block inside a closed one is not seen: it is not recorded, and would not be made again on the way back */
  function isInside(e) { for (var p = e.parentElement; p && p !== main; p = p.parentElement) if (p.tagName === 'DETAILS' && !p.open) return true; return false; }
  /* differs from the first display: a block that is open, a table with all its rows, a line of a reading whose inner lines are folded away */
  function isTurned(e) { return e.tagName === 'DETAILS' ? e.open : e.getAttribute('aria-expanded') === (e.classList.contains('fd') ? 'false' : 'true'); }
  function placeOf(e) {
    var k = '';
    for (; e !== main && !e.id; e = e.parentNode) k = '/' + Array.prototype.indexOf.call(e.parentNode.children, e) + k;
    return (e === main ? '' : e.id) + k;
  }
  function recordPlace() {
    if (drawn !== location.hash) return;
    try { history.replaceState({ y: window.scrollY, h: location.hash, o: blocksOfPage().filter(function (e) { return isTurned(e) && !isInside(e); }).map(placeOf) }, ''); } catch (e) { /* the position is not kept */ }
  }
  function keepPlace() {
    if (scrollTimer) return;
    scrollTimer = setTimeout(function () { scrollTimer = null; recordPlace(); }, 150);
  }
  /* Opens what was open and closes the rest, each block once, while the page fills; then the position is right. It ends
   * at once when the reader scrolls, types or presses: the page is theirs. */
  var HANDS = ['wheel', 'touchmove', 'keydown', 'mousedown'];
  function returnTo(ready, y, open, still, done) {
    var seen = new Set(), rounds = 0, height = -1, taken = false;
    function take() { taken = true; }
    function end(finished) { HANDS.forEach(function (t) { window.removeEventListener(t, take, true); }); if (finished) done(); }
    HANDS.forEach(function (t) { window.addEventListener(t, take, { capture: true, passive: true }); });
    function step() {
      if (!still()) { end(false); return; }
      if (taken) { end(true); return; }
      var left = new Set(open), waiting = !!main.querySelector('.loading');
      blocksOfPage().forEach(function (e) {
        var want = left.delete(placeOf(e));
        if (!seen.has(e) && isTurned(e) !== want) { if (e.tagName === 'DETAILS') e.open = want; else e.click(); }
        seen.add(e);
        if (want && e.tagName === 'DETAILS' && e.children.length < 2) waiting = true;
      });
      var now = main.scrollHeight;
      window.scrollTo(0, y);
      if (!waiting && !left.size && now === height || ++rounds > 100) { end(true); return; }
      height = now; setTimeout(step, 30);
    }
    // the reader may take the page while its readings are still being drawn
    ready.then(step, step);
  }
  window.addEventListener('scroll', keepPlace);
  document.addEventListener('toggle', keepPlace, true);
  // before a link leads away, whatever was opened last
  document.addEventListener('click', function (ev) { if (ev.target.closest && ev.target.closest('a')) recordPlace(); }, true);
  function show() {
    drawn = null;
    var leftY = window.scrollY;
    var back = history.state && history.state.h === location.hash && typeof history.state.y === 'number' ? history.state.y : null, kept = back != null ? history.state.o : null;
    var my = ++turn, raw = location.hash.replace(/^#\/?/, ''), q = '', qi = raw.indexOf('?');
    if (qi >= 0) { q = raw.slice(qi + 1); raw = raw.slice(0, qi); }
    var parts = raw === '' ? [] : raw.split('/').map(function (x) { try { return decodeURIComponent(x); } catch (e) { return ''; } });
    if (panel && panel.isOpen()) panel.hide();
    // leaving the overview keeps its scroll position for the way back
    if (lastRoute && lastRoute.home && projects[lastRoute.home]) projects[lastRoute.home].then(function (P) { stateOf(P).y = leftY; saveState(P); });
    lastRoute = null;
    if (parts[0] === 'selftest') { if (parts[1] === 'side') sideTest(); else selftest(); return; }
    if (parts[0] !== 'p' || !parts[1] || !/^[a-z0-9-]+$/.test(parts[1])) {
      sideFor(null); main.textContent = ''; main.appendChild(parts.length ? h('p', { class: 'warn' }, 'このアドレスに当たるページは無い。') : homePage()); window.scrollTo(0, 0); return;
    }
    main.textContent = ''; main.appendChild(h('p', { class: 'meta wait' }, '読み込み中…'));
    openProject(parts[1]).then(function (P) {
      if (my !== turn) return;
      var v = parts[2], n = parts.length, page = null, here = null, cur = null, y = 0, cond = null;
      document.title = (P.cat.project.title || P.id) + ' — Flowtract';
      if (n === 2) {
        here = 'home'; page = projectPage(P); lastRoute = { home: P.id }; y = stateOf(P).y;
        var g = /^g=(.*)$/.exec(q), tq = /^t=(.*)$/.exec(q), sq = /^s=([a-z]+)$/.exec(q);
        if (sq) { page.sfocus = sq[1]; y = -1; }
        if (tq) { page.tfocus = decodeURIComponent(tq[1]); y = -1; }
        if (g) { var gid = decodeURIComponent(g[1]); goalPath(P, gid).forEach(function (x) { stateOf(P).open.add('g:' + x.id); }); page = projectPage(P); y = -1; page.gfocus = gid; }
      }
      else if (v === 'reqs' && n === 3) { here = 'reqs'; page = reqsPage(P); }
      else if (v === 'req' && (n === 4 || n === 5)) {
        // a requirement named by its identifier (a stable address); several requirements with that identifier are listed
        var found = P.cat.requirements.filter(function (q0) { return q0.item.id === parts[3]; });
        if (found.length === 1) { cur = found[0].n; here = 'req'; cond = parts[4] && /^[0-9]+$/.test(parts[4]) ? Number(parts[4]) : null; page = reqPage(P, found[0], cond, kept); }
        else if (found.length > 1) page = h('article', null, h('h1', null, parts[3]), h('p', null, 'この識別子の要件は複数ある（検証対象が違う）。'), h('ul', null, found.map(function (q0) { return h('li', null, link(reqRoute(P, q0), null, (q0.item.target || '対象なし') + ' — ' + q0.item.title)); })));
      }
      else if (v === 'r' && (n === 4 || n === 5)) {
        var r = P.cat.requirements[Number(parts[3])];
        if (r && String(Number(parts[3])) === parts[3]) {
          cur = r.n; here = 'req';
          if (parts[4] === 'diff' && P.diff) page = h('article', null, h('p', { class: 'crumb' }, link(reqRoute(P, r), null, r.item.id + ' ' + r.item.title), ' › 差分'), h('h1', null, h('span', { class: 'rid' }, r.item.id), r.item.title), reqDiff(P, r));
          else { cond = parts[4] && /^[0-9]+$/.test(parts[4]) ? Number(parts[4]) : null; page = reqPage(P, r, cond, kept); }
        }
      }
      else if (v === 'diff' && n === 3 && P.diff) { here = 'diff'; page = diffPage(P); }
      else if (v === 'ref' && (n === 3 || n === 4)) { here = 'ref'; page = refPage(P, parts[3]); }
      else if (v === 'd' && n === 4) { here = 'ref'; page = declPage(P, parts[3]); }
      sideFor(P, here, cur);
      Promise.resolve(page).then(function (pg) {
        if (my !== turn) return;
        main.textContent = '';
        main.appendChild(pg || h('p', { class: 'warn' }, 'このアドレスに当たるページは無い。'));
        if (back != null) {
          // coming back to a page seen before: what was open on it and its reading position, after its readings are drawn
          returnTo(Promise.resolve(pg && pg.ready), back, kept || [], function () { return my === turn; }, function () { drawn = location.hash; recordPlace(); });
          main.focus({ preventScroll: true });
          return;
        }
        Promise.resolve(pg && pg.ready).then(function () { if (my === turn) drawn = location.hash; });
        if (cond == null) {
          if (pg && pg.sfocus && document.getElementById(pg.sfocus)) document.getElementById(pg.sfocus).scrollIntoView();
          else if (pg && pg.tfocus) { var te = Array.prototype.filter.call(main.querySelectorAll('[data-t]'), function (e) { return e.getAttribute('data-t') === pg.tfocus; })[0]; if (te) te.scrollIntoView(); }
          else if (pg && pg.gfocus) { var e = main.querySelector('[data-k="g:' + pg.gfocus + '"]'); if (e) (e.querySelector('summary') || e).scrollIntoView({ block: 'center' }); } // its row: an open branch can be taller than the window
          else window.scrollTo(0, y > 0 ? y : 0);
          if (y > 0) requestAnimationFrame(function () { window.scrollTo(0, y); });
          main.focus({ preventScroll: true });
        }
      });
    }, function (e) { if (my === turn) { main.textContent = ''; main.appendChild(h('p', { class: 'warn' }, 'プロジェクト ' + parts[1] + ' を読み込めない: ' + String(e && e.message || e))); } });
  }

  /* ---------- self-check: every reading drawn as the page draws it, compared with `lines` ----------
   * Run at #/selftest by scripts/check_viewer.py in a real browser engine. It compares text, not meaning. */
  function expectLine(ln) { return ln[0] + ln.slice(1).map(function (s) { return s[0]; }).join(''); }
  function rendered(e) { return e.innerText.replace(/\n/g, ''); }
  function sameText(e, want, where, bad) {
    if (!e) { bad.push(where + ': not drawn'); return; }
    if (e.textContent !== want) bad.push(where + ': text');
    else if (rendered(e) !== want) bad.push(where + ': rendered text');
  }
  function checkRows(box, R, where, bad) {
    var tech = box && box.querySelector('.techb[aria-expanded="false"]'); if (tech) tech.click();
    var rows = box ? box.querySelectorAll('.rl') : [];
    if (rows.length !== R.lines.length) bad.push(where + ': ' + rows.length + ' lines drawn, ' + R.lines.length + ' given');
    R.lines.forEach(function (ln, i) { sameText(rows[i], expectLine(ln), where + ': line ' + i, bad); });
  }
  function cellWant(R, c) {
    return c.length === 3 ? R.lines[c[0]].slice(1).filter(function (s) { return within(R, s[1], c[2]); }).map(function (s) { return s[0]; }).join('')
      : R.lines.slice(c[0], c[1] + 1).map(expectLine).join('');
  }
  function checkReading(P, R, where, bad, stage, result) {
    var box = readingView(P, R, null, function () {});
    stage.textContent = ''; stage.appendChild(box);
    checkRows(box, R, where, bad);
    Array.prototype.forEach.call(box.querySelectorAll('.sg.k-field, .sg.k-const'), function (e) {
      var nd = R.nodes[Number(e.getAttribute('data-n'))], want = nd[1] === 'const' || bareSet(R).has(nd[3] || '');
      if (e.classList.contains('code') !== want) bad.push(where + ': face of node ' + e.getAttribute('data-n'));
    });
    // variables: every part of the same binder carries the same mark, and no part of another binder
    Array.prototype.forEach.call(box.querySelectorAll('[data-vr]'), function (e) {
      var nd = R.nodes[Number(e.getAttribute('data-n'))];
      if (String(nd[3]) !== e.getAttribute('data-vr')) bad.push(where + ': variable mark of node ' + e.getAttribute('data-n'));
      result.varParts++;
    });
    var tw = structTable(P, R, null); stage.appendChild(tw);
    var tables = tw.querySelectorAll('table'), k = 0;
    if (R.table) {
      var cells = tables[k++].querySelectorAll('td'), n = 0;
      R.table.forEach(function (row) { row[1].forEach(function (c) { sameText(cells[n], cellWant(R, c), where + ': table cell ' + n, bad); n++; }); });
    }
    if (R.fields) {
      var ft = tables[k++], fc = ft ? ft.querySelectorAll('td') : [];
      R.fields.rows.forEach(function (r, n) { sameText(fc[n], cellWant(R, [r[2], r[3]]), where + ': fields cell ' + n, bad); });
      var at = lineOfSubtree(R, R.fields.subject);
      if (at >= 0) sameText(ft && ft.querySelector('caption'), cellWant(R, [at, at, R.fields.subject]), where + ': fields subject', bad);
    }
    if (R.unread && R.unread.length) {
      var u = unreadList(P, R); stage.appendChild(u);
      R.unread.forEach(function (x, n) { var c = u.querySelectorAll('li code')[n]; sameText(c, x[1], where + ': unread ' + n, bad); });
    }
    if (R.lean) {
      // a block of preformatted text: its line breaks are characters, compared as they are
      var lv = leanView(P, R), lw = R.lean.map(function (s) { return s[0]; }).join(''); stage.appendChild(lv);
      if (lv.textContent !== lw) bad.push(where + ': lean text'); else if (lv.innerText.replace(/\n$/, '') !== lw.replace(/\n$/, '')) bad.push(where + ': lean rendered text');
    }
    return R.lines.length;
  }
  /* The states and counts drawn on the page against the data: every drawn state names what it is about (data-of), and its
   * state (data-st) must be the one the data gives — a present state only from a saved result about the present object, a
   * record (data-rec) only from one that is not — and its words or icon must say it; every count (data-cnt) must be drawn
   * with the numbers of the data. */
  function stateTables(P) {
    var present = new Map(), recorded = new Map(), cnt = new Map();
    function drawnCounts(b) { return MARKS.filter(function (k) { return b[k]; }).map(function (k) { return ICON[k] + b[k]; }).join(''); }
    P.cat.conditionCounts.goals.forEach(function (x) { cnt.set('g|' + x[0], drawnCounts(x[1])); });
    ((P.status && P.status.goals) || []).forEach(function (g) { cnt.set('g|' + g.id, drawnCounts(g.breakdown)); });
    P.cat.requirements.forEach(function (r) {
      var b = P.cat.conditionCounts.requirements[r.n];
      ((P.status && P.status.targets) || []).forEach(function (t) { if (t.correspondence === 'corresponds') (t.requirements || []).forEach(function (s) { if (s.key[0] === r.item.target && s.key[1] === r.item.id) b = s.breakdown; }); });
      cnt.set('q|' + r.n, drawnCounts(b));
    });
    ((P.status && P.status.targets) || []).forEach(function (t) {
      var m = t.correspondence === 'corresponds' ? present : recorded, reqs = t.correspondence === 'corresponds' ? t.requirements : t.recorded && t.recorded.requirements;
      (reqs || []).forEach(function (r) {
        var tg = r.key[0], id = r.key[1];
        m.set(['r', tg, id].join('|'), r.status);
        (r.conditions || []).forEach(function (c) {
          m.set(['c', tg, id, c.index].join('|'), c.status);
          (c.propositions || []).forEach(function (q) { m.set(['p', tg, id, c.index, q.position].join('|'), q.status); });
        });
      });
      present.set('e|' + t.target, t.headline);
      if (t.breakdown) cnt.set('t|' + t.target, String(t.breakdown.proved));
    });
    return { present: present, recorded: recorded, counts: cnt };
  }
  function checkStates(P, root, where, bad, result) {
    var T = stateTables(P), seen = new Set();
    Array.prototype.forEach.call(root.querySelectorAll('[data-of]'), function (e) {
      var of = e.getAttribute('data-of'), st = e.getAttribute('data-st'), rec = e.getAttribute('data-rec') === '1';
      var want = (rec ? T.recorded : T.present).get(of), text = e.textContent;
      result.states++;
      if (want === undefined) { bad.push(where + ': a state drawn for ' + of + (rec ? ' (record)' : '') + ' that the data does not give'); return; }
      if (want !== st) bad.push(where + ': ' + of + ' drawn as ' + st + ', the data gives ' + want);
      var word = of.charAt(0) === 'e' ? P.targetStatus.get(of.slice(2)).headlineJa : e.classList.contains('gl') ? ICON[want] : WORD[want];
      if (text.indexOf(word) < 0) bad.push(where + ': ' + of + ' does not say ' + word);
      if (rec !== (text.indexOf('保存時の記録') >= 0)) bad.push(where + ': ' + of + (rec ? ' a record not marked as one' : ' a present state marked as a record'));
      if (!rec) seen.add(of);
    });
    Array.prototype.forEach.call(root.querySelectorAll('[data-cnt]'), function (e) {
      var of = e.getAttribute('data-cnt'), want = T.counts.get(of); result.counts++;
      if (want !== e.textContent) bad.push(where + ': count ' + of + ' drawn as ' + e.textContent + ', the data gives ' + want);
      seen.add(of);
    });
    // a mark drawn like a state says what it is about; an untagged one may only be the fact that a condition has a
    // proposition or not (data-fact) or the mark of an old saved result, and neither carries the words of a proof
    Array.prototype.forEach.call(root.querySelectorAll('.stv, .gl'), function (e) {
      if (e.hasAttribute('data-of')) return;
      result.states++;
      var text = e.textContent;
      if (!e.hasAttribute('data-fact') && !e.classList.contains('stale')) bad.push(where + ': a state drawn without saying what it is about: ' + text);
      else if (['proved', 'notProved', 'counterexample'].some(function (k) { return text.indexOf(WORD[k]) >= 0 || text.indexOf(ICON[k]) >= 0; })) bad.push(where + ': a fact or a mark drawn with the words of a state of proof: ' + text);
    });
    return seen;
  }
  /* What must stand on the overview and on a requirement page: the facts to confirm of the environment, what the author
   * wrote about a requirement as a whole, the SQL beside a counterexample. Compared with the data by text. */
  function hasText(e, t) { return !!e && e.textContent.replace(/[\s`]+/g, '').indexOf(String(t).replace(/[\s`]+/g, '')) >= 0; }
  function checkModel(P, ov, where, bad, result) {
    P.results.forEach(function (sr, k) {
      var ts = P.targetStatus.get(sr.target), box = ov.querySelector('#mc' + k), ms = ts.modelConditions;
      if (!isPresent(ts)) { if (box) bad.push(where + ': the environment is asked about for a result that is not present'); return; }
      var all = (resOf(sr).outsidePremises || []).filter(function (p) { return p.kind !== 'inputSchema'; }), src = ms.reduce(function (a, m) { return a.concat(m.sources); }, []);
      all.forEach(function (p) { if (src.indexOf(textOf(p)) < 0) bad.push(where + ': an outside premise is in no item: ' + textOf(p).slice(0, 60)); });
      if (!ms.length) return;
      if (!box) { bad.push(where + ': the facts to confirm of the environment are not drawn'); return; }
      var row = box.closest('dl.sum');
      ms.forEach(function (m) { result.facts++; if (!hasText(box, m.known ? m.textJa : m.name) || !hasText(row, m.name)) bad.push(where + ': not told to confirm: ' + m.name); });
    });
  }
  function checkItemText(P, r, pg, where, bad, result) {
    (r.item.description || []).forEach(function (s) {
      var e = Array.prototype.filter.call(pg.querySelectorAll('.bounds [data-role], .bounds .summary'), function (x) { return (x.getAttribute('data-role') || '').split(' ').indexOf(s.role) >= 0; })[0];
      result.texts++;
      (s.blocks || []).forEach(function (b) { [].concat(b[1]).forEach(function (t) { if (!hasText(e, t)) bad.push(where + ': not drawn of ' + s.role + ': ' + String(t).slice(0, 60)); }); });
    });
  }
  function checkSql(P, r, pg, where, bad, result) {
    var sr = r.item.target ? resultFor(P, r.item.target) : null, ts = P.targetStatus.get(r.item.target);
    if (!sr || !isPresent(ts)) return;
    var n = (resOf(sr).counterexamples || []).filter(function (c) { return c.requirement === r.item.id; }).length, bs = pg.querySelectorAll('.cxb');
    if (bs.length !== n) bad.push(where + ': ' + bs.length + ' counterexamples drawn, the result has ' + n);
    Array.prototype.forEach.call(bs, function (b) {
      (resOf(sr).implementation.closure || []).forEach(function (c) {
        if (!(c.sql || []).length) return;
        result.sql++;
        var e = Array.prototype.filter.call(b.querySelectorAll('[data-sql]'), function (x) { return x.getAttribute('data-sql') === c.node; })[0], pre = e && e.querySelector('pre');
        if (!pre || pre.textContent.trim() !== c.sql.join('\n').trim()) bad.push(where + ': the SQL of ' + c.node + ' is not drawn beside the counterexample');
      });
    });
  }
  /* The difference: every requirement Lean lists stands there once, in its group, with every kind of change that matters
   * for the guarantee named; what concerns only the text stands only in the fold for it. */
  function checkDiff(P, e, where, bad, result) {
    var df = P.diff.diff, want = new Map(), drawn = new Map();
    df.added.forEach(function (x) { want.set(keyOf(x.item), 'added'); }); df.removed.forEach(function (x) { if (!want.has(keyOf(x.item))) want.set(keyOf(x.item), 'removed'); });
    df.review.forEach(function (x) { want.set(x.key.join('\u0000'), GROUPMARK[x.group]); });
    var tf = e.querySelector('[data-texts]');
    Array.prototype.forEach.call(e.querySelectorAll('[data-rq]'), function (li) {
      var v = li.getAttribute('data-rq'), m = v.slice(0, v.indexOf('|')), k = v.slice(v.indexOf('|') + 1); result.differences++;
      if (drawn.has(k) && !(m === 'removed' || m === 'added')) bad.push(where + ': listed twice: ' + k.replace(/\u0000/g, ' '));
      drawn.set(k, m);
      if ((m === 'text') !== !!(tf && tf.contains(li))) bad.push(where + ': in the wrong part: ' + k.replace(/\u0000/g, ' '));
      if (m === 'changed') substanceOf(P, k).forEach(function (s) { if (!li.querySelector('[data-sub="' + s + '"]')) bad.push(where + ': not named: ' + s + ' of ' + k.replace(/\u0000/g, ' ')); });
    });
    want.forEach(function (m, k) { if (drawn.get(k) !== m && !(df.removed.length && drawn.has(k) && (m === 'added' || m === 'removed'))) bad.push(where + ': ' + k.replace(/\u0000/g, ' ') + ' is listed as ' + drawn.get(k) + ', the data gives ' + m); });
  }
  function waitLoaded(e) {
    return new Promise(function (ok) { setTimeout(ok, 0); }).then(function wait() {
      if (e.querySelector('.loading')) return new Promise(function (ok) { setTimeout(ok, 5); }).then(wait);
    });
  }
  /* On a page that begins with the list of conditions, every condition is closed, and its text and what narrows it are
   * outside of what is closed. */
  function checkClosed(P, r, root, where, bad, result) {
    var many = r.item.parts.length > MANY; if (root.querySelectorAll('details.cbody').length !== (many ? r.item.parts.length : 0)) bad.push(where + ': the conditions are not drawn as a list');
    if (!many) return;
    r.item.parts.forEach(function (c, i) {
      var sec = root.querySelector('#c' + (i + 1)), d = sec.querySelector('details.cbody'), copy = sec.cloneNode(true), at = where + ' condition ' + (i + 1); result.listedConditions++;
      if (d.open) bad.push(at + ': open at first');
      var b = copy.querySelector('details.cbody'); while (b.childNodes.length > 1) b.removeChild(b.lastChild);
      if (!hasText(copy, c.title)) bad.push(at + ': its text is not in the list');
      (c.description || []).forEach(function (s) { if ((s.role === 'outOfScope' || s.role === 'limits') && !copy.querySelector('[data-role="' + s.role + '"]')) bad.push(at + ': ' + s.role + ' is only seen when opened'); });
      (c.propositions || []).forEach(function (q) { if ((q.assumptions || []).length && !copy.querySelector('.narrow.own')) bad.push(at + ': its premises are only seen when opened'); });
    });
  }
  function selftest() {
    main.textContent = '';
    var out = h('pre', { id: 'selftest' }, 'running'), stage = h('div', { class: 'stage' });
    main.appendChild(out); main.appendChild(stage);
    var result = { readings: 0, lines: 0, none: 0, part: 0, pages: 0, pageReadings: 0, listed: 0, panels: 0, varParts: 0, overviews: 0, states: 0, counts: 0, facts: 0, texts: 0, sql: 0, listedConditions: 0, differences: 0, mismatches: [] };
    var bad = result.mismatches, chain = Promise.resolve();
    LIST.projects.forEach(function (p) {
      chain = chain.then(function () { return openProject(p.id); }).then(function (P) {
        var mods = Object.keys(embedded).filter(function (k) { return k.indexOf(P.base + 'reading/') === 0; }).sort();
        return mods.reduce(function (acc, path) {
          return acc.then(function () { return load(path); }).then(function (m) {
            Object.keys(m).sort().forEach(function (name) {
              var R = m[name]; result.readings++;
              if (R.extent === 'none') { result.none++; return; }
              if (R.extent === 'part') result.part++;
              result.lines += checkReading(P, R, p.id + ' ' + name, bad, stage, result);
            });
          });
        }, Promise.resolve()).then(function () {
          stage.textContent = '';
          // the overview with every node of the tree opened, the list, the difference, the reference
          var ov = projectPage(P); stage.appendChild(ov); result.overviews++;
          Array.prototype.forEach.call(ov.querySelectorAll('.tbar .pbtn'), function (b, i, all) { if (i === all.length - 2) b.click(); });
          Array.prototype.forEach.call(ov.querySelectorAll('.otr details'), function (d) { d.open = true; });
          return waitLoaded(ov).then(function () { checkModel(P, ov, p.id + ' overview', bad, result); return ov; });
        }).then(function (ov) {
          var inTree = checkStates(P, ov, p.id + ' overview', bad, result);
          // every purpose, goal and means with conditions below it carries its count
          stateTables(P).counts.forEach(function (v, k) { if (k.charAt(0) === 'g' && v !== '' && !inTree.has(k)) bad.push(p.id + ' overview: the count of ' + k + ' is not drawn'); });
          // every present state of a requirement is drawn in the side bar, and the count of its conditions in the list
          var rl = reqsPage(P); stage.appendChild(rl);
          var T = stateTables(P), inList = checkStates(P, rl, p.id + ' list', bad, result);
          sideFor(P, 'reqs', null); var inSide = checkStates(P, side, p.id + ' side', bad, result);
          T.present.forEach(function (v, k) { if (k.charAt(0) === 'r' && !inSide.has(k)) bad.push(p.id + ' side: the state of ' + k + ' is not drawn'); });
          T.counts.forEach(function (v, k) { if (k.charAt(0) === 'q' && v !== '' && !inList.has(k)) bad.push(p.id + ' list: the count of ' + k + ' is not drawn'); });
          var dp = P.diff ? diffPage(P) : null; if (dp) { stage.appendChild(dp); Array.prototype.forEach.call(dp.querySelectorAll('details'), function (d) { d.open = true; }); }
          stage.appendChild(refPage(P)); stage.appendChild(refPage(P, 'sym'));
          return dp ? waitLoaded(dp).then(function () { return new Promise(function (ok) { setTimeout(ok, 20); }); }).then(function () { checkDiff(P, dp, p.id + ' difference', bad, result); }) : null;
        }).then(function () {
          stage.textContent = '';
          return P.cat.requirements.reduce(function (acc, r) {
            return acc.then(function () {
              var pg = reqPage(P, r, null), holder = h('div'); holder.appendChild(pg); main.appendChild(holder);
              result.pages++;
              checkClosed(P, r, holder, p.id + ' page ' + r.n, bad, result);
              Array.prototype.forEach.call(holder.querySelectorAll('details'), function (d) { d.open = true; });
              return waitLoaded(holder).then(function () {
                Array.prototype.forEach.call(holder.querySelectorAll('details'), function (d) { d.open = true; });
                return waitLoaded(holder);
              }).then(function () {
                var want = 0, avail = {}, direct = {};
                r.statements.forEach(function (x) { avail[x.digest] = x.available && x.name; });
                r.item.parts.forEach(function (c) { c.statements.forEach(function (dg) { direct[dg] = 1; if (avail[dg]) want++; }); });
                r.statements.forEach(function (x) { if (!direct[x.digest] && avail[x.digest]) want++; });
                checkStates(P, holder, p.id + ' page ' + r.n, bad, result);
                checkItemText(P, r, holder, p.id + ' page ' + r.n, bad, result); checkSql(P, r, holder, p.id + ' page ' + r.n, bad, result);
                var props = holder.querySelectorAll('.prop:not(.dprop)');
                if (props.length !== want) bad.push(p.id + ' page ' + r.n + ': ' + props.length + ' propositions drawn, ' + want + ' listed');
                result.listed += want;
                var jobs = Array.prototype.map.call(props, function (pr) {
                  var nm = pr.getAttribute('data-prop'), rd = pr.querySelector('.rd');
                  return (pr.hasAttribute('data-run') ? Promise.resolve(P.runs.get(pr.getAttribute('data-run'))) : readingOf(P, nm)).then(function (R) {
                    if (!R || !R.lines) { if (rd) bad.push(p.id + ' page ' + r.n + ' ' + nm + ': a reading drawn without data'); return; }
                    result.pageReadings++;
                    checkRows(rd, R, p.id + ' page ' + r.n + ' ' + nm, bad);
                  });
                });
                if (P.diff && P.mark.get(keyOf(r.item))) stage.appendChild(reqDiff(P, r));
                return Promise.all(jobs).then(function () { main.removeChild(holder); stage.textContent = ''; });
              });
            });
          }, Promise.resolve());
        }).then(function () {
          var names = [];
          P.cat.requirements.forEach(function (r) { r.statements.forEach(function (x) { if (x.available && x.name && names.indexOf(x.name) < 0) names.push(x.name); }); });
          return names.reduce(function (acc, nm) {
            return acc.then(function () { return Promise.all([readingOf(P, nm), termView(P, { k: 'decl', name: nm })]); }).then(function (xs) {
              var R = xs[0], v = xs[1], box = h('div', { class: 'pbody' }); add(box, v.body); stage.textContent = ''; stage.appendChild(box);
              result.panels++;
              if (R && R.lines) checkRows(box.querySelector('.rd'), R, p.id + ' panel ' + nm, bad);
            });
          }, Promise.resolve());
        });
      });
    });
    chain.then(function () { stage.textContent = ''; out.textContent = JSON.stringify(result); document.title = 'selftest done'; },
      function (e) { result.error = String(e && e.stack || e); out.textContent = JSON.stringify(result); document.title = 'selftest done'; });
  }

  /* The self-check of the navigation, in a wide and in a narrow window (scripts/check_viewer.py): the edge is operated by
   * events as a reader would, and what is compared is what is laid out, not the value that was set. */
  function sideTest() {
    var out = h('pre', { id: 'selftest' }, 'running'), result = { width: window.innerWidth, narrow: window.innerWidth <= 860, checks: 0, mismatches: [] };
    document.body.appendChild(out);
    var P = LIST.projects[0];
    function ok(c, what) { result.checks++; if (!c) result.mismatches.push(what + ' (navigation ' + wide() + ' px of ' + window.innerWidth + ')'); }
    function wide() { return Math.round(side.getBoundingClientRect().width); }
    function near(a, b) { return Math.abs(a - b) <= 1; }
    function stored() { return window.localStorage.getItem(SIDE.key); }
    function go(hash) {
      location.hash = hash;
      return new Promise(function (done, no) {
        var n = 0; (function look() { if (drawn === '#' + hash.replace(/^#/, '') && !main.querySelector('.wait')) done(); else if (++n > 600) no(new Error('the page ' + hash + ' was not drawn')); else setTimeout(look, 50); })();
      });
    }
    function pull(to) {
      var b = grip.getBoundingClientRect(), x = b.left + b.width / 2, y = b.top + 100;
      function ev(t, cx) { grip.dispatchEvent(new PointerEvent(t, { bubbles: true, cancelable: true, pointerId: 1, button: 0, buttons: t === 'pointerup' ? 0 : 1, clientX: cx, clientY: y })); }
      ev('pointerdown', x); ev('pointermove', (x + to) / 2); ev('pointermove', to); ev('pointerup', to);
    }
    function key(k) { grip.dispatchEvent(new KeyboardEvent('keydown', { key: k, bubbles: true, cancelable: true })); }
    function fits(what) {
      ok(document.documentElement.scrollWidth <= window.innerWidth, what + ': the page is wider than the window');
      if (!result.narrow) {
        var g = grip.getBoundingClientRect(), s = side.getBoundingClientRect();
        ok(near(g.left + g.width / 2, s.right), what + ': the edge to pull is not at the side of the navigation');
        ok(near(main.getBoundingClientRect().left, s.right), what + ': the document does not begin beside the navigation');
        ok(document.elementFromPoint(g.left + g.width / 2, g.top + 100) === grip, what + ': the edge to pull is covered');
      }
    }
    var wideRun = function () {
      ok(getComputedStyle(grip).display !== 'none' && grip.tabIndex === 0 && grip.getAttribute('role') === 'separator', 'the edge to pull is shown and can be reached with the keyboard');
      ok(wide() === SIDE.usual, 'the usual width at the first visit'); fits('first');
      pull(SIDE.usual + 60); ok(near(wide(), SIDE.usual + 60), 'pulled to the right by 60'); fits('pulled');
      ok(stored() === String(wide()), 'the width is kept');
      var w = wide(); key('ArrowLeft'); ok(near(wide(), w - SIDE.step), 'one key press to the left'); key('ArrowRight'); ok(near(wide(), w), 'one key press back');
      ok(Number(grip.getAttribute('aria-valuenow')) === wide(), 'the width said to assistive technology');
      pull(window.innerWidth - 5); ok(wide() <= SIDE.most && wide() <= window.innerWidth * 0.4 + 1 && wide() > w, 'pulled as far as it goes'); fits('widest');
      pull(2); ok(wide() === SIDE.least, 'pushed together as far as it goes'); fits('least');
      pull(320); ok(near(wide(), 320), 'pulled to 320');
      var kept = stored();
      return go(route('p', P.id, 'reqs')).then(function () { ok(near(wide(), 320), 'another screen: the width stays'); fits('list'); return go(route('p', P.id, 'r', '0')); }).then(function () {
        var c = side.querySelector('a.cur');
        ok(near(wide(), 320) && c && c.getAttribute('href') === route('p', P.id, 'r', '0'), 'a requirement: the width and the selected requirement');
        pull(340); ok(near(wide(), 340) && location.hash === route('p', P.id, 'r', '0') && side.querySelector('a.cur') === c && c.isConnected, 'a change of the width leaves the screen and the selection');
        document.documentElement.style.removeProperty('--side'); restoreSide(); ok(near(wide(), 340) && stored() !== kept, 'the kept width at the next visit');
        window.localStorage.setItem(SIDE.key, '640'); restoreSide(); var b = grip.getBoundingClientRect();
        ['pointerdown', 'pointerup'].forEach(function (t) { grip.dispatchEvent(new PointerEvent(t, { bubbles: true, pointerId: 1, button: 0, clientX: b.left + 4, clientY: b.top + 100 })); });
        ok(stored() === '640', 'pressing the edge without moving it leaves the kept width');
        window.localStorage.setItem(SIDE.key, '9x'); restoreSide(); ok(wide() === SIDE.usual, 'a kept value that is no width is not used');
      });
    };
    var narrowRun = function () {
      window.localStorage.setItem(SIDE.key, '600'); restoreSide();
      ok(getComputedStyle(grip).display === 'none' && getComputedStyle(side).display === 'none', 'a narrow window shows neither the navigation nor its edge');
      ok(near(main.getBoundingClientRect().width, document.documentElement.clientWidth), 'the document has the whole width'); fits('narrow');
      drawerBtn.click(); ok(wide() > 0 && wide() <= window.innerWidth * 0.88 + 1 && drawerBtn.getAttribute('aria-expanded') === 'true', 'the drawer opens inside the window'); fits('drawer');
      var a = side.querySelector('ul.rq a'); ok(!!a, 'the drawer lists the requirements'); if (a) a.click();
      ok(getComputedStyle(side).display === 'none', 'choosing a requirement closes the drawer');
    };
    go(route('p', P.id)).then(function () { return result.narrow ? narrowRun() : wideRun(); }).then(null, function (e) { result.error = String(e && e.stack || e); }).then(function () {
      try { window.localStorage.removeItem(SIDE.key); } catch (e) { /* nothing was kept */ }
      out.textContent = JSON.stringify(result); document.title = 'selftest done';
    });
  }

  /* ---------- start ---------- */
  load('projects.json', true).then(function (l) {
    LIST = l; frame();
    window.addEventListener('hashchange', show);
    show();
  }, function (e) { document.getElementById('app').textContent = String(e && e.message || e); });
})();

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
  /* A general explanation behind an information mark: closed until asked for. Problems of the
   * item itself are never put here; they are shown where they are. */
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
  function headI(tag, attrs, title, body) { var i = info(body); return [h(tag, attrs, h('span', null, title), ' ', i.btn), i.box]; }
  function ps() { return Array.prototype.map.call(arguments, function (t) { return h('p', null, t); }); }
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
        // the counts of a goal cover the states of corresponding results only (a theorem of Flowtract.Verify.Status)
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
    if (!e || e[2] !== 0 || !P.rd) return Promise.resolve(null);
    return load(P.base + 'reading/' + e[1] + '.json').then(function (m) { return m && Object.prototype.hasOwnProperty.call(m, name) ? m[name] : null; });
  }
  /* The title an author gave a declaration (`title` of the declaration's data), shown as the heading;
   * the Lean name is shown beside it. Without a title the Lean name is the heading, marked as such. */
  function titleOf(d) { return d && typeof d.title === 'string' && d.title !== '' ? d.title : null; }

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
  /* The words for the states that arrive as data. Which state applies is decided in Lean. */
  var VERDICT = { proved: '証明済み', notProved: '未証明', counterexample: '反例あり' };
  var REQSTATE = { proved: '証明済み', provedWithUnformalized: '証明済み・未形式化あり', notProved: '未証明', counterexample: '反例あり', unformalized: '未形式化' };
  var STCLS = { proved: 'ok', provedWithUnformalized: 'pu', notProved: 'ng', counterexample: 'ng', unformalized: 'un' };
  /* a mark that does not depend on colour, for the compact places (the side bar) */
  var GLYPH = { proved: '✓', provedWithUnformalized: '✓−', notProved: '？', counterexample: '✗', unformalized: '−' };
  var CORR = { corresponds: '保存された結果は、ドキュメント生成時の対象と一致', needsReverification: '保存された結果は、いまの対象と一致しない（再検証が必要）', cannotBeConfirmed: '保存された結果が、いまの対象と一致するか確認できない' };
  function stateSpan(word, cls) { return h('span', { class: 'stv ' + (cls || '') }, word); }
  function verdictSpan(v) { return v == null ? null : stateSpan(VERDICT[v] || v, v === 'proved' ? 'ok' : 'ng'); }
  /* A fact that is not a state of proof (whether a condition has propositions): drawn like a state, it says so
   * (data-fact), and the self-check refuses one that carries the words of a state of proof. */
  function factSpan(word, cls) { var e = stateSpan(word, cls); e.setAttribute('data-fact', 'formalization'); return e; }
  /* A requirement whose target has a saved result that does not correspond to the present object: not "no result";
   * a marker that leads to the provenance, never its states (§11.2). */
  function staleOf(P, item) { var ts = P.targetStatus.get(item.target); return ts && ts.correspondence !== 'corresponds' ? ts : null; }
  function staleMark(P, item, compact) {
    var ts = staleOf(P, item); if (!ts) return null;
    var word = ts.correspondence === 'needsReverification' ? '保存した結果はいまの対象と一致しない（再検証が必要）' : '保存した結果がいまの対象と一致するか確認できない';
    return link(route('p', P.id) + '?t=' + encodeURIComponent(item.target), 'stale' + (compact ? ' gl' : ''), compact ? '⚠' : '⚠ ' + word);
  }
  /* where a requirement is proved and the normal execution of its target is not, the two are shown together */
  function neNote(P, item, st, rec) {
    if (!st || (st.status !== 'proved' && st.status !== 'provedWithUnformalized')) return null;
    var ts = P.targetStatus.get(item.target), ne = st.normalExecution !== undefined ? st.normalExecution : ts && ts.normalExecution;
    if (!ne || ne === 'proved') return null;
    if (rec) return tagSt(h('span', { class: 'stv rec' }, '保存時の記録: 対象の正常実行は' + (VERDICT[ne] || ne)), ofNe(item.target), ne, true);
    return tagSt(stateSpan('対象の正常実行は' + (VERDICT[ne] || ne), 'ng'), ofNe(item.target), ne);
  }
  /* Every state drawn on the page says what it is about (data-of), which state (data-st) and, for the record of a saved
   * result that does not correspond to the present object, data-rec; the self-check compares them with the `status`
   * data Lean computed (no state is decided here). */
  function ofReq(it) { return ['r', it.target, it.id].join('|'); }
  function ofCond(it, i) { return ['c', it.target, it.id, i + 1].join('|'); }
  function ofProp(it, i, j) { return ['p', it.target, it.id, i + 1, j + 1].join('|'); }
  function ofNe(target) { return ['n', target].join('|'); }
  function ofRun(target) { return ['e', target].join('|'); }
  function tagSt(e, of, st, rec) { e.setAttribute('data-of', of); e.setAttribute('data-st', st); if (rec) e.setAttribute('data-rec', '1'); return e; }
  function recWhy(P, target) {
    var ts = P.targetStatus.get(target);
    return ts && ts.correspondence === 'needsReverification' ? 'いまの対象と一致しない（再検証が必要）' : 'いまの対象と一致するか確認できない';
  }
  /* A state: present (`rec` false: from a saved result that corresponds) or the record of a saved result that does not
   * correspond (never drawn like a present state: grey, "保存時の記録", ⚠, a link to the provenance of the target). */
  function stateEl(P, kind, s, of, target, rec) {
    if (s == null) return null;
    var word = (kind === 'v' ? VERDICT : REQSTATE)[s] || s;
    if (!rec) return tagSt(stateSpan(word, kind === 'v' ? (s === 'proved' ? 'ok' : 'ng') : STCLS[s]), of, s);
    var a = link(route('p', P.id) + '?t=' + encodeURIComponent(target), 'stv rec', '⚠ 保存時の記録: ' + word);
    a.setAttribute('title', '保存した時点の対象についての記録。' + recWhy(P, target) + 'ので、いまの状態ではない。');
    return tagSt(a, of, s, true);
  }
  function breakdownText(b) {
    if (!b) return '';
    var out = [];
    [['proved', '証明済み'], ['provedWithUnformalized', '証明済み・未形式化あり'], ['notProved', '未証明'], ['counterexample', '反例あり'], ['unformalized', '未形式化'], ['noState', '状態なし']].forEach(function (k) { if (b[k[0]]) out.push(k[1] + ' ' + b[k[0]]); });
    return out.join('・');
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
      if (r && r.lines) {
        body.push(h('h3', null, r.of === 'definition' ? '定義の読み下し' : '読み下し'));
        body.push(readingView(P, r, d, null));
        if (r.unread && r.unread.length) body.push(unreadList(P, r));
      } else if (r && r.extent === 'none') body.push(h('p', { class: 'meta' }, label(P, 'none', '読み下しは示さない。'), ' ', h('span', { lang: 'en', class: 'diag' }, r.why || '')));
      var v = d.views || {};
      if (v.table && !v.table.none) body.push(fold('表（すべての入力について評価した値）', function () { return tableDecl(P, d); }));
      if (v.fields) body.push(fold('データ構造', function () { return fieldsDecl(P, d); }));
      if (v.math && !v.math.none && !(r && r.lines)) body.push(fold(v.math.of === 'body' ? '定義の内容を数式で見る' : '数式で見る', function () { return formulaView(P, d); }));
      if (d.source) body.push(fold('ファイルに書かれた原文', function () { return h('pre', { class: 'lean small' }, d.source); }));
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
    var fs = folds(R), closed = new Set();
    function apply() {
      var hide = new Set();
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
  function bareList(P, R) {
    if (!R.bare || !R.bare.length) return null;
    return h('p', { class: 'bare' }, h('span', { class: 'meta' }, '文に Lean の名前のまま出ている名前（言い方が書かれていない）' + R.bare.length + ' 件: '),
      R.bare.map(function (n, i) { return [i ? '、' : '', P.index.has(n) ? termBtn(P, { k: 'decl', name: n }, short(n), 'code') : h('code', null, short(n))]; }));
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
  var NOTABLE = { 'not-finite': '引数の型が有限の型ではない', 'too-many': '入力の組合せが上限を超える', 'no-value': '結果を値として評価できない', internal: '検査に通らなかった' };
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
        var b = h('button', { class: 'pbtn', type: 'button' }, full ? 'まとめた表に戻す' : '全 ' + t.inputs + ' 行を表示');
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
  function blocks(bs) {
    return (bs || []).map(function (b) {
      if (b[0] === 'h') return h('h5', null, b[1]);
      if (b[0] === 'ul') return h('ul', null, b[1].map(function (x) { return h('li', null, x); }));
      return h('p', null, b[1]);
    });
  }
  function section(P, s) {
    var title = P.words.get(s.role) || s.role, body;
    if (s.role === 'scene') body = h('dl', { class: 'scene' },
      h('dt', null, P.words.get('who') || '誰が'), h('dd', null, s.who || none()),
      h('dt', null, P.words.get('situation') || '状況'), h('dd', null, s.situation || none()),
      h('dt', null, P.words.get('wants') || 'したいこと'), h('dd', null, s.wants || none()));
    else if (s.checks) body = h('ul', null, s.checks.map(function (c) { return h('li', null, c.what, c.how ? h('div', { class: 'meta' }, (P.words.get('how') || '確かめ方の例') + ': ' + c.how) : null); }));
    else body = blocks(s.blocks);
    return h('section', { class: 'ds ds-' + s.role }, h('h4', null, title), body);
  }

  /* ---------- verification results: saved results as the catalog carries them ----------
   * A saved result is a document `verify --save-result` wrote and `docs --results` compared with the
   * present object (Flowtract.Verify.Saved.shownJson). It is shown with what it was compared with,
   * never as a verification of this page. */
  function resultsFor(P, target) { return P.results.filter(function (r) { return r.target === target; }); }
  function corrLine(sr, ts) {
    var c = sr.correspondence;
    return h('div', { class: 'corr ' + (c === 'corresponds' ? 'cok' : 'cng') }, h('b', null, CORR[c] || c),
      ts && (ts.provenanceTextJa || ts.provenanceText) ? h('p', ts.provenanceTextJa ? { class: 'meta' } : { class: 'meta', lang: 'en' }, ts.provenanceTextJa || ts.provenanceText) : null,
      fold('何と何を比べたか（識別ごとの表）', function () { return corrDetail(sr); }, 'sm', false),
      c !== 'corresponds' ? h('p', null, 'この保存された結果は、いまの要件・実装・証明についての結果として扱えない。下の内容は、保存した時点の対象についての記録である。') : null,
      c !== 'corresponds' ? h('p', { class: 'meta' }, '保存時の記録の状況は、記録された命題（識別子・種類・要件・文の名前と識別値・前提）が現在の命題と同じときだけ、その命題に付けて示す。ページに示す命題の文と読み下しは、いまの形式仕様のものである。') : null);
  }
  /* The state of a target's saved result as Lean computed it (catalog `status`): the run, the provenance, normal execution. */
  var RUN = { normal: null, usage: 'コマンドの誤用', invalidInput: '入力の不備', unsupported: '対応範囲外', conflictingEvidence: '食い違う証拠', interrupted: '中断', technicalAnomaly: '技術的な異常', unknownExit: '不明な終わり方' };
  function targetStateLine(P, ts, sr) {
    var out = [];
    if (ts.run && ts.run !== 'normal') out.push(h('p', { class: 'warn' }, h('b', null, (RUN[ts.run] || ts.run) + '（通常の証明状況ではない）: '), ts.runTextJa || ts.runText || ''));
    if (ts.incomplete) out.push(h('p', { class: 'warn' }, ts.incomplete));
    var why = ts.normalExecution && ts.normalExecution !== 'proved' && sr ? ((resOf(sr).normalExecution || {}).reasons || []) : [];
    if (ts.normalExecution) out.push(h('p', null, '正常実行（Flowtract が生成する命題）: ', stateEl(P, 'v', ts.normalExecution, ofNe(ts.target), ts.target, false),
      why.length ? h('span', { class: 'meta' }, '　理由: ', why.map(function (q, i) { return [i ? '、' : '', jaInline(sr, textOf(q))]; })) : null,
      ts.normalExecution === 'counterexample' ? h('span', { class: 'meta' }, '　（反例は、下の「正常実行・前提…」の中にある）') : null));
    else if (ts.recorded && ts.recorded.normalExecution) out.push(h('p', { class: 'rec' }, h('span', { class: 'meta' }, '正常実行（保存した時点の対象についての記録。いまの状態ではない）: '), stateEl(P, 'v', ts.recorded.normalExecution, ofNe(ts.target), ts.target, true)));
    return out;
  }
  function corrDetail(sr) {
    var tb = h('table', { class: 'dt small cmp' }, h('tr', null, h('th', null, '比べたもの'), h('th', null, '結果'), h('th', null, '保存された値'), h('th', null, 'いまの値')));
    var RES = { equal: '同じ', different: '違う', missing: '比べられない' };
    (sr.comparisons || []).forEach(function (c) {
      tb.appendChild(h('tr', { class: c.result === 'equal' ? null : 'cdiff' }, h('td', null, c.aboutJa || c.about || c.identification), h('td', null, RES[c.result] || c.result),
        h('td', null, c.saved != null ? h('code', { class: 'small', title: String(c.saved) }, idShort(c.saved)) : none('無い')),
        h('td', null, c.current != null ? h('code', { class: 'small', title: String(c.current) }, idShort(c.current)) : [none('無い'), c.whyNotAvailable ? h('div', { class: 'meta', lang: 'en' }, c.whyNotAvailable) : null])));
    });
    return [sr.correspondenceTextJa ? h('p', { class: 'meta' }, sr.correspondenceTextJa) : h('p', { lang: 'en', class: 'meta' }, sr.correspondenceText || ''), h('p', { class: 'meta' }, '保存したファイル: ', h('code', null, sr.file || '')),
      // the values are identifications (hashes): the table is detail, folded where nothing differs
      h('div', { class: 'scroll' }, tb),
      h('p', { class: 'meta' }, '一致は、このドキュメントを生成した時点での、記録された識別と見つかった識別の照合である。検証をやり直したものではなく、ファイルを Flowtract が書いたことも確かめていない。')];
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
    if (!j) return h('p', { class: cls || 'meta', lang: 'en' }, text);
    return h('div', { class: 'ja' }, h('p', { class: cls || 'meta' }, j),
      h('details', { class: 'en' }, h('summary', null, '英語の原文（報告に書かれたもの）'), h('p', { class: 'meta', lang: 'en' }, text)));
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
  /* A confirmed counterexample (a member of `counterexamples` of the saved report), in the order: what is violated,
   * the input, the output, the place, the premises and the context. Facts the kernel confirmed are kept apart from
   * the evaluator's auxiliary output; nothing is inferred here. */
  /* The functions of the registry that are SQL operators, written as the SQL writes them; the recorded name stays beside. */
  var SQLOP = { '$add': '+', '$equal': '=', '$less': '<', '$and': 'AND', '$or': 'OR' };
  function callText(call) {
    var args = (call.arguments || []).map(valText), op = SQLOP[call.function];
    if (op && args.length === 2 && !call.safe) return args[0] + ' ' + op + ' ' + args[1];
    if (call.function === '$not' && args.length === 1) return 'NOT ' + args[0];
    if (call.function === '$is_null' && args.length === 1) return args[0] + ' IS NULL';
    return (call.safe ? 'SAFE.' : '') + call.function + '(' + args.join(', ') + ')';
  }
  function cxView(P, c, sr) {
    var w = h('div', { class: 'cxb' }), ct = c.content || {}, out = ct.outcome || {}, cause = out.cause || null, sec = 0;
    // the declared columns the data leave out, per input table, as Lean listed them (Saved.leftOutJson)
    var ci = (resOf(sr).counterexamples || []).indexOf(c), lo = ci >= 0 && sr && sr.leftOut ? sr.leftOut[ci] || [] : [];
    var ne = c.violates === 'normalExecution' || c.proposition === 'flowtract:normal-execution';
    function head(t) { sec++; w.appendChild(h('h5', null, sec + '. ' + t)); }
    w.appendChild(h('p', { class: 'cxh' }, h('b', null, ne ? '正常実行の反例' : '確認された反例'), '（形式モデルの上で確認されたもの。実際の BigQuery で観測されたデータではない）'));
    head('何が要件に違反したか');
    // the statement by its title (the author's), its Lean name until the title is loaded or when it has none
    function stt() { var e = h('span', null, h('code', null, short(c.statement || ''))); if (c.statement) declOf(P, c.statement).then(function (d) { var tt = titleOf(d); if (tt) e.textContent = '「' + tt + '」'; }, function () {}); return e; }
    if (ne) w.appendChild(h('p', null, '前提を満たす下の入力について、形式モデルは、成功しない実行（実行時エラーなど）を許す。正常実行（どの実行も成功すること）に反する。'));
    else w.appendChild(h('p', null, c.condition ? ['条件: ', c.condition, h('br')] : null, '前提を満たす下の入力について、形式モデルは、出力が命題 ', stt(), ' を満たさない、成功する実行を許す。'));
    w.appendChild(h('p', { class: 'meta' }, '期待される性質: ', ne ? '前提を満たすどの入力でも、形式モデルのどの実行も成功すること。' : ['前提を満たすどの入力でも、成功するどの実行の出力も、命題 ', stt(), ' を満たすこと。']));
    if (!ne && !cause) w.appendChild(h('p', { class: 'meta' }, 'どの行・どの値が命題に反するかは、確認された事実としては記録されていない（推測して印を付けない）。命題の読み下しと出力の表を見比べる。'));
    var markRow = cause && cause.confirmedByKernel ? rowKey(cause.row) : null;
    head('入力');
    if (markRow) w.appendChild(h('p', { class: 'meta' }, '◀ の行: 確認された原因の行と同じ値の行'));
    (ct.inputs || []).forEach(function (t) {
      w.appendChild(h('div', { class: 'meta' }, h('code', null, t.table || '')));
      w.appendChild(rowsTable(t.columns || [], t.columnTypes, t.rows, cause && cause.sourceTable === t.table ? markRow : null));
      var left = (lo.filter(function (x) { return x.table === t.table; })[0] || {}).leftOut || [];
      if (left.length) w.appendChild(h('p', { class: 'meta' }, '示していない列: ', left.map(function (n, i) { return [i ? '、' : '', h('code', null, n)]; }),
        '。宣言されたスキーマにあるが、形式モデルの値のモデルに入らない列で、形式モデルはその中身を抽象的に扱う（具体的な値は作られていない）。このような完全な入力が形式モデルの中にあることは定理で示されているが、実際の環境にそうしたデータがあり得るかは確かめていない（下の「確認の根拠と、実現可能性」）。'));
    });
    head('出力（形式モデルが許す実行の結果）');
    if (out.kind === 'success') { w.appendChild(h('div', { class: 'meta' }, h('code', null, out.table || ''))); w.appendChild(rowsTable(out.columns || [], out.columnTypes, out.rows, null)); }
    else if (out.kind === 'failure') w.appendChild(h('p', null, '実行時エラーで失敗する（結果は書かれない）。'));
    else w.appendChild(jaText(sr, out.text || out.kind || '', ''));
    if (cause) {
      head('問題の箇所 ' + (cause.confirmedByKernel ? '（カーネルが確認した事実）' : '（作成者が述べたもの。確認されていない）'));
      w.appendChild(h('dl', { class: 'kv' },
        h('dt', null, '対象ノード'), h('dd', null, h('code', null, cause.node || '')),
        h('dt', null, '処理の部分'), h('dd', null, cause.part && cause.part.kind === 'select' ? ['SELECT の列 ', h('code', null, cause.part.columnName || String(cause.part.column))] : (cause.partText || (cause.part && cause.part.kind) || '')),
        cause.call ? [h('dt', null, '式（値を入れた形）'), h('dd', null, h('code', { class: 'cxval' }, callText(cause.call)),
          h('span', { class: 'meta' }, '　記録された関数 ', h('code', null, cause.call.function)), cause.call.argumentTypes ? h('span', { class: 'meta' }, '　引数の型 ' + cause.call.argumentTypes.join(', ')) : null)] : null,
        h('dt', null, 'エラーの原因'), h('dd', null, cause.error ? [h('code', null, cause.error.code), ' ', h('span', { class: 'meta' }, '（', jaInline(sr, cause.error.text), '）')] : none('記録されていない')),
        h('dt', null, '問題の値を持つ行'), h('dd', null, cause.sourceTable ? h('code', null, cause.sourceTable) : null, rowsTable(cause.rowColumns || [], cause.rowColumnTypes, [cause.row], null))));
      // what is and is not confirmed about the cause: in the main text (one cause, not the only one)
      if (cause.text) w.appendChild(jaText(sr, cause.text));
      if (cause.call && cause.call.text) w.appendChild(jaText(sr, cause.call.text));
    } else if (out.causeText) { head('問題の箇所'); w.appendChild(h('p', { class: 'meta' }, '特定されていない。')); w.appendChild(jaText(sr, out.causeText)); }
    if (out.auxiliary) w.appendChild(h('div', { class: 'aux' }, h('b', null, '補助の情報（仕様の評価器が計算したもの。カーネルは確かめていない。推定であり、原因が 1 つとは限らない）'),
      jaText(sr, out.auxiliary.computedNote || '', ''), (out.auxiliary.computedDetail || []).map(function (d) { return h('div', null, h('code', null, d.node), ' ', jaInline(sr, d.error), rowsTable(d.rowColumns || [], d.rowColumnTypes, [d.row], null)); })));
    head('成り立っている前提と実行の文脈');
    w.appendChild(h('p', { class: 'meta' }, '入力は、宣言されたスキーマ（値の型、REQUIRED の列に NULL が無いこと）と、この命題が述べられた前提（要件体系の共通の前提と、この命題だけの前提。正常実行ではすべての前提）を満たすことが確認されている。ほかの命題だけの前提が成り立つとは限らない。'));
    if (c.scopeText) w.appendChild(jaText(sr, c.scopeText));
    if (c.executionContext && c.executionContext.text) w.appendChild(jaText(sr, c.executionContext.text));
    w.appendChild(fold('報告の文（原文と訳）', function () { return [c.reason, c.expected, c.premisesThatHold && c.premisesThatHold.text].filter(Boolean).map(function (t) { return jaText(sr, t); }); }, 'sm'));
    if (ct.authorNote && ct.authorNote.text) w.appendChild(h('p', null, h('span', { class: 'meta' }, '作成者の覚え書き（Flowtract は確かめていない）: '), ct.authorNote.text));
    w.appendChild(fold('確認の根拠と、実現可能性', function () {
      return [c.confirmed ? h('dl', { class: 'kv' }, h('dt', null, '確認した定理'), h('dd', null, h('code', null, c.confirmed.theorem || '')), h('dt', null, '示したこと'), h('dd', null, h('code', null, c.confirmed.proves || '')), h('dt', null, '確認'), h('dd', null, jaInline(sr, c.confirmed.by || ''))) : null];
    }, 'sm'));
    // realizability: what is a theorem about the formal model and what is not confirmed for a real environment
    if (c.realizability && c.realizability.text) w.appendChild(h('div', { class: 'cxreal' }, h('h5', null, '実現可能性（形式モデルの中だけ）'), jaText(sr, c.realizability.text)));
    return w;
  }
  function textOf(x) { return typeof x === 'string' ? x : x && (x.text || x.name || x.id) || JSON.stringify(x); }
  /* The reasons and the counterexamples of one proposition in one saved result: only when Lean attached a state of
   * that result to this proposition (`st`: its identification equals the recorded one), and then the rows of the saved
   * report with the identifier of that proposition. Nothing is attached here by a name. */
  function propResultView(P, sr, prop, st) {
    var w = h('div', { class: 'pres' });
    if (!st || !prop) {
      w.appendChild(h('p', { class: 'meta' }, '保存された結果（' + sr.target + '）の内容は、この命題に結び付けていない（記録された識別が現在の命題と同じだと確かめられなかった）。理由や反例は示さない。'));
      return w;
    }
    var rows = (resOf(sr).propositions || []).filter(function (x) { return x.id === prop.id; });
    if (!rows.length) { w.appendChild(h('p', { class: 'meta' }, '保存された結果（' + sr.target + '）に、この命題の行が無い。')); return w; }
    rows.forEach(function (x) {
      if (sr.correspondence !== 'corresponds') w.appendChild(h('p', { class: 'meta' }, '（' + recWhy(P, sr.target) + '保存結果の記録）'));
      if (x.reasons && x.reasons.length) w.appendChild(h('div', { class: 'meta' }, '未証明の理由（報告の原文）', h('ul', { lang: 'en' }, x.reasons.map(function (r) { return h('li', null, textOf(r)); }))));
      var used = x.usedAssumptions || [];
      if (used.length) w.appendChild(h('p', { class: 'meta' }, '証明が仮定として使ったもの（外部で確かめる）: ', used.map(function (a, i) { return [i ? '、' : '', h('code', null, textOf(a))]; })));
      cxFor(sr, x.id).forEach(function (c) { w.appendChild(cxView(P, c, sr)); });
    });
    return w;
  }

  /* ---------- the quality of the readings (quality.json, written by `docs`; never part of a verdict) ---------- */
  var QISSUE = { 'no-title': '題名が無い', 'bare-name': '人向けの名前が無く、Lean の名前のまま', 'unnamed-variable': '変数に人向けの名前が無い', 'readback-failed': '読み戻しの照合に通らなかった',
    fallback: 'Lean の原文のまま示した部分', unresolved: '参照をたどれない', 'no-such-variable': '説明が無い変数を指している', vocabulary: '語彙の問題', 'unused-phrase': '使われていない言葉',
    'carried-name': '前の同じ名前・同じ型の変数から引き継いだ名前（役割が同じか確かめる）', 'noun-not-usable': '型の名詞が変数の名前に使えず、Lean の名前のままの変数',
    'not-read': '読み下しを作らなかった宣言（Lean の原文で表示）' };
  var QCLASS = { missing: 'まだ用意されていない', kept: '意図して原語のまま', failure: '照合・生成の失敗', metadata: '表示用データの不整合', confirm: '作者の確認が要る名前' };
  function qualityOf(P) { var e = (P.cat.parts || []).some(function (x) { return x[0] === 'quality.json'; }); return e ? load(P.base + 'quality.json') : Promise.resolve(null); }
  function qualityList(xs) {
    var by = {};
    xs.forEach(function (f) { (by[f.class] = by[f.class] || []).push(f); });
    return Object.keys(QCLASS).filter(function (k) { return by[k]; }).map(function (k) {
      return h('div', null, h('h5', null, QCLASS[k] + '（' + by[k].length + '）'), h('ul', { class: 'qf' }, by[k].map(function (f) {
        return h('li', null, QISSUE[f.issue] || f.issue, ' ', f.subject ? h('code', null, f.subject) : null, h('span', { class: 'meta' }, ' — ', h('code', null, short(f.declaration || '')), f.reason ? ' ' + f.reason : ''));
      })));
    });
  }
  function qualityFold(P, filter, title) {
    if (!(P.cat.parts || []).some(function (x) { return x[0] === 'quality.json'; })) return null;
    return fold(title, function () {
      return qualityOf(P).then(function (q) {
        if (!q) return h('p', { class: 'meta' }, '品質の検査のデータが無い。');
        var xs = (q.findings || []).filter(filter);
        return [h('p', { class: 'meta' }, '読み下しと人向けの言葉の機械的な検査の結果。表示の品質についてのもので、証明や検証の判定には関係しない。言葉が正しいかどうかは検査できない。'),
          xs.length ? qualityList(xs) : h('p', null, none('指摘は無い'))];
      });
    }, 'sm');
  }
  /* ---------- a requirement page ---------- */
  var INPLACE = { outOfScope: 1, limits: 1, confirm: 1 };
  /* A proposition: title first (the author's title, else the Lean name, marked), the reading, then on demand the rest. */
  function propBlock(P, name, prop, ctx) {
    var root = h('div', { class: 'prop' });
    var slot = h('div', { class: 'loading' }, h('p', { class: 'meta' }, '読み込み中…'));
    root.appendChild(slot);
    root.ready = Promise.all([declOf(P, name), readingOf(P, name)]).then(function (xs) {
      var d = xs[0], R = xs[1], out = [];
      if (!ctx || !ctx.titled) out.push(propHead(P, name, d, prop));
      out.push(problemsOf(P, [name]));
      if (ctx && ctx.state) out.push(h('div', { class: 'pres' }, h('span', { class: 'meta' }, ctx.state.record ? '保存した時点の対象についての記録（' + recWhy(P, ctx.state.target) + 'ので、いまの状態ではない。照合は「検証結果の概要」）: ' : '証明状況（保存された結果）: '),
        stateEl(P, 'v', ctx.state.status, ctx.state.of, ctx.state.target, ctx.state.record)));
      if (R && R.lines) {
        out.push(readingView(P, R, d, null));
        out.push(bareList(P, R));
        if (R.unread && R.unread.length) out.push(unreadList(P, R));
        root.lines = R.lines.length;
      } else if (R && R.extent === 'none') {
        out.push(h('p', { class: 'warn' }, label(P, 'none', '読み下しは示さない。')), h('p', { class: 'meta' }, '理由（生成器の診断）: ', h('span', { lang: 'en', class: 'diag' }, R.why || '')));
      } else out.push(h('p', { class: 'warn' }, 'この命題には読み下しが無い（カタログに渡されていない）。Lean の表記を見る。'));
      var pre = premisesOf(P, prop, ctx && ctx.common, ctx && ctx.state, ctx && ctx.results || []); if (pre) out.push(pre);
      (ctx && ctx.results || []).forEach(function (sr) { out.push(propResultView(P, sr, prop, ctx.state)); });
      if (R && (R.table || R.fields)) out.push(fold('構造の表', function () { return structTable(P, R, d); }));
      out.push(fold('数式', function () { return formulaView(P, d); }));
      out.push(fold('Lean の原文', function () {
        var w = h('div');
        if (R && R.lean) w.appendChild(h('div', null, h('h5', null, 'Lean の標準の表記'), leanView(P, R)));
        else if (d.pp && d.pp.signature) w.appendChild(h('div', null, h('h5', null, 'Lean の標準の表記'), h('pre', { class: 'lean' }, leanSegs(P, d.pp.signature))));
        if (d.source) w.appendChild(h('div', null, h('h5', null, 'ファイルに書かれた原文'), h('pre', { class: 'lean src' }, d.source)));
        return w;
      }));
      out.push(fold('関連する定義と技術的な詳細', function () { return techView(P, d, R, prop); }));
      slot.textContent = ''; slot.className = ''; add(slot, out);
      return d;
    }, function (e) { slot.textContent = ''; slot.className = ''; slot.appendChild(h('p', { class: 'warn' }, String(e && e.message || e))); });
    linker(root);
    return root;
  }
  /* The premises a proposition of a requirement system is stated under (the common assumptions of its system and its
   * own), shown with it: each by its title and its reading, its Lean name on demand. Under them the verification checks
   * the proposition; on inputs where a premise does not hold the proposition says nothing. */
  /* How the saved run classed each premise (Flowtract.Verify.Status.premisesUse): attached by Lean to the state of the
   * proposition, in the order of its premises (common, then its own); taken by position, and only when the name there is
   * the name listed here. */
  var USE = { needingOutsideConfirmation: 'この実行で成立した証明が使った（外部で確かめる必要がある）', unusedInThisRun: 'この実行で成立したどの証明も使わなかった（成り立つと示されたわけではない）', undetermined: '使われたかどうか確定できない' };
  function useNote(state, results, k, name) {
    if (!results.length) return '検証結果が無いので、証明に使われたかは示さない。';
    if (!state) return '保存された結果をこの命題に結び付けていないので、証明に使われたかは示さない。';
    if (state.record) return '保存した結果がいまの対象と一致しないので、証明に使われたかは示さない。';
    var u = state.uses && state.uses[k];
    if (!u || u.name !== name) return '保存された結果に、この前提の分類が見つからない。';
    return u.use ? USE[u.use] || u.use : '保存された結果に、この前提の分類が無い。';
  }
  function premisesOf(P, prop, common, state, results) {
    var own = prop && prop.assumptions || [], all = (common || []).map(function (a) { return [a, 'common']; }).concat(own.map(function (a) { return [a, 'own']; }));
    if (!prop) return null;
    var w = h('div', { class: 'prem pprem' }, h('h5', null, all.length ? 'この命題の前提（' + all.length + '）' : 'この命題の前提'));
    if (!all.length) { w.appendChild(h('p', { class: 'meta' }, '明示された前提は無い。検証は、この命題を、宣言された入力のスキーマに合うすべての入力について確かめる。')); return w; }
    w.appendChild(h('p', { class: 'meta' }, '検証は、この命題を、宣言された入力のスキーマに合い、次の前提がすべて成り立つ入力について確かめる。前提が成り立たない入力については、何も述べていない。前提が実際に成り立つかは、Flowtract の外で確かめる。'));
    var ul = h('ul', { class: 'premlist' });
    all.forEach(function (x, k) {
      var name = typeof x[0] === 'string' ? x[0] : String(x[0]), li = h('li', null, h('span', { class: 'meta' }, x[1] === 'common' ? '要件体系の共通の前提　' : 'この命題だけの前提　'), h('span', { class: 'pt' }, '…'), ' ', termBtn(P, { k: 'decl', name: name }, short(name), 'code ln'),
        h('div', { class: 'puse' }, h('span', { class: 'meta' }, '保存された結果での扱い: '), useNote(state, results, k, name)));
      ul.appendChild(li);
      Promise.all([declOf(P, name).catch(function () { return null; }), readingOf(P, name).catch(function () { return null; })]).then(function (xs) {
        var d = xs[0], R = xs[1], tt = titleOf(d), t = li.querySelector('.pt');
        t.textContent = tt || '（題名なし）'; if (!tt) t.classList.add('untitled');
        if (R && R.lines) li.appendChild(h('div', { class: 'premrd' }, readingView(P, R, d, null)));
        else if (d && d.about && d.about.meaning) li.appendChild(h('p', null, h('span', { class: 'meta' }, '著者が書いた意味: '), d.about.meaning));
        else li.appendChild(h('p', { class: 'meta' }, 'この前提の読み下しは、このカタログに無い。Lean の名前を選ぶと定義が開く。'));
      });
    });
    w.appendChild(ul);
    if (state && !state.record) w.appendChild(h('p', { class: 'meta' }, '「使った」は、成立した証明が証明した目標の仮定にその前提が並んでいたという意味で、証明にその前提が論理的に必要だったという意味ではない。「使わなかった」前提も、成り立つと示されたわけではない。'));
    return w;
  }
  function propHead(P, name, d, prop) {
    var tt = titleOf(d);
    return h('div', { class: 'ph' },
      tt ? h('span', { class: 'pt' }, tt) : h('span', { class: 'pt untitled' }, '（題名なし）'),
      ' ', termBtn(P, { k: 'decl', name: name }, name, 'code ln'),
      prop ? h('span', { class: 'meta' }, '　' + prop.id + '・' + (PROPKIND[prop.kind] || prop.kind)) : null,
      P.declMark && P.declMark.get(name) ? markSpan(P.declMark.get(name)) : null);
  }
  function techView(P, d, R, prop) {
    var w = h('div', { class: 'tech' });
    var refs = (d.references || []).map(function (x) { return x[0]; }).filter(function (x) { return x !== d.name; });
    if (refs.length) w.appendChild(h('div', null, h('h5', null, '直接参照している宣言'), h('ul', { class: 'refs' }, refs.map(function (x) { return h('li', null, termBtn(P, { k: 'decl', name: x }, x, 'code')); }))));
    var vars = d.about && d.about.vars || [];
    if (vars.length) w.appendChild(h('div', null, h('h5', null, '著者が書いた変数の説明'), h('div', { class: 'scroll' }, h('table', { class: 'dt small' },
      h('tr', null, h('th', null, 'Lean での名前'), h('th', null, '意味'), h('th', null, '例')),
      vars.map(function (v) { return h('tr', null, h('td', { class: 'code' }, v[0]), h('td', null, v[1] || none(), problemsOf(P, [d.name], v[0])), h('td', null, v[2] || none())); })))));
    if (prop) w.appendChild(h('div', null, h('h5', null, '要件体系の命題'), h('dl', { class: 'kv' },
      h('dt', null, '識別子'), h('dd', null, h('code', null, prop.id)), h('dt', null, '種類'), h('dd', null, PROPKIND[prop.kind] || prop.kind),
      h('dt', null, '命題ごとの前提'), h('dd', null, prop.assumptions && prop.assumptions.length ? h('ul', null, prop.assumptions.map(function (a) { return h('li', null, h('code', null, typeof a === 'string' ? a : JSON.stringify(a))); })) : '無い'))));
    w.appendChild(h('dl', { class: 'kv' },
      h('dt', null, '種類'), h('dd', null, kindWord(d.kind) || '—'),
      h('dt', null, '使っている公理'), h('dd', null, d.axioms && d.axioms.length ? d.axioms.join('、') : '無い'),
      h('dt', null, '識別値'), h('dd', null, h('code', { class: 'small' }, d.digest || '—')),
      R ? [h('dt', null, '読み下し'), h('dd', null, R.extent === 'none' ? '示さない（理由は読み下しの場所）'
        : (R.extent === 'part' ? '一部を Lean の表記のまま示した、' : '') + '文字列から命題の構造に戻れることを確かめた読み下し' + (R.bare && R.bare.length ? '。Lean の名前のまま残る名前 ' + R.bare.length + ' 件' : ''))] : null));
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
  function reqPage(P, r, cond) {
    var it = r.item, ready = [], mk = P.mark.get(keyOf(it));
    var tgt = (P.cat.targets || []).filter(function (t) { return t.name === it.target; })[0];
    var results = it.target ? resultsFor(P, it.target) : [];
    var st = P.reqStatus.get(stKey(it)), rec = P.recStatus.get(stKey(it)), useRec = !st && !!rec;
    // the assumptions every proposition of the requirement system is stated under (a note of a requirement system)
    var common = ((it.notes || []).filter(function (n) { return n[0] === 'Flowtract.Spec.System.commonAssumptions'; })[0] || [null, []])[1];
    // a long requirement does not unfold the reading of every condition at once (§10.3): its propositions open on demand
    var foldOne = it.parts.length > 5;
    var page = h('article', { class: 'req' },
      h('p', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title || P.id), ' › ', link(route('p', P.id, 'reqs'), null, '要件一覧'), it.target ? ' › ' + (tgt && tgt.title ? tgt.title : it.target) : null, it.category ? ' › ' + it.category : null),
      h('h1', null, h('span', { class: 'rid' }, it.id), it.title || none('題名が書かれていない')),
      mk ? h('p', null, markSpan(mk), ' ', link(reqRoute(P, r) + '/diff', null, '比較対象との違いを見る')) : null,
      it.purpose ? h('p', { class: 'purpose' }, it.purpose) : null,
      it.subject ? h('p', { class: 'meta' }, '対象: ', it.subject) : null,
      it.target ? h('p', { class: 'meta' }, '検証対象: ', h('code', null, it.target), tgt && tgt.title ? '（' + tgt.title + '）' : null) : null,
      problemsOf(P, [it.group, it.target, it.id]));
    var gs = goalsOf(P, r);
    if (gs.length) page.appendChild(h('div', { class: 'gpath' }, h('span', { class: 'meta' }, '関連する目的・目標・手段'), gs.map(function (g) {
      return h('div', null, goalPath(P, g.id).map(function (x, i) { return [i ? ' › ' : '', h('span', { class: 'gk' }, GKIND[x.kind] || ''), ' ', link(route('p', P.id) + '?g=' + encodeURIComponent(x.id), null, x.title)]; }));
    })));
    else if (P.cat.goals.length) page.appendChild(h('p', { class: 'meta' }, 'この要件は、どの目的・目標・手段からも挙げられていない。'));
    /* the summary of the verification results: the state comes from Lean (catalog `status`); the saved results with what they were compared with */
    if (st || rec || results.length) {
      var sum = h('section', { class: 'rsum' }, h('h2', { class: 'small' }, '検証結果の概要'));
      if (st) sum.appendChild(h('p', null, stateEl(P, 'r', st.status, ofReq(it), it.target, false), ' ', neNote(P, it, st), ' ', h('span', { class: 'meta' }, '条件ごと: ' + breakdownText(st.breakdown))));
      var ts = P.targetStatus.get(it.target);
      results.forEach(function (sr) { sum.appendChild(corrLine(sr, ts)); });
      if (rec) sum.appendChild(h('p', { class: 'rec' }, h('span', { class: 'meta' }, '保存した時点の対象についての記録（' + recWhy(P, it.target) + 'ので、いまの状態ではない）: '), stateEl(P, 'r', rec.status, ofReq(it), it.target, true), ' ', neNote(P, it, rec, true), ' ', h('span', { class: 'meta' }, '記録の条件ごと: ' + breakdownText(rec.breakdown))));
      if (ts) add(sum, targetStateLine(P, ts, results.filter(function (q) { return q.target === it.target; })[0]));
      page.appendChild(sum);
    }
    /* the conditions: an index, then each */
    if (it.parts.length > 1) page.appendChild(h('nav', { class: 'cindex', 'aria-label': '条件の一覧' }, h('p', { class: 'meta' }, '満たすべき条件（' + it.parts.length + ' 件）'),
      h('ol', null, it.parts.map(function (c, i) {
        var cs = condStatus(P, r, i, useRec);
        return h('li', null, h('a', { href: reqRoute(P, r) + '/' + (i + 1) }, c.title), ' ', c.statements.length ? (cs ? stateEl(P, 'r', cs.status, ofCond(it, i), it.target, useRec) : h('span', { class: 'meta' }, '形式命題 ' + c.statements.length)) : factSpan('未形式化', 'un'));
      }))));
    if (!it.parts.length) page.appendChild(h('p', { class: 'warn' }, '満たすべき条件は書かれていない。挙げられている命題は下の「要件が挙げる命題」にある。'));
    it.parts.forEach(function (c, i) {
      var desc = c.description || [], sec = h('section', { class: 'cond', id: 'c' + (i + 1), tabindex: '-1' });
      var cs = condStatus(P, r, i, useRec);
      sec.appendChild(h('h2', null, h('span', { class: 'cn' }, '条件 ' + (i + 1), ' ', c.statements.length ? (cs ? stateEl(P, 'r', cs.status, ofCond(it, i), it.target, useRec) : null) : factSpan('未形式化', 'un')), c.title));
      add(sec, problemsOf(P, [it.group, it.target, it.id, String(i + 1)]));
      var summary = desc.filter(function (s) { return s.role === 'summary'; });
      if (desc.length) summary.forEach(function (s) { add(sec, h('div', { class: 'summary' }, blocks(s.blocks))); });
      else if (c.about) sec.appendChild(h('p', { class: 'summary pre' }, c.about));
      desc.filter(function (s) { return s.role === 'scene'; }).forEach(function (s) { sec.appendChild(section(P, s)); });
      if (!c.statements.length) sec.appendChild(h('p', { class: 'warn' }, '形式命題なし（未形式化）。この条件について、形式的には何も述べていない。'));
      var items = condStatements(r, c), many = items.length > 2, list = many ? h('ol', { class: 'plist' }) : null, blocksOf = [];
      if (foldOne && !many && items.length) sec.appendChild(h('p', { class: 'meta' }, 'この条件の形式命題（' + items.length + ' 件）。題名を選ぶと読み下しが開く。'));
      if (many) sec.appendChild(h('div', { class: 'pindex' }, h('p', { class: 'meta' }, 'この条件の形式命題（' + items.length + ' 件）'), list,
        h('button', { type: 'button', class: 'pbtn', onclick: function () { blocksOf.forEach(function (d) { d.open = true; }); } }, 'すべて開く')));
      items.forEach(function (x, j) {
        var s = x.s, prop = propOf(c, j);
        if (!s) { sec.appendChild(h('p', { class: 'warn' }, '命題の識別値 ', h('code', null, x.dg), ' に対応する宣言が、カタログに無い。')); return; }
        if (!s.available) { sec.appendChild(h('p', { class: 'warn' }, '命題 ', h('code', null, s.name), ' は、このカタログで手に入らない。')); return; }
        var pst = propStatus(P, r, i, j, useRec);
        if (pst) pst = { status: pst.status, record: useRec, of: ofProp(it, i, j), target: it.target, uses: pst.assumptions || [] };
        var pctx = { results: results, state: pst, common: common };
        if (!many && !foldOne) { var pb = propBlock(P, s.name, prop, pctx); ready.push(pb.ready); sec.appendChild(pb); return; }
        // many propositions: each is a block that opens and closes, its title in the summary and in the list
        var ttl = h('span', { class: 'pt' }, '…'), nm = h('code', { class: 'ln' }, short(s.name)), lt = h('span', null, '…'), li = h('li', null, h('a', { href: '#' }, lt));
        var made = null, id = 'c' + (i + 1) + 'p' + (j + 1);
        var w = h('details', { class: 'pw', id: id }, h('summary', null, ttl, ' ', nm, prop ? h('span', { class: 'meta' }, '　' + prop.id) : null, pst ? stateEl(P, 'v', pst.status, pst.of, it.target, pst.record) : null));
        function make() { if (made) return made; pctx.titled = true; made = propBlock(P, s.name, prop, pctx); w.appendChild(h('div', { class: 'pwh' }, termBtn(P, { k: 'decl', name: s.name }, s.name, 'code ln'), prop ? h('span', { class: 'meta' }, '　' + (PROPKIND[prop.kind] || prop.kind)) : null)); w.appendChild(made); return made; }
        w.addEventListener('toggle', function () { if (w.open) make(); });
        declOf(P, s.name).then(function (d) {
          var tt = titleOf(d);
          ttl.textContent = tt || '（題名なし）'; if (!tt) ttl.classList.add('untitled');
          // in the list a proposition without a title is named by its Lean name, so that the entries can be told apart
          lt.textContent = ''; if (tt) add(lt, tt); else add(lt, h('code', null, short(s.name)), h('span', { class: 'meta' }, '（題名なし）'));
        });
        li.firstChild.addEventListener('click', function (ev) { ev.preventDefault(); w.open = true; w.scrollIntoView(); });
        if (list) list.appendChild(li);
        blocksOf.push(w); sec.appendChild(w);
        // the first proposition of a condition is open; on a long requirement only the condition asked for (or the first)
        if (j === 0 && (!foldOne || cond === i + 1 || (cond == null && i === 0))) { w.open = true; ready.push(make().ready); }
      });
      desc.filter(function (s) { return INPLACE[s.role]; }).forEach(function (s) { sec.appendChild(section(P, s)); });
      var rest = desc.filter(function (s) { return !INPLACE[s.role] && s.role !== 'scene' && s.role !== 'summary'; });
      if (rest.length) sec.appendChild(fold('この条件の技術的な説明（著者が書いたもの）', function () { return rest.map(function (s) { return section(P, s); }); }));
      page.appendChild(sec);
    });
    /* the premises and normal execution belong to the target: they are on the overview, once */
    results.forEach(function (sr) { page.appendChild(h('p', { class: 'meta' }, '検証対象 ', h('code', null, sr.target), ' の正常実行・前提・信頼境界は、',
      link(route('p', P.id) + '?t=' + encodeURIComponent(sr.target), null, '概要のこの対象の節'), 'にある（要件ごとに繰り返さない）。')); });
    var direct = {};
    it.parts.forEach(function (c) { c.statements.forEach(function (dg) { direct[dg] = 1; }); });
    var sup = r.statements.filter(function (x) { return !direct[x.digest]; });
    if (sup.length) {
      var sb = h('details', { class: 'fold sup' }, h('summary', null, (it.parts.length ? '補助的な定理・関連する定理（' : '要件が挙げる命題（') + sup.length + ' 件）'));
      var sl = h('ol', { class: 'plist' }), sw = [], inner = h('div', null, h('p', { class: 'meta' }, it.parts.length ? '条件に直接は対応づけられていない、この要件が挙げる命題。' : 'この要件は条件を書いておらず、挙げる命題はここにある。'), sl,
        h('button', { type: 'button', class: 'pbtn', onclick: function () { sw.forEach(function (d) { d.open = true; }); } }, 'すべて開く'));
      sb.appendChild(inner);
      sup.forEach(function (x, j) {
        if (!x.available || !x.name) { inner.appendChild(h('p', { class: 'warn' }, '表示できない: ', h('code', null, x.name || x.digest))); return; }
        var ttl = h('span', { class: 'pt' }, '…'), made = false;
        var d = h('details', { class: 'pw', id: 's' + (j + 1) }, h('summary', null, ttl, ' ', h('code', { class: 'ln' }, short(x.name))));
        declOf(P, x.name).then(function (dd) { var tt = titleOf(dd); ttl.textContent = tt || '（題名なし）'; if (!tt) ttl.classList.add('untitled'); });
        d.addEventListener('toggle', function () { if (d.open && !made) { made = true; d.appendChild(propBlock(P, x.name, null, null)); } });
        sw.push(d);
        sl.appendChild(h('li', null, h('a', { href: '#', onclick: function (ev) { ev.preventDefault(); sb.open = true; d.open = true; d.scrollIntoView(); } }, h('code', null, short(x.name)))));
        inner.appendChild(d);
      });
      page.appendChild(sb);
    }
    add(page, qualityFold(P, function (f) { return f.place && f.place.target === it.target && f.place.requirement === it.id && f.place.group === it.group; }, '読み下しの品質の検査（この要件）'));
    if (it.notes && it.notes.length) page.appendChild(fold('要件全体についての補足（著者が書いたもの）', function () {
      return it.notes.map(function (n) { return h('section', { class: 'ds' }, h('h4', null, P.words.get(n[0]) || short(n[0])), h('ul', null, n[1].map(function (x) { return h('li', null, x); }))); });
    }));
    if (it.attributes && it.attributes.length) page.appendChild(fold('著者が付けた属性', function () {
      return h('ul', null, it.attributes.map(function (a) { return h('li', null, h('code', null, short(a[0])), '：', h('code', null, short(a[1]))); }));
    }));
    if (!st && !results.length) page.appendChild(h('p', { class: 'meta foot' }, '検証結果は、このドキュメントに与えられていない（検証が行われていないという意味ではない）。要件と条件は、結果なしでレビューできる。'));
    page.ready = Promise.all(ready);
    if (cond) page.ready.then(function () { var e = document.getElementById('c' + cond); if (e && document.contains(e)) { e.scrollIntoView(); e.focus({ preventScroll: true }); } });
    return page;
  }
  /* What a saved result of a target says beyond the propositions, in the context of a requirement:
   * normal execution, the premises in their classes, conditions without a proposition, trust boundaries. */
  function targetResult(P, sr) {
    // the content of the report is a present result only of a saved run that ended normally and corresponds
    var ts = P.targetStatus.get(sr.target), abnormal = !!(ts && ts.run && ts.run !== 'normal'), present = sr.correspondence === 'corresponds' && !abnormal;
    var x = resOf(sr), w = h('div', { class: 'tres' + (present ? '' : ' rec') });
    if (sr.correspondence !== 'corresponds') w.appendChild(h('p', { class: 'warn' }, '⚠ 以下は、保存した時点の対象についての記録である（' + recWhy(P, sr.target) + '）。いまの対象の正常実行・前提としては扱わない。'));
    else if (abnormal) w.appendChild(h('p', { class: 'warn' }, '⚠ 以下は、通常に終わらなかった実行（' + (RUN[ts.run] || ts.run) + '）の報告の記録である。証明状況としては扱わない。'));
    var ne = x.normalExecution;
    // the state of normal execution is Lean's (catalog `status`): present only for a corresponding run that ended normally,
    // a record for one that does not correspond; the result a report of an abnormal run wrote is not a state of proof
    var neState = present && ts && ts.normalExecution ? stateEl(P, 'v', ts.normalExecution, ofNe(sr.target), sr.target, false)
      : sr.correspondence !== 'corresponds' && ts && ts.recorded && ts.recorded.normalExecution ? stateEl(P, 'v', ts.recorded.normalExecution, ofNe(sr.target), sr.target, true)
      : ne ? h('span', { class: 'meta' }, '報告に書かれた結果: ' + (VERDICT[ne.result] || ne.result) + '（証明状況としては扱わない）') : null;
    if (ne) w.appendChild(h('div', { class: 'ne' }, h('h3', null, '正常実行（Flowtract が要件体系ごとに生成する命題）'), h('p', null, neState, ' ', h('span', { class: 'meta' }, '前提を満たすどの入力でも、形式モデルの上の実行が成功する（実行時エラーが起きない）こと。')),
      ne.reasons && ne.reasons.length ? h('div', null, h('span', { class: 'meta' }, '証明されていない理由: '), h('ul', { class: 'meta' }, ne.reasons.map(function (q) { return h('li', null, jaInline(sr, textOf(q))); }))) : null,
      cxFor(sr, 'flowtract:normal-execution').map(function (c) { return cxView(P, c, sr); }),
      fold('正常実行の命題の詳しい説明（保存された報告の文）', function () { return [jaText(sr, ne.text || ''), jaText(sr, ne.assumptionsText || ''), h('pre', { class: 'lean small' }, ne.goal || '')]; }, 'sm')));
    w.appendChild(premisesView(x, sr));
    conflictsView(P, sr, w);
    var un = x.unformalizedConditions || [];
    if (un.length) w.appendChild(h('div', null, h('h3', null, '形式化されていない条件（この結果は何も述べていない）'), h('ul', null, un.map(function (u) {
      var r = P.cat.requirements.filter(function (q) { return q.item.target === sr.target && q.item.id === u.requirement; })[0], n = String(u.condition || '').split('#').pop();
      return h('li', null, r ? link(reqRoute(P, r) + '/' + n, null, h('span', { class: 'rid' }, u.condition)) : h('code', null, u.condition || ''), ' ', u.text || '');
    }))));
    if (x.trustBoundary) w.appendChild(fold('信頼境界（この結果が前提にしているもの。' + x.trustBoundary.length + ' 項目）', function () {
      return h('ul', { class: 'meta tb' }, x.trustBoundary.map(function (t) { return h('li', null, jaText(sr, textOf(t))); }));
    }, 'sm'));
    return w;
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
  var PREMCLASS = [['needingOutsideConfirmation', '外部で確かめる必要がある前提（証明が使った）'], ['unusedInThisRun', 'この実行の証明が使わなかった前提（成り立つと示されたわけではない）'], ['undetermined', '使われたかどうか確定できない前提']];
  function premisesView(x, sr) {
    var a = x.assumptions || {}, w = h('div', { class: 'prem' }, h('h3', null, '前提'));
    var any = false;
    PREMCLASS.forEach(function (k) {
      var xs = a[k[0]] || [];
      if (!xs.length) return; any = true;
      w.appendChild(h('h4', null, k[1] + '（' + xs.length + '）'));
      w.appendChild(h('ul', null, xs.map(function (p) { return h('li', null, h('code', null, textOf(p)), p.tables && p.tables.length ? h('span', { class: 'meta' }, '　テーブル: ' + p.tables.join('、')) : null, p.statedForPropositions && p.statedForPropositions.length ? h('span', { class: 'meta' }, '　命題: ' + p.statedForPropositions.join('、')) : null); })));
    });
    var op = x.outsidePremises || [];
    if (op.length) {
      any = true;
      w.appendChild(fold('外部で確かめること（' + op.length + '）', function () {
        return h('ul', null, op.map(function (p) {
          return h('li', null, jaText(sr, p.text || p.kind || '', ''), p.kind === 'inputSchema' && p.columns ? h('div', { class: 'scroll' }, h('table', { class: 'dt small' }, h('caption', null, h('code', null, p.table || '')), h('tr', null, h('th', null, '列'), h('th', null, '型'), h('th', null, 'モード')),
            p.columns.map(function (c) { return h('tr', null, h('td', null, h('code', null, c.name || '')), h('td', null, h('code', null, c.type && c.type.kind || textOf(c.type))), h('td', null, c.mode || '')); }))) : null);
        }));
      }, 'sm', op.length <= 6));
    }
    if (!any) w.appendChild(h('p', { class: 'meta' }, '保存された結果に、前提の記載は無い。'));
    w.appendChild(h('p', { class: 'meta' }, 'Flowtract は、業務のテストが必要か、省いてよいかを判断しない。前提が実際の環境で成り立つかは、利用者が確かめる。'));
    return w;
  }

  /* ---------- difference marks ---------- */
  var MARK = { added: '追加', removed: '削除', changed: '変更', affected: '影響の可能性', unconfirmed: '影響未確認' };
  var MARKCLS = { added: 'ad', removed: 'rm', changed: 'ch', affected: 'af', unconfirmed: 'af' };
  /* the compact marks of the side bar, one glyph per kind (the word is in the title) */
  var DMARK = { added: '＋', removed: '－', changed: '△', affected: '◇', unconfirmed: '？' };
  function markSpan(m) { return m ? h('span', { class: 'kind ' + MARKCLS[m] }, MARK[m]) : null; }
  var ITEMKIND = { title: '題名', category: '区分', purpose: '目的の文', subject: '対象の文', attributes: '属性', notes: '適用範囲・制約などの文', guarantees: '満たすべき条件の構成', statements: '挙げている命題', premises: '前提', description: '役割ごとに分けた説明' };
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
    return [h('h4', null, title), h('div', { class: 'twoside' }, h('div', { class: 'o' }, h('b', null, '比較対象（旧）'), a || none('なし')), h('div', { class: 'nw' }, h('b', null, '現在（新）'), b || none('なし')))];
  }
  function formalSpan(c) { var n = c.statements.length; return n ? factSpan('形式命題あり（' + n + ' 件）', 'ok') : factSpan('形式命題なし（未形式化）', 'un'); }
  function condDiff(P, cd) {
    var w = h('div', { class: 'cds' });
    function one(m, c) { w.appendChild(h('div', { class: 'cd' }, h('div', null, markSpan(m), ' ', h('b', null, c.title), '　', formalSpan(c)), c.about ? h('p', { class: 'say' }, c.about) : null)); }
    cd.added.forEach(function (c) { one('added', c); });
    cd.removed.forEach(function (c) { one('removed', c); });
    cd.changed.forEach(function (x) {
      var d = h('div', { class: 'cd' }, h('div', null, markSpan('changed'), ' ', h('b', null, x.new.title)),
        h('p', { class: 'meta' }, '違い: ' + x.kinds.map(function (k) { return CONDKIND[k] || k; }).join('、')),
        h('p', { class: 'meta' }, '比較対象（旧）: ', formalSpan(x.old), '　現在（新）: ', formalSpan(x.new)));
      if (x.kinds.indexOf('unformalized') >= 0) d.appendChild(h('p', { class: 'warn' }, 'この条件は形式命題を持たなくなった。この条件について、形式的には何も述べられなくなった。'));
      if (x.kinds.indexOf('about') >= 0) add(d, twoside('説明文', x.old.about, x.new.about));
      if (x.statementsRemoved.length || x.statementsAdded.length) d.appendChild(h('ul', { class: 'plain' },
        x.statementsRemoved.map(function (n) { return h('li', null, markSpan('removed'), ' ', h('code', null, n)); }),
        x.statementsAdded.map(function (n) { return h('li', null, markSpan('added'), ' ', P.index.has(n) ? termBtn(P, { k: 'decl', name: n }, n, 'code') : h('code', null, n)); })));
      w.appendChild(d);
    });
    return w;
  }
  function premiseWarning() {
    return h('p', { class: 'warn' }, '前提が変わっている。前提が増えた・強くなった場合、保証される入力の範囲が狭くなっている可能性がある（狭くなったことは証明されていない。読む人が判断する）。');
  }
  function declDiff(P, name) {
    var w = h('div'), o = P.oldDecl.get(name), kinds = P.declKinds.get(name), tc = P.textChange.get(name);
    var scope = changeScope(P, name);
    if (scope) w.appendChild(h('p', { class: 'meta' }, scope));
    if (kinds) w.appendChild(h('p', null, '構造の違い: ' + (kinds.length ? kinds.map(function (k) { return DECLKIND[k] || k; }).join('、') : '挙げられる違いは無い（内容の識別子は異なる）')));
    if ((kinds && kinds.indexOf('premises') >= 0) || (P.diff.diff.premiseDeclarations || []).indexOf(name) >= 0) w.appendChild(premiseWarning());
    return declOf(P, name).then(function (n) {
      if ((tc && tc.title) || (kinds && kinds.indexOf('title') >= 0)) add(w, twoside('題名（著者）', o && o.title, titleOf(n)));
      var rows = P.diff.text[name];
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
  function reqDiff(P, r) {
    var it = r.item, k = keyOf(it), df = P.diff.diff, w = h('div');
    w.appendChild(h('p', { class: 'note' }, 'ここに示すのは、書かれたものと構造の違いである。意味が変わったかどうか、同じままかどうかは、ここからは言えない。違いの判定は Lean（Catalog.change など）が行い、ここでは描くだけである。'));
    var ch = df.changed.filter(function (x) { return keyOf(x.new.item) === k; })[0];
    if (df.added.some(function (x) { return keyOf(x.item) === k; })) w.appendChild(h('p', null, markSpan('added'), ' この要件は比較対象には無い。'));
    if (ch) {
      w.appendChild(h('h2', null, '要件の記述の違い'));
      if (ch.kinds.indexOf('premises') >= 0) w.appendChild(premiseWarning());
      w.appendChild(h('p', null, '違いのある項目: ' + ch.kinds.map(function (x) { return ITEMKIND[x] || x; }).join('、')));
      var o = ch.old.item, n = ch.new.item;
      function hasK(kind) { return ch.kinds.indexOf(kind) >= 0; }
      if (hasK('title')) add(w, twoside('題名', o.title, n.title));
      if (hasK('category')) add(w, twoside('区分', o.category, n.category));
      if (hasK('purpose')) add(w, twoside('目的', o.purpose, n.purpose));
      if (hasK('subject')) add(w, twoside('対象', o.subject, n.subject));
      if (hasK('description')) add(w, twoside('説明・利用シーン（表示だけの文）', o.descriptionText, n.descriptionText));
      var cc = ch.conditions;
      if (cc.added.length + cc.removed.length + cc.changed.length || ch.conditionsRearranged) {
        w.appendChild(h('h3', null, '満たすべき条件'));
        w.appendChild(h('p', { class: 'meta' }, CONDRULE));
        w.appendChild(condDiff(P, cc));
        if (ch.conditionsRearranged) w.appendChild(h('p', null, '追加・削除・変更された条件は無い。違うのは条件の並び順、または同じ内容の条件の数である。'));
      }
      function notes(x) { return x.notes.map(function (m) { return short(m[0]) + ':\n' + m[1].map(function (t) { return '  ・' + t; }).join('\n'); }).join('\n'); }
      if (hasK('notes')) add(w, twoside('適用範囲・制約など', notes(o), notes(n)));
      if (hasK('premises')) {
        w.appendChild(h('h3', null, '前提'));
        var both = ch.premisesAdded.filter(function (x) { return ch.premisesRemoved.indexOf(x) >= 0; });
        w.appendChild(h('ul', { class: 'plain' }, both.map(function (x) { return h('li', null, markSpan('changed'), ' ', termBtn(P, { k: 'decl', name: x }, x, 'code'), h('div', null, link(declRoute(P, x), null, '違いを見る'))); }),
          ch.premisesRemoved.filter(function (x) { return both.indexOf(x) < 0; }).map(function (x) { return h('li', null, markSpan('removed'), ' ', h('code', null, x)); }),
          ch.premisesAdded.filter(function (x) { return both.indexOf(x) < 0; }).map(function (x) { return h('li', null, markSpan('added'), ' ', P.index.has(x) ? termBtn(P, { k: 'decl', name: x }, x, 'code') : h('code', null, x)); })));
      }
      if (ch.statementsRemoved.length || ch.statementsAdded.length) {
        w.appendChild(h('h3', null, '挙げている命題'));
        w.appendChild(h('ul', { class: 'plain' }, ch.statementsRemoved.map(function (x) { return h('li', null, markSpan('removed'), ' ', h('code', null, x)); }),
          ch.statementsAdded.map(function (x) { return h('li', null, markSpan('added'), ' ', P.index.has(x) ? termBtn(P, { k: 'decl', name: x }, x, 'code') : h('code', null, x)); })));
      }
    }
    var own = r.statements.filter(function (s) { return s.name && (P.declMark.get(s.name) || P.textChange.get(s.name)); });
    if (own.length) {
      w.appendChild(h('h2', null, 'この要件の命題そのものの違い'));
      own.forEach(function (s) {
        w.appendChild(h('h3', null, markSpan(P.declMark.get(s.name) || 'changed'), ' ', termBtn(P, { k: 'decl', name: s.name }, s.name, 'code')));
        var holder = h('div'); w.appendChild(holder);
        if (P.declMark.get(s.name) === 'added') holder.appendChild(h('p', { class: 'meta' }, '比較対象には無い命題。'));
        else declDiff(P, s.name).then(function (x) { holder.appendChild(x); });
      });
    }
    var af = df.affected.filter(function (x) { return x.key.join('\u0000') === k; })[0];
    if (af) {
      w.appendChild(h('h2', null, '影響の可能性: 参照している定義の違い'));
      if (af.causes.some(function (c) { return c.premise; })) w.appendChild(premiseWarning());
      w.appendChild(h('p', { class: 'meta' }, 'この要件の命題と前提がたどって参照する宣言のうち、違いのあるもの。参照していることを示すだけで、この要件の意味が変わったことを示すものではない。'));
      w.appendChild(h('ul', { class: 'plain' }, af.causes.map(function (c) {
        return h('li', null, markSpan(c.change), ' ', P.index.has(c.name) ? termBtn(P, { k: 'decl', name: c.name }, c.name, 'code') : h('code', null, c.name),
          c.path.length > 1 ? h('div', { class: 'meta' }, '参照の経路: ' + c.path.join(' → ')) : !c.path.length ? h('div', { class: 'meta' }, '参照の経路は確認できなかった。') : null);
      })));
    }
    if (df.unconfirmed.some(function (x) { return x.join('\u0000') === k; })) w.appendChild(h('p', { class: 'warn' }, '依存の情報が得られないため、影響の有無を確認できない（影響なしではない）。'));
    return w;
  }

  /* ---------- the frame ---------- */
  var side, drawerBtn, projBox;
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
    app.appendChild(h('div', { class: 'body' }, side, main, panel.el));
    side.addEventListener('click', function (ev) { if (ev.target.closest && ev.target.closest('a')) { document.body.classList.remove('drawer'); drawerBtn.setAttribute('aria-expanded', 'false'); } });
    document.addEventListener('keydown', function (ev) {
      if (ev.key === 'Escape') {
        if (panel.isOpen()) { ev.preventDefault(); panel.hide(); }
        else if (document.body.classList.contains('drawer')) { document.body.classList.remove('drawer'); drawerBtn.focus(); }
      }
    });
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
      item(route('p', P.id), '概要と目的ツリー', 'home'),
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
        return h('li', null, link(reqRoute(P, r), r.n === cur ? 'cur' : null, h('span', { class: 'rid' }, r.item.id), h('span', { class: 'rt' }, r.item.title || '（題名なし）'),
          st ? tagSt(h('span', { class: 'gl ' + (STCLS[st.status] || ''), title: REQSTATE[st.status] || st.status, 'aria-label': '証明状況: ' + (REQSTATE[st.status] || st.status) }, GLYPH[st.status] || '?'), ofReq(r.item), st.status) : null,
          !st && staleOf(P, r.item) ? h('span', { class: 'gl stale', title: '保存した結果はいまの対象と一致しない', 'aria-label': '保存した結果はいまの対象と一致しない' }, '⚠') : null,
          P.mark.get(keyOf(r.item)) ? h('span', { class: 'dm', title: MARK[P.mark.get(keyOf(r.item))] }, DMARK[P.mark.get(keyOf(r.item))] || '△') : null));
      })));
    });
  }

  /* ---------- pages ---------- */
  function homePage() {
    var samples = LIST.projects.filter(function (p) { return p.displaySample; });
    var w = h('article', { class: 'home' }, samples.length ? h('p', { class: 'warn banner' }, '【表示確認用の人工データ】このページの ' + samples.length + ' 件のプロジェクトは、画面の確認のために手で書き換えたデータで、実際の検証結果ではない。') : null,
      h('h1', null, '要件カタログ'),
      h('p', { class: 'lead' }, '形式仕様（Lean）に書かれた要件を、目的から条件・形式命題・検証結果までたどって読むためのカタログ。要件が意図どおりかの判断は、読む人が行う。'));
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
    var counted = {};
    function goalNode(g, depth) {
      var kids = P.cat.goals.filter(function (x) { return x.parent === g.id; }), rs = (P.goalItems.get(g.id) || []).map(function (k) { return P.byKey.get(k.join('\u0000')); }).filter(Boolean);
      var gs = P.goalStatus.get(g.id), lv = g.kind === 'means' ? 'means' : g.kind === 'goal' ? 'goal' : 'purpose';
      var sum = [h('span', { class: 'gk' }, GKIND[g.kind] || '（種別なし）'), h('span', { class: 'gtt' }, g.title), h('span', { class: 'gi' }, g.id)];
      if (gs && gs.breakdown) sum.push(h('span', { class: 'gst meta' }, '配下の要件 ' + gs.requirements + ': ' + breakdownText(gs.breakdown)));
      if (!kids.length && !rs.length) sum.push(h('span', { class: 'warn-i' }, '要件が挙がっていない'));
      return node('g:' + g.id, lv, sum, function () {
        var out = [];
        if (g.about) out.push(h('p', { class: 'meta gab' }, g.about));
        rs.forEach(function (r) { out.push(reqNode(r, g.id, depth + 1)); });
        kids.forEach(function (k) { out.push(goalNode(k, depth + 1)); });
        return out;
      }, depth);
    }
    function reqNode(r, gid, depth) {
      var it = r.item, st = P.reqStatus.get(stKey(it)), un = it.parts.filter(function (c) { return !c.statements.length; }).length;
      var others = P.cat.goals.filter(function (g) { return g.id !== gid && (P.goalItems.get(g.id) || []).some(function (x) { return x.join('\u0000') === keyOf(it); }); });
      var sum = [h('span', { class: 'gk' }, '要件'), link(reqRoute(P, r), 'gtt', h('span', { class: 'rid' }, it.id), ' ', it.title || '（題名なし）'),
        st ? stateEl(P, 'r', st.status, ofReq(it), it.target, false) : null, neNote(P, it, st), !st ? staleMark(P, it) : null, un ? factSpan('未形式化の条件 ' + un, 'un') : null,
        others.length ? h('span', { class: 'meta', title: others.map(function (g) { return g.id; }).join('、') }, 'ほかに ' + others.length + ' か所に挙がっている') : null,
        P.mark.get(keyOf(it)) ? markSpan(P.mark.get(keyOf(it))) : null];
      return node('r:' + gid + ':' + it.id + ':' + it.target, 'req', sum, function () {
        return it.parts.map(function (c, i) {
          var cs = condStatus(P, r, i), items = condStatements(r, c);
          var csum = [h('span', { class: 'gk' }, '条件'), link(reqRoute(P, r) + '/' + (i + 1), 'gtt', c.title), c.statements.length ? (cs ? stateEl(P, 'r', cs.status, ofCond(it, i), it.target, false) : h('span', { class: 'meta' }, '形式命題 ' + c.statements.length)) : factSpan('未形式化', 'un')];
          if (!items.length) return h('div', { class: 'tn leaf lv-cond' }, h('div', { class: 'leafs' }, csum));
          return node('c:' + gid + ':' + it.id + ':' + it.target + ':' + i, 'cond', csum, function () {
            return h('ul', { class: 'tprops' }, items.map(function (x, j) {
              var ps0 = propStatus(P, r, i, j, false);
              var t = h('span', { class: 'pt' }, '…'), li = h('li', null, h('span', { class: 'gk' }, '命題'), link(reqRoute(P, r) + '/' + (i + 1), null, t), ' ', h('code', { class: 'ln' }, x.s ? short(x.s.name) : x.dg),
                ps0 ? stateEl(P, 'v', ps0.status, ofProp(it, i, j), it.target, false) : null);
              if (x.s && x.s.available) declOf(P, x.s.name).then(function (d) { var tt = titleOf(d); t.textContent = tt || '（題名なし）'; if (!tt) t.classList.add('untitled'); });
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
  function projectPage(P, focusGoal) {
    var c = P.cat, w = h('article', { class: 'over' });
    w.appendChild(h('h1', null, c.project.title || P.id));
    if (c.project.about) {
      // the general description of the project does not take the reading area: its first sentence, the rest on demand
      var cut = c.project.about.indexOf('。'), head = cut > 0 && cut < c.project.about.length - 1 ? c.project.about.slice(0, cut + 1) : c.project.about;
      w.appendChild(h('p', { class: 'lead' }, head));
      if (head.length < c.project.about.length) w.appendChild(fold('プロジェクトの説明の続き', function () { return h('p', { class: 'meta' }, c.project.about.slice(head.length)); }, 'sm'));
    }
    // 1. targets
    if (c.targets.length) w.appendChild(h('div', { class: 'tg' }, h('span', { class: 'meta' }, '検証対象'), c.targets.map(function (t) { return h('div', null, h('code', null, t.name), t.title ? ' ' + t.title : ''); })));
    // 2. purposes (in the tree below)  3. revision
    w.appendChild(h('p', { class: 'meta rev' }, 'この版: ', c.project.revision ? h('code', null, c.project.revision) : none('指定されていない'),
      c.project.compared ? ['　比較対象: ', c.project.baselineRevision ? h('code', null, c.project.baselineRevision) : none('版の指定なし'), '　', link(route('p', P.id, 'diff'), null, '差分を見る')] : null));
    // 4.–5. results and normal execution, per target
    if (P.results.length || P.status) {
      var rs = h('section', { class: 'osum' }, h('h2', null, '検証結果の概要'));
      if (P.status && P.status.note) { var ni = info(ps(P.status.note)); rs.firstChild.appendChild(ni.btn); rs.appendChild(ni.box); }
      P.results.forEach(function (sr) {
        var x = resOf(sr), ts = P.targetStatus.get(sr.target);
        rs.appendChild(h('div', { class: 'otr', 'data-t': sr.target }, h('h3', null, h('code', null, sr.target)),
          corrLine(sr, ts),
          ts ? targetStateLine(P, ts, sr) : null,
          h('p', null, sr.correspondence === 'corresponds' ? '保存された結果の判定: ' : '保存した時点の対象についての判定（記録）: ',
            sr.correspondence === 'corresponds' ? tagSt(x.established === true ? stateSpan('検証が成立', 'ok') : stateSpan('検証は成立していない', 'ng'), ofRun(sr.target), x.established === true ? 'established' : 'notEstablished')
              : tagSt(h('span', { class: 'stv rec' }, '⚠ 保存時の記録: ' + (x.established === true ? '検証が成立' : '検証は成立していない')), ofRun(sr.target), x.established === true ? 'established' : 'notEstablished', true),
            h('span', { class: 'meta' }, '　終了コード ' + x.exit + (x.reason && x.reason.code ? '（' + x.reason.code + '）' : ''))),
          x.message ? fold('報告の最初の行（英語の原文）', function () { return h('p', { lang: 'en', class: 'msg' }, x.message); }, 'sm') : null,
          fold('正常実行・前提・形式化されていない条件・信頼境界', function () { return targetResult(P, sr); }, 'sm', sr.correspondence === 'corresponds' && !(ts && ts.run && ts.run !== 'normal'))));
      });
      w.appendChild(rs);
    } else w.appendChild(h('p', { class: 'meta' }, '検証結果は与えられていない（検証が行われていないという意味ではない）。要件と条件は、結果なしでレビューできる。'));
    // the tree, the main entrance
    w.appendChild(h('h2', { id: 'tree' }, '目的ツリー'));
    if (!c.goals.length) w.appendChild(h('p', { class: 'meta' }, 'このプロジェクトには、目的と目標が書かれていない。要件は「要件一覧」にある。'));
    else {
      w.appendChild(h('p', { class: 'meta' }, '目的 › 目標 › 手段 › 要件 › 条件 › 形式命題。つながりは著者が書いたもので、要件が証明されていることは、目標や目的が達成されたことを意味しない。'));
      // the counts below the goals could not be made (the text is Lean's, Flowtract.Verify.Status.goalsSection)
      if (P.status && P.status.goalsUnread) w.appendChild(h('p', { class: 'warn' }, P.status.goalsUnread.textJa));
      var stale = (P.status && P.status.targets || []).filter(function (t) { return t.correspondence !== 'corresponds'; });
      if (stale.length) w.appendChild(h('p', { class: 'warn' }, '次の対象の保存した結果はいまの対象と一致しないので、その要件は状態を出さず、目的・目標の数では「状態なし」に入る（印 ⚠）: ',
        stale.map(function (t, i) { return [i ? '、' : '', link(route('p', P.id) + '?t=' + encodeURIComponent(t.target), null, t.target)]; })));
      add(w, treeView(P));
    }
    // 6. requirements and conditions: the table of the E5-B prototype
    w.appendChild(h('h2', { id: 'conds' }, '要件と条件の状態'));
    w.appendChild(condTable(P));
    // 7.–8. outside confirmations and conditions without a proposition
    var un = [];
    c.requirements.forEach(function (r) { r.item.parts.forEach(function (p, i) { if (!p.statements.length) un.push([r, i, p]); }); });
    w.appendChild(h('h2', { id: 'unf' }, '形式化されていない条件（' + un.length + '）'));
    w.appendChild(un.length ? h('ul', { class: 'unf' }, un.map(function (x) { return h('li', null, link(reqRoute(P, x[0]) + '/' + (x[1] + 1), null, h('span', { class: 'rid' }, x[0].item.id + ' 条件 ' + (x[1] + 1)), ' ', x[2].title)); })) : h('p', null, none('無い')));
    // the premises to confirm outside: only of saved results that correspond to the present object; the premises a saved
    // result of another object recorded are in the section of that target, marked as its record
    var outs = [], other = P.results.filter(function (sr) { var ts0 = P.targetStatus.get(sr.target); return sr.correspondence !== 'corresponds' || (ts0 && ts0.run && ts0.run !== 'normal'); });
    P.results.forEach(function (sr) { var ts0 = P.targetStatus.get(sr.target); if (sr.correspondence !== 'corresponds' || (ts0 && ts0.run && ts0.run !== 'normal')) return; var a = resOf(sr).assumptions || {}; (a.needingOutsideConfirmation || []).forEach(function (p) { outs.push([sr, p]); }); });
    if (outs.length || other.length) {
      w.appendChild(h('h2', null, '外部で確かめる前提（' + outs.length + '）'));
      if (outs.length) w.appendChild(h('ul', null, outs.map(function (x) { return h('li', null, h('code', null, textOf(x[1])), h('span', { class: 'meta' }, '　対象 ' + x[0].target)); })));
      if (other.length) w.appendChild(h('p', { class: 'meta' }, '⚠ いまの対象と一致すると確かめられない保存結果、または通常に終わらなかった実行の前提は、ここには含めない（保存時の記録として、各対象の「検証結果の概要」にある）: ',
        other.map(function (sr, i) { return [i ? '、' : '', link(route('p', P.id) + '?t=' + encodeURIComponent(sr.target), null, sr.target)]; })));
    }
    var probs = [];
    if (c.outline.length) probs.push(h('h3', null, '目的ツリーの構造の問題'), h('ul', null, c.outline.map(function (p) { return h('li', null, [p.kind, p.goal, p.parent, p.target, p.id].filter(Boolean).join(' / ')); })));
    if (c.unlinked && c.unlinked.length && c.goals.length) probs.push(h('h3', null, '目的に結びついていない要件 ' + c.unlinked.length + ' 件'), h('ul', null, c.unlinked.map(function (k) { var r = P.byKey.get(k.join('\u0000')); return h('li', null, r ? link(reqRoute(P, r), null, r.item.id + ' ' + r.item.title) : k.join(' / ')); })));
    if ((c.descriptionProblems || []).length) probs.push(h('h3', null, '説明の書き方の問題（' + c.descriptionProblems.length + '）'), h('ul', null, c.descriptionProblems.map(function (d) { return h('li', null, h('code', null, (d.subject || []).filter(Boolean).join(' / ')), ' ', h('span', { lang: 'en', class: 'diag' }, d.text || d.fault)); })));
    if (c.diagnostics.length) probs.push(h('h3', null, '表示できなかったもの・確認できなかったもの'), h('ul', null, c.diagnostics.map(function (d) { return h('li', null, h('span', { lang: 'en', class: 'diag' }, [d.kind, d.what, d.subject, d.name, d.detail].filter(Boolean).join(' / '))); })));
    if ((c.parts || []).some(function (x) { return x[0] === 'quality.json'; })) {
      w.appendChild(h('h2', null, '読み下しの品質'));
      var qs = h('div'); w.appendChild(qs);
      qualityOf(P).then(function (q) {
        if (!q || !q.summary) return;
        [['conditions', '条件に挙がった形式命題'], ['listed', '要件が挙げる形式命題（補助的な定理を含む）']].forEach(function (k) {
          var m = q.summary[k[0]]; if (!m) return;
          add(qs, h('p', null, k[1] + ' ' + m.propositions + ' 件: 読み下しあり ' + m.read + '（すべて読めた ' + m.full + '、一部 Lean のまま ' + m.fallback + '）、人向けの名前が足りない ' + m.withMissingNames + '、Lean の名前のまま残る ' + m.withBareNames + '、題名あり ' + m.titled + '。'));
        });
        add(qs, h('p', { class: 'meta' }, '数は機械的な検査の結果で、読み下しや題名が正しいこと、人に分かることは意味しない。'));
        add(qs, qualityFold(P, function () { return true; }, 'すべての指摘（' + (q.findings || []).length + '）'));
      });
    }
    if (probs.length) w.appendChild(fold('表示の問題（' + probs.filter(function (x) { return x.tagName === 'UL'; }).reduce(function (a, u) { return a + u.childNodes.length; }, 0) + '）。命題や証明の成否とは関係が無い', function () { return probs; }));
    return w;
  }
  function condTable(P) {
    var tb = h('table', { class: 'st conds' }, h('tr', null, h('th', null, '要件'), h('th', null, '条件'), h('th', null, '形式化'), P.status ? h('th', null, '証明状況') : null));
    P.cat.requirements.forEach(function (r) {
      var it = r.item, parts = it.parts.length ? it.parts : [null];
      parts.forEach(function (c, i) {
        var cs = c ? condStatus(P, r, i) : null;
        tb.appendChild(h('tr', { class: c && !c.statements.length ? 'row-un' : null },
          i === 0 ? h('td', { rowspan: String(parts.length) }, link(reqRoute(P, r), null, h('span', { class: 'rid' }, it.id)), h('div', null, it.title || ''), P.status ? h('div', null, staleMark(P, it)) : null) : null,
          h('td', null, c ? link(reqRoute(P, r) + '/' + (i + 1), null, c.title) : none('条件は書かれていない')),
          h('td', null, c ? (c.statements.length ? '形式命題 ' + c.statements.length : factSpan('未形式化', 'un')) : '—'),
          P.status ? h('td', null, cs ? stateEl(P, 'r', cs.status, ofCond(it, i), it.target, false) : '—') : null));
      });
    });
    var big = P.cat.requirements.reduce(function (a, r) { return a + Math.max(1, r.item.parts.length); }, 0);
    var t = h('div', { class: 'scroll' }, tb);
    return big > 40 ? fold('表を開く（' + big + ' 行）', function () { return t; }, 'sm') : t;
  }
  function reqsPage(P) {
    var w = h('article', null, h('p', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title || P.id), ' › 要件一覧'), h('h1', null, '要件一覧'));
    var tb = h('table', { class: 'st reqs' }, h('tr', null, h('th', null, '要件'), h('th', null, '題名'), h('th', null, '関連する目的・目標・手段'), h('th', null, '条件'), h('th', null, '形式化'), P.status ? h('th', null, '証明状況') : null, P.diff ? h('th', null, '差分') : null));
    var lastT = null;
    P.cat.requirements.forEach(function (r) {
      var it = r.item, un = it.parts.filter(function (c) { return !c.statements.length; }).length, st = P.reqStatus.get(stKey(it));
      if (it.target !== lastT) { lastT = it.target; if (it.target) tb.appendChild(h('tr', { class: 'catrow' }, h('td', { colspan: '7' }, '検証対象 ', h('code', null, it.target)))); }
      var gs = goalsOf(P, r);
      tb.appendChild(h('tr', null, h('td', { class: 'rid' }, link(reqRoute(P, r), null, it.id)), h('td', null, link(reqRoute(P, r), null, it.title || '（題名なし）')),
        h('td', { class: 'meta glist' }, gs.length ? gs.map(function (g) { return h('div', null, h('span', { class: 'gk' }, GKIND[g.kind] || ''), ' ', link(route('p', P.id) + '?g=' + encodeURIComponent(g.id), null, g.title || g.id), ' ', h('span', { class: 'gi' }, g.id)); }) : '—'),
        h('td', null, String(it.parts.length)),
        h('td', null, !it.parts.length ? none('条件なし') : un ? factSpan('未形式化 ' + un + ' / ' + it.parts.length, 'un') : factSpan('すべて形式化', 'ok')),
        P.status ? h('td', null, st ? [stateEl(P, 'r', st.status, ofReq(it), it.target, false), neNote(P, it, st), h('div', { class: 'meta' }, '条件: ' + breakdownText(st.breakdown))] : staleMark(P, it) || '—') : null,
        P.diff ? h('td', null, markSpan(P.mark.get(keyOf(it)))) : null));
    });
    w.appendChild(h('div', { class: 'scroll' }, tb));
    w.appendChild(h('p', { class: 'meta' }, '数は書かれているものの数で、評価ではない。形式命題があることは、それが条件を正しく表していることを意味しない。'));
    return w;
  }
  function diffPage(P) {
    var df = P.diff.diff, dc = P.diff.declChanges, w = h('article');
    w.appendChild(h('p', { class: 'crumb' }, link(route('p', P.id), null, P.cat.project.title || P.id), ' › 差分'));
    w.appendChild(h('h1', null, '比較対象との差分'));
    w.appendChild(h('p', { class: 'meta' }, '比較対象: ', P.cat.project.baselineRevision ? h('code', null, P.cat.project.baselineRevision) : none('版の指定なし'), '　現在: ', P.cat.project.revision ? h('code', null, P.cat.project.revision) : none('指定なし')));
    w.appendChild(h('p', { class: 'note' }, '書かれたものと構造の違い、参照関係から見て影響しうる範囲を示す。差分はレビューの補助であり、検証ではない。違いの判定は Lean が行い、ここでは描くだけである。'));
    // a requirement is named by its verification target and its identifier: the same identifier under another target is
    // another requirement, so the lists are grouped by target and every line names its target
    function tgtWord(t) { var x = (P.cat.targets || []).filter(function (y) { return y.name === t; })[0]; return t ? (x && x.title ? x.title + '（' + t + '）' : t) : '対象を持たない要件'; }
    function reqs(title, m, xs, extra) {
      w.appendChild(h('h2', null, title + ' ' + xs.length + ' 件'));
      if (!xs.length) { w.appendChild(h('p', null, none('なし'))); return; }
      var by = new Map();
      xs.forEach(function (x) { var t = x.item.target || ''; if (!by.has(t)) by.set(t, []); by.get(t).push(x); });
      by.forEach(function (ys, t) {
        if (by.size > 1 || t) w.appendChild(h('h4', { class: 'dtg' }, '検証対象: ', tgtWord(t)));
        w.appendChild(h('ul', { class: 'dl' }, ys.map(function (x) {
          var it = x.item, cur = P.byKey.get(keyOf(it));
          return h('li', null, markSpan(m), ' ', h('span', { class: 'rid' }, it.id), h('span', { class: 'meta' }, '［' + (it.target || '対象なし') + '］'), ' ', cur && m !== 'removed' ? link(reqRoute(P, cur) + (m === 'added' ? '' : '/diff'), null, it.title || '（題名なし）') : it.title, extra ? h('div', { class: 'meta' }, extra(x)) : null);
        })));
      });
    }
    reqs('追加された要件', 'added', df.added);
    reqs('削除された要件', 'removed', df.removed, function () { return '削除が正しいかどうかは、ここでは判断しない。'; });
    reqs('記述・条件・命題が変更された要件', 'changed', df.changed.map(function (c) { return { item: c.new.item, kinds: c.kinds, conditions: c.conditions }; }), function (x) {
      var cc = x.conditions, s = x.kinds.map(function (q) { return ITEMKIND[q] || q; }).join('、');
      var unf = cc.changed.filter(function (y) { return y.kinds.indexOf('unformalized') >= 0; }).length;
      return s + (cc.added.length + cc.removed.length + cc.changed.length ? '。条件: 追加 ' + cc.added.length + '・削除 ' + cc.removed.length + '・変更 ' + cc.changed.length : '') + (unf ? '。形式命題が無くなった条件 ' + unf : '');
    });
    reqs('影響の可能性がある要件（自身は同じで、参照する定義が違う）', 'affected', df.affected.map(function (a) { var r = P.byKey.get(a.key.join('\u0000')); return { item: r ? r.item : { id: a.key[2], title: '', group: a.key[0], target: a.key[1] }, causes: a.causes }; }), function (x) { return '違いのある宣言 ' + x.causes.length + ' 件'; });
    reqs('影響を確認できない要件', 'unconfirmed', df.unconfirmed.map(function (k) { var r = P.byKey.get(k.join('\u0000')); return { item: r ? r.item : { id: k[2], title: '', group: k[0], target: k[1] } }; }));
    var gd = df.goals;
    if (gd.added.length || gd.removed.length || gd.changed.length || df.links.length) {
      w.appendChild(h('h2', null, '目的・目標・手段の違い'));
      var GOALKIND = { kind: '種別', title: '題名', about: '説明文', parent: '親の項目', requirements: '挙げている要件', targets: '関わる検証対象' };
      var gword = function (g) { return (GKIND[g.kind] || g.kind || '（種別なし）') + ' ' + g.id + ' ' + g.title; };
      w.appendChild(h('ul', { class: 'dl' },
        gd.added.map(function (g) { return h('li', null, markSpan('added'), ' ' + gword(g)); }),
        gd.removed.map(function (g) { return h('li', null, markSpan('removed'), ' ' + gword(g)); }),
        gd.changed.map(function (x) { return h('li', null, markSpan('changed'), ' ' + gword(x.new), h('div', { class: 'meta' }, '違い: ' + x.kinds.map(function (k) { return GOALKIND[k] || k; }).join('、')), x.kinds.indexOf('title') >= 0 ? twoside('題名', x.old.title, x.new.title) : null, x.kinds.indexOf('about') >= 0 ? twoside('説明文', x.old.about, x.new.about) : null); }),
        df.links.map(function (l) { return h('li', null, markSpan('changed'), ' ' + l.key[2] + ' を挙げる項目: ' + (l.old.join('、') || 'なし') + ' → ' + (l.new.join('、') || 'なし')); })));
    }
    w.appendChild(h('h2', null, '定義・定理の違い'));
    function own(n) { var e = P.index.get(n), o = P.oldDecl.get(n); return e ? e[2] === 0 : !!(o && o.written); }
    // display vocabulary (words of readings; Lean decides which declarations are such) is listed apart from the specification
    var disp = new Set(dc.display || []);
    function list(title, names, note) {
      var mine = names.filter(function (n) { return own(n) && !disp.has(n); });
      w.appendChild(h('h3', null, title + ' ' + mine.length + ' 件'));
      if (note) w.appendChild(h('p', { class: 'meta' }, note));
      if (mine.length) w.appendChild(h('ul', { class: 'names' }, mine.map(function (n) { return h('li', null, P.index.has(n) ? link(declRoute(P, n), null, n) : n, P.declKinds.get(n) && P.declKinds.get(n).indexOf('premises') >= 0 ? h('span', { class: 'warn-i' }, ' 前提の変更') : null); })));
    }
    list('内容（証明の対象）が変更された宣言', dc.changed, '前提が変わった宣言には印を付ける。前提の追加・変更は、保証される範囲が狭くなっている可能性がある（証明されていないので断定しない）。');
    list('追加された宣言', dc.added); list('削除された宣言', dc.removed);
    var dv = (dc.display || []).filter(own);
    if (dv.length) {
      w.appendChild(h('h3', null, '表示用の語彙の追加・変更・削除 ' + dv.length + ' 件'));
      w.appendChild(h('p', { class: 'meta' }, '読み下しの言葉や変数の呼び名など、命題を人に読ませるための宣言。検証はこれを読まず、証明の対象は変わらない（読み下しの文は変わりうる）。'));
      w.appendChild(fold('一覧を開く', function () { return h('ul', { class: 'names' }, dv.map(function (n) { return h('li', null, P.index.has(n) ? link(declRoute(P, n), null, n) : n, ' ', markSpan(dc.added.indexOf(n) >= 0 ? 'added' : dc.removed.indexOf(n) >= 0 ? 'removed' : 'changed')); })); }, 'sm'));
    }
    var textOnly = P.diff.textChanges.filter(function (t) { return !P.declMark.get(t.name); });
    // the requirements whose listed propositions changed only in their titles or texts (by the statements they list)
    var tset = new Set(textOnly.filter(function (t) { return t.title; }).map(function (t) { return t.name; })), byReq = [];
    P.cat.requirements.forEach(function (r) { var ns = r.statements.filter(function (x) { return x.name && tset.has(x.name); }).map(function (x) { return x.name; }); if (ns.length) byReq.push([r, ns]); });
    if (byReq.length) {
      w.appendChild(h('h3', null, '命題の題名だけが変わった要件 ' + byReq.length + ' 件'));
      w.appendChild(h('p', { class: 'meta' }, '命題の内容は同じで、題名（人向けの見出し）が違う。題名が命題を正しく言い表しているかは、要件のページで読み下しと見比べる。'));
      w.appendChild(h('ul', { class: 'dl' }, byReq.map(function (x) {
        var it = x[0].item;
        return h('li', null, h('span', { class: 'rid' }, it.id), h('span', { class: 'meta' }, '［' + (it.target || '対象なし') + '］'), ' ', link(reqRoute(P, x[0]), null, it.title || '（題名なし）'),
          h('div', { class: 'meta' }, '題名が変わった命題: ', x[1].map(function (n, i) { return [i ? '、' : '', h('code', null, short(n))]; })));
      })));
    }
    if (textOnly.length) {
      w.appendChild(h('h3', null, '表示だけの変更（内容は同じで、題名・説明文・原文だけが違う）' + textOnly.length + ' 件'));
      w.appendChild(h('ul', { class: 'names' }, textOnly.map(function (t) { return h('li', null, link(declRoute(P, t.name), null, t.name), h('span', { class: 'meta' }, ' ' + [t.title ? '題名' : '', t.doc ? '説明文' : '', t.source ? '原文' : ''].filter(Boolean).join('・') + (t.spaceOnly ? '（空白のみ）' : ''))); })));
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
          h('td', null, P.index.has(x[4]) ? termBtn(P, { k: 'decl', name: x[4] }, short(x[4]), 'code') : h('code', null, x[4])), h('td', { class: 'meta' }, x[5] ? '仕様の作者' : 'Flowtract')));
      });
      w.appendChild(h('h2', null, '言葉（' + P.rd.phrases.length + '）'));
      w.appendChild(h('div', { class: 'scroll' }, tb));
      var wt = h('table', { class: 'st' }, h('tr', null, h('th', null, '論理の言い方'), h('th', null, '説明')));
      P.rd.words.forEach(function (x) { wt.appendChild(h('tr', null, h('td', { class: 'tmpl' }, x[1]), h('td', null, x[2] || none()))); });
      w.appendChild(h('h2', null, '論理の言い方（' + P.rd.words.length + '）'));
      w.appendChild(h('div', { class: 'scroll' }, wt));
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
      h('p', null, '検証結果は、利用者が verify --save-result で保存し、docs --results で与えたときだけ表示する。保存された結果は、ドキュメントを作った時点の対象と照合した結果（一致・再検証が必要・確認できない）と一緒に示す。照合は検証のやり直しではない。反例は形式モデルの上で確認されたもので、実際の BigQuery で観測されたデータではない。'),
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
  /* The reading position of every page is kept in its own history entry, so that Back returns to it (also on a page
   * reached by an address with a condition, whose anchor would otherwise win). Only a drawn page records its position. */
  var drawn = null, scrollTimer = null;
  window.addEventListener('scroll', function () {
    if (scrollTimer) return;
    scrollTimer = setTimeout(function () {
      scrollTimer = null;
      if (drawn !== location.hash) return;
      try { history.replaceState({ y: window.scrollY, h: location.hash }, ''); } catch (e) { /* the position is not kept */ }
    }, 150);
  });
  function show() {
    drawn = null;
    var leftY = window.scrollY;
    var back = history.state && history.state.h === location.hash && typeof history.state.y === 'number' ? history.state.y : null;
    var my = ++turn, raw = location.hash.replace(/^#\/?/, ''), q = '', qi = raw.indexOf('?');
    if (qi >= 0) { q = raw.slice(qi + 1); raw = raw.slice(0, qi); }
    var parts = raw === '' ? [] : raw.split('/').map(function (x) { try { return decodeURIComponent(x); } catch (e) { return ''; } });
    if (panel && panel.isOpen()) panel.hide();
    // leaving the overview keeps its scroll position for the way back
    if (lastRoute && lastRoute.home && projects[lastRoute.home]) projects[lastRoute.home].then(function (P) { stateOf(P).y = leftY; saveState(P); });
    lastRoute = null;
    if (parts[0] === 'selftest') { selftest(); return; }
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
        if (found.length === 1) { cur = found[0].n; here = 'req'; cond = parts[4] && /^[0-9]+$/.test(parts[4]) ? Number(parts[4]) : null; page = reqPage(P, found[0], cond); }
        else if (found.length > 1) page = h('article', null, h('h1', null, parts[3]), h('p', null, 'この識別子の要件は複数ある（検証対象が違う）。'), h('ul', null, found.map(function (q0) { return h('li', null, link(reqRoute(P, q0), null, (q0.item.target || '対象なし') + ' — ' + q0.item.title)); })));
      }
      else if (v === 'r' && (n === 4 || n === 5)) {
        var r = P.cat.requirements[Number(parts[3])];
        if (r && String(Number(parts[3])) === parts[3]) {
          cur = r.n; here = 'req';
          if (parts[4] === 'diff' && P.diff) page = h('article', null, h('p', { class: 'crumb' }, link(reqRoute(P, r), null, r.item.id + ' ' + r.item.title), ' › 差分'), h('h1', null, h('span', { class: 'rid' }, r.item.id), r.item.title), reqDiff(P, r));
          else { cond = parts[4] && /^[0-9]+$/.test(parts[4]) ? Number(parts[4]) : null; page = reqPage(P, r, cond); }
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
        if (back != null && here !== 'home') {
          // coming back to a page seen before: its reading position, after its readings are drawn
          Promise.resolve(pg && pg.ready).then(function () { if (my === turn) { window.scrollTo(0, back); drawn = location.hash; } });
          main.focus({ preventScroll: true });
          return;
        }
        Promise.resolve(pg && pg.ready).then(function () { if (my === turn) drawn = location.hash; });
        if (cond == null) {
          if (pg && pg.sfocus && document.getElementById(pg.sfocus)) document.getElementById(pg.sfocus).scrollIntoView();
          else if (pg && pg.tfocus) { var te = Array.prototype.filter.call(main.querySelectorAll('[data-t]'), function (e) { return e.getAttribute('data-t') === pg.tfocus; })[0]; if (te) te.scrollIntoView(); }
          else if (pg && pg.gfocus) { var e = main.querySelector('[data-k="g:' + pg.gfocus + '"]'); if (e) e.scrollIntoView({ block: 'center' }); }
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
  /* The states drawn on the page against the `status` data: every drawn state names what it is about (data-of), and
   * its state (data-st) must be the one the data gives — a present state only from a saved result that corresponds,
   * a record (data-rec) only from the record of one that does not — and its words must say it. */
  function stateTables(P) {
    var present = new Map(), recorded = new Map();
    ((P.status && P.status.targets) || []).forEach(function (t) {
      function fill(m, reqs, ne) {
        (reqs || []).forEach(function (r) {
          var tg = r.key[0], id = r.key[1];
          m.set(['r', tg, id].join('|'), r.status);
          (r.conditions || []).forEach(function (c) {
            m.set(['c', tg, id, c.index].join('|'), c.status);
            (c.propositions || []).forEach(function (q) { m.set(['p', tg, id, c.index, q.position].join('|'), q.status); });
          });
        });
        if (ne != null) m.set(['n', t.target].join('|'), ne);
      }
      if (t.correspondence === 'corresponds') fill(present, t.requirements, t.normalExecution);
      else if (t.recorded) fill(recorded, t.recorded.requirements, t.recorded.normalExecution);
    });
    // whether a saved run established its verification: present only for a saved result that corresponds
    (P.results || []).forEach(function (sr) {
      (sr.correspondence === 'corresponds' ? present : recorded).set(['e', sr.target].join('|'), resOf(sr).established === true ? 'established' : 'notEstablished');
    });
    return { present: present, recorded: recorded };
  }
  function checkStates(P, root, where, bad, result) {
    var T = stateTables(P), seen = new Set();
    Array.prototype.forEach.call(root.querySelectorAll('[data-of]'), function (e) {
      var of = e.getAttribute('data-of'), st = e.getAttribute('data-st'), rec = e.getAttribute('data-rec') === '1';
      var want = (rec ? T.recorded : T.present).get(of), text = e.textContent;
      result.states++;
      if (want === undefined) { bad.push(where + ': a state drawn for ' + of + (rec ? ' (record)' : '') + ' that the data does not give'); return; }
      if (want !== st) bad.push(where + ': ' + of + ' drawn as ' + st + ', the data gives ' + want);
      var word = of.charAt(0) === 'e' ? (want === 'established' ? '検証が成立' : '成立していない')
        : e.classList.contains('gl') ? GLYPH[want] : (of.charAt(0) === 'p' || of.charAt(0) === 'n' ? VERDICT : REQSTATE)[want];
      if (text.indexOf(word) < 0) bad.push(where + ': ' + of + ' does not say ' + word);
      if (rec !== (text.indexOf('保存時の記録') >= 0)) bad.push(where + ': ' + of + (rec ? ' a record not marked as one' : ' a present state marked as a record'));
      if (!rec) seen.add(of);
    });
    // every element drawn like a state names what it is about; an untagged one may only be a fact that is not a state of
    // proof (data-fact: whether a condition has propositions) or the marker of a saved result that does not correspond,
    // and neither carries the words of a state of proof
    Array.prototype.forEach.call(root.querySelectorAll('.stv, .gl'), function (e) {
      if (e.hasAttribute('data-of')) return;
      result.states++;
      var text = e.textContent;
      if (!e.hasAttribute('data-fact') && !e.classList.contains('stale')) bad.push(where + ': a state drawn without saying what it is about: ' + text);
      else if (PROOFWORDS.some(function (w) { return text.indexOf(w) >= 0; }) || (e.classList.contains('gl') && !e.classList.contains('stale'))) bad.push(where + ': a fact or a marker drawn with the words of a state of proof: ' + text);
    });
    return seen;
  }
  var PROOFWORDS = ['証明済み', '未証明', '反例あり', '検証が成立', '成立していない'];
  function waitLoaded(e) {
    return new Promise(function (ok) { setTimeout(ok, 0); }).then(function wait() {
      if (e.querySelector('.loading')) return new Promise(function (ok) { setTimeout(ok, 5); }).then(wait);
    });
  }
  function selftest() {
    main.textContent = '';
    var out = h('pre', { id: 'selftest' }, 'running'), stage = h('div', { class: 'stage' });
    main.appendChild(out); main.appendChild(stage);
    var result = { readings: 0, lines: 0, none: 0, part: 0, pages: 0, pageReadings: 0, listed: 0, panels: 0, varParts: 0, overviews: 0, states: 0, mismatches: [] };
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
          checkStates(P, ov, p.id + ' overview', bad, result);
          // every present state of a requirement is drawn in the list and in the side bar
          var rl = reqsPage(P); stage.appendChild(rl);
          var T = stateTables(P), inList = checkStates(P, rl, p.id + ' list', bad, result);
          sideFor(P, 'reqs', null); var inSide = checkStates(P, side, p.id + ' side', bad, result);
          T.present.forEach(function (v, k) { if (k.charAt(0) === 'r') { if (!inList.has(k)) bad.push(p.id + ' list: the state of ' + k + ' is not drawn'); if (!inSide.has(k)) bad.push(p.id + ' side: the state of ' + k + ' is not drawn'); } });
          if (P.diff) stage.appendChild(diffPage(P)); stage.appendChild(refPage(P)); stage.appendChild(refPage(P, 'sym'));
          stage.textContent = '';
          return P.cat.requirements.reduce(function (acc, r) {
            return acc.then(function () {
              var pg = reqPage(P, r, null), holder = h('div'); holder.appendChild(pg); main.appendChild(holder);
              result.pages++;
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
                var props = holder.querySelectorAll('.prop:not(.dprop)');
                if (props.length !== want) bad.push(p.id + ' page ' + r.n + ': ' + props.length + ' propositions drawn, ' + want + ' listed');
                result.listed += want;
                var jobs = Array.prototype.map.call(props, function (pr) {
                  var nmEl = pr.querySelector('.ph .ln') || (pr.parentNode.querySelector('.pwh .ln')), nm = nmEl ? nmEl.textContent : '', rd = pr.querySelector('.rd');
                  return readingOf(P, nm).then(function (R) {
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

  /* ---------- start ---------- */
  load('projects.json', true).then(function (l) {
    LIST = l; frame();
    window.addEventListener('hashchange', show);
    show();
  }, function (e) { document.getElementById('app').textContent = String(e && e.message || e); });
})();

/* Viewer prototype of E5-B — shell: permanent prototype banner, navigation (resizable), reader level,
 * router on the URL fragment, in-page table of contents. */
'use strict';
var NAV = [
  ['試作', [[route(''), '入口（レビュー対象の画面）']]],
  ['A. Flowtract 自身の形式仕様', [[route('p', 'flowtract'), '概要と目的のツリー'], [route('p', 'flowtract', 'req', 'REQ-01'), 'REQ-01 要件の作成の材料'], [route('p', 'flowtract', 'req', 'REQ-08'), 'REQ-08 証明の検査と正常実行'], [route('readings'), '読み下しの強い例と弱い例']]],
  ['B. 検証が成立したパイプライン', [[route('p', 'shop'), '検証結果の概要'], [route('p', 'shop', 'reqs'), '要件・条件・形式命題'], [route('p', 'shop', 'normal'), '正常実行'], [route('p', 'shop', 'premises'), '外部前提'],
    [route('p', 'shop', 'pipeline'), '依存関係'], [route('p', 'shop', 'examples'), '具体例の判定'], [route('p', 'shop', 'scope'), '保証の範囲と信頼境界'], [route('p', 'shop', 'saved'), '保存された検証結果']]],
  ['C. 反例のあるパイプライン', [[route('p', 'cx-filter'), '例 1 の概要（業務要件の違反）'], [route('p', 'cx-filter', 'cx', '0'), '例 1 の反例'], [route('p', 'cx-overflow'), '例 2 の概要（正常実行の失敗）'], [route('p', 'cx-overflow', 'cx', '0'), '例 2 の反例'],
    [route('p', 'cx-guarded', 'cx', '0'), '例 3 の反例（モデルの限界）'], [route('p', 'cx-guarded-cause', 'cx', '0'), '例 3b の反例（原因を述べたもの）']]],
  ['D. 変更差分', [[route('diff'), '変更前後の比較（仮の例）']]],
  ['参照', [[route('ref', 'states'), '状態の見方'], [route('ref', 'notation'), '記号と Lean 固有記法'], [route('hostile'), '安全性の確認']]]
];
function parse() {
  var hash = window.location.hash || '#/', qi = hash.indexOf('?'), path = qi < 0 ? hash : hash.slice(0, qi), q = Object.create(null);
  if (qi >= 0) hash.slice(qi + 1).split('&').forEach(function (kvp) { var i = kvp.indexOf('='); if (i > 0) { try { q[decodeURIComponent(kvp.slice(0, i))] = decodeURIComponent(kvp.slice(i + 1)); } catch (e) { /* ignore a broken part */ } } });
  var parts = path.replace(/^#\/?/, '').split('/').filter(function (x) { return x !== ''; }).map(function (x) { try { return decodeURIComponent(x); } catch (e) { return x; } });
  return { path: path, parts: parts, q: q };
}
function resolve(r) {
  var p = r.parts;
  if (!p.length) return pageHome();
  if (p[0] === 'diff') return pageDiff();
  if (p[0] === 'hostile') return pageHostile();
  if (p[0] === 'readings') return pageReadings();
  if (p[0] === 'ref') return p[1] === 'notation' ? pageNotation() : pageStates();
  if (p[0] === 'p' && p[1] === 'flowtract') return p[2] === 'req' ? pageSpecReq(p[3], r.q) : pageSpec();
  if (p[0] === 'p' && pipe(p[1])) {
    switch (p[2]) {
      case 'reqs': return pagePipeReqs(p[1], r.q);
      case 'normal': return pagePipeNormal(p[1]);
      case 'premises': return pagePipePremises(p[1]);
      case 'pipeline': return pagePipePipeline(p[1]);
      case 'examples': return pagePipeExamples(p[1]);
      case 'cx': return pagePipeCx(p[1], /^[0-9]{1,4}$/.test(p[3] || '0') ? (p[3] || '0') : '-1');
      case 'scope': return pagePipeScope(p[1]);
      case 'saved': return pagePipeSaved(p[1]);
      default: return pagePipe(p[1]);
    }
  }
  return { title: 'ページが無い', crumbs: [[route(''), '入口']], body: h('p', null, 'この経路に当たる画面は無い。') };
}
var root = h('div', { class: 'app' });
document.body.appendChild(root);
var spy = null;
function render() {
  var r = parse(), page, keepScroll = r.path === state.route ? window.scrollY : null;
  state.route = r.path;
  try { page = resolve(r); } catch (e) { page = { title: '表示できない', crumbs: [[route(''), '入口']], body: h('p', null, 'この画面を表示できない（この試作のデータに無い項目を指しているか、データの形が想定と違う）。') }; }
  root.textContent = '';
  document.title = visible('【試作】' + page.title + ' — Flowtract ビューワー E5-B');
  /* the banner is part of every screen and cannot be dismissed */
  root.appendChild(h('div', { class: 'banner', role: 'note' }, h('strong', null, '試作（プロトタイプ）'), ' — 本番の要件カタログではありません。画面と情報設計のレビュー用。',
    h('span', { class: 'banner-s' }, '実データと仮データは、項目ごとの印で区別しています。')));
  var navOpen = h('button', { type: 'button', class: 'nav-open', 'aria-label': 'ナビゲーションを開く', onclick: function () { document.body.classList.toggle('nav-shown'); } }, '☰ 目次');
  var levels = h('div', { class: 'levels', role: 'group', 'aria-label': '最初に開く詳しさ' }, h('span', { class: 'levels-k' }, '最初に開く詳しさ'));
  [1, 2, 3].forEach(function (l) {
    levels.appendChild(h('button', { type: 'button', class: 'chip' + (state.level === l ? ' on' : ''), 'aria-pressed': String(state.level === l), title: l === 1 ? '業務担当者: 言葉の条件、具体例、保証の範囲' : l === 2 ? 'データ開発者: 加えて SQL、前提、判定の根拠' : '形式仕様の専門家: 加えて数式の詳細、定義、Lean の表記',
      onclick: function () { state.level = l; remember(); render(); } }, LEVEL[l]));
  });
  var bc = h('nav', { class: 'crumbs', 'aria-label': '現在地' });
  (page.crumbs || []).forEach(function (c) { bc.appendChild(link(c[0], c[1])); bc.appendChild(h('span', { 'aria-hidden': 'true' }, ' › ')); });
  root.appendChild(h('header', { class: 'top' }, navOpen, bc, levels));

  var nav = h('nav', { class: 'nav', 'aria-label': '画面の一覧' });
  NAV.forEach(function (g) {
    nav.appendChild(h('div', { class: 'nav-g' }, g[0]));
    var ul = h('ul');
    g[1].forEach(function (it) { ul.appendChild(h('li', null, h('a', { href: it[0], class: it[0] === r.path || (it[0] === '#/' && r.path === '#') ? 'cur' : null, 'aria-current': it[0] === r.path ? 'page' : null }, it[1]))); });
    nav.appendChild(ul);
  });
  if (state.nav) nav.style.width = state.nav + 'px';
  var grip = h('div', { class: 'grip', role: 'separator', 'aria-orientation': 'vertical', title: 'ドラッグで幅を変える' });
  grip.addEventListener('mousedown', function (ev) {
    ev.preventDefault();
    function move(e) { state.nav = Math.max(180, Math.min(520, e.clientX)); nav.style.width = state.nav + 'px'; }
    function up() { document.removeEventListener('mousemove', move); document.removeEventListener('mouseup', up); remember(); }
    document.addEventListener('mousemove', move); document.addEventListener('mouseup', up);
  });
  var doc = h('main', { class: 'doc' }, h('h1', null, page.title), page.body);
  var toc = h('aside', { class: 'toc', 'aria-label': 'このページの内容' });
  root.appendChild(h('div', { class: 'cols' }, nav, grip, doc, toc));
  document.body.classList.remove('nav-shown');

  /* in-page table of contents from the sections and headings of the page */
  var heads = doc.querySelectorAll('details.sec, h2[id], details.cond, section.req'), list = h('ul'), map = [];
  Array.prototype.forEach.call(heads, function (el) {
    var label = el.matches('details.sec') ? el.querySelector('.sec-t').textContent : el.matches('details.cond') ? el.querySelector('.cond-n').textContent + ' ' + el.querySelector('.cond-t').textContent.slice(0, 22)
      : el.matches('section.req') ? el.querySelector('.req-id').textContent : el.firstChild.textContent;
    if (!el.id || (el.matches('details.sec') && el.closest('.stmt, .cond'))) return;
    var a = h('a', { href: '#', class: el.matches('details.cond') ? 'toc-sub' : null }, label);
    a.addEventListener('click', function (ev) { ev.preventDefault(); if (el.tagName === 'DETAILS') el.open = true; el.scrollIntoView({ block: 'start' }); });
    list.appendChild(h('li', null, a)); map.push([el, a]);
  });
  if (map.length > 1) { toc.appendChild(h('div', { class: 'toc-k' }, 'このページの内容')); toc.appendChild(list); }
  if (spy) spy.disconnect();
  if (window.IntersectionObserver && map.length > 1) {
    spy = new IntersectionObserver(function (es) {
      es.forEach(function (e) { if (e.isIntersecting) map.forEach(function (m) { m[1].classList.toggle('cur', m[0] === e.target); }); });
    }, { rootMargin: '-80px 0px -70% 0px' });
    map.forEach(function (m) { spy.observe(m[0]); });
  }
  if (keepScroll != null) window.scrollTo(0, keepScroll);
  else if (page.focus && document.getElementById(page.focus)) document.getElementById(page.focus).scrollIntoView({ block: 'start' });
  else window.scrollTo(0, 0);
}
window.addEventListener('hashchange', render);
render();
/* layout only: keep an opened provenance note inside the window (toggle does not bubble, so it is captured) */
document.addEventListener('toggle', function (ev) {
  var d = ev.target, b, r, w = document.documentElement.clientWidth;
  if (!d || !d.classList || !d.classList.contains('prov')) return;
  d.classList.remove('prov-flip'); d.classList.remove('prov-flow');
  if (!d.open) return;
  b = d.querySelector('.prov-body'); if (!b) return;
  r = b.getBoundingClientRect();
  if (r.right > w) { d.classList.add('prov-flip'); r = b.getBoundingClientRect(); if (r.left < 0 || r.right > w) { d.classList.remove('prov-flip'); d.classList.add('prov-flow'); } }
}, true);

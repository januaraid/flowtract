/* Viewer prototype of E5-B — core: data, DOM helpers, provenance labels, state marks.
 *
 * Safety rules of the page (the same as the product page):
 *  - the data are untrusted text. The DOM is built with createElement and text nodes only; no markup is
 *    ever assigned from a string, nothing is evaluated;
 *  - no string of the data becomes a link target: the only links are routes inside this page, built here,
 *    with every data-derived part passed through encodeURIComponent;
 *  - attributes set from data are limited to data-* values and title texts, set through the DOM API.
 */
'use strict';
/* Every object of the data is made an object without a prototype: a lookup by a name that comes from the
 * data or from the address (`constructor`, `__proto__`, `toString`) finds only what the data really hold. */
var D = JSON.parse(document.getElementById('data').textContent, function (k, v) {
  if (v && typeof v === 'object' && !Array.isArray(v)) { var o = Object.create(null), n; for (n in v) if (Object.prototype.hasOwnProperty.call(v, n)) o[n] = v[n]; return o; }
  return v;
});
/* The same for the fixed tables of the page that are looked up by a value of the data. */
function M(o) { var m = Object.create(null), k; for (k in o) if (Object.prototype.hasOwnProperty.call(o, k)) m[k] = o[k]; return m; }
function has(m, k) { return m != null && typeof k === 'string' && Object.prototype.hasOwnProperty.call(m, k); }
/* A value of the data never becomes part of a class name or of another attribute as it is: it selects one
 * of the fixed names of `allowed`, and an unknown value selects the neutral `other`. */
function pick(allowed, v, other) { return has(allowed, v) ? allowed[v] : other; }
function safeId(s) { return String(s).replace(/[^A-Za-z0-9_.\-]/g, function (c) { return '_' + c.charCodeAt(0).toString(16) + '_'; }); }
var state = { level: 2, variant: {}, fresh: 'unchecked', route: '' };
try {
  var saved = JSON.parse(window.localStorage.getItem('flowtract-e5-prototype') || '{}');
  if (saved.level >= 1 && saved.level <= 3) state.level = saved.level;
  if (typeof saved.nav === 'number') state.nav = saved.nav;
} catch (e) { /* storage is optional */ }
function remember() {
  try { window.localStorage.setItem('flowtract-e5-prototype', JSON.stringify({ level: state.level, nav: state.nav })); } catch (e) { /* optional */ }
}

/* Bidirectional control characters and characters without width are shown as visible marks: they must not
 * reorder or hide what a reviewer reads. */
var INVIS = /[\u200B-\u200F\u202A-\u202E\u2060-\u2069\u061C\uFEFF\u00AD]/;
function invisName(c) { return 'U+' + ('0000' + c.charCodeAt(0).toString(16).toUpperCase()).slice(-4); }
/* for places that hold plain text only (the title of the document, a title attribute) */
function visible(s) { return String(s).replace(new RegExp(INVIS.source, 'g'), function (c) { return '\u27E6' + invisName(c) + '\u27E7'; }); }
function textInto(parent, s) {
  s = String(s);
  if (!INVIS.test(s)) { parent.appendChild(document.createTextNode(s)); return; }
  var buf = '', i, c, m;
  for (i = 0; i < s.length; i++) {
    c = s.charAt(i);
    if (INVIS.test(c)) {
      if (buf) { parent.appendChild(document.createTextNode(buf)); buf = ''; }
      m = document.createElement('span');
      m.className = 'ctl';
      m.title = '双方向制御文字、または幅の無い文字。印として表示している';
      m.appendChild(document.createTextNode(invisName(c)));
      parent.appendChild(m);
    } else buf += c;
  }
  if (buf) parent.appendChild(document.createTextNode(buf));
}
function add(e, c) {
  if (c == null) return;
  if (c === true || c === false) c = String(c);   /* a boolean of the data is a value to show, not an absent child */
  if (Array.isArray(c)) { c.forEach(function (x) { add(e, x); }); return; }
  if (c instanceof Node) e.appendChild(c); else textInto(e, c);
}
/* h('div', {class: 'x'}, children...). `href` accepts routes of this page only. */
function h(tag, attrs) {
  var e = document.createElement(tag), k, i;
  if (attrs) for (k in attrs) {
    if (attrs[k] == null || attrs[k] === false) continue;
    if (k === 'class') e.className = attrs[k];
    else if (k === 'onclick') e.addEventListener('click', attrs[k]);
    else if (k === 'href') { if (String(attrs[k]).charAt(0) === '#') e.setAttribute('href', attrs[k]); }
    else if (k === 'open') e.open = true;
    else e.setAttribute(k, visible(attrs[k]));
  }
  for (i = 2; i < arguments.length; i++) add(e, arguments[i]);
  return e;
}
function route() { return '#/' + Array.prototype.map.call(arguments, encodeURIComponent).join('/'); }
function link(href, text, cls) { return h('a', { href: href, class: cls || null }, text); }

/* Docstring text: paragraphs, bullets, `code` and **strong** — all as text nodes. */
function inline(parent, s) {
  var re = /(`[^`]+`|\*\*[^*]+\*\*)/g, last = 0, m;
  while ((m = re.exec(s))) {
    if (m.index > last) add(parent, s.slice(last, m.index));
    if (m[0].charAt(0) === '`') parent.appendChild(h('code', null, m[0].slice(1, -1)));
    else parent.appendChild(h('strong', null, m[0].slice(2, -2)));
    last = m.index + m[0].length;
  }
  if (last < s.length) add(parent, s.slice(last));
  return parent;
}
function rich(s, cls) {
  var box = h('div', { class: 'rich' + (cls ? ' ' + cls : '') }), ul = null;
  String(s || '').split(/\n\s*\n/).forEach(function (para) {
    var lines = para.split('\n'), buf = [];
    function flush() { if (buf.length) { box.appendChild(inline(h('p'), buf.join(' '))); buf = []; } }
    lines.forEach(function (ln) {
      var m = /^\s*[*-]\s+(.*)$/.exec(ln);
      if (m) { flush(); if (!ul) { ul = h('ul'); box.appendChild(ul); } ul.appendChild(inline(h('li'), m[1])); }
      else { ul = null; buf.push(ln.trim()); }
    });
    flush(); ul = null;
  });
  return box;
}
/* A long text is shown in part first: the page stays readable whatever the data contain. */
function longText(s, limit) {
  s = String(s == null ? '' : s); limit = limit || 480;
  if (s.length <= limit) return h('span', { class: 'wrap' }, s);
  var box = h('span', { class: 'wrap' }), shown = h('span', null, s.slice(0, limit)), rest = null;
  var btn = h('button', { class: 'more', type: 'button', onclick: function () {
    if (!rest) { rest = h('span', null, s.slice(limit)); box.insertBefore(rest, btn); btn.textContent = '（たたむ）'; }
    else { box.removeChild(rest); rest = null; btn.textContent = '… 続きを表示（全 ' + s.length + ' 文字）'; }
  } }, '… 続きを表示（全 ' + s.length + ' 文字）');
  add(box, [shown, btn]);
  return box;
}

/* ---- provenance: every block says whether it is real output of the product or mock data ---- */
var REV = String(D.revision).slice(0, 7);
/* said wherever a report of the product is shown: of which commit it is, and that nothing compares it with a later product */
var REPORT_AGE = '埋め込んだ報告とカタログデータは、コミット ' + REV + ' から作った製品の出力である。それより後に製品（報告の形式、信頼境界の文、意味論のダイジェストなど）が変わっていても、この試作のページは何も比べていない。';
var PROV = M({
  catalog: ['real', 'このリポジトリの形式仕様のカタログデータ', 'flowtract-dev catalog --requirements formal --out … --generator flowtract-model --revision ' + REV + '（コミット ' + REV + '）' + ' ' + REPORT_AGE],
  shopCatalog: ['real', 'フィクスチャ testdata/shop の Lean プロジェクトのカタログデータ', 'flowtract-dev catalog --requirements testdata/shop/dataform/flowtract …（コミット ' + REV + '）' + ' ' + REPORT_AGE],
  shopSource: ['real', 'フィクスチャの Lean の原文（Shop/Requirements.lean の要件体系の文字列）と、Dataform のコンパイル結果の SQL', 'testdata/shop/dataform/flowtract/Shop/Requirements.lean、testdata/shop/artifacts/real/dataform/compile.json（コミット ' + REV + '）'],
  reportValid: ['real', '実際の verify の報告（Dataform の実コンパイル結果、Shop.systems）', 'flowtract-dev verify … --framework dataform --dialect googlesql --engine bigquery --project <fixture> --compiled testdata/shop/artifacts/real/dataform/compile.json --target flowtract-fixture.mart.valid_orders --format json（コミット ' + REV + '、prototype/viewer-e5/collect_real.py）' + ' ' + REPORT_AGE],
  reportScene: ['real', '実際の verify の報告。SQL を差し替えたコンパイル結果（Dataform の出力ではない）と、反例を書いた Lean ファイルに対する実行', 'scripts/check_counterexample.py の場面の生成処理をそのまま使用（prototype/viewer-e5/collect_real.py、コミット ' + REV + '）' + ' ' + REPORT_AGE],
  reportScene9: ['real', '実際の verify の報告。フィクスチャの小さな要件体系に前提を 1 つ足し、SQL を差し替えたプロジェクト（Dataform の出力ではない）に対する実行', 'scripts/check_counterexample.py の場面 9 が作るプロジェクトに対する flowtract-dev verify … --format json（コミット ' + REV + '）。prototype/viewer-e5/collect_real.py が報告をそのまま保存する' + ' ' + REPORT_AGE],
  translate: ['real', '実際の translate の答え（依存閉包、外部入力のスキーマ）', 'flowtract-dev translate … --target flowtract-fixture.mart.valid_orders --format json（コミット ' + REV + '）' + ' ' + REPORT_AGE],
  mockScene: ['mock', '利用シーン（試作用に人が書いた文。Lean に書く規約はまだ無い）', 'prototype/viewer-e5/data/mock/scenes.json'],
  readback: ['real', '機械的に導出した読み下し（調査用の試作の出力。製品機能ではない）', 'research/readback の出力 readings.json（コミット 827c2ad。4 回の独立レビューの指摘への対応後の、5 つ目の版の出力。この版に対する 5 回目の独立レビューは、真偽の違う命題が同じ文に読まれる組を見つけなかったが、直されていない指摘を残した（「読み下しの強い例と弱い例」の画面に書いてある）。レビューは証明ではなく、違う命題が違う文になるとは言えない。形式 flowtract-readback-prototype/1）。全 ' + D.readings.corpus.records + ' 件（調査の試作が自分の検査のために作った命題を含む）のうち、この試作の画面が表示する ' + Object.keys(D.readings.records).length + ' 件を埋め込んでいる。句は与えられた順にそのまま描画する'],
  realExample: ['real', '具体例の判定。調査用の試作（製品の機能ではない）が形式仕様から計算した出力', 'research/example-judgement の実行ファイル example-judgement の出力 verdicts.json（main のコミット b40c0c8。形式 flowtract-example-judgement-prototype/1）'],
  mockDiff: ['mock', '変更前後の比較（変更も結果も架空）', 'prototype/viewer-e5/data/mock/diff.json'],
  mockOverlay: ['mock', '実データに無い項目を、表示の確認のために足したもの', 'prototype/viewer-e5/data/mock/overlays.json'],
  mockRef: ['mock', 'Lean 固有記法の説明（試作用の文面）', 'prototype/viewer-e5/data/mock/leanref.json'],
  mockHostile: ['mock', '安全性の確認用の文字列', 'prototype/viewer-e5/data/mock/hostile.json'],
  uiText: ['ui', 'ビューワーの固定の文面（試作の文案）', '報告の種別（コード）ごとに、ビューワーが持つ日本語の文。報告の原文は英語で、開けば確認できる'],
  calc: ['calc', 'この試作のページのスクリプトが、表示しているデータから数えた数（製品の出力そのものではない）', '数え方は、その場に書いてある。製品では、集計は Lean の表示モデルが持つ（設計文書 §15）']
});
var PROV_LABEL = M({ real: '実データ', mock: '仮データ', ui: '固定文', calc: '試作の集計' });
var PROV_CLASS = M({ real: 'prov prov-real', mock: 'prov prov-mock', ui: 'prov prov-ui', calc: 'prov prov-calc' });
function prov(key) {
  var p = PROV[key], d = h('details', { class: pick(PROV_CLASS, p[0], 'prov') });
  d.appendChild(h('summary', { title: '出どころを表示' }, PROV_LABEL[p[0]]));
  d.appendChild(h('div', { class: 'prov-body' }, h('div', null, p[1]), h('div', { class: 'prov-how' }, p[2])));
  return d;
}
/* A block of mock data is fenced as a whole, so that no part of it can be taken for real output. */
function mockBlock(key) {
  var box = h('div', { class: 'mock' }, h('div', { class: 'mock-tag' }, prov(key), h('span', null, PROV[key][1])));
  for (var i = 1; i < arguments.length; i++) add(box, arguments[i]);
  return box;
}

/* ---- states: separate axes, each as a word with a mark (never colour alone) ---- */
var VERDICT = M({
  proved: ['✓', '証明済み', 'ok'], notProved: ['△', '未証明', 'warn'], counterexample: ['✕', '反例あり', 'bad'],
  none: ['—', '判定なし', 'off'], notProvided: ['—', '検証結果未提供', 'off'], notRun: ['—', '検証は行われなかった', 'off']
});
var ST_CLASS = M({ ok: 'st st-ok', warn: 'st st-warn', bad: 'st st-bad', off: 'st st-off', plain: 'st st-plain', saved: 'st st-saved' });
/* The plain mark of a state. A value outside the list is shown as an unknown value, in a neutral style. */
function mark(kind, label) {
  if (!has(VERDICT, kind)) return h('span', { class: 'st st-unknown' }, '不明な値: ', h('code', null, typeof kind === 'string' ? kind : JSON.stringify(kind)));
  var v = VERDICT[kind];
  return h('span', { class: ST_CLASS[v[2]] }, h('span', { class: 'st-m', 'aria-hidden': 'true' }, v[0]), label || v[1]);
}
function formalMark(yes) {
  return h('span', { class: 'st ' + (yes ? 'st-plain' : 'st-hollow') }, h('span', { class: 'st-m', 'aria-hidden': 'true' }, yes ? '■' : '□'), yes ? '形式化済み' : '未形式化');
}
var REASON = M({
  noEvidence: '証拠（証明）が与えられていない', counterexample: '形式モデル上の反例が確認された', established: '成立',
  normalExecutionNotProved: '正常実行が証明されていない', notProved: '証明されていない命題がある', unsupported: '対応範囲外', failure: '処理失敗'
});
function reasonText(r) { return has(REASON, r.code) ? REASON[r.code] : '理由のコード: ' + String(r.code); }

function info(summary, body) { return h('details', { class: 'info' }, h('summary', null, summary), h('div', { class: 'info-body' }, body)); }
function kv(rows) {
  var t = h('dl', { class: 'kv' });
  rows.forEach(function (r) { if (r && r[1] != null && r[1] !== '') { t.appendChild(h('dt', null, r[0])); t.appendChild(h('dd', null, typeof r[1] === 'boolean' ? h('code', null, String(r[1])) : r[1])); } });
  return t;
}
function english(text) { return h('details', { class: 'orig' }, h('summary', null, '報告の原文（英語）'), h('p', { lang: 'en' }, longText(text, 900))); }

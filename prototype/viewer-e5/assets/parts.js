/* Viewer prototype of E5-B — parts shared by the pages: result headline, freshness of a saved result,
 * conditions with their separate state axes, assumptions, dependency closure, counterexample. */
'use strict';
var SYSTEM = D.shop.systems[0];
var PIPE = M({
  shop: { title: '有効な注文の一覧（検証が成立した例）', report: 'valid-orders', prov: 'reportValid', sql: D.shop.sql[SYSTEM.target], sqlNote: 'Dataform の実コンパイル結果の SQL' },
  'cx-filter': { title: '反例の例 1: フィルタを外した SQL（業務要件の違反）', report: 'scene1-filter-removed', prov: 'reportScene', sql: D.shop.sceneSql['scene1-filter-removed'], sqlNote: '差し替えた SQL（Dataform の出力ではない）' },
  'cx-overflow': { title: '反例の例 2: amount_cents + 1（正常実行の失敗）', report: 'scene3-run-time-error', prov: 'reportScene', sql: D.shop.sceneSql['scene3-run-time-error'], sqlNote: '差し替えた SQL（Dataform の出力ではない）' },
  'cx-guarded': { title: '反例の例 3: フィルタが落とす行での失敗（モデルの限界。原因を述べていない反例）', report: 'scene6-row-the-filter-drops', prov: 'reportScene', sql: D.shop.sceneSql['scene6-row-the-filter-drops'], sqlNote: '差し替えた SQL（Dataform の出力ではない）' },
  'cx-guarded-cause': { title: '反例の例 3b: 同じ反例に原因を述べたもの（原因はカーネルが確認）', report: 'scene6-cause-stated', prov: 'reportScene', sql: D.shop.sceneSql['scene6-cause-stated'], sqlNote: '差し替えた SQL（Dataform の出力ではない）' }
});
function pipe(pid) { if (!has(PIPE, pid)) return null; var p = PIPE[pid]; if (!p.r) p.r = D.reports[p.report]; return p; }
function propOf(r, id) { return r.props.filter(function (p) { return p.id === id; })[0] || null; }
function shortTable(name) { return String(name).split('.').slice(1).join('.') || String(name); }

/* ---- the state of the saved report (axis 4). The prototype compares nothing: the state is chosen by hand.
 * Every piece of report content on every page goes through the functions below, so that a report that is
 * not known to be about the present object never reads as a present result. ---- */
var FRESH = M({
  unchecked: ['照合していない（試作）', 'この試作には照合の処理が無い。下に出すのは、保存された報告の内容そのままで、それが現在の形式仕様・実装についてのものかどうかは確かめていない。製品では docs が照合し、ほかの 4 つのどれかを表示する。'],
  current: ['現在の対象と一致', '保存された報告の識別情報が、カタログを作った時点の対象と一致した。今回あらためて検証したわけではない。保存された JSON は、証明の正しさも、報告が本物であることも保証しない（識別情報の欄を一致するように書き換えた JSON も、一致として表示される）。'],
  stale: ['再検証が必要', '保存された報告は、現在の対象とは別の内容についてのものである（識別情報が一致しない）。下に出すのは保存された報告が述べている内容で、現在の対象についての結果ではない。'],
  unknown: ['現在の対象との一致を確認できない', '照合に必要な識別情報が足りない。下に出すのは保存された報告が述べている内容で、現在の対象と一致するかは確認できない。現在の検証結果として扱わない。'],
  none: ['検証結果未提供', '検証結果が与えられていない。報告の内容は、どの画面にも出さない。要件のレビューは、結果なしで行える。']
});
var FRESH_CLASS = M({ unchecked: 'fresh fresh-unchecked', current: 'fresh fresh-current', stale: 'fresh fresh-stale', unknown: 'fresh fresh-unknown', none: 'fresh fresh-none' });
var QUAL = M({ current: '', unchecked: '（保存された報告のとおり。この試作は、現在の対象との照合をしていない）', stale: '（現在の対象についての結果ではない）', unknown: '（現在の対象と一致するか確認できない）' });
function freshState() { return has(FRESH, state.fresh) ? state.fresh : 'unchecked'; }
function freshBar() {
  var k0 = freshState(), f = FRESH[k0], box = h('div', { class: FRESH_CLASS[k0] });
  box.appendChild(h('div', { class: 'fresh-line' }, h('span', { class: 'fresh-k' }, '保存された報告の状態'), h('strong', null, f[0]), h('span', { class: 'fresh-t' }, f[1])));
  var sw = h('div', { class: 'fresh-sw' }, prov('mockOverlay'), h('span', null, '表示の確認用に状態を切り替える（照合の処理は無い。切り替えだけ）: '));
  Object.keys(FRESH).forEach(function (k) {
    sw.appendChild(h('button', { type: 'button', class: 'chip' + (k === k0 ? ' on' : ''), 'aria-pressed': k === k0 ? 'true' : 'false', onclick: function () { state.fresh = k; render(); } }, FRESH[k][0]));
  });
  box.appendChild(sw);
  return box;
}
function shown() { return freshState() !== 'none'; }
function isCurrent() { return freshState() === 'current'; }
function qual() { return QUAL[freshState()] || ''; }
/* a sentence that repeats what the report says */
function said(text) { return isCurrent() ? text : '保存された報告: ' + text + qual(); }
/* a verdict of the report */
function rmark(kind, label) {
  var k = freshState();
  if (k === 'none') return mark('notProvided');
  if (k === 'current' || !has(VERDICT, kind)) return mark(kind, label);
  var v = VERDICT[kind];
  if (k === 'unchecked') return h('span', { class: ST_CLASS.saved }, '報告のとおり: ', h('span', { class: 'st-m', 'aria-hidden': 'true' }, v[0]), (label || v[1]) + '（未照合）');
  return h('span', { class: ST_CLASS.saved }, '保存された報告は「' + (label || v[1]) + '」と述べている' + qual());
}
/* a coloured flag about report content (ok / warn / bad); neutral unless the report is known to be current */
function rflag(kind, sym, text) {
  var k = freshState();
  if (k === 'current') return h('span', { class: pick(ST_CLASS, kind, ST_CLASS.plain) }, h('span', { class: 'st-m', 'aria-hidden': 'true' }, sym), text);
  if (k === 'unchecked') return h('span', { class: ST_CLASS.saved }, '報告のとおり: ', h('span', { class: 'st-m', 'aria-hidden': 'true' }, sym), text + '（未照合）');
  return h('span', { class: ST_CLASS.saved }, '保存された報告: ' + text + qual());
}
/* the line put above a block of report content */
function repNote() {
  var k = freshState();
  if (k === 'current') return null;
  return h('p', { class: 'rep-note' }, k === 'unchecked' ? '以下は、保存された報告の内容そのままである。この試作は、報告が現在の形式仕様・実装と対応するかを照合していない。'
    : '以下は、保存された報告が述べている内容である' + qual() + '。');
}
/* what a page shows in place of report content when no result is given */
function noReport(what) {
  return h('p', { class: 'note-strong' }, '検証結果未提供。', what || 'この画面の内容', 'は検証の報告によるものなので、表示しない。');
}

/* ---- headline: what the result says, and beside it, with the same weight, what it does not say ---- */
function tally(r) {
  var c = { proved: 0, notProved: 0, counterexample: 0, unknown: [] };
  r.props.forEach(function (p) {
    if (p.result === 'proved') c.proved++; else if (p.result === 'notProved') c.notProved++; else if (p.result === 'counterexample') c.counterexample++;
    else c.unknown.push(typeof p.result === 'string' ? p.result : JSON.stringify(p.result));
  });
  return c;
}
function tallyText(r, c) {
  return '業務要件の命題 ' + r.props.length + ' 件: 証明済み ' + c.proved + '、未証明 ' + c.notProved + '、反例あり ' + c.counterexample + (c.unknown.length ? '、不明な値 ' + c.unknown.length + '（' + c.unknown.join('、') + '）' : '');
}
/* The premises to confirm outside, counted in distinct groups. The declared schema of an input table appears
 * in the report twice (as an assumption row and as an outside premise) and is counted once, by table; a
 * note about what a premise does NOT include (`sqlValidityScope`) is not a premise and is not counted. */
function premiseGroups(r) {
  var tables = Object.create(null), env = 0, notes = 0;
  r.assumptions.forEach(function (a) { if (a.scope === 'declaredSchema') (a.tables || []).forEach(function (t) { tables[t] = 1; }); });
  r.premises.forEach(function (x) { if (x.kind === 'inputSchema') tables[String(x.table)] = 1; else if (x.kind === 'sqlValidityScope') notes++; else env++; });
  return { author: r.stated.common.length + r.stated.individual.length, schemas: Object.keys(tables).length, env: env, notes: notes };
}
function notSaid(pid, r) {
  var g = premiseGroups(r), by = isCurrent() ? '' : '（保存された報告による数）';
  return [
    ['形式命題の無い条件', r.unformalized.length + ' 件' + by, route('p', pid, 'reqs'), r.unformalized.length ? 'この条件については、何も検証されていない。' : '報告には挙がっていない。'],
    ['外部で確認する前提', '著者が明示した前提 ' + g.author + ' 件／外部入力のスキーマの宣言 ' + g.schemas + ' 件／成果物と実行環境についての前提 ' + g.env + ' 件' + by, route('p', pid, 'premises'),
      '証明は、これらが成り立つことを前提にしている。成り立つかどうかは Flowtract の外で確かめる。' + (g.notes ? '前提に含まれないことの注記 ' + g.notes + ' 件は、数えていない。' : '')],
    ['保証の対象外', '実データ、実行環境、リリース判断', route('p', pid, 'scope'), '結果は形式モデルについてのもので、実データでの確認ではない。'],
    ['信頼境界', r.trust.length + ' 項目' + by, route('p', pid, 'scope'), '証明の外にあり、信頼している処理。']
  ];
}
function headline(pid, r) {
  var variant = state.variant.headline || 'a', k = freshState(), box;
  if (k === 'none') {
    return h('div', { class: 'head-a' }, h('div', { class: 'head-say head-off' }, h('div', { class: 'head-k' }, '検証結果'),
      h('div', { class: 'head-w' }, h('span', { class: 'st-m', 'aria-hidden': 'true' }, '—'), '検証結果未提供'),
      h('p', null, 'この対象の検証結果は与えられていない。報告の内容（判定、数、前提、反例）は表示しない。要件と条件は、結果なしでレビューできる。')));
  }
  var c = tally(r), est = r.established === true, known = est || r.established === false;
  var normalProved = !!r.normal && r.normal.result === 'proved', allProved = r.props.length > 0 && c.proved === r.props.length;
  /* the sentence is derived from the counts; when the fields of the report disagree, no sentence is made */
  var agree = known && (est ? (allProved && normalProved && r.reason.code === 'established') : !(allProved && normalProved));
  var word = est ? '検証成立' : known ? '検証不成立' : '不明な値: ' + JSON.stringify(r.established);
  var cls = !known ? 'off' : est ? 'ok' : (r.counterexamples.length ? 'bad' : 'warn');
  var sym = cls === 'ok' ? '✓' : cls === 'bad' ? '✕' : cls === 'off' ? '?' : '△';
  var sub = !agree ? null : est
    ? '形式化された命題 ' + r.props.length + ' 件がすべて証明済みで、正常実行も証明済みである（明示された前提のもとで）。'
    : '理由: ' + reasonText(r.reason) + '。';
  var disagree = agree ? null : h('p', { class: 'note-strong' }, '報告の項目が互いに食い違っている（全体の結論と、命題ごとの結果・正常実行の結果・理由のコード）。要約の文は出さない。下の項目を個別に見ること。');
  var cur = k === 'current';
  var wordNode = cur ? [h('span', { class: 'st-m', 'aria-hidden': 'true' }, sym), word]
    : ['保存された報告は「' + word + '」と述べている', h('span', { class: 'head-q' }, qual())];
  var headCls = cur && agree ? pick(M({ ok: 'head-say head-ok', bad: 'head-say head-bad', warn: 'head-say head-warn', off: 'head-say head-off' }), cls, 'head-say head-off') : 'head-say head-saved';
  var rows = notSaid(pid, r);
  var counts = [h('span', null, said(tallyText(r, c))), prov('calc')];
  var normal = ['正常実行（Flowtract が生成。業務要件とは別の命題）: ', r.normal ? rmark(r.normal.result) : '報告に無い'];
  if (variant === 'b') {
    box = h('table', { class: 'ledger' });
    box.appendChild(h('tr', null, h('th', null, '全体（この報告の結論）'), h('td', null, cur && agree ? h('span', { class: ST_CLASS[cls] }, wordNode) : h('span', { class: ST_CLASS.saved }, wordNode), ' ', sub ? said(sub) : null, disagree)));
    box.appendChild(h('tr', null, h('th', null, '業務要件の命題'), h('td', null, counts)));
    box.appendChild(h('tr', null, h('th', null, '正常実行'), h('td', null, normal)));
    rows.forEach(function (x) { box.appendChild(h('tr', null, h('th', null, x[0]), h('td', null, link(x[2], x[1]), ' — ', x[3]))); });
    return h('div', { class: 'head-b' }, box);
  }
  box = h('div', { class: 'head-a' });
  box.appendChild(h('div', { class: headCls },
    h('div', { class: 'head-k' }, cur ? 'この報告が述べていること' : '保存された報告が述べていること'),
    h('div', { class: 'head-w' }, wordNode),
    sub ? h('p', null, said(sub)) : null, disagree,
    h('ul', { class: 'head-list' }, h('li', null, counts), h('li', null, normal))));
  var no = h('div', { class: 'head-not' }, h('div', { class: 'head-k' }, 'この報告が述べていないこと'));
  var ul = h('ul', { class: 'head-list' });
  rows.forEach(function (x) { ul.appendChild(h('li', null, h('strong', null, x[0] + ': '), link(x[2], x[1]), h('span', { class: 'dim' }, ' — ' + x[3]))); });
  no.appendChild(ul);
  box.appendChild(no);
  return box;
}
function variantSwitch(key, labels) {
  var cur = state.variant[key] || 'a', box = h('div', { class: 'variant' }, h('span', null, '設計案の比較: '));
  Object.keys(labels).forEach(function (k) {
    box.appendChild(h('button', { type: 'button', class: 'chip' + (k === cur ? ' on' : ''), 'aria-pressed': k === cur ? 'true' : 'false', onclick: function () { state.variant[key] = k; render(); } }, labels[k]));
  });
  return box;
}

/* ---- the state of one condition on separate axes ---- */
function axes(formal, verdict, reasons, extra, brief) {
  var box = h('div', { class: 'axes' });
  if (!brief) {
    box.appendChild(h('div', { class: 'ax' }, h('span', { class: 'ax-k' }, '形式化'), formalMark(formal)));
    box.appendChild(h('div', { class: 'ax' }, h('span', { class: 'ax-k' }, '判定'), verdict === 'none' ? mark('none', '判定なし（命題が無い）') : rmark(verdict)));
  }
  if (shown() && reasons && reasons.length) box.appendChild(h('div', { class: 'ax' }, h('span', { class: 'ax-k' }, '理由'), h('span', null, said(reasons.map(reasonText).join('、')))));
  if (shown() && extra) box.appendChild(h('div', { class: 'ax ax-x' }, extra));
  return box;
}
function verdictOf(r, prop) { return prop ? prop.result : 'none'; }
/* A proved business postcondition speaks of the runs that succeed: said next to every such verdict, at every
 * reader level, with the report's own text. */
function partialNote(res) {
  if (!shown() || !res || res.result !== 'proved' || res.kind !== 'post' || !res.scope) return null;
  return h('div', { class: 'partial' }, '「成功した実行」についての命題である。実行が成功すること自体は、この命題は述べない（正常実行の命題が述べる）。',
    h('details', { class: 'orig' }, h('summary', null, '報告の原文（英語）'), h('p', { lang: 'en' }, res.scope)));
}

/* ---- assumptions and outside premises ---- */
var PREMISE = M({
  inputSchema: ['外部スキーマの前提', '実行環境のこのテーブルが、ここに挙げた列を、この順序・型・モードで持つ。Flowtract は実テーブルを読んでいない（Lean に宣言されたスキーマである）。'],
  noInterference: ['実行環境の前提: 閉包の外からの干渉が無い', '依存閉包の外の処理（他のアクション、フック、他のプロジェクト、手作業の変更）が、実行のあいだにこれらのテーブルを書き換えない。'],
  standardUpdate: ['実行環境の前提: 標準の更新文', 'フレームワークは、各テーブルを標準の文で作成・更新する（ノードのテーブルは、そのクエリの結果で全体が置き換えられる）。'],
  sqlValidity: ['実行環境の前提: SQL が BigQuery で有効である', 'コンパイル済みの SQL が、実行する BigQuery 環境で構文・意味解析のエラーなく受け付けられる。Flowtract は BigQuery で何も実行していない。'],
  sqlValidityScope: ['注意: 上の前提に含まれないこと', '「SQL が有効である」は、入力データに依存する実行時エラーが起きないことを含まない。それは前提ではなく、正常実行の命題として証明の対象である。割り当て、リソースの上限、権限、ジョブの障害は、その命題の対象でもない。'],
  statement: ['読み取りの前提', '']
});
var A_CLASS = M({ outside: ['外部での確認が必要', '今回成立した証明が、この前提に依存している。'], unused: ['今回の証明では未使用', '明示されているが、今回成立した証明は使っていない。前提そのものが成り立つと示されたわけではない。'], undetermined: ['使用状況が確定していない', '使われたかどうかを機械的に決められない。未使用とは言えない。'] });
var A_LI = M({ outside: 'as as-outside', unused: 'as as-unused', undetermined: 'as as-undetermined' });
var A_SCOPE = M({ common: '共通前提（要件体系の全体に掛かる。どの命題にも、正常実行にも前提となる）', individual: '個別前提（特定の命題に掛かる。その命題と、正常実行の前提となる）', declaredSchema: 'スキーマの宣言（値についての前提とは別の役割）' });
function assumptionItem(a, r) {
  var c = has(A_CLASS, a.class) ? A_CLASS[a.class] : ['不明な分類: ' + String(a.class), ''], isSchema = /^schema:/.test(a.name || '');
  return h('li', { class: pick(A_LI, a.class, 'as') },
    h('div', { class: 'as-h' }, h('strong', null, isSchema ? '外部スキーマ: ' + shortTable(String(a.name).slice(7)) : a.name),
      h('span', { class: 'st st-plain' }, c[0])),
    a.text ? h('p', null, a.text) : null,
    kv([
      ['区別', a.scope ? (has(A_SCOPE, a.scope) ? A_SCOPE[a.scope] : '不明な値: ' + String(a.scope)) : '報告に区別の情報が無い'],
      a.scope === 'individual' ? ['この前提が書かれた命題', (a.propositions || []).join('、')] : null,
      ['関係する入力テーブル', a.tables.join('、')],
      ['この前提のもとで述べられる命題', (!r && a.propositions && a.propositions.length ? a.propositions : r ? r.props.filter(function (p) { return p.stated.indexOf(a.name) >= 0; }).map(function (p) { return p.id; }).concat(r.normal && r.normal.stated.indexOf(a.name) >= 0 ? ['正常実行'] : []) : []).join('、')],
      ['分類の意味', c[1]]
    ]));
}

/* ---- the dependency closure, from what the verification already has (no lineage analysis) ---- */
function closureTree(nodes, target, sources) {
  var by = Object.create(null), src = Object.create(null);
  nodes.forEach(function (n) { by[n.name] = n; });
  (sources || []).forEach(function (s) { src[s.table || s.name] = s; });
  function item(name, seen) {
    var n = by[name], ext = !n || n.kind === 'source', li;
    var kind = ext ? '外部入力（スキーマは Lean の宣言。内容は前提）' : n.kind === 'view' ? '論理ビュー（内部。SQL がモデルに入っている）' : 'テーブル（内部。SQL がモデルに入っている）';
    li = h('li', { class: 'dep dep-' + (ext ? 'ext' : 'int') + (name === target ? ' dep-target' : '') },
      h('div', { class: 'dep-n' }, h('span', { class: 'dep-m', 'aria-hidden': 'true' }, ext ? '◇' : '◆'), h('code', null, name),
        name === target ? h('span', { class: 'st st-plain' }, '検証対象（起点）') : null),
      h('div', { class: 'dep-k' }, kind));
    if (n && n.reads && n.reads.length && seen.indexOf(name) < 0) {
      var ul = h('ul', { class: 'dep-list' });
      n.reads.forEach(function (x) { ul.appendChild(item(x, seen.concat([name]))); });
      li.appendChild(h('div', { class: 'dep-r' }, '読む:'));
      li.appendChild(ul);
    }
    return li;
  }
  return h('ul', { class: 'dep-list dep-root' }, item(target, []));
}

/* ---- a counterexample, read like a failed data test ---- */
function cellText(c) { return c.t === 'null' ? 'NULL' : c.v; }   /* the string of the report, as given */
var CELL = M({ 'null': 'c-null', bool: 'c-bool', int: 'c-int', text: 'c-text' });
function cellEl(c, em) { return h('td', { class: pick(CELL, c.t, 'c-text') + (em ? ' em' : ''), title: c.ty || null }, cellText(c)); }
function dataTable(t, omitted, emph, rowEmph) {
  var table = h('table', { class: 'data' }), tr = h('tr');
  t.columns.forEach(function (c, j) { tr.appendChild(h('th', null, c, t.columnTypes && t.columnTypes[j] ? h('span', { class: 'th-ty' }, t.columnTypes[j]) : null)); });
  if (omitted && omitted.length) tr.appendChild(h('th', { class: 'omit', title: omitted.join('、') }, '＋ 省略 ' + omitted.length + ' 列'));
  table.appendChild(h('thead', null, tr));
  var body = h('tbody');
  if (!t.rows.length) body.appendChild(h('tr', null, h('td', { class: 'empty', colspan: String(t.columns.length + (omitted && omitted.length ? 1 : 0)) }, '（行なし）')));
  t.rows.forEach(function (row, i) {
    var r = h('tr', { class: rowEmph && rowEmph(row) ? 'em-row' : null });
    row.forEach(function (c, j) { r.appendChild(cellEl(c, (emph || []).some(function (e) { return e.row === i && e.column === t.columns[j]; }))); });
    if (omitted && omitted.length) r.appendChild(h('td', { class: 'omit' }, '…'));
    body.appendChild(r);
  });
  table.appendChild(body);
  var wrap = h('div', { class: 'data-wrap' }, table);
  if (omitted && omitted.length) wrap.appendChild(h('p', { class: 'omit-note' }, '省略している列がある: ', h('code', null, omitted.join(', ')), '（値のモデルに無い列。ここに示すデータには含まれない）'));
  return wrap;
}
var ERR = M({ overflow: 'オーバーフロー（結果が INT64 の範囲の外）', divisionByZero: '0 による除算' });
function sameRow(a, b) { return a.length === b.length && a.every(function (c, i) { return c.t === b[i].t && c.v === b[i].v; }); }
function counterexampleView(pid, r, cx) {
  var p = pipe(pid), variant = state.variant.cx || 'a', isRun = cx.violates === 'normalExecution';
  var schema = Object.create(null);
  r.premises.forEach(function (x) { if (x.kind === 'inputSchema') schema[x.table] = x.columns.map(function (c) { return c.name; }); });
  function omitted(t) { return (schema[t.table] || []).filter(function (c) { return t.columns.indexOf(c) < 0; }); }
  var cause = cx.outcome.cause && cx.outcome.cause.confirmed ? cx.outcome.cause : null, aux0 = cx.outcome.auxiliary || { details: [] };

  var expected = h('section', { class: 'cx-part' }, h('h3', null, '期待されていた性質'),
    isRun ? h('p', { class: 'cx-big' }, '前提を満たすどの入力でも、パイプラインの実行が成功する（正常実行。Flowtract が生成する命題）。')
          : h('div', null, h('p', { class: 'cx-big' }, cx.condition), h('p', { class: 'dim' }, '要件 ', cx.requirement, ': ', cx.requirementTitle, '（著者の文）')),
    english(cx.expected));

  var inputs = h('section', { class: 'cx-part' }, h('h3', null, '入力（反例のデータ）'));
  cx.inputs.forEach(function (t) {
    inputs.appendChild(h('div', { class: 'cx-tname' }, h('code', null, t.table)));
    inputs.appendChild(dataTable(t, omitted(t), null, isCurrent() && cause && cause.sourceTable === t.table ? function (row) { return sameRow(cause.row, row); } : null));
  });
  if (cause) inputs.appendChild(h('p', { class: 'dim' }, isCurrent() ? '強調した行は、確認済みの原因が述べる行である（報告の cause.row と cause.sourceTable による）。' : '行の強調はしていない。保存された報告が現在の対象についてのものと確かめられていないので、報告が原因として述べる行を、確認済みの事実のようには見せない（報告が述べる行は、下の原因の欄に出す）。'));
  else if (!isRun) inputs.appendChild(h('p', { class: 'dim' }, '業務要件の反例には、どの行・列・値が違反に関係するかを述べる項目が報告に無い。このため、セルの強調はしていない。'));

  var output = h('section', { class: 'cx-part' }, h('h3', null, isRun || cx.outcome.kind !== 'success' ? '実行の結果: 実行時エラー' : '出力（形式モデルが許す実行の結果）'));
  if (cx.outcome.kind === 'success') {
    output.appendChild(h('div', { class: 'cx-tname' }, h('code', null, cx.outcome.table)));
    output.appendChild(dataTable(cx.outcome, null, null));
  } else {
    output.appendChild(h('p', { class: 'cx-big' }, '実行は失敗し、結果のテーブルは書かれない。'));
    if (cause) {
      var call = cause.call, expr = null;
      if (call) {
        expr = h('code', { class: 'cx-call' }, (call.safe ? 'SAFE.' : '') + call.function + '(');
        call.arguments.forEach(function (c, i) { if (i) expr.appendChild(document.createTextNode(', ')); expr.appendChild(h('span', { class: 'cx-arg' }, cellText(c))); });
        expr.appendChild(document.createTextNode(')'));
      }
      output.appendChild(h('div', { class: isCurrent() ? 'cx-cause' : 'cx-cause cx-saved' },
        h('h4', null, rflag('ok', '✓', '確認済みの原因'), '（唯一の原因とは限らない）'),
        kv([
          ['処理箇所（ノード）', h('code', null, cause.node)],
          ['読んでいるテーブル', h('code', null, cause.sourceTable)],
          ['失敗する式', cause.part.kind === 'select'
            ? h('span', null, 'SELECT の並びの ', h('strong', { class: 'cx-em' }, String(cause.part.column) + ' 番目（0 から数える）'), '。出力列 ', h('strong', { class: 'cx-em' }, h('code', null, cause.part.columnName)))
            : h('span', null, cause.part.kind === 'filter' ? 'WHERE の条件式' : String(cause.part.kind))],
          ['原因となる入力の行', h('code', { class: isCurrent() ? 'cx-em' : null }, '[' + cause.row.map(function (c, i) { return (cause.rowColumns && cause.rowColumns[i] != null ? cause.rowColumns[i] + ': ' : '') + cellText(c); }).join(', ') + ']')],
          ['その行の列の型（報告による）', cause.rowColumnTypes && cause.rowColumnTypes.length ? h('code', null, cause.rowColumnTypes.join(', ')) : null],
          ['失敗する関数の呼び出しと、その引数の値', expr],
          ['引数の型（報告による）', call && call.argumentTypes && call.argumentTypes.length ? h('code', null, call.argumentTypes.join(', ')) : null],
          ['呼び出しについて確認されたこと・されていないこと（報告の原文、英語）', call && call.text ? h('span', { lang: 'en' }, longText(call.text, 160)) : null],
          ['エラーの種類', h('span', null, h('strong', null, has(ERR, cause.error.code) ? ERR[cause.error.code] : '不明な種類'), h('span', { class: 'dim' }, '（コード ', h('code', null, cause.error.code), '）'))]
        ]),
        h('p', { class: 'dim' }, 'ここまでは、Lean のカーネルが確認した主張に含まれる。形式モデルが、この行のこの式でこの種類のエラーを許す、という主張である。ほかの行やほかの式でも失敗しうるかどうかは、述べていない。'),
        english(cause.text || cause.partText)));
    } else {
      output.appendChild(h('div', { class: isCurrent() ? 'cx-cause cx-nocause' : 'cx-cause cx-saved' },
        h('h4', null, rflag('warn', '!', '原因は確認されていない')),
        h('p', null, 'この反例のデータは、原因を述べていない。確認されたのは、形式モデルがこの入力で成功しない実行を許すことだけである。どのノードの、どの式が、どの行で、どの種類のエラーになるかは、カーネルが確認した内容に含まれない。'),
        english(cx.outcome.causeText)));
    }
  }

  var violation = h('section', { class: 'cx-part' }, h('h3', null, '違反の内容'),
    h('p', { class: 'cx-big' }, isRun ? 'この入力に対して、形式モデルは成功しない実行を許す。' : 'この入力に対して、形式モデルは、条件を満たさないテーブルを結果とする成功した実行を許す。'),
    english(cx.reason));

  var ev = null;
  r.props.concat(r.normal ? [r.normal] : []).forEach(function (pr) { pr.evidence.forEach(function (e) { if (e.proof === cx.confirmed.theorem) ev = (e.facts || {}).proof || null; }); });
  var stated = cx.premises.statedAssumptions || [];
  var facts = h('section', { class: 'cx-part cx-facts' }, h('h3', null, '機械的に確認された事実'), prov(p.prov),
    h('ul', null,
      h('li', null, '定理 ', h('code', null, cx.confirmed.theorem), ' を、Lean のカーネルが、今回のモデルとここに表示したデータについての反証 ', h('code', null, cx.confirmed.proves), ' の証明として受け付けた、と報告は述べている。'),
      h('li', null, 'この定理が依存する公理（報告の証拠の項目による）: ',
        !ev ? '報告の証拠の項目に、この定理についての事実が見つからない。' : [h('code', null, (ev.axioms || []).join(', ') || '（無し）'), '。報告の ', h('code', null, 'axiomsAllowed'), ' は ', h('code', null, JSON.stringify(ev.axiomsAllowed)),
          ev.axiomsAllowed === true ? '（許された公理だけ）。' : '。許された公理だけである、とは報告は述べていない。']),
      h('li', null, '報告が、この反例の入力が満たすものとして挙げているもの: 宣言されたスキーマ ', h('code', null, (cx.premises.declaredSchemas || []).join(', ') || '（無し）'),
        '、明示された前提 ' + stated.length + ' 件', stated.length ? ['（', h('code', null, stated.map(function (x) { return typeof x === 'string' ? x : (x && x.name) || JSON.stringify(x); }).join(', ')), '）'] : null, '。',
        h('details', { class: 'orig' }, h('summary', null, '報告の原文（英語）'), h('p', { lang: 'en' }, cx.premises.text || '（報告に文が無い）')))),
    h('p', { class: 'dim' }, prov('uiText'), ' 入力がスキーマに適合し前提を満たすことは、この実行で別に検査された事実ではなく、受け付けられた定理が示す命題（形式仕様の ',
      h('code', null, isRun ? 'Flowtract.Verify.runRefutes' : 'Flowtract.Verify.postRefutes'), '）の定義に含まれている内容である。'),
    english(cx.confirmed.by));

  var aux = h('section', { class: 'cx-part cx-aux' }, h('h3', null, '補助情報（カーネルは未確認）'));
  if (cx.authorNote) aux.appendChild(h('div', null, h('div', { class: 'by' }, '反例の著者のメモ（Flowtract は検査していない。枠の中だけが著者の文）:'),
    h('blockquote', { class: 'quote', lang: 'en' }, cx.authorNote), h('div', { class: 'quote-end' }, '— 著者のメモはここまで')));
  if (isRun) {
    aux.appendChild(h('p', null, h('span', { class: 'by' }, '仕様の評価器の計算（読む人のための情報。どの判定にも使われない）: '),
      aux0.details.length ? '評価器は、次の行で失敗を計算した。' : '評価器は、この入力で失敗を計算していない。理由は下の評価器の注記（原文）を見ること。'));
    aux0.details.forEach(function (d) {
      aux.appendChild(kv([['ノード', h('code', null, d.node)], ['行', h('code', null, '[' + d.row.map(cellText).join(', ') + ']')], ['エラー', h('code', null, d.error)]]));
    });
    if (aux0.note) aux.appendChild(h('details', { class: 'orig' }, h('summary', null, '評価器の注記（報告の原文、英語）'), h('p', { lang: 'en' }, longText(aux0.note, 1200))));
    if (aux0.text) aux.appendChild(english(aux0.text));
  }
  if (!cx.authorNote && !isRun) aux.appendChild(h('p', { class: 'dim' }, '補助情報は無い。'));

  var rz = cx.realizability || {};
  var real = h('section', { class: 'cx-part' }, h('h3', null, '入力の実現可能性'),
    h('ul', null,
      h('li', null, h('strong', null, '形式モデルの中: '), rz.inFormalModel === 'theorem' ? ['実現できる（形式仕様の定理による。今回の実行での検査ではない）。ここに示した入力に、省略した列の値を補った、完全な入力データベースが形式モデルの中に存在し、宣言されたスキーマと明示された前提を満たす。', h('span', { class: 'dim' }, '（報告の値: ', h('code', null, 'theorem'), '）')] : ['不明な値: ', h('code', null, JSON.stringify(rz.inFormalModel))]),
      h('li', null, h('strong', null, '実際の環境: '), rz.inRealEnvironment === 'notConfirmed' ? ['確認していない。このようなデータが実際に在るか、在りうるかは、保証の対象ではない。', h('span', { class: 'dim' }, '（報告の値: ', h('code', null, 'notConfirmed'), '）')] : ['不明な値: ', h('code', null, JSON.stringify(rz.inRealEnvironment))]),
      rz.nullInRequired && rz.nullInRequired.length ? h('li', null, h('strong', null, 'REQUIRED の列に NULL がある: '), rz.nullInRequired.map(function (x) { return typeof x === 'string' ? x : JSON.stringify(x); }).join('、')) : null),
    rz.nullInRequiredText ? h('p', { lang: 'en' }, rz.nullInRequiredText) : null,
    english(rz.text));

  var scope = h('section', { class: 'cx-part' }, h('h3', null, 'この反例が示す範囲'),
    h('p', null, 'これは', h('strong', null, '形式モデル上の反例'), 'である（', h('strong', null, cx.reproducedOnBigQuery === false ? 'BigQuery での再現は未確認' : 'BigQuery での再現: ' + String(cx.reproducedOnBigQuery)), '）。Flowtract は SQL を実行しておらず、データも読んでいない。形式モデルは、文書化された意味論が排除しない結果をすべて許す（評価の順序を仮定しない）ので、モデルが許す実行が、実際の BigQuery で起きるとは限らない。'),
    english(cx.scopeText));

  var body = variant === 'b'
    ? [expected, h('div', { class: 'cx-side' }, inputs, h('div', { class: 'cx-arrow', 'aria-hidden': 'true' }, '→'), output), violation, h('div', { class: 'cx-two' }, facts, aux), real, scope]
    : [expected, inputs, output, violation, facts, aux, real, scope];
  return h('div', { class: 'cx' },
    repNote(),
    h('p', { class: 'cx-kind' }, rmark('counterexample'), ' 形式モデル上の反例（BigQuery での再現は未確認。実データから見つかった不具合ではない）— ', isRun ? '正常実行の命題' : '業務要件 ' + cx.proposition),
    body);
}

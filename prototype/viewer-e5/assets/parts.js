/* Viewer prototype of E5-B — parts shared by the pages: result headline, freshness of a saved result,
 * conditions with their separate state axes, assumptions, dependency closure, counterexample. */
'use strict';
var SYSTEM = D.shop.systems[0];
var PIPE = {
  shop: { title: '有効な注文の一覧（検証が成立した例）', report: 'valid-orders', prov: 'reportValid', sql: D.shop.sql[SYSTEM.target], sqlNote: 'Dataform の実コンパイル結果の SQL' },
  'cx-filter': { title: '反例の例 1: フィルタを外した SQL（業務要件の違反）', report: 'scene1-filter-removed', prov: 'reportScene', sql: D.shop.sceneSql['scene1-filter-removed'], sqlNote: '差し替えた SQL（Dataform の出力ではない）' },
  'cx-overflow': { title: '反例の例 2: amount_cents + 1（正常実行の失敗）', report: 'scene3-run-time-error', prov: 'reportScene', sql: D.shop.sceneSql['scene3-run-time-error'], sqlNote: '差し替えた SQL（Dataform の出力ではない）' },
  'cx-guarded': { title: '反例の例 3: フィルタが落とす行での失敗（モデルの限界。原因を述べていない反例）', report: 'scene6-row-the-filter-drops', prov: 'reportScene', sql: D.shop.sceneSql['scene6-row-the-filter-drops'], sqlNote: '差し替えた SQL（Dataform の出力ではない）' },
  'cx-guarded-cause': { title: '反例の例 3b: 同じ反例に原因を述べたもの（原因はカーネルが確認）', report: 'scene6-cause-stated', prov: 'reportScene', sql: D.shop.sceneSql['scene6-cause-stated'], sqlNote: '差し替えた SQL（Dataform の出力ではない）' }
};
function pipe(pid) { var p = PIPE[pid]; if (p && !p.r) p.r = D.reports[p.report]; return p; }
function propOf(r, id) { return r.props.filter(function (p) { return p.id === id; })[0] || null; }
function shortTable(name) { return String(name).split('.').slice(1).join('.') || String(name); }

/* ---- freshness of the saved result (axis 4). The prototype compares nothing: the state is chosen by hand. ---- */
var FRESH = {
  unchecked: ['照合していない（試作）', 'この試作は、埋め込んだ報告と現在の仕様・実装を照合していない。製品では docs が照合し、下の 4 つのどれかを表示する。'],
  current: ['現在の対象と一致', '保存された報告の識別情報（形式仕様、実装、前提、証明、意味論）が、カタログを作った時点の対象と一致した。今回あらためて検証したわけではない。'],
  stale: ['再検証が必要', '保存された報告は、現在の対象とは別の内容についてのものである（識別情報が一致しない）。下の結果は保存時点のもので、現在の検証結果ではない。'],
  unknown: ['現在の対象との一致を確認できない', '照合に必要な識別情報が足りない。下の結果は、現在の検証結果として扱わない。'],
  none: ['検証結果未提供', '検証結果が与えられていない。要件のレビューは、結果なしで行える。']
};
function freshBar() {
  var f = FRESH[state.fresh], box = h('div', { class: 'fresh fresh-' + state.fresh });
  box.appendChild(h('div', { class: 'fresh-line' }, h('span', { class: 'fresh-k' }, '保存された報告の状態'), h('strong', null, f[0]), h('span', { class: 'fresh-t' }, f[1])));
  var sw = h('div', { class: 'fresh-sw' }, prov('mockOverlay'), h('span', null, '表示の確認用に状態を切り替える: '));
  Object.keys(FRESH).forEach(function (k) {
    sw.appendChild(h('button', { type: 'button', class: 'chip' + (k === state.fresh ? ' on' : ''), 'aria-pressed': k === state.fresh ? 'true' : 'false', onclick: function () { state.fresh = k; render(); } }, FRESH[k][0]));
  });
  box.appendChild(sw);
  return box;
}
function shown() { return state.fresh !== 'none'; }
function asOf() { return state.fresh === 'stale' || state.fresh === 'unknown' ? '（保存時点）' : ''; }

/* ---- headline: what the result says, and beside it, with the same weight, what it does not say ---- */
function tally(r) {
  var c = { proved: 0, notProved: 0, counterexample: 0 };
  r.props.forEach(function (p) { c[p.result] = (c[p.result] || 0) + 1; });
  return c;
}
function notSaid(pid, r) {
  var outside = r.assumptions.filter(function (a) { return a.class === 'outside'; }).length;
  return [
    ['形式命題の無い条件', r.unformalized.length + ' 件', route('p', pid, 'reqs'), r.unformalized.length ? 'この条件については、何も検証されていない。' : '報告には挙がっていない。'],
    ['外部で確認する前提', (outside + r.premises.length) + ' 件', route('p', pid, 'premises'), '証明は、これらが成り立つことを前提にしている。成り立つかどうかは Flowtract の外で確かめる。'],
    ['保証の対象外', '実データ、実行環境、リリース判断', route('p', pid, 'scope'), '結果は形式モデルについてのもので、実データでの確認ではない。'],
    ['信頼境界', r.trust.length + ' 項目', route('p', pid, 'scope'), '証明の外にあり、信頼している処理。']
  ];
}
function headline(pid, r) {
  var c = tally(r), est = r.established, variant = state.variant.headline || 'a', box;
  var word = !shown() ? '検証結果未提供' : est ? '検証成立' : '検証不成立';
  var cls = !shown() ? 'off' : est ? 'ok' : (r.counterexamples.length ? 'bad' : 'warn');
  var sub = !shown() ? '' : est
    ? '形式化された命題 ' + r.props.length + ' 件すべてと、正常実行が、明示された前提のもとで証明された。'
    : (REASON[r.reason.code] || r.reason.code) + '。';
  var rows = notSaid(pid, r);
  if (variant === 'b') {
    box = h('table', { class: 'ledger' });
    box.appendChild(h('tr', null, h('th', null, '全体（この報告の結論）'), h('td', null, h('span', { class: 'st st-' + cls }, h('span', { class: 'st-m' }, est ? '✓' : (cls === 'bad' ? '✕' : cls === 'off' ? '—' : '△')), word + asOf()), ' ', sub)));
    if (shown()) {
      box.appendChild(h('tr', null, h('th', null, '業務要件の命題'), h('td', null, r.props.length + ' 件: 証明済み ' + c.proved + '、未証明 ' + c.notProved + '、反例あり ' + c.counterexample)));
      box.appendChild(h('tr', null, h('th', null, '正常実行（Flowtract が生成）'), h('td', null, r.normal ? mark(r.normal.result) : '—')));
    }
    rows.forEach(function (x) { box.appendChild(h('tr', null, h('th', null, x[0]), h('td', null, link(x[2], x[1]), ' — ', x[3]))); });
    return h('div', { class: 'head-b' }, box);
  }
  box = h('div', { class: 'head-a' });
  box.appendChild(h('div', { class: 'head-say head-' + cls },
    h('div', { class: 'head-k' }, 'この報告が述べていること'),
    h('div', { class: 'head-w' }, h('span', { class: 'st-m', 'aria-hidden': 'true' }, !shown() ? '—' : est ? '✓' : (cls === 'bad' ? '✕' : '△')), word + asOf()),
    h('p', null, sub),
    shown() ? h('ul', { class: 'head-list' },
      h('li', null, '業務要件の命題 ' + r.props.length + ' 件: 証明済み ' + c.proved + '、未証明 ' + c.notProved + '、反例あり ' + c.counterexample),
      h('li', null, '正常実行: ', r.normal ? mark(r.normal.result) : '—', '（業務要件とは別の命題）')) : null));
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
function axes(formal, verdict, reasons, extra) {
  var box = h('div', { class: 'axes' });
  box.appendChild(h('div', { class: 'ax' }, h('span', { class: 'ax-k' }, '形式化'), formalMark(formal)));
  box.appendChild(h('div', { class: 'ax' }, h('span', { class: 'ax-k' }, '判定' + asOf()), mark(verdict)));
  if (reasons && reasons.length) box.appendChild(h('div', { class: 'ax' }, h('span', { class: 'ax-k' }, '理由'), h('span', null, reasons.map(reasonText).join('、'))));
  if (extra) box.appendChild(h('div', { class: 'ax ax-x' }, extra));
  return box;
}
function verdictOf(r, prop) { return !shown() ? 'notProvided' : prop ? prop.result : 'none'; }

/* ---- assumptions and outside premises ---- */
var PREMISE = {
  inputSchema: ['外部スキーマの前提', '実行環境のこのテーブルが、ここに挙げた列を、この順序・型・モードで持つ。Flowtract は実テーブルを読んでいない（Lean に宣言されたスキーマである）。'],
  noInterference: ['実行環境の前提: 閉包の外からの干渉が無い', '依存閉包の外の処理（他のアクション、フック、他のプロジェクト、手作業の変更）が、実行のあいだにこれらのテーブルを書き換えない。'],
  standardUpdate: ['実行環境の前提: 標準の更新文', 'フレームワークは、各テーブルを標準の文で作成・更新する（ノードのテーブルは、そのクエリの結果で全体が置き換えられる）。'],
  sqlValidity: ['実行環境の前提: SQL が BigQuery で有効である', 'コンパイル済みの SQL が、実行する BigQuery 環境で構文・意味解析のエラーなく受け付けられる。Flowtract は BigQuery で何も実行していない。'],
  sqlValidityScope: ['注意: 上の前提に含まれないこと', '「SQL が有効である」は、入力データに依存する実行時エラーが起きないことを含まない。それは前提ではなく、正常実行の命題として証明の対象である。割り当て、リソースの上限、権限、ジョブの障害は、その命題の対象でもない。'],
  statement: ['読み取りの前提', '']
};
var A_CLASS = { outside: ['外部での確認が必要', '今回成立した証明が、この前提に依存している。'], unused: ['今回の証明では未使用', '明示されているが、今回成立した証明は使っていない。前提そのものが成り立つと示されたわけではない。'], undetermined: ['使用状況が確定していない', '使われたかどうかを機械的に決められない。未使用とは言えない。'] };
var A_SCOPE = { common: '共通前提（要件体系の全体に掛かる。どの命題にも、正常実行にも前提となる）', individual: '個別前提（特定の命題に掛かる。その命題と、正常実行の前提となる）', declaredSchema: 'スキーマの宣言（値についての前提とは別の役割）' };
function assumptionItem(a, r) {
  var c = A_CLASS[a.class], isSchema = /^schema:/.test(a.name || '');
  return h('li', { class: 'as as-' + a.class },
    h('div', { class: 'as-h' }, h('strong', null, isSchema ? '外部スキーマ: ' + shortTable(String(a.name).slice(7)) : a.name),
      h('span', { class: 'st st-plain' }, c[0])),
    a.text ? h('p', null, a.text) : null,
    kv([
      ['区別', a.scope ? (A_SCOPE[a.scope] || a.scope) : '報告に区別の情報が無い'],
      a.scope === 'individual' ? ['この前提が書かれた命題', (a.propositions || []).join('、')] : null,
      ['関係する入力テーブル', a.tables.join('、')],
      ['この前提のもとで述べられる命題', (!r && a.propositions && a.propositions.length ? a.propositions : r ? r.props.filter(function (p) { return p.stated.indexOf(a.name) >= 0; }).map(function (p) { return p.id; }).concat(r.normal && r.normal.stated.indexOf(a.name) >= 0 ? ['正常実行'] : []) : []).join('、')],
      ['分類の意味', c[1]]
    ]));
}

/* ---- the dependency closure, from what the verification already has (no lineage analysis) ---- */
function closureTree(nodes, target, sources) {
  var by = {}, src = {};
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
function cellEl(c, em) { return h('td', { class: 'c-' + c.t + (em ? ' em' : ''), title: c.ty || null }, cellText(c)); }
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
var ERR = { overflow: 'オーバーフロー（結果が INT64 の範囲の外）', divisionByZero: '0 による除算' };
function sameRow(a, b) { return a.length === b.length && a.every(function (c, i) { return c.t === b[i].t && c.v === b[i].v; }); }
function counterexampleView(pid, r, cx) {
  var p = pipe(pid), variant = state.variant.cx || 'a', isRun = cx.violates === 'normalExecution';
  var schema = {};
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
    inputs.appendChild(dataTable(t, omitted(t), null, cause && cause.sourceTable === t.table ? function (row) { return sameRow(cause.row, row); } : null));
  });
  if (cause) inputs.appendChild(h('p', { class: 'dim' }, '強調した行は、確認済みの原因が述べる行である（報告の cause.row と cause.sourceTable による）。'));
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
      output.appendChild(h('div', { class: 'cx-cause' },
        h('h4', null, h('span', { class: 'st st-ok' }, h('span', { class: 'st-m' }, '✓'), '確認済みの原因'), '（唯一の原因とは限らない）'),
        kv([
          ['処理箇所（ノード）', h('code', null, cause.node)],
          ['読んでいるテーブル', h('code', null, cause.sourceTable)],
          ['失敗する式', cause.part.kind === 'select'
            ? h('span', null, 'SELECT の並びの ', h('strong', { class: 'cx-em' }, String(cause.part.column) + ' 番目（0 から数える）'), '。出力列 ', h('strong', { class: 'cx-em' }, h('code', null, cause.part.columnName)))
            : h('span', null, cause.part.kind === 'filter' ? 'WHERE の条件式' : String(cause.part.kind))],
          ['原因となる入力の行', h('code', { class: 'cx-em' }, '[' + cause.row.map(cellText).join(', ') + ']')],
          ['失敗する関数の呼び出しと、その引数の値', expr],
          ['エラーの種類', h('span', null, h('strong', null, ERR[cause.error.code] || cause.error.code), h('span', { class: 'dim' }, '（コード ', h('code', null, cause.error.code), '）'))]
        ]),
        h('p', { class: 'dim' }, 'ここまでは、Lean のカーネルが確認した主張に含まれる。形式モデルが、この行のこの式でこの種類のエラーを許す、という主張である。ほかの行やほかの式でも失敗しうるかどうかは、述べていない。'),
        english(cause.text || cause.partText)));
    } else {
      output.appendChild(h('div', { class: 'cx-cause cx-nocause' },
        h('h4', null, h('span', { class: 'st st-warn' }, h('span', { class: 'st-m' }, '!'), '原因は確認されていない')),
        h('p', null, 'この反例のデータは、原因を述べていない。確認されたのは、形式モデルがこの入力で成功しない実行を許すことだけである。どのノードの、どの式が、どの行で、どの種類のエラーになるかは、カーネルが確認した内容に含まれない。'),
        english(cx.outcome.causeText)));
    }
  }

  var violation = h('section', { class: 'cx-part' }, h('h3', null, '違反の内容'),
    h('p', { class: 'cx-big' }, isRun ? 'この入力に対して、形式モデルは成功しない実行を許す。' : 'この入力に対して、形式モデルは、条件を満たさないテーブルを結果とする成功した実行を許す。'),
    english(cx.reason));

  var facts = h('section', { class: 'cx-part cx-facts' }, h('h3', null, '機械的に確認された事実'), prov(p.prov),
    h('ul', null,
      h('li', null, '入力は、宣言されたスキーマ（', (cx.premises.declaredSchemas || []).map(shortTable).join('、'), '）に適合する。'),
      h('li', null, '命題に明示された前提 ', String((cx.premises.statedAssumptions || []).length), ' 件をすべて満たす。'),
      h('li', null, '定理 ', h('code', null, cx.confirmed.theorem), ' を、Lean のカーネルが、今回のモデルとここに表示したデータについての反証 ', h('code', null, cx.confirmed.proves), ' の証明として受け付けた（許された公理だけ）。')),
    english(cx.confirmed.by));

  var aux = h('section', { class: 'cx-part cx-aux' }, h('h3', null, '補助情報（カーネルは未確認）'));
  if (cx.authorNote) aux.appendChild(h('p', null, h('span', { class: 'by' }, '反例の著者のメモ（Flowtract は検査していない）: '), h('span', { lang: 'en' }, cx.authorNote)));
  if (isRun) {
    aux.appendChild(h('p', null, h('span', { class: 'by' }, '仕様の評価器の計算（読む人のための情報。どの判定にも使われない）: '),
      aux0.details.length ? '評価器は、次の行で失敗を計算した。' : '評価器は、この入力で失敗を計算していない（フィルタを先に評価すると成功する）。確認された失敗は、形式モデルが許す別の実行である。'));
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
      h('li', null, h('strong', null, '形式モデルの中: '), rz.inFormalModel === 'theorem' ? '実現できる（形式仕様の定理による。今回の実行での検査ではない）。ここに示した入力に、省略した列の値を補った、完全な入力データベースが形式モデルの中に存在し、宣言されたスキーマと明示された前提を満たす。' : String(rz.inFormalModel)),
      h('li', null, h('strong', null, '実際の環境: '), rz.inRealEnvironment === 'notConfirmed' ? '確認していない。このようなデータが実際に在るか、在りうるかは、保証の対象ではない。' : String(rz.inRealEnvironment)),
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
    h('p', { class: 'cx-kind' }, h('span', { class: 'st st-bad' }, h('span', { class: 'st-m' }, '✕'), '反例あり'), ' 形式モデル上の反例（BigQuery での再現は未確認。実データから見つかった不具合ではない）— ', isRun ? '正常実行の命題' : '業務要件 ' + cx.proposition),
    body);
}

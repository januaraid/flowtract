/* Viewer prototype of E5-B — the pages. Each returns { title, crumbs, body }. */
'use strict';
var F = D.flowtract, RULES = symbolRules(F.symbols);
var LEVEL = M({ 1: '業務', 2: '開発', 3: '形式' });

/* A section of a page. `lvl` is the reader level from which it is open by default (1 business, 2 developer,
 * 3 formal specification); every section can be opened by hand at any level. Built when first opened. */
function sec(id, title, lvl, build, tag) {
  var open = lvl <= state.level, built = false;
  var d = h('details', { class: lvl === 1 ? 'sec sec-l1' : lvl === 2 ? 'sec sec-l2' : 'sec sec-l3', id: safeId(id) });
  var s = h('summary', null, h('span', { class: 'sec-t' }, title), lvl > 1 ? h('span', { class: 'sec-lv' }, lvl === 2 ? '開発者向け' : '形式仕様の詳細') : null, tag || null);
  var body = h('div', { class: 'sec-b' });
  function fill() { if (!built) { built = true; add(body, build()); } }
  d.appendChild(s); d.appendChild(body);
  d.addEventListener('toggle', function () { if (d.open) fill(); });
  if (open) { d.open = true; fill(); }
  return d;
}
function sceneView(s) {
  if (!s) return h('p', { class: 'dim' }, '利用シーンは書かれていない。');
  return mockBlock('mockScene', kv([['だれが', s.who], ['どんなときに', s.when], ['何をしようとしているか', s.what]]));
}
function crumbs() { return Array.prototype.slice.call(arguments); }

/* ---------------------------------------------------------------- home ---- */
function pageHome() {
  function item(href, title, what) { return h('li', null, link(href, title), h('div', { class: 'dim' }, what)); }
  var body = h('div', null,
    h('p', { class: 'lead' }, 'Flowtract のビューワー（E5）の情報設計を確かめるための、操作できる試作である。本番の要件カタログではない。'),
    h('div', { class: 'legend' },
      h('h2', null, 'この試作での、データの出どころの印'),
      h('ul', { class: 'legend-list' },
        h('li', null, prov('catalog'), ' 製品が実際に出力したもの（カタログデータ、verify の報告、translate の答え）。印を押すと、コマンドとコミットが出る。'),
        h('li', null, prov('readback'), ' 同じ「実データ」でも、読み下しと具体例の判定は、調査用の試作の出力である（製品の機能ではない）。'),
        h('li', null, prov('mockScene'), ' 試作用に人が書いたデータ。破線で囲んで示す。'),
        h('li', null, prov('uiText'), ' ビューワーが持つ固定の日本語の文面（試作の文案）。'))),
    h('h2', null, 'レビュー対象の画面'),
    h('h3', null, 'A. Flowtract 自身の形式仕様'),
    h('ul', { class: 'index' },
      item(route('p', 'flowtract'), '概要と目的のツリー', '目的 → 目標 → 手段 → 要件。配下の条件の数の集計（目的や目標は「証明済み」とは表示しない）。'),
      item(route('p', 'flowtract', 'req', 'REQ-01') + '?c=1', 'REQ-01 条件 1', '著者の記述と機械的な読み下しの対比、表形式、別名、数式、Lean の表記。'),
      item(route('p', 'flowtract', 'req', 'REQ-01') + '?c=3', 'REQ-01 条件 3（量化と前提が複数ある命題）', '∀ が複数、∃、前提、または。'),
      item(route('p', 'flowtract', 'req', 'REQ-08') + '?c=5', 'REQ-08 条件 5（変数と定義が多い命題）', 'Verify.verified_run: 変数 24、参照する定義 60。'),
      item(route('p', 'flowtract', 'req', 'REQ-08') + '?c=6', 'REQ-08 条件 6（正常実行）と条件 1〜4（証明検査）', 'Verify.verified_normal_run ほか。'),
      item(route('readings'), '読み下しの強い例と弱い例', '読みやすい 3 件と、弱い 3 件（match が残る、1 行が非常に長い、展開しないと何も伝えない）。')),
    h('h3', null, 'B. 検証が成立したデータパイプライン'),
    h('ul', { class: 'index' },
      item(route('p', 'shop'), 'mart.valid_orders の検証結果', '「検証成立」と、その隣に「述べていないこと」。設計案 2 つ。'),
      item(route('p', 'shop', 'reqs'), '要件・条件・形式命題', '業務上の要件、読み下し、証明済みの条件、形式命題の無い条件。設計案 2 つ。'),
      item(route('p', 'shop', 'normal'), '正常実行の保証', '業務要件とは別に示す。'),
      item(route('p', 'shop', 'premises'), '外部前提', '共通前提・個別前提、分類、外部スキーマ、実行環境。'),
      item(route('p', 'shop', 'pipeline'), 'パイプラインの依存関係', '検証対象を起点に、上流と外部入力。'),
      item(route('p', 'shop', 'examples'), '具体例の判定', '必須・禁止・任意・充足不能・判定不能・前提外。必要条件だけの要件体系との比較。'),
      item(route('p', 'shop', 'scope'), '保証の範囲と信頼境界', '識別情報を含む。'),
      item(route('p', 'shop', 'saved'), '保存された検証結果', 'レビュー用の JSON と、実行ごとの情報の分離。')),
    h('h3', null, 'C. 反例のあるデータパイプライン'),
    h('ul', { class: 'index' },
      item(route('p', 'cx-filter', 'cx', '0'), '業務要件の違反（金額 0 の注文が出力される）', 'フィルタを外した SQL。設計案 2 つ。'),
      item(route('p', 'cx-overflow', 'cx', '0'), '正常実行の失敗（amount_cents + 1 が INT64 の範囲を超える）', '確認済みの原因（行、SELECT の式、関数の引数の値、エラーの種類）と、入力の実現可能性。'),
      item(route('p', 'cx-guarded', 'cx', '0'), 'モデルの限界の例（フィルタが落とす行での失敗）', '評価器は失敗を計算していない反例。原因を述べていないので、原因は確認されていない。'),
      item(route('p', 'cx-guarded-cause', 'cx', '0'), '同じ反例に原因を述べたもの', '確認済みの原因（唯一とは限らない）と、補助情報（カーネルは未確認）の区別。'),
      item(route('p', 'cx-filter'), '反例がある場合の検証結果の概要', '「検証不成立」の見え方。')),
    h('h3', null, 'D. 変更差分のレビュー'),
    h('ul', { class: 'index' }, item(route('diff'), '要件体系の変更前後の比較（仮の例）', '前提の追加、条件の削除、形式化済み → 未形式化、証明済み → 未証明、対応範囲の縮小。')),
    h('h3', null, '参照'),
    h('ul', { class: 'index' },
      item(route('ref', 'states'), '状態の見方', '形式化・判定・理由・保存された結果の状態の 4 つの軸。'),
      item(route('ref', 'notation'), '記号と Lean 固有記法', '必要なときに参照する。'),
      item(route('hostile'), '安全性の確認', '敵対的な文字列が、文字として表示されること。')));
  return { title: '試作の入口', crumbs: [], body: body };
}

/* ---------------------------------------------------- Flowtract's own specification ---- */
/* The aggregate of a node of the purpose tree: the DISTINCT requirements linked in its subtree (a requirement
 * linked under two nodes is counted once), and the conditions of those requirements. Counted here, by the
 * page: the catalog data hold the links and the numbers per requirement, not these sums. */
function goalCounts(g, kids, reqs) {
  var seen = Object.create(null), c = { req: 0, cond: 0, formal: 0 }, path = Object.create(null);
  function walk(x) {
    if (path[x.id]) return;   /* a cycle in the data is not followed */
    path[x.id] = 1;
    (x.requirements || []).forEach(function (r) {
      var id = String(r[1]), q = reqs.filter(function (y) { return y.id === id; })[0];
      if (q && !seen[id]) { seen[id] = 1; c.req++; c.cond += q.conditions; c.formal += q.formalized; }
    });
    (kids[x.id] || []).forEach(walk);
    path[x.id] = 0;
  }
  walk(g);
  return c;
}
var GT_KIND = M({ purpose: ['目的', 'gt gt-purpose'], goal: ['目標', 'gt gt-goal'], means: ['手段', 'gt gt-means'] });
function goalTree(goals, reqs, base) {
  var kids = Object.create(null), roots = [], ids = Object.create(null);
  goals.forEach(function (g) { ids[g.id] = 1; });
  goals.forEach(function (g) { if (g.parent && ids[g.parent]) (kids[g.parent] = kids[g.parent] || []).push(g); else roots.push(g); });
  function node(g, depth) {
    var c = goalCounts(g, kids, reqs), known = has(GT_KIND, g.kind);
    var li = h('li', { class: known ? GT_KIND[g.kind][1] : 'gt' },
      h('div', { class: 'gt-h' }, h('span', { class: 'gt-k' }, known ? GT_KIND[g.kind][0] : ['不明な種類: ', h('code', null, String(g.kind))]), h('span', { class: 'gt-id' }, g.id), h('span', { class: 'gt-t' }, g.title)),
      h('div', { class: 'gt-agg' }, '配下の要件 ' + c.req + ' 件（重複を除く）、その条件 ' + c.cond + ' 件（形式命題あり ' + c.formal + '、形式命題なし ' + (c.cond - c.formal) + '）。', prov('calc'), ' 実装についての検証結果: 未提供'));
    var ul = h('ul', { class: 'gt-list' });
    if (depth < 40) (kids[g.id] || []).forEach(function (k) { ul.appendChild(node(k, depth + 1)); });
    (g.requirements || []).forEach(function (r) {
      var q = reqs.filter(function (y) { return y.id === r[1]; })[0];
      if (!q) return;
      ul.appendChild(h('li', { class: 'gt gt-req' }, h('div', { class: 'gt-h' }, h('span', { class: 'gt-k' }, '要件'),
        q.full && base ? link(route('p', base, 'req', q.id), q.id) : h('span', { class: 'gt-id' }, q.id), h('span', { class: 'gt-t' }, q.title)),
        h('div', { class: 'gt-agg' }, '条件 ' + q.conditions + ' 件（形式命題あり ' + q.formalized + '、なし ' + (q.conditions - q.formalized) + '）' + (q.full ? '' : '。この試作では詳細ページを作っていない'))));
    });
    if (ul.childNodes.length) li.appendChild(ul);
    return li;
  }
  var tree = h('ul', { class: 'gt-list gt-root' });
  roots.forEach(function (g) { tree.appendChild(node(g, 0)); });
  return tree;
}
function pageSpec() {
  var tree = goalTree(F.goals, F.requirements, 'flowtract');
  var tc = 0, tf = 0; F.requirements.forEach(function (q) { tc += q.conditions; tf += q.formalized; });
  var body = h('div', null,
    h('p', { class: 'lead' }, F.project.about),
    sec('tree', '目的と目標のツリー', 1, function () {
      return [h('p', { class: 'note' }, '目的・目標・手段の行に出しているのは、配下の要件と条件の', h('strong', null, '数の集計'), 'である。目的や目標そのものが証明された、という意味ではない。数は達成の度合いでも評価でもない。'),
        h('p', { class: 'dim', id: 'tree-total' }, prov('calc'), ' 集計は、このページのスクリプトがカタログデータ（要件ごとの条件の数と、ツリーの結び付き）から数えたもので、カタログデータそのものではない。1 つの要件が 2 つの節に結び付いていても、配下の数では 1 回だけ数える（重複を除く）。カタログ全体: 要件 ' + F.requirements.length + ' 件、条件 ' + tc + ' 件（形式命題あり ' + tf + '、なし ' + (tc - tf) + '）。'),
        tree];
    }, prov('catalog')),
    sec('about-results', '検証結果について', 1, function () {
      return h('p', null, 'このプロジェクトは形式仕様そのものであり、', h('strong', null, '実装についての検証結果は与えられていない（検証結果未提供）'), '。各命題が「形式仕様の中の定理として Lean に検査されていること」は、実装（製品）がその命題を満たすことの証明とは別である。');
    }));
  return { title: F.project.title + ' 自身の形式仕様', crumbs: crumbs([route(''), '入口']), body: body };
}

function usedNotation(math) {
  var have = Object.create(null);
  (math.rules || []).forEach(function (r) { have[r] = 1; });
  (math.consts || []).forEach(function (c) { have[c] = 1; });
  if (math.hidden) have.hidden = 1;
  return D.leanref.filter(function (e) { return e.uses.some(function (u) { return have[u]; }); });
}
/* The author's words and the machine reading side by side, so that a difference between them is easy to notice.
 * `authored` = [[label, text]] of what the author wrote (condition text, docstring parts). */
function compare(authored, rec, name, opts) {
  var left = h('div', { class: 'cmp-author' }, h('div', { class: 'rb-head' }, h('strong', null, '著者の記述'), h('span', { class: 'dim' }, '（人が Lean に書いた文。命題と一致することは機械的に確かめていない）')));
  var any = false;
  authored.forEach(function (a) { if (a[1]) { any = true; left.appendChild(h('div', { class: 'cmp-item' }, h('div', { class: 'part-k' }, a[0]), typeof a[1] === 'string' ? h('p', null, inline(h('span'), a[1])) : a[1])); } });
  if (!any) left.appendChild(h('p', { class: 'dim' }, '書かれていない。'));
  var zero = rec && rec.reading && JSON.stringify(rec.reading).indexOf('0 番目と数える') >= 0;
  if (zero) left.appendChild(h('p', { class: 'count-note' }, prov('uiText'), ' 数え方の注意: 機械的な読み下しは、位置を 0 から数える（Lean の表記のとおり。「2 番目（先頭を 0 番目と数える）」は、先頭から 3 つ目）。著者の文が「3 列目」のように 1 から数えていれば、数字は 1 つずれて見える。同じ位置を指しているかどうかは、読む人が確かめる。'));
  return h('div', { class: 'cmp' }, left, h('div', { class: 'cmp-machine' }, rec && rec.reading ? rbPanel(rec, RULES, opts) : (rec ? rbNoReading(rec) : rbMissing(name))));
}
function authorVars(vars) {
  if (!vars || !vars.length) return null;
  var ul = h('ul', { class: 'defs' });
  vars.forEach(function (v) { ul.appendChild(h('li', null, h('span', { class: 'rd-var' }, v[0]), ' — ', inline(h('span'), v[1] || ''), v[2] ? h('span', { class: 'dim' }, '（例: ', inline(h('span'), v[2]), '）') : null)); });
  return ul;
}
function statementBlock(name, cond) {
  var d = F.decls[name], box = h('div', { class: 'stmt', id: safeId('s-' + name) });
  if (!d) { box.appendChild(h('p', null, h('code', null, name), ' — この試作のデータに無い。')); return box; }
  var m = d.math, rec = D.readings.records[name], au = (rec && rec.author) || {};
  box.appendChild(h('div', { class: 'stmt-h' }, h('code', { class: 'stmt-n' }, name), h('span', { class: 'dim' }, ' 形式仕様の中の定理（Lean が検査）。実装についての検証結果: 未提供')));
  var first = String(d.doc || '').split(/\n\s*\n/)[0];
  box.appendChild(compare([['条件の文', cond ? cond.title : null], ['条件の説明', cond ? cond.about : null], ['この定理の説明（docstring の冒頭）', first ? first.replace(/\n/g, ' ') : null],
    ['意味', au.mean], ['例', au.ex], ['変数', authorVars(au.vars)]], rec, name));
  if (!(rec && rec.formula) && m && m.m) box.appendChild(h('div', { class: 'part' }, h('div', { class: 'part-k' }, '数式 ', prov('catalog')), formulaView(m, RULES)));
  if (m && m.vars && m.vars.length) box.appendChild(sec('v-' + name, '変数（' + m.vars.length + '）', 3, function () {
    var about = Object.create(null); ((d.about || {}).vars || []).forEach(function (v) { about[v[0]] = v; });
    var t = h('table', { class: 'plain' }, h('thead', null, h('tr', null, h('th', null, '名前'), h('th', null, '意味（著者）'), h('th', null, '具体例（著者）'), h('th', null, '型'))));
    var tb = h('tbody');
    m.vars.forEach(function (v) {
      var a = about[v.n];
      tb.appendChild(h('tr', null, h('td', null, h('span', { class: 'fv' }, v.n)), h('td', null, a ? inline(h('span'), a[1] || '') : h('span', { class: 'dim' }, '書かれていない')), h('td', null, a && a[2] ? inline(h('span'), a[2]) : h('span', { class: 'dim' }, '—')), h('td', null, h('code', null, segText(v.ty)))));
    });
    t.appendChild(tb);
    return h('div', { class: 'scroll-x' }, t);
  }, prov('catalog')));
  if (m && m.consts && m.consts.length) box.appendChild(sec('d-' + name, '参照する定義（' + m.consts.length + '）', 3, function () {
    var ul = h('ul', { class: 'defs' });
    m.consts.forEach(function (c) {
      var r = F.refs[c], mean = r && r.about && r.about.mean;
      ul.appendChild(h('li', null, h('code', null, c), r ? h('div', null, mean ? inline(h('span'), mean) : inline(h('span', { class: 'dim' }, ''), String(r.doc || '').split(/\n\s*\n/)[0].replace(/\n/g, ' ') || '説明は書かれていない')) : h('div', { class: 'dim' }, '外部ライブラリの宣言、またはこの試作のデータに無い')));
    });
    return ul;
  }, prov('catalog')));
  if (m) box.appendChild(sec('n-' + name, 'この式を読むための記法', 3, function () {
    var ul = h('ul', { class: 'defs' });
    (m.rules || []).forEach(function (id) { var s = RULES[id]; if (s) ul.appendChild(h('li', null, h('span', { class: 'sym' }, s.sym), ' ', h('strong', null, s.read), h('div', null, s.mean))); });
    var lean = usedNotation(m), ul2 = h('ul', { class: 'defs' });
    lean.forEach(function (e) { ul2.appendChild(h('li', null, h('span', { class: 'sym' }, e.form), ' ', h('strong', null, e.read), h('div', null, inline(h('span'), e.mean)))); });
    return [h('div', { class: 'part-k' }, '記号 ', prov('catalog')), ul, lean.length ? mockBlock('mockRef', h('div', { class: 'part-k' }, 'Lean 固有の記法'), ul2) : null,
      h('p', null, link(route('ref', 'notation'), '記号と Lean 固有記法の一覧'))];
  }));
  box.appendChild(sec('l-' + name, 'Lean の表記（原文）', 3, function () { return h('pre', { class: 'lean', lang: 'en' }, d.source); }, prov('catalog')));
  return box;
}
function pageSpecReq(rid, q) {
  var r = F.requirements.filter(function (x) { return x.id === rid; })[0];
  if (!r || !r.full) return { title: '要件 ' + String(rid == null ? '' : rid), crumbs: [[route(''), '入口']], body: h('p', null, 'この試作では、この要件の詳細ページを作っていない。') };
  var focus = q.c ? Number(q.c) : 0;
  var body = h('div', null,
    h('p', { class: 'lead' }, r.purpose),
    kv([['対象', r.subject], ['分類', r.category]]),
    sec('scene', '利用シーン', 1, function () { return sceneView(D.scenes.flowtract[rid]); }),
    h('h2', { id: 'conds', class: 'sec-like' }, '満たすべき条件（' + r.parts.length + '）', prov('catalog')));
  r.parts.forEach(function (p, i) {
    var n = i + 1, formal = p.statements.length > 0;
    var open = focus ? focus === n : (state.level >= 2 && n === 1);
    var d = h('details', { class: 'cond' + (formal ? '' : ' cond-un'), id: 'c' + n });
    d.appendChild(h('summary', null, h('span', { class: 'cond-n' }, '条件 ' + n), h('span', { class: 'cond-t' }, p.title),
      h('span', { class: 'cond-ax' }, formalMark(formal), mark('notProvided'))));
    var inner = h('div', { class: 'cond-b' }), built = false;
    function fill() {
      if (built) return; built = true;
      inner.appendChild(h('p', null, p.about));
      if (!formal) inner.appendChild(h('p', { class: 'note-strong' }, 'この条件には形式命題が無い。言葉で書かれているだけで、何も検証されない。'));
      p.statements.forEach(function (s) { inner.appendChild(statementBlock(s, p)); });
    }
    d.appendChild(inner);
    d.addEventListener('toggle', function () { if (d.open) fill(); });
    if (open) { d.open = true; fill(); }
    body.appendChild(d);
  });
  var NOTE = M({ 'Flowtract.Traceability.Entry.scope': '適用範囲と制約', 'Flowtract.Traceability.Entry.limits': 'この要件が保証しないこと', 'Flowtract.Traceability.Entry.trust': '信頼しているもの（信頼境界）' });
  (r.notes || []).forEach(function (nt, i) {
    body.appendChild(sec('note' + i, has(NOTE, nt[0]) ? NOTE[nt[0]] : String(nt[0]), String(nt[0]).indexOf('limits') >= 0 ? 1 : 2, function () {
      var ul = h('ul'); nt[1].forEach(function (t) { ul.appendChild(h('li', null, t)); }); return ul;
    }, prov('catalog')));
  });
  if (r.supporting.length) body.appendChild(sec('support', '補助定理（' + r.supporting.length + '）', 3, function () {
    var ul = h('ul'); r.supporting.forEach(function (s) { ul.appendChild(h('li', null, h('code', null, s))); }); return ul;
  }, prov('catalog')));
  return { title: r.id + ' ' + r.title, crumbs: crumbs([route(''), '入口'], [route('p', 'flowtract'), 'Flowtract 自身の形式仕様']), body: body, focus: focus ? 'c' + focus : null };
}

/* ------------------------------------------------------------------ pipeline pages ---- */
function pipeCrumbs(pid) { return crumbs([route(''), '入口'], [route('p', pid), pipe(pid).title]); }
function pagePipe(pid) {
  var p = pipe(pid), r = p.r;
  var body = h('div', null,
    h('p', { class: 'lead' }, SYSTEM.purpose, ' ', h('span', { class: 'by' }, '（要件体系の目的。著者の文）')),
    freshBar(),
    variantSwitch('headline', { a: '案 1: 結論と「述べていないこと」を並べる', b: '案 2: 台帳（軸ごとの表）' }),
    h('div', { class: 'with-prov' }, shown() ? prov(p.prov) : null, headline(pid, r)),
    sec('scene', '利用シーン', 1, function () { return sceneView(D.scenes.shop.system); }),
    sec('reqs', '要件と条件の状態', 1, function () {
      var t = h('table', { class: 'plain conds' }, h('thead', null, h('tr', null, h('th', null, '要件'), h('th', null, '条件（著者の文）'), h('th', null, '形式化'), h('th', null, '判定'))));
      var tb = h('tbody');
      SYSTEM.requirements.forEach(function (q) {
        q.conditions.forEach(function (c, i) {
          var props = c.propositions.map(function (x) { return propOf(r, x.id); });
          var tr = h('tr', { class: c.propositions.length ? null : 'row-un' });
          if (!i) tr.appendChild(h('td', { rowspan: String(q.conditions.length) }, link(route('p', pid, 'reqs') + '?r=' + encodeURIComponent(q.id), q.id), h('div', null, q.title)));
          tr.appendChild(h('td', null, c.text));
          tr.appendChild(h('td', null, formalMark(c.propositions.length > 0)));
          tr.appendChild(h('td', null, c.propositions.length ? props.map(function (x) { return [x ? rmark(x.result) : (shown() ? '報告にこの命題が無い' : mark('notProvided')), partialNote(x)]; }) : mark('none', '判定なし（命題が無い）')));
          tb.appendChild(tr);
        });
      });
      t.appendChild(tb);
      return [shown() ? repNote() : null, h('div', { class: 'scroll-x' }, t), h('p', { class: 'dim' }, '要件・条件の文は Lean に書かれたもの。', prov('shopSource'), shown() ? [' 判定は報告による。', prov(p.prov)] : null)];
    }),
    sec('normal', '正常実行（業務要件とは別の命題）', 1, function () {
      return [h('p', null, '前提を満たすどの入力でも、形式モデル上の実行が成功する（実行時エラーが起きない）こと。Flowtract が要件体系ごとに生成する。'),
        h('p', null, !shown() ? mark('notProvided') : r.normal ? rmark(r.normal.result) : '報告に無い', ' ', link(route('p', pid, 'normal'), '詳細'))];
    }, shown() ? prov(p.prov) : null),
    shown() && r.counterexamples.length ? sec('cxs', (isCurrent() ? '確認された反例' : '保存された報告が挙げている反例') + '（' + r.counterexamples.length + '）', 1, function () {
      var ul = h('ul');
      r.counterexamples.forEach(function (c, i) { ul.appendChild(h('li', null, link(route('p', pid, 'cx', String(i)), c.violates === 'normalExecution' ? '正常実行の反例' : c.proposition + ' の反例'), ' — ', said('形式モデル上の反例'))); });
      return [repNote(), ul];
    }, prov(p.prov)) : null,
    sec('sql', '検証した SQL', 2, function () { return [h('p', { class: 'dim' }, p.sqlNote), h('pre', { class: 'lean', lang: 'en' }, String(p.sql).trim())]; }, prov(pid === 'shop' ? 'shopSource' : 'reportScene')),
    sec('more', 'この対象のほかの画面', 1, function () {
      return h('ul', null,
        h('li', null, link(route('p', pid, 'reqs'), '要件・条件・形式命題')), h('li', null, link(route('p', pid, 'premises'), '外部前提')),
        h('li', null, link(route('p', pid, 'pipeline'), 'パイプラインの依存関係')), h('li', null, link(route('p', pid, 'examples'), '具体例の判定')),
        h('li', null, link(route('p', pid, 'scope'), '保証の範囲と信頼境界')), h('li', null, link(route('p', pid, 'saved'), '保存された検証結果')));
    }));
  return { title: shortTable(SYSTEM.target) + ' — ' + SYSTEM.title, crumbs: crumbs([route(''), '入口']), body: body };
}

var EV_ROLE = M({ proof: '証明', counterexampleCandidate: '反例の候補' });
function evidenceFacts(p) {
  if (!shown()) return noReport('証拠についての事実');
  if (!p || !p.evidence.length) return h('p', { class: 'dim' }, said('証拠は与えられていない。'));
  var ul = h('ul', { class: 'defs' });
  p.evidence.forEach(function (e) {
    var f = (e.facts || {}).proof || {};
    ul.appendChild(h('li', null, h('code', null, e.proof), ' — ', has(EV_ROLE, e.role) ? EV_ROLE[e.role] : ['不明な役割: ', h('code', null, String(e.role))],
      kv([['型が今回の証明目標か', f.typeIsGoalOfThisRun], ['カーネルが受け付けたか', f.kernelAccepted], ['依存する公理', (f.axioms || []).join('、')],
        ['公理は許されたものだけか（報告の axiomsAllowed）', f.axiomsAllowed],
        ['充足可能性の証人', e.witness && e.witness !== '[anonymous]' ? h('code', null, e.witness) : null]])));
  });
  return [repNote(), isCurrent() ? null : h('p', { class: 'dim' }, '「今回」とは、報告を保存した実行のことである。'), ul];
}
function pipeStatement(pid, prop, r, cond) {
  var d = D.shop.decls[prop.statement], res = propOf(r, prop.id), rec = D.readings.records[prop.statement], au = (rec && rec.author) || (d && d.about) || {};
  var box = h('div', { class: 'stmt' });
  box.appendChild(h('div', { class: 'stmt-h' }, h('code', { class: 'stmt-n' }, prop.id), h('span', { class: 'dim' }, ' 文: '), h('code', null, prop.statement)));
  box.appendChild(compare([['条件の文', cond ? cond.text : null], ['意味', au.mean], ['例', au.ex]], rec, prop.statement, { openFormula: state.level >= 2 }));
  var goal = D.readings.records['Shop.Goals.«' + prop.id + '».post'];
  if (pid === 'shop') box.appendChild(sec('goal-' + prop.id, '生成された証明目標の読み下し', 3, function () {
    return [h('p', { class: 'dim' }, 'Flowtract がこの命題と実装のモデルから作った証明目標。証明は、この命題そのものではなく、この目標を示す。'), goal ? rbPanel(goal, RULES) : rbMissing('Shop.Goals.«' + prop.id + '».post')];
  }));
  box.appendChild(sec('ev-' + prop.id, '判定の根拠（証拠についての事実）', 2, function () {
    return [evidenceFacts(res), shown() ? kv([['命題に明示された前提', res ? res.stated.join('、') : null], ['証明が使った前提', res ? res.used.join('、') : null]]) : null];
  }, shown() ? prov(pipe(pid).prov) : null));
  if (d) {
    var refs = (d.references || []).filter(function (n) { return D.shop.decls[n] && n !== prop.statement; });
    if (refs.length) box.appendChild(sec('df-' + prop.id, '参照する定義（' + refs.length + '）', 2, function () {
      var ul = h('ul', { class: 'defs' });
      refs.forEach(function (n) { var x = D.shop.decls[n]; ul.appendChild(h('li', null, h('code', null, n), kv([['意味', x.about && x.about.mean ? inline(h('span'), x.about.mean) : null], ['例', x.about && x.about.ex ? inline(h('span'), x.about.ex) : null]]), h('details', { class: 'orig' }, h('summary', null, 'Lean の表記'), h('pre', { class: 'lean', lang: 'en' }, x.source)))); });
      return ul;
    }, prov('shopCatalog')));
    box.appendChild(sec('ln-' + prop.id, 'Lean の表記（原文）', 3, function () { return h('pre', { class: 'lean', lang: 'en' }, d.source); }, prov('shopCatalog')));
  }
  return box;
}
function pagePipeReqs(pid, q) {
  var p = pipe(pid), r = p.r, variant = state.variant.reqs || 'a';
  var body = h('div', null, freshBar(), variantSwitch('reqs', { a: '案 1: 文書型（条件の右に状態）', b: '案 2: 台帳型（表から開く）' }));
  SYSTEM.requirements.forEach(function (rq) {
    var block = h('section', { class: 'req', id: safeId('r-' + rq.id) });
    block.appendChild(h('h2', { class: 'sec-like' }, h('span', { class: 'req-id' }, rq.id), rq.title, prov('shopSource')));
    block.appendChild(h('p', null, h('span', { class: 'by' }, 'なぜ必要か（著者）: '), rq.purpose));
    if (D.scenes.shop[rq.id]) block.appendChild(h('details', { class: 'info' }, h('summary', null, '利用シーン'), sceneView(D.scenes.shop[rq.id])));
    var list = h('div', { class: variant === 'b' ? 'cond-table' : 'cond-doc' });
    rq.conditions.forEach(function (c, i) {
      var formal = c.propositions.length > 0, res = formal ? propOf(r, c.propositions[0].id) : null;
      var v = formal ? verdictOf(r, res) : 'none';
      var cxi = -1; r.counterexamples.forEach(function (x, k) { if (formal && x.proposition === c.propositions[0].id) cxi = k; });
      var d = h('details', { class: 'cond' + (formal ? '' : ' cond-un'), id: safeId(rq.id + '-c' + (i + 1)) });
      d.appendChild(h('summary', null, h('span', { class: 'cond-n' }, '条件 ' + (i + 1)), h('span', { class: 'cond-t' }, c.text),
        h('span', { class: 'cond-ax' }, formalMark(formal), v === 'none' ? mark('none', '判定なし') : res ? rmark(v) : (shown() ? '報告にこの命題が無い' : mark('notProvided')))));
      var inner = h('div', { class: 'cond-b' });
      /* the two marks are in the heading of the condition; here only what they do not say */
      inner.appendChild(axes(formal, v, res ? res.reasons : null, cxi >= 0 ? link(route('p', pid, 'cx', String(cxi)), '反例を見る') : null, true));
      add(inner, partialNote(res));
      if (!formal) inner.appendChild(h('p', { class: 'note-strong' }, 'この条件には形式命題が無い。「検証成立」は、この条件について何も述べていない。必要なら、テストやアサーションなど別の方法で確かめる。'));
      c.propositions.forEach(function (x) { inner.appendChild(pipeStatement(pid, x, r, c)); });
      d.appendChild(inner);
      if (variant === 'a' || q.r === rq.id) d.open = state.level >= 1 && (variant === 'a');
      if (variant === 'a') d.open = true;
      list.appendChild(d);
    });
    block.appendChild(list);
    body.appendChild(block);
  });
  body.appendChild(h('p', null, link(route('p', pid, 'examples'), '具体例の判定を見る'), ' ／ ', link(route('p', pid, 'normal'), '正常実行の保証を見る')));
  return { title: '要件・条件・形式命題', crumbs: pipeCrumbs(pid), body: body, focus: q.r ? safeId('r-' + q.r) : null };
}
function pagePipeNormal(pid) {
  var p = pipe(pid), r = p.r, n = r.normal, cxi = -1;
  r.counterexamples.forEach(function (x, k) { if (x.violates === 'normalExecution') cxi = k; });
  var body = h('div', null, freshBar(),
    h('p', { class: 'lead' }, '正常実行は、業務要件とは別の命題である。業務要件の命題（成功した実行の結果についての命題）がすべて証明されていても、実行が失敗しうるなら、検証は成立しない。'),
    h('div', { class: 'with-prov' }, shown() ? prov(p.prov) : null, shown() && !n ? h('p', null, '報告に、正常実行の項目が無い。') : axes(true, n ? n.result : 'none', n ? n.reasons : null, cxi >= 0 ? link(route('p', pid, 'cx', String(cxi)), '反例を見る') : null)),
    sec('what', '何を述べる命題か', 1, function () {
      return [h('ul', null,
        h('li', null, '宣言されたスキーマに適合し、要件体系に明示された前提をすべて満たす、どの入力についても、'),
        h('li', null, '形式モデル上の実行は、どれも成功する（SQL の形式意味論の実行時エラーが起きない。結果の無い実行も無い）。')),
        h('p', { class: 'dim' }, prov('uiText'), ' 利用者はこの命題を省けない。Flowtract が生成し、証明が無ければ検証は成立しない。'), shown() && n ? english(n.text) : null];
    }),
    sec('read', 'この命題の機械的な読み下し', 1, function () {
      var rec = D.readings.records['Shop.Goals.normalExecution'];
      if (pid !== 'shop') return rbMissing(null, 'この場面（SQL を差し替えたコンパイル結果）の証明目標は、調査の出力に無い。');
      return [h('p', { class: 'dim' }, '展開しない形では、定義の名前を呼ぶ 1 行だけである。内容は「定義の展開をすべて開く」で読める（' + (rec ? rec.measure.linesUnfolded : '?') + ' 行）。'), rec ? rbPanel(rec, RULES) : rbMissing('Shop.Goals.normalExecution')];
    }),
    sec('not', 'この命題に含まれないこと', 1, function () {
      return h('ul', null, h('li', null, 'BigQuery の割り当て、リソースの上限、権限、ジョブやフレームワークの障害。'), h('li', null, '形式意味論に無い失敗。'), h('li', null, '実データでの確認（SQL は実行していない）。'));
    }, prov('uiText')),
    sec('ev', '判定の根拠', 2, function () { return !shown() || !n ? evidenceFacts(n) : [kv([['証明目標', h('code', null, n.goal)], ['明示された前提', n.stated.join('、')], ['証明が使った前提', n.used.join('、')]]), evidenceFacts(n)]; }, shown() ? prov(p.prov) : null));
  return { title: '正常実行の保証', crumbs: pipeCrumbs(pid), body: body };
}
function pagePipePremises(pid) {
  var p = pipe(pid), r = p.r;
  if (!shown()) return { title: '外部前提', crumbs: pipeCrumbs(pid), body: h('div', null, freshBar(), noReport('前提の一覧'), h('p', null, '前提の定義そのもの（Lean に書かれたもの）は、要件のページで読める。')) };
  var body = h('div', null, freshBar(), repNote(),
    h('p', { class: 'lead' }, '証明は、ここに挙げた前提のもとで成り立つ。前提が実際に成り立つかどうかを、Flowtract は確かめていない。どれをテストやアサーションで確かめるかは、利用者が判断する（Flowtract は、テストを省いてよいかどうかを決めない）。'),
    sec('stated', '明示された前提（要件体系の著者が Lean に書いたもの）', 1, function () {
      var ul = h('ul', { class: 'as-list' });
      r.assumptions.forEach(function (a) { ul.appendChild(assumptionItem(a, r)); });
      var users = r.stated.common.length + r.stated.individual.length;
      return [h('p', { class: 'dim' }, users ? null : 'この対象の要件体系が明示している前提は、外部入力のスキーマの宣言だけである（共通前提 0 件、個別前提 0 件）。', prov(p.prov)), ul,
        h('p', null, '前提は 2 種類だけである。', h('strong', null, '共通前提'), 'は、どの命題にも、正常実行にも前提となる。', h('strong', null, '個別前提'), 'は、それが書かれた命題と、正常実行の前提となる。正常実行は、共通前提と、すべての個別前提を合わせたもののもとで証明される。正常実行にだけ要る前提は、共通前提として書く。'),
        english(r.stated.text)];
    }),
    sec('kinds', '共通前提と個別前提の見え方（実際の報告 2 件）', 1, function () {
      var out = [h('p', null, 'この対象には利用者の書いた前提が無いので、共通前提と個別前提の見え方は、別の実行の報告で示す。フィクスチャの小さな要件体系（Shop.PipelineTest）に「どの注文の金額も INT64 の最大値ではない」という前提を足し、SQL を ', h('code', null, 'amount_cents + 1'), ' に差し替えたもの（scripts/check_counterexample.py の場面 9 が作るプロジェクト）に対する、実際の verify の報告である。この対象（mart.valid_orders の要件体系）の前提ではない。')];
      [['scene9-common', '共通前提として書いた場合'], ['scene9-individual', '個別前提として書いた場合']].forEach(function (x) {
        var q = D.reports[x[0]], ul = h('ul', { class: 'as-list' }), tb = h('tbody');
        if (!q) { out.push(h('p', null, x[1] + ': 報告が、この試作のデータに無い。')); return; }
        q.assumptions.filter(function (a) { return a.scope !== 'declaredSchema'; }).forEach(function (a) { ul.appendChild(assumptionItem(a, q)); });
        q.props.concat(q.normal ? [q.normal] : []).forEach(function (pr) {
          tb.appendChild(h('tr', null, h('td', null, pr === q.normal ? '正常実行（Flowtract が生成）' : h('code', null, pr.id)), h('td', null, rmark(pr.result)),
            h('td', null, (pr.common || []).join('、') || '（無し）'), h('td', null, (pr.individual || []).join('、') || '（無し）')));
        });
        out.push(h('h3', null, x[1], ' ', prov('reportScene9')),
          h('p', null, 'この報告の結論: ', h('strong', null, said((q.established === true ? '検証成立' : q.established === false ? '検証不成立' : '不明な値') + '（終了コード ' + String(q.exit) + '）')), '。要件体系の前提の一覧: 共通前提 ' + q.stated.common.length + ' 件、個別前提 ' + q.stated.individual.length + ' 件',
            q.stated.individual.length ? '（' + q.stated.individual.map(function (i) { return i.name + ' → ' + i.propositions.join('、'); }).join('; ') + '）' : '', '。'),
          ul,
          h('div', { class: 'scroll-x' }, h('table', { class: 'plain' }, h('thead', null, h('tr', null, h('th', null, '命題'), h('th', null, '判定'), h('th', null, 'この命題の共通前提'), h('th', null, 'この命題の個別前提'))), tb)));
      });
      out.push(h('p', { class: 'dim' }, '前提の内容（Lean の docstring や述語）は、報告には入っていない。製品では、カタログの側の前提の定義と読み下しを、ここに並べる。'));
      var mock = h('ul', { class: 'as-list' });
      D.overlays.assumptions.forEach(function (a) { mock.appendChild(assumptionItem(a, null)); });
      out.push(mockBlock('mockOverlay', h('p', null, '利用者の書いた前提が「今回の証明では未使用」「使用が判定できない」に分類された場合の見え方。この 2 つの分類を持つ実際の報告は無いので、仮の前提で示す:'), mock));
      return out;
    }),
    sec('aread', '前提の読み下しの例', 2, function () {
      var rec = D.readings.records['Shop.CounterexampleTest.noZeroAmountOrders'];
      return [h('p', { class: 'dim' }, 'この対象の要件体系には、利用者が書いた前提（AssumptionDef）が無い。前提の読み下しの見え方を示すために、フィクスチャの別の要件体系（Shop.CounterexampleTest）の前提を出している。この対象の前提ではない。'),
        rec ? compare([['意味', (rec.author || {}).mean], ['例', (rec.author || {}).ex]], rec, rec.id) : rbMissing('Shop.CounterexampleTest.noZeroAmountOrders')];
    }),
    sec('schema', '外部スキーマの前提', 1, function () {
      var out = [];
      r.premises.filter(function (x) { return x.kind === 'inputSchema'; }).forEach(function (x) {
        var t = h('table', { class: 'plain' }, h('thead', null, h('tr', null, h('th', null, '列'), h('th', null, '型'), h('th', null, 'モード'))));
        var tb = h('tbody'); x.columns.forEach(function (c) { tb.appendChild(h('tr', null, h('td', null, h('code', null, c.name)), h('td', null, c.type.kind), h('td', null, c.mode))); });
        t.appendChild(tb);
        out.push(h('h3', null, h('code', null, x.table)), h('p', null, PREMISE.inputSchema[1]), h('div', { class: 'scroll-x' }, t), english(x.text));
      });
      return out;
    }, prov(p.prov)),
    sec('env', '実行環境の前提', 1, function () {
      var ul = h('ul', { class: 'as-list' });
      r.premises.filter(function (x) { return x.kind !== 'inputSchema'; }).forEach(function (x) {
        var g = has(PREMISE, x.kind) ? PREMISE[x.kind] : ['前提（報告の種別: ' + String(x.kind) + '）', ''];
        ul.appendChild(h('li', { class: 'as' }, h('div', { class: 'as-h' }, h('strong', null, g[0])), g[1] ? h('p', null, g[1]) : null,
          x.tables ? kv([['関係するテーブル', x.tables.join('、')]]) : null, g[1] ? english(x.text) : h('p', { lang: 'en' }, x.text)));
      });
      return [h('p', { class: 'dim' }, '見出しと日本語の文は、報告の種別ごとの固定文である。', prov('uiText')), ul];
    }, prov(p.prov)));
  return { title: '外部前提', crumbs: pipeCrumbs(pid), body: body };
}
function pagePipePipeline(pid) {
  var r = pipe(pid).r, groups = Object.create(null), m = D.overlays.pipeline, body;
  if (shown()) r.notAnalysed.forEach(function (x) { (groups[x.node] = groups[x.node] || []).push(x.feature + ': ' + x.declared); });
  body = h('div', null, freshBar(),
    h('p', { class: 'lead' }, '検証がすでに持っている依存閉包を、そのまま表示する。列ごとの系譜、変更の影響、SQL の行と要件の対応は扱わない。'));
  if (pid === 'shop') {
    /* the answer of `translate` was made for the real compile result of this pipeline only */
    var t = D.translate, nodes = t.nodes.concat(t.sources.map(function (s) { return { name: s.table, kind: 'source', reads: [] }; }));
    body.appendChild(sec('closure', '依存閉包（translate の答え）', 1, function () {
      return [h('p', { class: 'dim' }, 'これは translate の答えで、検証の報告ではない。保存された報告の状態の切り替えは、この節には掛からない。'), closureTree(nodes, t.target, t.sources),
        h('p', { class: 'dim' }, '◆ 内部の処理（SQL が形式モデルに入り、検証の対象になる）／ ◇ 外部入力（内容は前提。スキーマは Lean の宣言）')];
    }, prov('translate')));
    body.appendChild(sec('dropped', '外部入力の列のうち、値のモデルに無い列', 2, function () {
      var out = [];
      t.sources.forEach(function (s) {
        out.push(h('h3', null, h('code', null, s.table)));
        var ul = h('ul'); s.dropped.forEach(function (c) { ul.appendChild(h('li', null, h('code', null, c.name), '（', c.type, '）— ', h('span', { lang: 'en' }, c.reason))); });
        out.push(s.dropped.length ? ul : h('p', { class: 'dim' }, '無い。'));
      });
      return out;
    }, prov('translate')));
  } else {
    body.appendChild(sec('closure', '依存閉包', 1, function () {
      var out = [h('p', { class: 'note-strong' }, 'この場面（SQL を差し替えたコンパイル結果）の translate の答えは、この試作のデータに無い。mart.valid_orders の実コンパイル結果の依存閉包を、この場面のものとして出すことはしない。')];
      if (!shown()) { out.push(noReport('報告が挙げる閉包のノード')); return out; }
      var ul = h('ul', { class: 'defs' });
      ((r.closure || {}).nodes || []).forEach(function (n) { ul.appendChild(h('li', null, h('code', null, n.node), kv([['対応の状態（報告の値）', h('code', null, String(n.support))], ['定義のダイジェスト', h('code', null, n.definitionDigest)]]))); });
      out.push(repNote(), h('p', null, '検証の報告が挙げている、閉包のノード（読む・読まれるの関係は、報告に無い）:'), ul);
      return out;
    }, shown() ? prov(pipe(pid).prov) : null));
  }
  body.appendChild(sec('outside', '閉包の外（今回の検証の対象ではないノード）', 2, function () {
    if (!shown()) return noReport('閉包の外のノードの一覧');
    var ul = h('ul', { class: 'defs' });
    Object.keys(groups).sort().forEach(function (n) { ul.appendChild(h('li', null, h('code', null, n), h('div', { class: 'dim' }, longText(groups[n].join(' ／ '), 160)))); });
    return [repNote(), h('p', null, '同じプロジェクトにあるが、検証対象の閉包に入っていないノードのうち、対応範囲外の宣言を持つもの（' + Object.keys(groups).length + '）。これらが閉包のテーブルを書き換えないことは、外部前提である。'), ul];
  }, shown() ? prov(pipe(pid).prov) : null));
  body.appendChild(sec('mock', '上流が複数ある場合の見え方', 1, function () {
    return mockBlock('mockOverlay', closureTree(m.nodes, m.target, null));
  }));
  return { title: 'パイプラインの依存関係', crumbs: pipeCrumbs(pid), body: body };
}
var EX = M({ required: ['必須', '◎', 'この仕様が許すどの出力でも、そうなる。'], forbidden: ['禁止', '✕', 'この仕様が許すどの出力でも、そうならない。'], optional: ['任意', '△', 'そうなる出力も、そうならない出力も、この仕様は許す（両方の証人がある）。'],
  unsatisfiable: ['充足不能', '∅', '前提は満たすが、この仕様が許す出力が 1 つも無い。'], undetermined: ['判定不能', '？', '使える方法では判定できない。「任意」ではない。'], outOfPremises: ['前提外', '—', '入力が、宣言された前提を満たさない。'] });
var EX_CLASS = M({ required: 'ex ex-required', forbidden: 'ex ex-forbidden', optional: 'ex ex-optional', unsatisfiable: 'ex ex-unsatisfiable', undetermined: 'ex ex-undetermined', outOfPremises: 'ex ex-outOfPremises' });
var GROUND = M({ enumeration: '許される出力をすべて列挙', witnessSearch: '証人の探索（必須・禁止は決められない方法）', proof: '人が書いた証明を検査', computedAndProof: '計算と証明' });
function ground(g) { return has(GROUND, g) ? GROUND[g] : '不明な値: ' + String(g); }
function exMark(v) {
  if (!has(EX, v)) return h('span', { class: 'st st-unknown' }, '不明な値: ', h('code', null, typeof v === 'string' ? v : JSON.stringify(v)));
  var e = EX[v]; return h('span', { class: EX_CLASS[v], title: e[2] }, h('span', { class: 'st-m', 'aria-hidden': 'true' }, e[1]), e[0]);
}
function rowText(row) { return '[' + row.map(function (c) { return c.t === 'null' ? 'NULL' : c.v; }).join(', ') + ']'; }
function bagText(rows) { return rows.length ? rows.map(rowText).join('、') : '（0 行）'; }
function pagePipeExamples(pid) {
  var E = D.examples, sel = state.variant.exSystems || ['full', 'necessary-only'];
  if (pid !== 'shop') return { title: '具体例の判定', crumbs: pipeCrumbs(pid), body: h('div', null, freshBar(),
    h('p', { class: 'note-strong' }, 'この場面（SQL を差し替えたコンパイル結果）についての具体例の判定は、この試作のデータに無い。調査の出力は、フィクスチャの要件体系と、フィクスチャの実際の SQL の形式モデルについてのものなので、この場面のものとしては出さない。'),
    h('p', null, link(route('p', 'shop', 'examples'), 'mart.valid_orders（検証が成立した例）の具体例の判定を見る'))) };
  var study = function (s) { return s.fixture ? h('span', { class: 'st st-plain' }, 'フィクスチャの体系') : h('span', { class: 'st st-hollow' }, '調査用に作った体系'); };
  var body = h('div', null, freshBar(),
    h('p', { class: 'dim' }, 'この画面の判定は、検証の報告によるものではない（調査用の試作が形式仕様から計算したもの）。上の「保存された報告の状態」は、この画面の内容を変えない。'),
    h('p', { class: 'lead' }, '具体的な入力に対して、形式仕様から何が導かれるかを示す。示すのは「仕様が求めること」であり、いまの SQL が出力する結果ではない（それは右端の列に分けて示す）。'),
    h('p', { class: 'note' }, prov('realExample'), ' 判定は、調査用の試作（research/example-judgement）が計算したもので、製品の機能ではない。フィクスチャの要件体系そのものは「', E.systems[0].title, '」だけで、ほかの要件体系は、比較のために調査で作られたものである。具体例の有無や判定は、検証の成立の条件ではない。'));
  var pick = h('div', { class: 'variant' }, h('span', null, '並べる要件体系: '));
  E.systems.forEach(function (s) {
    var on = sel.indexOf(s.id) >= 0;
    pick.appendChild(h('button', { type: 'button', class: 'chip' + (on ? ' on' : ''), 'aria-pressed': String(on), title: s.about, onclick: function () {
      var next = sel.filter(function (x) { return x !== s.id; }); if (!on) next.push(s.id);
      state.variant.exSystems = E.systems.map(function (x) { return x.id; }).filter(function (x) { return next.indexOf(x) >= 0; }); render();
    } }, s.title + (s.fixture ? '' : '〔調査用〕')));
  });
  body.appendChild(pick);
  var systems = E.systems.filter(function (s) { return sel.indexOf(s.id) >= 0; });
  body.appendChild(sec('legend', '判定の区分', 1, function () {
    var ul = h('ul', { class: 'ex-legend' }); Object.keys(EX).forEach(function (k) { ul.appendChild(h('li', null, exMark(k), ' ', EX[k][2])); }); return ul;
  }, prov('uiText')));
  body.appendChild(sec('systems', '並べている要件体系', 1, function () {
    var ul = h('ul', { class: 'defs' });
    systems.forEach(function (s) { ul.appendChild(h('li', null, h('strong', null, s.title), ' ', study(s), h('div', null, s.about), h('div', { class: 'dim' }, '命題: ' + s.statements.join('、') + (s.assumptions.length ? '／前提: ' + s.assumptions.join('、') : '') + '／判定の方法: ' + ground(s.method)))); });
    return ul;
  }, prov('realExample')));
  E.examples.forEach(function (e) {
    body.appendChild(sec('ex-' + e.id, '例: ' + e.title, 1, function () {
      var out = [];
      e.inputs.forEach(function (t) {
        var meta = E.inputTables.filter(function (x) { return x.table === t.table; })[0] || { modelColumns: [], columnsNotInValueModel: [] };
        out.push(h('div', { class: 'cx-tname' }, '入力 ', h('code', null, t.table)));
        out.push(dataTable({ columns: meta.modelColumns, rows: t.rows }, meta.columnsNotInValueModel));
      });
      if (e.note) out.push(h('p', { class: 'dim' }, e.note));
      var t = h('table', { class: 'plain examples' }, h('thead', null, h('tr', null, h('th', null, '問い（出力についての主張）'),
        systems.map(function (s) { return h('th', null, s.title, h('div', { class: 'th-note' }, study(s))); }), h('th', { class: 'impl' }, 'いまの実装の結果', h('div', { class: 'th-note' }, '仕様の要求ではない')))));
      var tb = h('tbody');
      e.claims.forEach(function (c) {
        var tr = h('tr', null, h('td', null, c.title)), impl = null;
        systems.forEach(function (s) {
          var j = E.judgements[s.id + '|' + e.id], v = j && j.claims[c.id];
          if (!v) { tr.appendChild(h('td', { class: 'dim' }, '—')); return; }
          if (v.implHas != null) impl = v.implHas;
          var why = [h('div', null, '根拠: ' + ground(v.ground) + (v.theorem ? '（定理 ' + v.theorem + '）' : ''))];
          if (v.verdict === 'optional') why.push(h('div', null, 'そうなる出力の例: ' + (v.with ? bagText(v.with) : '—')), h('div', null, 'そうならない出力の例: ' + (v.without ? bagText(v.without) : '—')));
          if (v.verdict === 'outOfPremises') why.push(h('div', null, '満たさない前提: ' + j.failedPremises.join('、')));
          if (j.permitted) why.push(h('div', null, 'この仕様が許す出力（' + j.permitted.length + ' 通り）: ' + (j.permitted.length ? j.permitted.map(bagText).join(' ｜ ') : '無い')));
          tr.appendChild(h('td', null, exMark(v.verdict), v.implDeviates ? h('span', { class: 'st st-bad' }, h('span', { class: 'st-m' }, '!'), '実装が仕様と食い違う') : null, h('details', { class: 'orig' }, h('summary', null, '根拠と証人'), why)));
        });
        tr.appendChild(h('td', { class: 'impl' }, impl == null ? '—' : impl ? 'そうなる' : 'そうならない'));
        tb.appendChild(tr);
      });
      t.appendChild(tb);
      out.push(h('div', { class: 'scroll-x' }, t));
      var im = e.implementation;
      out.push(h('p', { class: 'dim' }, 'いまの実装（フィクスチャの SQL の形式モデル）がこの入力で計算する出力: ', !im.computed ? '計算していない' : im.outcome === 'success' ? bagText(im.rows) : im.outcome));
      return out;
    }, prov('realExample')));
  });
  return { title: '具体例の判定', crumbs: pipeCrumbs(pid), body: body };
}
function pagePipeCx(pid, i) {
  var p = pipe(pid), r = p.r, cx = r.counterexamples[Number(i)];
  if (!shown()) return { title: '反例', crumbs: pipeCrumbs(pid), body: h('div', null, freshBar(), noReport('反例の内容')) };
  if (!cx) return { title: '反例', crumbs: pipeCrumbs(pid), body: h('div', null, freshBar(), h('p', null, said('この報告には、この番号の反例が無い。'))) };
  var body = h('div', null, freshBar(), variantSwitch('cx', { a: '案 1: テスト失敗の報告型（縦に読む）', b: '案 2: 入力と出力を左右に並べる' }),
    h('div', { class: 'with-prov' }, prov(p.prov), counterexampleView(pid, r, cx)),
    sec('sql', '検証した SQL', 2, function () { return [h('p', { class: 'dim' }, p.sqlNote), h('pre', { class: 'lean', lang: 'en' }, String(p.sql).trim())]; }, prov('reportScene')));
  return { title: (isCurrent() ? '反例: ' : '保存された報告の反例: ') + (cx.violates === 'normalExecution' ? '正常実行の失敗' : '業務要件 ' + cx.requirement + ' の違反'), crumbs: pipeCrumbs(pid), body: body };
}
function pagePipeScope(pid) {
  var p = pipe(pid), r = p.r, id = r.identity, impl = id.implementation || {};
  var body = h('div', null, freshBar(),
    h('p', { class: 'lead' }, '「証明済み」とは: 与えられたコンパイル済み成果物の形式モデルについて、挙げられた前提と外部前提のもとで、Lean の証明によって示された、ということである。実データでは何も確認しておらず、リリースの判断もしていない。'),
    sec('not', '保証の対象外', 1, function () {
      return h('ul', null, h('li', null, '要件が正しい要件であること、Lean の文が意図どおりであること（人が判断する）。'), h('li', null, '検証した成果物が、本番で実行されるものと対応すること。コンパイル条件の網羅。'),
        h('li', null, '開発・本番環境の設定、Dataform / dbt と BigQuery そのものの正しさ。'), h('li', null, '閉包の外の処理による干渉、運用手順と承認。'), h('li', null, '形式命題の無い条件。'),
        h('li', null, '保存された報告（JSON）が本物であること。保存された JSON があることは、証明の正しさも、結果が本物であることも保証しない。'));
    }, prov('uiText')));
  if (!shown()) { body.appendChild(noReport('信頼境界、識別情報、成立の条件ごとの結果')); return { title: '保証の範囲と信頼境界', crumbs: pipeCrumbs(pid), body: body }; }
  body.appendChild(sec('trust', '信頼境界（' + r.trust.length + ' 項目。報告の原文、英語。全文）', 2, function () {
    var ol = h('ol', { class: 'trust', lang: 'en' }); r.trust.forEach(function (t) { ol.appendChild(h('li', { class: 'wrap' }, t)); });
    return [repNote(), h('p', { class: 'dim' }, '報告が挙げる信頼境界の文を、省略せずに出している。原文は英語で、日本語の固定文はまだ無い（製品で用意する。設計文書 §15）。'), ol];
  }, prov(p.prov)));
  body.appendChild(sec('id', '識別情報（保存された報告が、何について検証したと述べているか）', 2, function () {
    return [repNote(), kv([['検証対象', h('code', null, id.target)], ['形式仕様', h('code', null, (id.specification || {}).digest)], ['コンパイル済み成果物', (impl.compiledArtifacts || []).map(function (a) { return h('div', null, h('code', null, 'sha256:' + a.sha256)); })],
      ['外部スキーマ', h('code', null, impl.schemasSha256)], ['意味論のダイジェスト', h('code', null, (id.semanticsDigest || {}).tool)], ['解析器のモジュール', h('code', null, (impl.analyzer || {}).moduleSha256)],
      ['ツール', (id.toolVersions || []).map(function (t) { return t.name + ' ' + t.version; }).join('、')]]),
      h('p', { class: 'note', id: 'report-age' }, prov('uiText'), ' ', REPORT_AGE),
      h('p', { class: 'dim' }, 'この試作は、これらを現在の対象と比べていない。どの識別情報で「現在の対象と一致」を決めるかの案は、', link(route('p', pid, 'saved'), '保存された検証結果'), 'の画面と設計文書 §12 にある。')];
  }, prov(p.prov)));
  body.appendChild(sec('conds', '成立の条件ごとの結果', 3, function () { var ul = h('ul'); r.conditions.forEach(function (c) { ul.appendChild(h('li', null, h('code', null, c.condition), ': ', c.holds === true ? '成り立つ' : c.holds === false ? '成り立たない' : ['不明な値: ', h('code', null, JSON.stringify(c.holds))])); }); return [repNote(), ul]; }, prov(p.prov)));
  return { title: '保証の範囲と信頼境界', crumbs: pipeCrumbs(pid), body: body };
}
function pagePipeSaved(pid) {
  var s = D.overlays.saved;
  function tree(o) { var ul = h('ul', { class: 'defs' }); Object.keys(o).forEach(function (k) { ul.appendChild(h('li', null, h('code', null, k), typeof o[k] === 'object' ? tree(o[k]) : h('span', null, ' ' + String(o[k])))); }); return ul; }
  var body = h('div', null,
    h('p', { class: 'lead' }, '検証結果を、形式仕様・実装・証明と一緒に Git で管理し、レビューできるようにする案。保存するかどうか、どこに保存するかは利用者が決める。'),
    freshBar(),
    mockBlock('mockOverlay',
      h('div', { class: 'cx-two' },
        h('div', null, h('h3', null, 'レビュー用の結果（Git で管理する）'), h('p', { class: 'dim' }, '同じ入力・同じ検証条件・同じ判定なら、同じバイト列になる。対象の同一性と来歴に要る情報は残す。'), tree(s.review)),
        h('div', null, h('h3', null, '実行ごとの情報（別に出す。Git に入れない）'), h('p', { class: 'dim' }, '日時、所要時間、メモリ、ローカルのパス、一時的な名前など。診断や性能の測定に使う。'), tree(s.runInfo)))),
    sec('rules', 'カタログへの取り込みで守ること', 1, function () {
      return h('ul', null, h('li', null, '検証結果が無くても、要件のレビューはできる。'), h('li', null, '保存された結果は、現在の形式仕様・実装・前提・証明と照合する。一致したときだけ「現在の対象と一致」と表示する。'),
        h('li', null, '一致しなければ「再検証が必要」、照合の情報が足りなければ「現在の対象との一致を確認できない」。どちらも、現在の検証成立としては表示しない。'),
        h('li', null, '保存された JSON があることは、証明の正しさも、結果が本物であることも保証しない。識別情報の欄を、現在の対象と一致するように手で書き換えた JSON は、「現在の対象と一致」として表示される。照合は、取り違えと古い結果を見つけるためのもので、改ざんを見つけるものではない。'), h('li', null, '保存された報告を表示していることと、今回あらためて検証したことは別である。保存された結果を、新しい verify の成立の根拠にはしない。'));
    }, prov('uiText')),
    h('p', { class: 'note' }, prov('uiText'), ' ', REPORT_AGE),
    sec('match', '「現在の対象と一致」を決める識別情報（案）', 1, function () {
      var rows = [
        ['形式仕様', '要件体系の識別（specification.digest）と、命題ごとの文のダイジェスト（statementDigest）', 'カタログを作る Lean の環境から計算する値'],
        ['生成された証明目標', '命題ごとの証明目標と、正常実行の証明目標', '現在の仕様と、報告が挙げる実装の識別から決まる。カタログは実装を読まないので、報告の値どうしの整合だけを見る'],
        ['証拠の定理', '証明・充足可能性の証人・反証の定理の名前とダイジェスト', '現在の環境の同じ名前の定理のダイジェスト'],
        ['前提', '共通前提・個別前提のダイジェストと、掛かる命題', '現在の仕様の前提'],
        ['実装', 'コンパイル済み成果物の SHA-256、閉包のノードの定義のダイジェスト', '利用者が docs に成果物を渡したときだけ比べられる。渡されなければ「確認できない」'],
        ['外部スキーマ', '宣言されたスキーマの SHA-256', '現在の宣言'],
        ['意味論', '意味論のダイジェスト（ツールと、プロジェクト）', 'カタログを作るツールの値'],
        ['解析器', 'モジュールとディスクリプタの SHA-256、解析器の識別文', 'カタログを作るツールに固定された値'],
        ['ツール', 'Flowtract のバージョン、Lean のツールチェーン', '来歴として表示する。違いだけでは「再検証が必要」にしない案（意味論のダイジェストが同じなら）']
      ];
      var t = h('table', { class: 'plain' }, h('thead', null, h('tr', null, h('th', null, '種類'), h('th', null, '報告の側の識別情報'), h('th', null, '比べる相手'))));
      var tb = h('tbody'); rows.forEach(function (x) { tb.appendChild(h('tr', null, h('td', null, x[0]), h('td', null, x[1]), h('td', null, x[2]))); }); t.appendChild(tb);
      return [h('div', { class: 'scroll-x' }, t),
        h('ul', null,
          h('li', null, 'すべてが一致したときだけ「現在の対象と一致」。'),
          h('li', null, '比べられたもののうち 1 つでも違えば「再検証が必要」。どれが違ったかを表示する。'),
          h('li', null, '報告に欄が無い、値が空、比べる相手が与えられていない（たとえば成果物を渡していない）ものが 1 つでもあれば、ほかがすべて一致していても「現在の対象との一致を確認できない」。「一致」にはしない。'),
          h('li', null, h('strong', null, 'この試作には、照合の処理が無い。'), '上の状態は、表示の切り替えだけである。'))];
    }, prov('uiText')));
  return { title: '保存された検証結果', crumbs: pipeCrumbs(pid), body: body };
}

/* ------------------------------------------------- readings: strong and weak cases ---- */
var RB_CASES = [
  ['Shop.amountsPositive', '読みやすい例', '固定の言い回しだけで読める。'],
  ['Shop.onlyQualifyingOrders', '読みやすい例', '定義（expectedRows）を名前で呼ぶ。定義の中身は、著者の「意味」の記述か、定義そのものを見る。'],
  ['Flowtract.Assist.formalize_package', '読みやすい例（表形式）', '結論が等式の並びなので、項目と期待値の表になる。別名が 1 つ。'],
  ['Flowtract.Verify.verified_run', '弱い例', '結論が match で、その部分は Lean の表記のまま残る。'],
  ['Flowtract.report_ignores_unformalized', '弱い例', '構造体の更新が展開され、1 行が非常に長い。'],
  ['Shop.Goals.normalExecution', '弱い例', '展開しない形は定義の名前を呼ぶ 1 行で、何も伝えない。すべて展開すると長い。']
];
var RB_CORPUS = M({ flowtract: 'Flowtract 自身の形式仕様（条件に対応する命題）', 'flowtract-supporting': 'Flowtract 自身の形式仕様（補助の定理）', project: 'サンプルのパイプラインのプロジェクト', cases: '調査の試作が、自分の検査のために作った命題（プロジェクトのデータではない）' });
function pageReadings() {
  var C = D.readings.corpus || { classes: Object.create(null), records: 0 }, by = Object.create(null), corp = Object.create(null), body, total = 0, real = 0;
  Object.keys(C.classes).forEach(function (k) {
    var parts = k.split('|'), c = parts[1], n = C.classes[k];
    (corp[parts[0]] = corp[parts[0]] || Object.create(null))[c] = n; total += n;
    if (parts[0] !== 'cases') { by[c] = (by[c] || 0) + n; real += n; }
  });
  function showCase(id) {
    var rec = D.readings.records[id];
    if (!rec) return rbMissing(id);
    return h('div', { class: 'rb-case' }, h('div', null, h('code', null, id)), h('pre', { class: 'lean', lang: 'en' }, rec.lean || ''), rec.reading ? rbPanel(rec, RULES) : rbNoReading(rec));
  }
  body = h('div', null,
    h('p', { class: 'lead' }, '機械的に導出した読み下しが、どの命題で役に立ち、どの命題で役に立たないかを、選ばずに並べる。'),
    h('p', { class: 'note' }, prov('readback'), ' 読み下しは調査用の試作（research/readback）の出力で、製品の機能ではない。この試作ページは、句を与えられた順にそのまま描画するだけで、語を足しも変えもしない。調査の出力は全部で ' + C.records + ' 件あり（うち ' + (total - real) + ' 件は調査の試作が自分の検査のために作った命題）、このページに埋め込んでいるのは画面が表示する ' + Object.keys(D.readings.records).length + ' 件である。' + (D.readings.phraseCount != null ? '言い回しの表は ' + D.readings.phraseCount + ' 項目。' : '')),
    sec('classes', '調査の出力の区分（プロジェクトの命題 ' + real + ' 件）', 1, function () {
      var ul = h('ul');
      ['A', 'B1', 'B2', 'C', 'D'].forEach(function (c) { ul.appendChild(h('li', null, RB_CLASS[c] + ' — ' + (by[c] || 0) + ' 件')); });
      var t = h('table', { class: 'plain' }, h('thead', null, h('tr', null, h('th', null, '集まり'), ['A', 'B1', 'B2', 'C', 'D'].map(function (c) { return h('th', null, c); }), h('th', null, '計')))), tb = h('tbody');
      Object.keys(corp).sort().forEach(function (k) {
        var sum = 0; ['A', 'B1', 'B2', 'C', 'D'].forEach(function (c) { sum += corp[k][c] || 0; });
        tb.appendChild(h('tr', null, h('td', null, has(RB_CORPUS, k) ? RB_CORPUS[k] : '不明な集まり: ' + k), ['A', 'B1', 'B2', 'C', 'D'].map(function (c) { return h('td', null, String(corp[k][c] || 0)); }), h('td', null, String(sum))));
      });
      t.appendChild(tb);
      return [ul, h('div', { class: 'scroll-x' }, t), h('p', { class: 'dim' }, prov('calc'), ' 件数は、調査の出力が持つ「集まり × 区分」ごとの件数（上の表。調査の出力を build.py が数えたもの）を、このページのスクリプトが足したものである。上の一覧は、調査の試作が自分の検査のために作った命題を除いた合計（' + real + ' 件）。すべての合計は ' + total + ' 件で、調査の出力の件数 ' + C.records + ' 件' + (total === C.records ? 'と一致する' : 'と一致しない') + '。読み下しの良し悪しの評価ではない。')];
    }, prov('readback')),
    sec('fixed', '独立レビューが見つけ、修正された誤りの例（対応表の参照）', 1, function () {
      return [h('p', { class: 'note-strong' }, '読み下しの調査の試作に対する独立レビューは、対応表（キーから値を引く表）の参照が、リストの位置の参照として読まれている誤りを見つけた。そのレビュー（1 回目）が引用した、修正前の誤った読み下し: 「nameTable(x) の n 番目の値（先頭を 0 番目と数える…）」。n は位置ではなくキー（文字列）である。下は、修正後の調査の出力である。'),
        h('p', { class: 'dim' }, prov('uiText'), ' 機械的に導出した読み下しにも誤りはありうる。読み戻しの照合は構造を確かめるもので、言い回しの表の文面は照合の対象ではない。この誤りは、照合を通っていた。'),
        showCase('Flowtract.Catalog.nameTable_get'), showCase('Flowtract.Catalog.tableOf_get')];
    }),
    sec('fixed2', '5 回の独立レビューが見つけたこと（違う命題が同じ文になる例、直していない指摘）と、現在の版', 1, function () {
      var a = D.readings.records['Shop.Goals.normalExecution'], b = D.readings.records['Shop.PipelineTest.Goals.normalExecution'];
      function model(rec) { var m = ((rec || {}).names || []).filter(function (n) { return n.short === 'model'; })[0]; return m ? m.full : '（一覧に無い）'; }
      var realN = C.real != null ? C.real : real, zero = C.realSaidZero;
      return [h('p', { class: 'note-strong' }, '読み下しの調査の試作は、これまでに 5 回、独立レビューを受けた。最初の 4 回は、4 回とも、違う命題（真の命題と偽の命題の組を含む）が同じ文に読まれる例を、レビュー担当が組み立てた検査用の命題で見つけた。どの例も、そのとき調査の試作が自分で行っていた検査（読み戻しの照合など）は通っていた。実物のコーパス（プロジェクトの命題 ' + realN + ' 件）で見つかった組は、2 回目のレビューの 1 組（下の「同じ文になっていた 2 つの証明目標」）だけで、名前の一覧の行を入れたことで区別されるようになった。'),
        h('p', null, '3 回目のあと、調査の試作は、何を言わずに済ませるかを見た目で判断する規則をやめ、1 つの規則に置き換えた: 読み下しが言わずにおけるのは、読み下しが言っていることから機械的に復元できるものだけで、復元できないものはすべて言う（docs/readback-study.md 3.6 節）。4 回目のあと、構造の検査を足した: その規則の検査が「言う」と決めた箇所と、それぞれの形の文が実際に印字したものを突き合わせ、合わなければ読み下しを出さない。下の読み下しは、その 5 つ目の版の出力である。'),
        h('p', null, h('strong', null, '5 回目の独立レビュー（ここに出している 5 つ目の版に対するもの）は、真偽の違う命題が同じ文に読まれる組を見つけなかった。'), 'そのうえで、次の指摘をした。どれも直されていない。修正の回をここで終える、という実装者の判断によるもので、指摘は残ったままである（オーナーの判断ではない）。'),
        h('ul', null,
          h('li', null, 'F-1（重さ: 大）: 読み下しが別の名前を付けて出す変数が、束縛変数の型の中と、Lean の表記のまま出した部分の中では、Lean での元の名前で印字される。そのため、印字された 1 つの名前が 2 つの変数を指すことがありうる。レビューは、これによって名前がぶつかる例を見つけていない。レビュー担当が字句の走査で拾った実物の記録は 3 件で、レビュー担当が読んだかぎり、どれも影響を受けていない（3 件という数はレビュー担当の報告によるもので、この試作ページが数えたものではない）。'),
          h('li', null, 'F-2: 表の形は、変数と前提の順序を伝えない。'),
          h('li', null, 'F-3: 「NULL」という語が、', h('code', null, 'Value.null'), ' と ', h('code', null, 'none'), ' の両方に使われる。'),
          h('li', null, 'F-4: 読み下しは、関係の無いモジュール（マクロ、エラボレータ）にまだ依存する。'),
          h('li', null, '構造の検査について: レビューによれば、この検査が読み下しを止めた例は 1 つも無く、実物のデータではほとんど試されていない。', zero != null ? 'プロジェクトの命題 ' + realN + ' 件のうち ' + zero + ' 件は、言い足さなければならない箇所が無い（調査の出力の said が 0。build.py が調査の出力を数えた数）。' : null)),
        h('p', { class: 'dim' }, prov('uiText'), ' 上の指摘は、5 回目のレビューの報告を、この試作のページの文で要約したものである。機械的に生成した読み下しではない。調査の出力には F-1 から F-4 の検査用の命題が無いので、これらの指摘の読み下しの例は下に出していない。'),
        h('p', { class: 'note-strong' }, 'レビューは証明ではない。5 回目のレビューが組を見つけなかったことは、そういう組が無いことを示さない。どのレビューについても、通ったとは言わない。'),
        h('blockquote', { class: 'quote' }, '「したがって、この版の読み下しについて、「違う命題は違う文になる」とは言えない。言えるのは、「4 回のレビューが見つけた例と、実装者が思い付いた例は、読み分ける」と、「実物の 2 つのコーパスでは、同じ文になる別の命題の組が、今は無い」までである。」'),
        h('blockquote', { class: 'quote' }, '「E5-C に入れるかどうか、入れるならどの位置づけで（単独のレビューの根拠か、数式と著者の説明を読むための補助か）、どの検査を条件にするかは、オーナーの判断である（8.3 節の RB-12）。」'),
        h('p', { class: 'dim' }, prov('uiText'), ' 上の 2 つは、調査の報告（docs/readback-study.md 8.1 節「実現可能性の評価と、E5-C についての提案」）からの引用。引用した文は 4 回目のレビューのあとに書かれたもので（「4 回」とあるのはそのため）、同じ節には、5 回目のレビューのあとの「最後の状態」の段落と、5 回目の指摘の記録（10.8 節）が加えられている。このページでの読み方: 読み下しは Lean の文の代わりにはならない。読み下しが同じに見える 2 つの命題が同じ命題であるとは限らず、読み下しの下の名前の一覧と Lean の文で確かめる必要がある。'),
        h('h3', null, '2 回目のレビューの例'),
        h('h3', null, '1. Lean の表記に書かれていない値の引数'),
        h('p', null, 'レビューによれば、', h('code', null, '@g 1 5 = @g 2 5'), ' と ', h('code', null, '@g 1 5 = @g 1 5'), ' の形の 2 つの命題（書かれていない引数だけが違う）が、どちらも「g(5) は g(5) に等しい」と読まれていた。下の 2 つは、調査の試作が検査のために作った命題（プロジェクトのデータではない）の、修正後の読み下しである。Lean が表示する文は 2 つとも同じである。'),
        showCase('ReadbackCases.hiddenOne'), showCase('ReadbackCases.hiddenSame'),
        h('h3', null, '2. 同じ文になっていた 2 つの証明目標'),
        h('p', null, '別々の要件体系の正常実行の証明目標 ', h('code', null, 'Shop.Goals.normalExecution'), ' と ', h('code', null, 'Shop.PipelineTest.Goals.normalExecution'), ' は、短い名前 model が指す定義だけが違い、読み下しの文が同じだった。修正後は、どの形のテキストも最後に名前の一覧の行を持ち、この試作の画面では読み下しの下に「この読み下しに出る名前」として常に開いて出す。'),
        kv([['Shop.Goals.normalExecution の model', h('code', null, model(a))], ['Shop.PipelineTest.Goals.normalExecution の model', h('code', null, model(b))]]),
        h('p', { class: 'dim' }, prov('readback'), ' 上の 2 行は、調査の出力の名前の一覧（names）から、短い名前が model の項目を取り出したものである。'),
        showCase('Shop.Goals.normalExecution'), showCase('Shop.PipelineTest.Goals.normalExecution'),
        h('h3', null, '3 回目のレビューの例（調査の試作が検査のために作った命題。プロジェクトのデータではない）'),
        h('p', null, 'どの組も、Lean の既定の表記（各例の上の枠）は 2 つの命題で同じか、ほぼ同じに見える。3 回目のレビューは、3 つ目の版がこれらの形を同じ文に読むことを示した。下は、5 つ目の版（現在の調査の出力）の読み下しである。'),
        h('h4', null, 'a. 書かれた引数の型に現れるが、それだけでは決まらない引数'),
        showCase('ReadbackCases.Third.carrierOne'), showCase('ReadbackCases.Third.carrierTwo'),
        h('h4', null, 'b. 型を言わない数のリテラル（自然数の 2 と整数の 2）'),
        showCase('ReadbackCases.Third.weighNat'), showCase('ReadbackCases.Third.weighInt'),
        h('h4', null, 'c. 自分の型を見せない引数（空のリストの要素の型）'),
        showCase('ReadbackCases.Third.nilNat'), showCase('ReadbackCases.Third.nilBool'),
        h('h4', null, 'd. Lean の表記のまま出した部分（match）の中の、書かれていない引数'),
        h('p', { class: 'dim' }, prov('uiText'), ' 調査の出力は、この部分を、すべてを明示した Lean の表記で出している。読みやすくはないが、2 つの命題の違いが文に出る。'),
        showCase('ReadbackCases.Third.matchOne'), showCase('ReadbackCases.Third.matchTwo'),
        h('h4', null, 'e. 読み下しを出さない場合（reading が null）'),
        h('p', { class: 'dim' }, prov('uiText'), ' 調査の出力は、この 2 つの命題に読み下しを与えず、理由を付けている。この試作は、空の枠ではなく「読み下し無し」と理由を表示する。'),
        showCase('ReadbackCases.Priv.usesA'), showCase('ReadbackCases.Priv.usesB'),
        h('h3', null, '4 回目のレビューの例（調査の試作が検査のために作った命題。プロジェクトのデータではない）'),
        h('p', null, '4 回目のレビューは、4 つ目の版がこれらの形を同じ文に読むことを示した（docs/readback-study.md 10.6 節）。下は、5 つ目の版（現在の調査の出力）の読み下しである。'),
        h('h4', null, 'a. 「有り」の句が、言うと決めた型引数を落としていた形（10.6 節の C-1）'),
        showCase('ReadbackCases.Fourth.someNat'), showCase('ReadbackCases.Fourth.someBool'),
        h('h4', null, 'b. let の型（10.6 節の C-2。自然数の 2 と整数の 2）'),
        showCase('ReadbackCases.Fourth.letNat'), showCase('ReadbackCases.Fourth.letInt'),
        h('h4', null, 'c. 束縛変数と定数が同じ名前で出ていた形（10.6 節の C-3）'),
        showCase('ReadbackCases.Fourth.exVarLeft'), showCase('ReadbackCases.Fourth.exVarRight'),
        h('h4', null, 'd. 固定の句の語と同じ名前の変数（10.6 節の M-1。「名前#変数」という形で出る）'),
        showCase('ReadbackCases.Fourth.wordTrueVar'), showCase('ReadbackCases.Fourth.wordTrueConst'),
        h('h4', null, 'e. エスケープの記号そのもの（10.6 節の M-2。名前の中の \\ は \\u{5c} と書かれる）'),
        showCase('ReadbackCases.Fourth.fieldSign'), showCase('ReadbackCases.Fourth.fieldEscape')];
    }),
    sec('cases', '調査の試作自身の検査用の命題（違って読めなければならない組）', 2, function () {
      var out = [h('p', { class: 'note-strong' }, 'ここに出すのは、調査の試作が自分の検査のために作った命題（ReadbackCases）で、プロジェクトの要件でも Flowtract の形式仕様でもない。1 か所だけが違う命題の組が、違う読み下しになることを確かめるためのものである。')];
      (D.readings.casePairs || []).forEach(function (pair) {
        out.push(h('h3', null, pair.length > 1 ? '組: ' + pair.join(' と ') : '単独の例: ' + pair[0]));
        pair.forEach(function (id) { out.push(showCase(id)); });
      });
      return out;
    }, prov('readback')));
  RB_CASES.forEach(function (c, i) {
    var rec = D.readings.records[c[0]];
    body.appendChild(sec('case' + i, c[1] + ': ' + c[0], 1, function () {
      if (!rec) return rbMissing(c[0]);
      var au = rec.author || {}, ctx = (rec.context || [])[0] || {};
      return [h('p', null, c[2], rec.measure ? ' 展開しない形で ' + rec.measure.lines + ' 行（最も長い行は ' + rec.measure.longest + ' 文字）、すべて展開すると ' + rec.measure.linesUnfolded + ' 行。' : ''),
        compare([['条件の文', ctx.condition], ['条件の説明', ctx.about], ['意味', au.mean], ['例', au.ex], ['変数', authorVars(au.vars)]], rec, c[0])];
    }));
  });
  return { title: '読み下しの強い例と弱い例', crumbs: crumbs([route(''), '入口']), body: body };
}

/* ------------------------------------------------------------------ difference ---- */
var DKIND = M({ assumptionAdded: '前提の追加', conditionRemoved: '条件の削除', unformalized: '形式化済み → 未形式化', provedToNotProved: '証明済み → 未証明', leftVerification: '検証の対象が変わった', rangeNarrowed: '対応範囲の縮小' });
var DMARK = M({ '+': ['＋', '追加'], '-': ['－', '削除'], '~': ['≠', '変更'], '=': ['＝', '変更なし'] });
var DROW = M({ '+': 'd-add', '-': 'd-del', '~': 'd-chg', '=': 'd-same' });
function pageDiff() {
  var X = D.diff, onlyChanged = state.variant.diff === 'changed';
  var body = h('div', null, h('p', { class: 'lead' }, X.title, '。対象: ', h('code', null, X.target)));
  var att = h('ol', { class: 'att' });
  X.attention.forEach(function (a) {
    att.appendChild(h('li', null, h('div', { class: 'att-h' }, h('span', { class: 'st st-warn' }, h('span', { class: 'st-m' }, '!'), has(DKIND, a.kind) ? DKIND[a.kind] : '不明な種類: ' + String(a.kind)), h('span', { class: 'dim' }, ' ' + a.where + '（' + a.ref + '）')), h('p', null, a.text), h('p', { class: 'att-c' }, a.caution)));
  });
  var sections = h('div', null, h('div', { class: 'variant' }, h('button', { type: 'button', class: 'chip' + (onlyChanged ? ' on' : ''), 'aria-pressed': String(onlyChanged), onclick: function () { state.variant.diff = onlyChanged ? null : 'changed'; render(); } }, '違いのある行だけ表示')));
  X.sections.forEach(function (s, i) {
    var rows = s.rows.filter(function (r) { return !onlyChanged || r.mark !== '='; });
    if (!rows.length) return;
    var t = h('table', { class: 'plain diff' }, h('thead', null, h('tr', null, h('th', null, ''), h('th', null, '項目'), h('th', null, X.before.label), h('th', null, X.after.label))));
    var tb = h('tbody');
    rows.forEach(function (r) {
      var m = has(DMARK, r.mark) ? DMARK[r.mark] : ['?', '不明な印: ' + String(r.mark)];
      tb.appendChild(h('tr', { class: pick(DROW, r.mark, 'd-same') + (r.attention ? ' d-att' : '') },
        h('td', { class: 'd-m' }, h('span', { 'aria-hidden': 'true' }, m[0]), h('span', { class: 'd-w' }, m[1]), r.attention ? h('span', { class: 'd-flag' }, '要確認') : null),
        h('td', null, r.what), h('td', null, r.before), h('td', null, r.after, r.note ? h('div', { class: 'd-note' }, r.note) : null)));
    });
    t.appendChild(tb);
    sections.appendChild(h('h3', { id: 'd' + i }, s.title));
    sections.appendChild(h('div', { class: 'scroll-x' }, t));
  });
  body.appendChild(mockBlock('mockDiff',
    h('h2', { class: 'sec-like', id: 'att' }, '見落としたくない変更（' + X.attention.length + '）'),
    h('p', { class: 'dim' }, 'ここに挙げるのは、変更の種類による機械的な抜き出しである。意味の包含関係（保証が強くなったか弱くなったか）は証明していないので、断定しない。変更前後の実装の等価性も検証しない。'),
    att,
    h('h2', { class: 'sec-like', id: 'all' }, 'すべての違い'), sections));
  return { title: '変更差分のレビュー', crumbs: crumbs([route(''), '入口']), body: body };
}

/* ------------------------------------------------------------------ references ---- */
function pageNotation() {
  var groups = Object.create(null), body = h('div', null, h('p', { class: 'lead' }, '式を読むのに必要な記法の説明。各命題の下には、その式で使われているものだけを出す。'));
  F.symbols.forEach(function (s) { (groups[s.group] = groups[s.group] || []).push(s); });
  Object.keys(groups).forEach(function (g, i) {
    body.appendChild(sec('g' + i, '記号: ' + g, 1, function () {
      var t = h('table', { class: 'plain' }, h('thead', null, h('tr', null, h('th', null, '記号'), h('th', null, '読み方'), h('th', null, '意味'), h('th', null, 'Lean の表記'))));
      var tb = h('tbody'); groups[g].forEach(function (s) { tb.appendChild(h('tr', null, h('td', null, h('span', { class: 'sym' }, s.sym)), h('td', null, s.read), h('td', null, s.mean), h('td', null, s.lean ? h('code', null, s.lean) : ''))); });
      t.appendChild(tb); return h('div', { class: 'scroll-x' }, t);
    }, prov('catalog')));
  });
  body.appendChild(sec('lean', 'Lean 固有の記法・型・値', 1, function () {
    var t = h('table', { class: 'plain' }, h('thead', null, h('tr', null, h('th', null, '形'), h('th', null, '読み方'), h('th', null, '意味'))));
    var tb = h('tbody'); D.leanref.forEach(function (e) { tb.appendChild(h('tr', null, h('td', null, h('span', { class: 'sym' }, e.form)), h('td', null, e.read), h('td', null, inline(h('span'), e.mean)))); });
    t.appendChild(tb); return mockBlock('mockRef', h('div', { class: 'scroll-x' }, t));
  }));
  return { title: '記号と Lean 固有記法', crumbs: crumbs([route(''), '入口']), body: body };
}
function pageStates() {
  var rows = [
    ['証明済み', '形式化済み', '✓ 証明済み', '—', '現在の対象と一致'], ['未証明', '形式化済み', '△ 未証明', '証拠なし、証明が受け付けられない など', '現在の対象と一致'],
    ['反例あり', '形式化済み', '✕ 反例あり', '形式モデル上の反例が確認された', '現在の対象と一致'], ['未形式化', '未形式化', '判定なし', '—（命題が無い）', '—'],
    ['対応範囲外', '形式化済み', '判定なし（検証は行われなかった）', '対応範囲外の SQL・機能（終了コード 4）', '—'], ['処理失敗', '形式化済み', '判定なし（検証は行われなかった）', '処理の失敗・中断・資源の上限（終了コード 5）', '—'],
    ['未検証', '形式化済み', '検証結果未提供', '—', '検証結果未提供'], ['再検証が必要', '形式化済み', '保存時点の判定を、そう断って表示', '—', '再検証が必要 ／ 一致を確認できない']];
  var t = h('table', { class: 'plain' }, h('thead', null, h('tr', null, h('th', null, '一覧での呼び名'), h('th', null, '軸 1: 形式化'), h('th', null, '軸 2: 命題の判定'), h('th', null, '軸 3: 理由'), h('th', null, '軸 4: 保存された結果の状態'))));
  var tb = h('tbody'); rows.forEach(function (r) { tb.appendChild(h('tr', null, r.map(function (c, i) { return h(i ? 'td' : 'th', null, c); }))); });
  t.appendChild(tb);
  var body = h('div', null,
    h('p', { class: 'lead' }, '条件や命題の状態は、1 つの値ではなく、独立した 4 つの軸で示す。「検証の判定」は軸 2 だけである。'),
    sec('axes', '4 つの軸', 1, function () {
      return [h('ul', null,
        h('li', null, h('strong', null, '軸 1 形式化: '), formalMark(true), ' ', formalMark(false), ' — 条件に形式命題が付いているか。'),
        h('li', null, h('strong', null, '軸 2 命題の判定: '), mark('proved'), ' ', mark('notProved'), ' ', mark('counterexample'), ' — 判定があるのは、形式命題についてだけ。それ以外は ', mark('none'), ' ', mark('notProvided'), '。'),
        h('li', null, h('strong', null, '軸 3 理由: '), '未証明の理由、検証が行われなかった理由（対応範囲外、処理失敗、入力の不備）。技術的な失敗は反証ではない。'),
        h('li', null, h('strong', null, '軸 4 保存された結果の状態: '), Object.keys(FRESH).filter(function (k) { return k !== 'unchecked'; }).map(function (k) { return FRESH[k][0]; }).join(' ／ '), ' — 表示している結果が、現在の対象についてのものか。')),
        h('div', { class: 'scroll-x' }, t)];
    }, prov('uiText')),
    sec('never', '混同しないこと', 1, function () {
      return h('ul', null, h('li', null, '「検証成立」は、形式化された命題と正常実行についての結論である。形式命題の無い条件、外部前提、保証の対象外、信頼境界は、結論のすぐ隣に、同じ大きさで示す。'),
        h('li', null, '目的・目標・手段には判定を出さない。配下の条件の数を集計して示すだけである。'), h('li', null, '「未証明」は「反例あり」ではない。「反例を確認できなかった」は「成り立つ」ではない。'),
        h('li', null, '数は達成率でも評価でもない。割合や棒は表示しない。'));
    }, prov('uiText')));
  return { title: '状態の見方', crumbs: crumbs([route(''), '入口']), body: body };
}
function pageHostile() {
  var X = D.hostile, body = h('div', null, h('p', { class: 'lead' }, 'データに敵対的な文字列が入っていても、すべて文字として表示されることを確かめる画面。'));
  body.appendChild(mockBlock('mockHostile', h('h2', { class: 'sec-like' }, X.title),
    X.requirements.map(function (r) {
      return h('div', null, h('h3', null, r.id, ' ', r.title), rich(r.purpose), h('ul', null, r.conditions.map(function (c) { return h('li', null, longText(c.text, 300), c.note ? h('div', { class: 'dim' }, c.note) : null); })));
    }),
    dataTable({ columns: ['id', '<th>', 'href', 'bidi'], rows: X.cells.map(function (row) { return row.map(function (v) { return { t: 'text', v: v }; }); }) }),
    h('p', { id: 'hostile-check' }, 'ページのスクリプトによる確認: ', (function () {
      var ok = typeof window.__pwned === 'undefined';
      return h('strong', null, ok ? 'データ由来のスクリプトは実行されていない（window.__pwned は未定義）' : '失敗: データ由来のスクリプトが実行された');
    })())));
  body.appendChild(sec('inject', 'データの値がクラス名や属性にならないこと（実際の描画の関数による確認）', 1, function () {
    var bad = 'purpose st st-ok mock prov-real', box = h('div', { id: 'inject-box' });
    box.appendChild(goalTree([{ id: 'X', kind: bad, parent: '', title: '種類の欄に、クラス名を並べた値を入れた目的', requirements: [['', 'XR']] }, { id: 'Y', kind: '__proto__', parent: 'X', title: '種類が __proto__', requirements: [['', 'XR']] }],
      [{ id: 'XR', title: '2 つの節に結び付いた要件', conditions: 2, formalized: 1, full: false }], null));
    box.appendChild(h('p', null, '判定の値: ', mark(bad), ' ', mark('constructor'), ' ', mark('__proto__'), ' ', mark('toString'), ' 具体例の判定: ', exMark(bad), ' ', exMark('constructor')));
    box.appendChild(h('ul', { class: 'as-list' }, assumptionItem({ name: '分類と区別の欄が不明な値の前提', class: bad, scope: bad, tables: ['t'], propositions: [] }, null)));
    box.appendChild(dataTable({ columns: ['値'], columnTypes: [bad], rows: [[{ t: bad, v: 'セルの種類が不明な値', ty: bad }], [{ t: 'int', v: '9007199254740993', ty: 'INT64' }]] }, null, null));
    var line = h('p', { class: 'rd' }); rbSegs(line, [{ t: 'sub', cls: bad, path: '', segs: [{ t: 'fixed', s: '読み下しの句の種類が不明な値' }] }], { noPath: true, labels: Object.create(null) }); box.appendChild(line);
    var unk = h('div', { id: 'rb-unknown', class: 'rd' }); add(unk, rbBlock({ kind: 'kind-of-a-later-format', path: '', head: [{ t: 'fixed', s: '描画の規則の無い種類の節と句: ' }, { t: 'seg-of-a-later-format', s: '中身' }], items: [] }, { noPath: true, labels: Object.create(null), phrases: Object.create(null) })); box.appendChild(unk);
    box.appendChild(h('p', { id: 'zw', title: 'title\u200Bの中\u202Eも' }, 'ゼロ幅の文字: 金額は\u200B0\u200Cより\u200D大きい\uFEFF。（U+200B、U+200C、U+200D、U+FEFF が印として見えること）'));
    box.appendChild(kv([['真偽値 false が消えないこと', false], ['真偽値 true', true]]));
    var forbidden = ['purpose', 'gt-purpose', 'st-ok', 'mock', 'prov-real'], leaked = [];
    Array.prototype.forEach.call(box.querySelectorAll('*'), function (e) { forbidden.forEach(function (c) { if (e.classList.contains(c)) leaked.push(c); }); });
    var zw = box.querySelector('#zw'), ztext = zw.textContent, ztitle = zw.getAttribute('title');
    var ok = leaked.length === 0 && !/[\u200B-\u200F\u202A-\u202E\uFEFF]/.test(ztext + ztitle) && ztext.indexOf('U+200B') >= 0 && box.textContent.indexOf('false') >= 0 && (unk.textContent.match(/不明な種類/g) || []).length === 2 && unk.textContent.indexOf('中身') >= 0;
    return [mockBlock('mockHostile', box), h('p', { id: 'inject-check' }, 'ページのスクリプトによる確認: ', h('strong', null, ok ? 'データの値はクラス名になっていない。ゼロ幅の文字は本文と title 属性の両方で印になっている。false は表示されている' : '失敗: ' + leaked.join(' ')))];
  }));
  body.appendChild(sec('int64', 'INT64 の値が変わらずに表示されること（実際の報告による確認）', 1, function () {
    var want = ['9223372036854775807', '-9223372036854775808', '9007199254740993'], box = h('div'), tables = h('div');
    ['scene3-run-time-error', 'scene3-abs', 'scene1-cancelled-order'].forEach(function (k) {
      var q = D.reports[k];
      if (!q) return;
      q.counterexamples.forEach(function (cx) { cx.inputs.forEach(function (t) { tables.appendChild(h('div', { class: 'cx-tname' }, h('code', null, k), ' の反例の入力 ', h('code', null, t.table))); tables.appendChild(dataTable(t, null, null)); }); });
    });
    var shown = Array.prototype.map.call(tables.querySelectorAll('td'), function (td) { return td.textContent; }), ul = h('ul', { id: 'int64-check' });
    want.forEach(function (w) {
      var ok = shown.indexOf(w) >= 0;
      ul.appendChild(h('li', null, h('span', { class: 'st ' + (ok ? 'st-ok' : 'st-bad') }, h('span', { class: 'st-m' }, ok ? '✓' : '✕'), ok ? '表示されている' : '表示されていない'), ' ', h('code', null, w)));
    });
    box.appendChild(h('p', null, '報告は INT64 の値を 10 進の文字列で書く（', h('code', null, '{"type":"INT64","value":"…"}'), '）。この試作は、その文字列を数値に変換せず、そのまま表示する。JavaScript の数値にすると、2', h('sup', null, '53'), ' を超える値は変わってしまう（9007199254740993 は 9007199254740992 になる）。下の表のセルに、次の 3 つの文字列が 1 文字も変わらずに在ることを、ページのスクリプトが確かめる:'));
    box.appendChild(ul); box.appendChild(tables);
    return box;
  }, prov('reportScene')));
  return { title: '安全性の確認', crumbs: crumbs([route(''), '入口']), body: body };
}

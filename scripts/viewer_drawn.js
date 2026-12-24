/* Compares what the catalog page draws with the data it carries (scripts/check_viewer.py puts this script into a copy of
 * the page; it is no part of the product). It reads the embedded parts itself and opens the real pages by their addresses;
 * nothing of the page's own code is used. MODE 'drawn': the texts, marks, states and counts of every page. MODE 'side': the
 * edge of the navigation, operated by events as a reader would, across real visits; what is compared is what is laid out.
 * It compares text, not meaning. */
(function () {
  'use strict';
  function $(s, r) { return (r || document).querySelector(s); }
  function $$(s, r) { return Array.prototype.slice.call((r || document).querySelectorAll(s)); }
  function wait(ms) { return new Promise(function (r) { setTimeout(r, ms); }); }
  function settled() { return $('#main') && $('#main').children.length && !$('#main .wait') && !$$('#main .pt').some(function (e) { return e.textContent === '…'; }); }
  // The first page comes when the module is compiled, on other threads and in real time; the time of a page under test is
  // virtual and does not wait for them. So every step does some work of its own; the error says what the page showed.
  async function firstPage(f) {
    for (var i = 0; i < 1500; i++) { var v = f(); if (v) return v; for (var k = 0, x = i; k < 5e6; k++) x = (x * 31 + k) | 0; window.spent = x; await wait(10); }
    throw new Error('waited in vain for the first page; it shows: ' + (($('#app') || document.body).textContent || '').trim().slice(0, 200));
  }
  async function until(f, what) { for (var i = 0; i < 1200; i++) { var v = f(); if (v) return v; await wait(10); } throw new Error('waited in vain for ' + what); }
  // a browser that is sent to many addresses in a short time takes no more for a while: then it is asked again
  async function go(hash) {
    for (var i = 0; location.hash !== hash; i++) { location.hash = hash; if (location.hash !== hash) { if (i > 60) throw new Error('the browser does not go to ' + hash); await wait(500); } }
    await wait(15); await until(settled, 'the page ' + hash); await wait(25); await until(settled, 'the page ' + hash);
  }
  async function openAll(root) { for (var i = 0; i < 6; i++) { var ds = $$('details', root).filter(function (d) { return !d.open; }); if (!ds.length) return; ds.forEach(function (d) { d.open = true; }); await wait(15); await until(settled, 'the opened blocks'); } }
  window.requestAnimationFrame = function (f) { return setTimeout(f, 16); };
  var out = document.createElement('pre'); out.id = 'selftest'; out.textContent = 'running'; out.style.display = 'none'; document.body.appendChild(out);
  function done(res) { out.textContent = JSON.stringify(res); }

  /* ----- the data, read from the parts of the page ----- */
  var embedded = {}, cache = {};
  $$('script[data-part]').forEach(function (e) { embedded[e.getAttribute('data-part')] = e; });
  async function part(p) {
    if (!embedded[p]) return null; if (cache[p]) return cache[p];
    var s = atob(embedded[p].textContent), b = Uint8Array.from(s, function (c) { return c.charCodeAt(0); });
    return (cache[p] = JSON.parse(await new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream('gzip'))).text()));
  }

  /* ----- readings ----- */
  function expectLine(ln) { return ln[0] + ln.slice(1).map(function (s) { return s[0]; }).join(''); }
  function rendered(e) { return e.innerText.replace(/\n/g, ''); }
  function within(R, k, top) { while (k != null && k >= 0) { if (k === top) return true; k = R.nodes[k][0]; } return false; }
  function sameText(e, want, where, bad) {
    if (!e) { bad.push(where + ': not drawn'); return; }
    if (e.textContent !== want) bad.push(where + ': text'); else if (rendered(e) !== want) bad.push(where + ': rendered text');
  }
  async function checkRows(box, R, where, bad) {
    var tech = box && $('.techb[aria-expanded="false"]', box); if (tech) { tech.click(); await wait(0); }
    var rows = box ? $$('.rl', box) : [];
    if (rows.length !== R.lines.length) bad.push(where + ': ' + rows.length + ' lines drawn, ' + R.lines.length + ' given');
    R.lines.forEach(function (ln, i) { sameText(rows[i], expectLine(ln), where + ': line ' + i, bad); });
  }
  function cellWant(R, c) {
    return c.length === 3 ? R.lines[c[0]].slice(1).filter(function (s) { return within(R, s[1], c[2]); }).map(function (s) { return s[0]; }).join('') : R.lines.slice(c[0], c[1] + 1).map(expectLine).join('');
  }
  /* A reading and what belongs to it, in the element of one proposition or declaration. */
  async function checkReading(box, R, where, bad, res) {
    function own(sel) { return $$(sel, box).filter(function (e) { var p = e.closest('.prop, .pprem'); return p === (box.matches('.prop') ? box : box.closest('.prop')) || !p; }); }
    var rd = own('.rd')[0], n0 = bad.length; await checkRows(rd, R, where, bad); if (!rd || bad.length > n0) return;
    $$('.sg.k-field, .sg.k-const', rd).forEach(function (e) {
      var nd = R.nodes[Number(e.getAttribute('data-n'))], want = nd[1] === 'const' || (R.bare || []).indexOf(nd[3] || '') >= 0;
      if (e.classList.contains('code') !== want) bad.push(where + ': face of node ' + e.getAttribute('data-n'));
    });
    // every part of the same binder carries the same mark, and no part of another binder
    $$('[data-vr]', rd).forEach(function (e) {
      if (String(R.nodes[Number(e.getAttribute('data-n'))][3]) !== e.getAttribute('data-vr')) bad.push(where + ': variable mark of node ' + e.getAttribute('data-n'));
      res.varParts++;
    });
    var tables = own('table[data-disp="table"]'), k = 0;
    if (tables.length) {
      if (R.table) {
        var cells = $$('td', tables[k++]), n = 0; res.tables++;
        R.table.forEach(function (row) { row[1].forEach(function (c) { sameText(cells[n], cellWant(R, c), where + ': table cell ' + n, bad); n++; }); });
      }
      if (R.fields) {
        var ft = tables[k++], fc = ft ? $$('td', ft) : [], at = -1; res.tables++;
        R.fields.rows.forEach(function (r, n) { sameText(fc[n], cellWant(R, [r[2], r[3]]), where + ': fields cell ' + n, bad); });
        R.lines.forEach(function (ln, i) { if (at < 0 && ln.slice(1).some(function (s) { return within(R, s[1], R.fields.subject); })) at = i; });
        if (at >= 0) sameText(ft && $('caption', ft), cellWant(R, [at, at, R.fields.subject]), where + ': fields subject', bad);
      }
    } else if (box.matches('.prop') && (R.table || R.fields)) bad.push(where + ': no structure table');
    (R.unread || []).forEach(function (x, n) { sameText($$('li code', own('.unread')[0] || box)[n], x[1], where + ': unread ' + n, bad); });
    if (R.lean) {
      // a block of preformatted text: its line breaks are characters, compared as they are
      var lv = own('[data-disp="lean"]')[0], lw = R.lean.map(function (s) { return s[0]; }).join('');
      if (!lv || lv.textContent !== lw) bad.push(where + ': lean text'); else if (lv.innerText.replace(/\n$/, '') !== lw.replace(/\n$/, '')) bad.push(where + ': lean rendered text');
    }
  }

  /* ----- states and counts: every drawn state names what it is about (data-of) and its state (data-st) ----- */
  var MARKS = ['proved', 'provedUnderContracts', 'notProved', 'counterexample', 'unformalized', 'formalized'];
  var WORD = { proved: '証明済み', notProved: '未証明', counterexample: '反例あり', unformalized: '未形式化', formalized: '形式化済み', provedWithUnformalized: '証明済み・未形式化あり',
    provedUnderContracts: '証明済み（外部契約が前提）', provedWithUnformalizedUnderContracts: '証明済み（外部契約が前提）・未形式化あり' };
  var ICON = { proved: '✓', notProved: '？', counterexample: '✗', unformalized: '−', formalized: '●', provedWithUnformalized: '✓−', provedUnderContracts: '✓＊', provedWithUnformalizedUnderContracts: '✓＊−' };
  /* What is proved under a contract of external processing is never drawn as proved without one. The contracts are those of the target, not those beside each state. */
  function under(t, st) { return (t.contracts || []).length && /^proved/.test(st) ? st + 'UnderContracts' : st; }
  function split(b, on) { return on ? Object.assign({}, b, { proved: b.proved - on, provedUnderContracts: on }) : b; }
  function present(ts) { return !!ts && ts.correspondence === 'corresponds' && ts.run === 'normal' && !ts.incomplete; }
  function stateTables(P) {
    var now = new Map(), rec = new Map(), cnt = new Map(), targets = (P.status && P.status.targets) || [];
    function counts(b) { return MARKS.filter(function (k) { return b[k]; }).map(function (k) { return ICON[k] + b[k]; }).join(''); }
    P.conditionCounts.goals.forEach(function (x) { cnt.set('g|' + x[0], counts(x[1])); });
    ((P.status && P.status.goals) || []).forEach(function (g) { cnt.set('g|' + g.id, counts(split(g.breakdown, g.breakdown.underContracts))); });
    P.requirements.forEach(function (r, n) {
      var b = P.conditionCounts.requirements[n];
      targets.forEach(function (t) { if (t.correspondence === 'corresponds') (t.requirements || []).forEach(function (s) { if (s.key[0] === r.item.target && s.key[1] === r.item.id) b = split(s.breakdown, (t.contracts || []).length ? s.breakdown.proved : 0); }); });
      cnt.set('q|' + n, counts(b));
    });
    targets.forEach(function (t) {
      var m = t.correspondence === 'corresponds' ? now : rec, reqs = t.correspondence === 'corresponds' ? t.requirements : t.recorded && t.recorded.requirements;
      (reqs || []).forEach(function (r) {
        var tg = r.key[0], id = r.key[1]; m.set(['r', tg, id].join('|'), under(t, r.status));
        (r.conditions || []).forEach(function (c) { m.set(['c', tg, id, c.index].join('|'), under(t, c.status)); (c.propositions || []).forEach(function (q) { m.set(['p', tg, id, c.index, q.position].join('|'), under(t, q.status)); }); });
      });
      now.set('e|' + t.target, t.headline); if (t.breakdown) cnt.set('t|' + t.target, String(t.breakdown.proved));
    });
    return { now: now, rec: rec, counts: cnt };
  }
  function checkStates(P, root, where, bad, res) {
    var T = P.T, seen = new Set();
    $$('[data-of]', root).forEach(function (e) {
      var of = e.getAttribute('data-of'), st = e.getAttribute('data-st'), rec = e.getAttribute('data-rec') === '1', want = (rec ? T.rec : T.now).get(of), text = e.textContent; res.states++;
      if (want === undefined) { bad.push(where + ': a state drawn for ' + of + (rec ? ' (record)' : '') + ' that the data does not give'); return; }
      if (want !== st) bad.push(where + ': ' + of + ' drawn as ' + st + ', the data gives ' + want);
      var word = of.charAt(0) === 'e' ? P.status.targets.filter(function (t) { return t.target === of.slice(2); })[0].headlineJa : e.classList.contains('gl') ? ICON[want] : WORD[want];
      if (text.indexOf(word) < 0) bad.push(where + ': ' + of + ' does not say ' + word);
      if (rec !== (text.indexOf('保存時の記録') >= 0)) bad.push(where + ': ' + of + (rec ? ' a record not marked as one' : ' a present state marked as a record'));
      if (!rec) seen.add(of);
    });
    $$('[data-cnt]', root).forEach(function (e) {
      var of = e.getAttribute('data-cnt'), want = T.counts.get(of); res.counts++;
      if (want !== e.textContent) bad.push(where + ': count ' + of + ' drawn as ' + e.textContent + ', the data gives ' + want); seen.add(of);
    });
    // a mark drawn like a state says what it is about; an untagged one may only be the fact that a condition has a
    // proposition or not (data-fact) or the mark of an old saved result, and neither carries the words of a proof
    $$('.stv, .gl', root).forEach(function (e) {
      if (e.hasAttribute('data-of')) return; res.states++; var text = e.textContent;
      if (!e.hasAttribute('data-fact') && !e.classList.contains('stale')) bad.push(where + ': a state drawn without saying what it is about: ' + text);
      else if (['proved', 'notProved', 'counterexample'].some(function (k) { return text.indexOf(WORD[k]) >= 0 || text.indexOf(ICON[k]) >= 0; })) bad.push(where + ': a fact or a mark drawn with the words of a state of proof: ' + text);
    });
    return seen;
  }

  /* ----- texts that must stand on a page ----- */
  function hasText(e, t) { return !!e && e.textContent.replace(/[\s`]+/g, '').indexOf(String(t).replace(/[\s`]+/g, '')) >= 0; }
  function textOf(x) { return typeof x === 'string' ? x : x && (x.text || x.name || x.id) || JSON.stringify(x); }
  function checkModel(P, ov, where, bad, res) {
    P.results.forEach(function (sr, k) {
      var ts = P.byTarget[sr.target], box = $('#mc' + k, ov), ms = ts.modelConditions;
      if (!present(ts)) { if (box) bad.push(where + ': the environment is asked about for a result that is not present'); return; }
      var all = ((sr.result || {}).outsidePremises || []).filter(function (p) { return p.kind !== 'inputSchema'; }), src = ms.reduce(function (a, m) { return a.concat(m.sources); }, []);
      all.forEach(function (p) { if (src.indexOf(textOf(p)) < 0) bad.push(where + ': an outside premise is in no item: ' + textOf(p).slice(0, 60)); });
      if (!ms.length) return;
      if (!box) { bad.push(where + ': the facts to confirm of the environment are not drawn'); return; }
      ms.forEach(function (m) {
        res.facts++;
        // a contract and a capacity stand in the table of the premises, under this name as their origin (the rows themselves: viewer_facts.py)
        if (m.name === '外部の処理の契約' || m.name === '実行環境の容量') { if (!$$('td:last-child', ov).some(function (d) { return d.textContent.trim() === m.name; })) bad.push(where + ': not among the premises to confirm: ' + m.name); return; }
        if (!hasText(box, m.known ? m.textJa : m.name) || !hasText(box.closest('dl.sum'), m.name)) bad.push(where + ': not told to confirm: ' + m.name);
      });
    });
  }
  function checkItemText(r, pg, where, bad, res) {
    (r.item.description || []).forEach(function (s) {
      var e = $$('.bounds [data-role], .bounds .summary', pg).filter(function (x) { return (x.getAttribute('data-role') || '').split(' ').indexOf(s.role) >= 0; })[0]; res.texts++;
      (s.blocks || []).forEach(function (b) { [].concat(b[1]).forEach(function (t) { if (!hasText(e, t)) bad.push(where + ': not drawn of ' + s.role + ': ' + String(t).slice(0, 60)); }); });
    });
  }
  function checkSql(P, r, pg, where, bad, res) {
    var sr = P.results.filter(function (x) { return r.item.target && x.target === r.item.target; })[0]; if (!sr || !present(P.byTarget[r.item.target])) return;
    var n = (sr.result.counterexamples || []).filter(function (c) { return c.requirement === r.item.id; }).length, bs = $$('.cxb', pg);
    if (bs.length !== n) bad.push(where + ': ' + bs.length + ' counterexamples drawn, the result has ' + n);
    bs.forEach(function (b) {
      (sr.result.implementation.closure || []).forEach(function (c) {
        if (!(c.sql || []).length) return; res.sql++;
        var e = $$('[data-sql]', b).filter(function (x) { return x.getAttribute('data-sql') === c.node; })[0], pre = e && $('pre', e);
        if (!pre || pre.textContent.trim() !== c.sql.join('\n').trim()) bad.push(where + ': the SQL of ' + c.node + ' is not drawn beside the counterexample');
      });
    });
  }
  /* The difference: every requirement the data lists stands there once, in its group, with every kind of change that
   * matters for the guarantee named; what concerns only the text stands only in the fold for it. */
  var GROUPMARK = { guarantee: 'changed', target: 'changed', unconfirmed: 'unconfirmed', affected: 'affected', text: 'text' };
  function keyOf(i) { return [i.group, i.target, i.id].join('\u0000'); }
  function checkDiff(df, e, where, bad, res) {
    var want = new Map(), drawn = new Map(), sub = new Map();
    df.added.forEach(function (x) { want.set(keyOf(x.item), 'added'); }); df.removed.forEach(function (x) { if (!want.has(keyOf(x.item))) want.set(keyOf(x.item), 'removed'); });
    df.review.forEach(function (x) { want.set(x.key.join('\u0000'), GROUPMARK[x.group]); sub.set(x.key.join('\u0000'), x.substance); });
    var tf = $('[data-texts]', e);
    $$('[data-rq]', e).forEach(function (li) {
      var v = li.getAttribute('data-rq'), m = v.slice(0, v.indexOf('|')), k = v.slice(v.indexOf('|') + 1); res.differences++;
      if (drawn.has(k) && !(m === 'removed' || m === 'added')) bad.push(where + ': listed twice: ' + k.replace(/\u0000/g, ' '));
      drawn.set(k, m);
      if ((m === 'text') !== !!(tf && tf.contains(li))) bad.push(where + ': in the wrong part: ' + k.replace(/\u0000/g, ' '));
      if (m === 'changed') (sub.get(k) || []).forEach(function (s) { if (!$('[data-sub="' + s + '"]', li)) bad.push(where + ': not named: ' + s + ' of ' + k.replace(/\u0000/g, ' ')); });
    });
    want.forEach(function (m, k) { if (drawn.get(k) !== m && !(df.removed.length && drawn.has(k) && (m === 'added' || m === 'removed'))) bad.push(where + ': ' + k.replace(/\u0000/g, ' ') + ' is listed as ' + drawn.get(k) + ', the data gives ' + m); });
  }
  /* On a page that begins with the list of conditions, every condition is closed, and its text and what narrows it are
   * outside of what is closed. */
  function checkClosed(r, root, where, bad, res) {
    var many = r.item.parts.length > 3; if ($$('details.cbody', root).length !== (many ? r.item.parts.length : 0)) bad.push(where + ': the conditions are not drawn as a list');
    if (!many) return;
    r.item.parts.forEach(function (c, i) {
      var sec = $('#c' + (i + 1), root), at = where + ' condition ' + (i + 1); res.listedConditions++; if (!sec) { bad.push(at + ': not drawn'); return; }
      var copy = sec.cloneNode(true), b = $('details.cbody', copy); if ($('details.cbody', sec).open) bad.push(at + ': open at first');
      while (b.childNodes.length > 1) b.removeChild(b.lastChild);
      if (!hasText(copy, c.title)) bad.push(at + ': its text is not in the list');
      (c.description || []).forEach(function (s) { if ((s.role === 'outOfScope' || s.role === 'limits') && !$('[data-role="' + s.role + '"]', copy)) bad.push(at + ': ' + s.role + ' is only seen when opened'); });
      (c.propositions || []).forEach(function (q) { if ((q.assumptions || []).length && !$('.narrow.own', copy)) bad.push(at + ': its premises are only seen when opened'); });
    });
  }

  /* Several browsers can share the work: this one opens every SHARE[1]-th page, reading and explanation, beginning with
   * number SHARE[0]; the first one takes what a project has once. `all...` count what the data has, in every share. */
  function mine(i) { return i % SHARE[1] === SHARE[0]; }
  async function project(id, bad, res) {
    var base = 'projects/' + id + '/', at = '#/p/' + id, P = await part(base + 'catalog.json'), diff = await part(base + 'diff.json');
    P.results = P.savedResults ? await part(base + P.savedResults) : []; P.results = P.results.results || P.results;
    P.byTarget = {}; ((P.status && P.status.targets) || []).forEach(function (t) { P.byTarget[t.target] = t; }); P.T = stateTables(P);
    var runs = {}, R = {}, usedBy = {}; (P.runs || []).forEach(function (x) { runs[x[0]] = x[1]; });
    for (var p of Object.keys(embedded).sort()) {
      if (p.indexOf(base + 'reading/') === 0) Object.assign(R, await part(p));
      if (p.indexOf(base + 'decl/') === 0 || p === base + 'external.json') (await part(p)).forEach(function (d) { (d.usedBy || []).forEach(function (n) { if (!(n in usedBy)) usedBy[n] = d.name; }); });
      delete cache[p];
    }
    // every reading, on the page of its declaration
    var all = Object.keys(R).sort(); res.allReadings += all.length; res.allPages += P.requirements.length;
    for (var at0 = 0; at0 < all.length; at0++) {
      if (!mine(at0)) continue;
      var name = all[at0];
      res.readings++; if (R[name].extent === 'none') { res.none++; continue; } if (R[name].extent === 'part') res.part++;
      await go(at + '/d/' + encodeURIComponent(name)); var art = $('#main article.decl');
      $$('details', art).forEach(function (d) { if (/^Lean の標準の表記/.test(d.textContent)) d.open = true; }); await wait(5); await until(settled, 'the page of ' + name);
      // a definition whose reading only repeats its own word (the generator says so) has the word alone
      if (R[name].same && !$('.rd', art)) { var word = R[name].lines[0][1][0]; if (!$$('dd .tmpl', art).some(function (e) { return e.textContent === word; })) bad.push(id + ' ' + name + ': neither the reading nor the word'); res.words++; continue; }
      await checkReading(art, R[name], id + ' ' + name, bad, res); res.lines += R[name].lines.length;
    }
    // the overview with every row of the tree opened, the list, the navigation, the difference, the reference
    if (mine(0)) {
    await go(at); $$('.tbar .pbtn').forEach(function (b, i, all) { if (i === all.length - 2) b.click(); }); await wait(20); await openAll($('#main .otr') || $('#main')); await openAll($('#main')); res.overviews++;
    checkModel(P, $('#main'), id + ' overview', bad, res); var seen = checkStates(P, $('#main'), id + ' overview', bad, res);
    P.T.counts.forEach(function (v, k) { if (k.charAt(0) === 'g' && v !== '' && !seen.has(k)) bad.push(id + ' overview: the count of ' + k + ' is not drawn'); });
    await go(at + '/reqs'); var inList = checkStates(P, $('#main'), id + ' list', bad, res), inSide = checkStates(P, $('#side'), id + ' side', bad, res);
    P.T.now.forEach(function (v, k) { if (k.charAt(0) === 'r' && !inSide.has(k)) bad.push(id + ' side: the state of ' + k + ' is not drawn'); });
    P.T.counts.forEach(function (v, k) { if (k.charAt(0) === 'q' && v !== '' && !inList.has(k)) bad.push(id + ' list: the count of ' + k + ' is not drawn'); });
    if (diff) { await go(at + '/diff'); await openAll($('#main')); checkDiff(diff.diff, $('#main'), id + ' difference', bad, res); }
    await go(at + '/ref'); await go(at + '/ref/sym');
    }
    // every requirement page, closed and with every block opened
    for (var n = 0; n < P.requirements.length; n++) {
      if (!mine(n)) continue;
      var r = P.requirements[n], where = id + ' page ' + n, want = 0, avail = {}, direct = {}; await go(at + '/r/' + n); var root = $('#main'); res.pages++;
      checkClosed(r, root, where, bad, res); await openAll(root);
      r.statements.forEach(function (x) { avail[x.digest] = x.available && x.name; });
      r.item.parts.forEach(function (c) { c.statements.forEach(function (dg) { direct[dg] = 1; if (avail[dg]) want++; }); });
      r.statements.forEach(function (x) { if (!direct[x.digest] && avail[x.digest]) want++; });
      checkStates(P, root, where, bad, res); checkItemText(r, root, where, bad, res); checkSql(P, r, root, where, bad, res);
      var props = $$('.prop:not(.dprop)', root); if (props.length !== want) bad.push(where + ': ' + props.length + ' propositions drawn, ' + want + ' listed'); res.listed += want;
      for (var pr of props) {
        var nm = pr.getAttribute('data-prop'), Q = pr.hasAttribute('data-run') ? runs[pr.getAttribute('data-run')] : R[nm];
        if (!Q || !Q.lines) { if ($$('.rd', pr).some(function (e) { return e.closest('.prop') === pr && !e.closest('.pprem') && !e.closest('details'); })) bad.push(where + ' ' + nm + ': a reading drawn without data'); continue; }
        res.pageReadings++; await checkReading(pr, Q, where + ' ' + nm, bad, res);
      }
      if (diff && diff.diff.review.some(function (x) { return x.key.join('\u0000') === keyOf(r.item); })) { await go(at + '/r/' + n + '/diff'); await openAll($('#main')); }
    }
    // the explanation of every listed proposition, opened from the page of a declaration it refers to
    var names = []; P.requirements.forEach(function (r) { r.statements.forEach(function (x) { if (x.available && x.name && names.indexOf(x.name) < 0) names.push(x.name); }); });
    res.allPanels += names.length;
    for (var t of names) {
      if (!mine(names.indexOf(t))) continue;
      if (!usedBy[t]) { res.noWay++; continue; }
      await go(at + '/d/' + encodeURIComponent(usedBy[t])); $$('#main details').forEach(function (d) { if (/^技術的な詳細/.test(d.textContent)) d.open = true; }); await wait(5);
      var b = $$('#main .refs button').filter(function (x) { return x.textContent === t; })[0]; if (!b) { bad.push(id + ': no way from ' + usedBy[t] + ' to ' + t); continue; }
      b.click(); await wait(5); await until(function () { return $('#panel .pbody').children.length && $('#panel h2').textContent !== '…' && !$('#panel .wait'); }, 'the explanation of ' + t); res.panels++;
      if (R[t] && R[t].lines) await checkRows($('#panel .rd'), R[t], id + ' panel ' + t, bad);
      document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Escape', bubbles: true }));
    }
  }
  async function drawn() {
    var res = { readings: 0, words: 0, lines: 0, none: 0, part: 0, pages: 0, pageReadings: 0, listed: 0, panels: 0, noWay: 0, tables: 0, varParts: 0, overviews: 0, states: 0, counts: 0, facts: 0, texts: 0, sql: 0, listedConditions: 0, differences: 0, allReadings: 0, allPages: 0, allPanels: 0, mismatches: [] };
    try { await firstPage(settled); for (var p of (await part('projects.json')).projects) if (ONLY === null || ONLY.indexOf(p.id) >= 0) await project(p.id, res.mismatches, res); } catch (e) { res.error = String(e && e.stack || e); }
    done(res);
  }

  /* ----- the edge of the navigation: three visits of the same page, the record between them in the session ----- */
  var LEAST = 200, MOST = 640, USUAL = 280, STEP = 16, KEY = 'flowtract.side.width', NOTE = 'check.side';
  async function side() {
    var note = JSON.parse(sessionStorage.getItem(NOTE) || 'null') || { visit: 0, res: { width: window.innerWidth, narrow: window.innerWidth <= 860, checks: 0, mismatches: [] } }, res = note.res;
    await firstPage(settled); var grip = $('#grip'), side = $('#side'), first = '#/p/' + (await part('projects.json')).projects[0].id;
    function ok(c, what) { res.checks++; if (!c) res.mismatches.push(what + ' (navigation ' + wide() + ' px of ' + window.innerWidth + ')'); }
    function wide() { return Math.round(side.getBoundingClientRect().width); }
    function near(a, b) { return Math.abs(a - b) <= 1; }
    function stored() { return localStorage.getItem(KEY); }
    function ev(t, x) { var b = grip.getBoundingClientRect(); grip.dispatchEvent(new PointerEvent(t, { bubbles: true, cancelable: true, pointerId: 1, button: 0, buttons: t === 'pointerup' ? 0 : 1, clientX: x, clientY: b.top + 100 })); }
    function pull(to) { var b = grip.getBoundingClientRect(), x = b.left + b.width / 2; ev('pointerdown', x); ev('pointermove', (x + to) / 2); ev('pointermove', to); ev('pointerup', to); }
    function key(k) { grip.dispatchEvent(new KeyboardEvent('keydown', { key: k, bubbles: true, cancelable: true })); }
    function fits(what) {
      ok(document.documentElement.scrollWidth <= window.innerWidth, what + ': the page is wider than the window');
      if (!res.narrow) {
        var g = grip.getBoundingClientRect(), s = side.getBoundingClientRect();
        ok(near(g.left + g.width / 2, s.right), what + ': the edge to pull is not at the side of the navigation');
        ok(near($('#main').getBoundingClientRect().left, s.right), what + ': the document does not begin beside the navigation');
        ok(document.elementFromPoint(g.left + g.width / 2, g.top + 100) === grip, what + ': the edge to pull is covered');
      }
    }
    function again(kept) { if (kept !== undefined) localStorage.setItem(KEY, kept); note.visit++; sessionStorage.setItem(NOTE, JSON.stringify(note)); location.reload(); }
    if (res.narrow) {
      if (note.visit === 0) { location.hash = first; await wait(50); return again('600'); }
      await go(first); var btn = $('button.menu');
      ok(getComputedStyle(grip).display === 'none' && getComputedStyle(side).display === 'none', 'a narrow window shows neither the navigation nor its edge');
      ok(near($('#main').getBoundingClientRect().width, document.documentElement.clientWidth), 'the document has the whole width'); fits('narrow');
      btn.click(); ok(wide() > 0 && wide() <= window.innerWidth * 0.88 + 1 && btn.getAttribute('aria-expanded') === 'true', 'the drawer opens inside the window'); fits('drawer');
      var a = $('ul.rq a', side); ok(!!a, 'the drawer lists the requirements'); if (a) a.click();
      ok(getComputedStyle(side).display === 'none', 'choosing a requirement closes the drawer');
    } else if (note.visit === 0) {
      await go(first);
      ok(getComputedStyle(grip).display !== 'none' && grip.tabIndex === 0 && grip.getAttribute('role') === 'separator', 'the edge to pull is shown and can be reached with the keyboard');
      ok(wide() === USUAL, 'the usual width at the first visit'); fits('first');
      pull(USUAL + 60); ok(near(wide(), USUAL + 60), 'pulled to the right by 60'); fits('pulled'); ok(stored() === String(wide()), 'the width is kept');
      var w = wide(); key('ArrowLeft'); ok(near(wide(), w - STEP), 'one key press to the left'); key('ArrowRight'); ok(near(wide(), w), 'one key press back');
      ok(Number(grip.getAttribute('aria-valuenow')) === wide(), 'the width said to assistive technology');
      pull(window.innerWidth - 5); ok(wide() <= MOST && wide() <= window.innerWidth * 0.4 + 1 && wide() > w, 'pulled as far as it goes'); fits('widest');
      pull(2); ok(wide() === LEAST, 'pushed together as far as it goes'); fits('least'); pull(320); ok(near(wide(), 320), 'pulled to 320'); var kept = stored();
      await go(first + '/reqs'); ok(near(wide(), 320), 'another screen: the width stays'); fits('list'); await go(first + '/r/0'); var c = $('a.cur', side);
      ok(near(wide(), 320) && c && c.getAttribute('href') === first + '/r/0', 'a requirement: the width and the selected requirement');
      pull(340); ok(near(wide(), 340) && location.hash === first + '/r/0' && $('a.cur', side) === c && c.isConnected, 'a change of the width leaves the screen and the selection');
      ok(stored() !== kept, 'the new width is kept'); return again();
    } else if (note.visit === 1) { ok(near(wide(), 340), 'the kept width at the next visit'); return again('640'); }
    else if (note.visit === 2) {
      var b = grip.getBoundingClientRect(); ok(wide() > 340, 'a wide kept width is taken up as far as the window leaves room'); ev('pointerdown', b.left + 4); ev('pointerup', b.left + 4);
      ok(stored() === '640', 'pressing the edge without moving it leaves the kept width'); return again('9x');
    } else ok(wide() === USUAL, 'a kept value that is no width is not used');
    localStorage.removeItem(KEY); sessionStorage.removeItem(NOTE); done(res);
  }
  if (MODE === 'side') side().catch(function (e) { done({ error: String(e && e.stack || e) }); }); else drawn();
})();

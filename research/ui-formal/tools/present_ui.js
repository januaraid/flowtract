// Approach D as a trial: requirements of the present viewer written as checks that drive its page with real input. Each
// says an operation is there for the user, not what a function does.
// node present_ui.js <page.html>
const path = require('path'), url = require('url');
const { chromium } = require(process.env.PLAYWRIGHT || 'playwright-core');
(async () => {
  const browser = await chromium.launch({ channel: process.env.CHANNEL || undefined });
  const p = await (await browser.newContext({ viewport: { width: 1200, height: 800 }, offline: true })).newPage();
  const bad = [];
  p.on('pageerror', e => bad.push('page error ' + e.message));
  await p.goto(url.pathToFileURL(path.resolve(process.argv[2])).href + '#/p/shop-tree');
  await p.waitForSelector('.gt summary');
  const width = () => p.evaluate(() => Math.round(document.getElementById('side').getBoundingClientRect().width));
  // the width of the list
  const g = await p.$('[role=separator]'), b = g && await g.boundingBox();
  if (!b) bad.push('width: no separator the user can see');
  else {
    const top = await p.evaluate(([x, y]) => (document.elementFromPoint(x, y) || {}).className, [b.x + b.width / 2, 400]);
    if (top !== 'grip') bad.push('width: the separator is covered by ' + top);
    await p.mouse.move(b.x + b.width / 2, 400); await p.mouse.down(); await p.mouse.move(420, 400, { steps: 4 }); await p.mouse.up();
    if (await width() !== 420) bad.push('width: dragged to 420, it is ' + await width());
    await p.reload(); await p.waitForSelector('.gt summary');
    if (await width() !== 420) bad.push('width: after a reload it is ' + await width());
  }
  // the levels of the tree
  for (const [label, cls] of [['目標まで', 'lv-goal'], ['手段まで', 'lv-means'], ['要件まで', 'lv-req'], ['条件まで', 'lv-cond']]) {
    const e = await p.$(`.tbar button:text-is("${label}")`);
    if (!e) { bad.push('tree: there is no ' + label); continue; }
    await e.click();
    if (!await p.$(`.gt .${cls} >> visible=true`)) bad.push('tree: ' + label + ' shows no such row');
  }
  // every condition of the data stands in the tree and on the page of its requirement
  const want = await p.evaluate(async () => {
    const e = document.querySelector('script[data-part="projects/shop-tree/catalog.json"]');
    const s = await new Response(new Blob([Uint8Array.from(atob(e.textContent), c => c.charCodeAt(0))]).stream().pipeThrough(new DecompressionStream('gzip'))).text();
    return JSON.parse(s).requirements.map(r => ({ id: r.item.id, target: r.item.target, conds: r.item.parts.map(c => c.title) }));
  });
  const tree = await p.innerText('.gt');
  for (const r of want) if (r.id.indexOf(':') < 0) for (const c of r.conds) if (!tree.includes(c)) bad.push('tree: condition missing: ' + r.id + ' ' + c);
  const links = await p.$$eval('#side .rq a', as => as.map(a => a.getAttribute('href')));
  for (let i = 0; i < links.length; i++) {
    await p.evaluate(h => { location.hash = h; }, links[i]);
    await p.waitForFunction(n => document.querySelector('.req h1') && document.querySelector('.req h1').textContent.includes(n), want[i].id.includes(':') ? '' : want[i].id);
    const heads = await p.$$eval('.req section.cond', xs => xs.map(x => x.textContent));
    for (const c of want[i].conds) if (!heads.some(x => x.includes(c))) bad.push('page: condition missing: ' + want[i].id + ' ' + c);
  }
  await browser.close();
  for (const x of bad) console.log('PROBLEM ' + x);
  console.log(bad.length ? bad.length + ' problems' : 'no problem');
  process.exit(bad.length ? 1 : 0);
})().catch(e => { console.log('PROBLEM ' + e.message.split('\n')[0]); process.exit(1); });

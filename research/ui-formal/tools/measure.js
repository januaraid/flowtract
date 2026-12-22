// Measures pages in a real browser, each run in a fresh browser: time to the first view, response of the same operations,
// memory. The present viewer and the study's pages get the same window, the same machine and the same number of runs.
// node measure.js <runs> <kind>=<page.html> ...     kind: study | present; the present page is opened at the project given after '#',
// the requirement that is opened after a second '#'
const path = require('path'), url = require('url');
const { chromium } = require(process.env.PLAYWRIGHT || 'playwright-core');
const med = a => { const b = a.slice().sort((x, y) => x - y); return b[Math.floor(b.length / 2)]; };
const show = a => `${med(a).toFixed(1)} (${Math.min(...a).toFixed(1)}–${Math.max(...a).toFixed(1)})`;
(async () => {
  const runs = +process.argv[2];
  for (const spec of process.argv.slice(3)) {
    const [kind, rest] = [spec.slice(0, spec.indexOf('=')), spec.slice(spec.indexOf('=') + 1)];
    const [file, id, req] = rest.split('#');
    const t = { first: [], open: [], page: [], drag: [], heap: [] };
    for (let r = 0; r < runs; r++) {
      const browser = await chromium.launch({ channel: process.env.CHANNEL || undefined, args: ['--js-flags=--expose-gc', '--enable-precise-memory-info'] });
      const p = await (await browser.newContext({ viewport: { width: 1200, height: 800 }, offline: true })).newPage();
      const cdp = await p.context().newCDPSession(p);
      const row = kind === 'study' ? '.b-main .b-node' : '.gt details';
      // the time at which the tree stands on the page and the frame after it has been drawn, since the start of the load
      await p.addInitScript(sel => {
        const look = () => { if (document.querySelector(sel)) requestAnimationFrame(() => setTimeout(() => { window.firstView = performance.now(); }, 0)); else requestAnimationFrame(look); };
        requestAnimationFrame(look);
      }, row);
      await p.goto(url.pathToFileURL(path.resolve(file)).href + (kind === 'present' ? '#/p/' + id : ''));
      await p.waitForFunction(() => window.firstView, null, { timeout: 120000 });
      t.first.push(await p.evaluate(() => window.firstView));
      // from the click to the end of the drawing of the next frame
      const clickText = label => p.evaluate(l => new Promise(done => {
        const e = Array.from(document.querySelectorAll('button')).find(b => b.textContent === l);
        const s = performance.now(); e.click(); requestAnimationFrame(() => setTimeout(() => done(performance.now() - s), 0));
      }), label);
      t.open.push(await clickText('条件まで'));
      await clickText('目標まで');
      if (kind === 'study') t.drag.push(await p.evaluate(() => {
        const g = document.querySelector('[role=separator]'), n = 60, s = performance.now();
        g.setPointerCapture = () => {};
        g.dispatchEvent(new PointerEvent('pointerdown', { bubbles: true, clientX: 300, pointerId: 1 }));
        for (let i = 0; i < n; i++) { g.dispatchEvent(new PointerEvent('pointermove', { bubbles: true, clientX: 250 + 3 * i })); document.body.offsetWidth; }
        g.dispatchEvent(new PointerEvent('pointerup', { bubbles: true }));
        return (performance.now() - s) / n;
      }));
      // the page of one requirement, the same one in both
      t.page.push(await p.evaluate(([kind, req]) => new Promise(done => {
        const e = Array.from(document.querySelectorAll(kind === 'study' ? '.b-side .c-link' : '#side .rq a')).find(x => x.textContent.includes(req));
        const s = performance.now();
        e.click();
        const sel = kind === 'study' ? '.b-main .b-cond' : '.req section.cond';
        const look = () => { if (document.querySelector(sel)) setTimeout(() => done(performance.now() - s), 0); else requestAnimationFrame(look); };
        requestAnimationFrame(look);
      }), [kind, req]));
      await cdp.send('HeapProfiler.collectGarbage');
      const m = await cdp.send('Runtime.getHeapUsage');
      const w = await p.evaluate(() => window.uiMemory ? window.uiMemory() : 0);
      t.heap.push((m.usedSize + w) / 1048576);
      await browser.close();
    }
    console.log(`${path.basename(file)}#${id}: ${runs} runs, median (min–max)`);
    console.log(`  first view ${show(t.first)} ms; tree to conditions ${show(t.open)} ms; requirement page ${show(t.page)} ms` +
      (t.drag.length ? `; one drag step ${show(t.drag)} ms` : '') + `; JS heap + wasm memory ${show(t.heap)} MiB`);
  }
})().catch(e => { console.error(e); process.exit(1); });

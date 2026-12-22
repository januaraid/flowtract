// the present page: first display of the overview, a requirement page, back; five runs each, medians
const { open, until } = require('./cdp.js');
const med = a => a.slice().sort((x, y) => x - y)[a.length >> 1];
(async () => {
  const [file, runs, w, h, mobile, cpu] = [process.argv[2], +process.argv[3], +process.argv[4], +process.argv[5], process.argv[6] === '1', +process.argv[7] || 1];
  const R = { first: [], req: [], back: [], heap: [] };
  for (let i = 0; i < runs; i++) {
    require('./cdp.js').hash = '#/p/flowtract';
    const p = await open(file, { width: w, height: h, mobile, cpu, before: `(()=>{const k=()=>{const m=document.querySelector('#main');if(m&&m.querySelector('details')&&!m.querySelector('.wait')){requestAnimationFrame(()=>setTimeout(()=>{window.first=performance.now()},0))}else requestAnimationFrame(k)};requestAnimationFrame(k)})()` });
    await until(p, 'window.first'); R.first.push(await p.ev('first'));
    const go = (hash, sel) => p.ev(`new Promise(d=>{const s=performance.now(),old=document.querySelector('#main').firstElementChild;location.hash=${JSON.stringify(hash)};const k=()=>{const e=document.querySelector(${JSON.stringify(sel)});if(e&&!old.isConnected&&!document.querySelector('#main .wait'))setTimeout(()=>d(performance.now()-s),0);else requestAnimationFrame(k)};requestAnimationFrame(k)})`);
    R.req.push(await go('#/p/flowtract/r/7', '.req section.cond')); R.back.push(await go('#/p/flowtract', '#main details'));
    await p.send('HeapProfiler.collectGarbage'); R.heap.push(await p.ev('performance.memory.usedJSHeapSize/1048576 + (window.uiMemory ? uiMemory()/1048576 : 0)'));
    await p.close();
  }
  for (const k in R) console.log(k, med(R[k]).toFixed(1), '(' + Math.min(...R[k]).toFixed(1) + '–' + Math.max(...R[k]).toFixed(1) + ')');
})().catch(e => { console.error(e); process.exit(1); });

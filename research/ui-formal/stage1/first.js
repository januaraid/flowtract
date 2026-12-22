// first display of the bench page, n runs: median (min-max)
const { open, until } = require('./cdp.js');
const [f, n, w, h, mob, cpu] = [process.argv[2], +process.argv[3], +process.argv[4], +process.argv[5], process.argv[6] === '1', +process.argv[7] || 1];
const med = a => a.slice().sort((x, y) => x - y)[a.length >> 1];
(async () => { const R = {};
  for (let i = 0; i < n; i++) { const p = await open(f, { width: w, height: h, mobile: mob, cpu }); await until(p, 'window.ready||window.failed');
    const t = await p.ev('({script:T.script,compiled:T.compiled,started:T.started,catalogLean:T.cat.lean,viewTotal:T.view.total,ready:T.ready,mem0MiB:T.mem0/1048576,memMiB:T.view.mem})');
    for (const k in t) (R[k] ||= []).push(t[k]); await p.close(); }
  for (const k in R) console.log(k, med(R[k]).toFixed(1), '(' + Math.min(...R[k]).toFixed(1) + '-' + Math.max(...R[k]).toFixed(1) + ')');
})().catch(e => { console.error(e); process.exit(1); });

const { open, until } = require('./cdp.js');
(async () => {
  const [w, h, mobile, cpu] = [+process.argv[3] || 1200, +process.argv[4] || 800, process.argv[5] === '1', +process.argv[6] || 1];
  const p = await open(process.argv[2], { width: w, height: h, mobile, cpu });
  await until(p, 'window.ready || window.failed'); if (await p.ev('window.failed')) { console.log(await p.ev('window.failed')); return p.close(); }
  console.log(JSON.stringify(await p.ev('T'), null, 1));
  const show = r => console.log(r.op.padEnd(8), 'lean', r.lean.toFixed(1), 'answer', r.answer, 'read', r.parse.toFixed(1), 'dom', r.dom.toFixed(1), 'layout', r.layout.toFixed(1), 'total', r.total.toFixed(1), 'mem MiB', r.mem.toFixed(1), r.r || '');
  const part = async (n, op, arg) => { const t = await p.ev(`(async()=>{const t=now(); window.B=await part(${JSON.stringify(n)}); return [now()-t, B.length]})()`); console.log('unpack', n, t); show(await p.ev(`run(${JSON.stringify(op)},${JSON.stringify(arg)},B)`)); };
  const F = 'projects/flowtract/';
  await part(F + 'reading/65.json', 'member', 'Flowtract.Proto.Examples.t3Set'); for (const o of [['vread', ''], ['hot', '0'], ['hot', '1'], ['same', '']]) show(await p.ev(`run(${JSON.stringify(o[0])},${JSON.stringify(o[1])})`));
  await part(F + 'reading/119.json', 'member', 'Flowtract.Verify.GoalTerm.lean'); show(await p.ev(`run('vread','')`));
  await part(F + 'full/49.json', 'decl', 'nowhere'); await part(F + 'decl/85.json', 'decl', 'nowhere'); await part(F + 'external.json', 'decl', 'nowhere');
  await part('olddiff', 'parse', ''); show(await p.ev(`run('vdiff','')`)); show(await p.ev(`run('same','')`)); show(await p.ev(`run('vcat','')`)); show(await p.ev(`run('same','')`));
  console.log('heap MiB', await p.ev('performance.memory.usedJSHeapSize/1048576'), 'wasm', await p.ev('mem()/1048576'));
  await p.close();
})().catch(e => { console.error(e); process.exit(1); });

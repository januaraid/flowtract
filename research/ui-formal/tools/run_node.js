// Runs the compiled module on a trace in Node and prints the views, as `ui-native run` does.
// node run_node.js <ui.js> <data> <trace> <width>
const fs = require('fs'), path = require('path');
const [, , mod, data, trace, width] = process.argv;
(async () => {
  const t0 = performance.now();
  const M = await require(path.resolve(mod))({});
  const t1 = performance.now();
  const str = s => M.stringToNewUTF8(s);
  const rc = M._boot(str(fs.readFileSync(data, 'utf8')), +width, 1);
  const t2 = performance.now();
  if (rc) throw new Error('boot ended with ' + rc);
  const out = [M.UTF8ToString(M._view())];
  const t3 = performance.now();
  for (const line of fs.readFileSync(trace, 'utf8').split('\n')) {
    if (!line) continue;
    const w = line.split(' ');
    if (w[0] === 'e') { const p = str(w[1]); M._event(p, +w[2], +w[3]); M._free(p); } else M._env(+w[1]);
    out.push(M.UTF8ToString(M._view()));
  }
  fs.writeSync(1, out.join('\n') + '\n');
  console.error(`load ${(t1 - t0).toFixed(1)} ms, boot ${(t2 - t1).toFixed(1)} ms, first view ${(t3 - t2).toFixed(1)} ms, ${out.length - 1} events ${(performance.now() - t3).toFixed(1)} ms, memory ${M.wasmMemory.buffer.byteLength}`);
})().catch(e => { console.error(e); process.exit(1); });

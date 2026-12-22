// Runs the generated JavaScript on a trace in Node and prints the views, as `ui-native run` does.
// node run_core.js <generated.js> <data> <trace> <width>
const fs = require('fs'), path = require('path');
const [, , gen, data, trace, width] = process.argv;
const t0 = performance.now();
const core = new Function(fs.readFileSync(gen, 'utf8') + fs.readFileSync(path.join(__dirname, '../shell/core_js.js'), 'utf8') + 'return leanCore;')();
const t1 = performance.now();
core.start(fs.readFileSync(data, 'utf8'), +width, 1);
const t2 = performance.now();
const out = [core.view()];
const t3 = performance.now();
for (const line of fs.readFileSync(trace, 'utf8').split('\n')) {
  if (!line) continue;
  const w = line.split(' ');
  if (w[0] === 'e') core.event(w[1], +w[2], +w[3]); else core.env(+w[1]);
  out.push(core.view());
}
fs.writeSync(1, out.join('\n') + '\n');
console.error(`load ${(t1 - t0).toFixed(1)} ms, start ${(t2 - t1).toFixed(1)} ms, first view ${(t3 - t2).toFixed(1)} ms, ${out.length - 1} events ${(performance.now() - t3).toFixed(1)} ms`);

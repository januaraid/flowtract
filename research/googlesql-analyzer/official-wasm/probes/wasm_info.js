// usage: node wasm_info.js <module.wasm>  -- lists imports/exports only, runs nothing of the module
const fs = require('fs');
const t0 = Date.now();
const m = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
const imp = WebAssembly.Module.imports(m), exp = WebAssembly.Module.exports(m);
const by = {};
for (const i of imp) (by[i.module] ||= []).push(i.name);
console.log('compile_ms', Date.now() - t0);
for (const k in by) console.log('import module', k, by[k].length, by[k].join(' '));
console.log('exports', exp.length, exp.filter(e => !/^w_\d+_\d+$/.test(e.name)).slice(0, 60).map(e => e.kind + ':' + e.name).join(' '));
console.log('sample', exp.slice(0, 12).map(e => e.name).join(' '));

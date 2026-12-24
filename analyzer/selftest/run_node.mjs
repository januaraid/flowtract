// Runs saved AnalyzeRequest bytes through the analyzer module under Node (V8) and writes the answers in the layout
// compare/compare_answers.py reads. Development and comparison aid: the product embeds wasmtime, not Node.
// The module imports nothing, so it is instantiated with an empty import object.
// usage: node run_node.mjs <flowtract_analyzer.wasm> <dir with *.request.pb> <out dir> [ft_extract_table_names | ft_parse_script]
//        node run_node.mjs <flowtract_analyzer.wasm> --identity
import fs from 'node:fs';
import path from 'node:path';

const [wasmPath, reqDir, outDir, entry = 'ft_analyze'] = process.argv.slice(2);
const module = new WebAssembly.Module(fs.readFileSync(wasmPath));
const imports = WebAssembly.Module.imports(module);
if (imports.length !== 0) {
	console.error('the module has imports:', JSON.stringify(imports));
	process.exit(1);
}
const ex = new WebAssembly.Instance(module, {}).exports;
const take = (ptr) => {
	const view = new DataView(ex.memory.buffer);
	const size = view.getUint32(ptr, true), status = view.getUint8(ptr + 4);
	const payload = new Uint8Array(ex.memory.buffer).slice(ptr + 5, ptr + 4 + size);
	ex.free(ptr);
	return { status, payload };
};
if (reqDir === '--identity') {
	process.stdout.write(Buffer.from(take(ex.ft_identity()).payload));
	process.exit(0);
}
fs.mkdirSync(outDir, { recursive: true });
const ext = ['.response.pb', '.rejected.txt', '.invalid.txt', '.failure.txt'];
const count = [0, 0, 0, 0];
const t0 = performance.now();
const files = fs.readdirSync(reqDir).filter((f) => f.endsWith('.request.pb')).sort();
for (const f of files) {
	const bytes = fs.readFileSync(path.join(reqDir, f));
	const p = ex.malloc(bytes.length);
	new Uint8Array(ex.memory.buffer).set(bytes, p);
	const out = ex[entry](p, bytes.length);
	ex.free(p);
	const { status, payload } = take(out);
	const k = status < 4 ? status : 3;
	count[k]++;
	fs.writeFileSync(path.join(outDir, f.slice(0, -'.request.pb'.length) + ext[k]), payload);
}
const diag = new DataView(ex.memory.buffer).getUint32(ex.ft_diagnostics(), true);
console.log(`requests=${files.length} accepted=${count[0]} rejected=${count[1]} invalid_request=${count[2]} analyzer_failure=${count[3]} run_ms=${Math.round(performance.now() - t0)} memory_mb=${ex.memory.buffer.byteLength / 2 ** 20} diagnostics_bytes=${diag}`);

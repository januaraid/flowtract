// Research probe (not product code). Copy of ../../official-wasm/probes/redivis_dump.mjs with four additions:
//   * every AnalyzeRequest is also written as <out>/req/<case>.request.pb, so that the SAME bytes can be given to a
//     native build of the official source (bridge_native, see build_bridge_native.sh);
//   * the raw answer of the module is written as <out>/resp/<case>.response.pb or <case>.error.txt;
//   * an answer the protobuf library of the host cannot decode (nesting limit) is recorded, not fatal;
//   * --tz=<name> sets AnalyzerOptions.default_timezone (default UTC, as in the original probe).
// usage: node redivis_requests.mjs <package dir> <options.proto> <corpus dir> <out dir> [--no-emulate] [--tz=NAME]
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
const [pkgDir, optionsProto, corpus, outDir, ...flags] = process.argv.slice(2);
const emulate = !flags.includes('--no-emulate');
const tz = (flags.find((f) => f.startsWith('--tz=')) || '--tz=UTC').slice(5);
const imp = (rel) => import(pathToFileURL(path.resolve(pkgDir, rel)).href);
const pb = await import(pathToFileURL(path.resolve(pkgDir, '..', 'node_modules/@bufbuild/protobuf/dist/esm/index.js')).href);
const { create, toBinary, fromBinary, toJson } = pb;
const ls = await imp('gen/googlesql/local_service/local_service_pb.js');
const opt = await imp('gen/googlesql/public/options_pb.js');
const fnpb = await imp('gen/googlesql/public/function_pb.js');
const { typeFromString, typeToString } = await imp('src/types.js');
const { unwrap, kindOf } = await imp('src/parseTree.js');
const nk = await imp('gen/googlesql/resolved_ast/resolved_node_kind_pb.js');
const allStatementKinds = Object.entries(nk.ResolvedNodeKind).filter(([k, v]) => typeof v === 'number' && /_STMT$/.test(k)).map(([, v]) => v);
const createImports = (await imp('src/wasi.js')).default;

// EnableMaximumLanguageFeatures = every feature with ideally_enabled (default true) and not in_development
const protoText = fs.readFileSync(optionsProto, 'utf8');
const enumText = protoText.slice(protoText.indexOf('enum LanguageFeature {'));
const body = enumText.slice(0, enumText.indexOf('\n}\n'));
const maxFeatures = [];
for (const m of body.replace(/\/\/[^\n]*/g, '').matchAll(/\b(FEATURE_[A-Z0-9_]+)\s*=\s*(\d+)\s*(\[[^\]]*\])?\s*;/g)) {
	const ann = m[3] || '';
	if (/in_development\s*[=:]\s*true/.test(ann) || /ideally_enabled\s*[=:]\s*false/.test(ann)) continue;
	maxFeatures.push(Number(m[2]));
}

const t0 = performance.now();
let memory;
const stderr = [];
const wasmBytes = fs.readFileSync(path.resolve(pkgDir, 'googlesql.wasm'));
const { instance } = await WebAssembly.instantiate(wasmBytes, createImports({ getMemory: () => memory, onWrite: (fd, t) => stderr.push(t) }));
memory = instance.exports.memory;
const ex = instance.exports;
ex.googlesql_init();
const initMs = performance.now() - t0;
const heap = () => new Uint8Array(memory.buffer);
let vEnd = ex.googlesql_version(); const vStart = vEnd; while (heap()[vEnd] !== 0) vEnd++;
const version = new TextDecoder().decode(heap().subarray(vStart, vEnd));

function call(fn, bytes) {
	const inPtr = ex.malloc(bytes.length);
	heap().set(bytes, inPtr);
	let outPtr;
	try { outPtr = fn(inPtr, bytes.length); } finally { ex.free(inPtr); }
	const size = new DataView(memory.buffer).getUint32(outPtr, true);
	const status = heap()[outPtr + 4];
	const payload = heap().slice(outPtr + 5, outPtr + 5 + size - 1);
	ex.googlesql_free(outPtr);
	return { status, payload };
}

const schema = JSON.parse(fs.readFileSync(path.join(corpus, 'schema.json'), 'utf8'));
const cases = JSON.parse(fs.readFileSync(path.join(corpus, 'cases.json'), 'utf8'));
const paramsOf = Object.fromEntries(cases.map((c) => [path.basename(c.file), c.parameters || []]));

function colType(c) {
	let t = c.type;
	if ((c.mode || '').toUpperCase() === 'REPEATED' && !/^ARRAY</i.test(t)) t = `ARRAY<${t}>`;
	return typeFromString(t);
}
function buildCatalog() {
	const root = { name: 'root', table: [], catalog: [], customFunction: [] };
	const sub = (parts) => {
		let cur = root;
		for (const p of parts) {
			let c = cur.catalog.find((x) => x.name === p);
			if (!c) { c = { name: p, table: [], catalog: [], customFunction: [] }; cur.catalog.push(c); }
			cur = c;
		}
		return cur;
	};
	const P = schema.project;
	const register = (dataset, name, add) => {
		add(sub([P, dataset]), name); add(sub([dataset]), name);
		add(root, `${P}.${dataset}.${name}`); add(root, `${dataset}.${name}`); add(sub([P]), `${dataset}.${name}`);
	};
	const addTable = (t, name, extraPseudo) => {
		const column = t.columns.map((c) => ({ name: c.name, type: colType(c), isWritableColumn: true }));
		if (emulate) for (const c of [...(t.pseudo_columns || []), ...extraPseudo]) column.push({ name: c.name, type: colType(c), isPseudoColumn: true, isWritableColumn: false });
		const full = `${P}.${t.dataset}.${name}`;
		register(t.dataset, name, (cat, leaf) => cat.table.push({ name: full, fullName: full, nameInCatalog: leaf, column }));
	};
	const seen = new Set();
	for (const t of schema.tables) {
		addTable(t, t.name, []);
		const fam = t.wildcard_family && `${t.dataset}.${t.wildcard_family}`;
		if (emulate && fam && !seen.has(fam)) { seen.add(fam); addTable(t, `${t.wildcard_family}*`, [{ name: '_TABLE_SUFFIX', type: 'STRING' }]); }
	}
	for (const f of schema.functions || []) {
		const sig = { returnType: { kind: fnpb.SignatureArgumentKind.ARG_TYPE_FIXED, type: typeFromString(f.returns), numOccurrences: 1 },
			argument: f.arguments.map((a) => ({ kind: fnpb.SignatureArgumentKind.ARG_TYPE_FIXED, type: typeFromString(a.type), numOccurrences: 1 })) };
		register(f.dataset, f.name, (cat, leaf) => cat.customFunction.push({ namePath: [leaf], group: 'flowtract_udf', mode: fnpb.FunctionEnums_Mode.SCALAR, signature: [sig] }));
	}
	return root;
}

for (const d of ['ast', 'req', 'resp']) fs.mkdirSync(path.join(outDir, d), { recursive: true });
const results = [];
const timings = [];
let peakRss = 0;
for (const file of fs.readdirSync(path.join(corpus, 'cases')).filter((f) => f.endsWith('.sql')).sort()) {
	const name = file.slice(0, -4);
	const sql = fs.readFileSync(path.join(corpus, 'cases', file), 'utf8');
	const request = create(ls.AnalyzeRequestSchema, {
		target: { case: 'sqlStatement', value: sql },
		options: {
			languageOptions: { productMode: opt.ProductMode.PRODUCT_EXTERNAL, enabledLanguageFeatures: maxFeatures, supportedStatementKinds: allStatementKinds },
			queryParameters: (paramsOf[file] || []).map((p) => ({ name: p.name, type: typeFromString(p.type) })),
			defaultTimezone: tz,
			errorMessageMode: opt.ErrorMessageMode.ERROR_MESSAGE_ONE_LINE,
		},
		simpleCatalog: buildCatalog(),
	});
	const bytes = toBinary(ls.AnalyzeRequestSchema, request);
	fs.writeFileSync(path.join(outDir, 'req', `${name}.request.pb`), bytes);
	const t1 = performance.now();
	const { status, payload } = call(ex.googlesql_analyze_script, bytes);
	timings.push({ case: name, ms: +(performance.now() - t1).toFixed(3), request_bytes: bytes.length });
	peakRss = Math.max(peakRss, process.memoryUsage().rss);
	fs.writeFileSync(path.join(outDir, 'resp', status === 0 ? `${name}.response.pb` : `${name}.error.txt`), payload);
	if (status !== 0) {
		results.push({ case: name, verdict: 'rejected', error: new TextDecoder().decode(payload) });
		continue;
	}
	let response;
	try {
		response = fromBinary(ls.AnalyzeResponseSchema, payload);
	} catch (e) {
		// the module answered; the protobuf library of THIS host refuses to decode it (nesting deeper than its limit)
		results.push({ case: name, verdict: 'accepted', node_kind: null, note: `response of ${payload.length} bytes not decoded by the host: ${String(e.message).slice(0, 120)}` });
		continue;
	}
	const r = { case: name, verdict: 'accepted' };
	if (response.result.case === 'resolvedStatement') {
		const any = response.result.value;
		r.node_kind = kindOf(any, 'Resolved');
		const node = unwrap(any);
		if (node?.outputColumnList) r.output_columns = node.outputColumnList.map(({ name, column }) => ({ name, type: typeToString(column.type) }));
		r.ast_file = `${name}.resolved.pb`;
		fs.writeFileSync(path.join(outDir, 'ast', r.ast_file), payload);
		fs.writeFileSync(path.join(outDir, 'ast', `${name}.resolved.json`), JSON.stringify(toJson(ls.AnalyzeResponseSchema, response), null, 1) + '\n');
	} else {
		r.node_kind = null; r.note = 'response without a resolved statement';
	}
	results.push(r);
}
fs.writeFileSync(path.join(outDir, 'results.json'), JSON.stringify({
	tool: 'redivis_requests.mjs (probe) over redivis/googlesql-wasm v0.3.0', upstream_version: version,
	product_mode: 'PRODUCT_EXTERNAL', features: 'max (computed from options.proto annotations)', enabled_feature_count: maxFeatures.length,
	default_timezone: tz, emulate_bq_catalog: emulate, cases: results }, null, 1) + '\n');
fs.writeFileSync(outDir + '.timing.json', JSON.stringify({ init_ms: +initMs.toFixed(1), peak_rss_mb: Math.round(peakRss / 2 ** 20), wasm_memory_mb: memory.buffer.byteLength / 2 ** 20, cases: timings }, null, 1));
const acc = results.filter((r) => r.verdict === 'accepted').length;
const ms = timings.map((t) => t.ms).sort((a, b) => a - b);
console.log(`upstream=${version} cases=${results.length} accepted=${acc} rejected=${results.length - acc} init_ms=${initMs.toFixed(1)} median_ms=${ms[ms.length >> 1]} p95_ms=${ms[Math.floor(ms.length * 0.95)]} max_ms=${ms[ms.length - 1]} peak_rss_mb=${Math.round(peakRss / 2 ** 20)} features=${maxFeatures.length} stderr_lines=${stderr.length}`);
if (stderr.length) console.log('stderr sample:', stderr.slice(0, 3).join('').slice(0, 400));

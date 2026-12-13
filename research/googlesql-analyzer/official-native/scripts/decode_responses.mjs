// Research probe (not product code). Decode saved AnalyzeResponse bytes (<case>.response.pb) to proto JSON with the
// schema of the redivis package, so that answers of bridge_native can be read next to the answers of the module.
// Fields the schema of the package does not know (a newer release) are dropped by the decoder.
// usage: node decode_responses.mjs <redivis package dir> <dir with *.response.pb> <out dir>
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
const [pkgDir, inDir, outDir] = process.argv.slice(2);
const pb = await import(pathToFileURL(path.resolve(pkgDir, '..', 'node_modules/@bufbuild/protobuf/dist/esm/index.js')).href);
const ls = await import(pathToFileURL(path.resolve(pkgDir, 'gen/googlesql/local_service/local_service_pb.js')).href);
fs.mkdirSync(outDir, { recursive: true });
let n = 0;
for (const f of fs.readdirSync(inDir).filter((x) => x.endsWith('.response.pb')).sort()) {
	const msg = pb.fromBinary(ls.AnalyzeResponseSchema, fs.readFileSync(path.join(inDir, f)));
	fs.writeFileSync(path.join(outDir, f.replace('.response.pb', '.resolved.json')), JSON.stringify(pb.toJson(ls.AnalyzeResponseSchema, msg), null, 1) + '\n');
	n++;
}
console.log(`decoded=${n}`);

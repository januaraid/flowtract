// minimal driver of a headless Chrome over its debugging port; no package
const { spawn } = require('child_process'), fs = require('fs'), os = require('os'), path = require('path');
exports.open = async function (file, { width = 1200, height = 800, mobile = false, cpu = 1, before } = {}) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'ftcdp-'));
  const c = spawn('C:/Program Files/Google/Chrome/Application/chrome.exe', ['--headless=new', '--remote-debugging-port=0', '--user-data-dir=' + dir, '--no-first-run', '--enable-precise-memory-info', 'about:blank'], { stdio: 'ignore' });
  let port; for (let i = 0; i < 200 && !port; i++) { await new Promise(r => setTimeout(r, 50)); try { port = fs.readFileSync(path.join(dir, 'DevToolsActivePort'), 'utf8').split('\n')[0]; } catch {} }
  const t = (await (await fetch(`http://127.0.0.1:${port}/json`)).json()).find(x => x.type === 'page');
  const ws = new WebSocket(t.webSocketDebuggerUrl); await new Promise(r => ws.onopen = r);
  let id = 0; const wait = new Map(); ws.onmessage = m => { const d = JSON.parse(m.data); if (d.id) { wait.get(d.id)(d); wait.delete(d.id); } };
  const send = (method, params = {}) => new Promise(r => { wait.set(++id, r); ws.send(JSON.stringify({ id, method, params })); });
  await send('Page.enable'); await send('Emulation.setDeviceMetricsOverride', { width, height, deviceScaleFactor: mobile ? 2 : 1, mobile }); if (cpu > 1) await send('Emulation.setCPUThrottlingRate', { rate: cpu });
  if (before) await send('Page.addScriptToEvaluateOnNewDocument', { source: before });
  const ev = async e => { const r = await send('Runtime.evaluate', { expression: e, awaitPromise: true, returnByValue: true }); if (r.result.exceptionDetails) throw new Error(JSON.stringify(r.result.exceptionDetails.exception?.description || r.result.exceptionDetails)); return r.result.result.value; };
  await send('Page.navigate', { url: 'file:///' + path.resolve(file).replace(/\\/g, '/').split('/').map((x, i) => i ? encodeURIComponent(x) : x).join('/') + (exports.hash || '') });
  return { ev, send, close: async () => { try { await send('Browser.close'); } catch {} ws.close(); await new Promise(r => setTimeout(r, 300)); try { fs.rmSync(dir, { recursive: true, force: true }); } catch {} } };
};
exports.until = async (p, e, ms = 120000) => { const t = Date.now(); for (;;) { try { if (await p.ev(e)) return; } catch {} if (Date.now() - t > ms) throw new Error('waited in vain: ' + e); await new Promise(r => setTimeout(r, 20)); } };

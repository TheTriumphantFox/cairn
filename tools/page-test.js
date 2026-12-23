// Drive the real page in Chrome and check what it says.
//   node tools/page-test.js            (needs google-chrome-stable; serves site/ on loopback)
//   node tools/page-test.js URL        test a copy that is already published
const http = require('http'), fs = require('fs'), path = require('path'), os = require('os');
const { spawn } = require('child_process');
const site = path.join(__dirname, '..', 'site');
const types = { '.html': 'text/html', '.js': 'text/javascript', '.json': 'application/json', '.txt': 'text/plain; charset=utf-8' };
const server = http.createServer((q, r) => {
  const f = path.join(site, q.url === '/' ? 'index.html' : path.basename(q.url));
  if (!fs.existsSync(f)) { r.writeHead(404); return r.end(); }
  r.writeHead(200, { 'content-type': types[path.extname(f)] }); fs.createReadStream(f).pipe(r);
});
const wait = (ms) => new Promise((r) => setTimeout(r, ms));
(async () => {
  await new Promise((r) => server.listen(0, '127.0.0.1', r));
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'cairn-')), errors = [];
  const chrome = spawn('google-chrome-stable', ['--headless=new', '--disable-gpu', '--remote-debugging-port=0', '--user-data-dir=' + dir, 'about:blank'], { stdio: ['ignore', 'ignore', 'pipe'] });
  const ws = await new Promise((ok) => { let s = ''; chrome.stderr.on('data', (d) => { s += d; const m = s.match(/ws:\/\/\S+/); if (m) ok(m[0]); }); });
  const port = new URL(ws).port, tab = (await (await fetch(`http://127.0.0.1:${port}/json`)).json()).find((t) => t.type === 'page');
  const sock = new WebSocket(tab.webSocketDebuggerUrl), waiting = {};
  let id = 0, failed = 0;
  sock.onmessage = (m) => { const d = JSON.parse(m.data); if (d.id) waiting[d.id](d.result); if (d.method === 'Runtime.exceptionThrown') errors.push(d.params.exceptionDetails.exception?.description || 'error'); };
  await new Promise((r) => { sock.onopen = r; });
  const send = (method, params = {}) => new Promise((r) => { waiting[++id] = r; sock.send(JSON.stringify({ id, method, params })); });
  const js = async (e) => (await send('Runtime.evaluate', { expression: e, awaitPromise: true, returnByValue: true })).result.value;
  const ok = (what, yes, got) => { console.log((yes ? 'pass  ' : 'FAIL  ') + what + (yes ? '' : '   got: ' + got)); if (!yes) failed++; };
  await send('Runtime.enable'); await send('Page.enable');
  await send('Page.navigate', { url: process.argv[2] || `http://127.0.0.1:${server.address().port}/` });
  const V = "document.getElementById('verdict').textContent";
  let v = '';
  for (let i = 0; i < 80 && !/All of them hold/.test(v); i++) { await wait(250); v = await js(V); }
  ok('every proof is accepted', /All of them hold/.test(v), v); console.log('      ' + v);
  const total = await js("document.querySelectorAll('#pile .s').length");
  ok('every stone has landed', await js("document.querySelectorAll('#pile .s.wait').length") === 0);
  for (let i = 0; i < 5; i++) {
    await js("document.getElementById('break').click()");
    v = await js(V);
    const gone = await js("document.querySelectorAll('#pile .s.gone').length");
    ok('a broken proof is refused, ' + gone + ' down', /refused it/.test(v) && gone > 0 && gone < total, v); console.log('      ' + v);
  }
  await js("document.getElementById('again').click()");
  for (let i = 0; i < 80 && !/All of them hold/.test(v); i++) { await wait(250); v = await js(V); }
  ok('and checks again when put back', /All of them hold/.test(v) && await js("document.querySelectorAll('#pile .s.gone').length") === 0, v);
  await js("location.hash='fermat-two-squares'"); await wait(200);
  ok('a stone opens', await js("document.querySelector('#stone h2').textContent") === 'Fermat two squares');
  ok('its foundations light up', await js("document.querySelectorAll('.s.under').length") > 100);
  await js("location.hash='top'"); await wait(200);
  ok('and closes', !(await js("document.getElementById('scene').classList.contains('reading')")));
  await js("{const q=document.getElementById('q');q.value='wilson';q.dispatchEvent(new Event('input'))}");
  ok('search finds', /Wilson/.test(await js("document.getElementById('found').textContent")));
  for (const w of [360, 720, 1280]) { await send('Emulation.setDeviceMetricsOverride', { width: w, height: 800, deviceScaleFactor: 1, mobile: false }); await js("location.hash='recut-exists'"); await wait(150); ok('no sideways scroll at ' + w, await js('document.documentElement.scrollWidth') <= w, await js('document.documentElement.scrollWidth')); }
  ok('no script errors', errors.length === 0, errors.join(' | '));
  sock.close(); chrome.kill(); server.close(); await wait(300); fs.rmSync(dir, { recursive: true, force: true });
  process.exit(failed ? 1 : 0);
})();

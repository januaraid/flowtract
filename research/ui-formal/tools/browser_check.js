// The check in a real browser, which no proof replaces. It knows no function of the page by name except the last part:
//  1. read-back: what stands in the DOM, read token by token, is the view the program gave (after every event);
//  2. reach: every control of the view has a place where nothing covers it (elementFromPoint), after scrolling to it, a
//     size of at least MIN pixels, and a drawing the user can see (opacity, ink against ground);
//  3. operation: a random walk of real input (mouse, keys, drag) on the controls found; after every step 1 holds, and
//     the view is the one the program gives for that event at that place (the same program run beside the page): so the
//     input reached the program, and as the event it was;
//  4. the width: dragging the separator with the mouse gives the side bar that width on the screen, a reload keeps it.
// node browser_check.js <page.html> [steps] [seed]     PLAYWRIGHT=<dir of playwright-core>
//     MODEL=<generated program + core_js.js> DATA=<data file> for the second half of 3
const path = require('path'), url = require('url');
const { chromium } = require(process.env.PLAYWRIGHT || 'playwright-core');
const [, , page, steps = '60', seed = '1'] = process.argv;
let state = +seed;
function rand(n) { state = (state * 1103515245 + 12345) % 2147483648; return state % n; }

const KIND = { click: 0, ArrowLeft: 1, ArrowRight: 2, drag: 3 };
let model = null;
if (process.env.MODEL) {
  const fs = require('fs');
  model = new Function(fs.readFileSync(process.env.MODEL, 'utf8') + 'return leanCore;')();
  model.start(fs.readFileSync(process.env.DATA, 'utf8'), 300, 1);
}
function placeOf(e) {
  const p = [];
  for (const root = document.getElementById('app'); e.parentElement !== root; e = e.parentElement) p.unshift(Array.prototype.indexOf.call(e.parentElement.children, e));
  return p.join('.');
}

// Runs in the page. Written against the wire format only, not with the shell's code.
function readBack() {
  const out = [];
  const visit = e => {
    const c = e.className;
    if (c === 'T') { out.push('T', e.textContent); return; }
    if (c === 'F') {
      out.push('F', String(e.children.length));
      for (const s of e.children) out.push(s.className.replace(/^w-/, ''), s.textContent);
      return;
    }
    if (c.startsWith('b-')) {
      const w = e.style.width ? String(Math.round(e.getBoundingClientRect().width)) : '';
      out.push('B', c.slice(2), w, String(e.children.length));
    } else if (c === 'c-separator') {
      out.push('S', 'separator', e.getAttribute('aria-label'));
      for (const a of ['now', 'min', 'max']) out.push(e.getAttribute('aria-value' + a));
      out.push(e.dataset.on, String(e.children.length));
    } else out.push('C', c.slice(2), e.getAttribute('aria-label'), e.dataset.on, String(e.children.length));
    for (const k of e.children) visit(k);
  };
  for (const e of document.getElementById('app').children) visit(e);
  const drawn = out.join('\x1f') + '\x1f', view = window.core.view();
  if (drawn === view) return null;
  let i = 0;
  while (drawn[i] === view[i]) i++;
  const near = s => JSON.stringify(s.slice(Math.max(0, i - 40), i + 60));
  return 'at ' + i + ': drawn ' + near(drawn) + ', view ' + near(view);
}

function reach(MIN) {
  const bad = [];
  const lum = c => {
    const m = c.match(/[\d.]+/g).map(Number);
    if (m.length > 3 && m[3] === 0) return null;
    const f = v => { v /= 255; return v <= 0.04045 ? v / 12.92 : Math.pow((v + 0.055) / 1.055, 2.4); };
    return 0.2126 * f(m[0]) + 0.7152 * f(m[1]) + 0.0722 * f(m[2]);
  };
  const ground = e => {
    for (; e; e = e.parentElement) { const l = lum(getComputedStyle(e).backgroundColor); if (l !== null) return l; }
    return 1;
  };
  const contrast = (a, b) => (Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05);
  let n = 0;
  for (const e of document.querySelectorAll('[data-on]')) {
    n++;
    e.scrollIntoView({ block: 'nearest', inline: 'nearest' });
    const r = e.getClientRects()[0] || { width: 0, height: 0, left: 0, top: 0 };
    const name = e.className + ' ' + e.getAttribute('aria-label') + ' ' + e.textContent.slice(0, 30);
    if (r.width < MIN || r.height < MIN) { bad.push(name + ': size ' + r.width + ' x ' + r.height); continue; }
    const x = Math.min(r.left + r.width / 2, innerWidth - 1);
    const y = Math.max(0, Math.min(r.top + Math.min(r.height / 2, 200), innerHeight - 1));
    const at = document.elementFromPoint(x, y);
    if (!at || !(at === e || e.contains(at))) bad.push(name + ': covered or outside at ' + Math.round(x) + ',' + Math.round(y));
    let o = 1;
    for (let p = e; p; p = p.parentElement) o *= +getComputedStyle(p).opacity;
    if (o < 0.5) bad.push(name + ': opacity ' + o);
    const around = e.parentElement ? ground(e.parentElement) : 1;
    const own = lum(getComputedStyle(e).backgroundColor);
    const k = e.textContent.trim() ? contrast(lum(getComputedStyle(e).color) || 0, ground(e))
      : contrast(own === null ? around : own, around);
    if (k < 3) bad.push(name + ': contrast ' + k.toFixed(2));
  }
  return { n, bad };
}

async function main() {
  const browser = await chromium.launch({ channel: process.env.CHANNEL || undefined });
  const ctx = await browser.newContext({ viewport: { width: 1200, height: 800 }, offline: true });
  const p = await ctx.newPage();
  const problems = [];
  p.on('pageerror', e => problems.push('page error: ' + e.message));
  p.on('console', m => { if (m.type() === 'error') problems.push('console: ' + m.text()); });
  const note = (where, s) => { if (s) problems.push(where + ': ' + s); };
  await p.goto(url.pathToFileURL(path.resolve(page)).href);
  let started = true;
  await p.waitForSelector('html[data-ready]', { timeout: 30000 }).catch(() => { started = false; problems.push('the page did not start'); });
  if (started) {
    note('start', await p.evaluate(readBack));
    let r = await p.evaluate(reach, 6), seen = r.n;
    for (const b of r.bad.slice(0, 5)) note('start', b);
    const used = {};
    for (let s = 0; s < +steps && problems.length <= 12; s++) {
      // among a few random choices the pair of control and event that was used least
      const all = await p.$$('[data-on]');
      let e, kind, key;
      for (let c = 0; c < 30; c++) {
        const e1 = all[rand(all.length)], on = (await e1.getAttribute('data-on')).split(' '), k1 = on[rand(on.length)];
        const key1 = await e1.getAttribute('class') + ' ' + await e1.getAttribute('aria-label') + ' ' + k1;
        if (!e || (used[key1] || 0) < (used[key] || 0)) { e = e1; kind = k1; key = key1; }
      }
      used[key] = (used[key] || 0) + 1;
      const label = await e.getAttribute('aria-label'), place = await e.evaluate(placeOf);
      let to = 0;
      try {
        if (kind === 'click') await e.click({ timeout: 2000 });
        else if (kind === 'drag') {
          const b = await e.boundingBox();
          await p.mouse.move(b.x + b.width / 2, 300);
          await p.mouse.down();
          to = 100 + rand(700);
          await p.mouse.move(to, 300, { steps: 3 });
          await p.mouse.up();
        } else { await e.focus(); await p.keyboard.press(kind); }
      } catch (x) { note('step ' + s, kind + ' on ' + label + ': ' + x.message.split('\n')[0]); }
      note('step ' + s, await p.evaluate(readBack));
      if (model) {
        model.event(place, KIND[kind], to);
        if (await p.evaluate(() => window.core.view()) !== model.view()) note('step ' + s, kind + ' on ' + label + ' did not have the effect the program gives');
      }
      if (s % 10 === 9) {
        r = await p.evaluate(reach, 6);
        seen += r.n;
        for (const b of r.bad.slice(0, 5)) note('step ' + s, b);
      }
    }
    // 4. the requirement by name: the side bar has the width the user gives it, and keeps it
    const width = () => p.evaluate(() => { const e = document.querySelector('.b-side'); return e ? Math.round(e.getBoundingClientRect().width) : -1; });
    const grip = await p.$('[role=separator]');
    if (!grip) note('width', 'there is no separator');
    else if (!(await grip.boundingBox())) note('width', 'the separator is not drawn');
    else {
      for (const w of [420, 233]) {
        const b = await grip.boundingBox();
        await p.mouse.move(b.x + b.width / 2, 400);
        await p.mouse.down();
        await p.mouse.move(w, 400, { steps: 4 });
        await p.mouse.up();
        const got = await width();
        if (got !== w) note('width', 'dragged to ' + w + ', the side bar is ' + got);
      }
      await p.reload();
      await p.waitForSelector('html[data-ready]');
      const got = await width();
      if (got !== 233) note('width', 'after a reload it is ' + got);
    }
    // the narrow page: the list behind one control, no scrolling to the side
    await p.setViewportSize({ width: 375, height: 760 });
    await p.waitForTimeout(100);
    note('narrow', await p.evaluate(readBack));
    r = await p.evaluate(reach, 6);
    seen += r.n;
    for (const b of r.bad.slice(0, 5)) note('narrow', b);
    const over = await p.evaluate(() => document.documentElement.scrollWidth - innerWidth);
    if (over > 0) note('narrow', 'the page is ' + over + ' pixels wider than the window');
    if (process.env.SHOT) {
      await p.screenshot({ path: process.env.SHOT + '-narrow.png' });
      await p.setViewportSize({ width: 1200, height: 800 });
      await p.waitForTimeout(100);
      await p.screenshot({ path: process.env.SHOT + '-wide.png' });
    }
    console.log(steps + ' steps on ' + Object.keys(used).length + ' kinds of operation, ' + seen + ' controls looked at');
  }
  await browser.close();
  for (const e of problems) console.log('PROBLEM ' + e);
  console.log(problems.length ? problems.length + ' problems' : 'no problem');
  process.exit(problems.length ? 1 : 0);
}

module.exports = { readBack, reach };
if (require.main === module) main();

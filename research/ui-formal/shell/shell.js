// The shell: draws the view a program gives and forwards events with the place they happened at. It knows no state, no
// requirement and no rule of the page. `core` runs the program: start(data, width, wide), event(path, kind, x),
// env(wide), view(), width().
function runShell(core, data, root, store) {
  'use strict';
  const SEP = '\x1f', KIND = { click: 0, ArrowLeft: 1, ArrowRight: 2, drag: 3 };
  let t, i;

  // One element of the view into the place of `old`, which is kept when it is of the same kind.
  function draw(parent, at) {
    const k = t[i++];
    const tag = k === 'T' || k === 'F' ? 'span' : k === 'B' ? 'div' : k === 'S' ? 'div' : t[i] === 'button' ? 'button' : 'span';
    let cls = k, n = 0, w = '', on = '', name = '', label = '', vals = null;
    if (k === 'B') { name = t[i++]; w = t[i++]; n = +t[i++]; cls = 'b-' + name; }
    if (k === 'C' || k === 'S') {
      name = t[i++]; label = t[i++]; cls = 'c-' + name;
      if (k === 'S') { vals = [t[i++], t[i++], t[i++]]; }
      on = t[i++]; n = +t[i++];
    }
    let e = parent.children[at];
    if (!e || e.className !== cls || e.localName !== tag) {
      const f = document.createElement(tag);
      f.className = cls;
      if (e) e.replaceWith(f); else parent.appendChild(f);
      e = f;
    }
    if (k === 'T') { const s = t[i++]; if (e.textContent !== s) e.textContent = s; return; }
    if (k === 'F') {
      n = +t[i++];
      for (let j = 0; j < n; j++) {
        let s = e.children[j];
        if (!s) s = e.appendChild(document.createElement('span'));
        const c = t[i++], x = t[i++];
        s.className = c ? 'w-' + c : '';
        if (s.textContent !== x) s.textContent = x;
      }
    } else {
      if (k === 'B') { const v = w ? w + 'px' : ''; if (e.style.width !== v) { e.style.width = v; e.style.flex = v ? '0 0 auto' : ''; } }
      if (k === 'C' || k === 'S') {
        e.dataset.on = on; e.setAttribute('aria-label', label); e.title = label;
        if (tag !== 'button') { e.tabIndex = 0; e.setAttribute('role', name); }
        if (vals) {
          e.setAttribute('aria-orientation', 'vertical');
          ['now', 'min', 'max'].forEach((a, j) => e.setAttribute('aria-value' + a, vals[j]));
        }
      }
      for (let j = 0; j < n; j++) draw(e, j);
    }
    while (e.children.length > n) e.lastElementChild.remove();
  }

  function show() { t = core.view().split(SEP); i = 0; draw(root, 0); }

  function fire(e, kind, x) {
    const p = [];
    for (let c = e; c.parentElement !== root; c = c.parentElement) p.unshift(Array.prototype.indexOf.call(c.parentElement.children, c));
    core.event(p.join('.'), KIND[kind], x);
    store.setItem('ui-study.width', core.width());
    show();
  }
  const control = (ev, kind) => {
    const e = ev.target.closest('[data-on]');
    return e && e.dataset.on.split(' ').includes(kind) ? e : null;
  };
  root.addEventListener('click', ev => { const e = control(ev, 'click'); if (e) fire(e, 'click', 0); });
  root.addEventListener('keydown', ev => {
    let e = control(ev, ev.key);
    if (e) { ev.preventDefault(); fire(e, ev.key, 0); return; }
    e = control(ev, 'click');
    if (e && e.localName !== 'button' && ev.key === 'Enter') fire(e, 'click', 0);
  });
  let held = null;
  root.addEventListener('pointerdown', ev => { held = control(ev, 'drag'); if (held) { held.setPointerCapture(ev.pointerId); ev.preventDefault(); } });
  root.addEventListener('pointermove', ev => { if (held) fire(held, 'drag', Math.max(0, Math.round(ev.clientX))); });
  root.addEventListener('pointerup', () => { held = null; });
  root.addEventListener('pointercancel', () => { held = null; });
  const wide = () => window.innerWidth >= 800 ? 1 : 0;
  let was = wide();
  window.addEventListener('resize', () => { if (wide() !== was) { was = wide(); core.env(was); show(); } });

  core.start(data, +(store.getItem('ui-study.width') || 300) >>> 0, was);
  show();
  return { show };
}

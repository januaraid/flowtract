// Rival C: interprets the declarative document of UiStudy/Decl.lean. A second implementation of the meaning Lean gives
// (`Exp.eval`, `act`, `Doc.now`); that they agree is trusted here and could only be tested.
const leanCore = (() => {
  let doc, s;
  const ev = (e, x) => typeof e === 'number' ? e : e[0] === 'v' ? s[e[1]] || 0 : e[0] === 'x' ? x
    : e[0] === '+' ? ev(e[1], x) + ev(e[2], x) : e[0] === '-' ? Math.max(0, ev(e[1], x) - ev(e[2], x)) : Math[e[0]](ev(e[1], x), ev(e[2], x));
  const now = ks => ks.flatMap(k => k[0] === '?' ? now(ev(k[1], 0) ? k[2] : k[3]) : [k]);
  const kids = d => now(d[0] === 'B' ? d[3] : d[0] === 'C' ? d[3] : []);
  const act = (a, x) => { const t = s.slice(); for (const [i, e] of a) t[i] = ev(e, x); s = t; };
  const emit = (d, o) => {
    if (d[0] === 'T') o.push('T', d[1]);
    else if (d[0] === 'F') o.push('F', (d.length - 1) / 2, ...d.slice(1));
    else if (d[0] === 'S') o.push('S', 'separator', d[1], ev(d[2], 0), d[3], d[4], 'drag ArrowLeft ArrowRight', 0);
    else {
      const ks = kids(d);
      if (d[0] === 'B') o.push('B', d[1], d[2] ? ev(d[2], 0) : '', ks.length); else o.push('C', 'button', d[1], 'click', ks.length);
      for (const k of ks) emit(k, o);
    }
    return o;
  };
  return {
    start(data, width) { doc = JSON.parse(data); s = [width]; },
    event(path, kind, x) {
      let d = doc;
      for (const i of path ? path.split('.') : []) { d = kids(d)[+i]; if (!d) return; }
      if (d[0] === 'C' && kind === 0) act(d[2], x);
      if (d[0] === 'S' && kind > 0) act(d[4 + kind], x);
    },
    env() {},
    view() { return emit(doc, []).join('\x1f') + '\x1f'; },
    width() { return s[0]; },
  };
})();

// The program as JavaScript generated from the Lean code.
const leanCore = (() => {
  let app;
  return {
    start(data, width, wide) { app = leanCode.start(data, width, wide); },
    event(path, kind, x) { app = leanCode.event(app, path, kind, x); },
    env(wide) { app = leanCode.env(app, wide); },
    view() { return leanCode.view(app); },
    width() { return leanCode.width(app); },
  };
})();

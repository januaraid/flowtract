// The program as WebAssembly: `M` is the module the Emscripten loader gives.
function wasmCore(M) {
  const str = s => M.stringToNewUTF8(s);
  return {
    start(data, width, wide) { const p = str(data); if (M._boot(p, width, wide)) throw new Error('the program did not start'); M._free(p); },
    event(path, kind, x) { const p = str(path); M._event(p, kind, x); M._free(p); },
    env(wide) { M._env(wide); },
    view() { return M.UTF8ToString(M._view()); },
    width() { return M._width(); },
  };
}

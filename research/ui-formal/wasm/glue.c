/* The functions the shell calls. The state is one Lean object held here; every string crosses as UTF-8. */
#include <lean/lean.h>
#include <emscripten.h>

lean_object* initialize_ui_x2dstudy_UiStudy_Wire(uint8_t builtin);
lean_object* ui_start(lean_object* data, uint32_t width, uint8_t wide);
lean_object* ui_event(lean_object* app, lean_object* path, uint32_t kind, uint32_t x);
lean_object* ui_env(lean_object* app, uint8_t wide);
lean_object* ui_view(lean_object* app);
uint32_t ui_width(lean_object* app);

static lean_object* app;
static lean_object* shown;

EMSCRIPTEN_KEEPALIVE int boot(const char* data, uint32_t width, uint32_t wide) {
    lean_object* r = initialize_ui_x2dstudy_UiStudy_Wire(1);
    if (!lean_io_result_is_ok(r)) return 1;
    lean_dec_ref(r);
    app = ui_start(lean_mk_string(data), width, (uint8_t)wide);
    return 0;
}
EMSCRIPTEN_KEEPALIVE void event(const char* path, uint32_t kind, uint32_t x) { app = ui_event(app, lean_mk_string(path), kind, x); }
EMSCRIPTEN_KEEPALIVE void env(uint32_t wide) { app = ui_env(app, (uint8_t)wide); }
EMSCRIPTEN_KEEPALIVE uint32_t width(void) { lean_inc(app); return ui_width(app); }
/* The text stays valid until the next call. */
EMSCRIPTEN_KEEPALIVE const char* view(void) {
    if (shown) lean_dec(shown);
    lean_inc(app);
    shown = ui_view(app);
    return lean_string_cstr(shown);
}

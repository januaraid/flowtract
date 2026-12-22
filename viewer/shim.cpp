// What the page's shell calls, and what the taken parts of Lean's runtime expect from the parts left out.
#include <cstring>
#include <lean/lean.h>
#include "runtime/alloc.h"
#include "runtime/debug.h"
#include "runtime/object.h"
#include "runtime/thread.h"
#include "runtime/mutex.h"

#define EXPORT(name) extern "C" __attribute__((export_name(#name)))
// The module imports nothing: what the C library would ask of its host fails here.
#define WASI(name, ...) extern "C" int __imported_wasi_snapshot_preview1_##name(__VA_ARGS__)
WASI(fd_write, int, int, int, int) { return 8; }
WASI(fd_read, int, int, int, int) { return 8; }
WASI(fd_close, int) { return 8; }
WASI(fd_seek, int, long long, int, int) { return 8; }
WASI(fd_fdstat_get, int, int) { return 8; }
WASI(fd_fdstat_set_flags, int, int) { return 8; }
WASI(fd_prestat_get, int, int) { return 8; }
WASI(fd_prestat_dir_name, int, int, int) { return 8; }
WASI(path_open, int, int, int, int, int, long long, long long, int, int) { return 8; }
// An empty environment.
WASI(environ_get, int, int) { return 0; }
WASI(environ_sizes_get, int n, int size) { *reinterpret_cast<int*>(n) = *reinterpret_cast<int*>(size) = 0; return 0; }
// libc++ asks for the time before it waits for a lock that is free: a clock that stands still.
WASI(clock_time_get, int, long long, int at) { memset(reinterpret_cast<void*>(at), 0, 8); return 0; }
WASI(random_get, int, int) { return 52; }
WASI(sched_yield) { return 0; }
WASI(poll_oneoff, int, int, int, int) { return 52; }
extern "C" _Noreturn void __imported_wasi_snapshot_preview1_proc_exit(int) { __builtin_trap(); }

// An exception of the runtime (no memory, an internal error) stops the program; none is caught.
extern "C" void* __cxa_allocate_exception(size_t) { __builtin_trap(); }
extern "C" void __cxa_throw(void*, void*, void*) { __builtin_trap(); }

namespace lean {
// debug.cpp, memory.cpp and stackinfo.cpp want a terminal, signals and limits of a process. The browser limits the memory;
// the stack lies first in the memory, so that a program that leaves it is stopped.
void check_memory(char const *) {}
void check_stack(char const *) {}
void save_stack_info(bool) {}
void notify_assertion_violation(const char *, int, const char *) { __builtin_trap(); }
void invoke_debugger() { __builtin_trap(); }
// The initializers of the generated modules call this; init_module.cpp without the parts left out.
extern "C" LEAN_EXPORT void lean_initialize_runtime_module() {
    static bool done = false;
    if (done) return;
    done = true;
    initialize_alloc();
    initialize_object();
    initialize_thread();
    initialize_mutex();
}
// References that initializers make; as in io.cpp.
extern "C" LEAN_EXPORT lean_obj_res lean_st_mk_ref(lean_obj_arg a) {
    lean_ref_object * o = (lean_ref_object*)lean_alloc_small_object(sizeof(lean_ref_object));
    lean_set_st_header((lean_object*)o, LeanRef, 0);
    o->m_value = a;
    return (lean_object*)o;
}
// The seed of the library's random generator, made at the start. The viewer uses no random number: a constant.
extern "C" LEAN_EXPORT lean_obj_res lean_io_get_random_bytes(size_t n) {
    lean_object * r = lean_alloc_sarray(1, n, n);
    memset(lean_sarray_cptr(r), 0, n);
    return lean_io_result_mk_ok(r);
}
extern "C" LEAN_EXPORT lean_obj_res lean_get_stderr() { __builtin_trap(); }
}

extern "C" lean_object* ROOT_INITIALIZE(uint8_t builtin);
extern "C" lean_object* flowtract_viewer_start(lean_object*);
extern "C" lean_object* flowtract_viewer_step(lean_object*, lean_object*, lean_object*);
// The state, the last answer, the message and the part the shell writes.
static lean_object *state, *answer, *in[2];

EXPORT(start) int start() {
    lean_object* r = ROOT_INITIALIZE(1);
    if (!lean_io_result_is_ok(r)) return 1;
    lean_dec_ref(r);
    state = flowtract_viewer_start(lean_box(0));
    return 0;
}
// A buffer of n bytes for the next call: 0 the message, 1 the bytes of a part.
EXPORT(buffer) uint8_t* buffer(int which, size_t n) {
    if (in[which]) lean_dec(in[which]);
    in[which] = lean_alloc_sarray(1, n, n);
    return lean_sarray_cptr(in[which]);
}
EXPORT(step) const char* step() {
    if (answer) { lean_dec(answer); answer = nullptr; }
    for (int i = 0; i < 2; i++) if (!in[i]) buffer(i, 0);
    lean_object *s = state, *m = in[0], *b = in[1];
    state = in[0] = in[1] = nullptr;
    lean_object* r = flowtract_viewer_step(s, m, b);
    state = lean_ctor_get(r, 0); lean_inc(state);
    answer = lean_ctor_get(r, 1); lean_inc(answer);
    lean_dec(r);
    return lean_string_cstr(answer);
}
EXPORT(length) size_t length() { return lean_string_size(answer) - 1; }

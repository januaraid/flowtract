// What the runtime sources expect from the parts that are left out (io, process, libuv, OpenSSL, CaDiCaL).
#include <cstring>
#include <lean/lean.h>
#include "runtime/alloc.h"
#include "runtime/debug.h"
#include "runtime/object.h"
#include "runtime/thread.h"
#include "runtime/mutex.h"
#include "runtime/stack_overflow.h"

namespace lean {
// The initializers of the generated modules call this; it is init_module.cpp without the parts left out.
extern "C" LEAN_EXPORT void lean_initialize_runtime_module() {
    static bool done = false;
    if (done) return;
    done = true;
    initialize_alloc();
    initialize_debug();
    initialize_object();
    initialize_thread();
    initialize_mutex();
}

// References of the program's start (the generated initializers make some); as in io.cpp.
extern "C" LEAN_EXPORT lean_obj_res lean_st_mk_ref(lean_obj_arg a) {
    lean_ref_object * o = (lean_ref_object*)lean_alloc_small_object(sizeof(lean_ref_object));
    lean_set_st_header((lean_object*)o, LeanRef, 0);
    o->m_value = a;
    return (lean_object*)o;
}
// The seed of the library's random generator is made at the start. No definition of the page uses it: a constant.
extern "C" LEAN_EXPORT lean_obj_res lean_io_get_random_bytes(size_t n) {
    lean_object * r = lean_alloc_sarray(1, n, n);
    memset(lean_sarray_cptr(r), 0, n);
    return lean_io_result_mk_ok(r);
}
extern "C" LEAN_EXPORT lean_obj_res lean_get_stderr() { __builtin_trap(); }
}

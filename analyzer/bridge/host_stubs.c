/* Part of Flowtract (Apache License 2.0, see /LICENSE).
 *
 * The module imports nothing from its host. The C library of the Emscripten toolchain reaches the outside through
 * a handful of WASI calls; they are defined here, inside the module, so that no host function exists that could
 * give the analyzer a clock, an environment, a file or a random number:
 *
 *   fd_write            (both names the toolchain uses for it) bytes for the standard streams are discarded; the first kDiagnosticsCapacity bytes are kept
 *                       in a static area (ft_diagnostics) so that a host can show what the module said before a trap
 *   fd_read, fd_seek    fail (there is no file)
 *   fd_close            succeeds
 *   clock_time_get      every clock reads 0
 *   environ_*           the environment is empty
 *   proc_exit           traps
 *   emscripten_notify_memory_growth   nothing
 *
 * The signatures are the ones of wasi_snapshot_preview1 as the toolchain declares them (wasi/api.h).
 */
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <wasi/api.h>

#define FT_DIAGNOSTICS_CAPACITY 8192

static struct {
  uint32_t length;
  char bytes[FT_DIAGNOSTICS_CAPACITY];
} ft_diag;

const void* ft_diagnostics(void) { return &ft_diag; }

__wasi_errno_t __wasi_fd_write(__wasi_fd_t fd, const __wasi_ciovec_t* iovs, size_t iovs_len, __wasi_size_t* nwritten) {
  if (fd != 1 && fd != 2) return __WASI_ERRNO_BADF;
  __wasi_size_t total = 0;
  for (size_t i = 0; i < iovs_len; ++i) {
    size_t n = iovs[i].buf_len;
    total += n;
    size_t room = FT_DIAGNOSTICS_CAPACITY - ft_diag.length;
    if (n > room) n = room;
    memcpy(ft_diag.bytes + ft_diag.length, iovs[i].buf, n);
    ft_diag.length += (uint32_t)n;
  }
  *nwritten = total;
  return __WASI_ERRNO_SUCCESS;
}

/* The toolchain's standalone runtime imports the host's fd_write a second time under this name, for its own
 * messages (emscripten_out, emscripten_err, ...). Defined here, that import does not arise either. */
__wasi_errno_t imported__wasi_fd_write(__wasi_fd_t fd, const __wasi_ciovec_t* iovs, size_t iovs_len,
                                       __wasi_size_t* nwritten) {
  return __wasi_fd_write(fd, iovs, iovs_len, nwritten);
}

__wasi_errno_t __wasi_fd_read(__wasi_fd_t fd, const __wasi_iovec_t* iovs, size_t iovs_len, __wasi_size_t* nread) {
  (void)fd; (void)iovs; (void)iovs_len; (void)nread;
  return __WASI_ERRNO_BADF;
}

__wasi_errno_t __wasi_fd_close(__wasi_fd_t fd) {
  (void)fd;
  return __WASI_ERRNO_SUCCESS;
}

__wasi_errno_t __wasi_fd_seek(__wasi_fd_t fd, __wasi_filedelta_t offset, __wasi_whence_t whence,
                              __wasi_filesize_t* newoffset) {
  (void)fd; (void)offset; (void)whence; (void)newoffset;
  return __WASI_ERRNO_NOSYS;
}

__wasi_errno_t __wasi_clock_time_get(__wasi_clockid_t id, __wasi_timestamp_t precision, __wasi_timestamp_t* time) {
  (void)id; (void)precision;
  *time = 0;
  return __WASI_ERRNO_SUCCESS;
}

__wasi_errno_t __wasi_environ_sizes_get(__wasi_size_t* environ_count, __wasi_size_t* environ_buf_size) {
  *environ_count = 0;
  *environ_buf_size = 0;
  return __WASI_ERRNO_SUCCESS;
}

__wasi_errno_t __wasi_environ_get(uint8_t** environ, uint8_t* environ_buf) {
  (void)environ; (void)environ_buf;
  return __WASI_ERRNO_SUCCESS;
}

_Noreturn void __wasi_proc_exit(__wasi_exitcode_t rval) {
  (void)rval;
  __builtin_trap();
}

void emscripten_notify_memory_growth(size_t memory_index) { (void)memory_index; }

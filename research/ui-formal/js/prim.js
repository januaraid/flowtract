// The primitives the generated code calls: what the C runtime is to the compiled program. Written by hand and trusted
// (compared with the native program by traces). Values: Nat = number below 2^53, else BigInt; UInt8/16/32, Char and USize
// (32 bits) = number; a constructor with fields = [tag, field ...], without = its tag; Array = Arr; function = Pap;
// String = a JavaScript string, whose positions are those of its UTF-8 bytes as in Lean.
const leanCode = (() => {
'use strict';
const LIM = Number.MAX_SAFE_INTEGER;
const nat = b => b <= LIM ? Number(b) : b;
const small = (a, b) => typeof a === 'number' && typeof b === 'number';
const tag = x => typeof x === 'number' ? x : x[0];

class Pap { constructor(f, n, a) { this.f = f; this.n = n; this.a = a; } }
function apply(f, ys) {
  for (;;) {
    const a = f.a.concat(ys);
    if (a.length < f.n) return new Pap(f.f, f.n, a);
    const r = f.f(...a.slice(0, f.n));
    if (a.length === f.n) return r;
    ys = a.slice(f.n); f = r;
  }
}

// An array value is the first `n` places of a buffer. A push extends the buffer in place when nothing was pushed after
// this value; the older values still see only their own places.
class Arr { constructor(b, n) { this.b = b; this.n = n; } }
function lean_array_mk(_, l) { const b = []; while (typeof l !== 'number') { b.push(l[1]); l = l[2]; } return new Arr(b, b.length); }
function lean_mk_empty_array_with_capacity(_, c) { return new Arr([], 0); }
function lean_array_push(_, a, x) {
  const b = a.b.length === a.n ? a.b : a.b.slice(0, a.n);
  b.push(x);
  return new Arr(b, a.n + 1);
}
function lean_array_get_size(_, a) { return a.n; }
function lean_array_fget_borrowed(_, a, i, p) { return a.b[i]; }
function lean_array_fget(_, a, i, p) { return a.b[i]; }
function lean_array_to_list(_, a) { let l = 0; for (let i = a.n - 1; i >= 0; i--) l = [1, a.b[i], l]; return l; }

function lean_nat_add(a, b) { if (small(a, b)) { const r = a + b; if (r <= LIM) return r; } return nat(BigInt(a) + BigInt(b)); }
function lean_nat_sub(a, b) { if (small(a, b)) return a < b ? 0 : a - b; const r = BigInt(a) - BigInt(b); return r < 0n ? 0 : nat(r); }
function lean_nat_mul(a, b) { if (small(a, b)) { const r = a * b; if (r <= LIM) return r; } return nat(BigInt(a) * BigInt(b)); }
function lean_nat_div(a, b) { if (b === 0) return 0; if (small(a, b)) return Math.floor(a / b); return nat(BigInt(a) / BigInt(b)); }
function lean_nat_mod(a, b) { if (b === 0) return a; if (small(a, b)) return a % b; return nat(BigInt(a) % BigInt(b)); }
function lean_nat_pow(a, b) { return nat(BigInt(a) ** BigInt(b)); }
function lean_nat_dec_eq(a, b) { return a === b ? 1 : 0; }
function lean_nat_dec_le(a, b) { return a <= b ? 1 : 0; }
function lean_nat_dec_lt(a, b) { return a < b ? 1 : 0; }

function lean_uint32_dec_eq(a, b) { return a === b ? 1 : 0; }
function lean_uint32_dec_le(a, b) { return a <= b ? 1 : 0; }
function lean_uint32_of_nat(n) { return typeof n === 'number' ? n % 4294967296 : Number(n % 4294967296n); }
function lean_uint32_of_nat_mk(n) { return n; }
function lean_uint32_to_nat(n) { return n; }
function lean_uint8_dec_eq(a, b) { return a === b ? 1 : 0; }
function lean_usize_of_nat(n) { return lean_uint32_of_nat(n); }
function lean_string_of_usize(n) { return String(n); }
function lean_system_platform_nbits() { return 32; }
function lean_obj_tag_nat(_, x) { return tag(x); }
function lean_panic_fn_borrowed(_, d, m) { throw new Error('panic: ' + m); }

// The bytes of the strings last looked into.
const enc = new TextEncoder(), dec = new TextDecoder('utf-8', { ignoreBOM: true });
let kept = [];
function bytes(s) {
  for (const k of kept) if (k.s === s) return k.b;
  const b = enc.encode(s);
  kept = [{ s, b }, ...kept.slice(0, 3)];
  return b;
}
function lean_string_utf8_byte_size(s) { return bytes(s).length; }
function lean_string_utf8_get_fast(s, i, p) {
  const b = bytes(s), c = b[i];
  if (c < 0x80) return c;
  if (c < 0xe0) return (c & 0x1f) << 6 | b[i + 1] & 0x3f;
  if (c < 0xf0) return (c & 0x0f) << 12 | (b[i + 1] & 0x3f) << 6 | b[i + 2] & 0x3f;
  return (c & 0x07) << 18 | (b[i + 1] & 0x3f) << 12 | (b[i + 2] & 0x3f) << 6 | b[i + 3] & 0x3f;
}
function lean_string_utf8_next_fast(s, i, p) { const c = bytes(s)[i]; return i + (c < 0x80 ? 1 : c < 0xe0 ? 2 : c < 0xf0 ? 3 : 4); }
function lean_string_utf8_extract_fast(s, b, e) { return b >= e ? '' : dec.decode(bytes(s).subarray(b, e)); }
function lean_string_append(a, b) { return a + b; }
function lean_string_push(s, c) { return s + String.fromCodePoint(c); }
function lean_string_mk(l) { let s = ''; while (typeof l !== 'number') { s += String.fromCodePoint(l[1]); l = l[2]; } return s; }
function lean_string_dec_eq(a, b) { return a === b ? 1 : 0; }


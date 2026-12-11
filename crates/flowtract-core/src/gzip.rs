//! gzip (RFC 1952) with DEFLATE (RFC 1951), compression only, and Base64.
//!
//! The data of a catalog is embedded compressed in the single page; the browser expands
//! a part with its own decompression when the part is needed. The output depends on the
//! input only: no time, no file name, no operating system in the header. That the
//! output expands to the input again is not proved here; `scripts/check_catalog.py`
//! expands every part with an independent implementation and compares.

const LEN_BASE: [u16; 29] = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA: [u8; 29] = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE: [u16; 30] = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA: [u8; 30] = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CL_ORDER: [usize; 19] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

const WINDOW: usize = 32768;
const MAX_LEN: usize = 258;
const CHAIN: usize = 96;
const BLOCK: usize = 1 << 16;
const MATCH: u32 = 1 << 31;

struct Bits {
    out: Vec<u8>,
    acc: u64,
    n: u32,
}

impl Bits {
    /// The low `n` bits of `v`, least significant first.
    fn put(&mut self, v: u32, n: u32) {
        self.acc |= (v as u64) << self.n;
        self.n += n;
        while self.n >= 8 {
            self.out.push(self.acc as u8);
            self.acc >>= 8;
            self.n -= 8;
        }
    }
    fn finish(&mut self) {
        if self.n > 0 {
            self.out.push(self.acc as u8);
            self.acc = 0;
            self.n = 0;
        }
    }
}

/// Literals and matches of the input: a byte, or `MATCH | (length - 3) << 16 | (distance - 1)`.
fn tokens(d: &[u8]) -> Vec<u32> {
    const HB: u32 = 15;
    const NONE: u32 = u32::MAX;
    let n = d.len();
    let mut head = vec![NONE; 1 << HB];
    let mut prev = vec![NONE; n];
    let hash = |i: usize| (((d[i] as u32) << 16 | (d[i + 1] as u32) << 8 | d[i + 2] as u32).wrapping_mul(0x9E37_79B1) >> (32 - HB)) as usize;
    let mut out = Vec::with_capacity(n / 2);
    let mut i = 0;
    while i < n {
        let mut best = 0usize;
        let mut dist = 0usize;
        if i + 3 <= n {
            let limit = MAX_LEN.min(n - i);
            let mut c = head[hash(i)];
            let mut steps = 0;
            while c != NONE && steps < CHAIN {
                let c0 = c as usize;
                if i - c0 > WINDOW {
                    break;
                }
                if best == 0 || d[c0 + best] == d[i + best] {
                    let mut l = 0;
                    while l < limit && d[c0 + l] == d[i + l] {
                        l += 1;
                    }
                    if l > best {
                        best = l;
                        dist = i - c0;
                        if l == limit {
                            break;
                        }
                    }
                }
                c = prev[c0];
                steps += 1;
            }
        }
        let take = if best >= 4 || (best == 3 && dist <= 4096) { best } else { 1 };
        if take == 1 {
            out.push(d[i] as u32);
        } else {
            out.push(MATCH | ((take - 3) as u32) << 16 | (dist - 1) as u32);
        }
        for j in i..i + take {
            if j + 3 <= n {
                let h = hash(j);
                prev[j] = head[h];
                head[h] = j as u32;
            }
        }
        i += take;
    }
    out
}

/// Lengths of a complete prefix code for the symbols, none longer than `limit`.
fn lengths(freq: &[u32], limit: u8) -> Vec<u8> {
    let mut f: Vec<u32> = freq.to_vec();
    // a code needs two symbols to be complete
    let mut used = f.iter().filter(|x| **x > 0).count();
    let mut k = 0;
    while used < 2 {
        if f[k] == 0 {
            f[k] = 1;
            used += 1;
        }
        k += 1;
    }
    loop {
        // nodes: (weight, left, right); leaves first
        let mut nodes: Vec<(u64, usize, usize)> = Vec::new();
        let mut leaf: Vec<usize> = Vec::new();
        for (s, w) in f.iter().enumerate() {
            if *w > 0 {
                leaf.push(s);
                nodes.push((*w as u64, usize::MAX, usize::MAX));
            }
        }
        let mut live: Vec<usize> = (0..nodes.len()).collect();
        while live.len() > 1 {
            // the two smallest by (weight, index): the same input gives the same tree
            live.sort_by(|a, b| (nodes[*b].0, *b).cmp(&(nodes[*a].0, *a)));
            let a = live.pop().unwrap();
            let b = live.pop().unwrap();
            nodes.push((nodes[a].0 + nodes[b].0, a, b));
            live.push(nodes.len() - 1);
        }
        let mut depth = vec![0u32; nodes.len()];
        for i in (0..nodes.len()).rev() {
            let (_, l, r) = nodes[i];
            if l != usize::MAX {
                depth[l] = depth[i] + 1;
                depth[r] = depth[i] + 1;
            }
        }
        if leaf.iter().enumerate().all(|(i, _)| depth[i] <= limit as u32) {
            let mut out = vec![0u8; f.len()];
            for (i, s) in leaf.iter().enumerate() {
                out[*s] = depth[i] as u8;
            }
            return out;
        }
        // flatter weights give a flatter tree
        for w in f.iter_mut() {
            if *w > 0 {
                *w = (*w + 1) / 2;
            }
        }
    }
}

/// The canonical codes of the lengths, each already reversed for writing.
fn codes(len: &[u8]) -> Vec<u32> {
    let mut count = [0u32; 16];
    for l in len {
        count[*l as usize] += 1;
    }
    count[0] = 0;
    let mut next = [0u32; 16];
    let mut code = 0;
    for b in 1..16 {
        code = (code + count[b - 1]) << 1;
        next[b] = code;
    }
    len.iter()
        .map(|l| {
            if *l == 0 {
                return 0;
            }
            let c = next[*l as usize];
            next[*l as usize] += 1;
            let mut r = 0;
            for i in 0..*l {
                r |= ((c >> i) & 1) << (*l - 1 - i);
            }
            r
        })
        .collect()
}

fn len_symbol(len: usize) -> usize {
    let mut s = 28;
    while LEN_BASE[s] as usize > len {
        s -= 1;
    }
    s
}

fn dist_symbol(dist: usize) -> usize {
    let mut s = 29;
    while DIST_BASE[s] as usize > dist {
        s -= 1;
    }
    s
}

fn block(w: &mut Bits, toks: &[u32], last: bool) {
    let mut lf = vec![0u32; 286];
    let mut df = vec![0u32; 30];
    for t in toks {
        if t & MATCH == 0 {
            lf[*t as usize] += 1;
        } else {
            lf[257 + len_symbol(((t >> 16) & 0xFF) as usize + 3)] += 1;
            df[dist_symbol((t & 0xFFFF) as usize + 1)] += 1;
        }
    }
    lf[256] += 1;
    let ll = lengths(&lf, 15);
    let dl = lengths(&df, 15);
    let nl = (257..=286).rev().find(|n| ll[n - 1] != 0).unwrap_or(257);
    let nd = (1..=30).rev().find(|n| dl[n - 1] != 0).unwrap_or(1);
    let all: Vec<u8> = ll[..nl].iter().chain(dl[..nd].iter()).copied().collect();
    // run-length coding of the code lengths: (symbol, extra bits, their number)
    let mut rle: Vec<(usize, u32, u32)> = Vec::new();
    let mut i = 0;
    while i < all.len() {
        let v = all[i];
        let mut run = 1;
        while i + run < all.len() && all[i + run] == v {
            run += 1;
        }
        i += run;
        if v == 0 {
            while run >= 11 {
                let r = run.min(138);
                rle.push((18, (r - 11) as u32, 7));
                run -= r;
            }
            if run >= 3 {
                rle.push((17, (run - 3) as u32, 3));
                run = 0;
            }
        } else {
            rle.push((v as usize, 0, 0));
            run -= 1;
            while run >= 3 {
                let r = run.min(6);
                rle.push((16, (r - 3) as u32, 2));
                run -= r;
            }
        }
        for _ in 0..run {
            rle.push((v as usize, 0, 0));
        }
    }
    let mut cf = vec![0u32; 19];
    for (s, _, _) in &rle {
        cf[*s] += 1;
    }
    let cl = lengths(&cf, 7);
    let cc = codes(&cl);
    let nc = (4..=19).rev().find(|n| cl[CL_ORDER[n - 1]] != 0).unwrap_or(4);
    w.put(last as u32, 1);
    w.put(2, 2);
    w.put((nl - 257) as u32, 5);
    w.put((nd - 1) as u32, 5);
    w.put((nc - 4) as u32, 4);
    for k in CL_ORDER.iter().take(nc) {
        w.put(cl[*k] as u32, 3);
    }
    for (s, extra, bits) in &rle {
        w.put(cc[*s], cl[*s] as u32);
        if *bits > 0 {
            w.put(*extra, *bits);
        }
    }
    let lc = codes(&ll);
    let dc = codes(&dl);
    for t in toks {
        if t & MATCH == 0 {
            w.put(lc[*t as usize], ll[*t as usize] as u32);
        } else {
            let len = ((t >> 16) & 0xFF) as usize + 3;
            let dist = (t & 0xFFFF) as usize + 1;
            let ls = len_symbol(len);
            w.put(lc[257 + ls], ll[257 + ls] as u32);
            w.put((len - LEN_BASE[ls] as usize) as u32, LEN_EXTRA[ls] as u32);
            let ds = dist_symbol(dist);
            w.put(dc[ds], dl[ds] as u32);
            w.put((dist - DIST_BASE[ds] as usize) as u32, DIST_EXTRA[ds] as u32);
        }
    }
    w.put(lc[256], ll[256] as u32);
}

fn crc32(d: &[u8]) -> u32 {
    let mut table = [0u32; 256];
    for (i, t) in table.iter_mut().enumerate() {
        let mut c = i as u32;
        for _ in 0..8 {
            c = if c & 1 != 0 { 0xEDB8_8320 ^ (c >> 1) } else { c >> 1 };
        }
        *t = c;
    }
    let mut c = !0u32;
    for b in d {
        c = table[((c ^ *b as u32) & 0xFF) as usize] ^ (c >> 8);
    }
    !c
}

/// The gzip stream of the data.
pub fn gzip(d: &[u8]) -> Vec<u8> {
    // no time, no flags, unknown operating system
    let mut w = Bits { out: vec![0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 255], acc: 0, n: 0 };
    let toks = tokens(d);
    let mut chunks: Vec<&[u32]> = toks.chunks(BLOCK).collect();
    if chunks.is_empty() {
        chunks.push(&[]);
    }
    let n = chunks.len();
    for (i, c) in chunks.iter().enumerate() {
        block(&mut w, c, i + 1 == n);
    }
    w.finish();
    let mut out = w.out;
    out.extend_from_slice(&crc32(d).to_le_bytes());
    out.extend_from_slice(&(d.len() as u32).to_le_bytes());
    out
}

pub fn base64(d: &[u8]) -> String {
    const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(d.len().div_ceil(3) * 4);
    for c in d.chunks(3) {
        let v = (c[0] as u32) << 16 | (*c.get(1).unwrap_or(&0) as u32) << 8 | *c.get(2).unwrap_or(&0) as u32;
        out.push(T[(v >> 18) as usize] as char);
        out.push(T[((v >> 12) & 63) as usize] as char);
        out.push(if c.len() > 1 { T[((v >> 6) & 63) as usize] as char } else { '=' });
        out.push(if c.len() > 2 { T[(v & 63) as usize] as char } else { '=' });
    }
    out
}

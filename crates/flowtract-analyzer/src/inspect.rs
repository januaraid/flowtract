//! Facts read from bytes, without the WebAssembly runtime: how many imports a WebAssembly binary declares,
//! and what the compiler recorded in compiled code about how it was compiled.
//!
//! This one file is part of both the build script of the crate (`build.rs`, which refuses a module with an
//! import and compiled code whose record is not the expected one, so that such a build fails) and the crate
//! itself (which reads the record of the embedded code again before it hands the code to the runtime, and
//! reports what it read).
//!
//! The record: compiled code of the pinned runtime is an ELF file with a section `.wasmtime.engine`, which
//! holds a version byte (0), a length byte, a version text of that length, and a structure in the encoding
//! `postcard` whose first three fields are the target triple, the settings of the compiler that are shared by
//! all architectures and its settings for the one architecture (`wasmtime::engine::serialization::Metadata`
//! of the pinned version; this reader follows that one layout and refuses what it cannot read). The record is
//! written by the compiler; reading it shows what the compiler says it did, not what the machine code does.

/// Unsigned LEB128 of at most 32 bits.
fn leb32(bytes: &[u8], at: &mut usize) -> Option<u32> {
    let mut value = 0u32;
    for shift in (0..35).step_by(7) {
        let b = *bytes.get(*at)?;
        *at += 1;
        if shift == 28 && b > 0x0f {
            return None;
        }
        value |= u32::from(b & 0x7f) << shift;
        if b & 0x80 == 0 {
            return Some(value);
        }
    }
    None
}

/// The number of imports a WebAssembly binary declares, read from its section headers (no compilation).
/// `None`: not a WebAssembly binary of version 1 whose sections can be walked.
#[cfg_attr(not(feature = "compile"), allow(dead_code))]
pub fn declared_imports(bytes: &[u8]) -> Option<u32> {
    if bytes.get(..8)? != b"\0asm\x01\0\0\0" {
        return None;
    }
    let (mut at, mut imports) = (8usize, 0u32);
    while at < bytes.len() {
        let id = bytes[at];
        at += 1;
        let size = leb32(bytes, &mut at)? as usize;
        let end = at.checked_add(size).filter(|e| *e <= bytes.len())?;
        if id == 2 {
            let mut inner = at;
            imports = imports.checked_add(leb32(&bytes[..end], &mut inner)?)?;
        }
        at = end;
    }
    Some(imports)
}

/// The value of one setting of the compiler.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Setting {
    Name(String),
    Number(u8),
    Bool(bool),
}

/// What the compiler recorded in compiled code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Record {
    /// The version text. The pinned runtime writes its **major** version only (`51` for 51.0.1), and that
    /// text is all it compares when code is loaded.
    pub runtime_version: String,
    /// The target triple, in the spelling of the compiler.
    pub target: String,
    /// The settings shared by all architectures (`enable_nan_canonicalization` among them).
    pub shared: Vec<(String, Setting)>,
    /// The settings of the one architecture: the optional CPU features the code may use (`has_…`) and, on
    /// AArch64, `sign_return_address`, `sign_return_address_all`, `sign_return_address_with_bkey`, `use_bti`.
    pub architecture: Vec<(String, Setting)>,
}

impl Record {
    /// Whether the code was compiled with NaN canonicalization, if the record says.
    pub fn nan_canonicalization(&self) -> Option<bool> {
        self.shared.iter().find(|(name, _)| name == "enable_nan_canonicalization").and_then(|(_, v)| match v {
            Setting::Bool(b) => Some(*b),
            _ => None,
        })
    }

    /// The settings of the architecture that are not "off", by name (with the value, if it is not "on").
    /// Empty: the code uses the base instruction set of the architecture and nothing else.
    pub fn cpu_features(&self) -> Vec<String> {
        self.architecture
            .iter()
            .filter_map(|(name, value)| match value {
                Setting::Bool(false) => None,
                Setting::Bool(true) => Some(name.clone()),
                Setting::Name(v) => Some(format!("{}={}", name, v)),
                Setting::Number(v) => Some(format!("{}={}", name, v)),
            })
            .collect()
    }
}

fn u16_at(bytes: &[u8], at: usize) -> Option<usize> {
    Some(u16::from_le_bytes(bytes.get(at..at.checked_add(2)?)?.try_into().ok()?) as usize)
}

fn u32_at(bytes: &[u8], at: usize) -> Option<usize> {
    usize::try_from(u32::from_le_bytes(bytes.get(at..at.checked_add(4)?)?.try_into().ok()?)).ok()
}

fn u64_at(bytes: &[u8], at: usize) -> Option<usize> {
    usize::try_from(u64::from_le_bytes(bytes.get(at..at.checked_add(8)?)?.try_into().ok()?)).ok()
}

/// The content of the section `name` of a little-endian ELF64 file.
fn elf_section<'a>(file: &'a [u8], name: &[u8]) -> Option<&'a [u8]> {
    // magic, 64 bit, little endian
    if file.get(..6)? != b"\x7fELF\x02\x01" {
        return None;
    }
    let (table, entry, count, names) = (u64_at(file, 0x28)?, u16_at(file, 0x3a)?, u16_at(file, 0x3c)?, u16_at(file, 0x3e)?);
    if entry < 0x40 || names >= count {
        return None;
    }
    let content = |index: usize| -> Option<&'a [u8]> {
        let header = table.checked_add(index.checked_mul(entry)?)?;
        let (offset, size) = (u64_at(file, header.checked_add(0x18)?)?, u64_at(file, header.checked_add(0x20)?)?);
        file.get(offset..offset.checked_add(size)?)
    };
    let strings = content(names)?;
    let mut found = None;
    for index in 0..count {
        let header = table.checked_add(index.checked_mul(entry)?)?;
        let at = u32_at(file, header)?;
        let rest = strings.get(at..)?;
        if &rest[..rest.iter().position(|b| *b == 0)?] == name {
            // exactly one section of that name
            if found.is_some() {
                return None;
            }
            found = Some(content(index)?);
        }
    }
    found
}

fn text(bytes: &[u8], at: &mut usize) -> Option<String> {
    let size = leb32(bytes, at)? as usize;
    let end = at.checked_add(size)?;
    let s = std::str::from_utf8(bytes.get(*at..end)?).ok()?.to_string();
    *at = end;
    Some(s)
}

fn settings(bytes: &[u8], at: &mut usize) -> Option<Vec<(String, Setting)>> {
    let count = leb32(bytes, at)?;
    let mut list = Vec::new();
    for _ in 0..count {
        let name = text(bytes, at)?;
        let value = match leb32(bytes, at)? {
            0 => Setting::Name(text(bytes, at)?),
            kind @ (1 | 2) => {
                let b = *bytes.get(*at)?;
                *at += 1;
                match (kind, b) {
                    (1, n) => Setting::Number(n),
                    (_, 0) => Setting::Bool(false),
                    (_, 1) => Setting::Bool(true),
                    _ => return None,
                }
            }
            _ => return None,
        };
        list.push((name, value));
    }
    Some(list)
}

/// The record of the compiler in compiled code, or `None` if the bytes are not compiled code in the layout of
/// the pinned runtime.
pub fn record(code: &[u8]) -> Option<Record> {
    let section = elf_section(code, b".wasmtime.engine")?;
    let (&layout, rest) = section.split_first()?;
    let (&size, rest) = rest.split_first()?;
    if layout != 0 {
        return None;
    }
    let runtime_version = std::str::from_utf8(rest.get(..size as usize)?).ok()?.to_string();
    let (rest, mut at) = (&rest[size as usize..], 0);
    let target = text(rest, &mut at)?;
    let shared = settings(rest, &mut at)?;
    let architecture = settings(rest, &mut at)?;
    Some(Record { runtime_version, target, shared, architecture })
}

/// Why compiled code with this record is not code the product runs, if it is not: it must have been compiled
/// by a runtime of the major version of `runtime_version` (the full pinned version; the record holds the
/// major version only), with NaN canonicalization as `nan_canonicalization` says, and with every setting of
/// the architecture off.
pub fn fault(record: &Record, runtime_version: &str, nan_canonicalization: bool) -> Option<String> {
    let major = runtime_version.split('.').next().unwrap_or("");
    if record.runtime_version != major {
        return Some(format!("it records the runtime version {:?}, and the major version of the pinned runtime {} is {:?}", record.runtime_version, runtime_version, major));
    }
    if record.nan_canonicalization() != Some(nan_canonicalization) {
        return Some(format!("it records NaN canonicalization as {:?}, expected {}", record.nan_canonicalization(), nan_canonicalization));
    }
    let features = record.cpu_features();
    if !features.is_empty() {
        return Some(format!("it was compiled with settings of the architecture that are not off: {}", features.join(", ")));
    }
    if record.architecture.is_empty() {
        return Some("it records no setting of the architecture at all".into());
    }
    None
}

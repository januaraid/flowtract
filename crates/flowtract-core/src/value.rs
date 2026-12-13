//! JSON as a value: read strictly, written in one fixed form.
//!
//! Reading is strict: the text is one JSON value of RFC 8259 and nothing else. A member
//! name that occurs twice in one object is an error (it is never resolved first-wins or
//! last-wins), a number has the grammar of the RFC and keeps its text, a string has no raw
//! control character and no lone surrogate. The input is a `str`: text that is not UTF-8
//! is refused by the caller before it gets here.
//!
//! The writer never emits `<`, `>`, `&`, U+2028 or U+2029 as such (they are written as
//! `\uXXXX`), so that a written value can stand inside an HTML `script` element of data
//! without being able to end it. Object members keep the order they were read in.

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    /// A number, as its text.
    Num(String),
    Str(String),
    Arr(Vec<Value>),
    Obj(Vec<(String, Value)>),
}

pub type Res<T> = Result<T, String>;

const MAX_DEPTH: usize = 2000;

struct P<'a> {
    s: &'a [u8],
    i: usize,
}

impl<'a> P<'a> {
    fn err<T>(&self, what: &str) -> Res<T> {
        Err(format!("JSON: {} at byte {}", what, self.i))
    }
    fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\n' | b'\r' | b'\t') {
            self.i += 1;
        }
    }
    fn digits(&mut self) {
        while matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
            self.i += 1;
        }
    }
    fn word(&mut self, w: &str) -> bool {
        if self.s[self.i..].starts_with(w.as_bytes()) {
            self.i += w.len();
            true
        } else {
            false
        }
    }
    fn hex4(&mut self) -> Res<u32> {
        if self.i + 4 > self.s.len() {
            return self.err("incomplete escape");
        }
        let t = std::str::from_utf8(&self.s[self.i..self.i + 4]).map_err(|_| "JSON: bad escape".to_string())?;
        let v = u32::from_str_radix(t, 16).map_err(|_| format!("JSON: bad escape at byte {}", self.i))?;
        self.i += 4;
        Ok(v)
    }
    fn string(&mut self) -> Res<String> {
        self.i += 1;
        let mut out: Vec<u8> = Vec::new();
        loop {
            let Some(&c) = self.s.get(self.i) else { return self.err("unterminated string") };
            self.i += 1;
            match c {
                b'"' => break,
                b'\\' => {
                    let Some(&e) = self.s.get(self.i) else { return self.err("unterminated string") };
                    self.i += 1;
                    let ch = match e {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let hi = self.hex4()?;
                            let cp = if (0xD800..0xDC00).contains(&hi) {
                                if !self.word("\\u") {
                                    return self.err("lone surrogate");
                                }
                                let lo = self.hex4()?;
                                if !(0xDC00..0xE000).contains(&lo) {
                                    return self.err("lone surrogate");
                                }
                                0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                            } else {
                                hi
                            };
                            match char::from_u32(cp) {
                                Some(ch) => ch,
                                None => return self.err("lone surrogate"),
                            }
                        }
                        _ => return self.err("unknown escape"),
                    };
                    let mut b = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut b).as_bytes());
                }
                c if c < 0x20 => return self.err("control character in a string"),
                c => out.push(c),
            }
        }
        String::from_utf8(out).map_err(|_| "JSON: string is not UTF-8".to_string())
    }
    fn value(&mut self, depth: usize) -> Res<Value> {
        if depth > MAX_DEPTH {
            return self.err("nested too deeply");
        }
        self.ws();
        let Some(&c) = self.s.get(self.i) else { return self.err("unexpected end") };
        match c {
            b'n' if self.word("null") => Ok(Value::Null),
            b't' if self.word("true") => Ok(Value::Bool(true)),
            b'f' if self.word("false") => Ok(Value::Bool(false)),
            b'"' => Ok(Value::Str(self.string()?)),
            b'[' => {
                self.i += 1;
                let mut xs = Vec::new();
                self.ws();
                if self.s.get(self.i) == Some(&b']') {
                    self.i += 1;
                    return Ok(Value::Arr(xs));
                }
                loop {
                    xs.push(self.value(depth + 1)?);
                    self.ws();
                    match self.s.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b']') => {
                            self.i += 1;
                            return Ok(Value::Arr(xs));
                        }
                        _ => return self.err("expected ',' or ']'"),
                    }
                }
            }
            b'{' => {
                self.i += 1;
                let mut xs: Vec<(String, Value)> = Vec::new();
                self.ws();
                if self.s.get(self.i) == Some(&b'}') {
                    self.i += 1;
                    return Ok(Value::Obj(xs));
                }
                loop {
                    self.ws();
                    if self.s.get(self.i) != Some(&b'"') {
                        return self.err("expected a member name");
                    }
                    let k = self.string()?;
                    self.ws();
                    if self.s.get(self.i) != Some(&b':') {
                        return self.err("expected ':'");
                    }
                    self.i += 1;
                    let v = self.value(depth + 1)?;
                    xs.push((k, v));
                    self.ws();
                    match self.s.get(self.i) {
                        Some(b',') => self.i += 1,
                        Some(b'}') => {
                            self.i += 1;
                            // a name given twice is refused, never resolved to one of the two
                            let mut names: Vec<&str> = xs.iter().map(|(k, _)| k.as_str()).collect();
                            names.sort_unstable();
                            if let Some(w) = names.windows(2).find(|w| w[0] == w[1]) {
                                let mut shown = String::new();
                                write_str(&mut shown, w[0]);
                                return Err(format!("JSON: member name {} occurs twice in the object ending at byte {}", shown, self.i));
                            }
                            return Ok(Value::Obj(xs));
                        }
                        _ => return self.err("expected ',' or '}'"),
                    }
                }
            }
            b'-' | b'0'..=b'9' => {
                // -? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?
                let start = self.i;
                if self.s[self.i] == b'-' {
                    self.i += 1;
                }
                match self.s.get(self.i) {
                    Some(b'0') => self.i += 1,
                    Some(b'1'..=b'9') => self.digits(),
                    _ => return self.err("bad number"),
                }
                if self.s.get(self.i) == Some(&b'.') {
                    self.i += 1;
                    if !matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                        return self.err("bad number");
                    }
                    self.digits();
                }
                if matches!(self.s.get(self.i), Some(b'e' | b'E')) {
                    self.i += 1;
                    if matches!(self.s.get(self.i), Some(b'+' | b'-')) {
                        self.i += 1;
                    }
                    if !matches!(self.s.get(self.i), Some(b'0'..=b'9')) {
                        return self.err("bad number");
                    }
                    let exponent = self.i;
                    self.digits();
                    // The reader cannot represent a number with a huge exponent. Such a
                    // file is refused here, as unusable input, and not left to fail there.
                    // The digits are counted as written (leading zeros included), so this is
                    // a limit of this reader: such a number can be valid JSON.
                    if self.i - exponent > 4 {
                        return self.err("a number whose exponent is written with five or more digits is not read (a limit of this reader, not of JSON)");
                    }
                }
                if matches!(self.s.get(self.i), Some(b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-')) {
                    return self.err("bad number");
                }
                Ok(Value::Num(std::str::from_utf8(&self.s[start..self.i]).unwrap().to_string()))
            }
            _ => self.err("unexpected character"),
        }
    }
}

pub fn parse(text: &str) -> Res<Value> {
    let mut p = P { s: text.as_bytes(), i: 0 };
    let v = p.value(0)?;
    p.ws();
    if p.i != p.s.len() {
        return p.err("unexpected text after the value");
    }
    Ok(v)
}

pub fn write_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '<' | '>' | '&' | '\u{2028}' | '\u{2029}' => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

impl Value {
    pub fn write(&self, out: &mut String) {
        match self {
            Value::Null => out.push_str("null"),
            Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Value::Num(n) => out.push_str(n),
            Value::Str(s) => write_str(out, s),
            Value::Arr(xs) => {
                out.push('[');
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    x.write(out);
                }
                out.push(']');
            }
            Value::Obj(xs) => {
                out.push('{');
                for (i, (k, v)) in xs.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_str(out, k);
                    out.push(':');
                    v.write(out);
                }
                out.push('}');
            }
        }
    }
    pub fn text(&self) -> String {
        let mut s = String::new();
        self.write(&mut s);
        s
    }
    pub fn get(&self, key: &str) -> Option<&Value> {
        match self {
            Value::Obj(xs) => xs.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn take(&mut self, key: &str) -> Option<Value> {
        match self {
            Value::Obj(xs) => xs.iter().position(|(k, _)| k == key).map(|i| xs.remove(i).1),
            _ => None,
        }
    }
    pub fn str(&self) -> Option<&str> {
        match self {
            Value::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn arr(&self) -> &[Value] {
        match self {
            Value::Arr(xs) => xs,
            _ => &[],
        }
    }
    pub fn is_null(&self) -> bool {
        matches!(self, Value::Null)
    }
    pub fn s(x: &str) -> Value {
        Value::Str(x.to_string())
    }
    pub fn n(x: usize) -> Value {
        Value::Num(x.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn written_text_cannot_end_a_script_element() {
        // the trust boundary of embedding data in a page
        let v = parse(r#"{"a":"</script><!--\u2028&","b":[1,-2.5e3,true,null,"\ud83d\ude00"]}"#).unwrap();
        let t = v.text();
        assert!(!t.contains('<') && !t.contains('>') && !t.contains('&') && !t.contains('\u{2028}'));
        assert_eq!(parse(&t).unwrap(), v);
        assert!(parse("{\"a\":1} x").is_err());
        assert!(parse("\"\\ud800\"").is_err());
    }

    #[test]
    fn reading_is_strict() {
        // the trust boundary of reading files that Flowtract did not write
        for bad in [
            r#"{"a":1,"b":2,"a":3}"#,
            r#"{"x":{"a":1,"a":1}}"#,
            r#"{"a":1,"\u0061":2}"#,
            "1e99999", "1E-00000", "01", "1.", "-", "1e", "+1", ".5", "1.e3", "0x10", "--1", "1-2",
            "\u{feff}{}", "{} {}", "", "[1,]", "{\"a\":1,}", "'a'", "NaN", "\"a\nb\"",
        ] {
            assert!(parse(bad).is_err(), "accepted: {}", bad);
        }
        let v = parse(r#"{"a":[0,-0,1.50,1e5,-2.5E-3,1e+9999,12345678901234567890123],"b":{"a":1}}"#).unwrap();
        // numbers keep their text
        assert_eq!(v.text(), r#"{"a":[0,-0,1.50,1e5,-2.5E-3,1e+9999,12345678901234567890123],"b":{"a":1}}"#);
    }
}

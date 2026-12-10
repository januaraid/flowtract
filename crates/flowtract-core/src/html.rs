//! Placing text into HTML.
//!
//! `escape` is the implementation of `Flowtract.Html.escape` of the formal
//! specification (obligation OBL-HTML-001, open). Every text that does not come from
//! this program — names, documentation, source text, messages — reaches the output
//! through it, into element content or a quoted attribute value, and nowhere else
//! (`Flowtract.Html.place`).

pub fn escape_into(out: &mut String, s: &str) {
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
}

pub fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    escape_into(&mut out, s);
    out
}

/// A text as an identifier of the document or a file name: letters, digits, `.`, `-`
/// and `_` stay (an `_` is doubled), everything else becomes `_` and its code. Different
/// texts give different identifiers.
pub fn ident(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        if c.is_ascii_alphanumeric() || c == '.' || c == '-' {
            out.push(c);
        } else if c == '_' {
            out.push_str("__");
        } else {
            out.push_str(&format!("_{:x}_", c as u32));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escape_is_the_specified_one() {
        assert_eq!(escape("a<b>&\"c'"), "a&lt;b&gt;&amp;&quot;c&#39;");
    }

    #[test]
    fn ident_keeps_texts_apart() {
        assert_ne!(ident("a_b"), ident("a b"));
        assert_ne!(ident("a/b"), ident("a_2f_b"));
    }
}

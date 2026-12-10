//! Documentation comments as safe Markdown.
//!
//! A small subset: paragraphs, headings, lists, code blocks, code spans, emphasis.
//! Raw HTML is shown as text. A link is shown as its text and its address, not as a
//! link; an image is not loaded. Nothing in the result makes the browser load or run
//! anything, and every character of the comment reaches the page through `escape`.

use crate::html::escape_into;

/// `link(code)`: the address of a declaration a code span names, if it names one.
pub fn render(text: &str, link: &dyn Fn(&str) -> Option<String>) -> String {
    let mut out = String::new();
    let mut para: Vec<&str> = Vec::new();
    let mut list: Option<&'static str> = None;
    let mut item_open = false;
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;

    fn flush_para(out: &mut String, para: &mut Vec<&str>, link: &dyn Fn(&str) -> Option<String>) {
        if !para.is_empty() {
            out.push_str("<p>");
            inline(out, &para.join("\n"), link);
            out.push_str("</p>");
            para.clear();
        }
    }
    fn close_list(out: &mut String, list: &mut Option<&'static str>, item_open: &mut bool) {
        if let Some(tag) = list.take() {
            if *item_open {
                out.push_str("</li>");
                *item_open = false;
            }
            out.push_str("</");
            out.push_str(tag);
            out.push('>');
        }
    }

    while i < lines.len() {
        let line = lines[i];
        let t = line.trim_start();
        let indent = line.len() - t.len();
        if t.starts_with("```") {
            flush_para(&mut out, &mut para, link);
            close_list(&mut out, &mut list, &mut item_open);
            out.push_str("<pre class=\"code\">");
            i += 1;
            while i < lines.len() && !lines[i].trim_start().starts_with("```") {
                escape_into(&mut out, lines[i]);
                out.push('\n');
                i += 1;
            }
            out.push_str("</pre>");
            i += 1;
            continue;
        }
        if t.is_empty() {
            flush_para(&mut out, &mut para, link);
            if list.is_some() {
                // a blank line ends the list unless the next line continues it
                let next = lines.get(i + 1).map(|l| l.trim_start()).unwrap_or("");
                let cont = marker(next).is_some() || lines.get(i + 1).map_or(false, |l| l.starts_with("  ") && !next.is_empty());
                if !cont {
                    close_list(&mut out, &mut list, &mut item_open);
                }
            }
            i += 1;
            continue;
        }
        let hashes = t.chars().take_while(|c| *c == '#').count();
        if (1..=6).contains(&hashes) && t[hashes..].starts_with(' ') {
            flush_para(&mut out, &mut para, link);
            close_list(&mut out, &mut list, &mut item_open);
            let level = (hashes + 2).min(6);
            out.push_str(&format!("<h{} class=\"md\">", level));
            inline(&mut out, t[hashes..].trim(), link);
            out.push_str(&format!("</h{}>", level));
            i += 1;
            continue;
        }
        if let Some((tag, rest)) = marker(t) {
            flush_para(&mut out, &mut para, link);
            if list != Some(tag) {
                close_list(&mut out, &mut list, &mut item_open);
                out.push('<');
                out.push_str(tag);
                out.push('>');
                list = Some(tag);
            }
            if item_open {
                out.push_str("</li>");
            }
            out.push_str(if indent >= 2 { "<li class=\"sub\">" } else { "<li>" });
            item_open = true;
            inline(&mut out, rest, link);
            i += 1;
            continue;
        }
        if list.is_some() && indent >= 2 {
            out.push('\n');
            inline(&mut out, t, link);
            i += 1;
            continue;
        }
        close_list(&mut out, &mut list, &mut item_open);
        para.push(line.trim_end());
        i += 1;
    }
    flush_para(&mut out, &mut para, link);
    close_list(&mut out, &mut list, &mut item_open);
    out
}

/// A list marker at the start of a line: the kind of list and the rest of the line.
fn marker(t: &str) -> Option<(&'static str, &str)> {
    if let Some(rest) = t.strip_prefix("- ").or_else(|| t.strip_prefix("* ")).or_else(|| t.strip_prefix("+ ")) {
        return Some(("ul", rest));
    }
    let digits = t.chars().take_while(|c| c.is_ascii_digit()).count();
    if digits > 0 && digits <= 3 {
        if let Some(rest) = t[digits..].strip_prefix(". ") {
            return Some(("ol", rest));
        }
    }
    None
}

fn inline(out: &mut String, s: &str, link: &dyn Fn(&str) -> Option<String>) {
    let b: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut text = String::new();
    let flush = |out: &mut String, text: &mut String| {
        escape_into(out, text);
        text.clear();
    };
    while i < b.len() {
        let c = b[i];
        if c == '`' {
            let ticks = b[i..].iter().take_while(|c| **c == '`').count();
            let mut j = i + ticks;
            let mut close = None;
            while j < b.len() {
                if b[j] == '`' {
                    let n = b[j..].iter().take_while(|c| **c == '`').count();
                    if n == ticks {
                        close = Some(j);
                        break;
                    }
                    j += n;
                } else {
                    j += 1;
                }
            }
            if let Some(j) = close {
                flush(out, &mut text);
                let code: String = b[i + ticks..j].iter().collect();
                let code = code.trim();
                match link(code) {
                    Some(href) => {
                        out.push_str("<a class=\"code\" href=\"");
                        escape_into(out, &href);
                        out.push_str("\"><code>");
                        escape_into(out, code);
                        out.push_str("</code></a>");
                    }
                    None => {
                        out.push_str("<code>");
                        escape_into(out, code);
                        out.push_str("</code>");
                    }
                }
                i = j + ticks;
                continue;
            }
        }
        if c == '*' && b.get(i + 1) == Some(&'*') {
            if let Some(j) = find(&b, i + 2, &['*', '*']) {
                if j > i + 2 {
                    flush(out, &mut text);
                    out.push_str("<strong>");
                    let inner: String = b[i + 2..j].iter().collect();
                    inline(out, &inner, link);
                    out.push_str("</strong>");
                    i = j + 2;
                    continue;
                }
            }
        }
        if c == '*' && b.get(i + 1).map_or(false, |n| !n.is_whitespace() && *n != '*') {
            if let Some(j) = find(&b, i + 1, &['*']) {
                if !b[j - 1].is_whitespace() {
                    flush(out, &mut text);
                    out.push_str("<em>");
                    let inner: String = b[i + 1..j].iter().collect();
                    inline(out, &inner, link);
                    out.push_str("</em>");
                    i = j + 1;
                    continue;
                }
            }
        }
        if c == '[' || (c == '!' && b.get(i + 1) == Some(&'[')) {
            let start = if c == '!' { i + 2 } else { i + 1 };
            if let Some(j) = find(&b, start, &[']', '(']) {
                if let Some(k) = find(&b, j + 2, &[')']) {
                    // shown as text and address: not a link, nothing is loaded
                    let label: String = b[start..j].iter().collect();
                    let addr: String = b[j + 2..k].iter().collect();
                    if c == '!' {
                        text.push_str("[画像: ");
                        text.push_str(&label);
                        text.push_str("] (");
                    } else {
                        text.push_str(&label);
                        text.push_str(" (");
                    }
                    text.push_str(&addr);
                    text.push(')');
                    i = k + 1;
                    continue;
                }
            }
        }
        text.push(c);
        i += 1;
    }
    flush(out, &mut text);
}

fn find(b: &[char], from: usize, pat: &[char]) -> Option<usize> {
    if from > b.len() {
        return None;
    }
    (from..b.len().saturating_sub(pat.len() - 1)).find(|&j| b[j..j + pat.len()] == *pat)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The trust boundary of "safe": whatever the comment contains, no markup of its own
    /// reaches the page, and nothing is loaded.
    #[test]
    fn no_markup_from_the_comment() {
        let none = |_: &str| None;
        let h = render("<script>alert(1)</script> ![x](http://e/x.png) [a](javascript:alert(1)) <img src=x onerror=y>", &none);
        assert!(!h.contains("<script"));
        assert!(!h.contains("<img"));
        assert!(!h.contains("href"));
        assert!(h.contains("&lt;script&gt;"));
        let h = render("`a<b`\n\n```\n</pre><b>\n```\n- **x** *y*", &none);
        assert!(h.contains("<code>a&lt;b</code>"));
        assert!(h.contains("&lt;/pre&gt;&lt;b&gt;"));
        assert!(h.contains("<strong>x</strong>") && h.contains("<em>y</em>"));
    }
}

//! A site from the catalog data of projects: static files, and one self-contained page.
//!
//! Both are the same application and the same data; only the way the application gets a
//! part differs (a request relative to the page, or an element of the page). Every part
//! is read as JSON and written again by `value`, so that nothing in the data — whoever
//! made it — can end the element it is embedded in. Nothing is loaded from elsewhere:
//! the content-security policy of each page allows only what the page itself carries.

use crate::catalog::{hex, FORMAT};
use crate::sha256::{csp_hash, sha256};
use crate::value::{self, Res, Value};

pub const APP_JS: &str = include_str!("../assets/app.js");
pub const STYLE_CSS: &str = include_str!("../assets/style.css");

pub struct Project {
    /// The files of its catalog data: relative path and content, as read.
    pub files: Vec<(String, String)>,
}

pub struct Site {
    /// The static site: relative path and content.
    pub files: Vec<(String, String)>,
    /// The self-contained page.
    pub single: String,
    pub projects: usize,
}

fn valid_id(id: &str) -> bool {
    !id.is_empty() && id.len() <= 64 && id.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
}

fn valid_part(p: &str) -> bool {
    !p.is_empty() && p.split('/').all(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-') && s != "." && s != "..")
}

/// A project's data, checked: the format, the list of parts, and the digest of each part.
/// Gives its entry for the list of projects and its parts, rewritten.
fn checked(p: &Project) -> Res<(String, Value, Vec<(String, String)>)> {
    let find = |name: &str| p.files.iter().find(|(n, _)| n == name).map(|(_, c)| c.as_str());
    let cat_text = find("catalog.json").ok_or("catalog data: catalog.json is missing")?;
    let cat = value::parse(cat_text)?;
    if cat.get("format").and_then(Value::str) != Some(FORMAT) {
        return Err(format!("catalog data: not of the format {}", FORMAT));
    }
    let project = cat.get("project").ok_or("catalog data: project is missing")?;
    let id = project.get("id").and_then(Value::str).unwrap_or("").to_string();
    if !valid_id(&id) {
        return Err(format!("catalog data: project identifier {:?} is not of the form [a-z0-9-]+", id));
    }
    let mut out = Vec::new();
    for part in cat.get("parts").map(Value::arr).unwrap_or(&[]) {
        let a = part.arr();
        let (Some(path), Some(digest)) = (a.first().and_then(Value::str), a.get(1).and_then(Value::str)) else {
            return Err(format!("catalog data of {}: malformed list of parts", id));
        };
        if !valid_part(path) {
            return Err(format!("catalog data of {}: unexpected part name {:?}", id, path));
        }
        let text = find(path).ok_or_else(|| format!("catalog data of {}: part {} is missing", id, path))?;
        if hex(&sha256(text.as_bytes())) != digest {
            return Err(format!("catalog data of {}: part {} does not have the recorded digest", id, path));
        }
        out.push((path.to_string(), value::parse(text)?.text()));
    }
    out.push(("catalog.json".to_string(), cat.text()));
    let count = |k: &str| Value::n(cat.get(k).map(Value::arr).unwrap_or(&[]).len());
    let entry = Value::Obj(vec![
        ("id".into(), Value::Str(id.clone())),
        ("title".into(), project.get("title").cloned().unwrap_or(Value::Null)),
        ("about".into(), project.get("about").cloned().unwrap_or(Value::Null)),
        ("compared".into(), project.get("compared").cloned().unwrap_or(Value::Bool(false))),
        ("requirements".into(), project.get("requirements").cloned().unwrap_or_else(|| count("requirements"))),
        ("targets".into(), count("targets")),
        ("goals".into(), count("goals")),
        ("digest".into(), Value::Str(hex(&sha256(cat_text.as_bytes())))),
    ]);
    Ok((id, entry, out))
}

const SHELL: &str = "<div id=\"app\"><p>このページの表示には JavaScript が必要です。</p></div>";

pub fn assemble(projects: &[Project]) -> Res<Site> {
    let mut entries: Vec<Value> = Vec::new();
    let mut parts: Vec<(String, String)> = Vec::new();
    let mut ids: Vec<String> = Vec::new();
    for p in projects {
        let (id, entry, files) = checked(p)?;
        if ids.contains(&id) {
            return Err(format!("two projects have the identifier {}: a project is never chosen first-wins", id));
        }
        for (path, text) in files {
            parts.push((format!("projects/{}/{}", id, path), text));
        }
        ids.push(id);
        entries.push(entry);
    }
    // by identifier: the result does not depend on the order the projects were given in
    let mut order: Vec<usize> = (0..ids.len()).collect();
    order.sort_by(|a, b| ids[*a].cmp(&ids[*b]));
    let list = Value::Obj(vec![
        ("format".into(), Value::s("flowtract-projects-1")),
        ("projects".into(), Value::Arr(order.iter().map(|i| entries[*i].clone()).collect())),
    ])
    .text();
    parts.sort_by(|a, b| a.0.cmp(&b.0));
    parts.insert(0, ("projects.json".into(), list));

    let head = "<!DOCTYPE html>\n<html lang=\"ja\">\n<head>\n<meta charset=\"utf-8\">\n";
    let page = format!(
        "{}<meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'; script-src 'self'; style-src 'self'; connect-src 'self'; base-uri 'none'; form-action 'none'\">\n<meta name=\"referrer\" content=\"no-referrer\">\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n<title>Flowtract</title>\n<link rel=\"stylesheet\" href=\"assets/style.css\">\n</head>\n<body>\n{}\n<script src=\"assets/app.js\"></script>\n</body>\n</html>\n",
        head, SHELL
    );
    let mut files = vec![
        ("index.html".to_string(), page),
        ("assets/app.js".to_string(), APP_JS.to_string()),
        ("assets/style.css".to_string(), STYLE_CSS.to_string()),
    ];
    files.extend(parts.iter().cloned());

    // the script and the style must not be able to end their own elements
    if APP_JS.contains("</script") || STYLE_CSS.contains("</style") {
        return Err("the application cannot be embedded".into());
    }
    let mut single = format!(
        "{}<meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'; script-src {}; style-src {}; base-uri 'none'; form-action 'none'\">\n<meta name=\"referrer\" content=\"no-referrer\">\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n<title>Flowtract</title>\n<style>{}</style>\n</head>\n<body>\n{}\n",
        head,
        csp_hash(APP_JS),
        csp_hash(STYLE_CSS),
        STYLE_CSS,
        SHELL
    );
    for (path, text) in &parts {
        // `path` is made of checked identifiers and part names only
        single.push_str(&format!("<script type=\"application/json\" data-part=\"{}\">", path));
        single.push_str(text);
        single.push_str("</script>\n");
    }
    single.push_str("<script>");
    single.push_str(APP_JS);
    single.push_str("</script>\n</body>\n</html>\n");
    Ok(Site { files, single, projects: ids.len() })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_that_could_leave_the_site_are_refused() {
        assert!(valid_id("sales-2") && !valid_id("../x") && !valid_id("A") && !valid_id(""));
        assert!(valid_part("decl/3.json") && !valid_part("../x.json") && !valid_part("a//b") && !valid_part("a\"b"));
    }
}

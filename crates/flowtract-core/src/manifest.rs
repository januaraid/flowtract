//! `flowtract.toml`: which modules of a Lean project the catalog is about, and which
//! constants list its requirements. A strict reader of the small part of TOML used:
//! tables, arrays of tables, string values and arrays of strings.

#[derive(Debug, Clone, PartialEq)]
pub struct Index {
    /// A Lean constant whose value is a list of requirements.
    pub constant: String,
    /// The group its requirements are shown under.
    pub group: String,
    /// The heading of the group; the group name if absent.
    pub title: Option<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Manifest {
    /// Root modules: the catalog is about these and the modules below them.
    pub roots: Vec<String>,
    /// Directory of the compiled modules, relative to the manifest.
    pub lib: String,
    /// Directory of the sources, relative to the manifest.
    pub src: String,
    pub indexes: Vec<Index>,
    /// The name of the project, shown as the title of the catalog.
    pub title: Option<String>,
    /// What the project is, in the words of its author.
    pub about: Option<String>,
    /// A Lean constant whose value lists the verification targets, if they are described.
    pub targets: Option<String>,
    /// A Lean constant whose value lists the purposes and goals, if there are any.
    pub goals: Option<String>,
    /// A Lean constant whose value declares the schemas of the external input tables, if the project has
    /// one (`flowtract translate` needs it; the catalog does not use it).
    pub schemas: Option<String>,
    /// The identifier of the project in a site of several projects (`[a-z0-9-]+`); the
    /// first root module in lower case if absent.
    pub id: Option<String>,
}

#[derive(Debug, Clone, PartialEq)]
enum Value {
    Str(String),
    List(Vec<String>),
}

fn string(s: &str, line: usize) -> Result<(String, &str), String> {
    let s = s.trim_start();
    let Some(rest) = s.strip_prefix('"') else {
        return Err(format!("flowtract.toml line {}: expected a quoted string", line));
    };
    let mut out = String::new();
    let mut chars = rest.char_indices();
    while let Some((i, c)) = chars.next() {
        match c {
            '"' => return Ok((out, &rest[i + 1..])),
            '\\' => match chars.next() {
                Some((_, '"')) => out.push('"'),
                Some((_, '\\')) => out.push('\\'),
                _ => return Err(format!("flowtract.toml line {}: unsupported escape", line)),
            },
            c => out.push(c),
        }
    }
    Err(format!("flowtract.toml line {}: unterminated string", line))
}

fn value(s: &str, line: usize) -> Result<Value, String> {
    let s = s.trim();
    let (v, rest) = if let Some(mut rest) = s.strip_prefix('[') {
        let mut items = Vec::new();
        loop {
            rest = rest.trim_start();
            if let Some(r) = rest.strip_prefix(']') {
                rest = r;
                break;
            }
            let (item, r) = string(rest, line)?;
            items.push(item);
            rest = r.trim_start();
            if let Some(r) = rest.strip_prefix(',') {
                rest = r;
            } else if !rest.starts_with(']') {
                return Err(format!("flowtract.toml line {}: expected ',' or ']'", line));
            }
        }
        (Value::List(items), rest)
    } else {
        let (v, rest) = string(s, line)?;
        (Value::Str(v), rest)
    };
    let rest = rest.trim();
    if !rest.is_empty() && !rest.starts_with('#') {
        return Err(format!("flowtract.toml line {}: unexpected text after the value", line));
    }
    Ok(v)
}

pub fn parse(text: &str) -> Result<Manifest, String> {
    #[derive(PartialEq)]
    enum Section {
        None,
        Catalog,
        Index,
    }
    let mut section = Section::None;
    let (mut roots, mut lib, mut src) = (None, None, None);
    let (mut title, mut about, mut targets, mut goals, mut id, mut schemas) = (None, None, None, None, None, None);
    let mut indexes: Vec<(Option<String>, Option<String>, Option<String>)> = Vec::new();
    for (n, raw) in text.lines().enumerate() {
        let line = n + 1;
        let t = raw.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        if t == "[catalog]" {
            section = Section::Catalog;
        } else if t == "[[catalog.index]]" {
            section = Section::Index;
            indexes.push((None, None, None));
        } else if t.starts_with('[') {
            return Err(format!("flowtract.toml line {}: unknown table {}", line, t));
        } else {
            let Some((key, rest)) = t.split_once('=') else {
                return Err(format!("flowtract.toml line {}: expected key = value", line));
            };
            let key = key.trim();
            let v = value(rest, line)?;
            let dup = |line: usize| Err(format!("flowtract.toml line {}: {} is given twice", line, key));
            match (&section, key, v) {
                (Section::Catalog, "roots", Value::List(l)) => {
                    if roots.replace(l).is_some() {
                        return dup(line);
                    }
                }
                (Section::Catalog, "lib", Value::Str(s)) => {
                    if lib.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Catalog, "src", Value::Str(s)) => {
                    if src.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Catalog, "title", Value::Str(s)) => {
                    if title.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Catalog, "about", Value::Str(s)) => {
                    if about.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Catalog, "targets", Value::Str(s)) => {
                    if targets.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Catalog, "id", Value::Str(s)) => {
                    if id.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Catalog, "goals", Value::Str(s)) => {
                    if goals.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Catalog, "schemas", Value::Str(s)) => {
                    if schemas.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Index, "constant", Value::Str(s)) => {
                    if indexes.last_mut().unwrap().0.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Index, "group", Value::Str(s)) => {
                    if indexes.last_mut().unwrap().1.replace(s).is_some() {
                        return dup(line);
                    }
                }
                (Section::Index, "title", Value::Str(s)) => {
                    if indexes.last_mut().unwrap().2.replace(s).is_some() {
                        return dup(line);
                    }
                }
                _ => return Err(format!("flowtract.toml line {}: unknown key or wrong kind of value: {}", line, key)),
            }
        }
    }
    let roots = roots.ok_or("flowtract.toml: [catalog] roots is required")?;
    if roots.is_empty() {
        return Err("flowtract.toml: [catalog] roots is empty".into());
    }
    let mut out = Vec::new();
    for (constant, group, title) in indexes {
        let constant = constant.ok_or("flowtract.toml: [[catalog.index]] needs constant")?;
        let group = group.ok_or("flowtract.toml: [[catalog.index]] needs group")?;
        if group.contains('=') || constant.contains('=') {
            return Err("flowtract.toml: constant and group must not contain '='".into());
        }
        if out.iter().any(|i: &Index| i.group == group) {
            return Err(format!("flowtract.toml: group {} is given twice", group));
        }
        out.push(Index { constant, group, title });
    }
    Ok(Manifest {
        roots,
        lib: lib.ok_or("flowtract.toml: [catalog] lib is required")?,
        src: src.ok_or("flowtract.toml: [catalog] src is required")?,
        indexes: out,
        title,
        about,
        targets,
        goals,
        schemas,
        id,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_and_rejects() {
        let m = parse("[catalog]\nroots = [\"A\", \"B\"]\nlib = \"l\" # c\nsrc = \".\"\n[[catalog.index]]\nconstant = \"A.x\"\ngroup = \"g\"\n").unwrap();
        assert_eq!(m.roots, ["A", "B"]);
        assert_eq!(m.indexes[0].constant, "A.x");
        assert_eq!(m.schemas, None);
        let m = parse("[catalog]\nroots = [\"A\"]\nlib = \"l\"\nsrc = \".\"\nschemas = \"A.schemas\"\n").unwrap();
        assert_eq!(m.schemas.as_deref(), Some("A.schemas"));
        assert!(parse("[catalog]\nroots = [\"A\"]\nlib = \"l\"\nsrc = \".\"\nschemas = \"A.s\"\nschemas = \"A.t\"\n").is_err());
        assert!(parse("[catalog]\nroots = [\"A\"]\nlib = \"l\"\nsrc = \".\"\nextra = \"x\"\n").is_err());
        assert!(parse("[catalog]\nlib = \"l\"\nsrc = \".\"\n").is_err());
    }
}

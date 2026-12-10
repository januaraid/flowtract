//! The display model (`flowtract-display-1`) as written by the Lean generator.
//!
//! The types mirror `Flowtract.Catalog` (`Node`, `DeclView`, `Display`). Reading is
//! strict: an unknown field, tag or format is an error, never skipped.

use crate::json::{need, Parser, Res};

#[derive(Debug, Clone, PartialEq)]
pub enum Lvl {
    Zero,
    Succ(Box<Lvl>),
    Max(Box<Lvl>, Box<Lvl>),
    IMax(Box<Lvl>, Box<Lvl>),
    Param(String),
    Other(String),
}

/// `Flowtract.Catalog.Node`. Binder kinds: 0 explicit, 1 implicit, 2 strict implicit,
/// 3 instance.
#[derive(Debug, Clone, PartialEq)]
pub enum Node {
    Var(u64, String),
    Ref(String, Vec<Lvl>),
    Nat(String),
    Str(String),
    Sort(Lvl),
    App(Box<Node>, Box<Node>),
    Lam { x: String, k: u8, ty: Box<Node>, body: Box<Node> },
    All { x: String, k: u8, prop: bool, ty: Box<Node>, body: Box<Node> },
    Imp { x: String, k: u8, a: Box<Node>, b: Box<Node> },
    Fn { x: String, k: u8, a: Box<Node>, b: Box<Node> },
    Let { x: String, ty: Box<Node>, val: Box<Node>, body: Box<Node>, nondep: bool },
    Proj(String, u64, Box<Node>),
    MData(String, Box<Node>),
    Ex { ls: Vec<Lvl>, x: String, k: u8, ty: Box<Node>, body: Box<Node> },
    And(Box<Node>, Box<Node>),
    Or(Box<Node>, Box<Node>),
    Not(Box<Node>),
    Iff(Box<Node>, Box<Node>),
    Eq { ls: Vec<Lvl>, ty: Box<Node>, a: Box<Node>, b: Box<Node> },
    Ne { ls: Vec<Lvl>, ty: Box<Node>, a: Box<Node>, b: Box<Node> },
    Rel { op: String, ls: Vec<Lvl>, ty: Box<Node>, inst: Box<Node>, a: Box<Node>, b: Box<Node> },
    Ite { ls: Vec<Lvl>, ty: Box<Node>, c: Box<Node>, inst: Box<Node>, t: Box<Node>, e: Box<Node> },
    Verbatim(String),
}

fn lvl(p: &mut Parser) -> Res<Lvl> {
    p.expect(b'[')?;
    let tag = p.string()?;
    let v = match tag.as_str() {
        "z" => Lvl::Zero,
        "s" => {
            p.comma()?;
            Lvl::Succ(Box::new(lvl(p)?))
        }
        "m" | "i" => {
            p.comma()?;
            let a = Box::new(lvl(p)?);
            p.comma()?;
            let b = Box::new(lvl(p)?);
            if tag == "m" {
                Lvl::Max(a, b)
            } else {
                Lvl::IMax(a, b)
            }
        }
        "p" => {
            p.comma()?;
            Lvl::Param(p.string()?)
        }
        "o" => {
            p.comma()?;
            Lvl::Other(p.string()?)
        }
        t => return Err(format!("model: unknown level tag \"{}\"", t)),
    };
    p.expect(b']')?;
    Ok(v)
}

fn lvls(p: &mut Parser) -> Res<Vec<Lvl>> {
    p.array(lvl)
}

fn kind(p: &mut Parser) -> Res<u8> {
    let k = p.uint()?;
    if k > 3 {
        return Err(format!("model: unknown binder kind {}", k));
    }
    Ok(k as u8)
}

fn sub(p: &mut Parser) -> Res<Box<Node>> {
    p.comma()?;
    Ok(Box::new(node(p)?))
}

pub fn node(p: &mut Parser) -> Res<Node> {
    p.expect(b'[')?;
    let tag = p.string()?;
    let v = match tag.as_str() {
        "v" => {
            p.comma()?;
            let i = p.uint()?;
            p.comma()?;
            Node::Var(i, p.string()?)
        }
        "c" => {
            p.comma()?;
            let n = p.string()?;
            p.comma()?;
            Node::Ref(n, lvls(p)?)
        }
        "n" => {
            p.comma()?;
            Node::Nat(p.string()?)
        }
        "s" => {
            p.comma()?;
            Node::Str(p.string()?)
        }
        "S" => {
            p.comma()?;
            Node::Sort(lvl(p)?)
        }
        "a" => Node::App(sub(p)?, sub(p)?),
        "lam" | "imp" | "fn" => {
            p.comma()?;
            let x = p.string()?;
            p.comma()?;
            let k = kind(p)?;
            let a = sub(p)?;
            let b = sub(p)?;
            match tag.as_str() {
                "lam" => Node::Lam { x, k, ty: a, body: b },
                "imp" => Node::Imp { x, k, a, b },
                _ => Node::Fn { x, k, a, b },
            }
        }
        "all" => {
            p.comma()?;
            let x = p.string()?;
            p.comma()?;
            let k = kind(p)?;
            p.comma()?;
            let prop = p.boolean()?;
            Node::All { x, k, prop, ty: sub(p)?, body: sub(p)? }
        }
        "let" => {
            p.comma()?;
            let x = p.string()?;
            let ty = sub(p)?;
            let val = sub(p)?;
            let body = sub(p)?;
            p.comma()?;
            Node::Let { x, ty, val, body, nondep: p.boolean()? }
        }
        "proj" => {
            p.comma()?;
            let s = p.string()?;
            p.comma()?;
            let i = p.uint()?;
            Node::Proj(s, i, sub(p)?)
        }
        "md" => {
            p.comma()?;
            let t = p.string()?;
            Node::MData(t, sub(p)?)
        }
        "ex" => {
            p.comma()?;
            let ls = lvls(p)?;
            p.comma()?;
            let x = p.string()?;
            p.comma()?;
            let k = kind(p)?;
            Node::Ex { ls, x, k, ty: sub(p)?, body: sub(p)? }
        }
        "and" => Node::And(sub(p)?, sub(p)?),
        "or" => Node::Or(sub(p)?, sub(p)?),
        "iff" => Node::Iff(sub(p)?, sub(p)?),
        "not" => Node::Not(sub(p)?),
        "eq" | "ne" => {
            p.comma()?;
            let ls = lvls(p)?;
            let ty = sub(p)?;
            let a = sub(p)?;
            let b = sub(p)?;
            if tag == "eq" {
                Node::Eq { ls, ty, a, b }
            } else {
                Node::Ne { ls, ty, a, b }
            }
        }
        "rel" => {
            p.comma()?;
            let op = p.string()?;
            if !matches!(op.as_str(), "lt" | "le" | "gt" | "ge") {
                return Err(format!("model: unknown relation \"{}\"", op));
            }
            p.comma()?;
            let ls = lvls(p)?;
            Node::Rel { op, ls, ty: sub(p)?, inst: sub(p)?, a: sub(p)?, b: sub(p)? }
        }
        "ite" => {
            p.comma()?;
            let ls = lvls(p)?;
            Node::Ite { ls, ty: sub(p)?, c: sub(p)?, inst: sub(p)?, t: sub(p)?, e: sub(p)? }
        }
        "vb" => {
            p.comma()?;
            Node::Verbatim(p.string()?)
        }
        t => return Err(format!("model: unknown node tag \"{}\"", t)),
    };
    p.expect(b']')?;
    Ok(v)
}

/// `Flowtract.Catalog.DeclView`, flattened.
#[derive(Debug, Clone)]
pub struct Decl {
    pub name: String,
    pub kind: String,
    pub digest: String,
    pub module: String,
    pub lines: Option<(u64, u64)>,
    pub external: bool,
    pub parent: Option<String>,
    pub axioms: Vec<String>,
    pub source: Option<String>,
    pub doc: Option<String>,
    pub attributes: Vec<(String, String)>,
    pub members: Vec<String>,
    pub signature: Node,
    /// Number of leading quantified variables and premises of the signature
    /// (`Flowtract.Catalog.telescope`).
    pub leading: u64,
    pub body: Option<Node>,
    pub type_form: String,
    pub value_form: Option<String>,
    pub params: Vec<u8>,
    /// Name referred to, and whether it leads to an extracted declaration.
    pub references: Vec<(String, bool)>,
    pub dependencies_available: bool,
    pub used_by: Vec<String>,
    pub generated: Vec<String>,
}

fn pair(p: &mut Parser) -> Res<(String, String)> {
    p.expect(b'[')?;
    let a = p.string()?;
    p.comma()?;
    let b = p.string()?;
    p.expect(b']')?;
    Ok((a, b))
}

fn decl(p: &mut Parser) -> Res<Decl> {
    let (mut name, mut kind_, mut digest, mut module) = (None, None, None, None);
    let (mut lines, mut external, mut parent, mut axioms) = (None, None, None, None);
    let (mut source, mut doc, mut attributes, mut members) = (None, None, None, None);
    let (mut signature, mut leading, mut body, mut type_form, mut value_form) = (None, None, None, None, None);
    let (mut params, mut references, mut deps, mut used_by, mut generated) = (None, None, None, None, None);
    p.object(|p, key| {
        match key {
            "name" => name = Some(p.string()?),
            "kind" => kind_ = Some(p.string()?),
            "digest" => digest = Some(p.string()?),
            "module" => module = Some(p.string()?),
            "lines" => {
                lines = Some(p.nullable(|p| {
                    p.expect(b'[')?;
                    let a = p.uint()?;
                    p.comma()?;
                    let b = p.uint()?;
                    p.expect(b']')?;
                    Ok((a, b))
                })?)
            }
            "external" => external = Some(p.boolean()?),
            "parent" => parent = Some(p.nullable(|p| p.string())?),
            "axioms" => axioms = Some(p.strings()?),
            "source" => source = Some(p.nullable(|p| p.string())?),
            "doc" => doc = Some(p.nullable(|p| p.string())?),
            "attributes" => attributes = Some(p.array(pair)?),
            "members" => members = Some(p.strings()?),
            "signature" => signature = Some(node(p)?),
            "leading" => leading = Some(p.uint()?),
            "body" => body = Some(p.nullable(node)?),
            "typeForm" => type_form = Some(p.string()?),
            "valueForm" => value_form = Some(p.nullable(|p| p.string())?),
            "params" => params = Some(p.array(kind)?),
            "references" => {
                references = Some(p.array(|p| {
                    p.expect(b'[')?;
                    let n = p.string()?;
                    p.comma()?;
                    let r = p.boolean()?;
                    p.expect(b']')?;
                    Ok((n, r))
                })?)
            }
            "dependenciesAvailable" => deps = Some(p.boolean()?),
            "usedBy" => used_by = Some(p.strings()?),
            "generated" => generated = Some(p.strings()?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Decl {
        name: need(name, "name")?,
        kind: need(kind_, "kind")?,
        digest: need(digest, "digest")?,
        module: need(module, "module")?,
        lines: need(lines, "lines")?,
        external: need(external, "external")?,
        parent: need(parent, "parent")?,
        axioms: need(axioms, "axioms")?,
        source: need(source, "source")?,
        doc: need(doc, "doc")?,
        attributes: need(attributes, "attributes")?,
        members: need(members, "members")?,
        signature: need(signature, "signature")?,
        leading: need(leading, "leading")?,
        body: need(body, "body")?,
        type_form: need(type_form, "typeForm")?,
        value_form: need(value_form, "valueForm")?,
        params: need(params, "params")?,
        references: need(references, "references")?,
        dependencies_available: need(deps, "dependenciesAvailable")?,
        used_by: need(used_by, "usedBy")?,
        generated: need(generated, "generated")?,
    })
}

#[derive(Debug, Clone)]
pub struct Module {
    pub name: String,
    pub file: Option<String>,
    pub docs: Vec<String>,
    pub imports: Vec<String>,
    pub decls: Vec<Decl>,
}

fn module(p: &mut Parser) -> Res<Module> {
    let (mut name, mut file, mut docs, mut imports, mut decls) = (None, None, None, None, None);
    p.object(|p, key| {
        match key {
            "name" => name = Some(p.string()?),
            "file" => file = Some(p.nullable(|p| p.string())?),
            "docs" => docs = Some(p.strings()?),
            "imports" => imports = Some(p.strings()?),
            "decls" => decls = Some(p.array(decl)?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Module {
        name: need(name, "name")?,
        file: need(file, "file")?,
        docs: need(docs, "docs")?,
        imports: need(imports, "imports")?,
        decls: need(decls, "decls")?,
    })
}

/// `Flowtract.Catalog.GeneralItem`.
#[derive(Debug, Clone)]
pub struct Item {
    pub id: String,
    pub title: String,
    pub group: String,
    pub attributes: Vec<(String, String)>,
    pub statements: Vec<String>,
    pub category: String,
    pub purpose: String,
    pub subject: String,
    /// The guarantees, each with the statements that state it directly.
    pub parts: Vec<Part>,
    /// Lists of remarks, each under the full name of its field in the source.
    pub notes: Vec<(String, Vec<String>)>,
}

/// `Flowtract.Catalog.Part`.
#[derive(Debug, Clone)]
pub struct Part {
    pub title: String,
    pub about: String,
    pub statements: Vec<String>,
}

fn part(p: &mut Parser) -> Res<Part> {
    let (mut title, mut about, mut statements) = (None, None, None);
    p.object(|p, key| {
        match key {
            "title" => title = Some(p.string()?),
            "about" => about = Some(p.string()?),
            "statements" => statements = Some(p.strings()?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Part { title: need(title, "title")?, about: need(about, "about")?, statements: need(statements, "statements")? })
}

fn note(p: &mut Parser) -> Res<(String, Vec<String>)> {
    p.expect(b'[')?;
    let a = p.string()?;
    p.comma()?;
    let b = p.strings()?;
    p.expect(b']')?;
    Ok((a, b))
}

fn item(p: &mut Parser) -> Res<Item> {
    let (mut id, mut title, mut group, mut attributes, mut statements) = (None, None, None, None, None);
    let (mut category, mut purpose, mut subject, mut parts, mut notes) = (None, None, None, None, None);
    p.object(|p, key| {
        match key {
            "id" => id = Some(p.string()?),
            "title" => title = Some(p.string()?),
            "group" => group = Some(p.string()?),
            "attributes" => attributes = Some(p.array(pair)?),
            "statements" => statements = Some(p.strings()?),
            "category" => category = Some(p.string()?),
            "purpose" => purpose = Some(p.string()?),
            "subject" => subject = Some(p.string()?),
            "parts" => parts = Some(p.array(part)?),
            "notes" => notes = Some(p.array(note)?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Item {
        category: need(category, "category")?,
        purpose: need(purpose, "purpose")?,
        subject: need(subject, "subject")?,
        parts: need(parts, "parts")?,
        notes: need(notes, "notes")?,
        id: need(id, "id")?,
        title: need(title, "title")?,
        group: need(group, "group")?,
        attributes: need(attributes, "attributes")?,
        statements: need(statements, "statements")?,
    })
}

/// A statement of a requirement (`Flowtract.Catalog.StatementView`): the declaration
/// with this content identity, and what it transitively depends on.
#[derive(Debug, Clone)]
pub struct Statement {
    pub digest: String,
    pub name: Option<String>,
    pub available: bool,
    /// Names of the declarations reached, in order; `None`: could not be determined.
    pub closure: Option<Vec<String>>,
}

#[derive(Debug, Clone)]
pub struct Requirement {
    pub item: Item,
    pub statements: Vec<Statement>,
}

fn requirement(p: &mut Parser) -> Res<Requirement> {
    let (mut it, mut statements) = (None, None);
    p.object(|p, key| {
        match key {
            "item" => it = Some(item(p)?),
            "statements" => {
                statements = Some(p.array(|p| {
                    let (mut digest, mut name, mut available, mut closure) = (None, None, None, None);
                    p.object(|p, key| {
                        match key {
                            "digest" => digest = Some(p.string()?),
                            "name" => name = Some(p.nullable(|p| p.string())?),
                            "available" => available = Some(p.boolean()?),
                            "closure" => closure = Some(p.nullable(|p| p.strings())?),
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(Statement {
                        digest: need(digest, "digest")?,
                        name: need(name, "name")?,
                        available: need(available, "available")?,
                        closure: need(closure, "closure")?,
                    })
                })?)
            }
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Requirement { item: need(it, "item")?, statements: need(statements, "statements")? })
}

#[derive(Debug, Clone)]
pub struct Diff {
    pub added: Vec<Item>,
    pub removed: Vec<Item>,
    pub affected: Vec<String>,
    pub unconfirmed: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct DeclChanges {
    pub added: Vec<String>,
    pub removed: Vec<String>,
    pub changed: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct TextChange {
    pub name: String,
    pub source: bool,
    pub doc: bool,
}

/// `Flowtract.Catalog.Diagnostic`.
#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub kind: String,
    pub what: Option<String>,
    pub subject: String,
    pub name: Option<String>,
    pub detail: Option<String>,
}

/// `Flowtract.Catalog.Display`.
#[derive(Debug, Clone)]
pub struct Display {
    pub lean: String,
    pub roots: Vec<String>,
    pub limit: u64,
    pub compared: bool,
    pub modules: Vec<Module>,
    pub unplaced: Vec<Decl>,
    pub requirements: Vec<Requirement>,
    pub duplicate_targets: Vec<String>,
    pub diff: Option<Diff>,
    pub decl_changes: Option<DeclChanges>,
    pub text_changes: Vec<TextChange>,
    pub diagnostics: Vec<Diagnostic>,
}

pub const FORMAT: &str = "flowtract-display-1";

pub fn parse(text: &str) -> Res<Display> {
    let mut p = Parser::new(text);
    let (mut format, mut lean, mut roots, mut limit, mut compared) = (None, None, None, None, None);
    let (mut modules, mut unplaced, mut requirements, mut dups) = (None, None, None, None);
    let (mut diff, mut decl_changes, mut text_changes, mut diagnostics) = (None, None, None, None);
    p.object(|p, key| {
        match key {
            "format" => format = Some(p.string()?),
            "lean" => lean = Some(p.string()?),
            "roots" => roots = Some(p.strings()?),
            "limit" => limit = Some(p.uint()?),
            "compared" => compared = Some(p.boolean()?),
            "modules" => modules = Some(p.array(module)?),
            "unplaced" => unplaced = Some(p.array(decl)?),
            "requirements" => requirements = Some(p.array(requirement)?),
            "duplicateTargets" => dups = Some(p.strings()?),
            "diff" => {
                diff = Some(p.nullable(|p| {
                    let (mut added, mut removed, mut affected, mut unconfirmed) = (None, None, None, None);
                    p.object(|p, key| {
                        match key {
                            "added" => added = Some(p.array(item)?),
                            "removed" => removed = Some(p.array(item)?),
                            "affected" => affected = Some(p.strings()?),
                            "unconfirmed" => unconfirmed = Some(p.strings()?),
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(Diff {
                        added: need(added, "added")?,
                        removed: need(removed, "removed")?,
                        affected: need(affected, "affected")?,
                        unconfirmed: need(unconfirmed, "unconfirmed")?,
                    })
                })?)
            }
            "declChanges" => {
                decl_changes = Some(p.nullable(|p| {
                    let (mut added, mut removed, mut changed) = (None, None, None);
                    p.object(|p, key| {
                        match key {
                            "added" => added = Some(p.strings()?),
                            "removed" => removed = Some(p.strings()?),
                            "changed" => changed = Some(p.strings()?),
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(DeclChanges {
                        added: need(added, "added")?,
                        removed: need(removed, "removed")?,
                        changed: need(changed, "changed")?,
                    })
                })?)
            }
            "textChanges" => {
                text_changes = Some(p.array(|p| {
                    let (mut name, mut source, mut doc) = (None, None, None);
                    p.object(|p, key| {
                        match key {
                            "name" => name = Some(p.string()?),
                            "source" => source = Some(p.boolean()?),
                            "doc" => doc = Some(p.boolean()?),
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(TextChange { name: need(name, "name")?, source: need(source, "source")?, doc: need(doc, "doc")? })
                })?)
            }
            "diagnostics" => {
                diagnostics = Some(p.array(|p| {
                    let (mut kind, mut what, mut subject, mut name, mut detail) = (None, None, None, None, None);
                    p.object(|p, key| {
                        match key {
                            "kind" => kind = Some(p.string()?),
                            "what" => what = Some(p.string()?),
                            "subject" => subject = Some(p.string()?),
                            "name" => name = Some(p.string()?),
                            "detail" => detail = Some(p.string()?),
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(Diagnostic { kind: need(kind, "kind")?, what, subject: need(subject, "subject")?, name, detail })
                })?)
            }
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    p.end()?;
    let format = need(format, "format")?;
    if format != FORMAT {
        return Err(format!("model: format \"{}\" is not \"{}\"", format, FORMAT));
    }
    Ok(Display {
        lean: need(lean, "lean")?,
        roots: need(roots, "roots")?,
        limit: need(limit, "limit")?,
        compared: need(compared, "compared")?,
        modules: need(modules, "modules")?,
        unplaced: need(unplaced, "unplaced")?,
        requirements: need(requirements, "requirements")?,
        duplicate_targets: need(dups, "duplicateTargets")?,
        diff: need(diff, "diff")?,
        decl_changes: need(decl_changes, "declChanges")?,
        text_changes: need(text_changes, "textChanges")?,
        diagnostics: need(diagnostics, "diagnostics")?,
    })
}

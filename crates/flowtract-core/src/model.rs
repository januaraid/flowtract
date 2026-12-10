//! The display model (`flowtract-display-2`) as written by the Lean generator.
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

/// A piece of the concise notation: plain text, or a constant (name, text as printed).
#[derive(Debug, Clone, PartialEq)]
pub enum Seg {
    Text(String),
    Const(String, String),
}

pub type Segs = Vec<Seg>;

pub fn segs_text(s: &Segs) -> String {
    let mut out = String::new();
    for x in s {
        match x {
            Seg::Text(t) => out.push_str(t),
            Seg::Const(_, t) => out.push_str(t),
        }
    }
    out
}

fn segs(p: &mut Parser) -> Res<Segs> {
    p.array(|p| {
        if p.peek() == Some(b'[') {
            p.expect(b'[')?;
            let n = p.string()?;
            p.comma()?;
            let t = p.string()?;
            p.expect(b']')?;
            Ok(Seg::Const(n, t))
        } else {
            Ok(Seg::Text(p.string()?))
        }
    })
}

/// A leading variable or premise of a statement, in Lean's notation.
#[derive(Debug, Clone, PartialEq)]
pub struct PBinder {
    pub name: String,
    pub kind: u8,
    /// A premise: its type is a proposition.
    pub prop: bool,
    /// What follows refers to it by name.
    pub dep: bool,
    pub ty: Segs,
}

/// Variables, premises and conclusion (a conjunction as its members).
#[derive(Debug, Clone, PartialEq)]
pub struct Reading {
    pub binders: Vec<PBinder>,
    pub conclusion: Vec<Segs>,
}

fn reading(p: &mut Parser) -> Res<Reading> {
    let (mut binders, mut conclusion) = (None, None);
    p.object(|p, key| {
        match key {
            "binders" => {
                binders = Some(p.array(|p| {
                    p.expect(b'[')?;
                    let name = p.string()?;
                    p.comma()?;
                    let kind = kind(p)?;
                    p.comma()?;
                    let prop = p.boolean()?;
                    p.comma()?;
                    let dep = p.boolean()?;
                    p.comma()?;
                    let ty = segs(p)?;
                    p.expect(b']')?;
                    Ok(PBinder { name, kind, prop, dep, ty })
                })?)
            }
            "conclusion" => conclusion = Some(p.array(segs)?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Reading { binders: need(binders, "binders")?, conclusion: need(conclusion, "conclusion")? })
}

/// The concise notation of a declaration, as Lean's pretty printer writes it.
#[derive(Debug, Clone, PartialEq)]
pub struct Printed {
    pub signature: Option<Segs>,
    pub statement: Option<Reading>,
    /// Of a definition whose body is a proposition: its parameters and that proposition.
    pub params: Option<Reading>,
    pub body: Option<Reading>,
}

fn printed(p: &mut Parser) -> Res<Printed> {
    let (mut signature, mut statement, mut params, mut body) = (None, None, None, None);
    p.object(|p, key| {
        match key {
            "signature" => signature = Some(p.nullable(segs)?),
            "statement" => statement = Some(p.nullable(reading)?),
            "params" => params = Some(p.nullable(reading)?),
            "body" => body = Some(p.nullable(reading)?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Printed {
        signature: need(signature, "signature")?,
        statement: need(statement, "statement")?,
        params: need(params, "params")?,
        body: need(body, "body")?,
    })
}

fn lines_of(p: &mut Parser) -> Res<(u64, u64)> {
    p.expect(b'[')?;
    let a = p.uint()?;
    p.comma()?;
    let b = p.uint()?;
    p.expect(b']')?;
    Ok((a, b))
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
    /// The concise notation; `None`: not printed (generated or external declaration).
    pub pp: Option<Printed>,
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
    let mut pp = None;
    p.object(|p, key| {
        match key {
            "pp" => pp = Some(p.nullable(printed)?),
            "name" => name = Some(p.string()?),
            "kind" => kind_ = Some(p.string()?),
            "digest" => digest = Some(p.string()?),
            "module" => module = Some(p.string()?),
            "lines" => lines = Some(p.nullable(lines_of)?),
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
        pp: need(pp, "pp")?,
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
    /// The verification target it is filed under (empty: none).
    pub target: String,
}

pub type Key = (String, String, String);

impl Item {
    /// What identifies it for display: index, verification target, identifier.
    pub fn key(&self) -> Key {
        (self.group.clone(), self.target.clone(), self.id.clone())
    }
}

fn key_of(p: &mut Parser) -> Res<Key> {
    p.expect(b'[')?;
    let a = p.string()?;
    p.comma()?;
    let b = p.string()?;
    p.comma()?;
    let c = p.string()?;
    p.expect(b']')?;
    Ok((a, b, c))
}

/// `Flowtract.Catalog.Purpose`.
#[derive(Debug, Clone, PartialEq)]
pub struct Goal {
    pub id: String,
    pub title: String,
    pub about: String,
    pub parent: String,
    /// Verification target and identifier of each requirement it refers to.
    pub requirements: Vec<(String, String)>,
    pub targets: Vec<String>,
}

fn goal(p: &mut Parser) -> Res<Goal> {
    let (mut id, mut title, mut about, mut parent, mut requirements, mut targets) = (None, None, None, None, None, None);
    p.object(|p, key| {
        match key {
            "id" => id = Some(p.string()?),
            "title" => title = Some(p.string()?),
            "about" => about = Some(p.string()?),
            "parent" => parent = Some(p.string()?),
            "requirements" => requirements = Some(p.array(pair)?),
            "targets" => targets = Some(p.strings()?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Goal {
        id: need(id, "id")?,
        title: need(title, "title")?,
        about: need(about, "about")?,
        parent: need(parent, "parent")?,
        requirements: need(requirements, "requirements")?,
        targets: need(targets, "targets")?,
    })
}

/// A verification target (`Flowtract.Catalog.TargetInfo`).
#[derive(Debug, Clone, PartialEq)]
pub struct Target {
    pub name: String,
    pub title: String,
    pub about: String,
    /// The author describes it; otherwise it is only named by requirements.
    pub described: bool,
}

fn target(p: &mut Parser) -> Res<Target> {
    let (mut name, mut title, mut about, mut described) = (None, None, None, None);
    p.object(|p, key| {
        match key {
            "name" => name = Some(p.string()?),
            "title" => title = Some(p.string()?),
            "about" => about = Some(p.string()?),
            "described" => described = Some(p.boolean()?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Target { name: need(name, "name")?, title: need(title, "title")?, about: need(about, "about")?, described: described.unwrap_or(true) })
}

/// `Flowtract.Catalog.OutlineProblem`.
#[derive(Debug, Clone, Default)]
pub struct OutlineProblem {
    pub kind: String,
    pub group: String,
    pub target: String,
    pub id: String,
    pub goal: String,
    pub parent: String,
    pub reference: Option<(String, String)>,
}

fn outline_problem(p: &mut Parser) -> Res<OutlineProblem> {
    let mut o = OutlineProblem::default();
    p.object(|p, key| {
        match key {
            "kind" => o.kind = p.string()?,
            "group" => o.group = p.string()?,
            "target" => o.target = p.string()?,
            "id" => o.id = p.string()?,
            "goal" => o.goal = p.string()?,
            "parent" => o.parent = p.string()?,
            "ref" => o.reference = Some(pair(p)?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(o)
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
    let mut target = None;
    p.object(|p, key| {
        match key {
            "target" => target = Some(p.string()?),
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
        target: need(target, "target")?,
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

/// A listed requirement of one of the two sets, with the names of its statements.
#[derive(Debug, Clone)]
pub struct Listed {
    pub item: Item,
    /// The name of the declaration of each statement, in the order of `item.statements`.
    pub names: Vec<String>,
}

fn listed(p: &mut Parser) -> Res<Listed> {
    let (mut it, mut names) = (None, None);
    p.object(|p, key| {
        match key {
            "item" => it = Some(item(p)?),
            "names" => names = Some(p.strings()?),
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Listed { item: need(it, "item")?, names: need(names, "names")? })
}

#[derive(Debug, Clone)]
pub struct Changed {
    pub old: Listed,
    pub new: Listed,
    /// `Flowtract.Catalog.ItemChange`, by name.
    pub kinds: Vec<String>,
}

/// A changed declaration an unchanged requirement reaches, with a path of references.
#[derive(Debug, Clone)]
pub struct Cause {
    pub name: String,
    /// "changed", "added", "removed".
    pub change: String,
    /// From a statement of the requirement to the declaration; empty: no path shown.
    pub path: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct Affected {
    pub key: Key,
    pub causes: Vec<Cause>,
}

#[derive(Debug, Clone)]
pub struct Link {
    pub key: Key,
    pub old: Vec<String>,
    pub new: Vec<String>,
}

/// A declaration of the older set that changed or is gone.
#[derive(Debug, Clone)]
pub struct OldDecl {
    pub name: String,
    pub kind: String,
    pub module: String,
    pub lines: Option<(u64, u64)>,
    pub source: Option<String>,
    pub doc: Option<String>,
    pub pp: Option<Printed>,
}

#[derive(Debug, Clone)]
pub struct Diff {
    pub added: Vec<Listed>,
    pub removed: Vec<Listed>,
    pub changed: Vec<Changed>,
    pub affected: Vec<Affected>,
    pub unconfirmed: Vec<Key>,
    pub goals_added: Vec<Goal>,
    pub goals_removed: Vec<Goal>,
    pub targets_added: Vec<Target>,
    pub targets_removed: Vec<Target>,
    pub links: Vec<Link>,
    pub old_goals: Vec<Goal>,
    pub old_decls: Vec<OldDecl>,
}

fn diff(p: &mut Parser) -> Res<Diff> {
    let (mut added, mut removed, mut changed, mut affected, mut unconfirmed) = (None, None, None, None, None);
    let (mut ga, mut gr, mut ta, mut tr, mut links, mut og, mut od) = (None, None, None, None, None, None, None);
    p.object(|p, key| {
        match key {
            "added" => added = Some(p.array(listed)?),
            "removed" => removed = Some(p.array(listed)?),
            "changed" => {
                changed = Some(p.array(|p| {
                    let (mut old, mut new, mut kinds) = (None, None, None);
                    p.object(|p, key| {
                        match key {
                            "old" => old = Some(listed(p)?),
                            "new" => new = Some(listed(p)?),
                            "kinds" => kinds = Some(p.strings()?),
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(Changed { old: need(old, "old")?, new: need(new, "new")?, kinds: need(kinds, "kinds")? })
                })?)
            }
            "affected" => {
                affected = Some(p.array(|p| {
                    let (mut k, mut causes) = (None, None);
                    p.object(|p, name| {
                        match name {
                            "key" => k = Some(key_of(p)?),
                            "causes" => {
                                causes = Some(p.array(|p| {
                                    let (mut name, mut change, mut path) = (None, None, None);
                                    p.object(|p, key| {
                                        match key {
                                            "name" => name = Some(p.string()?),
                                            "change" => change = Some(p.string()?),
                                            "path" => path = Some(p.strings()?),
                                            k => return p.unknown_key(k),
                                        }
                                        Ok(())
                                    })?;
                                    Ok(Cause { name: need(name, "name")?, change: need(change, "change")?, path: need(path, "path")? })
                                })?)
                            }
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(Affected { key: need(k, "key")?, causes: need(causes, "causes")? })
                })?)
            }
            "unconfirmed" => unconfirmed = Some(p.array(key_of)?),
            "goalsAdded" => ga = Some(p.array(goal)?),
            "goalsRemoved" => gr = Some(p.array(goal)?),
            "targetsAdded" => ta = Some(p.array(target)?),
            "targetsRemoved" => tr = Some(p.array(target)?),
            "links" => {
                links = Some(p.array(|p| {
                    let (mut k, mut old, mut new) = (None, None, None);
                    p.object(|p, name| {
                        match name {
                            "key" => k = Some(key_of(p)?),
                            "old" => old = Some(p.strings()?),
                            "new" => new = Some(p.strings()?),
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(Link { key: need(k, "key")?, old: need(old, "old")?, new: need(new, "new")? })
                })?)
            }
            "oldGoals" => og = Some(p.array(goal)?),
            "oldDecls" => {
                od = Some(p.array(|p| {
                    let (mut name, mut kind, mut module, mut lines, mut source, mut doc, mut pp) = (None, None, None, None, None, None, None);
                    p.object(|p, key| {
                        match key {
                            "name" => name = Some(p.string()?),
                            "kind" => kind = Some(p.string()?),
                            "module" => module = Some(p.string()?),
                            "lines" => lines = Some(p.nullable(lines_of)?),
                            "source" => source = Some(p.nullable(|p| p.string())?),
                            "doc" => doc = Some(p.nullable(|p| p.string())?),
                            "pp" => pp = Some(p.nullable(printed)?),
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(OldDecl {
                        name: need(name, "name")?,
                        kind: need(kind, "kind")?,
                        module: need(module, "module")?,
                        lines: need(lines, "lines")?,
                        source: need(source, "source")?,
                        doc: need(doc, "doc")?,
                        pp: need(pp, "pp")?,
                    })
                })?)
            }
            k => return p.unknown_key(k),
        }
        Ok(())
    })?;
    Ok(Diff {
        added: need(added, "added")?,
        removed: need(removed, "removed")?,
        changed: need(changed, "changed")?,
        affected: need(affected, "affected")?,
        unconfirmed: need(unconfirmed, "unconfirmed")?,
        goals_added: need(ga, "goalsAdded")?,
        goals_removed: need(gr, "goalsRemoved")?,
        targets_added: need(ta, "targetsAdded")?,
        targets_removed: need(tr, "targetsRemoved")?,
        links: need(links, "links")?,
        old_goals: need(og, "oldGoals")?,
        old_decls: need(od, "oldDecls")?,
    })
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
    /// The source texts differ in white space only.
    pub space_only: bool,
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
    pub targets: Vec<Target>,
    pub goals: Vec<Goal>,
    /// For every goal, the listed requirements it refers to.
    pub goal_items: Vec<(String, Vec<Key>)>,
    pub outline: Vec<OutlineProblem>,
    /// Listed requirements no goal refers to.
    pub unlinked: Vec<Key>,
    /// Goals without a requirement and without a goal below them.
    pub bare_goals: Vec<String>,
    /// For every changed declaration, what differs (`Flowtract.Catalog.DeclChange`).
    pub decl_kinds: Vec<(String, Vec<String>)>,
    pub decl_changes: Option<DeclChanges>,
    pub text_changes: Vec<TextChange>,
    pub diagnostics: Vec<Diagnostic>,
}

pub const FORMAT: &str = "flowtract-display-2";

pub fn parse(text: &str) -> Res<Display> {
    let mut p = Parser::new(text);
    let (mut format, mut lean, mut roots, mut limit, mut compared) = (None, None, None, None, None);
    let (mut modules, mut unplaced, mut requirements, mut dups) = (None, None, None, None);
    let (mut diff_, mut decl_changes, mut text_changes, mut diagnostics) = (None, None, None, None);
    let (mut targets, mut goals, mut outline, mut unlinked, mut bare, mut decl_kinds) = (None, None, None, None, None, None);
    let mut goal_items = None;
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
            "diff" => diff_ = Some(p.nullable(diff)?),
            "targets" => targets = Some(p.array(target)?),
            "goals" => goals = Some(p.array(goal)?),
            "goalItems" => {
                goal_items = Some(p.array(|p| {
                    p.expect(b'[')?;
                    let g = p.string()?;
                    p.comma()?;
                    let k = p.array(key_of)?;
                    p.expect(b']')?;
                    Ok((g, k))
                })?)
            }
            "outline" => outline = Some(p.array(outline_problem)?),
            "unlinked" => unlinked = Some(p.array(key_of)?),
            "bareGoals" => bare = Some(p.strings()?),
            "declKinds" => {
                decl_kinds = Some(p.array(|p| {
                    p.expect(b'[')?;
                    let n = p.string()?;
                    p.comma()?;
                    let k = p.strings()?;
                    p.expect(b']')?;
                    Ok((n, k))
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
                    let (mut name, mut source, mut doc, mut space) = (None, None, None, None);
                    p.object(|p, key| {
                        match key {
                            "spaceOnly" => space = Some(p.boolean()?),
                            "name" => name = Some(p.string()?),
                            "source" => source = Some(p.boolean()?),
                            "doc" => doc = Some(p.boolean()?),
                            k => return p.unknown_key(k),
                        }
                        Ok(())
                    })?;
                    Ok(TextChange { name: need(name, "name")?, source: need(source, "source")?, doc: need(doc, "doc")?, space_only: need(space, "spaceOnly")? })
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
        diff: need(diff_, "diff")?,
        targets: need(targets, "targets")?,
        goals: need(goals, "goals")?,
        goal_items: need(goal_items, "goalItems")?,
        outline: need(outline, "outline")?,
        unlinked: need(unlinked, "unlinked")?,
        bare_goals: need(bare, "bareGoals")?,
        decl_kinds: need(decl_kinds, "declKinds")?,
        decl_changes: need(decl_changes, "declChanges")?,
        text_changes: need(text_changes, "textChanges")?,
        diagnostics: need(diagnostics, "diagnostics")?,
    })
}

//! Rendering a `Node` as readable notation.
//!
//! This is a *view*: operators are written infix, implicit arguments, universe levels
//! and name prefixes are folded (they stay in the page and are shown by the switch at
//! the top of it). The complete form of every term is on the "complete form" page of
//! its module; nothing here replaces it.

use crate::html::escape_into;
use crate::model::{Lvl, Node};
use crate::render::Ctx;

pub struct Ex<'a> {
    pub cx: &'a Ctx<'a>,
    /// Path from the current page to the root of the catalog (`""` or `"../"`).
    pub root: &'a str,
    /// Names of the binders around the current position, outermost first.
    pub scope: Vec<String>,
    /// Whether `tree` lists, with each line, the definitions the line names, to be
    /// opened in place.
    pub defs: bool,
    /// The definitions listed so: the page must carry their contents.
    pub used: std::collections::BTreeSet<String>,
}

/// Names of the declarations a term refers to, in the order of their first occurrence.
pub fn refs_of(n: &Node, out: &mut Vec<String>) {
    match n {
        Node::Ref(name, _) => {
            if !out.iter().any(|x| x == name) {
                out.push(name.clone());
            }
        }
        Node::Var(..) | Node::Nat(_) | Node::Str(_) | Node::Sort(_) | Node::Verbatim(_) => {}
        Node::App(a, b) | Node::And(a, b) | Node::Or(a, b) | Node::Iff(a, b) => {
            refs_of(a, out);
            refs_of(b, out);
        }
        Node::Lam { ty: a, body: b, .. }
        | Node::All { ty: a, body: b, .. }
        | Node::Imp { a, b, .. }
        | Node::Fn { a, b, .. }
        | Node::Ex { ty: a, body: b, .. } => {
            refs_of(a, out);
            refs_of(b, out);
        }
        Node::Let { ty, val, body, .. } => {
            refs_of(ty, out);
            refs_of(val, out);
            refs_of(body, out);
        }
        Node::Proj(_, _, e) | Node::MData(_, e) | Node::Not(e) => refs_of(e, out),
        Node::Eq { ty, a, b, .. } | Node::Ne { ty, a, b, .. } => {
            refs_of(ty, out);
            refs_of(a, out);
            refs_of(b, out);
        }
        Node::Rel { ty, inst, a, b, .. } => {
            refs_of(ty, out);
            refs_of(inst, out);
            refs_of(a, out);
            refs_of(b, out);
        }
        Node::Ite { ty, c, inst, t, e, .. } => {
            refs_of(ty, out);
            refs_of(c, out);
            refs_of(inst, out);
            refs_of(t, out);
            refs_of(e, out);
        }
    }
}

const ATOM: u8 = 100;
const APP: u8 = 90;

/// Operators written infix: full name, number of arguments, symbol, precedence, and
/// whether the two operands are swapped.
const INFIX: &[(&str, usize, &str, u8, bool)] = &[
    ("HAdd.hAdd", 6, "+", 65, false),
    ("HSub.hSub", 6, "-", 65, false),
    ("HMul.hMul", 6, "*", 70, false),
    ("HDiv.hDiv", 6, "/", 70, false),
    ("HMod.hMod", 6, "%", 70, false),
    ("HAppend.hAppend", 6, "++", 64, false),
    ("List.cons", 3, "::", 67, false),
    ("BEq.beq", 4, "==", 50, false),
    ("bne", 4, "!=", 50, false),
    ("and", 2, "&&", 35, false),
    ("or", 2, "||", 30, false),
    ("Membership.mem", 5, "∈", 50, true),
    ("Function.comp", 5, "∘", 80, false),
];

/// A binder name as shown. A name Lean made up (inaccessible to the author) is shown
/// as its base with a dagger, as Lean does; the full name stays in the complete form.
pub fn binder_name(out: &mut String, name: &str) {
    match name.find("._@.") {
        Some(i) => {
            escape_into(out, &name[..i]);
            out.push('✝');
        }
        None => escape_into(out, name),
    }
}

pub fn strip_private(name: &str) -> &str {
    if let Some(rest) = name.strip_prefix("_private.") {
        if let Some(i) = rest.find(".0.") {
            return &rest[i + 3..];
        }
    }
    name
}

/// Position of the last `.` that separates two components of a name.
pub fn last_dot(name: &str) -> Option<usize> {
    let mut depth = 0i32;
    let mut last = None;
    for (i, c) in name.char_indices() {
        match c {
            '«' => depth += 1,
            '»' => depth -= 1,
            '.' if depth == 0 => last = Some(i),
            _ => {}
        }
    }
    last
}

fn lvl(out: &mut String, l: &Lvl) {
    let mut n = 0u64;
    let mut cur = l;
    while let Lvl::Succ(inner) = cur {
        n += 1;
        cur = inner;
    }
    match cur {
        Lvl::Zero => out.push_str(&n.to_string()),
        base => {
            match base {
                Lvl::Param(p) => escape_into(out, p),
                Lvl::Max(a, b) | Lvl::IMax(a, b) => {
                    out.push_str(if matches!(base, Lvl::Max(..)) { "(max " } else { "(imax " });
                    lvl(out, a);
                    out.push(' ');
                    lvl(out, b);
                    out.push(')');
                }
                Lvl::Other(t) => {
                    out.push_str("<span class=\"vb\">");
                    escape_into(out, t);
                    out.push_str("</span>");
                }
                Lvl::Zero | Lvl::Succ(_) => {}
            }
            if n > 0 {
                out.push_str(&format!("+{}", n));
            }
        }
    }
}

fn lvls(out: &mut String, ls: &[Lvl]) {
    if ls.is_empty() {
        return;
    }
    out.push_str("<span class=\"i\">.{");
    for (i, l) in ls.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        lvl(out, l);
    }
    out.push_str("}</span>");
}

fn prec(n: &Node) -> u8 {
    match n {
        Node::Var(..) | Node::Ref(..) | Node::Nat(_) | Node::Str(_) | Node::Verbatim(_) => ATOM,
        Node::Sort(l) => match l {
            Lvl::Zero => ATOM,
            Lvl::Succ(z) if **z == Lvl::Zero => ATOM,
            _ => APP,
        },
        Node::App(..) => {
            let (head, args) = spine(n);
            if let Node::Ref(name, _) = head {
                if let Some(op) = INFIX.iter().find(|o| o.0 == name && o.1 == args.len()) {
                    return op.3;
                }
                match (name.as_str(), args.len()) {
                    ("OfNat.ofNat", 3) => return prec(args[1]),
                    ("List.nil", 1) | ("Prod.mk", 4) => return ATOM,
                    ("Prod", 2) => return 35,
                    ("not", 1) => return 75,
                    _ => {}
                }
            }
            APP
        }
        Node::Proj(..) => APP,
        Node::MData(_, e) => prec(e),
        Node::Lam { .. } | Node::All { .. } | Node::Ex { .. } | Node::Let { .. } | Node::Ite { .. } => 0,
        Node::Iff(..) => 10,
        Node::Imp { .. } | Node::Fn { .. } => 20,
        Node::Or(..) => 30,
        Node::And(..) => 35,
        Node::Not(_) => 40,
        Node::Eq { .. } | Node::Ne { .. } | Node::Rel { .. } => 50,
    }
}

pub fn spine(n: &Node) -> (&Node, Vec<&Node>) {
    let mut args = Vec::new();
    let mut cur = n;
    while let Node::App(f, a) = cur {
        args.push(&**a);
        cur = f;
    }
    args.reverse();
    (cur, args)
}

impl<'a> Ex<'a> {
    pub fn new(cx: &'a Ctx<'a>, root: &'a str) -> Self {
        Ex { cx, root, scope: Vec::new(), defs: false, used: std::collections::BTreeSet::new() }
    }

    /// A reference to a declaration: a link to it if it is in the catalog.
    pub fn name(&self, out: &mut String, name: &str) {
        let (prefix, shown) = self.cx.split(name);
        let ns = |out: &mut String| {
            if !prefix.is_empty() {
                out.push_str("<span class=\"ns\">");
                escape_into(out, prefix);
                out.push_str("</span>");
            }
        };
        match self.cx.href(self.root, name) {
            Some(href) => {
                out.push_str("<a class=\"c\" href=\"");
                escape_into(out, &href);
                out.push_str("\" title=\"");
                escape_into(out, name);
                out.push_str("\">");
                ns(out);
                escape_into(out, shown);
                out.push_str("</a>");
            }
            None => {
                out.push_str("<span class=\"c un\" title=\"");
                escape_into(out, name);
                out.push_str("（カタログに宣言がない）\">");
                ns(out);
                escape_into(out, shown);
                out.push_str("</span>");
            }
        }
    }

    fn var(&self, out: &mut String, idx: u64, name: &str) {
        let n = self.scope.len() as u64;
        // The name of the binder is shown. If a nearer binder has the same name, the
        // distance is added, so that the two cannot be confused.
        let shadowed = (0..idx.min(n)).any(|j| self.scope[(n - 1 - j) as usize] == name);
        out.push_str("<span class=\"v\">");
        binder_name(out, name);
        if shadowed || idx >= n {
            out.push_str(&format!("<sup title=\"外側へ {} 個目の束縛変数\">↑{}</sup>", idx, idx));
        }
        out.push_str("</span>");
    }

    pub fn binder(&mut self, out: &mut String, x: &str, k: u8, ty: &Node) {
        let (open, close) = match k {
            0 => ("(", ")"),
            1 => ("{", "}"),
            2 => ("⦃", "⦄"),
            _ => ("[", "]"),
        };
        out.push_str(if k == 0 { "<span class=\"bd\">" } else { "<span class=\"bd im\">" });
        out.push_str(open);
        out.push_str("<span class=\"v\">");
        binder_name(out, x);
        out.push_str("</span> : ");
        self.expr(out, ty, 0);
        out.push_str(close);
        out.push_str("</span>");
    }

    fn paren(&mut self, out: &mut String, n: &Node, min: u8) {
        if prec(n) < min {
            out.push('(');
            self.expr(out, n, 0);
            out.push(')');
        } else {
            self.expr(out, n, 0);
        }
    }

    fn infix(&mut self, out: &mut String, a: &Node, sym: &str, b: &Node, p: u8, right_assoc: bool) {
        self.paren(out, a, p + 1);
        out.push_str(" <span class=\"op\">");
        escape_into(out, sym);
        out.push_str("</span> ");
        self.paren(out, b, if right_assoc { p } else { p + 1 });
    }

    /// Something folded: in the page, shown by the switch.
    fn folded(&mut self, out: &mut String, parts: &[&Node], lead: &str) {
        if parts.is_empty() && lead.is_empty() {
            return;
        }
        out.push_str("<span class=\"i\"> ⟨");
        out.push_str(lead);
        for (i, p) in parts.iter().enumerate() {
            if i > 0 || !lead.is_empty() {
                out.push(' ');
            }
            self.paren(out, p, ATOM);
        }
        out.push_str("⟩</span>");
    }

    fn app(&mut self, out: &mut String, n: &Node) {
        let (head, args) = spine(n);
        if let Node::Ref(name, ls) = head {
            if let Some(op) = INFIX.iter().find(|o| o.0 == name && o.1 == args.len()) {
                let k = args.len();
                let (a, b) = if op.4 { (args[k - 1], args[k - 2]) } else { (args[k - 2], args[k - 1]) };
                self.infix(out, a, op.2, b, op.3, op.2 == "::" || op.2 == "++");
                let mut lead = String::new();
                self.name(&mut lead, name);
                lvls(&mut lead, ls);
                self.folded(out, &args[..k - 2], &lead);
                return;
            }
            let mut lead = String::new();
            match (name.as_str(), args.len()) {
                ("OfNat.ofNat", 3) => {
                    self.expr(out, args[1], 0);
                    self.name(&mut lead, name);
                    self.folded(out, &[args[0], args[2]], &lead);
                    return;
                }
                ("List.nil", 1) => {
                    out.push_str("[]");
                    self.name(&mut lead, name);
                    self.folded(out, &[args[0]], &lead);
                    return;
                }
                ("Prod.mk", 4) => {
                    out.push('(');
                    self.expr(out, args[2], 0);
                    out.push_str(", ");
                    self.expr(out, args[3], 0);
                    out.push(')');
                    self.name(&mut lead, name);
                    self.folded(out, &[args[0], args[1]], &lead);
                    return;
                }
                ("Prod", 2) => {
                    self.infix(out, args[0], "×", args[1], 35, true);
                    return;
                }
                ("not", 1) => {
                    out.push_str("<span class=\"op\">!</span>");
                    self.paren(out, args[0], 75);
                    return;
                }
                _ => {}
            }
        }
        // Function application. Arguments the function takes implicitly are folded.
        let kinds: &[u8] = match head {
            Node::Ref(name, _) => self.cx.params(name),
            _ => &[],
        };
        self.paren(out, head, APP);
        for (i, a) in args.iter().enumerate() {
            let k = kinds.get(i).copied().unwrap_or(0);
            if k == 0 {
                out.push(' ');
                self.paren(out, a, ATOM);
            } else {
                out.push_str("<span class=\"i\"> ");
                out.push_str(if k == 3 { "[" } else { "{" });
                self.expr(out, a, 0);
                out.push_str(if k == 3 { "]" } else { "}" });
                out.push_str("</span>");
            }
        }
    }

    /// The chain of binders of the same kind starting at `n`: binders written, body returned.
    fn binders<'n>(&mut self, out: &mut String, n: &'n Node, lam: bool) -> (&'n Node, usize) {
        let mut cur = n;
        let mut count = 0;
        loop {
            match cur {
                Node::Lam { x, k, ty, body } if lam => {
                    out.push(' ');
                    self.binder(out, x, *k, ty);
                    self.scope.push(x.clone());
                    count += 1;
                    cur = body;
                }
                Node::All { x, k, ty, body, .. } if !lam => {
                    out.push(' ');
                    self.binder(out, x, *k, ty);
                    self.scope.push(x.clone());
                    count += 1;
                    cur = body;
                }
                _ => return (cur, count),
            }
        }
    }

    fn pop(&mut self, count: usize) {
        for _ in 0..count {
            self.scope.pop();
        }
    }

    /// The node in one line. `min`: the precedence the context needs.
    pub fn expr(&mut self, out: &mut String, n: &Node, min: u8) {
        if prec(n) < min {
            out.push('(');
            self.expr(out, n, 0);
            out.push(')');
            return;
        }
        match n {
            Node::Var(i, name) => self.var(out, *i, name),
            Node::Ref(name, ls) => {
                self.name(out, name);
                lvls(out, ls);
            }
            Node::Nat(d) => {
                out.push_str("<span class=\"lit\">");
                escape_into(out, d);
                out.push_str("</span>");
            }
            Node::Str(s) => {
                out.push_str("<span class=\"lit\">\"");
                for c in s.chars() {
                    match c {
                        '"' => out.push_str("\\&quot;"),
                        '\\' => out.push_str("\\\\"),
                        '\n' => out.push_str("\\n"),
                        '\t' => out.push_str("\\t"),
                        c => escape_into(out, c.encode_utf8(&mut [0; 4])),
                    }
                }
                out.push_str("\"</span>");
            }
            Node::Sort(l) => {
                out.push_str("<span class=\"kw\">");
                match l {
                    Lvl::Zero => out.push_str("Prop"),
                    Lvl::Succ(z) if **z == Lvl::Zero => out.push_str("Type"),
                    Lvl::Succ(inner) => {
                        out.push_str("Type ");
                        lvl(out, inner);
                    }
                    other => {
                        out.push_str("Sort ");
                        lvl(out, other);
                    }
                }
                out.push_str("</span>");
            }
            Node::App(..) => self.app(out, n),
            Node::Lam { .. } => {
                out.push_str("<span class=\"kw\">fun</span>");
                let (body, count) = self.binders(out, n, true);
                out.push_str(" ↦ ");
                self.expr(out, body, 0);
                self.pop(count);
            }
            Node::All { .. } => {
                out.push_str("<span class=\"kw\">∀</span>");
                let (body, count) = self.binders(out, n, false);
                out.push_str(", ");
                self.expr(out, body, 0);
                self.pop(count);
            }
            Node::Imp { x, a, b, .. } | Node::Fn { x, a, b, .. } => {
                self.paren(out, a, 21);
                out.push_str(" <span class=\"op\">→</span> ");
                self.scope.push(x.clone());
                self.paren(out, b, 20);
                self.scope.pop();
            }
            Node::Let { x, ty, val, body, .. } => {
                out.push_str("<span class=\"kw\">let</span> <span class=\"v\">");
                binder_name(out, x);
                out.push_str("</span> : ");
                self.expr(out, ty, 0);
                out.push_str(" := ");
                self.expr(out, val, 0);
                out.push_str("; ");
                self.scope.push(x.clone());
                self.expr(out, body, 0);
                self.scope.pop();
            }
            Node::Proj(s, i, e) => {
                self.paren(out, e, ATOM);
                out.push_str(&format!(".<span class=\"lit\">{}</span>", i + 1));
                out.push_str("<span class=\"i\"> ⟨");
                self.name(out, s);
                out.push_str(" の射影⟩</span>");
            }
            Node::MData(t, e) => {
                self.expr(out, e, 0);
                out.push_str("<span class=\"i\"> ⟨注釈 ");
                escape_into(out, t);
                out.push_str("⟩</span>");
            }
            Node::Ex { ls, x, k, ty, body } => {
                out.push_str("<span class=\"kw\">∃</span> ");
                self.binder(out, x, *k, ty);
                lvls(out, ls);
                out.push_str(", ");
                self.scope.push(x.clone());
                self.expr(out, body, 0);
                self.scope.pop();
            }
            Node::And(a, b) => self.infix(out, a, "∧", b, 35, true),
            Node::Or(a, b) => self.infix(out, a, "∨", b, 30, true),
            Node::Iff(a, b) => self.infix(out, a, "↔", b, 10, false),
            Node::Not(a) => {
                out.push_str("<span class=\"op\">¬</span>");
                self.paren(out, a, 40);
            }
            Node::Eq { ls, ty, a, b } | Node::Ne { ls, ty, a, b } => {
                let sym = if matches!(n, Node::Eq { .. }) { "=" } else { "≠" };
                self.infix(out, a, sym, b, 50, false);
                out.push_str("<span class=\"i\"> ⟨型 ");
                self.paren(out, ty, ATOM);
                out.push_str("⟩</span>");
                lvls(out, ls);
            }
            Node::Rel { op, ls, ty, inst, a, b } => {
                let sym = match op.as_str() {
                    "lt" => "<",
                    "le" => "≤",
                    "gt" => ">",
                    _ => "≥",
                };
                self.infix(out, a, sym, b, 50, false);
                out.push_str("<span class=\"i\"> ⟨型 ");
                self.paren(out, ty, ATOM);
                out.push_str("、順序 ");
                self.paren(out, inst, ATOM);
                out.push_str("⟩</span>");
                lvls(out, ls);
            }
            Node::Ite { ls, ty, c, inst, t, e } => {
                out.push_str("<span class=\"kw\">if</span> ");
                self.expr(out, c, 0);
                out.push_str(" <span class=\"kw\">then</span> ");
                self.expr(out, t, 0);
                out.push_str(" <span class=\"kw\">else</span> ");
                self.expr(out, e, 0);
                out.push_str("<span class=\"i\"> ⟨型 ");
                self.paren(out, ty, ATOM);
                out.push_str("、判定 ");
                self.paren(out, inst, ATOM);
                out.push_str("⟩</span>");
                lvls(out, ls);
            }
            Node::Verbatim(t) => {
                out.push_str("<span class=\"vb\" title=\"構造として読み取れない部分。原文のまま\">⟪");
                escape_into(out, t);
                out.push_str("⟫</span>");
            }
        }
    }

    /// The node over several lines: binders, premises and conjuncts each on their own.
    /// A proposition as the tree of its logical structure: quantifiers with the part
    /// they range over, implications with premises and conclusion apart, conjunctions
    /// and disjunctions as lists, negation and equivalence as their own blocks. What is
    /// none of these is a line, written as `flow` writes it. Fixed symbols and labels;
    /// nothing is reordered and nothing is left out.
    pub fn tree(&mut self, out: &mut String, n: &Node) {
        // Variables and premises that alternate (∀ x, P → ∀ y, Q → C) are one block,
        // read from top to bottom in the order of the statement.
        let (mut vars, mut hyps, mut cur) = (false, false, n);
        loop {
            match cur {
                Node::All { prop: false, body, .. } => {
                    vars = true;
                    cur = body;
                }
                Node::All { prop: true, body, .. } => {
                    hyps = true;
                    cur = body;
                }
                Node::Imp { b, .. } => {
                    hyps = true;
                    cur = b;
                }
                _ => break,
            }
        }
        if vars && hyps {
            out.push_str("<div class=\"lt tel\"><div class=\"lh\"><span class=\"sym\">∀ →</span><span class=\"lw\">すべての … について、前提が成り立つならば</span><span class=\"lx\">上から順に読む。後の行は、前の行の変数を使える。前提がすべて成り立つとき、結論が成り立つ</span></div>");
            let mut cur = n;
            let mut count = 0;
            loop {
                match cur {
                    Node::All { prop: false, .. } => {
                        out.push_str("<div class=\"tv\"><span class=\"sym\">∀</span><span class=\"lw\">すべての</span>");
                        while let Node::All { x, k, prop: false, ty, body } = cur {
                            out.push(' ');
                            self.binder(out, x, *k, ty);
                            self.scope.push(x.clone());
                            count += 1;
                            cur = body;
                        }
                        out.push_str("</div>");
                    }
                    Node::Imp { x, a, b, .. } => {
                        out.push_str("<div class=\"lp\"><div class=\"ll\">前提</div>");
                        self.tree(out, a);
                        out.push_str("<span class=\"i\">⟨名前 ");
                        escape_into(out, x);
                        out.push_str("⟩</span></div>");
                        self.scope.push(x.clone());
                        count += 1;
                        cur = b;
                    }
                    Node::All { x, prop: true, ty, body, .. } => {
                        out.push_str("<div class=\"lp\"><div class=\"ll\">前提</div>");
                        self.tree(out, ty);
                        out.push_str("<div class=\"lx\">この前提を <span class=\"v\">");
                        binder_name(out, x);
                        out.push_str("</span> と呼び、以下で使う</div></div>");
                        self.scope.push(x.clone());
                        count += 1;
                        cur = body;
                    }
                    _ => break,
                }
            }
            out.push_str("<div class=\"lc\"><div class=\"ll\">結論</div>");
            self.tree(out, cur);
            out.push_str("</div></div>");
            self.pop(count);
            return;
        }
        match n {
            Node::All { prop: false, .. } => {
                out.push_str("<div class=\"lt q\"><div class=\"lh\"><span class=\"sym\">∀</span><span class=\"lw\">すべての</span>");
                let mut cur = n;
                let mut count = 0;
                while let Node::All { x, k, prop: false, ty, body } = cur {
                    out.push(' ');
                    self.binder(out, x, *k, ty);
                    self.scope.push(x.clone());
                    count += 1;
                    cur = body;
                }
                out.push_str("<span class=\"lw\"> について</span></div><div class=\"lb\">");
                self.tree(out, cur);
                out.push_str("</div></div>");
                self.pop(count);
            }
            Node::All { prop: true, .. } | Node::Imp { .. } => {
                out.push_str("<div class=\"lt imp\"><div class=\"lh\"><span class=\"sym\">→</span><span class=\"lw\">ならば</span><span class=\"lx\">前提がすべて成り立つとき、結論が成り立つ</span></div><div class=\"lp\"><div class=\"ll\">前提</div>");
                let mut cur = n;
                let mut count = 0;
                loop {
                    match cur {
                        Node::Imp { x, a, b, .. } => {
                            out.push_str("<div class=\"li\">");
                            self.tree(out, a);
                            out.push_str("<span class=\"i\">⟨名前 ");
                            escape_into(out, x);
                            out.push_str("⟩</span></div>");
                            self.scope.push(x.clone());
                            count += 1;
                            cur = b;
                        }
                        Node::All { x, prop: true, ty, body, .. } => {
                            out.push_str("<div class=\"li\">");
                            self.tree(out, ty);
                            out.push_str("<div class=\"lx\">この前提を <span class=\"v\">");
                            binder_name(out, x);
                            out.push_str("</span> と呼び、以下で使う</div></div>");
                            self.scope.push(x.clone());
                            count += 1;
                            cur = body;
                        }
                        _ => break,
                    }
                }
                out.push_str("</div><div class=\"lc\"><div class=\"ll\">結論</div>");
                self.tree(out, cur);
                out.push_str("</div></div>");
                self.pop(count);
            }
            Node::Ex { .. } => {
                out.push_str("<div class=\"lt ex\"><div class=\"lh\"><span class=\"sym\">∃</span><span class=\"lw\">ある</span>");
                let mut cur = n;
                let mut count = 0;
                while let Node::Ex { x, k, ty, body, .. } = cur {
                    out.push(' ');
                    self.binder(out, x, *k, ty);
                    self.scope.push(x.clone());
                    count += 1;
                    cur = body;
                }
                out.push_str("<span class=\"lw\"> が存在して</span></div><div class=\"lb\">");
                self.tree(out, cur);
                out.push_str("</div></div>");
                self.pop(count);
            }
            Node::And(..) | Node::Or(..) => {
                let and = matches!(n, Node::And(..));
                let mut items: Vec<&Node> = Vec::new();
                let mut cur = n;
                loop {
                    match (and, cur) {
                        (true, Node::And(a, b)) | (false, Node::Or(a, b)) => {
                            items.push(a);
                            cur = b;
                        }
                        _ => {
                            items.push(cur);
                            break;
                        }
                    }
                }
                out.push_str(if and {
                    "<div class=\"lt and\"><div class=\"lh\"><span class=\"sym\">∧</span><span class=\"lw\">かつ</span><span class=\"lx\">次のすべてが成り立つ</span></div><div class=\"lb\">"
                } else {
                    "<div class=\"lt or\"><div class=\"lh\"><span class=\"sym\">∨</span><span class=\"lw\">または</span><span class=\"lx\">次の少なくとも 1 つが成り立つ</span></div><div class=\"lb\">"
                });
                for item in items {
                    out.push_str("<div class=\"li\">");
                    self.tree(out, item);
                    out.push_str("</div>");
                }
                out.push_str("</div></div>");
            }
            Node::Not(a) => {
                out.push_str("<div class=\"lt not\"><div class=\"lh\"><span class=\"sym\">¬</span><span class=\"lw\">否定</span><span class=\"lx\">次は成り立たない</span></div><div class=\"lb\">");
                self.tree(out, a);
                out.push_str("</div></div>");
            }
            Node::Iff(a, b) => {
                out.push_str("<div class=\"lt iff\"><div class=\"lh\"><span class=\"sym\">↔</span><span class=\"lw\">同値</span><span class=\"lx\">次の 2 つは、一方が成り立つとき、そのときに限り、もう一方も成り立つ</span></div><div class=\"lb\"><div class=\"li\">");
                self.tree(out, a);
                out.push_str("</div><div class=\"li\">");
                self.tree(out, b);
                out.push_str("</div></div></div>");
            }
            _ => {
                out.push_str("<div class=\"lt leaf\">");
                match n {
                    Node::Eq { .. } => out.push_str("<span class=\"lk\">＝ 等しい</span>"),
                    Node::Ne { .. } => out.push_str("<span class=\"lk\">≠ 等しくない</span>"),
                    Node::Rel { .. } => out.push_str("<span class=\"lk\">比較</span>"),
                    _ => {}
                }
                out.push_str("<div class=\"x\">");
                self.flow(out, n, 0);
                out.push_str("</div>");
                if self.defs {
                    let mut names = Vec::new();
                    refs_of(n, &mut names);
                    let shown: Vec<&String> = names
                        .iter()
                        .filter(|name| {
                            self.cx.decl(name).map_or(false, |t| !t.external && t.parent.is_none() && t.kind != "constructor")
                        })
                        .collect();
                    if !shown.is_empty() {
                        out.push_str("<div class=\"defs\"><span class=\"ll\">ここに出てくる定義（その場で開く）</span>");
                        for name in shown {
                            out.push_str("<details class=\"exp\"><summary>");
                            self.name(out, name);
                            out.push_str(&format!("</summary><div class=\"slot\" data-k=\"{}\"></div></details>", crate::html::ident(name)));
                            self.used.insert(name.clone());
                        }
                        out.push_str("</div>");
                    }
                }
                out.push_str("</div>");
            }
        }
    }

    pub fn flow(&mut self, out: &mut String, n: &Node, depth: usize) {
        if depth > 10 {
            out.push_str("<div class=\"ln\">");
            self.expr(out, n, 0);
            out.push_str("</div>");
            return;
        }
        match n {
            Node::Lam { .. } | Node::All { .. } => {
                let lam = matches!(n, Node::Lam { .. });
                out.push_str("<div class=\"ln\"><span class=\"kw\">");
                out.push_str(if lam { "fun" } else { "∀" });
                out.push_str("</span>");
                let (body, count) = self.binders(out, n, lam);
                out.push_str(if lam { " ↦" } else { "," });
                out.push_str("</div><div class=\"ind\">");
                self.flow(out, body, depth + 1);
                out.push_str("</div>");
                self.pop(count);
            }
            Node::Imp { x, a, b, .. } => {
                out.push_str("<div class=\"ln hyp\">");
                self.paren(out, a, 21);
                out.push_str(" <span class=\"op\">→</span></div>");
                self.scope.push(x.clone());
                self.flow(out, b, depth + 1);
                self.scope.pop();
            }
            Node::And(..) => {
                let mut cur = n;
                let mut first = true;
                loop {
                    let (item, rest) = match cur {
                        Node::And(a, b) => (&**a, Some(&**b)),
                        other => (other, None),
                    };
                    out.push_str("<div class=\"ln cj\"><span class=\"op\">");
                    out.push_str(if first { "　" } else { "∧" });
                    out.push_str("</span> <div class=\"cjb\">");
                    if matches!(item, Node::All { .. } | Node::Ex { .. } | Node::Imp { .. }) {
                        self.flow(out, item, depth + 1);
                    } else {
                        self.paren(out, item, 36);
                    }
                    out.push_str("</div></div>");
                    first = false;
                    match rest {
                        Some(r) => cur = r,
                        None => break,
                    }
                }
            }
            Node::Ex { ls, x, k, ty, body } => {
                out.push_str("<div class=\"ln\"><span class=\"kw\">∃</span> ");
                self.binder(out, x, *k, ty);
                lvls(out, ls);
                out.push_str(",</div><div class=\"ind\">");
                self.scope.push(x.clone());
                self.flow(out, body, depth + 1);
                self.scope.pop();
                out.push_str("</div>");
            }
            Node::Let { x, ty, val, body, .. } => {
                out.push_str("<div class=\"ln\"><span class=\"kw\">let</span> <span class=\"v\">");
                binder_name(out, x);
                out.push_str("</span> : ");
                self.expr(out, ty, 0);
                out.push_str(" := ");
                self.expr(out, val, 0);
                out.push_str("</div>");
                self.scope.push(x.clone());
                self.flow(out, body, depth + 1);
                self.scope.pop();
            }
            Node::Ite { c, t, e, .. } => {
                out.push_str("<div class=\"ln\"><span class=\"kw\">if</span> ");
                self.expr(out, c, 0);
                out.push_str(" <span class=\"kw\">then</span></div><div class=\"ind\">");
                self.flow(out, t, depth + 1);
                out.push_str("</div><div class=\"ln\"><span class=\"kw\">else</span></div><div class=\"ind\">");
                self.flow(out, e, depth + 1);
                out.push_str("</div>");
            }
            _ => {
                out.push_str("<div class=\"ln\">");
                self.expr(out, n, 0);
                out.push_str("</div>");
            }
        }
    }
}

/// Number of nodes, counted up to `cap`.
pub fn size(n: &Node, cap: usize) -> usize {
    fn go(n: &Node, left: &mut usize) {
        if *left == 0 {
            return;
        }
        *left -= 1;
        match n {
            Node::Var(..) | Node::Ref(..) | Node::Nat(_) | Node::Str(_) | Node::Sort(_) | Node::Verbatim(_) => {}
            Node::App(a, b) | Node::And(a, b) | Node::Or(a, b) | Node::Iff(a, b) => {
                go(a, left);
                go(b, left);
            }
            Node::Lam { ty: a, body: b, .. }
            | Node::All { ty: a, body: b, .. }
            | Node::Imp { a, b, .. }
            | Node::Fn { a, b, .. }
            | Node::Ex { ty: a, body: b, .. } => {
                go(a, left);
                go(b, left);
            }
            Node::Let { ty, val, body, .. } => {
                go(ty, left);
                go(val, left);
                go(body, left);
            }
            Node::Proj(_, _, e) | Node::MData(_, e) | Node::Not(e) => go(e, left),
            Node::Eq { ty, a, b, .. } | Node::Ne { ty, a, b, .. } => {
                go(ty, left);
                go(a, left);
                go(b, left);
            }
            Node::Rel { ty, inst, a, b, .. } => {
                go(ty, left);
                go(inst, left);
                go(a, left);
                go(b, left);
            }
            Node::Ite { ty, c, inst, t, e, .. } => {
                go(ty, left);
                go(c, left);
                go(inst, left);
                go(t, left);
                go(e, left);
            }
        }
    }
    let mut left = cap;
    go(n, &mut left);
    cap - left
}

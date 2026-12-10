//! The pages of the catalog.
//!
//! `render` turns the display model into files (path and content). All content is
//! static HTML; one small script filters lists and unfolds referenced definitions in
//! place, from content that is already in the page.

use std::collections::{BTreeSet, HashMap};

use crate::expr::{binder_name, last_dot, size, strip_private, Ex};
use crate::html::{escape, escape_into, ident};
use crate::markdown;
use crate::model::{Decl, Display, Node, Requirement};
use crate::sha256::csp_hash;

pub struct Options {
    /// Group name and its heading, in the order the groups are shown.
    pub groups: Vec<(String, String)>,
    /// Lines of the "about this catalog" page: what it was generated from.
    pub about: Vec<(String, String)>,
}

pub struct Ctx<'a> {
    pub d: &'a Display,
    decls: HashMap<&'a str, &'a Decl>,
    /// Page and anchor of every declaration.
    locs: HashMap<&'a str, (String, String)>,
    /// What a name written in a documentation comment leads to: `None` if several
    /// declarations end with it.
    suffix: HashMap<String, Option<&'a str>>,
}

const STYLE: &str = r#"
:root{--fg:#1c2430;--mut:#5d6b7c;--line:#d9dee6;--bg:#fff;--soft:#f5f7fa;--link:#0b57b0;--hyp:#fff6e0;--hypb:#e0a400;--con:#e6f4ea;--conb:#1e8e3e;--var:#eef2ff;--varb:#6b7fd7;--warn:#b3261e;--warnbg:#fdecea}
*{box-sizing:border-box}
body{margin:0;font-family:"Segoe UI","Yu Gothic UI","Hiragino Sans","Noto Sans JP",sans-serif;color:var(--fg);background:var(--bg);line-height:1.6;font-size:15px}
header.top{position:sticky;top:0;z-index:5;background:#16202e;color:#fff;padding:6px 16px;display:flex;flex-wrap:wrap;gap:4px 16px;align-items:center}
header.top a{color:#dfe8f5;text-decoration:none;font-size:14px}
header.top a:hover{text-decoration:underline}
header.top .brand{font-weight:700;color:#fff;margin-right:8px}
header.top label{margin-left:auto;font-size:13px;color:#dfe8f5;cursor:pointer}
main{max-width:1180px;margin:0 auto;padding:16px 20px 80px}
h1{font-size:24px;margin:12px 0 4px}
h2{font-size:19px;margin:28px 0 8px;border-bottom:2px solid var(--line);padding-bottom:4px}
h3{font-size:16px;margin:0}
.md,h4.md,h5.md,h6.md{font-size:15px;margin:12px 0 4px}
a{color:var(--link)}
code,pre,.x,.ln,.bd{font-family:"Cascadia Code","Consolas","Menlo",monospace;font-size:13.5px}
code{background:var(--soft);padding:0 3px;border-radius:3px}
a.code{text-decoration:none}
pre{background:var(--soft);border:1px solid var(--line);border-radius:6px;padding:8px 10px;overflow:auto;white-space:pre-wrap;word-break:break-word;margin:6px 0}
pre.full{font-size:12px;color:#333}
.lead{color:var(--mut);margin:0 0 12px}
.note{background:var(--soft);border-left:4px solid var(--line);padding:6px 12px;margin:10px 0;color:#333}
.warn{color:var(--warn)}
.warnbox{background:var(--warnbg);border-left:4px solid var(--warn);padding:6px 12px;margin:10px 0}
table{border-collapse:collapse;width:100%;margin:8px 0}
th,td{border-bottom:1px solid var(--line);padding:5px 8px;text-align:left;vertical-align:top}
th{background:var(--soft);font-size:13px;color:var(--mut);position:sticky;top:36px}
td.n{white-space:nowrap}
input.filter{width:100%;max-width:520px;padding:7px 10px;border:1px solid #9aa7b8;border-radius:6px;font-size:15px}
.count{color:var(--mut);font-size:13px;margin-left:8px}
.chip{display:inline-block;border:1px solid var(--line);border-radius:10px;padding:0 8px;font-size:12px;color:var(--mut);margin-right:4px;background:#fff}
.chip.k{background:#16202e;color:#fff;border-color:#16202e}
.chip.st-C{background:var(--con);border-color:var(--conb);color:#0b5c26}
.chip.st-P{background:var(--hyp);border-color:var(--hypb);color:#7a5a00}
section.decl{border:1px solid var(--line);border-radius:8px;margin:14px 0;padding:10px 14px;background:#fff}
section.decl:target{border-color:var(--link);box-shadow:0 0 0 3px #cfe0f7}
section.decl>header{display:flex;flex-wrap:wrap;gap:6px 10px;align-items:baseline;margin-bottom:6px}
section.decl h3 .ns{color:var(--mut);font-weight:400}
.doc{margin:4px 0 8px}
.doc p{margin:4px 0}
.doc ul,.doc ol{margin:4px 0;padding-left:22px}
.doc li.sub{margin-left:18px}
.stmt{border:1px solid var(--line);border-radius:6px;overflow:hidden;margin:6px 0}
.row{display:flex;border-top:1px solid var(--line)}
.row:first-child{border-top:0}
.row>.lab{flex:0 0 74px;padding:4px 8px;font-size:12.5px;font-weight:700;color:#333}
.row>.val{flex:1;padding:4px 10px;min-width:0;overflow-wrap:anywhere}
.row.var{background:var(--var)}.row.var>.lab{border-left:4px solid var(--varb)}
.row.hyp{background:var(--hyp)}.row.hyp>.lab{border-left:4px solid var(--hypb)}
.row.concl{background:var(--con)}.row.concl>.lab{border-left:4px solid var(--conb)}
.row.typ{background:var(--soft)}.row.typ>.lab{border-left:4px solid #9aa7b8}
.row.var.im{opacity:.8}
.x,.ln,.bd{white-space:pre-wrap;overflow-wrap:anywhere}
.ind{margin-left:22px;border-left:1px dotted #b9c2cf;padding-left:8px}
.ln.hyp{background:transparent}
.ln.cj{display:flex;gap:6px}.cjb{flex:1;min-width:0}
.kw{color:#7a3e9d;font-weight:600}.op{color:#a04a00;font-weight:600}.lit{color:#0a6e31}.v{color:#1c2430}
a.c{color:var(--link);text-decoration:none}a.c:hover{text-decoration:underline}
.c.un{color:#333;border-bottom:1px dotted #999}
.vb{background:var(--warnbg);color:var(--warn)}
.i,.ns{display:none;color:var(--mut)}
body:has(#sw:checked) .i,body:has(#sw:checked) .ns{display:inline}
.bd.im{color:var(--mut)}
details{margin:4px 0}
details>summary{cursor:pointer;color:#333;font-size:13.5px}
details.exp{border-left:3px solid var(--line);padding-left:8px}
details.exp>.slot{margin:6px 0 10px;padding:6px 10px;background:#fbfcfe;border:1px dashed var(--line);border-radius:6px}
ul.refs{list-style:none;margin:4px 0;padding:0}
ul.names{columns:3 260px;margin:4px 0;padding-left:18px;font-size:13.5px}
.meta{font-size:12.5px;color:var(--mut);margin-top:6px}
.meta a{color:var(--mut)}
.loc{color:var(--mut);font-size:12.5px}
.body-lab{font-size:12.5px;font-weight:700;color:#333;margin-top:8px}
nav.toc{font-size:13.5px}
[hidden]{display:none!important}
"#;

const SCRIPT: &str = r#"
(function(){
document.addEventListener('input',function(e){
var t=e.target;if(!t.matches||!t.matches('input[data-filter]'))return;
var terms=t.value.toLowerCase().split(/\s+/).filter(Boolean);
var rows=document.querySelectorAll(t.getAttribute('data-filter'));var n=0;
for(var i=0;i<rows.length;i++){var s=rows[i].getAttribute('data-t')||'';var ok=true;
for(var j=0;j<terms.length;j++){if(s.indexOf(terms[j])<0){ok=false;break;}}
rows[i].hidden=!ok;if(ok)n++;}
var c=document.getElementById(t.getAttribute('data-count'));if(c)c.textContent=String(n);});
document.addEventListener('toggle',function(e){
var d=e.target;if(!d.matches||!d.matches('details.exp')||!d.open)return;
var slot=d.querySelector('.slot');if(!slot||slot.firstChild)return;
var k=slot.getAttribute('data-k');var src=null;
var t=document.getElementById('t-'+k);
if(t){src=t.content;}else{var el=document.getElementById(k);if(el)src=el.querySelector('.sum');}
if(src){slot.appendChild(src.cloneNode(true));}else{slot.textContent='この定義の内容は、リンク先のページにあります。';}
},true);
})();
"#;

fn kind_ja(kind: &str) -> &'static str {
    match kind {
        "theorem" => "定理",
        "definition" => "定義",
        "inductive" => "帰納型",
        "structure" => "構造体",
        "constructor" => "コンストラクタ",
        "axiom" => "公理",
        "opaque" => "不透明な定義",
        "recursor" => "再帰子",
        "quotient" => "商",
        _ => "宣言",
    }
}

fn first_line(doc: &str) -> String {
    let line = doc.lines().map(|l| l.trim()).find(|l| !l.is_empty()).unwrap_or("");
    let line = line.trim_start_matches('#').trim().replace("**", "").replace('`', "");
    let mut out: String = line.chars().take(140).collect();
    if line.chars().count() > 140 {
        out.push('…');
    }
    out
}

impl<'a> Ctx<'a> {
    pub fn new(d: &'a Display) -> Self {
        let mut decls = HashMap::new();
        let mut locs = HashMap::new();
        let mut suffix: HashMap<String, Option<&'a str>> = HashMap::new();
        let all = d.modules.iter().flat_map(|m| m.decls.iter()).chain(d.unplaced.iter());
        for c in all {
            // the first declaration of a name, as in `Flowtract.Catalog.Extraction.find`
            if decls.contains_key(c.name.as_str()) {
                continue;
            }
            decls.insert(c.name.as_str(), c);
            let page = if c.external {
                "external.html".to_string()
            } else if c.parent.is_some() {
                format!("mod/{}.gen.html", ident(&c.module))
            } else {
                format!("mod/{}.html", ident(&c.module))
            };
            locs.insert(c.name.as_str(), (page, ident(&c.name)));
            if !c.external && c.parent.is_none() {
                let user = strip_private(&c.name);
                let mut rest = user;
                loop {
                    suffix
                        .entry(rest.to_string())
                        .and_modify(|v| {
                            if *v != Some(c.name.as_str()) {
                                *v = None
                            }
                        })
                        .or_insert(Some(c.name.as_str()));
                    match rest.find('.') {
                        Some(i) => rest = &rest[i + 1..],
                        None => break,
                    }
                }
            }
        }
        Ctx { d, decls, locs, suffix }
    }

    pub fn decl(&self, name: &str) -> Option<&'a Decl> {
        self.decls.get(name).copied()
    }

    pub fn href(&self, root: &str, name: &str) -> Option<String> {
        self.locs.get(name).map(|(page, anchor)| format!("{}{}#{}", root, page, anchor))
    }

    /// The folded prefix of a name and the part that is shown: the last component, and
    /// the one before it if that is itself a declaration (`Option.some`, `Tm.tokens`).
    pub fn split<'n>(&self, name: &'n str) -> (&'n str, &'n str) {
        let user = strip_private(name);
        let offset = name.len() - user.len();
        match last_dot(user) {
            None => ("", user),
            Some(i) => {
                let parent = &user[..i];
                if self.decls.contains_key(parent) || self.decls.contains_key(&name[..offset + i]) {
                    let j = last_dot(parent).map_or(0, |j| j + 1);
                    (&user[..j], &user[j..])
                } else {
                    (&user[..i + 1], &user[i + 1..])
                }
            }
        }
    }

    pub fn params(&self, name: &str) -> &[u8] {
        self.decls.get(name).map(|d| d.params.as_slice()).unwrap_or(&[])
    }

    fn doc_link(&self, root: &str, code: &str) -> Option<String> {
        let code = code.trim_start_matches('@');
        if code.is_empty() || code.contains(' ') {
            return None;
        }
        if self.decls.contains_key(code) {
            return self.href(root, code);
        }
        match self.suffix.get(code) {
            Some(Some(name)) => self.href(root, name),
            _ => None,
        }
    }

    fn markdown(&self, root: &str, text: &str) -> String {
        markdown::render(text, &|code| self.doc_link(root, code))
    }

    fn page(&self, title: &str, root: &str, body: &str) -> String {
        let warn = self.d.diagnostics.len();
        let mut out = String::with_capacity(body.len() + STYLE.len() + SCRIPT.len() + 2048);
        out.push_str("<!DOCTYPE html>\n<html lang=\"ja\"><head><meta charset=\"utf-8\">\n");
        out.push_str(&format!(
            "<meta http-equiv=\"Content-Security-Policy\" content=\"default-src 'none'; style-src {}; script-src {}; base-uri 'none'; form-action 'none'\">\n",
            csp_hash(STYLE),
            csp_hash(SCRIPT)
        ));
        out.push_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n<meta name=\"referrer\" content=\"no-referrer\">\n<title>");
        escape_into(&mut out, title);
        out.push_str(" — Flowtract 要件カタログ</title>\n<style>");
        out.push_str(STYLE);
        out.push_str("</style></head><body>\n<header class=\"top\"><span class=\"brand\">Flowtract 要件カタログ</span>");
        for (href, label) in [
            ("index.html", "要件".to_string()),
            ("modules.html", "モジュール".to_string()),
            ("declarations.html", "宣言一覧".to_string()),
            ("diff.html", "差分".to_string()),
            ("diagnostics.html", format!("表示できなかったもの ({})", warn)),
            ("about.html", "読み方・このカタログについて".to_string()),
        ] {
            out.push_str(&format!("<a href=\"{}{}\">{}</a>", root, href, label));
        }
        out.push_str("<label><input type=\"checkbox\" id=\"sw\"> 省略部分（暗黙の引数・名前の前半・宇宙レベル）も表示</label></header>\n<main>\n");
        out.push_str(body);
        out.push_str("\n</main>\n<script>");
        out.push_str(SCRIPT);
        out.push_str("</script></body></html>\n");
        out
    }

    fn title_of(&self, out: &mut String, d: &Decl) {
        out.push_str("<h3 class=\"x\">");
        escape_into(out, strip_private(&d.name));
        out.push_str("</h3>");
    }

    /// Quantified variables, premises and conclusion of the signature, as rows.
    fn statement(&self, out: &mut String, d: &Decl, root: &str) {
        let is_prop = matches!(d.kind.as_str(), "theorem" | "axiom");
        let (var_lab, concl_lab) = if is_prop { ("すべての", "結論") } else { ("引数", "型") };
        let mut ex = Ex::new(self, root);
        let mut cur = &d.signature;
        out.push_str("<div class=\"stmt\">");
        for _ in 0..d.leading {
            match cur {
                Node::All { x, k, prop, ty, body } => {
                    if *prop {
                        out.push_str("<div class=\"row hyp\"><div class=\"lab\">前提</div><div class=\"val x\"><span class=\"v\">");
                        binder_name(out, x);
                        out.push_str("</span> : ");
                        ex.expr(out, ty, 0);
                    } else {
                        out.push_str(if *k == 0 { "<div class=\"row var\">" } else { "<div class=\"row var im\">" });
                        out.push_str(&format!("<div class=\"lab\">{}</div><div class=\"val x\">", var_lab));
                        ex.binder(out, x, *k, ty);
                    }
                    out.push_str("</div></div>");
                    ex.scope.push(x.clone());
                    cur = body;
                }
                Node::Imp { x, a, b, .. } => {
                    out.push_str("<div class=\"row hyp\"><div class=\"lab\">前提</div><div class=\"val x\">");
                    ex.flow(out, a, 0);
                    out.push_str("<span class=\"i\">⟨名前 ");
                    escape_into(out, x);
                    out.push_str("⟩</span></div></div>");
                    ex.scope.push(x.clone());
                    cur = b;
                }
                _ => {
                    out.push_str("<div class=\"row typ\"><div class=\"lab warn\">不整合</div><div class=\"val warn\">表示モデルの先頭の束縛の数が式と合わない</div></div>");
                    break;
                }
            }
        }
        let class = if is_prop { "concl" } else { "typ" };
        out.push_str(&format!("<div class=\"row {}\"><div class=\"lab\">{}</div><div class=\"val x\">", class, concl_lab));
        ex.flow(out, cur, 0);
        out.push_str("</div></div></div>");
    }

    /// What is shown of a declaration, without its lists of references: documentation
    /// comment, statement or type, body, source text.
    fn summary(&self, out: &mut String, d: &Decl, root: &str, compact: bool) {
        out.push_str("<div class=\"sum\">");
        if let Some(doc) = &d.doc {
            out.push_str("<div class=\"doc\">");
            out.push_str(&self.markdown(root, doc));
            out.push_str("</div>");
        }
        self.statement(out, d, root);
        // A recursive or case-splitting definition is stored by Lean in an internal form
        // (auxiliary declarations it generates); the text as written is the readable one.
        let internal = d.body.is_some()
            && d.parent.is_none()
            && d.references.iter().any(|r| self.decl(&r.0).map_or(false, |t| t.parent.is_some()));
        if let Some(body) = &d.body {
            let n = size(body, 100_000);
            if compact && n > 200 {
                out.push_str(&format!("<div class=\"meta\">定義の内容（{} ノード）は、定義のページにあります。</div>", n));
            } else if d.parent.is_some() && n > 1500 {
                out.push_str(&format!(
                    "<div class=\"meta\">Lean が生成した内容（{} ノード）。大きいので読みやすい表示は作らない。全体は<a href=\"{}mod/{}.full.html#{}\">完全な形式</a>にある。</div>",
                    n,
                    root,
                    ident(&d.module),
                    ident(&d.name)
                ));
            } else {
                let mut ex = Ex::new(self, root);
                let mut inner = String::new();
                ex.flow(&mut inner, body, 0);
                if n > 400 {
                    out.push_str(&format!("<details><summary>定義の内容（大きい: {} ノード）</summary><div class=\"x\">", n));
                    out.push_str(&inner);
                    out.push_str("</div></details>");
                } else {
                    out.push_str(if internal {
                        "<div class=\"body-lab\">定義の内容（Lean の内部形式。再帰や場合分けは Lean が生成した補助宣言に置き換わっている。書かれたとおりの形は下の原文）</div><div class=\"x\">"
                    } else {
                        "<div class=\"body-lab\">定義の内容</div><div class=\"x\">"
                    });
                    out.push_str(&inner);
                    out.push_str("</div>");
                }
            }
        }
        if !d.members.is_empty() {
            out.push_str("<div class=\"body-lab\">構成するもの（コンストラクタ）</div><div class=\"x\">");
            let ex = Ex::new(self, root);
            for (i, m) in d.members.iter().enumerate() {
                if i > 0 {
                    out.push_str("、 ");
                }
                ex.name(out, m);
            }
            out.push_str("</div>");
        }
        match (&d.source, &d.lines) {
            (Some(src), lines) => {
                out.push_str(if internal { "<details class=\"src\" open><summary>Lean の原文" } else { "<details class=\"src\"><summary>Lean の原文" });
                if let Some((a, b)) = lines {
                    out.push_str(&format!(" <span class=\"loc\">{} 行 {}–{}</span>", escape(&d.module), a, b));
                }
                out.push_str("</summary><pre>");
                escape_into(out, src);
                out.push_str("</pre></details>");
            }
            (None, _) if d.external => {
                out.push_str("<div class=\"meta\">カタログの対象外のライブラリの宣言。原文と内容は表示しない（型だけを表示）。</div>");
            }
            (None, _) if d.parent.is_some() => {
                out.push_str("<div class=\"meta\">Lean が自動生成した宣言。原文はない。</div>");
            }
            (None, _) => {
                out.push_str("<div class=\"warnbox\">原文を取得できなかった。</div>");
            }
        }
        out.push_str("</div>");
    }

    fn card(&self, out: &mut String, d: &Decl, root: &str, here: &str, with_id: bool, templates: &mut BTreeSet<String>) {
        let anchor = ident(&d.name);
        if with_id {
            out.push_str(&format!("<section class=\"decl\" id=\"{}\"><header>", anchor));
        } else {
            out.push_str("<section class=\"decl\"><header>");
        }
        out.push_str(&format!("<span class=\"chip k\">{}</span>", kind_ja(&d.kind)));
        self.title_of(out, d);
        for (k, v) in &d.attributes {
            out.push_str("<span class=\"chip\" title=\"");
            escape_into(out, k);
            out.push_str("\">");
            escape_into(out, v);
            out.push_str("</span>");
        }
        if let Some(href) = self.href(root, &d.name) {
            out.push_str("<a class=\"loc\" href=\"");
            escape_into(out, &href);
            out.push_str("\" title=\"");
            escape_into(out, &d.name);
            out.push_str("\">定義の場所</a>");
        }
        out.push_str("</header>");
        self.summary(out, d, root, false);

        // references
        if !d.references.is_empty() {
            let resolved = d.references.iter().filter(|r| r.1).count();
            out.push_str(&format!(
                "<details><summary>参照している定義（{} 件{}）</summary><ul class=\"refs\">",
                d.references.len(),
                if resolved < d.references.len() {
                    format!("、うちカタログに宣言がない {} 件", d.references.len() - resolved)
                } else {
                    String::new()
                }
            ));
            let ex = Ex::new(self, root);
            let mut refs: Vec<&(String, bool)> = d.references.iter().collect();
            refs.sort_by_key(|r| (self.decl(&r.0).map_or(2, |t| if t.external { 1 } else { 0 }), strip_private(&r.0).to_string()));
            for (name, found) in refs {
                match (found, self.decl(name), self.locs.get(name.as_str())) {
                    (true, Some(t), Some((page, a))) => {
                        out.push_str("<li><details class=\"exp\"><summary>");
                        ex.name(out, name);
                        out.push_str(&format!(" <span class=\"chip\">{}{}</span> ", if t.external { "外部・" } else { "" }, kind_ja(&t.kind)));
                        if let Some(doc) = &t.doc {
                            out.push_str("<span class=\"loc\">");
                            escape_into(out, &first_line(doc));
                            out.push_str("</span>");
                        }
                        out.push_str(&format!("</summary><div class=\"slot\" data-k=\"{}\"></div></details></li>", a));
                        if page != here || !with_id {
                            templates.insert(name.clone());
                        }
                    }
                    _ => {
                        out.push_str("<li class=\"warn\">");
                        ex.name(out, name);
                        out.push_str(" — カタログに宣言がない</li>");
                    }
                }
            }
            out.push_str("</ul></details>");
        }
        if !d.dependencies_available && !d.external {
            out.push_str("<div class=\"warnbox\">参照先の一部が抽出されていないため、この宣言の依存関係は<strong>確定できない</strong>（依存なしではない）。</div>");
        }
        if !d.used_by.is_empty() {
            out.push_str(&format!("<details><summary>これを参照している宣言（{} 件）</summary><ul class=\"names\">", d.used_by.len()));
            let ex = Ex::new(self, root);
            let mut users: Vec<&String> = d.used_by.iter().collect();
            users.sort_by_key(|u| strip_private(u).to_string());
            for u in users {
                out.push_str("<li>");
                ex.name(out, u);
                out.push_str("</li>");
            }
            out.push_str("</ul></details>");
        }
        // meta
        out.push_str("<div class=\"meta\">");
        if d.kind == "theorem" {
            out.push_str("証明が依存する公理: ");
            if d.axioms.is_empty() {
                out.push_str("なし");
            } else {
                escape_into(out, &d.axioms.join(", "));
            }
            out.push_str(" ／ ");
        }
        if !d.external {
            out.push_str(&format!(
                "<a href=\"{}mod/{}.full.html#{}\">完全な形式（省略なし）</a> ／ ",
                root,
                ident(&d.module),
                anchor
            ));
        }
        if !d.generated.is_empty() && !d.external {
            // they are on the page of the module in which Lean generated them
            let mut mods: Vec<&str> = d.generated.iter().filter_map(|g| self.decl(g)).map(|g| g.module.as_str()).collect();
            mods.sort();
            mods.dedup();
            out.push_str(&format!("Lean が生成した宣言 {} 件（", d.generated.len()));
            for (i, m) in mods.iter().enumerate() {
                if i > 0 {
                    out.push_str("、");
                }
                out.push_str(&format!("<a href=\"{}mod/{}.gen.html#p-{}\">", root, ident(m), anchor));
                escape_into(out, m);
                out.push_str("</a>");
            }
            out.push_str("）／ ");
        }
        out.push_str("内容の識別子 <code title=\"名前・種別・型・内容から計算。原文とコメントは含まない\">");
        escape_into(out, &d.digest);
        out.push_str("</code></div></section>\n");
    }

    fn templates(&self, out: &mut String, root: &str, names: &BTreeSet<String>) {
        for name in names {
            if let Some(d) = self.decl(name) {
                out.push_str(&format!("<template id=\"t-{}\">", ident(name)));
                self.summary(out, d, root, true);
                out.push_str("</template>\n");
            }
        }
    }

    fn req_path(r: &Requirement) -> String {
        format!("req/{}--{}.html", ident(&r.item.group), ident(&r.item.id))
    }

    fn status_chips(out: &mut String, attrs: &[(String, String)]) {
        for (k, v) in attrs {
            let class = if k == "status" && (v == "C" || v == "P") { format!("chip st-{}", v) } else { "chip".to_string() };
            out.push_str(&format!("<span class=\"{}\">", class));
            escape_into(out, k);
            out.push_str(": ");
            escape_into(out, v);
            out.push_str("</span>");
        }
    }

    fn index_page(&self, opts: &Options) -> String {
        let d = self.d;
        let mut b = String::new();
        let own: Vec<&Decl> = d.modules.iter().flat_map(|m| m.decls.iter()).collect();
        let written = own.iter().filter(|c| c.parent.is_none()).count();
        let theorems = own.iter().filter(|c| c.parent.is_none() && c.kind == "theorem").count();
        b.push_str("<h1>要件</h1><p class=\"lead\">Lean の形式仕様から機械的に生成した一覧。説明文は Lean のコメントそのままで、AI による解釈や要約は含まない。</p>");
        b.push_str(&format!(
            "<p class=\"note\">要件 {} 件 ／ モジュール {} ／ 人が書いた宣言 {}（うち定理 {}）／ Lean が生成した宣言 {} ／ 外部ライブラリの宣言 {} ／ 表示できなかったもの <a href=\"diagnostics.html\">{} 件</a></p>",
            d.requirements.len(),
            d.modules.len(),
            written,
            theorems,
            own.len() - written,
            d.unplaced.iter().filter(|c| c.external).count(),
            d.diagnostics.len()
        ));
        b.push_str("<input class=\"filter\" type=\"search\" placeholder=\"ID・題名・定理名で絞り込み（空白区切りで AND）\" data-filter=\"tr.rq\" data-count=\"rqn\" autofocus><span class=\"count\"><span id=\"rqn\">");
        b.push_str(&d.requirements.len().to_string());
        b.push_str("</span> 件</span>");
        let mut groups: Vec<(String, String)> = opts.groups.clone();
        for r in &d.requirements {
            if !groups.iter().any(|g| g.0 == r.item.group) {
                groups.push((r.item.group.clone(), r.item.group.clone()));
            }
        }
        for (g, title) in &groups {
            let rows: Vec<&Requirement> = d.requirements.iter().filter(|r| &r.item.group == g).collect();
            if rows.is_empty() {
                continue;
            }
            b.push_str("<h2>");
            escape_into(&mut b, title);
            b.push_str(&format!(" <span class=\"count\">{} 件</span></h2><table><thead><tr><th>ID</th><th>題名</th><th>属性</th><th>定理</th></tr></thead><tbody>", rows.len()));
            for r in rows {
                let mut text = format!("{} {} ", r.item.id, r.item.title);
                for s in &r.statements {
                    if let Some(n) = &s.name {
                        text.push_str(strip_private(n));
                        text.push(' ');
                    }
                }
                for (_, v) in &r.item.attributes {
                    text.push_str(v);
                    text.push(' ');
                }
                b.push_str("<tr class=\"rq\" data-t=\"");
                escape_into(&mut b, &text.to_lowercase());
                b.push_str("\"><td class=\"n\"><a href=\"");
                escape_into(&mut b, &Self::req_path(r));
                b.push_str("\">");
                escape_into(&mut b, &r.item.id);
                b.push_str("</a></td><td>");
                escape_into(&mut b, &r.item.title);
                b.push_str("</td><td class=\"n\">");
                Self::status_chips(&mut b, &r.item.attributes);
                b.push_str(&format!("</td><td class=\"n\">{}</td></tr>", r.statements.len()));
            }
            b.push_str("</tbody></table>");
        }
        if !d.duplicate_targets.is_empty() {
            b.push_str("<div class=\"warnbox\">同じ最終テーブルに複数の要件成果物がある: ");
            escape_into(&mut b, &d.duplicate_targets.join(", "));
            b.push_str("</div>");
        }
        self.page("要件", "", &b)
    }

    fn req_page(&self, r: &Requirement) -> String {
        let root = "../";
        let here = Self::req_path(r);
        let mut b = String::new();
        let mut templates = BTreeSet::new();
        b.push_str("<h1>");
        escape_into(&mut b, &r.item.id);
        b.push_str("</h1><p class=\"lead\">");
        escape_into(&mut b, &r.item.title);
        b.push_str("</p><p>");
        b.push_str("<span class=\"chip\">グループ: ");
        escape_into(&mut b, &r.item.group);
        b.push_str("</span>");
        Self::status_chips(&mut b, &r.item.attributes);
        b.push_str("</p>");
        if let Some(diff) = &self.d.diff {
            if diff.affected.contains(&r.item.id) {
                b.push_str("<div class=\"warnbox\">比較対象と比べて、この要件自体は同じだが、依存する定義に違いがある（<strong>影響の可能性あり</strong>。意味が変わったことの証明ではない）。</div>");
            }
            if diff.unconfirmed.contains(&r.item.id) {
                b.push_str("<div class=\"warnbox\">比較対象との依存関係の比較ができない（<strong>影響未確認</strong>。変更なしではない）。</div>");
            }
        }
        if r.statements.is_empty() {
            b.push_str("<p class=\"note\">この要件に結びつけられた定理はない。</p>");
        } else {
            b.push_str(&format!(
                "<p class=\"note\">この要件を成り立たせるものとして索引に挙げられた定理: {} 件。各定理の「すべての／前提」が<strong>仮定していること</strong>、「結論」が<strong>保証していること</strong>。</p>",
                r.statements.len()
            ));
        }
        let mut seen = BTreeSet::new();
        for s in &r.statements {
            match s.name.as_deref().and_then(|n| self.decl(n)) {
                Some(d) if s.available => {
                    let first = seen.insert(d.name.clone());
                    self.card(&mut b, d, root, &here, first, &mut templates);
                    match &s.closure {
                        Some(cl) => {
                            let ext = cl.iter().filter(|n| self.decl(n).map_or(false, |t| t.external)).count();
                            b.push_str(&format!(
                                "<details><summary>この定理の文が推移的に依存する宣言（{} 件、うち外部ライブラリ {} 件）</summary><ul class=\"names\">",
                                cl.len().saturating_sub(1),
                                ext
                            ));
                            let ex = Ex::new(self, root);
                            for n in cl.iter().skip(1) {
                                if self.decl(n).map_or(false, |t| t.external) {
                                    continue;
                                }
                                b.push_str("<li>");
                                ex.name(&mut b, n);
                                b.push_str("</li>");
                            }
                            b.push_str("</ul><p class=\"meta\">外部ライブラリの宣言は件数だけを示す（一覧は「外部ライブラリの宣言」ページ）。証明の中だけで使われるものは含まない。</p></details>");
                        }
                        None => b.push_str("<div class=\"warnbox\">推移的な依存関係を<strong>確定できない</strong>（依存情報が得られない宣言がある、または探索の上限に達した）。依存なしではない。</div>"),
                    }
                }
                _ => {
                    b.push_str("<div class=\"warnbox\">索引に挙げられた文を表示できない（抽出されていない）。内容の識別子: <code>");
                    escape_into(&mut b, &s.digest);
                    b.push_str("</code></div>");
                }
            }
        }
        b.push_str("<p class=\"meta\">証明の結果・実データの検査結果: このカタログでは<strong>実施していない</strong>（定理は Lean のコンパイル済み環境に証明つきで登録されているものを表示している。カタログは証明を再検査しない）。</p>");
        self.templates(&mut b, root, &templates);
        self.page(&format!("{} {}", r.item.id, r.item.title), root, &b)
    }

    fn modules_page(&self) -> String {
        let mut b = String::from("<h1>モジュール</h1><p class=\"lead\">形式仕様のファイルごとの一覧。説明は各ファイル冒頭のコメントの最初の行。</p><table><thead><tr><th>モジュール</th><th>説明</th><th>宣言</th><th>定理</th><th>生成</th></tr></thead><tbody>");
        for m in &self.d.modules {
            let written = m.decls.iter().filter(|c| c.parent.is_none()).count();
            let thms = m.decls.iter().filter(|c| c.parent.is_none() && c.kind == "theorem").count();
            b.push_str(&format!("<tr><td class=\"n\"><a href=\"mod/{}.html\">", ident(&m.name)));
            escape_into(&mut b, &m.name);
            b.push_str("</a></td><td>");
            if let Some(doc) = m.docs.first() {
                escape_into(&mut b, &first_line(doc));
            }
            b.push_str(&format!("</td><td>{}</td><td>{}</td><td>{}</td></tr>", written, thms, m.decls.len() - written));
        }
        b.push_str("</tbody></table><p><a href=\"external.html\">外部ライブラリの宣言</a>（カタログの対象から参照されているもの）</p>");
        self.page("モジュール", "", &b)
    }

    fn module_pages(&self, m: &crate::model::Module, out: &mut Vec<(String, String)>) {
        let root = "../";
        let id = ident(&m.name);
        let here = format!("mod/{}.html", id);
        let mut written: Vec<&Decl> = m.decls.iter().filter(|c| c.parent.is_none()).collect();
        written.sort_by_key(|c| (c.lines.map_or(u64::MAX, |l| l.0), c.name.clone()));
        let generated: Vec<&Decl> = m.decls.iter().filter(|c| c.parent.is_some()).collect();

        // main page
        let mut b = String::new();
        let mut templates = BTreeSet::new();
        b.push_str("<h1 class=\"x\">");
        escape_into(&mut b, &m.name);
        b.push_str("</h1><p class=\"lead\">");
        match &m.file {
            Some(f) => {
                b.push_str("ファイル ");
                escape_into(&mut b, f);
            }
            None => b.push_str("<span class=\"warn\">ソースファイルが見つからない</span>"),
        }
        b.push_str(&format!(
            " ／ 宣言 {} ／ <a href=\"{}.gen.html\">Lean が生成した宣言 {}</a> ／ <a href=\"{}.full.html\">完全な形式</a></p>",
            written.len(),
            id,
            generated.len(),
            id
        ));
        if !m.imports.is_empty() {
            b.push_str("<p class=\"meta\">import: ");
            for (i, imp) in m.imports.iter().enumerate() {
                if i > 0 {
                    b.push_str("、");
                }
                if self.d.modules.iter().any(|x| &x.name == imp) {
                    b.push_str(&format!("<a href=\"{}.html\">", ident(imp)));
                    escape_into(&mut b, imp);
                    b.push_str("</a>");
                } else {
                    escape_into(&mut b, imp);
                }
            }
            b.push_str("</p>");
        }
        for doc in &m.docs {
            b.push_str("<div class=\"doc note\">");
            b.push_str(&self.markdown(root, doc));
            b.push_str("</div>");
        }
        b.push_str("<h2>宣言</h2><input class=\"filter\" type=\"search\" placeholder=\"このモジュールの宣言を名前で絞り込み\" data-filter=\"li.tocr\" data-count=\"tocn\"><span class=\"count\"><span id=\"tocn\">");
        b.push_str(&written.len().to_string());
        b.push_str("</span> 件</span><nav class=\"toc\"><ul class=\"names\">");
        for c in &written {
            b.push_str("<li class=\"tocr\" data-t=\"");
            escape_into(&mut b, &strip_private(&c.name).to_lowercase());
            b.push_str(&format!("\"><a href=\"#{}\">", ident(&c.name)));
            escape_into(&mut b, self.split(&c.name).1);
            b.push_str(&format!("</a> <span class=\"loc\">{}</span></li>", kind_ja(&c.kind)));
        }
        b.push_str("</ul></nav>");
        for c in &written {
            self.card(&mut b, c, root, &here, true, &mut templates);
        }
        self.templates(&mut b, root, &templates);
        out.push((here, self.page(&m.name, root, &b)));

        // generated declarations
        let here = format!("mod/{}.gen.html", id);
        let mut b = String::new();
        let mut templates = BTreeSet::new();
        b.push_str("<h1 class=\"x\">");
        escape_into(&mut b, &m.name);
        b.push_str(&format!(
            "</h1><p class=\"lead\">Lean が自動生成した宣言 {} 件（<a href=\"{}.html\">モジュールのページへ</a>）。人が書いた宣言ごとにまとめてある。依存関係の上では他の宣言と同じに扱われる。</p>",
            generated.len(),
            id
        ));
        let mut by_parent: Vec<(&str, Vec<&Decl>)> = Vec::new();
        for c in &generated {
            let p = c.parent.as_deref().unwrap_or("");
            match by_parent.iter_mut().find(|g| g.0 == p) {
                Some(g) => g.1.push(c),
                None => by_parent.push((p, vec![c])),
            }
        }
        by_parent.sort_by_key(|g| strip_private(g.0).to_string());
        let ex = Ex::new(self, root);
        for (p, list) in by_parent {
            b.push_str(&format!("<h2 id=\"p-{}\">", ident(p)));
            ex.name(&mut b, p);
            b.push_str(&format!(" <span class=\"count\">{} 件</span></h2>", list.len()));
            for c in list {
                self.card(&mut b, c, root, &here, true, &mut templates);
            }
        }
        self.templates(&mut b, root, &templates);
        out.push((here, self.page(&format!("{}（生成された宣言）", m.name), root, &b)));

        // complete forms
        let mut b = String::new();
        b.push_str("<h1 class=\"x\">");
        escape_into(&mut b, &m.name);
        b.push_str(&format!(
            "</h1><p class=\"lead\">完全な形式（<a href=\"{}.html\">モジュールのページへ</a>）。Lean が解釈した項を、何も省略せずに前置記法で並べたもの。束縛変数の位置、束縛の種類、リテラルの種類、宇宙レベルを含み、この列から項が一意に復元できる（形式仕様の定理 <code>Tm.tokens_injective</code>）。読みやすい表示は、すべてこの項から作られている。</p>",
            id
        ));
        for c in written.iter().chain(generated.iter()) {
            b.push_str(&format!("<section class=\"decl\" id=\"{}\"><header><span class=\"chip k\">{}</span>", ident(&c.name), kind_ja(&c.kind)));
            self.title_of(&mut b, c);
            b.push_str("</header><div class=\"body-lab\">型</div><pre class=\"full\">");
            escape_into(&mut b, &c.type_form);
            b.push_str("</pre>");
            if let Some(v) = &c.value_form {
                b.push_str("<div class=\"body-lab\">内容</div><pre class=\"full\">");
                escape_into(&mut b, v);
                b.push_str("</pre>");
            }
            b.push_str("</section>\n");
        }
        out.push((format!("mod/{}.full.html", id), self.page(&format!("{}（完全な形式）", m.name), root, &b)));
    }

    fn external_page(&self) -> String {
        let mut b = String::from("<h1>外部ライブラリの宣言</h1><p class=\"lead\">カタログの対象から参照されている、対象外（Lean 本体など）の宣言。型だけを表示し、内容はたどらない。内容の識別子には、名前・種別・型に加えてライブラリの版が入る。</p>");
        let mut templates = BTreeSet::new();
        let mut list: Vec<&Decl> = self.d.unplaced.iter().collect();
        list.sort_by_key(|c| c.name.clone());
        b.push_str("<input class=\"filter\" type=\"search\" placeholder=\"名前で絞り込み\" data-filter=\"section.decl\" data-count=\"exn\"><span class=\"count\"><span id=\"exn\">");
        b.push_str(&list.len().to_string());
        b.push_str("</span> 件</span>");
        for c in list {
            let mut card = String::new();
            self.card(&mut card, c, "", "external.html", true, &mut templates);
            // the filter needs the name on the card
            let tagged = card.replacen(
                "<section class=\"decl\"",
                &format!("<section data-t=\"{}\" class=\"decl\"", escape(&c.name.to_lowercase())),
                1,
            );
            b.push_str(&tagged);
        }
        self.templates(&mut b, "", &templates);
        self.page("外部ライブラリの宣言", "", &b)
    }

    fn declarations_page(&self) -> String {
        let mut list: Vec<&Decl> = self.d.modules.iter().flat_map(|m| m.decls.iter()).filter(|c| c.parent.is_none()).collect();
        list.sort_by_key(|c| strip_private(&c.name).to_string());
        let mut b = String::from("<h1>宣言一覧</h1><p class=\"lead\">人が書いたすべての宣言（定理・定義・型）。名前、種別、モジュール、コメントの最初の行で絞り込める。</p>");
        b.push_str("<input class=\"filter\" type=\"search\" placeholder=\"名前・種別・モジュール・説明で絞り込み（空白区切りで AND）\" data-filter=\"tr.dc\" data-count=\"dcn\" autofocus><span class=\"count\"><span id=\"dcn\">");
        b.push_str(&list.len().to_string());
        b.push_str("</span> 件</span><table><thead><tr><th>名前</th><th>種別</th><th>モジュール</th><th>説明（コメントの最初の行）</th></tr></thead><tbody>");
        for c in list {
            let doc = c.doc.as_deref().map(first_line).unwrap_or_default();
            let text = format!("{} {} {} {}", strip_private(&c.name), kind_ja(&c.kind), c.module, doc).to_lowercase();
            b.push_str("<tr class=\"dc\" data-t=\"");
            escape_into(&mut b, &text);
            b.push_str("\"><td class=\"x\"><a href=\"");
            escape_into(&mut b, &self.href("", &c.name).unwrap_or_default());
            b.push_str("\">");
            escape_into(&mut b, strip_private(&c.name));
            b.push_str(&format!("</a></td><td class=\"n\">{}</td><td class=\"n\">", kind_ja(&c.kind)));
            escape_into(&mut b, &c.module);
            b.push_str("</td><td>");
            escape_into(&mut b, &doc);
            b.push_str("</td></tr>");
        }
        b.push_str("</tbody></table>");
        self.page("宣言一覧", "", &b)
    }

    fn names_list(&self, b: &mut String, names: &[String]) {
        if names.is_empty() {
            b.push_str("<p class=\"meta\">なし</p>");
            return;
        }
        let ex = Ex::new(self, "");
        b.push_str("<ul class=\"names\">");
        for n in names {
            b.push_str("<li class=\"x\">");
            ex.name(b, n);
            b.push_str("</li>");
        }
        b.push_str("</ul>");
    }

    fn diff_page(&self) -> String {
        let d = self.d;
        let mut b = String::from("<h1>差分</h1>");
        let (Some(diff), true) = (&d.diff, d.compared) else {
            b.push_str("<p class=\"note\">比較対象が指定されていないので、差分は<strong>作成していない</strong>。比較するには、もう一つの要件一式を指定してカタログを生成する。Flowtract 自身は過去の版を保存しない。</p>");
            return self.page("差分", "", &b);
        };
        b.push_str("<p class=\"lead\">指定された比較対象（古い側）と、このカタログ（新しい側）の違い。依存する定義の違いは「影響の可能性」であり、意味が変わったことの証明ではない。依存情報が得られないものは「影響未確認」で、変更なしとは扱わない。</p>");
        let item_list = |b: &mut String, items: &[crate::model::Item], link: bool| {
            if items.is_empty() {
                b.push_str("<p class=\"meta\">なし</p>");
                return;
            }
            b.push_str("<table><tbody>");
            for it in items {
                b.push_str("<tr><td class=\"n\">");
                if link {
                    b.push_str(&format!("<a href=\"req/{}--{}.html\">", ident(&it.group), ident(&it.id)));
                    escape_into(b, &it.id);
                    b.push_str("</a>");
                } else {
                    escape_into(b, &it.id);
                }
                b.push_str("</td><td>");
                escape_into(b, &it.title);
                b.push_str("</td><td class=\"n\">");
                escape_into(b, &it.group);
                b.push_str("</td></tr>");
            }
            b.push_str("</tbody></table>");
        };
        b.push_str("<h2>要件: 新しい側にだけあるもの（追加、または内容・題名・属性・定理の構成が変わったもの）</h2>");
        item_list(&mut b, &diff.added, true);
        b.push_str("<h2>要件: 古い側にだけあるもの（削除、または変更前の姿）</h2><p class=\"meta\">削除が正しいかどうかは、このカタログでは判断しない。変更された要件は両方の一覧に出る。</p>");
        item_list(&mut b, &diff.removed, false);
        let id_list = |b: &mut String, ids: &[String]| {
            if ids.is_empty() {
                b.push_str("<p class=\"meta\">なし</p>");
                return;
            }
            b.push_str("<ul class=\"names\">");
            for id in ids {
                b.push_str("<li>");
                match d.requirements.iter().find(|r| &r.item.id == id) {
                    Some(r) => {
                        b.push_str("<a href=\"");
                        escape_into(b, &Self::req_path(r));
                        b.push_str("\">");
                        escape_into(b, id);
                        b.push_str("</a>");
                    }
                    None => escape_into(b, id),
                }
                b.push_str("</li>");
            }
            b.push_str("</ul>");
        };
        b.push_str("<h2>要件: 自身は同じで、依存する定義に違いがあるもの（影響の可能性）</h2>");
        id_list(&mut b, &diff.affected);
        b.push_str("<h2>要件: 依存関係を比較できないもの（影響未確認）</h2>");
        id_list(&mut b, &diff.unconfirmed);
        if let Some(c) = &d.decl_changes {
            b.push_str(&format!("<h2>宣言: 内容が変わったもの <span class=\"count\">{} 件</span></h2><p class=\"meta\">内容の識別子（名前・種別・型・内容）が違うもの。原文やコメントだけの変更は含まない。</p>", c.changed.len()));
            self.names_list(&mut b, &c.changed);
            b.push_str(&format!("<h2>宣言: 追加 <span class=\"count\">{} 件</span></h2>", c.added.len()));
            self.names_list(&mut b, &c.added);
            b.push_str(&format!("<h2>宣言: 削除 <span class=\"count\">{} 件</span></h2><ul class=\"names\">", c.removed.len()));
            for n in &c.removed {
                b.push_str("<li class=\"x\">");
                escape_into(&mut b, strip_private(n));
                b.push_str("</li>");
            }
            b.push_str("</ul>");
        }
        b.push_str(&format!("<h2>文言だけの変更 <span class=\"count\">{} 件</span></h2><p class=\"meta\">内容の識別子は同じで、原文またはコメントが違うもの。意味に関わる変更とは分けて示す。</p>", d.text_changes.len()));
        if d.text_changes.is_empty() {
            b.push_str("<p class=\"meta\">なし</p>");
        } else {
            let ex = Ex::new(self, "");
            b.push_str("<table><tbody>");
            for t in &d.text_changes {
                b.push_str("<tr><td class=\"x\">");
                ex.name(&mut b, &t.name);
                b.push_str("</td><td>");
                b.push_str(match (t.source, t.doc) {
                    (true, true) => "原文とコメント",
                    (true, false) => "原文",
                    (false, true) => "コメント",
                    (false, false) => "",
                });
                b.push_str("</td></tr>");
            }
            b.push_str("</tbody></table>");
        }
        self.page("差分", "", &b)
    }

    fn diagnostics_page(&self) -> String {
        let d = self.d;
        let mut b = String::from("<h1>表示できなかったもの</h1><p class=\"lead\">抽出または表示ができなかったものの一覧。ここに挙がったものは、カタログの他のページでは欠けているか、警告つきで表示されている。推測で補ったものはない。</p>");
        if d.diagnostics.is_empty() {
            b.push_str("<p class=\"note\">0 件。</p>");
            return self.page("表示できなかったもの", "", &b);
        }
        let label = |k: &str| match k {
            "reported" => "抽出器の報告",
            "no-source" => "原文を取得できない",
            "unresolved" => "参照先の宣言がない",
            "no-dependencies" => "依存関係を確定できない",
            "missing-statement" => "索引の文が抽出されていない",
            "no-module" => "モジュールが抽出されていない",
            _ => "その他",
        };
        let mut counts: Vec<(&str, usize)> = Vec::new();
        for x in &d.diagnostics {
            match counts.iter_mut().find(|c| c.0 == x.kind) {
                Some(c) => c.1 += 1,
                None => counts.push((&x.kind, 1)),
            }
        }
        b.push_str("<p class=\"note\">");
        for (k, n) in &counts {
            b.push_str(&format!("{}: {} 件 ／ ", label(k), n));
        }
        b.push_str(&format!("合計 {} 件</p><table><thead><tr><th>種類</th><th>対象</th><th>内容</th></tr></thead><tbody>", d.diagnostics.len()));
        for x in &d.diagnostics {
            b.push_str(&format!("<tr><td class=\"n\">{}", label(&x.kind)));
            if let Some(w) = &x.what {
                b.push_str("（");
                escape_into(&mut b, w);
                b.push_str("）");
            }
            b.push_str("</td><td class=\"x\">");
            escape_into(&mut b, &x.subject);
            b.push_str("</td><td>");
            if let Some(n) = &x.name {
                escape_into(&mut b, n);
            }
            if let Some(t) = &x.detail {
                escape_into(&mut b, t);
            }
            b.push_str("</td></tr>");
        }
        b.push_str("</tbody></table>");
        self.page("表示できなかったもの", "", &b)
    }

    fn about_page(&self, opts: &Options) -> String {
        let mut b = String::from(ABOUT);
        b.push_str("<h2>このカタログについて</h2><table><tbody>");
        let mut rows = opts.about.clone();
        rows.push(("Lean".into(), self.d.lean.clone()));
        rows.push(("対象のルートモジュール".into(), self.d.roots.join(", ")));
        rows.push(("依存探索の上限".into(), self.d.limit.to_string()));
        rows.push(("比較対象".into(), if self.d.compared { "あり".into() } else { "なし".into() }));
        for (k, v) in rows {
            b.push_str("<tr><td class=\"n\">");
            escape_into(&mut b, &k);
            b.push_str("</td><td>");
            escape_into(&mut b, &v);
            b.push_str("</td></tr>");
        }
        b.push_str("</tbody></table>");
        self.page("読み方・このカタログについて", "", &b)
    }
}

const ABOUT: &str = r#"<h1>読み方</h1>
<p class="lead">このカタログは、Lean で書かれた形式仕様を、Lean に詳しくない人でも読めるように機械的に並べ直したものである。</p>
<h2>何が正本か</h2>
<ul>
<li>正本は Lean の原文だけ。各宣言の「Lean の原文」を開くと、書かれたとおりの文が読める。</li>
<li>色つきの表（すべての／前提／結論）や式の表示は、Lean が原文を解釈した結果（項）から機械的に作っている。AI による翻訳・要約・解釈は一切含まない。</li>
<li>説明文は、Lean のソースに書かれたコメントそのまま。コメントがない宣言には説明がない（補っていない）。</li>
</ul>
<h2>定理の読み方</h2>
<ul>
<li><strong>すべての</strong>（青）: 定理が「どんな … についても」と述べている対象。灰色がかった行は、Lean が文脈から補う引数（暗黙の引数）。</li>
<li><strong>前提</strong>（黄）: 定理が<strong>仮定していること</strong>。これが成り立たない場合について、定理は何も述べない。</li>
<li><strong>結論</strong>（緑）: 前提のもとで定理が<strong>保証していること</strong>。</li>
<li>青い名前は定義へのリンク。「参照している定義」を開くと、その場で定義の内容を展開できる。</li>
</ul>
<h2>記号</h2>
<table><tbody>
<tr><td class="n x">∀ (x : T), P</td><td>すべての x（型 T）について P</td></tr>
<tr><td class="n x">∃ (x : T), P</td><td>P を満たす x（型 T）が存在する</td></tr>
<tr><td class="n x">A → B</td><td>A ならば B（A が型のときは、A を受け取って B を返す関数の型）</td></tr>
<tr><td class="n x">A ∧ B ／ A ∨ B ／ ¬A ／ A ↔ B</td><td>かつ ／ または ／ でない ／ 同値</td></tr>
<tr><td class="n x">a = b ／ a ≠ b ／ a ≤ b</td><td>等しい ／ 等しくない ／ 順序</td></tr>
<tr><td class="n x">fun (x : T) ↦ e</td><td>x を受け取って e を返す関数</td></tr>
<tr><td class="n x">f a b</td><td>関数 f に a と b を与えた結果</td></tr>
<tr><td class="n x">x<sup>↑2</sup></td><td>同じ名前の束縛変数が内側にもあるとき、外側へ数えて何個目のものかを示す</td></tr>
<tr><td class="n x">⟪ … ⟫</td><td>構造として読み取れなかった部分（原文のまま）</td></tr>
</tbody></table>
<h2>省略していること、していないこと</h2>
<ul>
<li>読みやすい表示では、暗黙の引数・名前の前半（名前空間）・宇宙レベルを折りたたんでいる。ページ上部のスイッチで、その場に表示できる。</li>
<li>演算子（+、::、∈ など）は中置で表示する。元の関数名は、スイッチを入れると見える。</li>
<li>何も省略しない形は、各宣言の「完全な形式」にある。束縛変数の位置、束縛の種類、リテラルの種類、宇宙レベルを含み、そこから項が一意に復元できる。</li>
<li>Lean が自動生成した宣言（場合分けの補助など）は、モジュールごとの「Lean が生成した宣言」ページにまとめてある。依存関係の上では他の宣言と同じに数えている。</li>
<li>取得できなかった情報は「表示できなかったもの」に挙げ、推測で補わない。</li>
</ul>
<h2>このカタログが示さないこと</h2>
<ul>
<li>要件が正しい要件かどうか、形式化が意図に忠実かどうか、必要な要件が漏れていないかどうか。これらは人が判断する。</li>
<li>承認・レビューの状態。Flowtract は承認を扱わない。</li>
<li>証明の再検査。定理は、コンパイル済みの Lean 環境に証明つきで登録されているものを表示している。証明の独立な再検査は、カタログとは別の検証手順で行う。</li>
<li>差分の「影響の可能性」は、依存する定義に違いがあるという事実で、意味が変わったことの証明ではない。</li>
</ul>
<h2>内容の識別子</h2>
<p>各宣言の「内容の識別子」は、名前・種別・型・内容（定義の本体、型のコンストラクタ）から計算した SHA-256。原文の書き方やコメントは含まないので、文言だけの変更では変わらない。定理の証明は、文の意味の一部ではないので含まない。外部ライブラリの宣言は、型とライブラリの版から計算する。</p>
"#;

/// All files of the catalog: relative path and content.
pub fn render(d: &Display, opts: &Options) -> Vec<(String, String)> {
    let cx = Ctx::new(d);
    let mut out = Vec::new();
    out.push(("index.html".to_string(), cx.index_page(opts)));
    out.push(("modules.html".to_string(), cx.modules_page()));
    out.push(("declarations.html".to_string(), cx.declarations_page()));
    out.push(("external.html".to_string(), cx.external_page()));
    out.push(("diff.html".to_string(), cx.diff_page()));
    out.push(("diagnostics.html".to_string(), cx.diagnostics_page()));
    out.push(("about.html".to_string(), cx.about_page(opts)));
    for r in &d.requirements {
        out.push((Ctx::req_path(r), cx.req_page(r)));
    }
    for m in &d.modules {
        cx.module_pages(m, &mut out);
    }
    out
}
